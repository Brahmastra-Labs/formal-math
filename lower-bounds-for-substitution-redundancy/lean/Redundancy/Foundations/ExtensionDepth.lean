import Redundancy.Systems.SubstitutionRedundancy

/-!
# Extension variables by number and depth

Extended resolution on faces with definitions `z ↔ g(a, b)`; the defined variables of a run and
their nesting depth (`erDepthFn`, `ERDepthAtMost`). Used for Proposition 11(b).
-/

namespace Redundancy

namespace HelperDepth

open Finset

variable {n : ℕ}

/-! ### Faces: meeting, erasing, slicing -/

/-- Two faces **meet** when they share a corner. -/
def Meets (A Q : Pattern n) : Prop := ∃ v, A.Covers v ∧ Q.Covers v

open Classical in
/-- The common face of `A` and `Q` (it is `Q` when they do not meet). -/
noncomputable def meetFace (A Q : Pattern n) : Pattern n :=
  if h : A.Compatible Q then A.unionOfCompatible Q h else Q

theorem meetFace_fixed {A Q : Pattern n} (h : Meets A Q) :
    (meetFace A Q).fixed = A.fixed ∪ Q.fixed := by
  obtain ⟨v, hA, hQ⟩ := h
  have hc := Pattern.compatible_of_common_vertex hA hQ
  simp [meetFace, hc, Pattern.unionOfCompatible]

theorem covers_meetFace {A Q : Pattern n} (h : Meets A Q) (v : Vertex n) :
    (meetFace A Q).Covers v ↔ A.Covers v ∧ Q.Covers v := by
  obtain ⟨w, hA, hQ⟩ := h
  have hc := Pattern.compatible_of_common_vertex hA hQ
  simp only [meetFace, hc, dite_true]
  exact Pattern.covers_unionOfCompatible_iff A Q hc v

/-- Drop every setting of the face on the variables of `S`. -/
def eraseOn (S : Finset (Fin n)) (P : Pattern n) : Pattern n where
  fixed := P.fixed.filter fun ib => ib.1 ∉ S
  consistent := fun j h =>
    P.consistent j ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2).1⟩

theorem mem_eraseOn_fixed {S : Finset (Fin n)} {P : Pattern n} {ib : Fin n × Bool} :
    ib ∈ (eraseOn S P).fixed ↔ ib ∈ P.fixed ∧ ib.1 ∉ S := by
  simp [eraseOn]

theorem mem_slice_fixed {U : Finset (Fin n)} {a : Vertex n} {ib : Fin n × Bool} :
    ib ∈ (Pattern.slice U a).fixed ↔ ib.1 ∈ U ∧ ib.2 = a ib.1 := by
  obtain ⟨i, b⟩ := ib
  simp only [Pattern.slice, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨hj, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl, rfl⟩

theorem support_slice (U : Finset (Fin n)) (a : Vertex n) : (Pattern.slice U a).support = U := by
  ext i
  rw [Pattern.mem_support_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact (mem_slice_fixed.mp hb).1
  · intro hi
    exact ⟨a i, mem_slice_fixed.mpr ⟨hi, rfl⟩⟩

/-! ### Narrow sieves: erasing variables the system never reads, gluing, pulling back -/

/-! ### The strata: how many helpers, which variables they read, how deep they nest -/

/-- The helper variable defined by a step. -/
def FaceERStep.helpers : FaceERStep n → Finset (Fin n)
  | .sieve _ => ∅
  | .extend z _ _ _ => {z}

/-- **The helper variables of a run**: the variables it defines. -/
def erHelpers : List (FaceERStep n) → Finset (Fin n)
  | [] => ∅
  | s :: L => FaceERStep.helpers s ∪ erHelpers L

/-- The nesting depth of every variable after a step: a definition `z ↔ g(a, b)` gives `z` the
depth `1 + max (depth a) (depth b)`; original variables have depth `0`. -/
def FaceERStep.depthAfter (δ : Fin n → ℕ) : FaceERStep n → Fin n → ℕ
  | .sieve _ => δ
  | .extend z a b _ => Function.update δ z (max (δ a) (δ b) + 1)

/-- The depth of every variable after a run (oldest step first). -/
def erDepthFn (L : List (FaceERStep n)) : Fin n → ℕ := L.foldl FaceERStep.depthAfter fun _ => 0

/-- **`ER[2, d]`**: every helper has nesting depth at most `d` (The extension variables here have
fan-in two:
`FaceERStep.extend z a b g`). Depth `0` is resolution, depth `1` is non-nested helpers. -/
def ERDepthAtMost (d : ℕ) (L : List (FaceERStep n)) : Prop := ∀ x, erDepthFn L x ≤ d

/-! #### Basic facts about checked runs -/

/-- The blankets of a definition read only `z`, `a`, `b`. -/
theorem support_subset_of_mem_defBlankets {z a b : Fin n} {g : Bool → Bool → Bool}
    {P : Pattern n} (hP : P ∈ defBlankets z a b g) : P.support ⊆ {z, a, b} := by
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hP
  rw [support_slice]

/-- Each of `z`, `a`, `b` is read by some blanket of the definition. -/
theorem exists_defBlanket_reads {z a b : Fin n} (g : Bool → Bool → Bool) (ha : a ≠ z)
    (hb : b ≠ z) {x : Fin n} (hx : x ∈ ({z, a, b} : Finset (Fin n))) :
    ∃ P ∈ defBlankets z a b g, x ∈ P.support := by
  let w : Vertex n := Function.update (fun _ => false) z (!g false false)
  have hw : w z ≠ g (w a) (w b) := by
    simp [w, Function.update_of_ne ha, Function.update_of_ne hb]
  exact ⟨_, mem_defBlankets_of_ne hw, by rw [support_slice]; exact hx⟩

/-- **Helpers are fresh**: no blanket present before a run reads a variable the run defines. -/
theorem ERChecked.helpers_fresh : ∀ {L : List (FaceERStep n)} {G : Finset (Pattern n)},
    ERChecked G L → ∀ P ∈ G, ∀ z ∈ erHelpers L, z ∉ P.support
  | [], _, _ => by simp [erHelpers]
  | s :: L, G, h => by
    intro P hP z hz
    have ih := ERChecked.helpers_fresh h.2 P (s.subset_apply G hP)
    rcases Finset.mem_union.mp hz with hz | hz
    · cases s with
      | sieve A => simp [FaceERStep.helpers] at hz
      | extend z' a b g =>
        obtain ⟨-, -, hf⟩ := h.1
        rw [Finset.mem_singleton.mp hz]
        exact hf P hP
    · exact ih z hz

/-! ### Restricting an ER run to a face that every definition misses -/

/-! ### Few helpers: the resolution width and size lower bounds survive -/

/-! ### The Tseitin expanders: ER needs many helpers -/

/-! ### Resolution is the bottom stratum -/

/-! ### Res(k): lines are k-DNFs (Krajíček) -/

/-! ### The frontier, as named propositions -/

end HelperDepth

end Redundancy
