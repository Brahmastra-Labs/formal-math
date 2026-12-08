import Redundancy.Deletion.WeightedDRATRestriction
import Redundancy.OtherSystems.DegreeCover
import Redundancy.Cnf.MapBound.CoveredHeavy

/-!
# DRAT⁻ with weighted RAT steps, on faces

Weighted DRAT⁻ on faces (`DelW`): the canonical repair map has coordinates of degree at most
their weights after the variables of `U` are fixed.
-/

namespace Redundancy

namespace WeightedDRAT

open Finset DRATNonlin DegreeSize SolverCertificates DRATDeg

variable {n : ℕ}

/-- The weight of a RAT line: the total weight of its variables. -/
def ratW (δ : Fin n → ℕ) (A : Pattern n) : ℕ := ∑ ib ∈ A.fixed, δ ib.1

/-- **DRAT⁻ with weighted RAT steps** (faces). `DelW U w d base G Ψ δ t`: after `t` steps the
family is `G`, the canonical repair map is `Ψ` and the weights are `δ`. -/
inductive DelW (U : Finset (Fin n)) (w d : ℕ) (base : Finset (Pattern n)) :
    Finset (Pattern n) → (Vertex n → Vertex n) → (Fin n → ℕ) → ℕ → Prop where
  | start : DelW U w d base base id (fun x => if x ∈ U then 0 else 1) 0
  | sieve {G : Finset (Pattern n)} {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ}
      {A : Pattern n} :
      DelW U w d base G Ψ δ t → FamilySieveStep G A → DelW U w d base (insert A G) Ψ δ (t + 1)
  | del {G : Finset (Pattern n)} {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ}
      (P : Pattern n) : DelW U w d base G Ψ δ t → DelW U w d base (G.erase P) Ψ δ (t + 1)
  | rup {G : Finset (Pattern n)} {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ}
      {A : Pattern n} :
      DelW U w d base G Ψ δ t → UnitRefutable G A.fixed →
      DelW U w d base (insert A G) Ψ δ (t + 1)
  | rat {G : Finset (Pattern n)} {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ}
      {A : Pattern n} (x : Fin n) (c : Bool) :
      DelW U w d base G Ψ δ t → (x, !c) ∈ A.fixed → SRCheck G A (Cnf.constAt x c) →
      A.width ≤ w → ratW δ A ≤ d →
      DelW U w d base (insert A G) (flipAt A x c ∘ Ψ) (Function.update δ x (ratW δ A)) (t + 1)

/-- The coordinate `i` of a map, as a `0/1` function. -/
def coordI (Φ : Vertex n → Vertex n) (i : Fin n) : Vertex n → ZMod 2 :=
  fun v => if Φ v i = true then 1 else 0

theorem degLE_lit_w {Φ : Vertex n → Vertex n} {k : ℕ} {i : Fin n}
    (h : DegLE (ZMod 2) k (coordI Φ i)) (b : Bool) :
    DegLE (ZMod 2) k (fun v => lits (ZMod 2) {(i, b)} (Φ v)) := by
  cases b
  · have : (fun v => lits (ZMod 2) {(i, false)} (Φ v)) = (1 : Vertex n → ZMod 2) - coordI Φ i := by
      funext v
      rw [lits_singleton]
      unfold coordI
      cases h : Φ v i <;> simp [h]
    rw [this]
    exact (degLE_one k).sub h
  · have : (fun v => lits (ZMod 2) {(i, true)} (Φ v)) = coordI Φ i := by
      funext v
      rw [lits_singleton]
      rfl
    rw [this]
    exact h

/-- **A face read through `Φ` has degree at most the total weight of its variables.** -/
theorem degLE_face_w {Φ : Vertex n → Vertex n} {δ : Fin n → ℕ}
    (h : ∀ i, DegLE (ZMod 2) (δ i) (coordI Φ i)) (s : Finset (Fin n × Bool)) :
    DegLE (ZMod 2) (∑ ib ∈ s, δ ib.1) (fun v => lits (ZMod 2) s (Φ v)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (fun v => lits (ZMod 2) (∅ : Finset (Fin n × Bool)) (Φ v)) = 1 := by
      funext v
      rw [lits_empty]
      rfl
    rw [this]
    exact degLE_one _
  | insert ib s hib ih =>
    have : (fun v => lits (ZMod 2) (insert ib s) (Φ v)) =
        (fun v => lits (ZMod 2) {ib} (Φ v)) * fun v => lits (ZMod 2) s (Φ v) := by
      funext v
      rw [lits_insert]
      rfl
    rw [this, sum_insert hib]
    exact (degLE_lit_w (h ib.1) ib.2).mul ih

/-- The new pivot coordinate after a RAT flip: the old one plus the indicator of the face. -/
theorem coordI_flip {Φ : Vertex n → Vertex n} {A : Pattern n} {x : Fin n} {c : Bool}
    (hx : (x, !c) ∈ A.fixed) :
    coordI (flipAt A x c ∘ Φ) x = coordI Φ x + fun v => lits (ZMod 2) A.fixed (Φ v) := by
  funext v
  show (if flipAt A x c (Φ v) x = true then (1 : ZMod 2) else 0) =
    (if Φ v x = true then 1 else 0) + lits (ZMod 2) A.fixed (Φ v)
  rw [DRATNonlin.lits_fixed]
  by_cases hA : A.Covers (Φ v)
  · have hfl : flipAt A x c (Φ v) = Function.update (Φ v) x c := if_pos hA
    have hxv : Φ v x = !c := hA _ hx
    rw [hfl, if_pos hA]
    simp only [Function.update_self]
    rw [hxv]
    cases c <;> decide
  · have hfl : flipAt A x c (Φ v) = Φ v := if_neg hA
    rw [hfl, if_neg hA, add_zero]

theorem coordI_flip_ne {Φ : Vertex n → Vertex n} {A : Pattern n} {x : Fin n} {c : Bool}
    {i : Fin n} (hi : i ≠ x) : coordI (flipAt A x c ∘ Φ) i = coordI Φ i := by
  funext v
  have e : (flipAt A x c ∘ Φ) v i = Φ v i := flipAt_ne (Φ := Φ) v hi
  simp only [coordI, e]

theorem coordI_fixU (U : Finset (Fin n)) (β : Vertex n) (i : Fin n) :
    DegLE (ZMod 2) (if i ∈ U then 0 else 1) (coordI (Cnf.fixOn U β) i) := by
  by_cases hi : i ∈ U
  · rw [if_pos hi]
    have : coordI (Cnf.fixOn U β) i = fun _ => if β i = true then 1 else 0 := by
      funext v
      simp [coordI, fixU_of_mem hi]
    rw [this]
    exact degLE_const 0 _
  · rw [if_neg hi]
    have : coordI (Cnf.fixOn U β) i = lits (ZMod 2) {(i, true)} := by
      funext v
      rw [lits_singleton]
      simp [coordI, fixU_of_not_mem hi]
    rw [this]
    exact degLE_lits (by simp)

/-- **The invariant**: after fixing `U` to any `β`, every coordinate of the repair map has
degree at most its weight; the weights stay `≤ d`. -/
theorem DelW.inv {U : Finset (Fin n)} {w d : ℕ} {base G : Finset (Pattern n)}
    {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ} (h : DelW U w d base G Ψ δ t)
    (hd : 1 ≤ d) :
    (∀ i, δ i ≤ d) ∧ ∀ β i, DegLE (ZMod 2) (δ i) (coordI (Ψ ∘ Cnf.fixOn U β) i) := by
  induction h with
  | start =>
    refine ⟨fun i => by dsimp only; split_ifs <;> omega, fun β i => ?_⟩
    exact coordI_fixU U β i
  | sieve _ _ ih => exact ih
  | del _ _ ih => exact ih
  | rup _ _ ih => exact ih
  | @rat G Ψ δ t A x c _ hx _ _ hW ih =>
    obtain ⟨hδ, hdeg⟩ := ih
    refine ⟨fun i => ?_, fun β i => ?_⟩
    · by_cases hi : i = x
      · rw [hi, Function.update_self]; exact hW
      · rw [Function.update_of_ne hi]; exact hδ i
    · by_cases hi : i = x
      · subst hi
        rw [Function.update_self]
        have e : (flipAt A i c ∘ Ψ) ∘ Cnf.fixOn U β = flipAt A i c ∘ (Ψ ∘ Cnf.fixOn U β) := rfl
        rw [e, coordI_flip hx]
        have hle : δ i ≤ ratW δ A :=
          single_le_sum (f := fun ib : Fin n × Bool => δ ib.1) (fun _ _ => Nat.zero_le _) hx
        exact ((hdeg β i).mono hle).add (degLE_face_w (hdeg β) A.fixed)
      · rw [Function.update_of_ne hi]
        have e : (flipAt A x c ∘ Ψ) ∘ Cnf.fixOn U β = flipAt A x c ∘ (Ψ ∘ Cnf.fixOn U β) := rfl
        rw [e, coordI_flip_ne hi]
        exact hdeg β i

theorem DelW.coordDeg {U : Finset (Fin n)} {w d : ℕ} {base G : Finset (Pattern n)}
    {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ} (h : DelW U w d base G Ψ δ t)
    (hd : 1 ≤ d) (β : Vertex n) : CoordDeg (ZMod 2) d (Ψ ∘ Cnf.fixOn U β) := fun i =>
  ((h.inv hd).2 β i).mono ((h.inv hd).1 i)

theorem coordDeg_fixU {d : ℕ} (hd : 1 ≤ d) (U : Finset (Fin n)) (β : Vertex n) :
    CoordDeg (ZMod 2) d (Cnf.fixOn U β) := fun i =>
  (coordI_fixU U β i).mono (by split_ifs <;> omega)

/-- The start: the lines of the base read through `fixOn U β`, after the axioms of the
restriction; `2 |base|` lines. -/
theorem start_lines {d E : ℕ} (hd : 1 ≤ d) (U : Finset (Fin n)) (β : Vertex n)
    (base : Finset (Pattern n)) :
    ∃ L : List (PLine n), PChecked d E (restrictF U β base) L ∧
      (∀ P ∈ base, litL (Cnf.fixOn U β) P.fixed ∈ L) ∧ L.length ≤ 2 * base.card := by
  classical
  set F' := restrictF U β base with hF'
  set L0 := F'.toList.map fun Q => Q.toXorLine.map hfun with hL0
  have hc0 : PChecked d E F' L0 :=
    pChecked_axioms hd F' _ fun P hP => Finset.mem_toList.mp hP
  set l := base.toList.map fun P => litL (Cnf.fixOn U β) P.fixed with hl
  have hc : PChecked d E F' (l ++ L0) := by
    refine ERDepth.pChecked_append_of hc0 l fun A hA => ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hA
    have hP' := Finset.mem_toList.mp hP
    refine ⟨degLE_litL (coordDeg_fixU hd U β) _, ?_⟩
    rcases restrict_lineF (E := E) (U := U) (β := β) hP' with h1 | ⟨Q', hQ', hw⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨_, List.mem_map.mpr ⟨Q', Finset.mem_toList.mpr hQ', rfl⟩,
        hw⟩))
  refine ⟨l ++ L0, hc, fun P hP => ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨P, Finset.mem_toList.mpr hP, rfl⟩)
  · simp only [List.length_append, hl, hL0, List.length_map, Finset.length_toList]
    have := card_restrictF_le U β base
    rw [← hF'] at this
    omega

end WeightedDRAT

end Redundancy
