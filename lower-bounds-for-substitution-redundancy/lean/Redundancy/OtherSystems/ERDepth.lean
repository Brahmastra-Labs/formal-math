import Redundancy.Deletion.DRATRepairDegree
import Redundancy.OtherSystems.LocalER

/-!
# Extended resolution with local extension variables

Extended resolution whose extension variables depend on few variables of the formula, in particular
of bounded nesting depth, is `Res(PC_s)` over `𝔽₂` with linear overhead; the canonical evaluation
map of a run. Serves Proposition 11(b).
-/

/-! ## Local ER inside `Res(PC_s)`

An ER refutation (: `FaceERRefutes`, sieve lines and definitions
`z ↔ g(a, b)` with any binary gate `g`) of a system `F` on the `n`-cube, placed in an `m`-cube
by `e : Fin n ↪ Fin m`, is read through the **canonical map** `Φ : Vertex n → Vertex m`: an
original variable `e j` reads `v j`, a helper reads its gate of the earlier values, an unused
variable reads `false` (`initMap`, `stepMap`, `mapAfter`). A line `A` of the run becomes the
`Res(PC)` line "`Φ_i(v) = b` for `(i, b) ∈ A`" (`litLG`): a disjunction of conditions on
Boolean functions of the *original* variables.

* a sieve line is one weakening or one resolution (on the polynomial `Φ_i + 1`);
* a definition `z ↔ g(a, b)` changes `Φ` only at the fresh variable `z`, which no earlier line
  reads, so the earlier lines are literally unchanged; each of its (at most four) blankets
  becomes a line with no common zero of at most three polynomials, derived by one
  Nullstellensatz line of degree `3s` (`one_add_prod_mem_errSpanR`);
* the original blankets are the axioms, re-listed once.

If every variable of the run has a cone of at most `s` original variables (`ERLocal s`, ,
any number of helpers and any nesting), each coordinate of `Φ` read by a line is an `s`-junta,
of `𝔽₂`-degree `≤ s` (`degLE_of_junta`). Fan-in-two helpers of nesting depth `≤ h`
(`ERDepthAtMost h`) have cones `≤ 2^h` (`erLocal_of_depth`).

**Results.**
* `ERDegAlong d G Φ L`: along the run every variable read by a line of the current family is a
  function of degree `≤ d` (the general hypothesis).
* **`erDeg_pRefutation`**: an ER refutation of the placed system satisfying `ERDegAlong d` is a
  `Res(PC_d)` refutation of `F` itself (on the `n`-cube, multipliers of degree `≤ 3d`) with at
  most `2 |F| + faceERSize L` lines.

The overhead does not depend on `m` (the number of helpers): the `Res(PC)` refutation lives
on the original `n` variables. -/

namespace Redundancy

namespace ERDepth

open Finset DegreeSize DRATNonlin DRATDeg SolverCertificates HelperDepth LocalER

variable {n m : ℕ}

/-! ### Literals read through a map into a larger cube -/

/-- **The failure indicator of the literal `Φ_i = b`**, a function on the small cube. -/
def litG (Φ : Vertex n → Vertex m) (ib : Fin m × Bool) : Vertex n → ZMod 2 :=
  fun v => bitVal (Φ v ib.1) + bitVal ib.2

theorem litG_eq_zero_iff (Φ : Vertex n → Vertex m) (ib : Fin m × Bool) (v : Vertex n) :
    litG Φ ib v = 0 ↔ Φ v ib.1 = ib.2 := by
  unfold litG bitVal
  cases Φ v ib.1 <;> cases ib.2 <;> decide

/-- **The line of a set of literals read through `Φ`.** -/
noncomputable def litLG (Φ : Vertex n → Vertex m) (s : Finset (Fin m × Bool)) : PLine n :=
  s.toList.map (litG Φ)

theorem mem_litLG {Φ : Vertex n → Vertex m} {s : Finset (Fin m × Bool)}
    {g : Vertex n → ZMod 2} : g ∈ litLG Φ s ↔ ∃ ib ∈ s, litG Φ ib = g := by
  simp [litLG, List.mem_map, Finset.mem_toList]

theorem litG_mem_litLG {Φ : Vertex n → Vertex m} {s : Finset (Fin m × Bool)}
    {ib : Fin m × Bool} (h : ib ∈ s) : litG Φ ib ∈ litLG Φ s :=
  mem_litLG.mpr ⟨ib, h, rfl⟩

theorem litLG_empty (Φ : Vertex n → Vertex m) : litLG Φ ∅ = [] := by
  simp [litLG]

theorem length_litLG (Φ : Vertex n → Vertex m) (s : Finset (Fin m × Bool)) :
    (litLG Φ s).length = s.card := by
  simp [litLG]

theorem litLG_congr {Φ Φ' : Vertex n → Vertex m} {s : Finset (Fin m × Bool)}
    (h : ∀ ib ∈ s, ∀ v, Φ' v ib.1 = Φ v ib.1) : litLG Φ' s = litLG Φ s := by
  unfold litLG
  refine List.map_congr_left fun ib hib => ?_
  funext v
  unfold litG
  rw [h ib (Finset.mem_toList.mp hib) v]

theorem sol_litLG (Φ : Vertex n → Vertex m) (s : Finset (Fin m × Bool)) (v : Vertex n) :
    (litLG Φ s).Sol v ↔ ∀ ib ∈ s, Φ v ib.1 = ib.2 := by
  constructor
  · intro h ib hib
    exact (litG_eq_zero_iff Φ ib v).mp (h _ (litG_mem_litLG hib))
  · intro h g hg
    obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
    exact (litG_eq_zero_iff Φ ib v).mpr (h ib hib)

/-- The coordinate `i` of `Φ` as a function on the small cube. -/
def coordG (Φ : Vertex n → Vertex m) (i : Fin m) : Vertex n → ZMod 2 :=
  fun v => bitVal (Φ v i)

theorem degLE_litG {d : ℕ} {Φ : Vertex n → Vertex m} {ib : Fin m × Bool}
    (h : DegLE (ZMod 2) d (coordG Φ ib.1)) : DegLE (ZMod 2) d (litG Φ ib) := by
  have e : litG Φ ib = coordG Φ ib.1 + bitVal ib.2 • (1 : Vertex n → ZMod 2) := by
    funext v
    simp [litG, coordG]
  rw [e]
  exact h.add ((degLE_one d).smul _)

theorem litG_not (Φ : Vertex n → Vertex m) (i : Fin m) (b : Bool) :
    litG Φ (i, b) = 1 + litG Φ (i, !b) := by
  funext v
  simp only [litG, Pi.add_apply, Pi.one_apply]
  exact zmod2_bit_not _ b

/-! ### Building checked lists -/

section Build

variable {d E : ℕ} {F : Finset (Pattern n)}

theorem pStep_mono {L L' : List (PLine n)} {A : PLine n} (h : PStep d E F L A)
    (hs : ∀ B ∈ L, B ∈ L') : PStep d E F L' A := by
  rcases h with h | h | ⟨A₀, hA₀, hw⟩ | ⟨u, hu, A₀, hA₀, A₁, hA₁, h0, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨A₀, hs _ hA₀, hw⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, A₀, hs _ hA₀, A₁, hs _ hA₁, h0, h1⟩))

/-- Lines each derivable in one step from `Lp` can all be appended. -/
theorem pChecked_append_of {Lp : List (PLine n)} (hL : PChecked d E F Lp) :
    ∀ l : List (PLine n), (∀ A ∈ l, (∀ g ∈ A, DegLE (ZMod 2) d g) ∧ PStep d E F Lp A) →
      PChecked d E F (l ++ Lp) := by
  intro l
  induction l with
  | nil => exact fun _ => hL
  | cons A l ih =>
    intro h
    obtain ⟨hdeg, hst⟩ := h A List.mem_cons_self
    exact .cons hdeg (pStep_mono hst fun B hB => List.mem_append_right _ hB)
      (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- The family's variables read by `Φ` have degree `≤ d`. -/
def FamDeg (d : ℕ) (G : Finset (Pattern m)) (Φ : Vertex n → Vertex m) : Prop :=
  ∀ P ∈ G, ∀ ib ∈ P.fixed, DegLE (ZMod 2) d (coordG Φ ib.1)

theorem FamDeg.line {G : Finset (Pattern m)} {Φ : Vertex n → Vertex m} (h : FamDeg d G Φ)
    {P : Pattern m} (hP : P ∈ G) : ∀ g ∈ litLG Φ P.fixed, DegLE (ZMod 2) d g := by
  intro g hg
  obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
  exact degLE_litG (h P hP ib hib)

/-- **A sieve step is at most one line.** -/
theorem sieve_replayG {G : Finset (Pattern m)} {Φ : Vertex n → Vertex m}
    (hG0 : FamDeg d G Φ) {A : Pattern m} (hA : FamDeg d {A} Φ) {L : List (PLine n)}
    (hL : PChecked d E F L) (hG : ∀ P ∈ G, litLG Φ P.fixed ∈ L) (h : FamilySieveStep G A) :
    PChecked d E F (litLG Φ A.fixed :: L) := by
  have hAd := hA.line (Finset.mem_singleton_self A)
  have weak : ∀ P ∈ G, P.Le A → PChecked d E F (litLG Φ A.fixed :: L) := by
    intro P hP hle
    refine hL.weak (hG P hP) (fun g hg => ?_) hAd
    obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
    exact mem_errSpan_of_mem E (litG_mem_litLG (hle hib))
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact weak P hP hle
  by_cases ht : (i, true) ∈ A.fixed
  · exact weak P1 hP1 (XorExpansion.le_of_covers fun v hv => h1 v ⟨hv, hv _ ht⟩)
  by_cases hf : (i, false) ∈ A.fixed
  · exact weak P0 hP0 (XorExpansion.le_of_covers fun v hv => h0 v ⟨hv, hv _ hf⟩)
  have hfree : A.Free i := ⟨ht, hf⟩
  have hle0 : P0.Le (A.assign i false hfree) := XorExpansion.le_of_covers fun v hv =>
    h0 v ⟨fun ib hib => hv ib (Finset.mem_insert_of_mem hib),
      hv _ (Finset.mem_insert_self _ _)⟩
  have hle1 : P1.Le (A.assign i true hfree) := XorExpansion.le_of_covers fun v hv =>
    h1 v ⟨fun ib hib => hv ib (Finset.mem_insert_of_mem hib),
      hv _ (Finset.mem_insert_self _ _)⟩
  by_cases hi0 : (i, false) ∈ P0.fixed
  swap
  · refine weak P0 hP0 fun ib hib => ?_
    rcases Finset.mem_insert.mp (hle0 hib) with rfl | h'
    exacts [absurd hib hi0, h']
  have hu : DegLE (ZMod 2) d (litG Φ (i, false)) := degLE_litG (hG0 P0 hP0 _ hi0)
  refine hL.res (u := litG Φ (i, false)) hu (hG P0 hP0) (hG P1 hP1)
    (fun g hg => ?_) (fun g hg => ?_) hAd
  · obtain ⟨jb, hjb, rfl⟩ := mem_litLG.mp hg
    rcases Finset.mem_insert.mp (hle0 hjb) with rfl | hjb'
    · exact Or.inl rfl
    · exact Or.inr (litG_mem_litLG hjb')
  · obtain ⟨jb, hjb, rfl⟩ := mem_litLG.mp hg
    rcases Finset.mem_insert.mp (hle1 hjb) with rfl | hjb'
    · exact Or.inl (litG_not Φ i true)
    · exact Or.inr (litG_mem_litLG hjb')

end Build

/-! ### The canonical map along a run -/

/-- **The starting map**: original variables read the small corner, the others `false`. -/
noncomputable def initMap (e : Fin n ↪ Fin m) : Vertex n → Vertex m :=
  fun v => Function.extend e v fun _ => false

/-- The map after one step: a definition overwrites its variable with the gate value. -/
def stepMap (Φ : Vertex n → Vertex m) : FaceERStep m → Vertex n → Vertex m
  | .sieve _ => Φ
  | .extend z a b g => fun v => Function.update (Φ v) z (g (Φ v a) (Φ v b))

/-- The map after a run, oldest step first. -/
def mapAfter : (Vertex n → Vertex m) → List (FaceERStep m) → Vertex n → Vertex m
  | Φ, [] => Φ
  | Φ, s :: L => mapAfter (stepMap Φ s) L

/-- **The degree hypothesis along a run**: at every stage the variables read by the family have
degree `≤ d` under the current map. -/
def ERDegAlong (d : ℕ) : Finset (Pattern m) → (Vertex n → Vertex m) → List (FaceERStep m) → Prop
  | G, Φ, [] => FamDeg d G Φ
  | G, Φ, s :: L => FamDeg d G Φ ∧ ERDegAlong d (s.apply G) (stepMap Φ s) L

theorem ERDegAlong.head {d : ℕ} {G : Finset (Pattern m)} {Φ : Vertex n → Vertex m} :
    ∀ {L : List (FaceERStep m)}, ERDegAlong d G Φ L → FamDeg d G Φ
  | [], h => h
  | _ :: _, h => h.1

/-! ### The replay -/

/-- The lines of a definition have no common zero under the new map. -/
theorem defBlanket_null {d E : ℕ} (hE : 3 * d ≤ E) {Φ : Vertex n → Vertex m} {z a b : Fin m}
    {g : Bool → Bool → Bool} (ha : a ≠ z) (hb : b ≠ z) {B : Pattern m}
    (hB : B ∈ defBlankets z a b g)
    (hdeg : ∀ g' ∈ litLG (stepMap Φ (.extend z a b g)) B.fixed, DegLE (ZMod 2) d g') :
    (1 : Vertex n → ZMod 2) ∈ errSpan (litLG (stepMap Φ (.extend z a b g)) B.fixed) E := by
  classical
  set Φ' := stepMap Φ (.extend z a b g) with hΦ'
  set l := litLG Φ' B.fixed with hl
  have hnot : ∀ v, ¬ l.Sol v := by
    intro v hv
    have hc : B.Covers (Φ' v) := (sol_litLG Φ' B.fixed v).mp hv
    have := covers_defBlankets_iff.mp ⟨B, hB, hc⟩
    apply this
    simp only [hΦ', stepMap, Function.update_self, Function.update_of_ne ha,
      Function.update_of_ne hb]
  have hprod : (l.map fun g => 1 + g).prod = 0 := by
    funext v
    rw [prod_one_add, if_neg (hnot v)]
    rfl
  have h1 := one_add_prod_mem_errSpanR l hdeg
  rw [hprod, add_zero] at h1
  have hlen : l.length ≤ 3 := by
    rw [hl, length_litLG]
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.card_image_le.trans Finset.card_le_three
  exact errSpan_mono _ (by nlinarith) h1

/-- **`erReplay`: the run, replayed in `Res(PC_d)`.** Every line of the family after the run,
read through the canonical map, is in a checked list grown by at most `faceERSize L` lines. -/
theorem erReplay {d E : ℕ} (hE : 3 * d ≤ E) {F : Finset (Pattern n)} :
    ∀ (L : List (FaceERStep m)) (G : Finset (Pattern m)) (Φ : Vertex n → Vertex m)
      (Lp : List (PLine n)), ERChecked G L → ERDegAlong d G Φ L → PChecked d E F Lp →
      (∀ P ∈ G, litLG Φ P.fixed ∈ Lp) →
      ∃ Lp' : List (PLine n), PChecked d E F Lp' ∧
        (∀ P ∈ erFamily G L, litLG (mapAfter Φ L) P.fixed ∈ Lp') ∧
        Lp'.length ≤ Lp.length + faceERSize L
  | [], G, Φ, Lp, _, _, hc, hG => ⟨Lp, hc, hG, by simp [faceERSize]⟩
  | .sieve A :: L, G, Φ, Lp, hch, hdeg, hc, hG => by
    have hs : FamilySieveStep G A := hch.1
    have hnew : FamDeg d (insert A G) Φ := hdeg.2.head
    have hA : FamDeg d {A} Φ := fun P hP => hnew P (by
      rw [Finset.mem_singleton.mp hP]; exact Finset.mem_insert_self _ _)
    have hc' := sieve_replayG hdeg.1 hA hc hG hs
    obtain ⟨Lp', hc'', hG', hlen⟩ := erReplay hE L (insert A G) Φ _ hch.2 hdeg.2 hc' (by
      intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hP
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hG P hP))
    refine ⟨Lp', hc'', hG', ?_⟩
    simp only [List.length_cons] at hlen
    simp only [faceERSize, List.map_cons, List.sum_cons, FaceERStep.lines] at hlen ⊢
    omega
  | .extend z a b g :: L, G, Φ, Lp, hch, hdeg, hc, hG => by
    classical
    obtain ⟨ha, hb, hfr⟩ := hch.1
    set Φ' := stepMap Φ (.extend z a b g) with hΦ'
    have hnew : FamDeg d (G ∪ defBlankets z a b g) Φ' := hdeg.2.head
    set l := (defBlankets z a b g).toList.map fun B => litLG Φ' B.fixed with hl
    have hold : ∀ P ∈ G, litLG Φ' P.fixed = litLG Φ P.fixed := by
      intro P hP
      refine litLG_congr fun ib hib v => ?_
      have hne : ib.1 ≠ z := fun h => hfr P hP ((P.mem_support_iff z).mpr ⟨ib.2, h ▸ hib⟩)
      simp only [hΦ', stepMap, Function.update_of_ne hne]
    have hc' : PChecked d E F (l ++ Lp) := by
      refine pChecked_append_of hc l fun A hA => ?_
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      have hB' := Finset.mem_toList.mp hB
      have hd := hnew.line (Finset.mem_union_right _ hB')
      exact ⟨hd, Or.inr (Or.inl (defBlanket_null hE ha hb hB' hd))⟩
    obtain ⟨Lp', hc'', hG', hlen⟩ :=
      erReplay hE L (G ∪ defBlankets z a b g) Φ' _ hch.2 hdeg.2 hc' (by
        intro P hP
        rcases Finset.mem_union.mp hP with hP | hP
        · rw [hold P hP]; exact List.mem_append_right _ (hG P hP)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨P, Finset.mem_toList.mpr hP, rfl⟩))
    refine ⟨Lp', hc'', hG', ?_⟩
    have hl4 : l.length ≤ 4 := by
      rw [hl, List.length_map, Finset.length_toList]
      exact card_defBlankets_le z a b g
    rw [List.length_append] at hlen
    simp only [faceERSize, List.map_cons, List.sum_cons, FaceERStep.lines] at hlen ⊢
    omega

/-- The starting map reads the original variables. -/
theorem initMap_apply (e : Fin n ↪ Fin m) (v : Vertex n) (j : Fin n) :
    initMap e v (e j) = v j :=
  e.injective.extend_apply v _ j

/-- The placed axioms, re-listed: `2 |F|` lines. -/
theorem init_lines {d E : ℕ} (hd : 1 ≤ d) (e : Fin n ↪ Fin m) (F : Finset (Pattern n))
    (hdeg : FamDeg d (F.image (Pattern.lift e)) (initMap e)) :
    ∃ Lp : List (PLine n), PChecked d E F Lp ∧
      (∀ P ∈ F.image (Pattern.lift e), litLG (initMap e) P.fixed ∈ Lp) ∧
      Lp.length = 2 * F.card := by
  classical
  set L0 := F.toList.map fun Q => Q.toXorLine.map hfun with hL0
  have hc0 : PChecked d E F L0 := pChecked_axioms hd F _ fun P hP => Finset.mem_toList.mp hP
  set l := F.toList.map fun Q => litLG (initMap e) (Q.lift e).fixed with hl
  have hc : PChecked d E F (l ++ L0) := by
    refine pChecked_append_of hc0 l fun A hA => ?_
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hA
    have hQ' := Finset.mem_toList.mp hQ
    refine ⟨hdeg.line (Finset.mem_image_of_mem _ hQ'), Or.inr (Or.inr (Or.inl ?_))⟩
    refine ⟨Q.toXorLine.map hfun, List.mem_map.mpr ⟨Q, hQ, rfl⟩, fun g hg => ?_⟩
    rw [toXorLine_map_hfun] at hg
    obtain ⟨ib, hib, rfl⟩ := mem_litL.mp hg
    refine mem_errSpan_of_mem E (mem_litLG.mpr ⟨(e ib.1, ib.2),
      Finset.mem_image_of_mem _ hib, ?_⟩)
    funext v
    simp [litG, litF, initMap_apply]
  refine ⟨l ++ L0, hc, fun P hP => ?_, ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact List.mem_append_left _ (List.mem_map.mpr ⟨Q, Finset.mem_toList.mpr hQ, rfl⟩)
  · simp [hl, hL0]
    omega

/-- **`erDeg_pRefutation`: ER under the degree hypothesis is `Res(PC_d)`.** An ER refutation
`L` of the system `F` placed in an `m`-cube, whose canonical map has degree `≤ d` on the
variables read by the lines, gives a `Res(PC_d)` refutation of `F` itself on the `n`-cube,
with multipliers of degree `≤ 3d`, of at most `2 |F| + faceERSize L` lines. -/
theorem erDeg_pRefutation {d : ℕ} (hd : 1 ≤ d) (e : Fin n ↪ Fin m) {F : Finset (Pattern n)}
    {L : List (FaceERStep m)} (h : FaceERRefutes (F.image (Pattern.lift e)) L)
    (hdeg : ERDegAlong d (F.image (Pattern.lift e)) (initMap e) L) :
    ∃ Lp : List (PLine n), PRefutation d (3 * d) F Lp ∧ Lp.length ≤ 2 * F.card + faceERSize L := by
  obtain ⟨L0, hc0, hG0, hlen0⟩ := init_lines (E := 3 * d) hd e F hdeg.head
  obtain ⟨Lp, hc, hG, hlen⟩ := erReplay le_rfl L _ _ L0 h.1 hdeg hc0 hG0
  have := hG _ h.2
  rw [show (Pattern.empty m).fixed = ∅ from rfl, litLG_empty] at this
  exact ⟨Lp, ⟨hc, this⟩, by omega⟩

/-! ### Cones give degree -/

/-- A variable read by the family keeps its cone to the end of a checked run. -/
theorem erConeFrom_of_mem_support :
    ∀ (L : List (FaceERStep m)) (G : Finset (Pattern m)) (c : Fin m → Finset (Fin m)),
      ERChecked G L → ∀ P ∈ G, ∀ i ∈ P.support, erConeFrom L c i = c i
  | [], _, _, _, _, _, _, _ => rfl
  | .sieve A :: L, G, c, hch, P, hP, i, hi =>
    erConeFrom_of_mem_support L _ c hch.2 P (Finset.mem_insert_of_mem hP) i hi
  | .extend z a b g :: L, G, c, hch, P, hP, i, hi => by
    have h := erConeFrom_of_mem_support L _ (Function.update c z (c a ∪ c b)) hch.2 P
      (Finset.mem_union_left _ hP) i hi
    have hne : i ≠ z := fun h' => hch.1.2.2 P hP (h' ▸ hi)
    simp only [erConeFrom]
    rw [h, Function.update_of_ne hne]

/-- **Cones give degree.** If every coordinate of `Φ` depends only on the original variables
in its cone `c`, and the final cones have at most `s` variables, the degree hypothesis holds
with `d = s`. -/
theorem erDegAlong_of_cone {s : ℕ} (e : Fin n ↪ Fin m) :
    ∀ (L : List (FaceERStep m)) (G : Finset (Pattern m)) (Φ : Vertex n → Vertex m)
      (c : Fin m → Finset (Fin m)), ERChecked G L →
      (∀ i (u v : Vertex n), (∀ j, e j ∈ c i → u j = v j) → Φ u i = Φ v i) →
      (∀ x, (erConeFrom L c x).card ≤ s) → ERDegAlong s G Φ L := by
  classical
  have fam : ∀ (L : List (FaceERStep m)) (G : Finset (Pattern m)) (Φ : Vertex n → Vertex m)
      (c : Fin m → Finset (Fin m)), ERChecked G L →
      (∀ i (u v : Vertex n), (∀ j, e j ∈ c i → u j = v j) → Φ u i = Φ v i) →
      (∀ x, (erConeFrom L c x).card ≤ s) → FamDeg s G Φ := by
    intro L G Φ c hch hJ hs P hP ib hib
    have hi : ib.1 ∈ P.support := (P.mem_support_iff _).mpr ⟨ib.2, hib⟩
    have hcone := erConeFrom_of_mem_support L G c hch P hP ib.1 hi
    have hcard : (c ib.1).card ≤ s := hcone ▸ hs ib.1
    set V := (Finset.univ : Finset (Fin n)).filter fun j => e j ∈ c ib.1 with hV
    have hVc : V.card ≤ s := by
      refine le_trans ?_ hcard
      refine Finset.card_le_card_of_injOn e (fun j hj => ?_) (fun x _ y _ h => e.injective h)
      exact (Finset.mem_filter.mp hj).2
    refine (degLE_of_junta (V := V) fun u v huv => ?_).mono hVc
    unfold coordG
    rw [hJ ib.1 u v fun j hj => huv j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)]
  intro L
  induction L with
  | nil => intro G Φ c hch hJ hs; exact fam [] G Φ c hch hJ hs
  | cons st L ih =>
    intro G Φ c hch hJ hs
    refine ⟨fam _ G Φ c hch hJ hs, ?_⟩
    cases st with
    | sieve A => exact ih _ Φ c hch.2 hJ hs
    | extend z a b g =>
      refine ih _ _ (Function.update c z (c a ∪ c b)) hch.2 ?_ hs
      intro i u v huv
      by_cases hiz : i = z
      · subst hiz
        simp only [stepMap, Function.update_self] at huv ⊢
        rw [hJ a u v fun j hj => huv j (Finset.mem_union_left _ hj),
          hJ b u v fun j hj => huv j (Finset.mem_union_right _ hj)]
      · simp only [stepMap, Function.update_of_ne hiz] at huv ⊢
        exact hJ i u v huv

/-- The starting map is a junta on the singleton cones. -/
theorem initMap_junta (e : Fin n ↪ Fin m) :
    ∀ i (u v : Vertex n), (∀ j, e j ∈ ({i} : Finset (Fin m)) → u j = v j) →
      initMap e u i = initMap e v i := by
  intro i u v huv
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [initMap_apply, initMap_apply]
    exact huv j (Finset.mem_singleton_self _)
  · unfold initMap
    rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]

/-- **`s`-local ER satisfies the degree hypothesis with `d = s`.** -/
theorem erDegAlong_of_local {s : ℕ} (e : Fin n ↪ Fin m) {G : Finset (Pattern m)}
    {L : List (FaceERStep m)} (hch : ERChecked G L) (hs : ERLocal s L) :
    ERDegAlong s G (initMap e) L :=
  erDegAlong_of_cone e L G _ _ hch (initMap_junta e) hs

/-- **`erLocal_pRefutation`: `s`-local ER is `Res(PC_s)`.** Any number of helpers, any
nesting, every cone of at most `s` variables: an ER refutation of the system placed in an
`m`-cube gives a `Res(PC_s)` refutation of the system on its own `n` variables (multipliers of
degree `≤ 3s`) of at most `2 |F| + faceERSize L` lines. -/
theorem erLocal_pRefutation {s : ℕ} (hs1 : 1 ≤ s) (e : Fin n ↪ Fin m)
    {F : Finset (Pattern n)} {L : List (FaceERStep m)} (h : FaceERRefutes (F.image
        (Pattern.lift e)) L)
    (hs : ERLocal s L) :
    ∃ Lp : List (PLine n), PRefutation s (3 * s) F Lp ∧ Lp.length ≤ 2 * F.card + faceERSize L :=
  erDeg_pRefutation hs1 e h (erDegAlong_of_local e h.1 hs)

end ERDepth

end Redundancy
