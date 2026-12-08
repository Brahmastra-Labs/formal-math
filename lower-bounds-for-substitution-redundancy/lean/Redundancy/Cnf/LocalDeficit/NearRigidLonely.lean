import Redundancy.Cnf.LocalDeficit.NearRigidLarge

/-!
# Local deficit from lonely clauses

For sets of moderate size the local deficit follows deterministically from lonely clauses with a
random boundary, under pair sparsity, balanced signs and occurrence sparsity. Used for Theorem 2.
-/

/-! ## Lonely clauses with a random boundary

Fix `M` and a moved variable `x ∈ M`. A clause is **lonely at `x`** if `x`
is its only variable in `M`. Write `Lb` for the lonely clauses with `(x, b)` among their
literals, and `out Q` for the two literals of `Q` off `x`.

* If the recolouring `v = V w` puts `x = b`, every `Q ∈ Lb` with `w` under `out Q` lies over `v`
  (`covers_of_lonely`): the variables of `out Q` are off `M`, where `v = w`.
* For `Q⁺ ∈ L_true` and `Q⁻ ∈ L_false` the four literals of `out Q⁺ ∪ out Q⁻` lie on distinct
  variables (pair sparsity), so a `1/16` fraction of corners `w` lie under both
  (`card_cover_two_ge`).

**Constants.** `γ = 1` per moved variable needs `h ≥ 16 + C + Σδ/T`. For the layered model
`h = P`, so `P ≥ 17 + C` up to deletions. In general the bound is `γ = (h − C)/16 − Σδ/(16T)`,
linear in `h = P`.

* a constant `C ≤ P − 16 − 3D/T`, where `D` bounds the deleted positions and `T` is the
  threshold;
* a radius `t_max + 1 ≥ c · 3N`, with `c` meeting the sign side condition .

Up to the expansion radius it already holds with `C = 3`
(`occSparse_of_nrHyp`: `5/3` expansion up to `R` gives `OccSparse F 3 (R / Δ)`). What is needed
beyond that is the extension from `R/Δ` to a constant fraction of `n` with `C` sublinear in `P`.
For a random 3-uniform hypergraph the first moment over `M` is
`(e n/t)^t · (c' P t/(C n))^{C t/2}`, so it suffices that `t/n` is at most a constant depending on
`C/P`. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-- **Occurrence sparsity up to `t_max`.** -/
def OccSparse (F : Finset (Pattern n)) (C tmax : ℕ) : Prop :=
  ∀ M : Finset (Fin n), M.card ≤ tmax →
    ∑ Q ∈ F.filter (fun Q => 2 ≤ (Q.support ∩ M).card), (Q.support ∩ M).card ≤ C * M.card

/-- The lonely clauses at `x` with the literal `(x, b)`. -/
def lonelyB (F : Finset (Pattern n)) (M : Finset (Fin n)) (x : Fin n) (b : Bool) :
    Finset (Pattern n) :=
  F.filter fun Q => (x, b) ∈ Q.fixed ∧ Q.support ∩ M = {x}

/-- The literals of `Q` off `x`. -/
def outL (Q : Pattern n) (x : Fin n) : Finset (Fin n × Bool) := Q.fixed.filter fun ib => ib.1 ≠ x

/-- `w` lies under the literals `s`. -/
def Under (s : Finset (Fin n × Bool)) (w : Vertex n) : Prop := ∀ ib ∈ s, w ib.1 = ib.2

instance (s : Finset (Fin n × Bool)) (w : Vertex n) : Decidable (Under s w) := by
  unfold Under; infer_instance

/-- `Y_b(w)`: lonely clauses with `(x, b)` whose outside lies over `w`. -/
def yB (F : Finset (Pattern n)) (M : Finset (Fin n)) (x : Fin n) (b : Bool) (w : Vertex n) : ℕ :=
  ((lonelyB F M x b).filter fun Q => Under (outL Q x) w).card

/-- **A lonely clause is covered by the recolouring** when `w` lies under its outside. -/
theorem covers_of_lonely {F : Finset (Pattern n)} {M : Finset (Fin n)} {x : Fin n} {b : Bool}
    {Q : Pattern n} (hQ : Q ∈ lonelyB F M x b) {w v : Vertex n} (hv : ∀ i ∉ M, v i = w i)
    (hvx : v x = b) (hw : Under (outL Q x) w) : Q.Covers v := by
  obtain ⟨-, hxb, hone⟩ := mem_filter.mp hQ
  rintro ⟨i, c⟩ hic
  by_cases hix : i = x
  · subst hix
    have : c = b := by
      by_contra hne
      cases c <;> cases b
      · exact hne rfl
      · exact Q.consistent i ⟨hxb, hic⟩
      · exact Q.consistent i ⟨hic, hxb⟩
      · exact hne rfl
    rw [this]; exact hvx
  · have hiM : i ∉ M := by
      intro hiM
      have : i ∈ Q.support ∩ M := mem_inter.mpr ⟨(Pattern.mem_support_iff Q i).mpr ⟨c, hic⟩, hiM⟩
      rw [hone] at this
      exact hix (mem_singleton.mp this)
    rw [hv i hiM]
    exact hw (i, c) (mem_filter.mpr ⟨hic, hix⟩)

/-- **Corners under a consistent set of at most four literals**: at least `2^{n−4}`. -/
theorem card_under_ge {s : Finset (Fin n × Bool)} (hs : ¬ Contra s) (h4 : s.card ≤ 4) :
    2 ^ (n - 4) ≤ ((univ : Finset (Vertex n)).filter fun w => Under s w).card := by
  set P := ofLits s hs
  have hv : ((univ : Finset (Vertex n)).filter fun w => Under s w) = P.vertices := rfl
  rw [hv, P.card_vertices]
  unfold Pattern.kraft
  have hw : P.width = s.card := rfl
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem card_outL_le {Q : Pattern n} (h3 : Q.support.card = 3) {x : Fin n} {b : Bool}
    (hx : (x, b) ∈ Q.fixed) : (outL Q x).card ≤ 2 := by
  have h1 : outL Q x ⊆ Q.fixed.erase (x, b) := by
    intro ib hib
    obtain ⟨hib, hne⟩ := mem_filter.mp hib
    exact mem_erase.mpr ⟨fun h => hne (by rw [h]), hib⟩
  have := card_le_card h1
  rw [card_erase_of_mem hx, fixed_card_eq h3] at this
  exact this

/-- **Two lonely clauses of opposite signs at `x`**: their outsides are on four distinct
variables, so at least `2^{n−4}` corners lie under both. -/
theorem card_cover_two_ge {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    {M : Finset (Fin n)} {x : Fin n} {Q₁ Q₂ : Pattern n} (h1 : Q₁ ∈ lonelyB F M x true)
    (h2 : Q₂ ∈ lonelyB F M x false) :
    2 ^ (n - 4) ≤ ((univ : Finset (Vertex n)).filter fun w =>
      Under (outL Q₁ x) w ∧ Under (outL Q₂ x) w).card := by
  obtain ⟨hF1, hx1, -⟩ := mem_filter.mp h1
  obtain ⟨hF2, hx2, -⟩ := mem_filter.mp h2
  have hne : Q₁ ≠ Q₂ := by
    rintro rfl
    exact Q₁.consistent x ⟨hx1, hx2⟩
  have hcon : ¬ Contra (outL Q₁ x ∪ outL Q₂ x) := by
    rintro ⟨i, hi1, hi2⟩
    have key : ∀ c c', (i, c) ∈ outL Q₁ x → (i, c') ∈ outL Q₂ x → False := by
      intro c c' hc hc'
      obtain ⟨hc, hix⟩ := mem_filter.mp hc
      obtain ⟨hc', -⟩ := mem_filter.mp hc'
      have hsub : ({x, i} : Finset (Fin n)) ⊆ Q₁.support ∩ Q₂.support := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(Pattern.mem_support_iff _ _).mpr ⟨true, hx1⟩,
            (Pattern.mem_support_iff _ _).mpr ⟨false, hx2⟩⟩
        · rw [mem_singleton.mp hz]
          exact mem_inter.mpr ⟨(Pattern.mem_support_iff _ _).mpr ⟨c, hc⟩,
            (Pattern.mem_support_iff _ _).mpr ⟨c', hc'⟩⟩
      have := card_le_card hsub
      rw [card_pair (Ne.symm hix)] at this
      have := hpair Q₁ hF1 Q₂ hF2 hne
      omega
    rcases mem_union.mp hi1 with hi1 | hi1 <;> rcases mem_union.mp hi2 with hi2 | hi2
    · exact Q₁.consistent i ⟨(mem_filter.mp hi1).1, (mem_filter.mp hi2).1⟩
    · exact key _ _ hi1 hi2
    · exact key _ _ hi2 hi1
    · exact Q₂.consistent i ⟨(mem_filter.mp hi1).1, (mem_filter.mp hi2).1⟩
  have hc4 : (outL Q₁ x ∪ outL Q₂ x).card ≤ 4 :=
    (card_union_le _ _).trans (by
      have := card_outL_le (h3 Q₁ hF1) hx1
      have := card_outL_le (h3 Q₂ hF2) hx2
      omega)
  refine (card_under_ge hcon hc4).trans (card_le_card fun w hw => ?_)
  have hw' := (mem_filter.mp hw).2
  exact mem_filter.mpr ⟨mem_univ _, fun ib hib => hw' ib (mem_union_left _ hib),
    fun ib hib => hw' ib (mem_union_right _ hib)⟩

/-- **The covered lonely clauses of distinct variables are distinct**, and all of them are
counted by `touchCov`. -/
theorem sum_min_le_touchCov (F : Finset (Pattern n)) (M : Finset (Fin n)) (V : Vertex n → Vertex n)
    (hV : LocalRecolor M V) (w : Vertex n) :
    ∑ x ∈ M, min (yB F M x true w) (yB F M x false w) ≤ touchCov F M (V w) := by
  classical
  let S : Fin n → Finset (Pattern n) := fun x =>
    (lonelyB F M x (V w x)).filter fun Q => Under (outL Q x) w
  have hle : ∀ x ∈ M, min (yB F M x true w) (yB F M x false w) ≤ (S x).card := by
    intro x _
    cases h : V w x
    · simp only [S, h]; exact min_le_right _ _
    · simp only [S, h]; exact min_le_left _ _
  have hdisj : (M : Set (Fin n)).PairwiseDisjoint S := by
    intro x _ x' _ hxx'
    simp only [Function.onFun]
    refine disjoint_left.mpr fun Q h1 h2 => hxx' ?_
    have e1 := (mem_filter.mp (mem_filter.mp h1).1).2.2
    have e2 := (mem_filter.mp (mem_filter.mp h2).1).2.2
    exact singleton_injective (e1.symm.trans e2)
  have hsub : M.biUnion S ⊆ F.filter fun Q => ¬ Disjoint Q.support M ∧ Q.Covers (V w) := by
    intro Q hQ
    obtain ⟨x, hxM, hQx⟩ := mem_biUnion.mp hQ
    obtain ⟨hQl, hu⟩ := mem_filter.mp hQx
    obtain ⟨hQF, -, hone⟩ := mem_filter.mp hQl
    refine mem_filter.mpr ⟨hQF, fun hd => ?_, covers_of_lonely hQl (hV w) rfl hu⟩
    have : x ∈ Q.support ∩ M := by rw [hone]; exact mem_singleton_self x
    exact disjoint_left.mp hd (mem_inter.mp this).1 (mem_inter.mp this).2
  calc ∑ x ∈ M, min (yB F M x true w) (yB F M x false w) ≤ ∑ x ∈ M, (S x).card := sum_le_sum hle
    _ = (M.biUnion S).card := (card_biUnion hdisj).symm
    _ ≤ touchCov F M (V w) := card_le_card hsub

/-- **Lonely clauses with a given sign**: at least `h − δ x − a_x`. -/
theorem card_lonely_ge {F : Finset (Pattern n)} {h : ℕ} {δ : Fin n → ℕ}
    (hbal : ∀ (x : Fin n) (b : Bool), h ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card + δ x)
    (M : Finset (Fin n)) {x : Fin n} (hx : x ∈ M) (b : Bool) :
    h ≤ (lonelyB F M x b).card +
      (F.filter fun Q => x ∈ Q.support ∧ 2 ≤ (Q.support ∩ M).card).card + δ x := by
  classical
  refine (hbal x b).trans (Nat.add_le_add_right
    ((card_le_card fun Q hQ => ?_).trans (card_union_le _ _)) _)
  obtain ⟨hQF, hxb⟩ := mem_filter.mp hQ
  have hxQ : x ∈ Q.support := (Pattern.mem_support_iff Q x).mpr ⟨b, hxb⟩
  by_cases h2 : 2 ≤ (Q.support ∩ M).card
  · exact mem_union_right _ (mem_filter.mpr ⟨hQF, hxQ, h2⟩)
  · have hxQM : x ∈ Q.support ∩ M := mem_inter.mpr ⟨hxQ, hx⟩
    refine mem_union_left _ (mem_filter.mpr ⟨hQF, hxb, ?_⟩)
    refine eq_singleton_iff_unique_mem.mpr ⟨hxQM, fun z hz => ?_⟩
    by_contra hzx
    have : ({x, z} : Finset (Fin n)) ⊆ Q.support ∩ M := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hxQM
      · rw [mem_singleton.mp hu]; exact hz
    have := card_le_card this
    rw [card_pair (Ne.symm hzx)] at this
    omega

/-- **Gluing the two regimes.** -/
theorem localDeficit_combine {F : Finset (Pattern n)} {γn γd T tmax : ℕ}
    (hsmall : ∀ M : Finset (Fin n), T ≤ M.card → M.card ≤ tmax → ∀ V : Vertex n → Vertex n,
      LocalRecolor M V → γn * M.card * 2 ^ n ≤ γd * ∑ w, touchCov F M (V w))
    (hlarge : LocalDeficit F γn γd (tmax + 1)) : LocalDeficit F γn γd T := by
  intro M hTM V hV
  by_cases hM : M.card ≤ tmax
  · exact hsmall M hTM hM V hV
  · exact hlarge M (by omega) V hV

end Cnf

end Redundancy
