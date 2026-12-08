import Redundancy.Cnf.LocalDeficit.NearRigidLarge

/-!
# Covered clauses and the local deficit

Covered clauses never fall over the image of a corner that satisfies the clauses near the line, so
the local deficit averaged over corners bounds the uncovered exceptional clauses. Used for the map
bound of Theorem 2.
-/

/-! ## Uncovered exceptional clauses from the local deficit

`A` is a line, `σ` a signed map with moved set `M`. A clause `Q` is
*covered* (`CoveredBy`) if `A ∪ σ*Q` contains a clause `R` of `F`. Covered exceptional
clauses are obstructed at every restriction, so `ObstrBound` needs many **uncovered** ones
(`uncovSet`); `FewCovered` was one way to get them, and it fails for heavy folds.

  - **no mapped clause whose image meets `Z` falls** (its image is a clause meeting `Z`);
  - a mapped clause whose image avoids `Z'` falls for `1/8` of the `w`
    (`eight_mul_card_cover_le`); the others (image meeting `Z'` but not `Z`) form `bdrySet`. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Definitions -/

/-- **The boundary mapped clauses**: the pull-back reads `Z'` but not `Z`. -/
noncomputable def bdrySet (F : Finset (Pattern n)) (σ : LitSubst n) (Z Z' : Finset (Fin n)) :
    Finset (Pattern n) := by
  classical exact (mapCl F σ).filter fun Q =>
    (∃ jb ∈ σ.pull Q.fixed, jb.1 ∈ Z') ∧ ∀ jb ∈ σ.pull Q.fixed, jb.1 ∉ Z

theorem mem_bdrySet {F : Finset (Pattern n)} {σ : LitSubst n} {Z Z' : Finset (Fin n)}
    {Q : Pattern n} : Q ∈ bdrySet F σ Z Z' ↔ Q ∈ mapCl F σ ∧
      (∃ jb ∈ σ.pull Q.fixed, jb.1 ∈ Z') ∧ ∀ jb ∈ σ.pull Q.fixed, jb.1 ∉ Z := by
  classical
  simp [bdrySet]

/-- `w` with the coordinates of `Z` taken from `u`. -/
def fixOn (Z : Finset (Fin n)) (u w : Vertex n) : Vertex n := fun i => if i ∈ Z then u i else w i

/-- **The image of a mapped clause is its pull-back** (three-uniform `F`). -/
theorem exists_eq_pull_of_mapCl {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {σ : LitSubst n} {Q : Pattern n} (hQ : Q ∈ mapCl F σ) :
    ∃ Q' ∈ F, Q'.fixed = σ.pull Q.fixed := by
  obtain ⟨hQF, -, -, -, Q', hQ', hsub⟩ := mem_mapCl.mp hQ
  refine ⟨Q', hQ', eq_of_subset_of_card_le hsub ?_⟩
  rw [fixed_card_eq (h3 Q' hQ')]
  exact (card_pull_le σ Q.fixed).trans (fixed_card_eq (h3 Q hQF)).le

/-! ### Pointwise: covered clauses do not fall near `A` -/

/-! ### The averaged bound -/

theorem card_filter_meet_le {F : Finset (Pattern n)} {Δ : ℕ}
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ) (Z : Finset (Fin n)) :
    (F.filter fun Q => ¬ Disjoint Q.support Z).card ≤ Δ * Z.card := by
  classical
  have hsub : (F.filter fun Q => ¬ Disjoint Q.support Z) ⊆
      Z.biUnion fun x => F.filter fun Q => x ∈ Q.support := by
    intro R hR
    obtain ⟨hRF, hd⟩ := mem_filter.mp hR
    obtain ⟨x, hxR, hxZ⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨x, hxZ, mem_filter.mpr ⟨hRF, hxR⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun x _ => hdeg x).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm]

/-- One mapped clause: `8 · #{w : fixOn w under σ*Q} ≤ 2^n (1 + 8 [Q ∈ bdrySet])`. -/
theorem eight_card_fix_le {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {σ : LitSubst n} {Z Z' : Finset (Fin n)}
    (hZZ' : ∀ R ∈ F, ¬ Disjoint R.support Z → R.support ⊆ Z') {u : Vertex n}
    (huF : ∀ R ∈ F, ¬ Disjoint R.support Z → ¬ R.Covers u) {Q : Pattern n}
    (hQ : Q ∈ mapCl F σ) :
    8 * (univ.filter fun w : Vertex n => ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card ≤
      2 ^ n + 8 * (if Q ∈ bdrySet F σ Z Z' then 2 ^ n else 0) := by
  classical
  obtain ⟨Q', hQ', heq⟩ := exists_eq_pull_of_mapCl h3 hQ
  by_cases hnear : ∃ jb ∈ σ.pull Q.fixed, jb.1 ∈ Z
  · -- the image clause meets `Z`: it is satisfied by `u` on `Z'`, so never lies under `w'`
    have hempty : (univ.filter fun w : Vertex n =>
        ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2) = ∅ := by
      refine filter_eq_empty_iff.mpr fun w _ hw => ?_
      obtain ⟨jb, hjb, hjZ⟩ := hnear
      have hQZ : ¬ Disjoint Q'.support Z := not_disjoint_iff.mpr ⟨jb.1,
        (Pattern.mem_support_iff Q' _).mpr ⟨jb.2, by rw [heq]; exact hjb⟩, hjZ⟩
      refine huF Q' hQ' hQZ fun ib hib => ?_
      have hib' : ib ∈ σ.pull Q.fixed := by rw [← heq]; exact hib
      have hiZ : ib.1 ∈ Z' := hZZ' Q' hQ' hQZ ((Pattern.mem_support_iff Q' _).mpr ⟨ib.2, hib⟩)
      have := hw ib hib'
      simp only [fixOn, if_pos hiZ] at this
      exact this
    rw [hempty, card_empty, mul_zero]; exact Nat.zero_le _
  · push Not at hnear
    by_cases hfar : ∀ jb ∈ σ.pull Q.fixed, jb.1 ∉ Z'
    · have hcongr : (univ.filter fun w : Vertex n =>
          ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2) =
          (univ.filter fun w : Vertex n => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2) := by
        refine filter_congr fun w _ => forall₂_congr fun jb hjb => ?_
        simp only [fixOn, if_neg (hfar jb hjb)]
      rw [hcongr]
      obtain ⟨-, -, -, hC, -⟩ := mem_mapCl.mp hQ
      have h8 := eight_mul_card_cover_le hC (by rw [← heq, fixed_card_eq (h3 Q' hQ')])
      omega
    · push Not at hfar
      have hb : Q ∈ bdrySet F σ Z Z' := mem_bdrySet.mpr ⟨hQ, hfar, hnear⟩
      rw [if_pos hb]
      have : (univ.filter fun w : Vertex n =>
          ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card ≤ 2 ^ n := by
        refine (card_filter_le _ _).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega

end Cnf

end Redundancy
