import Redundancy.Xor.Tight

/-!
# Deletion against no deletion on 3-XOR

Every unsatisfiable 3-XOR system has a polynomial refutation with deletion and one-literal
witnesses, while some 3-XOR systems need exponentially many lines in SR⁻ without deletion. Serves
Theorem 6 and the comparison with Theorem 1.
-/

/-! ## The Buss–Thapen 3-XOR question: a dichotomy

Buss and Thapen (LMCS 2021, arXiv 1909.00520) ask whether SPR⁻, DSPR⁻,
or even DSR⁻ has polynomial-size refutations of every unsatisfiable 3-XOR principle. -/

namespace Redundancy

namespace XorDichotomy

open Finset DeletionLemmas DRATGlobal DRATTight XorRigidity NearAutomorphism RandomXor Cnf

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The two encodings of the 3-XOR CNF of a parity system agree. -/
theorem board_eq_boardFaces (T : ParityBoard n ι) : board T = boardFaces T := by
  ext P
  rw [mem_board]
  simp only [boardFaces, ParityBoard.blockers, mem_image, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨u, B, hB, rfl⟩; exact ⟨B, ⟨u, hB⟩, rfl⟩
  · rintro ⟨B, ⟨u, hB⟩, rfl⟩; exact ⟨u, B, hB, rfl⟩

theorem pattern_fixed_injective : Function.Injective (Pattern.fixed : Pattern n → _) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases h
  rfl

omit [DecidableEq ι] in
/-- **The 3-XOR CNF is small**: at most `(2n)³` faces. -/
theorem card_boardFaces_le (T : ParityBoard n ι) : (boardFaces T).card ≤ (2 * n) ^ 3 := by
  classical
  have hsub : (boardFaces T).image Pattern.fixed ⊆
      (univ : Finset (Fin n × Bool)).powersetCard 3 := by
    intro s hs
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hs
    obtain ⟨B, -, rfl⟩ := mem_image.mp hP
    exact mem_powersetCard.mpr ⟨subset_univ _, B.toPattern_width⟩
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ pattern_fixed_injective, card_powersetCard, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  calc (boardFaces T).card ≤ (n * 2).choose 3 := h1
    _ ≤ (n * 2) ^ 3 := Nat.choose_le_pow _ _
    _ = (2 * n) ^ 3 := by rw [mul_comm]

/-- One constraint for each face: a set `R` of at most `|F|` constraints whose faces are all
the faces. -/
theorem exists_rep (T : ParityBoard n ι) :
    ∃ R : Finset ι, R.card ≤ (boardFaces T).card ∧ subFaces T R = boardFaces T := by
  classical
  have hgen : ∀ P ∈ boardFaces T, ∃ u, P ∈ (T.group u).image Blocker.toPattern := by
    intro P hP
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hP
    obtain ⟨u, -, hu⟩ := mem_biUnion.mp hB
    exact ⟨u, mem_image_of_mem _ hu⟩
  let g : boardFaces T → ι := fun P => Classical.choose (hgen P.1 P.2)
  refine ⟨univ.image g, card_image_le.trans (by simp), ?_⟩
  apply Subset.antisymm (subFaces_subset T _)
  intro P hP
  have hg := Classical.choose_spec (hgen P hP)
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hg
  exact mem_image.mpr ⟨B, mem_biUnion.mpr ⟨g ⟨_, hP⟩, mem_image_of_mem _ (mem_univ _), hB⟩, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A tight set of constraints inside any unsatisfiable set `R` of constraints. -/
theorem exists_tightBoard_subset (T : ParityBoard n ι) {R : Finset ι}
    (h : patternHoles (subFaces T R) = ∅) : ∃ D ⊆ R, TightBoard T D := by
  classical
  have hne : (R.powerset.filter fun D => patternHoles (subFaces T D) = ∅).Nonempty :=
    ⟨R, mem_filter.mpr ⟨mem_powerset_self _, h⟩⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image _ Finset.card hne
  rw [mem_filter, mem_powerset] at hD
  refine ⟨D, hD.1, hD.2, fun D' hD' hD'0 => ?_⟩
  have := hmin D' (mem_filter.mpr ⟨mem_powerset.mpr (hD'.subset.trans hD.1), hD'0⟩)
  exact absurd (card_lt_card hD') (not_lt.mpr this)

/-- **Every unsatisfiable 3-XOR CNF has a deletion refutation polynomial in its size**: at most
`|F| + 2^23 (|F| + 1)²` steps, `F` the faces of the system. -/
theorem xor3_dratMinus_poly_faces (T : ParityBoard n ι) (h : patternHoles (boardFaces T) = ∅) :
    ∃ G k, DelChecked OneLitOrId (boardFaces T) G k ∧ Pattern.empty n ∈ G ∧
      k ≤ (boardFaces T).card + 2 ^ 23 * ((boardFaces T).card + 1) ^ 2 := by
  obtain ⟨R, hRc, hR⟩ := exists_rep T
  obtain ⟨D, hDR, hD⟩ := exists_tightBoard_subset T (R := R) (by rwa [hR])
  obtain ⟨H, k, hH, href, hk⟩ := XorTight.xorTight n ι T D hD
  have hsub : subFaces T D ⊆ boardFaces T := subFaces_subset T D
  have h₀ : DelChecked OneLitOrId (boardFaces T) (subFaces T D)
      (0 + (boardFaces T \ subFaces T D).card) := by
    have h := (DelChecked.start (S := OneLitOrId) (base := boardFaces T)).sdiff
      (boardFaces T \ subFaces T D)
    rwa [Finset.sdiff_sdiff_eq_self hsub] at h
  have h1 := card_le_card (sdiff_subset (s := boardFaces T) (t := subFaces T D))
  have h2 : 2 ^ 23 * (D.card + 1) ^ 2 ≤ 2 ^ 23 * ((boardFaces T).card + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := card_le_card hDR; omega) _)
  exact ⟨H, _, h₀.trans hH, href, by omega⟩

/-- The deletion bound in terms of the number of variables. -/
theorem xor3_dratMinus_poly_n (T : ParityBoard n ι) (h : patternHoles (boardFaces T) = ∅) :
    ∃ G k, DelChecked OneLitOrId (boardFaces T) G k ∧ Pattern.empty n ∈ G ∧
      k ≤ (2 * n) ^ 3 + 2 ^ 23 * ((2 * n) ^ 3 + 1) ^ 2 := by
  obtain ⟨G, k, hG, href, hk⟩ := xor3_dratMinus_poly_faces T h
  have hF := card_boardFaces_le T
  have : 2 ^ 23 * ((boardFaces T).card + 1) ^ 2 ≤ 2 ^ 23 * ((2 * n) ^ 3 + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact ⟨G, k, hG, href, by omega⟩

end XorDichotomy

end Redundancy
