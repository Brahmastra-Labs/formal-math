import Mathlib
import Redundancy.Xor.KernelClosure

/-!
# Small kernel closures from expansion

When every small set of equations has many unique neighbours, small sets of variables have large
boundaries (`two_mul_card_le_bd`), so every small set lies in a small kernel-closed set
(`exists_small_kernelClosure`). Used for Theorem 5 (narrow
witnesses).
-/

namespace Redundancy

namespace XorKernel

open Finset

variable {α ι : Type*} [Fintype ι] [DecidableEq α]

/-- **Boundary expansion of small variable sets.** -/
theorem two_mul_card_le_bd (V : ι → Finset α) [DecidableEq ι] {R : ℕ}
    (h3 : ∀ u, (V u).card ≤ 3)
    (hlo : ∀ x, 5 ≤ (univ.filter fun u => x ∈ V u).card)
    (hhi : ∀ x, (univ.filter fun u => x ∈ V u).card ≤ 6)
    (hexp : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion V).card)
    (S : Finset α) (hS : 3 * S.card ≤ R) : 2 * S.card ≤ (bd V S).card := by
  classical
  set c : ι → ℕ := fun u => (V u ∩ S).card with hc
  -- incidences
  have hinc : ∑ u, c u = ∑ x ∈ S, (univ.filter fun u => x ∈ V u).card := by
    simp only [hc, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter]
    congr 1
    ext x; simp [and_comm]
  have hlo' : 5 * S.card ≤ ∑ u, c u := by
    rw [hinc]
    calc 5 * S.card = ∑ _x ∈ S, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun x _ => hlo x
  have hhi' : ∑ u, c u ≤ 6 * S.card := by
    rw [hinc]
    calc ∑ x ∈ S, (univ.filter fun u => x ∈ V u).card ≤ ∑ _x ∈ S, 6 := sum_le_sum fun x _ => hhi x
      _ = 6 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
  set E2 := univ.filter fun u => 2 ≤ c u with hE2
  -- split the incidences
  have hsplit : ∑ u, c u = (bd V S).card + ∑ u ∈ E2, c u := by
    have h1 := sum_filter_add_sum_filter_not (univ : Finset ι) (fun u => c u = 1) c
    have h2 : ∑ u ∈ univ.filter (fun u => c u = 1), c u = (bd V S).card := by
      rw [sum_congr rfl fun u hu => (mem_filter.mp hu).2, sum_const, smul_eq_mul, mul_one]
      rfl
    have h3' : ∑ u ∈ univ.filter (fun u => ¬ c u = 1), c u = ∑ u ∈ E2, c u := by
      rw [hE2, sum_filter, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases h0 : c u = 0
      · simp [h0]
      · by_cases h1 : c u = 1
        · simp [h1]
        · rw [if_pos h1, if_pos (by omega)]
    rw [← h1, h2, h3']
  set A := ∑ u ∈ E2, c u with hA
  have hAS : A ≤ 3 * S.card := by
    by_cases hne : E2.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne] at hA
      simp [hA]
    have h2e : 2 * E2.card ≤ A := by
      calc 2 * E2.card = ∑ _u ∈ E2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ A := sum_le_sum fun u hu => (mem_filter.mp hu).2
    have heR : E2.card ≤ R := by omega
    have hx := hexp E2 hne heR
    set Q := ∑ u ∈ E2, (V u \ S).card with hQ
    have hcov : (E2.biUnion V).card ≤ S.card + Q := by
      have hsub : E2.biUnion V ⊆ S ∪ E2.biUnion fun u => V u \ S := by
        intro x hx
        by_cases hxS : x ∈ S
        · exact mem_union_left _ hxS
        · obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
          exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hxu, hxS⟩⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    have hQA : Q + A ≤ 3 * E2.card := by
      rw [hQ, hA, ← sum_add_distrib]
      calc ∑ u ∈ E2, ((V u \ S).card + c u) = ∑ u ∈ E2, (V u).card :=
            sum_congr rfl fun u _ => by rw [hc]; exact card_sdiff_add_card_inter _ _
        _ ≤ ∑ _u ∈ E2, 3 := sum_le_sum fun u _ => h3 u
        _ = 3 * E2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  omega

/-- **Small kernel closures.** Under the hypotheses of `two_mul_card_le_bd`, every set `X` with
`6|X| + 2r ≤ 2⌊R/3⌋` lies in an `r`-kernel-closed set of at most `3|X|` variables. -/
theorem exists_small_kernelClosure [Fintype α] (V : ι → Finset α) [DecidableEq ι] {R : ℕ}
    (h3 : ∀ u, (V u).card ≤ 3)
    (hlo : ∀ x, 5 ≤ (univ.filter fun u => x ∈ V u).card)
    (hhi : ∀ x, (univ.filter fun u => x ∈ V u).card ≤ 6)
    (hexp : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion V).card)
    (X : Finset α) (r : ℕ) (hroom : 6 * X.card + 2 * r ≤ 2 * (R / 3)) :
    ∃ Y : Finset α, X ⊆ Y ∧ KernelClosed V Y r ∧ Y.card ≤ 3 * X.card := by
  have hexp' : ∀ S : Finset α, S.card ≤ R / 3 → 2 * S.card ≤ (bd V S).card := fun S hS =>
    two_mul_card_le_bd V h3 hlo hhi hexp S (by omega)
  have hbd := card_bd_le V hhi X
  obtain ⟨Y, hXY, hY, hc⟩ := exists_kernelClosure V (r := r) (by norm_num : 0 < 2) hexp' X (by
      omega)
    (by omega)
  exact ⟨Y, hXY, hY, by omega⟩

end XorKernel

end Redundancy
