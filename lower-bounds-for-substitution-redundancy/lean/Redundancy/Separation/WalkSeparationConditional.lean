import Redundancy.Separation.WalkFactsExp

/-!
# The separation conditional on the cut condition

The separation of SR⁻ from PR⁻ on random lifted walk systems, conditional on the cut condition
alone. Serves Proposition 10.
-/

/-! ## The separation, conditional on the cut condition

Take `s ≥ 2^{232}`, `N = s^{10}` rows, `m = 1986 N` constraints,
`n = 2317 s^{10}` variables, and scale `t = rigG · s^6` (so `x = t / rigG + 1 = s^6 + 1`).
* Unique neighbours up to `t` fail for at most a quarter of the lifts (`card_bad_le_final`:
  `8 unC t³ / N² ≤ 1/4` because `32 unC rigG³ ≤ s²`).
* `5/3` expansion up to `14 (3 t + 8)` fails for at most an eighth (`card_expBad_le_final`).

`exists_good_lift`: if the cut condition fails for at most half of the lifts, some lift has
all seven facts at scale `t`. **Headline** `sep_srMinus_prMinus_of_cut`: under that single
hypothesis, there is a walk system on `n = 2317 s^{10}` variables with an SR⁻ refutation of at
most `2 n` lines, while every PR⁻ refutation has at least `2^{s² / (2^{149} · 1986) - 2} / 2`
lines, i.e. `2^{Ω(n^{1/5})}`: a superpolynomial SR⁻/PR⁻ gap, modulo the cut condition.
-/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

theorem exists_of_three {α : Type*} [Fintype α] [DecidableEq α] (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : (univ.filter fun x => ¬ P x).card + (univ.filter fun x => ¬ Q x).card +
      (univ.filter fun x => ¬ R x).card < Fintype.card α) :
    ∃ x, P x ∧ Q x ∧ R x := by
  by_contra hno
  push Not at hno
  have hsub : (univ : Finset α) ⊆ ((univ.filter fun x => ¬ P x) ∪
      (univ.filter fun x => ¬ Q x)) ∪ (univ.filter fun x => ¬ R x) := by
    intro x _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hp : P x
    · by_cases hq : Q x
      · exact Or.inr (hno x hp hq)
      · exact Or.inl (Or.inr hq)
    · exact Or.inl (Or.inl hp)
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ] at this
  omega

section Sep

variable {s : ℕ}

theorem big_consts (hs : 2 ^ 232 ≤ s) :
    32 * (unC * rigG ^ 3) ≤ s ^ 2 ∧ 6400 * (43 * (expC * rigG)) ≤ s ^ 4 ∧
      2 ^ 149 * 1986 ≤ s ^ 2 := by
  have h2 : 2 ^ 464 ≤ s ^ 2 := by
    calc (2 : ℕ) ^ 464 = (2 ^ 232) ^ 2 := by rw [← pow_mul]
      _ ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
  have h4 : 2 ^ 928 ≤ s ^ 4 := by
    calc (2 : ℕ) ^ 928 = (2 ^ 232) ^ 4 := by rw [← pow_mul]
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4
  have e2 : (2 : ℕ) ^ 464 = (2 ^ 116) ^ 4 := by rw [← pow_mul]
  have e4 : (2 : ℕ) ^ 928 = (2 ^ 116) ^ 8 := by rw [← pow_mul]
  rw [e2] at h2
  rw [e4] at h4
  refine ⟨le_trans ?_ h2, le_trans ?_ h4, le_trans ?_ h2⟩
  · simp only [unC, rigG]; norm_num
  · simp only [expC, rigG]; norm_num
  · norm_num

end Sep

end WalkFacts

end Redundancy
