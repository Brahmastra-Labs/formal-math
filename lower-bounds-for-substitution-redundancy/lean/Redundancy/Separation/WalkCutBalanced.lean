import Redundancy.Separation.WalkCutSmall

/-!
# Balanced label unions

Label unions with few runs and a balanced class. Serves Proposition 10.
-/

/-! ## Few runs and a balanced class

Let `k₀ = ⌊N / 1000⌋`. If a label union has at most `k₀` runs and one
class holding between `1/500` and `499/500` of the rows, then (classes differ by at most
`ρ` rows) every class holds between `k₀` and `N - k₀` rows, so each of the `1655` random
classes costs a factor `C(N, k₀) ≥ 1000^{k₀}`, while there are at most
`(k₀ + 1) C(2m, k₀)² ≤ 2^{51 k₀}` such sets.
* `card_Fev_le_B`: if `B ≤ C(N, κ_i)` for every class then `|Fev Q| B^{1655} ≤ (N!)^{1986}`.
* `sum_unif_le`: these label unions carry at most `2^{-10}` of the first moment. -/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

theorem card_lt331 : (univ.filter fun j : Fin 1986 => j.val < 331).card = 331 := by
  have h := sum_rep (fun _ => 1)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

theorem card_ge331 : (univ.filter fun j : Fin 1986 => ¬ j.val < 331).card = 1655 := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 1986)))
    (fun j : Fin 1986 => j.val < 331)
  rw [card_lt331, card_univ, Fintype.card_fin] at this
  omega

section Bal

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

/-- **`|Fev Q| B^{1655} ≤ (N!)^{1986}`** when every class has `B ≤ C(N, κ_i)`. -/
theorem card_Fev_le_B (Q : Finset (Fin (ℓ + 2))) {B : ℕ}
    (hB : ∀ i, B ≤ N.choose (rows hM Q i).card) :
    (Fev hM Q).card * B ^ 1655 ≤ N.factorial ^ 1986 := by
  rw [Fev, Fintype.card_piFinset]
  have hle : ∀ i, (if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
      univ.filter fun σ : Equiv.Perm (Fin N) =>
        (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card *
        (if i.val < 331 then 1 else B) ≤ N.factorial := by
    intro i
    by_cases hi : i.val < 331
    · simp only [if_pos hi, mul_one, card_univ, Fintype.card_perm, Fintype.card_fin, le_refl]
    · simp only [if_neg hi]
      have hj : (rows hM Q i).card ≤ N := (card_le_univ _).trans (Fintype.card_fin N).le
      have e := Nat.choose_mul_factorial_mul_factorial hj
      calc (univ.filter fun σ : Equiv.Perm (Fin N) =>
            (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card * B
          ≤ (rows hM Q i).card.factorial * (N - (rows hM Q i).card).factorial *
              N.choose (rows hM Q i).card :=
            Nat.mul_le_mul (card_perm_map_le _ _) (hB i)
        _ = N.factorial := by rw [← e]; ring
  have hw : ∏ i : Fin 1986, (if i.val < 331 then 1 else B) = B ^ 1655 := by
    rw [prod_ite, prod_const_one, one_mul, prod_const, card_ge331]
  rw [← hw, ← prod_mul_distrib]
  calc ∏ i, ((if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
          univ.filter fun σ : Equiv.Perm (Fin N) =>
            (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card *
          (if i.val < 331 then 1 else B))
      ≤ ∏ _i : Fin 1986, N.factorial := prod_le_prod' fun i _ => hle i
    _ = N.factorial ^ 1986 := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The label unions with few runs and a balanced class. -/
def unifCut (t : ℕ) : Finset (Finset (Fin (ℓ + 2))) :=
  (midCut t).filter fun Q => 1000 * (ends Q).card ≤ N ∧
    ∃ i, N < 500 * (rows hM Q i).card ∧ N < 500 * (N - (rows hM Q i).card)

theorem choose_le_of_mem (k0 κ : ℕ) (h1 : k0 ≤ κ) (h2 : k0 ≤ N - κ) (hκ : κ ≤ N) :
    N.choose k0 ≤ N.choose κ := by
  rcases le_or_gt κ (N / 2) with h | h
  · exact choose_le_choose_of_le_half h1 h
  · rw [← Nat.choose_symm hκ]
    exact choose_le_choose_of_le_half h2 (by omega)

theorem unif_count (k0 : ℕ) :
    (univ.filter fun Q : Finset (Fin (ℓ + 2)) => Q ≠ univ ∧ (ends Q).card ≤ k0).card ≤
      (k0 + 1) * ((2 * (ℓ + 2)).choose k0) ^ 2 ∨ ℓ + 2 < k0 := by
  rcases Nat.lt_or_ge (ℓ + 2) k0 with h | h
  · exact Or.inr h
  left
  have hsub : (univ.filter fun Q : Finset (Fin (ℓ + 2)) => Q ≠ univ ∧ (ends Q).card ≤ k0) ⊆
      (range (k0 + 1)).biUnion fun ρ => univ.filter fun A : Finset (Fin (ℓ + 2)) =>
        A ≠ univ ∧ A.card ≤ ℓ + 2 ∧ (starts A).card = ρ := by
    intro Q hQ
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hQ
    rw [mem_biUnion]
    refine ⟨(starts Q).card, mem_range.mpr (by rw [card_starts]; omega),
      mem_filter.mpr ⟨mem_univ _, h1, ?_, rfl⟩⟩
    have := card_le_univ Q; rwa [Fintype.card_fin] at this
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ ρ ∈ range (k0 + 1), (univ.filter fun A : Finset (Fin (ℓ + 2)) =>
        A ≠ univ ∧ A.card ≤ ℓ + 2 ∧ (starts A).card = ρ).card
      ≤ ∑ _ρ ∈ range (k0 + 1), ((2 * (ℓ + 2)).choose k0) ^ 2 := by
        refine sum_le_sum fun ρ hρ => (card_runs_le (ℓ + 2) ρ).trans ?_
        have hρ' := mem_range.mp hρ
        have e1 : (ℓ + 2).choose ρ ≤ (2 * (ℓ + 2)).choose k0 :=
          (Nat.choose_le_choose ρ (by omega)).trans
            (choose_le_choose_of_le_half (by omega) (by omega))
        have e2 : (ℓ + 2 + ρ).choose ρ ≤ (2 * (ℓ + 2)).choose k0 :=
          (Nat.choose_le_choose ρ (by omega)).trans
            (choose_le_choose_of_le_half (by omega) (by omega))
        rw [sq]
        exact Nat.mul_le_mul e1 e2
    _ = (k0 + 1) * ((2 * (ℓ + 2)).choose k0) ^ 2 := by
        rw [sum_const, card_range, smul_eq_mul]

/-- The numeric side: `2^{10} (k₀ + 1) C(2m, k₀)² ≤ C(N, k₀)^n` for `n ≥ 7`. -/
theorem unif_numeric {N k0 n : ℕ} (hk1 : 1 ≤ k0) (h1 : 1000 * k0 ≤ N) (h2 : N ≤ 2000 * k0)
    (hn : 7 ≤ n) :
    2 ^ 10 * ((k0 + 1) * ((2 * (1986 * N)).choose k0) ^ 2) ≤ (N.choose k0) ^ n := by
  have hkpos : 0 < k0 ^ k0 := by positivity
  have hB : 1000 ^ k0 ≤ N.choose k0 := by
    have h1' := pow_le_pow_mul_choose (N := N) (j := k0) (by omega)
    have h2' : (1000 * k0) ^ k0 ≤ N ^ k0 := Nat.pow_le_pow_left h1 _
    rw [mul_pow] at h2'
    have : 1000 ^ k0 * k0 ^ k0 ≤ N.choose k0 * k0 ^ k0 := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hkpos
  have hC : (2 * (1986 * N)).choose k0 ≤ (2 ^ 25) ^ k0 := by
    have h1' := choose_mul_fact_le (2 * (1986 * N)) k0
    have h2' := fact_pow_le k0
    have h3 : (2 * (1986 * N)).choose k0 * k0 ^ k0 ≤ (2 ^ 25 * k0) ^ k0 := by
      calc (2 * (1986 * N)).choose k0 * k0 ^ k0
          ≤ (2 * (1986 * N)).choose k0 * (3 ^ k0 * k0.factorial) := Nat.mul_le_mul_left _ h2'
        _ = 3 ^ k0 * ((2 * (1986 * N)).choose k0 * k0.factorial) := by ring
        _ ≤ 3 ^ k0 * (2 * (1986 * N)) ^ k0 := Nat.mul_le_mul_left _ h1'
        _ = (3 * (2 * (1986 * N))) ^ k0 := (mul_pow 3 (2 * (1986 * N)) k0).symm
        _ ≤ (2 ^ 25 * k0) ^ k0 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at h3
    exact Nat.le_of_mul_le_mul_right h3 hkpos
  have hk2 : k0 + 1 ≤ 2 ^ k0 := Nat.lt_two_pow_self
  calc 2 ^ 10 * ((k0 + 1) * ((2 * (1986 * N)).choose k0) ^ 2)
      ≤ 2 ^ 10 * (2 ^ k0 * ((2 ^ 25) ^ k0) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hk2 (Nat.pow_le_pow_left hC 2))
    _ = 2 ^ (10 + 51 * k0) := by
        rw [show 10 + 51 * k0 = 10 + k0 + 25 * k0 * 2 by ring, pow_add, pow_add, pow_mul, pow_mul]
        ring
    _ ≤ 2 ^ (9 * (n * k0)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    _ = (2 ^ 9) ^ (n * k0) := by rw [← pow_mul]
    _ ≤ 1000 ^ (n * k0) := Nat.pow_le_pow_left (by norm_num) _
    _ = (1000 ^ k0) ^ n := by rw [← pow_mul, mul_comm]
    _ ≤ (N.choose k0) ^ n := Nat.pow_le_pow_left hB _

/-- **Few runs and a balanced class carry at most `2^{-10}` of the first moment.** -/
theorem sum_unif_le (hN : 1000 ≤ N) (t : ℕ) :
    2 ^ 10 * ∑ Q ∈ unifCut hM t, (Fev hM Q).card ≤ N.factorial ^ 1986 := by
  have hBpos : 0 < N.choose (N / 1000) := Nat.choose_pos (by omega)
  -- each set has `|Fev Q| B^{1655} ≤ F`
  have hone : ∀ Q ∈ unifCut hM t,
      (Fev hM Q).card * (N.choose (N / 1000)) ^ 1655 ≤ N.factorial ^ 1986 := by
    intro Q hQ
    by_cases hF : (Fev hM Q).card = 0
    · rw [hF, zero_mul]; exact Nat.zero_le _
    obtain ⟨-, h1, i, hi1, hi2⟩ := mem_filter.mp hQ
    refine card_Fev_le_B hM Q fun j => ?_
    have hij := card_rows_le_add hM Q i j
    have hji := card_rows_le_add hM Q j i
    have hjN : (rows hM Q j).card ≤ N := by
      have := card_le_univ (rows hM Q j); rwa [Fintype.card_fin] at this
    have hiN : (rows hM Q i).card ≤ N := by
      have := card_le_univ (rows hM Q i); rwa [Fintype.card_fin] at this
    exact choose_le_of_mem (N / 1000) _ (by omega) (by omega) hjN
  -- the count
  have hcount : (unifCut hM t).card ≤
      (N / 1000 + 1) * ((2 * (ℓ + 2)).choose (N / 1000)) ^ 2 := by
    rcases unif_count (ℓ := ℓ) (N / 1000) with h | h
    · refine (card_le_card fun Q hQ => ?_).trans h
      obtain ⟨hQm, h1, -⟩ := mem_filter.mp hQ
      obtain ⟨hQc, hm1, hm2⟩ := mem_filter.mp hQm
      refine mem_filter.mpr ⟨mem_univ _, fun hu => ?_, by omega⟩
      rw [hu, card_univ, Fintype.card_fin] at hm2
      omega
    · omega
  have hnum : 2 ^ 10 * ((N / 1000 + 1) * ((2 * (ℓ + 2)).choose (N / 1000)) ^ 2) ≤
      (N.choose (N / 1000)) ^ 1655 := by
    rw [hM]
    exact unif_numeric (by omega) (by omega) (by omega) (by norm_num)
  have hsum : (∑ Q ∈ unifCut hM t, (Fev hM Q).card) * (N.choose (N / 1000)) ^ 1655 ≤
      (unifCut hM t).card * N.factorial ^ 1986 := by
    rw [sum_mul]
    calc ∑ Q ∈ unifCut hM t, (Fev hM Q).card * (N.choose (N / 1000)) ^ 1655
        ≤ ∑ _Q ∈ unifCut hM t, N.factorial ^ 1986 := sum_le_sum hone
      _ = (unifCut hM t).card * N.factorial ^ 1986 := by rw [sum_const, smul_eq_mul]
  have hBp : 0 < (N.choose (N / 1000)) ^ 1655 := pow_pos hBpos _
  refine Nat.le_of_mul_le_mul_right (c := (N.choose (N / 1000)) ^ 1655) ?_ hBp
  calc 2 ^ 10 * (∑ Q ∈ unifCut hM t, (Fev hM Q).card) * (N.choose (N / 1000)) ^ 1655
      = 2 ^ 10 * ((∑ Q ∈ unifCut hM t, (Fev hM Q).card) * (N.choose (N / 1000)) ^ 1655) := by
        rw [mul_assoc]
    _ ≤ 2 ^ 10 * ((unifCut hM t).card * N.factorial ^ 1986) := Nat.mul_le_mul_left _ hsum
    _ ≤ 2 ^ 10 * ((N / 1000 + 1) * ((2 * (ℓ + 2)).choose (N / 1000)) ^ 2 *
          N.factorial ^ 1986) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcount)
    _ = 2 ^ 10 * ((N / 1000 + 1) * ((2 * (ℓ + 2)).choose (N / 1000)) ^ 2) *
          N.factorial ^ 1986 := by simp only [mul_assoc]
    _ ≤ (N.choose (N / 1000)) ^ 1655 * N.factorial ^ 1986 := Nat.mul_le_mul_right _ hnum
    _ = N.factorial ^ 1986 * (N.choose (N / 1000)) ^ 1655 := mul_comm _ _

end Bal

end WalkFacts

end Redundancy
