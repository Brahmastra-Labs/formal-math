import Redundancy.Bridge.Frege

/-!
# Question 1 in the size measure of the simulations

`SRDoesNotSimulateLKStrong`, `SRDoesNotSimulateFregeStrong`, `NoRuleSimulatesLK` and
`NoRuleSimulatesFrege` of `Statement.lean`: the answers to question 1 with the polynomial applied
to `n + |F| + s`, the size measure of the simulation statements.

The witness is again a sample that is good for Theorem 1 (`Random3XorLowerBounds`) and for
Proposition 11(a) (`Random3XorUpperBounds`, `Random3XorFregeUpperBound`). On it `m ≤ 2n` and
`|F| ≤ 8m`, so `n + |F| ≤ 17n`, and `n + |F| + s` is polynomial in `n`.
-/

namespace Redundancy

open Finset Filter

namespace Answers

/-- For a polynomially bounded `q` and fixed `K`, `j`, `d ≥ 1`: for all large `n`, every `t`
with `t + 1 ≤ K (n + 2)^j` has `2 q(t) < 2^⌊n/d⌋`. -/
theorem exists_two_mul_poly_lt_two_pow_div {q : ℕ → ℕ} (hq : Poly q) (K j d : ℕ) (hd : 0 < d) :
    ∃ N0, ∀ n, N0 ≤ n → ∀ t, t + 1 ≤ K * (n + 2) ^ j → 2 * q t < 2 ^ (n / d) := by
  obtain ⟨C, k, hq⟩ := hq
  obtain ⟨N0, hN0⟩ := exists_mul_pow_lt_two_pow_div (2 * C * K ^ k) (j * k) d hd
  refine ⟨N0, fun n hn t ht => lt_of_le_of_lt ?_ (hN0 n hn)⟩
  calc 2 * q t ≤ 2 * (C * (t + 1) ^ k) := Nat.mul_le_mul_left 2 (hq t)
    _ ≤ 2 * (C * (K * (n + 2) ^ j) ^ k) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ht k))
    _ = 2 * C * K ^ k * (n + 2) ^ (j * k) := by rw [mul_pow, ← pow_mul]; ring

/-- If `m ≤ 2n` and `s + 1 ≤ K (n + 2)^j` with `j ≥ 1`, then
`n + |X.cnf| + s + 1 ≤ (K + 17) (n + 2)^j`. -/
theorem measure_le {n m : ℕ} (X : Xor3 n m) (hm : m ≤ 2 * n) (s K j : ℕ) (hj : 0 < j)
    (hs : s + 1 ≤ K * (n + 2) ^ j) :
    n + X.cnf.card + s + 1 ≤ (K + 17) * (n + 2) ^ j := by
  have hc := xor3_cnf_card_le X
  have hp : n + 2 ≤ (n + 2) ^ j := Nat.le_self_pow (by omega) _
  have : 17 * (n + 2) ≤ 17 * (n + 2) ^ j := Nat.mul_le_mul_left 17 hp
  rw [add_mul]
  omega

/-- The Frege size bound of `Random3XorFregeUpperBound`, plus one, is at most
`(200000·66001⁴ + 1) (n + 2)^16`. -/
theorem fregeBound_le (n : ℕ) :
    200000 * (66000 * n ^ 3 * (Nat.log 2 n + 2)) ^ 4 + 1 ≤
      (200000 * 66001 ^ 4 + 1) * (n + 2) ^ 16 := by
  have h := lkBound_le n
  have h4 : (66000 * n ^ 3 * (Nat.log 2 n + 2)) ^ 4 ≤ (66001 * (n + 2) ^ 4) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  have he : (66001 * (n + 2) ^ 4) ^ 4 = 66001 ^ 4 * (n + 2) ^ 16 := by
    rw [mul_pow, ← pow_mul]
  have h1 : 1 ≤ (n + 2) ^ 16 := Nat.one_le_pow _ _ (by omega)
  rw [he] at h4
  calc 200000 * (66000 * n ^ 3 * (Nat.log 2 n + 2)) ^ 4 + 1
      ≤ 200000 * (66001 ^ 4 * (n + 2) ^ 16) + (n + 2) ^ 16 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h4) h1
    _ = (200000 * 66001 ^ 4 + 1) * (n + 2) ^ 16 := by ring

end Answers

open Answers in
open Classical in
/-- **Question 1 with the bound `q(n + |F| + s)`, for LK.** The proof of `SRDoesNotSimulateLK`,
with `n + |F| + lkSize L + 1 ≤ 66018 (n + 2)^4` on a good sample. -/
theorem Bridge.srDoesNotSimulateLKStrong : SRDoesNotSimulateLKStrong := by
  intro q hq
  obtain ⟨d, hd, hd0⟩ := exists_isXorConstant
  obtain ⟨N0, hN0⟩ := exists_two_mul_poly_lt_two_pow_div hq (66001 + 17) 4 d hd0
  obtain ⟨M, hlow, hup, hM⟩ := ((Bridge.random3Xor_lowerBounds d hd (1 / 3) (by norm_num)).and
    ((Bridge.random3Xor_upperBounds (1 / 3) (by norm_num)).and (eventually_ge_atTop N0))).exists
  obtain ⟨ω, hω₁, hω₂⟩ := exists_mem_of_two_thirds _ _ hlow hup
  obtain ⟨⟨rhs, m, e, hU⟩, hall⟩ := (mem_filter.mp hω₁).2
  obtain ⟨hm, himp⟩ := hall rhs m e
  obtain ⟨hocc, hnd, -⟩ := himp hU
  obtain ⟨-, ⟨L, hL, hsize⟩, -⟩ := (mem_filter.mp hω₂).2 rhs m e hU
  refine ⟨_, m, layeredXor ω rhs e, L, hU, Bridge.lkSound _ _ L hL, xor_nontaut _, hocc, hL,
    fun R E hE => ?_⟩
  have hb := hnd R E hE
  have hnM : N0 ≤ 2 ^ 30 * M * 3 := by nlinarith [Nat.one_le_two_pow (n := 30)]
  have hmeas := measure_le (layeredXor ω rhs e) hm (lkSize L) 66001 4 (by norm_num)
    ((Nat.add_le_add_right hsize 1).trans (lkBound_le _))
  have := hN0 _ hnM _ hmeas
  omega

open Answers in
open Classical in
/-- **Question 1 with the bound `q(n + |F| + s)`, for Frege.** As for LK, from Theorem 1 and
`Random3XorFregeUpperBound`. -/
theorem Bridge.srDoesNotSimulateFregeStrong : SRDoesNotSimulateFregeStrong := by
  intro q hq
  obtain ⟨d, hd, hd0⟩ := exists_isXorConstant
  obtain ⟨N0, hN0⟩ :=
    exists_two_mul_poly_lt_two_pow_div hq (200000 * 66001 ^ 4 + 1 + 17) 16 d hd0
  obtain ⟨M, hlow, hup, hM⟩ := ((Bridge.random3Xor_lowerBounds d hd (1 / 3) (by norm_num)).and
    ((Bridge.random3Xor_fregeUpperBound (1 / 3) (by norm_num)).and
      (eventually_ge_atTop N0))).exists
  obtain ⟨ω, hω₁, hω₂⟩ := exists_mem_of_two_thirds _ _ hlow hup
  obtain ⟨⟨rhs, m, e, hU⟩, hall⟩ := (mem_filter.mp hω₁).2
  obtain ⟨hm, himp⟩ := hall rhs m e
  obtain ⟨hocc, hnd, -⟩ := himp hU
  obtain ⟨π, hπ, hsize⟩ := (mem_filter.mp hω₂).2 rhs m e hU
  refine ⟨_, m, layeredXor ω rhs e, π, hU, Bridge.fregeSound _ _ π hπ, xor_nontaut _, hocc,
    hπ, fun R E hE => ?_⟩
  have hb := hnd R E hE
  have hnM : N0 ≤ 2 ^ 30 * M * 3 := by nlinarith [Nat.one_le_two_pow (n := 30)]
  have hmeas := measure_le (layeredXor ω rhs e) hm (fregeSize π) (200000 * 66001 ^ 4 + 1) 16
    (by norm_num) ((Nat.add_le_add_right hsize 1).trans (fregeBound_le _))
  have := hN0 _ hnM _ hmeas
  omega

/-- **None of the five rules polynomially simulates LK.** The witness of
`SRDoesNotSimulateLKStrong` for the bound `q` contradicts the simulation. -/
theorem Bridge.noRuleSimulatesLK : NoRuleSimulatesLK := by
  rintro R ⟨q, hq, hsim⟩
  obtain ⟨n, m, X, L, -, -, htaut, hocc, hL, hlow⟩ := Bridge.srDoesNotSimulateLKStrong q hq
  obtain ⟨E, hE, hlen⟩ := hsim n X.cnf htaut hocc L hL
  exact absurd (hlow R E hE) (not_lt.mpr hlen)

/-- **None of the five rules polynomially simulates the Frege system.** The witness of
`SRDoesNotSimulateFregeStrong` for the bound `q` contradicts the simulation. -/
theorem Bridge.noRuleSimulatesFrege : NoRuleSimulatesFrege := by
  rintro R ⟨q, hq, hsim⟩
  obtain ⟨n, m, X, π, -, -, htaut, hocc, hπ, hlow⟩ := Bridge.srDoesNotSimulateFregeStrong q hq
  obtain ⟨E, hE, hlen⟩ := hsim n X.cnf htaut hocc π hπ
  exact absurd (hlow R E hE) (not_lt.mpr hlen)

end Redundancy
