import Redundancy.Bridge.OtherSystems
import Redundancy.Bridge.SystemSoundness

/-!
# Answers to the questions of Buss and Thapen

`SRDoesNotSimulateLK` and `SPRNotPolyOn3Xor` of `Statement.lean`, from the statements
`Random3XorLowerBounds` (Theorem 1) and `Random3XorUpperBounds` (Proposition 11(a)) and the
soundness of LK. The only new ingredient is that `2^⌊n/d⌋` eventually exceeds every polynomial
in `n` (`exists_mul_pow_lt_two_pow_div`), proved from
`tendsto_pow_const_div_const_pow_of_one_lt` of Mathlib.
-/

namespace Redundancy


open Finset Filter

namespace Answers

/-- Exponential beats polynomial: `K (t + 1)^k < 2^t` for all large `t`. -/
theorem exists_mul_succ_pow_lt_two_pow (K k : ℕ) :
    ∃ T, ∀ t, T ≤ t → K * (t + 1) ^ k < 2 ^ t := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) one_lt_two
  have hpos : (0 : ℝ) < 1 / ((K * 2 ^ k : ℕ) + 1 : ℝ) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨T + 1, fun t ht => ?_⟩
  have h1 := hT t (by omega)
  have h2p : (0 : ℝ) < 2 ^ t := by positivity
  have hc : (0 : ℝ) < (K * 2 ^ k : ℕ) + 1 := by positivity
  rw [div_lt_div_iff₀ h2p hc, one_mul] at h1
  have h3 : ((K * (t + 1) ^ k : ℕ) : ℝ) ≤ (K * 2 ^ k : ℕ) * (t : ℝ) ^ k := by
    have : (t + 1) ^ k ≤ 2 ^ k * t ^ k := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
    have : K * (t + 1) ^ k ≤ K * 2 ^ k * t ^ k := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left K this
    exact_mod_cast this
  have h4 : ((K * (t + 1) ^ k : ℕ) : ℝ) < ((2 ^ t : ℕ) : ℝ) := by
    push_cast at h3 h1 ⊢
    have : (0 : ℝ) ≤ (t : ℝ) ^ k := by positivity
    nlinarith
  exact_mod_cast h4

/-- For fixed `d ≥ 1`: `C (n + 2)^k < 2^⌊n/d⌋` for all large `n`. -/
theorem exists_mul_pow_lt_two_pow_div (C k d : ℕ) (hd : 0 < d) :
    ∃ N0, ∀ n, N0 ≤ n → C * (n + 2) ^ k < 2 ^ (n / d) := by
  obtain ⟨T, hT⟩ := exists_mul_succ_pow_lt_two_pow (C * (d + 2) ^ k) k
  refine ⟨d * T, fun n hn => ?_⟩
  have ht : T ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hn)
  have hlt : n < d * (n / d + 1) := by
    have := Nat.lt_div_mul_add (a := n) hd
    rw [mul_comm]; linarith
  have hle : n + 2 ≤ (d + 2) * (n / d + 1) := by nlinarith
  calc C * (n + 2) ^ k ≤ C * ((d + 2) * (n / d + 1)) ^ k :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle k)
    _ = C * (d + 2) ^ k * (n / d + 1) ^ k := by rw [mul_pow, mul_assoc]
    _ < 2 ^ (n / d) := hT _ ht

/-- The CNF of a 3-XOR system with `m` equations has at most `8m` clauses. -/
theorem xor3_cnf_card_le {n m : ℕ} (X : Xor3 n m) : X.cnf.card ≤ 8 * m := by
  unfold Xor3.cnf
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Two subsets of a nonempty finite type, each of density at least `2/3`, meet. -/
theorem exists_mem_of_two_thirds {α : Type*} [Fintype α] [Nonempty α] (A B : Finset α)
    (hA : (1 - 1 / 3 : ℝ) * (Fintype.card α : ℝ) ≤ (A.card : ℝ))
    (hB : (1 - 1 / 3 : ℝ) * (Fintype.card α : ℝ) ≤ (B.card : ℝ)) : ∃ x ∈ A, x ∈ B := by
  classical
  by_contra h
  simp only [not_exists, not_and] at h
  have hd : Disjoint A B := disjoint_left.mpr h
  have hu : (A ∪ B).card ≤ Fintype.card α := card_le_univ _
  rw [card_union_of_disjoint hd] at hu
  have hu' : (A.card : ℝ) + B.card ≤ Fintype.card α := by exact_mod_cast hu
  have hpos : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  linarith

/-- The constant of `IsXorConstant` exists and is positive. -/
theorem exists_isXorConstant : ∃ d, IsXorConstant d ∧ 0 < d :=
  ⟨_, ⟨_, _, rfl, rfl, rfl⟩, by positivity⟩

/-- The LK size bound of `EasyXor`, plus one, is at most `66001 (n + 2)^4`. -/
theorem lkBound_le (n : ℕ) :
    66000 * n ^ 3 * (Nat.log 2 n + 2) + 1 ≤ 66001 * (n + 2) ^ 4 := by
  have hlog : Nat.log 2 n + 2 ≤ n + 2 := by have := Nat.log_le_self 2 n; omega
  have h3 : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have : n ^ 3 * (Nat.log 2 n + 2) ≤ (n + 2) ^ 4 := by
    calc n ^ 3 * (Nat.log 2 n + 2) ≤ (n + 2) ^ 3 * (n + 2) := Nat.mul_le_mul h3 hlog
      _ = (n + 2) ^ 4 := by ring
  rw [mul_assoc]
  omega

end Answers

open Answers in
open Classical in
/-- **SR⁻ does not polynomially simulate LK.** Take `ε = 1/3` in Theorem 1 and Proposition 11(a):
for all large `M` the two sets of good samples have density at least `2/3`, so they meet. A
sample in both, with an unsatisfiable right-hand side, has an LK refutation of
`66000 n³(⌊log₂ n⌋ + 2)` symbols, while every SR⁻ refutation has at least `2^⌊n/d⌋ / 2` lines,
which exceeds `q` of that size for large `n`. -/
theorem Bridge.srDoesNotSimulateLK : SRDoesNotSimulateLK := by
  intro q ⟨C, k, hq⟩
  obtain ⟨d, hd, hd0⟩ := exists_isXorConstant
  obtain ⟨N0, hN0⟩ := exists_mul_pow_lt_two_pow_div (2 * C * 66001 ^ k) (4 * k) d hd0
  obtain ⟨M, hlow, hup, hM⟩ := ((Bridge.random3Xor_lowerBounds d hd (1 / 3) (by norm_num)).and
    ((Bridge.random3Xor_upperBounds (1 / 3) (by norm_num)).and (eventually_ge_atTop N0))).exists
  obtain ⟨ω, hω₁, hω₂⟩ := exists_mem_of_two_thirds _ _ hlow hup
  obtain ⟨⟨rhs, m, e, hU⟩, hall⟩ := (mem_filter.mp hω₁).2
  obtain ⟨hocc, hnd, -⟩ := (hall rhs m e).2 hU
  obtain ⟨-, ⟨L, hL, hsize⟩, -⟩ := (mem_filter.mp hω₂).2 rhs m e hU
  refine ⟨_, m, layeredXor ω rhs e, L, hU, Bridge.lkSound _ _ L hL, hocc, hL, fun R E hE => ?_⟩
  have hb := hnd R E hE
  have hnM : N0 ≤ 2 ^ 30 * M * 3 := by nlinarith [Nat.one_le_two_pow (n := 30)]
  have hexp := hN0 _ hnM
  have hq' : q (lkSize L) ≤ C * 66001 ^ k * (2 ^ 30 * M * 3 + 2) ^ (4 * k) := by
    calc q (lkSize L) ≤ C * (lkSize L + 1) ^ k := hq _
      _ ≤ C * (66001 * (2 ^ 30 * M * 3 + 2) ^ 4) ^ k :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left ((Nat.add_le_add_right hsize 1).trans
            (lkBound_le _)) k)
      _ = C * 66001 ^ k * (2 ^ 30 * M * 3 + 2) ^ (4 * k) := by
        rw [mul_pow, ← pow_mul, ← mul_assoc]
  have : 2 * (C * 66001 ^ k * (2 ^ 30 * M * 3 + 2) ^ (4 * k)) =
      2 * C * 66001 ^ k * (2 ^ 30 * M * 3 + 2) ^ (4 * k) := by
    ring
  omega

open Answers in
open Classical in
/-- **No polynomial refutations of 3-XOR systems without deletion.** A good sample of Theorem 1
with an unsatisfiable right-hand side has `|F| ≤ 8m ≤ 16n`, and every refutation has at least
`2^⌊n/d⌋ / 2` lines, which exceeds `q(|F|)` for large `n`. -/
theorem Bridge.sprNotPolyOn3Xor : SPRNotPolyOn3Xor := by
  rintro R ⟨q, ⟨C, k, hq⟩, hall⟩
  obtain ⟨d, hd, hd0⟩ := exists_isXorConstant
  obtain ⟨N0, hN0⟩ := exists_mul_pow_lt_two_pow_div (2 * C * 48 ^ k) k d hd0
  obtain ⟨M, hlow, hM⟩ := ((Bridge.random3Xor_lowerBounds d hd (1 / 3) (by norm_num)).and
    (eventually_ge_atTop N0)).exists
  obtain ⟨ω, hω, -⟩ := exists_mem_of_two_thirds _ _ hlow hlow
  obtain ⟨⟨rhs, m, e, hU⟩, hgood⟩ := (mem_filter.mp hω).2
  obtain ⟨hm, himp⟩ := hgood rhs m e
  obtain ⟨hocc, hnd, -⟩ := himp hU
  obtain ⟨L, hL, hlen⟩ := hall _ m (layeredXor ω rhs e) hU hocc
  have hb := hnd R L hL
  have hnM : N0 ≤ 2 ^ 30 * M * 3 := by nlinarith [Nat.one_le_two_pow (n := 30)]
  have hexp := hN0 _ hnM
  have hF : (layeredXor ω rhs e).cnf.card + 1 ≤ 48 * (2 ^ 30 * M * 3 + 2) := by
    have := xor3_cnf_card_le (layeredXor ω rhs e)
    omega
  have hq' : q (layeredXor ω rhs e).cnf.card ≤ C * 48 ^ k * (2 ^ 30 * M * 3 + 2) ^ k := by
    calc q (layeredXor ω rhs e).cnf.card ≤ C * ((layeredXor ω rhs e).cnf.card + 1) ^ k := hq _
      _ ≤ C * (48 * (2 ^ 30 * M * 3 + 2)) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hF k)
      _ = C * 48 ^ k * (2 ^ 30 * M * 3 + 2) ^ k := by rw [mul_pow, ← mul_assoc]
  have : 2 * (C * 48 ^ k * (2 ^ 30 * M * 3 + 2) ^ k) =
      2 * C * 48 ^ k * (2 ^ 30 * M * 3 + 2) ^ k := by ring
  omega

end Redundancy
