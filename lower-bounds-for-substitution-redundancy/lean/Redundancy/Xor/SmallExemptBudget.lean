import Redundancy.Xor.Charge

/-!
# A smaller exempt budget

The reduction of SR⁻ to the absence of inert substitutions with a smaller exempt budget `n / 2^K`.
Used for Theorem 1.
-/

/-! ## Constants re-instantiation for a small exempt budget

* `prParamsGen`: the numeric conditions of `smallSafeRestrictions` for **any**
  line-width exponent `W`, any `τ` with `W + 4 ≤ 3τ`, and size exponent `B = 42τ + 4 + W`, as
  soon as `2^B ≤ n` and `m ≤ 2n`.
* The constants at parameter `K`: `prWs K = 2^{K+167}`, `prTs K = ⌊(K + 173)/3⌋`,
  `prBs K = 2^{42 · prTs K + 4 + (K + 167)}`. At `K = 63`: `prWs = 2^230`, `τ = 78`,
  `prBs = 2^3510`.
* `nearSet_smallK`: `13^{42} · 44 · (n / 2^{K+167}) ≤ n / 2^{K+6}`; so near sets have at most
  `n / 2^{K+6}` variables, and the budget is `w₀ + 43 s₀ ≤ 64 · (n / 2^{K+6}) ≤ n / 2^K`.
* `prMid_smallW`: the PR middle-range condition `1200 · 19^{28} · 44 · (n / 2^W) ≤ n / 2^30`
  for every `W ≥ 197`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

/-! ### The constants -/

/-- The line-width / support denominator at parameter `K`: `2^{K+167}`. -/
def prWs (K : ℕ) : ℕ := 2 ^ (K + 167)

/-- The sparsity parameter `τ` at parameter `K`: `⌊(K + 173) / 3⌋`, so `K + 171 ≤ 3τ`. -/
def prTs (K : ℕ) : ℕ := (K + 173) / 3

/-- The size-exponent denominator at parameter `K`: `2^{42τ + 4 + (K + 167)}`. -/
def prBs (K : ℕ) : ℕ := 2 ^ (42 * prTs K + 4 + (K + 167))

theorem half_pow_le_mul {W j e : ℕ} (h : W + j ≤ e) :
    (1 / 2 : ℝ) ^ e ≤ (1 / 2 : ℝ) ^ W * (1 / 2) ^ j := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- **The numeric conditions, generically**: at `w = K = n / 2^W`,
`b + 1 = n / 2^B + 1`, any `τ` with `W + 4 ≤ 3τ`, `B = 42τ + 4 + W`, for `m ≤ 2n`, `2^B ≤ n`. -/
theorem prParamsGen {n m W τ B : ℕ} (hτ : W + 4 ≤ 3 * τ) (hB : B = 42 * τ + 4 + W)
    (hm : m ≤ 2 * n) (hn : 2 ^ B ≤ n) :
    8 * (Fintype.card (Fin m) : ℝ) * ((1 / 2 : ℝ) ^ τ) ^ 3 ≤ ((n / 2 ^ W : ℕ) : ℝ) + 1 ∧
    4 * (n / 2 ^ B + 1) * 2 ^ (42 * τ) ≤ n / 2 ^ W + 1 ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ (42 * τ) + 2 * (Fintype.card (Fin m) * ((1 / 2 : ℝ) ^ τ) ^ 45) ≤
      ((n / 2 ^ W : ℕ) : ℝ) / 2 := by
  rw [Fintype.card_fin]
  have hmr : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hW := nat_cast_div_le n (2 ^ W) (by positivity)
  have hW' := nat_div_cast_ge n (2 ^ W) (by positivity)
  have hcast : (((2 ^ W : ℕ)) : ℝ) = 2 ^ W := by push_cast; ring
  set y : ℝ := (1 / 2 : ℝ) ^ W with hy
  have hy0 : 0 < y := by positivity
  have hdiv : (n : ℝ) / 2 ^ W = n * y := by rw [hy, one_div_pow, mul_one_div]
  rw [hcast, hdiv] at hW hW'
  have hny : 4 ≤ (n : ℝ) * y := by
    have h1 : 2 ^ (W + 2) ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn
    have h2 : ((2 : ℝ) ^ (W + 2)) ≤ n := by exact_mod_cast h1
    have h3 : ((2 : ℝ) ^ (W + 2)) * y = 4 := by
      rw [hy, pow_add, mul_right_comm, ← mul_pow]
      norm_num
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul]
    have e : (1 / 2 : ℝ) ^ (τ * 3) ≤ y * (1 / 2) ^ 4 := by
      rw [hy]; exact half_pow_le_mul (by omega)
    have h1 : 8 * (m : ℝ) * (1 / 2 : ℝ) ^ (τ * 3) ≤ 8 * m * (y * (1 / 2) ^ 4) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    have h3 : (m : ℝ) * y ≤ 2 * n * y := mul_le_mul_of_nonneg_right hmr hy0.le
    generalize (1 / 2 : ℝ) ^ (τ * 3) = a at h1 ⊢
    clear_value y
    nlinarith
  · set q := n / 2 ^ B with hq
    set P : ℕ := 2 ^ (42 * τ) with hP
    have hprB : 2 ^ B = P * 2 ^ 4 * 2 ^ W := by rw [hB, hP, ← pow_add, ← pow_add]
    have hP0 : 0 < P := by rw [hP]; positivity
    have hq1 : 1 ≤ q := by
      rw [hq]
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [one_mul]; exact hn)
    have hqn : q * 2 ^ B ≤ n := by rw [hq]; exact Nat.div_mul_le_self _ _
    have hW2 : q * P * 16 ≤ n / 2 ^ W := by
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      rw [hprB] at hqn
      calc q * P * 16 * 2 ^ W = q * (P * 2 ^ 4 * 2 ^ W) := by ring
        _ ≤ n := hqn
    clear_value P q
    have hqP : P ≤ q * P := Nat.le_mul_of_pos_left _ hq1
    have : 4 * (q + 1) * P = 4 * (q * P) + 4 * P := by ring
    have h16 : q * P * 16 = 16 * (q * P) := by ring
    omega
  · have e1 : (1 / 2 : ℝ) ^ (42 * τ) ≤ y * (1 / 2) ^ 3 := by
      rw [hy]; exact half_pow_le_mul (by omega)
    have e2 : ((1 / 2 : ℝ) ^ τ) ^ 45 ≤ y * (1 / 2) ^ 6 := by
      rw [← pow_mul, hy]; exact half_pow_le_mul (by omega)
    have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ (42 * τ) ≤ n * (y * (1 / 2) ^ 3) :=
      mul_le_mul_of_nonneg_left e1 hn0
    have h2 : (m : ℝ) * ((1 / 2 : ℝ) ^ τ) ^ 45 ≤ m * (y * (1 / 2) ^ 6) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    have h3 : (m : ℝ) * y ≤ 2 * n * y := mul_le_mul_of_nonneg_right hmr hy0.le
    generalize (1 / 2 : ℝ) ^ (42 * τ) = a at h1 ⊢
    generalize ((1 / 2 : ℝ) ^ τ) ^ 45 = a' at h2 ⊢
    clear_value y
    nlinarith

/-- The numeric conditions of at `w = K = n / prWs K`, `b + 1 = n / prBs K + 1`,
`τ = prTs K`, for `m ≤ 2n` and `prBs K ≤ n`. -/
theorem prParams_small {n m : ℕ} (K : ℕ) (hm : m ≤ 2 * n) (hn : prBs K ≤ n) :
    8 * (Fintype.card (Fin m) : ℝ) * ((1 / 2 : ℝ) ^ prTs K) ^ 3 ≤ ((n / prWs K : ℕ) : ℝ) + 1 ∧
    4 * (n / prBs K + 1) * 2 ^ (42 * prTs K) ≤ n / prWs K + 1 ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ (42 * prTs K) +
        2 * (Fintype.card (Fin m) * ((1 / 2 : ℝ) ^ prTs K) ^ 45) ≤
      ((n / prWs K : ℕ) : ℝ) / 2 :=
  prParamsGen (W := K + 167) (by unfold prTs; omega) rfl hm hn

/-- `13^{42} · 44 · (n / 2^{K+167}) ≤ n / 2^{K+6}`. -/
theorem nearSet_smallK (n K : ℕ) : 13 ^ 42 * (44 * (n / prWs K)) ≤ n / 2 ^ (K + 6) := by
  have hC : 13 ^ 42 * 44 * 2 ^ (K + 6) ≤ 2 ^ (K + 167) := by
    calc 13 ^ 42 * 44 * 2 ^ (K + 6) = 2 ^ K * (13 ^ 42 * 44 * 2 ^ 6) := by ring
      _ ≤ 2 ^ K * 2 ^ 167 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ (K + 167) := by ring
  have hWd : n / prWs K * prWs K ≤ n := Nat.div_mul_le_self _ _
  unfold prWs at hWd ⊢
  refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
  generalize n / 2 ^ (K + 167) = x at hWd ⊢
  calc 13 ^ 42 * (44 * x) * 2 ^ (K + 6) = x * (13 ^ 42 * 44 * 2 ^ (K + 6)) := by ring
    _ ≤ x * 2 ^ (K + 167) := Nat.mul_le_mul_left _ hC
    _ ≤ n := hWd

/-- `1200 · 19^{28} · 44 · (n / 2^W) ≤ n / 2^30` for every `W ≥ 197`. -/
theorem prMid_smallW (n : ℕ) {W : ℕ} (hW : 197 ≤ W) :
    1200 * (19 ^ 28 * (44 * (n / 2 ^ W))) ≤ n / tkA := by
  have hC : 1200 * 19 ^ 28 * 44 * 2 ^ 30 ≤ 2 ^ W :=
    le_trans (by norm_num : 1200 * 19 ^ 28 * 44 * 2 ^ 30 ≤ 2 ^ 197)
      (Nat.pow_le_pow_right (by norm_num) hW)
  have hWd : n / 2 ^ W * 2 ^ W ≤ n := Nat.div_mul_le_self _ _
  unfold tkA
  refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
  generalize n / 2 ^ W = x at hWd ⊢
  calc 1200 * (19 ^ 28 * (44 * x)) * 2 ^ 30 = x * (1200 * 19 ^ 28 * 44 * 2 ^ 30) := by ring
    _ ≤ x * 2 ^ W := Nat.mul_le_mul_left _ hC
    _ ≤ n := hWd

theorem prMid_smallK (n : ℕ) {K : ℕ} (hK : 30 ≤ K) :
    1200 * (19 ^ 28 * (44 * (n / prWs K))) ≤ n / tkA :=
  prMid_smallW n (W := K + 167) (by omega)

/-- The budget arithmetic at parameter `K ≥ 30`. -/
theorem divK_bounds (n : ℕ) {K : ℕ} (hK : 30 ≤ K) :
    n / prWs K ≤ n / 2 ^ (K + 6) ∧ 64 * (n / 2 ^ (K + 6)) ≤ n / 2 ^ K ∧
      64 * (n / 2 ^ (K + 6)) ≤ n / tkA := by
  have h64 : 64 * (n / 2 ^ (K + 6)) ≤ n / 2 ^ K := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 6 = 64 by norm_num]
    generalize n / 2 ^ K = x
    omega
  have hKt : n / 2 ^ K ≤ n / tkA := by
    unfold tkA
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hK) (by positivity)
  refine ⟨?_, h64, h64.trans hKt⟩
  unfold prWs
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)

/-! ### The PR-safe random-charge family at the new constants -/

/-! ### Full SR⁻ from `NoNormInertRuin` with exempt budget `n / 2^K` -/

end RandomXor

end Redundancy
