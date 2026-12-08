import Redundancy.Cnf.Sparse.Signs
import Redundancy.Models.LayeredXor.Cut

/-!
# Binomial estimates

Products of binomial coefficients and geometric tails used in the first-moment bounds of the random
models. Used for Theorem 2.
-/

/-! ## Counting dense configurations at `2P` layers

All counting is over the `(n!)^{2P}` permutation tuples (`card_perms`).

* `lchoose_mul_choose_le`: for `w + e = 2j`, `C(P n, j) C(n, w) (w/n)^{3j} ≤ (54P)^j (j/n)^e`.
  There are `2PN ≤ P n` positions. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor

variable {P N : ℕ}

/-! ### One configuration -/

/-! ### The numeric bound -/

/-- **The numeric bound at `P`, in `ℕ`.** -/
theorem lchoose_mul_choose_le_nat {n j w e : ℕ} (P : ℕ) (hj : 1 ≤ j) (hwe : w + e = 2 * j) :
    (P * n).choose j * n.choose w * w ^ (3 * j) * n ^ e ≤ (54 * P) ^ j * j ^ e * n ^ (3 * j) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [zero_pow (by omega)]; simp
  set a := (P * n).choose j
  set b := n.choose w
  have ha : j.factorial * a ≤ (P * n) ^ j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hb : w.factorial * b ≤ n ^ w := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hjj := pow_le_three_pow_mul_factorial j
  have hww := pow_le_three_pow_mul_factorial w
  have hwj : w ^ (j + e) ≤ (2 * j) ^ (j + e) := Nat.pow_le_pow_left (by omega) _
  have h23 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) _
  have e3 : 3 * j = w + (j + e) := by omega
  have hpos : 0 < j ^ j * w ^ w := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc a * b * w ^ (3 * j) * n ^ e * (j ^ j * w ^ w)
      ≤ a * b * w ^ (3 * j) * n ^ e * (3 ^ j * j.factorial * (3 ^ w * w.factorial)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hjj hww)
    _ = 3 ^ j * 3 ^ w * (j.factorial * a) * (w.factorial * b) * w ^ (3 * j) * n ^ e := by ring
    _ ≤ 3 ^ j * 3 ^ w * (P * n) ^ j * n ^ w * w ^ (3 * j) * n ^ e := by
        gcongr
    _ = 3 ^ j * 3 ^ w * P ^ j * w ^ w * w ^ (j + e) * n ^ (j + w + e) := by
        rw [e3, mul_pow, pow_add w, pow_add n, pow_add n]; ring
    _ ≤ 3 ^ j * 3 ^ w * P ^ j * w ^ w * (2 * j) ^ (j + e) * n ^ (j + w + e) := by gcongr
    _ = (3 ^ (j + w) * P ^ j * 2 ^ j * 2 ^ e) * (j ^ (j + e) * w ^ w * n ^ (j + w + e)) := by
        rw [mul_pow, pow_add 2 j e, pow_add 3 j w]; ring
    _ ≤ (3 ^ (j + w) * P ^ j * 2 ^ j * 3 ^ e) * (j ^ (j + e) * w ^ w * n ^ (j + w + e)) := by
        gcongr
    _ = (54 * P) ^ j * j ^ e * n ^ (3 * j) * (j ^ j * w ^ w) := by
        have h54 : (54 * P) ^ j = P ^ j * 2 ^ j * 3 ^ (3 * j) := by
          rw [mul_pow, pow_mul, show (54 : ℕ) = 2 * 3 ^ 3 by norm_num, mul_pow]; ring
        have e3' : 3 * j = (j + w) + e := by omega
        rw [h54, e3', pow_add 3 (j + w) e, show j + w + e = 3 * j by omega, pow_add j j e]
        ring

/-- **The numeric bound at `P`, in `ℝ`**, for the `2PN` positions. -/
theorem lchoose_mul_choose_le {j w e : ℕ} (hN : 0 < N) (hj : 1 ≤ j) (hwe : w + e = 2 * j) :
    ((2 * P * N).choose j : ℝ) * ((N * 3).choose w : ℝ) * ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * j) ≤
      (54 * P) ^ j * ((j : ℝ) / (N * 3 : ℕ)) ^ e := by
  set n := N * 3 with hn
  have hn0 : 0 < n := by omega
  have hc : (2 * P * N).choose j ≤ (P * n).choose j :=
      Nat.choose_le_choose _ (by rw [hn]; nlinarith)
  have h := lchoose_mul_choose_le_nat (n := n) P hj hwe
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr : (((P * n).choose j * n.choose w * w ^ (3 * j) * n ^ e : ℕ) : ℝ) ≤
      (((54 * P) ^ j * j ^ e * n ^ (3 * j) : ℕ) : ℝ) := by exact_mod_cast h
  have hcr : ((2 * P * N).choose j : ℝ) ≤ ((P * n).choose j : ℝ) := by exact_mod_cast hc
  push_cast at hr
  rw [div_pow, div_pow]
  have h1 : (0 : ℝ) < (n : ℝ) ^ (3 * j) := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) ^ e := by positivity
  rw [mul_div_assoc', div_le_iff₀ h1, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h2]
  have hb0 : (0 : ℝ) ≤ (n.choose w : ℝ) * (w : ℝ) ^ (3 * j) * (n : ℝ) ^ e := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hcr hb0]

/-! ### All `j`-sets at once, and no excess -/

/-! ### Expansion up to a small linear radius -/

theorem geom_tail_half (a R : ℕ) : ∑ j ∈ Finset.Icc a R, ((1 : ℝ) / 2) ^ j ≤ 2 * (1 / 2) ^ a := by
  have h := geom_tail_le' (r := 1 / 2) (by norm_num) (by norm_num) a R
  norm_num at h ⊢
  linarith

/-! ### Few deletions -/

end Sparse

end Cnf

end Redundancy
