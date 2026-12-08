import Redundancy.OtherSystems.PCDegreeRandomCnf

/-!
# Low-degree repair maps on random 3-CNF

The size lower bound of `DRATRepairDegree` instantiated on sparse 3-CNF formulas with expansion. A
restricted class; the class itself is not discussed in the paper.
-/

/-! ## Degree-`d` repair maps on the layered random 3-CNF

**Results.** `D = pcDegree P N` (linear in `n = 3N`), `c_P = 28 (108 P)^{4P+1}`
(`N * 3 < (D + 1) c_P`, `pcDegree_linear`).

**Range.** `ln (size) ≥ ⌊D/4d⌋ / (2 (8 c_P)^d) - O(log t)`, with `D ≥ 3N/c_P - 1`. This is
`exp (Ω (N / (d C^d)))`, `C = 8 c_P`: exponential in `N^{Ω(1)}` for `d ≤ ε log N / log C`,
superpolynomial while `N / (d C^d) = ω(log N)`, i.e. for
`d ≤ (log N - 2 log log N) / log C`, and vacuous beyond `d ≈ log N / log C`. The distance to
full DRAT⁻ (`d = n`, no certificate) is therefore (i) the degree, from `Θ(log n)` to `n`, and
(ii) the firing certificate. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset Filter ARLowerBound DRATNonlin PolyCalc Counting

variable {P N : ℕ}

/-- **The clean exponent**: `(⌊D/4⌋ + 1 - d)^d / (3N + 1)^d ≥ (8 c_P)^{-d}`. -/
theorem sparse_ratio_ge (hP : 1 ≤ P) {d : ℕ} (h8 : 8 * d ≤ pcDegree P N) :
    1 / (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d) ≤
      (((pcDegree P N / 4 + 1 - d) ^ d : ℕ) : ℝ) / (2 * (((N * 3 : ℕ) : ℝ) + 1) ^ d) := by
  set D := pcDegree P N with hDdef
  set c := 28 * (108 * P) ^ (4 * P + 1) with hc
  have hlin := pcDegree_linear hP N
  rw [← hDdef, ← hc] at hlin
  have hcpos : 0 < c := by positivity
  -- `8 a ≥ D + 1` and `3N + 1 ≤ (D + 1) c`
  have ha : D + 1 ≤ 8 * (D / 4 + 1 - d) := by omega
  have hb : N * 3 + 1 ≤ (D + 1) * c := by omega
  have key : N * 3 + 1 ≤ (D / 4 + 1 - d) * (8 * c) := by
    calc N * 3 + 1 ≤ (D + 1) * c := hb
      _ ≤ (8 * (D / 4 + 1 - d)) * c := Nat.mul_le_mul_right _ ha
      _ = (D / 4 + 1 - d) * (8 * c) := by ring
  have keyR : ((N * 3 : ℕ) : ℝ) + 1 ≤ ((D / 4 + 1 - d : ℕ) : ℝ) * ((8 * c : ℕ) : ℝ) := by
    exact_mod_cast key
  have hpow : (((N * 3 : ℕ) : ℝ) + 1) ^ d ≤
      ((D / 4 + 1 - d : ℕ) : ℝ) ^ d * ((8 * c : ℕ) : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) keyR d
  have h8c : (0 : ℝ) < ((8 * c : ℕ) : ℝ) ^ d := by positivity
  have hn : (0 : ℝ) < (((N * 3 : ℕ) : ℝ) + 1) ^ d := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  push_cast at hpow
  nlinarith

end Sparse

end Cnf

end Redundancy
