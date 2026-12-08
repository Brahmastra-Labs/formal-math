import Redundancy.Models.Regular.ResidualUnsatEntropy

/-!
# The base of the first moment

The numeric bound `≤ 3/4` on the base of the first moment of `ResidualUnsatCount.lean`. Serves the
discussion after Theorem 4.
-/

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting Finset RandomClauses.FixedClauseThreshold

variable {p P N : ℕ}

/-- The all-`N` exponential base is already at most `3/4` at degree `2p`
for `p ≥ 13`; this covers every even table degree `P ≥ 26`. -/
theorem residual_even_degree_base_le_three_quarters {p : ℕ} (hp : 13 ≤ p) :
    (2 : ℝ) ^ 6 * ((7 : ℝ) / 10) ^ p ≤ 3 / 4 := by
  have hpow : ((7 : ℝ) / 10) ^ p ≤ ((7 : ℝ) / 10) ^ 13 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
  calc
    (2 : ℝ) ^ 6 * ((7 : ℝ) / 10) ^ p ≤
        (2 : ℝ) ^ 6 * ((7 : ℝ) / 10) ^ 13 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 3 / 4 := by norm_num

end Regular

end Redundancy
