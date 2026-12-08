import Redundancy.Cnf.Final
import Redundancy.Cnf.LocalDeficit.SharpClose
import Redundancy.Cnf.Critical.WidthParameters

/-!
# Restrictions at any line width

The package of restrictions and consistency families at any width `w ≤ k/4`, and the SR⁻ lower bound
at exponent `b` from the large-witness hypothesis. Used for Theorem 2.
-/

/-! ## The retuned width

fixes the line width `restrWd = restrK / 4`. Here it is a parameter.

* `LargeWitnessBound P N w b g ω`: restrictions with adapted `2`-crit-respecting
  `restrK`-consistency
  families, spread at exponent `b` for lines wider than `w`, with averaged rigidity at width
  `w` for witnesses with at least `g` exceptional clauses and no small core. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset

open _root_.Redundancy.Cnf.Sparse

variable {n : ℕ}

namespace Sparse

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### The package at any width -/

theorem restrK_hck2 (P N : ℕ) : 2 * (2 * bcDupC P * restrK P N) ≤ bcDupR P N := by
  unfold restrK
  calc 2 * (2 * bcDupC P * (bcDupR P N / (2 * (2 * bcDupC P))))
      = bcDupR P N / (2 * (2 * bcDupC P)) * (2 * (2 * bcDupC P)) := by ring
    _ ≤ bcDupR P N := Nat.div_mul_le_self _ _

/-! ### The width divided by a constant -/

/-- The retuned line width `restrWd / K`. -/
def restrWdK (P N K : ℕ) : ℕ := restrWd P N / K

/-- The retuned random choice depth: `restrA` with `restrCw` replaced by `restrCw · K`. -/
def restrAK (P K : ℕ) : ℕ :=
  8 * bcDupC P * restrA1 P + 6 * restrS P + (Nat.log 2 (16 * (restrCw P * K) * restrY P) + 1)

/-- The retuned exponent, linear in `n`. -/
def restrBK (P N K : ℕ) : ℕ := restrWdK P N K / (4 * 2 ^ restrAK P K) - 1

theorem restrWdK_eq (P N K : ℕ) : restrWdK P N K = N * 3 / (restrCw P * K) := by
  unfold restrWdK; rw [restrWd_eq, Nat.div_div_eq_div_mul]

theorem restrWdK_le (P N K : ℕ) : restrWdK P N K ≤ restrWd P N := Nat.div_le_self _ _

theorem restrAK_large (P K : ℕ) : 16 * (restrCw P * K) * restrY P < 2 ^ restrAK P K := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (16 * (restrCw P * K) * restrY P)
  refine h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold restrAK; omega

/-! ### The lower bound from `LargeWitnessBound` -/

/-! ### `LargeWitnessBound` from the closure criterion -/

end Sparse

end Critical

end Cnf

end Redundancy
