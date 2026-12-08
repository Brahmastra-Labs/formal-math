import Redundancy.Deletion.BoundedErasure
import Redundancy.Cnf.LargeWitness.CountLayered

/-!
# Deletion of boundedly many input clauses: the zone

The size of the zone pruned from the restrictions around a setting, used in the lower bound of
Theorem 3(c).
-/

/-! ## The lower bound with late erasure

The system is `DelBud S ok F G L D` of with **any** witness class `S`
(full SR⁻) and any side condition: sieve lines and substitution-redundant lines checked against
the current family, derived lines erased freely, clauses of `F` erased **at any time** and
recorded in `D`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### The witness outside the erased clauses, from the structure -/

/-! ### The deterministic lower bound -/

/-- The size of the zone pruned off the restrictions: radius `2 (2 bcDupC P · T) + 3` around a
setting of `T` variables. -/
def leZone (P T : ℕ) : ℕ := restrM P ^ (2 * (2 * bcDupC P * T) + 3) * T

theorem two_bcrWdK_le (P N K : ℕ) (hK : 0 < K) : 2 * restrWdK P N (2 * K) ≤ restrWdK P N K := by
  unfold restrWdK
  rw [Nat.le_div_iff_mul_le hK]
  calc 2 * (restrWd P N / (2 * K)) * K = restrWd P N / (2 * K) * (2 * K) := by ring
    _ ≤ restrWd P N := Nat.div_mul_le_self _ _

/-! ### One erased clause -/

/-! ### The layered random 3-CNF -/

end Regular

end Redundancy
