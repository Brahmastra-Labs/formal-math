import Redundancy.Deletion.BoundedErasureLowerBound
import Redundancy.Deletion.BoundedErasureHall
import Redundancy.Models.Regular.LargeExpansion
import Redundancy.Models.Regular.Uniform

/-!
# The sparsity radius for deleted clauses

The number of clauses up to which local sparsity is used when `dd` input clauses are deleted. Used
for Theorem 3(c).
-/

/-! ## Late erasure of `dd` clauses on the layered random 3-CNF

* `leSp P dd`: the number of clauses up to which local sparsity (`2 |C| ≤` variables) is used.
* `UniformStructure.dblHitLocal`: the structure, `2 dd + 6 ≤ P` and local sparsity up to
  `leSp P dd` give the local statement `DblHitLocal` . -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-- The number of clauses up to which local sparsity is used for `dd` erased clauses. -/
def leSp (P dd : ℕ) : ℕ :=
  2 * P * (2 * bcDupC P * (2 * dd)) + 2 * P * (restrM P ^ (12 * dd + 1) * (3 * dd))

end Regular

end Redundancy

