import Redundancy.OtherSystems.BCClosureExpansion
import Redundancy.Cnf.Sparse.ConstantBounds
import Redundancy.Cnf.Critical.Blocks

/-!
# Radii for the two-critical-clause families

The expansion radius `n / (108P)^(4P+1)`, the peeling radius and the block constant of the families
of Theorem 2.
-/

namespace Redundancy

namespace Cnf

namespace Critical

namespace Sparse

open Redundancy.Cnf.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Filter

variable {P N : ℕ}

/-! ### Deterministic properties of the cleaned formula -/

/-! ### The constants -/

/-- The expansion radius `n / (108P)^{4P+1}`. -/
def bcDupRexp (P N : ℕ) : ℕ := N * 3 / (108 * P) ^ (4 * P + 1)

/-- The peeling radius. -/
def bcDupR (P N : ℕ) : ℕ := bcDupRexp P N / (2 * P)

/-- The peeling constant `c = d (3D + 3)` with `D = 2P`, `d = 4P + 1`. -/
def bcDupC (P : ℕ) : ℕ := (4 * P + 1) * (3 * (2 * P) + 3)

/-! ### The deterministic lower bound -/

end Sparse

end Critical

end Cnf

end Redundancy
