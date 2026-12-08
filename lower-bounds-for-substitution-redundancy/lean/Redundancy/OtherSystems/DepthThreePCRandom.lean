import Redundancy.OtherSystems.PCDegreeRandomCnf
import Redundancy.OtherSystems.DepthThreePC

/-!
# Depth-three polynomial calculus on random 3-CNF

The radius constant of the depth-three polynomial calculus bound on random 3-CNF formulas. Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Random 3-CNF is hard for semantic `ΣΠΣ`-PC

In the layered model of every variable occurs in at most `2P` clauses
(`sparse_deg`), so no cleaning restriction is needed: the Alekhnovich–Razborov operator of
at an expanding sample has large rank by the distance-four count .

**Not claimed.** The constant `spsLayE P` is astronomically large. Depth three only: semantic
`ΣΠΣΠ[3]`-PC refutes every unsatisfiable 3-CNF in polynomial size. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset Filter ARLowerBound DRATNonlin PolyCalc Counting DepthThreePC

variable {P N : ℕ}

/-- The bound on the balls of radius three of the primal graph. -/
def pcBall (P : ℕ) : ℕ := (1 + 2 * P * 3) ^ 3

/-- The constant `c` with `n ≤ c k`. -/
def spsLayC (P : ℕ) : ℕ := 6 * (pcBall P + 2) * (28 * (108 * P) ^ (4 * P + 1))

/-- **The rate** of the lower bound: `2^{⌊N / spsLayE P⌋}` product terms. -/
def spsLayE (P : ℕ) : ℕ := 2 * (spsLayC P * spsLayC P)

end Sparse

end Cnf

end Redundancy
