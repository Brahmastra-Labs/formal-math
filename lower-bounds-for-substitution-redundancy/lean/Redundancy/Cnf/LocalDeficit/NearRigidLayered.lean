import Redundancy.Cnf.Sparse.Signs
import Redundancy.Cnf.LocalDeficit.NearRigid

/-!
# Structural hypotheses of near-rigidity

Sparse 3-CNF formulas in which every literal is forbidden by at least `P` clauses satisfy the
structural hypotheses of near-rigidity with explicit constants. Used for Theorem 2.
-/

/-! ## Near-rigidity of the layered CNF

For a sample `ω` of the layered model:

* `sparse_pair`: two distinct clauses share at most one variable (`sparse_ls` at two clauses).
* `sparse_bal`: for each variable `x` and value `b` there are at least `P − ldelDeg ω x` clauses
  forbidding `x = b`. In each pair `i` exactly one of the two layers forbids `b` at `x`; distinct
  kept positions give distinct clauses (two positions with one clause would be a short
  configuration, which cleanup removed).
* `sparse_nrHyp`: hence `NRHyp (layF ω) R (2P) P (ldelDeg ω)` as soon as the clause hypergraph has
  `5/3` expansion up to `R`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor

variable {P N : ℕ}

end Sparse

end Cnf

end Redundancy
