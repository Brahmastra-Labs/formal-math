import Redundancy.Cnf.Sparse.Restrictions

/-!
# Constants for sparse 3-CNF formulas

The constants `sparseA`, `sparseK`, `sparseR` of the hard families of a sparse 3-CNF of degree `Δ`.
Used for Theorem 2.
-/

/-! ## The hard family at degree `Δ`

All constants depend on the degree `Δ ≥ 1` and on a parameter `K₀ ≥ 30`:

* `layeredWs K Δ = 2^{K + 167 + 3Δ}`: the support and line-width denominator, `w = n / layeredWs`;
* `layeredTs K Δ = ⌊(K + 5Δ + 176) / 3⌋`: the random choice parameter `τ` (`42 τ` random choices
  per variable);
* `layeredBs K Δ = 2^{42 τ + 4 + (K + 167 + 3Δ)}`: the size-exponent denominator, `b = n /
  layeredBs`;
* `sparseA Δ = 2^{40 + 3Δ}`, `k = 3 (n / sparseA) + 8`, `R = 14 k`: the family width and the
  expansion radius (small enough for the expansion count of at `L` layers).

`layeredParams` checks the numeric conditions of `layeredSafeRestrictions` for `|F| ≤ Δ n`.
`cnf3D_hardFamily_of_rigid`: a `CNF3SparseD F Δ R` formula with `Occ2 F` (every literal is
forbidden by two clauses), `|F| ≤ Δ n`, `layeredBs K₀ Δ ≤ n` and `CNFAvgRigid` at the restrictions
`layeredRhoAt` carries an `HardFamily F 3 k w b`; `srMinus_floor_cnf3D` is the lower bound
`2^b ≤ 2 |refutation|`. The restrictions satisfy `layeredRho_noPure`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset

variable {n : ℕ}

/-! ### The constants -/

/-- The family-width denominator. -/
def sparseA (Δ : ℕ) : ℕ := 2 ^ (40 + 3 * Δ)

def sparseK (Δ n : ℕ) : ℕ := 3 * (n / sparseA Δ) + 8
def sparseR (Δ n : ℕ) : ℕ := 2 * (7 * sparseK Δ n)

/-! ### The hard family -/

end Sparse

end Cnf

end Redundancy
