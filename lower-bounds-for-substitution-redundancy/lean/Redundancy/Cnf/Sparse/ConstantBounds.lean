import Redundancy.Cnf.Sparse.Binomials
import Redundancy.Cnf.Sparse.Constants

/-!
# Bounds on the constants

The number of sign vectors and the comparisons of the constants `sparseA`, `sparseR` with powers of
`108P`. Used for Theorem 2.
-/

/-! ## The fields with high probability

Fix `P ≥ 8` (so `L = 2P ≥ 16` layers and degree `Δ = 2P`).

* **`LayFields ω`**: `CNF3SparseD (layF ω) (2P) (sparseR (2P) n)`, `Occ2`, `|layF ω| ≤ 2P n` and
  unsatisfiability. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor Counting NearAutomorphism XorExpansion XorRigidity Filter

variable {P N : ℕ}

/-! ### Deterministic consequences of no excess and expansion -/

/-! ### The fields -/

/-! ### Counting the bad samples -/

theorem card_signs (P N : ℕ) : Fintype.card (Signs P N) = (2 ^ (N * 3)) ^ P := by
  simp

/-- `84 (108P)^3 ≤ sparseA (2P)`. -/
theorem sparseA_large (P : ℕ) : 84 * (108 * P) ^ 3 ≤ sparseA (2 * P) := by
  unfold sparseA
  have hP : P ^ 3 ≤ 2 ^ (3 * P) := by
    rw [pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num]
    calc P ^ 3 ≤ (2 ^ P) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 8 ^ P := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc 84 * (108 * P) ^ 3 = 84 * 108 ^ 3 * P ^ 3 := by ring
    _ ≤ 2 ^ 40 * 2 ^ (3 * P) := Nat.mul_le_mul (by norm_num) hP
    _ ≤ 2 ^ (40 + 3 * (2 * P)) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The expansion radius is small**: `(108P)^3 R ≤ n` once `N ≥ 75 (108P)^3`. -/
theorem sparseR_small (hN : 75 * (108 * P) ^ 3 ≤ N) :
    (108 * P) ^ 3 * sparseR (2 * P) (N * 3) ≤ N * 3 := by
  unfold sparseR sparseK
  set C := (108 * P) ^ 3
  set a := (N * 3) / sparseA (2 * P)
  have ha : a * sparseA (2 * P) ≤ N * 3 := Nat.div_mul_le_self _ _
  have hA := sparseA_large P
  have h1 : 84 * C * a ≤ N * 3 := le_trans (Nat.mul_le_mul_right a hA) (by rw [mul_comm]; exact ha)
  nlinarith

/-! ### With high probability -/

/-! ### Per-variable deletions, `Occ2` and unsatisfiability, separately -/

end Sparse

end Cnf

end Redundancy
