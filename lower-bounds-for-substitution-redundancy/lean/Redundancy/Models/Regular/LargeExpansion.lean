import Redundancy.Cnf.Critical.SmallSets
import Redundancy.Cnf.Critical.SparseFromExpansion

/-!
# Expansion with a large parameter

Expansion of the clause sets at a large parameter `d`, and the local robustness that follows from
it. Used for Theorem 2.
-/

/-! ## Expansion at any `d`, and the small-set facts it gives

`expD_whp` is already parametric in `d`: `LExpD ω.1 R d` holds whp
at the radius `R = bigR P N d = 3N / (108 P)^d`, linear in `n = 3N` for fixed `P`, `d`.

* `sparse_expD_big`: the clause form `(2d − 1)|C| ≤ d |V(C)|` for `C ⊆ layF ω`, `|C| ≤ R`.
* `sparse_sparse_big`: `2|C| ≤ |V(C)|` for `|C| ≤ J`, `J ≤ R`, `J < d`.
* `sparse_smallRobust_big`: `Critical.SmallRobust (layF ω) 2 s` for **every** `s` with `2 P s < d`,
  `2 P s ≤ R` (the old statement is `s = 2 bcDupC P`).
* `exists_robust_of_sparse_lt` / `sparse_exists_robust_lt`: the same count gives a robust centre
  whenever the number of blocked variables near `E` is **smaller than `|E|`** (`|E| ≤ s`). -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

/-! ### The deterministic count -/

namespace Sparse

open Redundancy.Cnf.Sparse

open RandomXor Filter

variable {P N : ℕ}

/-! ### The radius -/

/-- **The expansion radius at parameter `d`**: `3N / (108 P)^d`. -/
def bigR (P N d : ℕ) : ℕ := N * 3 / (108 * P) ^ d

theorem bigR_mul_le (P N d : ℕ) : bigR P N d * (108 * P) ^ d ≤ N * 3 :=
  Nat.div_mul_le_self _ _

theorem le_bigR_of_le (hP : 1 ≤ P) {N d K : ℕ} (h : (108 * P) ^ d * K ≤ N * 3) :
    K ≤ bigR P N d := by
  have hA : 0 < (108 * P) ^ d := by positivity
  unfold bigR
  rw [Nat.le_div_iff_mul_le hA, mul_comm]
  exact h

/-- **The radius exceeds every constant eventually.** -/
theorem eventually_le_bigR (hP : 1 ≤ P) (d K : ℕ) : ∀ᶠ N : ℕ in atTop, K ≤ bigR P N d := by
  filter_upwards [eventually_ge_atTop ((108 * P) ^ d * K)] with N hN
  exact le_bigR_of_le hP (hN.trans (by omega))

/-! ### Expansion at any `d`, whp -/

/-! ### Consequences at one sample -/

/-! ### Whp forms -/

end Sparse

end Critical

end Cnf

end Redundancy
