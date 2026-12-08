import Redundancy.Cnf.Sparse.Binomials

/-!
# Expansion of the clause sets up to a linear radius

`(2 − 1/d)` vertex expansion of the clause sets up to radius `n / (108P)^d`, with high probability,
for every fixed `d ≥ 1`. Used for Proposition 11(b) and
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Strong expansion of the layered supports

`LExpD π R d`: every set of `1 ≤ j ≤ R` positions reads at least
`(2 − 1/d) j` variables, i.e. `(2d − 1) j ≤ d V`. It fails only if some `j`-set reads at most
`w_j = ⌊((2d−1) j − 1)/d⌋` variables, with excess `e_j = 2j − w_j ≥ 1` and `d e_j ≥ j + 1`.
By `lcard_denseBad_le` such tuples are at most `(54P)^j (j/n)^{e_j} (n!)^{2P}`. Once
`(108P)^d R ≤ n`, the large terms are at most `2^{-j}`, the small ones (`j ≤ J`) at most
`(54P)^J J / n` (`lcard_expBadD_le`). So `LExpD π (n / (108P)^d) d` holds with high probability
(`expD_whp`). Short cycles (excess `0`) are allowed; excess `≥ 1` below size `d` is not, which
costs `O(1/n)`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor Filter

variable {P N : ℕ}

/-- The largest support of a `j`-set failing `(2 − 1/d)` expansion. -/
def expWd (d j : ℕ) : ℕ := ((2 * d - 1) * j - 1) / d

/-- The excess at a failing size. -/
theorem expWd_facts {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    expWd d j + (2 * j - expWd d j) = 2 * j ∧ 1 ≤ 2 * j - expWd d j ∧
      j + 1 ≤ d * (2 * j - expWd d j) := by
  have hdw : expWd d j * d ≤ (2 * d - 1) * j - 1 := Nat.div_mul_le_self _ _
  have hA : (2 * d - 1) * j + j = 2 * d * j := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hA1 : 1 ≤ (2 * d - 1) * j := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have hlt : expWd d j < 2 * j := by
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul_right d hge
    have h2 : 2 * j * d = 2 * d * j := by ring
    omega
  refine ⟨by omega, by omega, ?_⟩
  have he : d * expWd d j + d * (2 * j - expWd d j) = 2 * d * j := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hlt.le]; ring
  have h3 : d * expWd d j = expWd d j * d := mul_comm _ _
  omega

end Sparse

end Cnf

end Redundancy
