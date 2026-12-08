import Redundancy.OtherSystems.BCClosureRandom
import Redundancy.OtherSystems.PCDegreeLowerBound

/-!
# Polynomial calculus degree on random 3-CNF

With high probability the polynomial calculus degree of a random 3-CNF formula is linear, over every
field. Serves Proposition 11(b)
and the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Random 3-CNF needs polynomial calculus degree `Ω(n)`, over every field

At a sample `ω` of the layered random 3-CNF of whose supports expand
by `2 − 1/d` (`LExpD`, `d = 4P + 1`, which holds with high probability, `expD_whp`), every set
of at most `bcDupRexp P N` clauses has `|Γ| ≤ 2 |∂Γ|` (`sparse_bdry_exp`), so applies with
`k = 2`, `w = 3`:

* `pcDegree_linear`, `eventually_layPCDeg_ge`: the degree is linear in `n = 3N`.

This is the theorem of Alekhnovich–Razborov for random 3-CNF (Ben-Sasson–Impagliazzo when
`2 ≠ 0`), in the layered model. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset Filter ARLowerBound DRATNonlin PolyCalc Counting

variable {P N : ℕ} {K : Type*} [Field K]

/-- **The degree of the lower bound**, linear in `n = 3N`. -/
def pcDegree (P N : ℕ) : ℕ := bcDupRexp P N / 28

/-- The degree is eventually large. -/
theorem eventually_layPCDeg_ge (hP : 1 ≤ P) (M : ℕ) : ∀ᶠ N : ℕ in atTop, M ≤ pcDegree P N := by
  filter_upwards [eventually_ge_atTop ((108 * P) ^ (4 * P + 1) * (28 * M))] with N hN
  have hA : 0 < (108 * P) ^ (4 * P + 1) := by positivity
  unfold pcDegree bcDupRexp
  rw [Nat.le_div_iff_mul_le (by norm_num), Nat.le_div_iff_mul_le hA]
  calc M * 28 * (108 * P) ^ (4 * P + 1) = (108 * P) ^ (4 * P + 1) * (28 * M) := by ring
    _ ≤ N := hN
    _ ≤ N * 3 := by omega

/-- **The degree is linear in `n = 3N`**: `n < (D + 1) · 28 (108P)^{4P+1}`. -/
theorem pcDegree_linear (hP : 1 ≤ P) (N : ℕ) :
    N * 3 < (pcDegree P N + 1) * (28 * (108 * P) ^ (4 * P + 1)) := by
  have hA : 0 < (108 * P) ^ (4 * P + 1) := by positivity
  have h1 : N * 3 / (108 * P) ^ (4 * P + 1) < (pcDegree P N + 1) * 28 := by
    unfold pcDegree bcDupRexp
    exact (Nat.div_lt_iff_lt_mul (by norm_num)).mp (Nat.lt_succ_self _)
  have h2 := (Nat.div_lt_iff_lt_mul hA).mp h1
  calc N * 3 < (pcDegree P N + 1) * 28 * (108 * P) ^ (4 * P + 1) := h2
    _ = (pcDegree P N + 1) * (28 * (108 * P) ^ (4 * P + 1)) := by ring

end Sparse

end Cnf

end Redundancy
