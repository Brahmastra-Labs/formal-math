import Redundancy.Cnf.Sparse.Signs

/-!
# A numerical inequality

`8 (7/8)^(2P) ≤ 19/20` for `P ≥ 8`, used in the first moment of satisfying assignments. Used for
Theorem 2.
-/

/-! ## Unsatisfiability

Fix the permutations `π` and an assignment `v`. In pair `i`, write
`U = {x : s i x ≠ v x}`. A clause of layer `(i, false)` is falsified by `v` iff its triple
misses `U`, a clause of layer `(i, true)` iff its triple lies inside `U`. So "`v` satisfies every
kept clause of pair `i`" is the intersection of an **upper** set of `U` (every kept triple of
the even layer meets `U`) and a **lower** set (no kept triple of the odd layer lies in `U`).
Harris–Kleitman (`IsUpperSet.card_inter_le_finset`) bounds it by the product of the two
proportions, and each is exactly a product over the disjoint triples of its layer (`7/8` per
kept triple, `card_avoid_le`). The pairs are independent. Hence (`card_sat_le`)

  `#{s : layF (π, s) satisfiable} ≤ 2^n · 2^{Pn} · (7/8)^{#kept π}`,

with no condition on `π`. The paired signs do not change the first moment: it is the same
`2^n (7/8)^m` as for independent signs, as an upper bound. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor

variable {P N : ℕ}

/-! ### Avoiding a pattern on disjoint triples -/

/-! ### One pair of layers -/

/-! ### All pairs, and all assignments -/

theorem eight_mul_seven_eighths_lt {P : ℕ} (hP : 8 ≤ P) : 8 * (7 / 8 : ℝ) ^ (2 * P) ≤ 19 / 20 := by
  have : (7 / 8 : ℝ) ^ (2 * P) ≤ (7 / 8) ^ 16 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega)
  have h : (7 / 8 : ℝ) ^ 16 ≤ 19 / 160 := by norm_num
  linarith

end Sparse

end Cnf

end Redundancy
