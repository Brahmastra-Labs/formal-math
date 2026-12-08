import Redundancy.Cnf.Final
import Redundancy.Cnf.Sparse.Binomials
import Redundancy.Cnf.Sparse.Inequalities

/-!
# Local deficit

The local deficit property of a 3-CNF: every set of variables in a range of sizes leaves a linear
number of exceptional clauses under every recolouring. Used for Theorem 2.
-/

/-! ## local deficit with high probability

Fix `P ≥ 290`, `C = ⌈P/4⌉`, `t_max = n / 2^16` and `z = 1/81`. A sample
`ω = (π, s)` fails local deficit only if

1. `π` is not occurrence-sparse (`¬ LOccSparse π C t_max`), at most a
   `J² · 3/n + 2 · 2^{−J}` fraction (`card_not_lOccSparse_le_const`);
2. `π` has more than `D` deletions, at most a `4 (54P)^4 / (D + 1)` fraction (Markov,
   `lcard_delBad_le`); or
3. `π` is good and the signs are bad: for each good `π`, at most a
   `4 / ((z + 7/8)^D z) · 2^{−(t_max + 1)}` fraction of the sign vectors
   (`localDeficit_layered`), which tends to `0` for fixed `D`.

The sign side condition of `localDeficit_layered` is
`e · 13122 · (575/648)^{⌊2P/3⌋} ≤ 2^{−18}` (`sign_cond`), proved with `e ≤ 3`: it holds at
`⌊2P/3⌋ = 193` and fails at `192` even with the exact value of `e` (`192 · 0.11952 < 22.96`).
So **`P₁ = 290`** (`⌊580/3⌋ = 193`, `⌊578/3⌋ = 192`) is the exact threshold of this route, with
`c = 2^{−16}` from `occSparse_whp_const` and `z = 1/81`. The other side condition
`(16 + C) T + 3D ≤ P T` holds eventually because `T = deficitRadius P N` grows linearly and
`P − 16 − ⌈P/4⌉ ≥ 1`.

* `card_prod_bad_le`: the counting split over `π`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor Counting Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-- **The counting split over the first coordinate.** -/
theorem card_prod_bad_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (Q : α × β → Prop) [DecidablePred Q] (S : Finset α) {b : ℝ}
    (h : ∀ a ∉ S, (((univ : Finset β).filter fun y => Q (a, y)).card : ℝ) ≤ b) (hb : 0 ≤ b) :
    (((univ : Finset (α × β)).filter Q).card : ℝ) ≤
      S.card * Fintype.card β + Fintype.card α * b := by
  classical
  have hsplit : ((univ : Finset (α × β)).filter Q).card =
      ∑ a : α, ((univ : Finset β).filter fun y => Q (a, y)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (card_filter _ _).symm
  rw [hsplit, Nat.cast_sum]
  calc ∑ a : α, (((univ : Finset β).filter fun y => Q (a, y)).card : ℝ)
      ≤ ∑ a : α, ((if a ∈ S then (Fintype.card β : ℝ) else 0) + b) := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ S
        · rw [if_pos ha]
          have : (((univ : Finset β).filter fun y => Q (a, y)).card : ℝ) ≤ Fintype.card β := by
            exact_mod_cast (card_filter_le _ _).trans (by rw [card_univ])
          linarith
        · rw [if_neg ha, zero_add]; exact h a ha
    _ = S.card * Fintype.card β + Fintype.card α * b := by
        rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
          nsmul_eq_mul, nsmul_eq_mul]

/-- `deficitRadius` grows without bound. -/
theorem eventually_le_layT (hP : 1 ≤ P) (C : ℕ) : ∀ᶠ N : ℕ in atTop, C ≤ deficitRadius P N := by
  filter_upwards [eventually_ge_atTop (C * (2 * P) * sparseA (2 * P))] with N hN
  exact le_layT hP hN

end Sparse

end Cnf

end Redundancy
