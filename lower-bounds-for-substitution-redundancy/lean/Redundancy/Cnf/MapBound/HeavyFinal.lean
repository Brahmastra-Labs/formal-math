import Redundancy.Cnf.Final

/-!
# The heavy part of the map bound

The SR⁻ lower bound conditional on the heavy count: the numerical gap between the deficit and the
heavy budget. Used for Theorem 2.
-/

/-! ## local deficit ∧ map bound from `HeavyHit`, with the gap satisfied

Write `γ = gammaOf P` and `heavyBudget P = 16 γ − 8`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor Counting NearAutomorphism Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### The gap fails at `γ = 1` -/

/-! ### The heavy budget and the gap -/

/-! ### map bound from the heavy count -/

theorem prob_or_le {α : Type*} [Fintype α] (p q : α → Prop) :
    uniformProbability (fun a => p a ∨ q a) ≤ uniformProbability p + uniformProbability q := by
  classical
  unfold uniformProbability
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  have : (univ.filter fun a => p a ∨ q a).card ≤
      (univ.filter p).card + (univ.filter q).card := by
    rw [filter_or]; exact card_union_le _ _
  exact_mod_cast this

/-- The light-count parameter `d` making `4 P (N/d) ≤ deficitRadius P N`. -/
def heavyD (P : ℕ) : ℕ := 4 * P * (2 * P) * sparseA (2 * P)

theorem light_cond (hP : 1 ≤ P) (N : ℕ) :
    2 * 1 * (2 * P) * (1 * (N / heavyD P)) ≤ 1 * deficitRadius P N := by
  have h := le_layT (P := P) (N := N) (C := 4 * P * (N / heavyD P)) hP (by
    calc 4 * P * (N / heavyD P) * (2 * P) * sparseA (2 * P) = N / heavyD P * heavyD P := by
          unfold heavyD; ring
      _ ≤ N := Nat.div_mul_le_self _ _)
  calc 2 * 1 * (2 * P) * (1 * (N / heavyD P)) = 4 * P * (N / heavyD P) := by ring
    _ ≤ 1 * deficitRadius P N := by omega

end Sparse

end Cnf

end Redundancy
