import Redundancy.Foundations.RandomClauses.Clauses
import Redundancy.Cnf.Sparse.Constants
import Redundancy.Cnf.LocalDeficit.NearRigidLarge
import Redundancy.Cnf.LocalDeficit.NearRigidLayered

/-!
# Conditional assembly for sparse 3-CNF formulas

Given local deficit, the map bound, the obstruction bound and rigidity for maps moving few
variables, a sparse 3-CNF with the structural properties is unsatisfiable and SR⁻ refutations are
exponentially long. The constant `deficitRadius` used by the regular model is defined here. Used for
Theorem 2.
-/

/-! ## The layered SR⁻ lower bound, conditional on the four hypotheses

Write `n = 3N`, `Δ = 2P`, `R = sparseR Δ n`, `k = sparseK Δ n`, `w = layeredW n K₀ Δ`,
`b = layeredB n K₀ Δ` (the constants of `Redundancy/Cnf/Sparse/Constants.lean`).

* **Structure (proved here from the model).**
* **The four hypotheses**, as properties of a sample: the local deficit
  `LocalDeficit (layF ω) γn γd T`, the map bound `MapBound (layF ω) μn μd T`, the obstruction
  bound `ObstrBound` at the restrictions `layeredRhoAt`, and `ResidualRigid` for maps moving
  fewer than `t₀` variables. The last two quantify over the proof of `CNF3SparseD` (any proof
  gives the same restrictions), so each hypothesis is a plain `Prop` of `ω`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset Counting NearAutomorphism
open XorExpansion XorRigidity RandomXor RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### Structure from the model -/

/-! ### The near-rigid reduction with a per-variable deficit bound -/

/-! ### The hypotheses and the deterministic lower bound -/

/-! ### The probability form -/

/-! ### Discharging the model events -/

theorem prob_le_of_card_le {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop)
    [DecidablePred p] {ε : ℝ}
    (h : (((univ : Finset α).filter p).card : ℝ) ≤ ε * Fintype.card α) :
    uniformProbability p ≤ ε := by
  classical
  unfold uniformProbability
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  refine le_of_eq_of_le ?_ h
  rw [Fintype.card_subtype]

/-! ### The side conditions, for explicit parameters -/

/-- The parameter `T` of local deficit–map bound: `R / (2P)` with `R = sparseR (2P) n`. -/
def deficitRadius (P N : ℕ) : ℕ := sparseR (2 * P) (N * 3) / (2 * P)

theorem le_layT {P N C : ℕ} (hP : 1 ≤ P) (hN : C * (2 * P) * sparseA (2 * P) ≤ N) :
    C ≤ deficitRadius P N := by
  unfold deficitRadius
  have hA : 0 < sparseA (2 * P) := by unfold sparseA; positivity
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : C * (2 * P) ≤ N * 3 / sparseA (2 * P) := by
    rw [Nat.le_div_iff_mul_le hA]
    nlinarith
  unfold sparseR sparseK
  omega

end Sparse

end Cnf

end Redundancy
