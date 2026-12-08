import Redundancy.OtherSystems.BCClosure
import Redundancy.OtherSystems.BCClosureExpansion
import Redundancy.Cnf.Sparse.ConstantBounds

/-!
# BC⁻ and RAT⁻ widths on random 3-CNF

The radius constants of the block-peeling argument on random 3-CNF formulas.
-/

/-! ## The width lower bound on the layered model

On a sample with no excess and `(2 − 1/d)` expansion for `d = 4P + 1`
(), deterministically:

* the cleaned formula `layF ω` has three variables per clause, degree `≤ 2P`, clauses meeting
  in at most one variable (`sparse_twoMeet`, from `sparse_ls`) and every literal forbidden by
  `≥ P − 1 ≥ 4` clauses (`sparse_lit4`);
* the block-expansion family `dupFamily` is a `k`-consistency family for
  `F' = F ∧ ⋀ₓ crit_x` with `k = bcDupK P N = R' / (2c)`, linear in `n`;

`bcMinus_width_floor_layered`: for `P ≥ 8` and every `ε > 0`, eventually all but an `ε`
fraction of samples are unsatisfiable and carry this width lower bound. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Filter

variable {P N : ℕ}

/-! ### Deterministic properties of the cleaned formula -/

theorem card_nbhd_le {n D : ℕ} {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D) (x : Fin n) :
    (nbhd F x).card ≤ 1 + 3 * D := by
  classical
  unfold nbhd
  refine (card_insert_le _ _).trans ?_
  have : ((F.filter fun Q => x ∈ Q.support).biUnion Pattern.support).card ≤ 3 * D := by
    refine card_biUnion_le.trans ?_
    calc ∑ Q ∈ F.filter (fun Q => x ∈ Q.support), Q.support.card
        = ∑ _Q ∈ F.filter (fun Q => x ∈ Q.support), 3 :=
          sum_congr rfl fun Q hQ => h3 Q (mem_filter.mp hQ).1
      _ = 3 * (F.filter fun Q => x ∈ Q.support).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * D := Nat.mul_le_mul_left _ (hdeg x)
  omega

/-! ### The constants -/

/-- The expansion radius `n / (108P)^{4P+1}`. -/
def bcDupRexp (P N : ℕ) : ℕ := N * 3 / (108 * P) ^ (4 * P + 1)

/-! ### The deterministic lower bound -/

end Sparse

end Cnf

end Redundancy
