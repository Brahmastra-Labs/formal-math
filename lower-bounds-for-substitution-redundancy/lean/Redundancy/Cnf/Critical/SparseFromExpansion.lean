import Redundancy.OtherSystems.BCLower
import Redundancy.Cnf.Critical.RobustCentres
import Redundancy.Cnf.Critical.Parameters

/-!
# Local sparsity from expansion

Strong expansion of small sets of clauses below a radius implies local sparsity. Used for Theorem 2.
-/

namespace Redundancy

namespace Cnf

namespace Critical

namespace Sparse

open Redundancy.Cnf.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Filter

variable {P N : ℕ}

/-- **Strong expansion below `d` is local sparsity.** -/
theorem sparse_of_expD {n : ℕ} {F : Finset (Pattern n)} {R d J : ℕ}
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hJR : J ≤ R) (hJd : J < d) :
    ∀ C ⊆ F, C.card ≤ J → 2 * C.card ≤ (C.biUnion Pattern.support).card := by
  intro C hC hCJ
  have h := hexp C hC (hCJ.trans hJR)
  by_contra hlt
  push Not at hlt
  have h1 : (2 * d - 1) * C.card + C.card = 2 * d * C.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h2 : d * ((C.biUnion Pattern.support).card + 1) ≤ d * (2 * C.card) :=
    Nat.mul_le_mul_left d hlt
  nlinarith

end Sparse

end Critical

end Cnf

end Redundancy
