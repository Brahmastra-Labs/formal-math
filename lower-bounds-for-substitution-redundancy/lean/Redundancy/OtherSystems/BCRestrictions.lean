import Redundancy.Cnf.Sparse.Constants
import Redundancy.Cnf.Sparse.Signs
import Redundancy.Cnf.SmallThreshold

/-!
# Restrictions for BC⁻ and RAT⁻

The restrictions used for the BC⁻ and RAT⁻ size lower bound leave no variable free and keep the
expansion of small sets. Used for
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Restrictions for the BC⁻ / RAT⁻ lower bound

* **Untouched literals** (`Untouched F ρ x b`): some clause forbidding `x = b` has no variable of
  `supp ρ` other than `x`. `NoPureUnder F ρ`: every literal is untouched.
* **The packaged restrictions** (`bcSafeRestrictions`): at the constants, positive
  count, relative expansion `RelExpanderF F ρ R 7`, support `≤ layeredW`, spread `2^{layeredB}` for
  faces
  wider than `layeredW`, no free variable, `NoPureUnder`. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Sparse Filter

variable {n : ℕ}

/-! ### Untouched literals and free variables -/

/-- **The literal `x = b` is untouched by `ρ`**: some clause forbidding `x = b` has no variable
of `ρ` other than `x`. -/
def Untouched (F : Finset (Pattern n)) (ρ : Pattern n) (x : Fin n) (b : Bool) : Prop :=
  ∃ Q ∈ F, (x, b) ∈ Q.fixed ∧ ∀ y ∈ Q.support, y ≠ x → y ∉ ρ.support

/-- **No restricted pure literal**: every literal is untouched. -/
def NoPureUnder (F : Finset (Pattern n)) (ρ : Pattern n) : Prop :=
  ∀ x b, Untouched F ρ x b

/-! ### Set variables stay crit-ready -/

/-! ### Falsify-only restrictions -/

/-! ### The width-one necessary condition -/

/-! ### The packaged restrictions -/

/-! ### The size lower bound, given the width-level families -/

/-! ### The layered model -/

end Cnf

end Redundancy
