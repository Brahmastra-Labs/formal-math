import Redundancy.Spare.FreshHybrid

/-!
# A free variable and consistency families

Every consistency family meets a one-line SR derivation once a variable is free, so the invariant of
the lower bounds cannot survive a free variable without the simulation of Theorem 9.
-/

/-! ## The free-variable obstruction

A variable `p` is *free* for a family `G` when no face of `G` reads it: the
fresh variables of a padded system, and the variables of `Y₀` on the restricted system `G|slice Y₀
a`
(`restrictBy_slice_avoids`).

The lower bound runs through `LineCheckedBy.not_mem_restricted`, whose conclusion is "no line of
the derivation lies in `H`", for narrow lines whose witnesses move few variables. With a free
variable that conclusion is false for every `H` and already for one line of width `1` whose witness
moves one variable. So no reformulation of the system facts alone (`TrivialKernel` relative to the
system's own variables, unique neighbours relative to them, …) can restore the chain: the invariant
itself must become derivation-dependent. The system facts that do fail are exactly the two that
quantify over all variables: `not_trivialKernel_of_free` and `not_hasUniqueNbr_of_free`; their
relative versions (quantifying over the system's variables) hold on the padded system and are not
the obstruction. -/

namespace Redundancy

namespace FreshNames

open Finset FreshVariables

variable {n : ℕ}

/-! ### Where free variables occur -/

/-- The fresh variables of a padded system are free. -/
theorem padded_free {N : ℕ} (hN : n ≤ N) (F : Finset (Pattern n)) {p : Fin N}
    (hp : n ≤ p.val) : ∀ P ∈ F.image (Pattern.lift (cubeEmb hN)), p ∉ P.support := by
  intro P hP hs
  obtain ⟨P₀, -, rfl⟩ := mem_image.mp hP
  obtain ⟨b, hb⟩ := ((P₀.lift (cubeEmb hN)).mem_support_iff p).mp hs
  obtain ⟨h, -⟩ := (mem_lift_fixed hN P₀ p b).mp hb
  omega

/-! ### The two system facts that fail -/

variable {ι : Type*}

end FreshNames

end Redundancy
