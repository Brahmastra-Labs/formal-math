import Redundancy.Deletion.BoundedErasure
import Redundancy.Cnf.Critical.RadiusConstants

/-!
# Hitting few clauses twice

Every set of at most `dd` clauses is hit twice by a setting of at most `2·dd` variables, under local
sparsity. Used for Theorem 3(c).
-/

/-! ## The local statement

`DblHitLocal F c dd`: for every set `Er` of at most `dd` clauses of `F`
there is a setting `τ` of at most `2 dd` variables that satisfies every clause of `Er` twice and
whose blocks (all clauses hold, two critical clauses) are satisfiable together with `τ`
on every set of at most `c · 2 dd` centres. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

/-- **The local statement.** Every set of at most `dd` clauses is hit twice by a setting of at
most `2 dd` variables that is block-satisfiable on every set of at most `c · 2 dd` centres. -/
def DblHitLocal {n : ℕ} (F : Finset (Pattern n)) (c dd : ℕ) : Prop :=
  ∀ Er : Finset (Pattern n), Er ⊆ F → Er.card ≤ dd → ∃ τ : Pattern n, τ.width ≤ 2 * dd ∧
    (∀ Q ∈ Er, DblHit τ Q) ∧ ∀ E : Finset (Fin n), E.card ≤ c * (2 * dd) → BSat F E τ.fixed

end Critical

end Cnf

end Redundancy
