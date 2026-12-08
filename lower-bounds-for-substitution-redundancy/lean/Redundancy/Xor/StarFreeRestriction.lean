import Redundancy.Deletion.XorNarrow
import Redundancy.Deletion.DeletionBudget
import Redundancy.Deletion.XorReleasedSystems
import Redundancy.Xor.Generators

/-!
# The system clauses meeting a set of variables

The clauses of a parity system that meet a set `Y`, and the clauses of the equations avoiding
`Y`.
-/

namespace Redundancy

namespace StarFree

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow Cnf.Critical

variable {n : ℕ}

/-- The system clauses meeting `Y`. -/
noncomputable def starOf {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ParityBoard n ι)
    (Y : Finset (Fin n)) : Finset (Pattern n) := by
  classical
  exact (board T).filter fun Q => ∃ x ∈ Y, x ∈ Q.support

section LowerBound

variable {m : ℕ}

theorem keep_of_disjoint (T : ParityBoard n (Fin m)) (Y : Finset (Fin n)) :
    ∀ u, Disjoint (vars T u) Y → ∀ B ∈ T.group u, B.toPattern ∈ board T \ starOf T Y := by
  classical
  intro u hdis B hB
  refine mem_sdiff.mpr ⟨mem_board.mpr ⟨u, B, hB, rfl⟩, fun hBE => ?_⟩
  unfold starOf at hBE
  obtain ⟨-, y, hyY, hyB⟩ := mem_filter.mp hBE
  obtain ⟨c', hc'⟩ := (Pattern.mem_support_iff _ y).mp hyB
  exact disjoint_left.mp hdis (mem_vars_of_blocker hB hc') hyY

end LowerBound

end StarFree

end Redundancy
