import Redundancy.Xor.Propagation.PRRelativeRigidity

/-!
# The hypothesis for lower bounds with deletion

Which hypothesis turns the restriction argument for SR⁻ into a size lower bound for derivations with
deletion. Used for Theorem 3.
-/

/-! ## The DSR⁻ lower-bound interface

The SR⁻ lower bounds keep one invariant: *no face of the current
family is a member of the consistency family `H`*. Erasing a face cannot break this, so
deletion steps cost nothing. What deletion changes is the rigidity call: the blanket `Q` that
the witness must reach has to be in the *current* family, not in the system.

- The lower bounds here are conditional interfaces. **No system is shown to satisfy any of their
  hypotheses**, and no lower bound for a deletion system is proved.
- The rigidity conclusion here asks in addition that the blanket reached has width
  `≤ max w 3`. On the system this is automatic. -/

namespace Redundancy

namespace DSRLowerBound

open Finset NearAutomorphism XorRigidity XorExpansion

variable {n : ℕ}

/-! ### A traced deletion system -/

/-! ### The two steps -/

/-! ### The invariant, with a moving family -/

/-! ### Size lower bounds -/

section Boards

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Sanity: the hypothesis contains the SR⁻ one -/

/-- A system with an odd dependency has no hole. -/
theorem patternHoles_board_eq_empty {T : ParityBoard n ι} {D : Finset ι}
    (hD : OddDependency T D) : patternHoles (board T) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  have hodd := hD.odd_violated v
  have hne : (D.filter fun w => w ∈ T.violated v).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h] at hodd
    simp at hodd
  obtain ⟨u, hu⟩ := hne
  obtain ⟨B, hB, hc⟩ := (T.mem_violated_iff v u).mp (mem_filter.mp hu).2
  exact mem_patternHoles.mp hv _ (mem_board.mpr ⟨u, B, hB, rfl⟩)
    ((B.toPattern_covers_iff v).mpr hc)

/-! ### The fixed-family hypothesis fails -/

end Boards

end DSRLowerBound

end Redundancy
