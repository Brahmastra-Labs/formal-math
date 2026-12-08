import Redundancy.Systems.SubstitutionRedundancy

/-!
# Unique neighbours in 3-XOR systems

The variables read by exactly one equation of a set. Used for the rigidity arguments of Theorem 1.
-/

namespace Redundancy

namespace NearAutomorphism

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The far moved set and unique-neighbour expansion -/

omit [DecidableEq ι] in
/-- The constraints meeting `M` in exactly one variable (unique neighbours of `M`). -/
def uniqueNbrs (T : ParityBoard n ι) (M : Finset (Fin n)) : Finset ι :=
  Finset.univ.filter fun w => (vars T w ∩ M).card = 1

/-! ### Unique neighbours that touch the neighbourhood of `x` -/

/-! ### Regime A: a witness moves many far variables -/

/-! ### Regime B, deterministic part: far constraints are copied or collapsed -/

/-! ### The remaining counting claim, and what it gives -/

end NearAutomorphism

end Redundancy
