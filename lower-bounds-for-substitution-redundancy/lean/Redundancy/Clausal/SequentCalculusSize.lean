import Redundancy.Clausal.Basic

/-!
# The size of a sequent

The number of symbols of a sequent, as counted by `lkSize`, and its behaviour under the translation
of formulas. Used for Proposition 11(a).
-/

namespace Redundancy.Clausal


variable {n : ℕ} {F : CNF n}

/-! ### Formulas -/

/-! ### Sizes of proofs -/

/-- The size of a sequent, as counted by `lkSize`. -/
def seqSize (Γ : Sequent n) : ℕ := (Γ.map LKFm.size).sum + 1

theorem lkSize_cons (Γ : Sequent n) (L : List (Sequent n)) :
    lkSize (Γ :: L) = seqSize Γ + lkSize L := by
  simp [lkSize, seqSize]

/-! ### Growing a proof -/

/-! ### Excluded middle -/

end Redundancy.Clausal
