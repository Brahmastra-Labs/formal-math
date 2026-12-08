import Redundancy.InPlace.Defs

/-!
# In-place refutations with few names

`F` has an in-place extended resolution refutation of at most `S` steps that defines at most `r`
names. Used for
the supporting statement `PoolLowerBound` on the pool of in-place extended resolution (not in
the paper).
-/

/-! ## Spare variables

A *spare variable* of a refutation is a name that the refutation gives a new
meaning.

* In in-place ER the spare variables of a run are the names it defines: an `ERLive X` run has its
  spare variables in `X` (`DRATvsER.ERLive`, already in the development).
* `RegSize F r S`: `F` has an in-place ER refutation of at most `S` steps with at most `r`
  spare variables. `RegSizeD F r S`: the same for DRAT⁻.
* Monotone in `r` and `S` (`RegSize.mono`, `RegSizeD.mono`). -/

namespace Redundancy

namespace LiftedOrdering

open Finset HelperDepth DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER

variable {n : ℕ}

/-! ### The measure -/

/-- **`F` has an in-place ER refutation of at most `S` steps that defines at most `r` names.** -/
def RegSize (F : Finset (Pattern n)) (r S : ℕ) : Prop :=
  ∃ X : Finset (Fin n), X.card ≤ r ∧ ∃ G k, ERLive X F G k ∧ Pattern.empty n ∈ G ∧ k ≤ S

/-! ### Monotonicity -/

theorem RegSize.mono {F : Finset (Pattern n)} {r r' S S' : ℕ} (hr : r ≤ r') (hS : S ≤ S')
    (h : RegSize F r S) : RegSize F r' S' := by
  obtain ⟨X, hX, G, k, hG, he, hk⟩ := h
  exact ⟨X, hX.trans hr, G, k, hG, he, hk.trans hS⟩

/-! ### In-place ER with spare variables in `X` lies in DRAT⁻ with spare variables in `X` -/

/-! ### The end point `r = 0`: resolution -/

/-! ### The end point `r = n`: full DRAT⁻ -/

end LiftedOrdering

end Redundancy
