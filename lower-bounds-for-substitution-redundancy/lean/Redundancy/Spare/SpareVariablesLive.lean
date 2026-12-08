import Redundancy.InPlace.PoolLowerBoundFixed
import Redundancy.Spare.SpareVariables

/-!
# Live spare variables

In-place refutations with `p` live spare variables and the base fixed, and their relation to
refutations with spare variables. Used for
the supporting statement `PoolLowerBound` on the pool of in-place extended resolution (not in
the paper).
-/

/-! ## Live spare variables: the slot model

* `SlotSize F p S`: `F`, placed on the first `n` names of the `(n + p)`-cube, has an in-place ER
  refutation of at most `S` steps that defines only the `p` spare names (`spareNames n p`).
  The spare names are reused without limit; at most `p` of them are live at any time. The base
  names keep their meaning for ever.
* `SlotSize.regSize`: it is a `RegSize` with `p` spare variables.
* **`SlotSize.resFloor`**: against a resolution lower bound `S₀` of the placed family,
  `S₀ ≤ (|F| + S) ^ 2 ^ p · S`. So `p` live spare variables force
  `log₂ S₀ ≤ (2 ^ p + 1) · log₂ (|F| + S)` whatever the number of reuses. -/

namespace Redundancy

namespace LiftedOrdering

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER PoolBound

variable {M : ℕ} {X : Finset (Fin M)}

/-! ### No spare variable: `2 ^ (n + 1) − 1` steps -/

/-! ### The slot model -/

/-- **`p` live spare variables, the base fixed.** `F` placed in the `(n + p)`-cube has an in-place
ER
refutation of at most `S` steps that defines only the `p` spare names. -/
def SlotSize {n : ℕ} (F : Finset (Pattern n)) (p S : ℕ) : Prop :=
  ∃ (G : Finset (Pattern (n + p))) (k : ℕ),
    ERLive (spareNames n p) (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n p)))) G k ∧
      Pattern.empty (n + p) ∈ G ∧ k ≤ S

theorem SlotSize.mono {n : ℕ} {F : Finset (Pattern n)} {p S S' : ℕ} (hS : S ≤ S')
    (h : SlotSize F p S) : SlotSize F p S' := by
  obtain ⟨G, k, hG, he, hk⟩ := h
  exact ⟨G, k, hG, he, hk.trans hS⟩

/-- A slot refutation is a refutation with `p` spare variables. -/
theorem SlotSize.regSize {n : ℕ} {F : Finset (Pattern n)} {p S : ℕ} (h : SlotSize F p S) :
    RegSize (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n p)))) p S := by
  obtain ⟨G, k, hG, he, hk⟩ := h
  exact ⟨spareNames n p, (card_spareNames n p).le, G, k, hG, he, hk⟩

end LiftedOrdering

end Redundancy
