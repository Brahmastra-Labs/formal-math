import Redundancy.Separation.WalkCutReduce

/-!
# The cut condition: first moment

The first moment for the cut condition, and the separation conditional on it. Serves Proposition 10.
-/

/-! ## The cut condition as a first moment over label unions

By a lift violating `Cut0` at scale `t` has a label union `Q` (a set of
positions closed under labels) with `168 |ends Q| < min(|Q|, m - |Q|)` and
`42 t < 50 min(|Q|, m - |Q|)`; being a label union puts `φ` in the event `Fev Q` .
* `cutSets m t`: these position sets. `cutBad_sub`: the `φ` violating `Cut0` lie in
  `⋃_{Q ∈ cutSets} Fev Q`. -/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

/-- **The position sets of a bad cut**: few runs, and both sides large. -/
def cutSets (M t : ℕ) [NeZero M] : Finset (Finset (Fin M)) :=
  univ.filter fun Q => 168 * (ends Q).card < min Q.card (M - Q.card) ∧
    42 * t < 50 * min Q.card (M - Q.card)

section CutBad

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

theorem wr_occ (φ : Fin 1986 → Equiv.Perm (Fin N)) (s : Fin (331 * N)) :
    ((Wr hM φ).occ s).card = 6 := liftW_occ hM (psi φ) s

end CutBad

end WalkFacts

end Redundancy
