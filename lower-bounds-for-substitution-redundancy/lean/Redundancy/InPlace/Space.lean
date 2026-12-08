import Redundancy.InPlace.Defs

/-!
# Extended resolution in its own cube

The statement that extended resolution placed in the formula's own cube simulates extended
resolution, used in Corollary 8.
-/

/-! ## Extension space

* `ERLiveNameElim p`: an `ERLive univ` refutation of `F` placed in a larger cube gives one
  in `F`'s own cube.
  - So the extension-space question is a pure statement about ER, with the same shape as the
    Buss–Thapen restriction question (`DRATvsER.NameElim`), but for a strictly weaker system.

* are proved reductions, with no hypothesis beyond the named Props.
* The 3-XOR construction (the answer, for DRAT⁻ = DSPR⁻, to the Buss–Thapen question on
  3-XOR) is a paper proof checked by an independent DRAT⁻ checker on instances. It enters Lean
  only as the named Prop `XorTight` (`Redundancy.Deletion.DRATTight`). -/

namespace Redundancy

namespace ERSpace

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER

variable {n : ℕ}

/-! ### Names -/

/-! ### ER with extension space `n`, inside DRAT⁻ -/

/-- **ER in its own cube simulates ER** (a statement, used as a hypothesis): an ER refutation of
`F`,
placed on the first `n` variables of an `N`-cube, of size `m`, gives an `ERLive univ`
refutation of `F` in its own `n`-cube (names recycled, at most `n` variables live) with at most
`q (N + |F| + m)` steps. -/
def ExtSpaceSim (q : ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (h : n ≤ N) (F : Finset (Pattern n)) (L : List (FaceERStep N)),
    FaceERRefutes (F.image (Pattern.lift (cubeEmb h))) L →
      ∃ (G : Finset (Pattern n)) (k : ℕ), ERLive univ F G k ∧ Pattern.empty n ∈ G ∧
        k ≤ q (N + F.card + faceERSize L)

/-! ### The extension-space question is name elimination for recycled ER -/

/-! ### Name supply in a tight 3-XOR system -/

end ERSpace

end Redundancy
