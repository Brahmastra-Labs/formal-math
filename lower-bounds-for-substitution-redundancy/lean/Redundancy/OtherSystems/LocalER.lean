import Redundancy.Foundations.ExtensionDepth

/-!
# Local extended resolution: the width bound

The cone of a variable (the variables of the formula it depends on, `erCone`), `s`-local extended
resolution (`ERLocal`), and its width lower bound. Serves Proposition 11(b).
-/

/-! ## Local extended resolution: unboundedly many helpers, each of bounded cone

bounds extended resolution by the *number* of helper
variables. Here the number is unbounded and the *locality* is bounded instead. Every helper
`z ↔ g(a, b)` ultimately depends on a set of original variables, its **cone** (`erCone`): an
original variable is its own cone, and the cone of `z` is the union of the cones of `a` and `b`.
A run is **`s`-local** (`ERLocal s L`) when every cone has at most `s` variables. Any number of
helpers and any nesting are allowed. This contains resolution (`s = 1`), fan-in-two helpers of
nesting depth `d` (`s = 2^d`, `erLocal_of_depth` in `Redundancy.OtherSystems.LocalERSize`), and, by
naming each term
with a helper, the lines of Res(`s`).

**The idea.** Evaluate the helpers in order (`erEval`): every corner `v` of the original
variables has one corner `erEval L v` satisfying all definitions, and its value at a variable `x`
only depends on `v` on the cone of `x` (`erEval_dep`). So a line `A` of the run, read on the
original variables, is decided by the `≤ s · |A|` variables of its cone (`coneOf`). The invariant
(`Inv`) carried along the run: *every face `R` of the original cube, of width `≤ K`, that sets
the whole cone of `A` and whose corners all evaluate into `A`, has a resolution derivation of
width `≤ K`* from the original blankets. A merge on a variable `i` costs the cone of `i`: at most
`s` more variables, glued back one at a time (`nd_of_slices`).

**Proved here (all for arbitrary systems, no probability).**

**Novelty.** The width statement is the standard "a width-`W` Res(`s`) refutation gives a
width-`s (W + 1)` resolution refutation" (folklore; implicit in Atserias–Bonet–Esteban 2002 and
Segerlind–Buss–Impagliazzo 2004), here for the helper formulation with arbitrary nesting and
unboundedly many helpers. It is a reproduction, not a new result. -/

namespace Redundancy

namespace LocalER

open Finset HelperDepth

variable {n : ℕ}

/-! ### Faces: agreement, differences, slices -/

/-! ### Pullbacks: an evaluation with cones, and the invariant -/

/-! ### The pullback of an ER run: evaluating helpers, cones -/

/-- The cones after a run started with the cones `c`. -/
def erConeFrom : List (FaceERStep n) → (Fin n → Finset (Fin n)) → Fin n → Finset (Fin n)
  | [], c => c
  | .sieve _ :: L, c => erConeFrom L c
  | .extend z a b _ :: L, c => erConeFrom L (Function.update c z (c a ∪ c b))

/-- **The cone of a variable**: the original variables it ultimately depends on. An undefined
variable is its own cone; the cone of a helper `z ↔ g(a, b)` is the union of the cones of `a`
and `b`. -/
def erCone (L : List (FaceERStep n)) : Fin n → Finset (Fin n) := erConeFrom L fun x => {x}

/-- **`s`-local ER**: every variable has a cone of at most `s` original variables. The number of
helpers and their nesting depth are not bounded. -/
def ERLocal (s : ℕ) (L : List (FaceERStep n)) : Prop := ∀ x, (erCone L x).card ≤ s

/-! ### The width theorem -/

end LocalER

end Redundancy
