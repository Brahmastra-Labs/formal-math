import Redundancy.Cnf.Sparse.Binomials
import Redundancy.Xor.Retractions

/-!
# Light vertex maps

Vertex maps with bounded fibres and the positions they explain; definitions for the light part of
the map bound. Used for Theorem 2.
-/

/-! ## Hit positions of a vertex map on the layered hypergraph

`π : Perms P N` is the permutation part of a layered sample; its
`2PN` positions are the hyperedges (all of them, deleted ones included). `p` is a map of the
`n = 3N` vertices, `movedSet p` the vertices it moves and `fibre p a` its fibres.

* A position `r` is **hit** by `p` (`lhitSet π p`) if it meets `movedSet p` and `p` carries its
  three vertices onto the three vertices of some position (possibly `r` itself). It is
  **folded** (`lfoldSet`) if it meets `movedSet p` and two of its vertices have the same image.
  `lexplSet = lhitSet ∪ lfoldSet`.
* **The light event** `lLightBad P N g m`: some `p` with all fibres of at most `g` vertices
  explains at least `(3/2)(|movedSet p| + m)` positions.
* `card_lpinEx_mul_le`: prescribing the vertices of `z` positions costs `(3/n)^{3z}`,
  at `2P` layers (the port of `card_pinEx_mul_le`).

**The published statement (`InjHit`).** For every `P ≥ 1`, fibre bound `g ≥ 1`
and `d ≥ 1`, for all large `N`, outside a set of at most a `1/100` fraction of the `π`
(`card_lLightBad_le`, `eventually_card_lLightBad`), **every** vertex map `p` with fibres of at
most `g` vertices hits at most `(3/2) |movedSet p| + (3/2) (N/d)` positions:
`2 |lhitSet π p| < 3 (|movedSet p| + N/d)` (`hit_bound_of_not_mem`). Injective maps are the
case `g = 1`. The ratio `3/2` does not depend on `P`: `P` enters only the threshold on `N`.

**The bridge (`Redundancy.Cnf.MapBound.LightMapsClauses`).** For a signed map `σ` with no constants
on a
clause, a mapped clause of `layF ω` (`mapCl`) is the clause at a kept position hit by the
underlying vertex map of `σ`. Hence `MapBound (layF ω) 3(1+δ) 2 T`-type bounds for the maps of
`σ` that are light, with the exceptions listed there. -/

namespace Redundancy

namespace Cnf

namespace MapBound

open Finset RandomXor Sparse

variable {P N : ℕ}

/-! ### Hit, folded and explained positions -/

/-! ### Pinned positions at `2P` layers -/

end MapBound

end Cnf

end Redundancy
