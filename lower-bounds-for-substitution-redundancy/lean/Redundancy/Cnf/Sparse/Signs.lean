import Redundancy.Models.LayeredXor.Model

/-!
# Sign vectors

The type of sign vectors used to choose the signs of the clauses of a 3-CNF, one bit per pair of
layers and variable. Used for the local deficit of Theorem 2.
-/

/-! ## The layered CNF model

Fix `P` (the number of layer pairs) and `N` (triples per layer); there are
`n = 3N` variables and `L = 2P` layers, indexed by `Fin P × Bool`.

* A **sample** `ω = (π, s)` is a permutation `π ℓ` of the variables for each layer `ℓ` and a
  bit `s i x` for each pair `i` and variable `x`.
* Layer `ℓ` cuts the slots into the `N` consecutive triples, exactly ;
  the **position** `(ℓ, t)` reads the three variables `lrv π (ℓ, t)`. Every variable lies in
  exactly one position of each layer (`card_lreaders`).
* The **clause** at position `(ℓ, t)` is the forbidden face `lclause ω (ℓ, t)` that sets each
  of its variables `x` to `lval s ℓ x = s ℓ.1 x xor ℓ.2`. So in the two layers `(i, false)`
  and `(i, true)` of pair `i`, the variable `x` is forbidden at both values: **every variable
  has exactly `P` occurrences with each value** before cleanup (balanced, paired signs).
* **Cleanup** (`ldeleted`) is `RandomXor.deleted` on the supports: one position of each
  inclusion-minimal configuration of `1 ≤ j ≤ 4` positions on at most `2j` variables. It
  depends on `π` only, not on the signs.

With `P = 9` (`L = 18`, density `6`) the first moment of satisfying assignments is
`(2 (7/8)^6)^n ≈ 0.898^n`, also with the paired signs. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor

variable {P N : ℕ}

/-- The sign bits of a sample, one per pair and variable. -/
abbrev Signs (P N : ℕ) := Fin P → Fin (N * 3) → Bool

end Sparse

end Cnf

end Redundancy
