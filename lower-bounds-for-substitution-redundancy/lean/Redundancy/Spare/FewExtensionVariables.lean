import Redundancy.Systems.SubstitutionRedundancy

/-!
# Extended resolution with few extension variables

On random 3-XOR systems, extended resolution with few extension variables has a size lower bound
that degrades by a factor four per extension variable, and a matching quadratic upper bound.
Background for Theorem 9.
-/

/-! ## ER with `k` extension variables

An ER refutation of a system `F` on `n` variables runs in a larger cube of `N`
variables; every definition `z := g(a, b)` uses a fresh variable. Let `k` be the number of
definitions. Take any corner `a` of the large cube and evaluate the definitions on it, in the
order they are made (`evalRun`): this gives a corner `w*` satisfying every gate (`evalRun_gate`).
Restrict the whole run by `ρ = w*` on all variables read or defined by the gates (`ρ`) and keep
in the lines only the context `τ = a` on the gate inputs that are never defined (`τ`, at most
`2k` variables). Then

On the systems of `exists_board_srMinus_size_floor` every SR⁻ refutation, in particular every
sieve refutation, has `2^{n / prBs lpK} ≤ 2 · lines`. Hence: -/

namespace Redundancy

namespace FreshVariables

open Finset

variable {N : ℕ}

/-! ### Gluing a compatible context face -/

/-! ### Restricting an ER run and gluing the context back -/

/-! ### Evaluating the definitions -/

/-! ### Merging the slices -/

/-! ### Reading the refutation on the small cube -/

theorem lift_refl {n : ℕ} (P : Pattern n) : P.lift (Function.Embedding.refl (Fin n)) = P :=
  Pattern.eq_of_fixed_eq (by ext ib; simp [Pattern.lift])

/-! ### The threshold on the layered 3-XOR systems -/

end FreshVariables

end Redundancy
