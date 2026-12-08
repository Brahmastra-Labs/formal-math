import Redundancy.Xor.InertSubstitutionsLinear

/-!
# Right-hand sides transported by inert substitutions

An inert substitution carries the sum of the right-hand sides along every dependency. Used for
Theorem 1.
-/

/-! ## Charge transport

Let `σ` be inert outside `X` on a system in which two constraints
share at most one variable.

**What this does not do.** It does not prove `NoInertRuin`, nor its relative form. The missing
pieces are:
1. a lower bound `r ≥ c · |coreMoved σ|` on the diagonal rank for every shape that can occur on
   the layered systems (it fails for shapes with few moved constraints relative to the core,
   e.g. hypergraph automorphisms, where `φ_* − 1` on dependencies has rank about half the moved
   constraints minus the core);
2. a union bound combining that charge saving with the hypergraph randomness. The charge saving
   alone is `2^{-Θ(s)}` per unsigned shape, against `n^{Θ(s)}` unsigned shapes with a core of
   size `s`, so it is too weak by itself for `s = Θ(n)`.
Both are open. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Onto is exact -/

/-! ### Charge transport -/

/-! ### Counting charges -/

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

end XorRigidity

end Redundancy
