import Redundancy.Xor.Propagation.SPRReduction

/-!
# Autarkies and inert maps

Autarkies of a CNF are inert maps, and a variable whose two unit clauses are both spoiled by inert
maps (for example a variable that occurs in no clause) caps the exponent of every hard family at `b
≤ 1`. A limit of the method of Theorems 2 to 4.
-/

/-! ## Autarkies against the rigidity field

For XOR systems with expansion no partial assignment satisfies every
constraint it touches. For a CNF this fails: a *pure literal* (a variable `x` that occurs with
one sign only) is an autarky, and so is any value of a variable that occurs in no clause. -/

namespace Redundancy

namespace Cnf

open NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Constant substitutions at one variable -/

/-- The substitution sending `x` to the constant `c` and every other variable to itself. -/
def constAt (x : Fin n) (c : Bool) : LitSubst n := fun i =>
  if i = x then .inl c else .inr (i, false)

/-! ### The obstruction -/

/-! ### Random formulas -/

variable {m : ℕ}

end Cnf

end Redundancy
