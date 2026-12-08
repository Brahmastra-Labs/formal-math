import PaperDefinitions

/-!
# Clauses of the equations of a 3-XOR system

The clauses of a 3-XOR system, one for each equation and forbidden parity triple.
-/

namespace Redundancy

namespace StarFree

open Finset

variable {n : ℕ}

variable {S : Finset (Fin n)}

/-- The clause of an equation and a forbidden parity triple. -/
def eqClause {m : ℕ} (X : Xor3 n m) (t : Fin m × Bool × Bool × Bool) : Clause n :=
  {(X.i t.1, !t.2.1), (X.j t.1, !t.2.2.1), (X.k t.1, !t.2.2.2)}

theorem mem_cnf {m : ℕ} (X : Xor3 n m) (C : Clause n) :
    C ∈ X.cnf ↔ ∃ t : Fin m × Bool × Bool × Bool,
      (((t.2.1 ^^ t.2.2.1) ^^ t.2.2.2) ≠ X.rhs t.1) ∧ eqClause X t = C := by
  unfold Xor3.cnf
  simp only [mem_image, mem_filter, mem_univ, true_and]
  rfl

end StarFree

end Redundancy
