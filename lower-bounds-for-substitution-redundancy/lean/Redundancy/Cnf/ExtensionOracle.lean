import Redundancy.Counting.MetaTheoremExp

/-!
# The extension oracle of a CNF

The exact extension oracle of a CNF for the expansion families, its characterisation by small
unsatisfiable sub-formulas, and the reduction of rigidity to averaged rigidity. Used for Theorems 1
and 2.
-/

/-! ## The CNF oracle

Fix a CNF `F` (clauses as forbidden faces), a restriction `ρ` and constants
`c, k`.

* `CNFExactObstr F ρ c k β x`: **the exact oracle**, no member contains `β ∪ x`.
* `CNFSubObstr F ρ c k β x`: **the sub-formula oracle**, `β ∪ x` sets more than `k` literals, or
  some set `E ⊆ F` of at most `c · |vars(β ∪ x) \ supp ρ|` clauses is unsatisfiable together
  with `β ∪ x ∪ ρ`. This is the CNF-natural obstruction: a small sub-formula refuted by the
  partial assignment. It is value-sensitive (it reads the values of `β ∪ x`, not only the set of
  variables), which is what asks for.

**Why no weaker `Closed`.** `InertAt` quantifies over closed members, so a smaller `Closed`
makes `InertAt` easier to satisfy and the `rigid` field harder. `extend` forces the oracle to
contain the exact obstruction at every closed member. Hence `Closed := True` with the exact
oracle is the optimum of the interface for the `rigid` field, and the sub-formula oracle is the
same oracle in CNF terms. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Membership and patterns from settings -/

/-- The pattern of a consistent set of settings. -/
def ofLits (s : Finset (Fin n × Bool)) (h : ¬ Contra s) : Pattern n where
  fixed := s
  consistent i hi := h ⟨i, hi.1, hi.2⟩

@[simp] theorem ofLits_fixed (s : Finset (Fin n × Bool)) (h : ¬ Contra s) :
    (ofLits s h).fixed = s := rfl

/-! ### The two oracles -/

/-! ### The `extend` field -/

/-! ### `InertAt` for the exact oracle is non-rigidity -/

/-! ### The rigidity field for the CNF oracle -/

end Cnf

end Redundancy
