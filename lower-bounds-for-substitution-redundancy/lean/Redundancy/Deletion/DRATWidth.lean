import Redundancy.Cnf.Blocked

/-!
# Narrow DRAT⁻ refutations

DRAT⁻ has narrow refutations of every unsatisfiable formula with a large independent set of
variables: eliminate the independent variables by Davis–Putnam, then refute the rest block by block.
Supporting material, not discussed in the paper.
-/

/-! ## Narrow DRAT⁻ refutations from freed variables

Lines are faces (`Pattern`), the system is `DelZone univ W` :
sieve steps, RUP lines, RAT lines with witness `x := c`, unrestricted erasures, every added face
of width `≤ W`; it is a fragment of DRAT⁻ (`DelZone.delChecked`). `Reach W G H`: the family `H`
is reached from `G` in it.

* **Brute force with a stack in freed variables** (`brute`). Order the remaining
  variables in a list `L` of *decisions* `inl x`, cut into blocks of `≤ b` decisions by
  *cuts* `inr q`, `q` a freed variable. A depth-first search keeps a context literal
  `γ` (`∅` or `q = 1`), the values `ρ` of the earlier blocks (implied by `γ` through unit
  propagation, `UPImp`) and the values `β` of the current block, and derives the face `γ ∪ β`:
  - at the end of `L` the values `ρ ∪ β` are a corner of the remaining variables, some face
    lies inside them, and `γ ∪ β` is a RUP line;
  - at a decision `x` derive `γ ∪ β ∪ {x = 0}` and `γ ∪ β ∪ {x = 1}`, then `γ ∪ β` (RUP), and
    erase the two;
  - at a cut `q` define `q ↔ γ ∧ β` by the blocked faces `{q = 1, l̄}` (`l ∈ γ ∪ β`) and
    `{q = 0} ∪ γ ∪ β` (RAT lines on `q`, `srCheck_const_of`), recurse with context `q = 1`
    and `β = ∅` to get the unit face `{q = 1}`, derive `γ ∪ β` (RUP), and erase the
    definition and the unit: `q` is free again.
  Every face has width `≤ |γ| + |β| + 1 ≤ b + 2`. -/

namespace Redundancy

namespace DRATWidth

open Finset Cnf

variable {n : ℕ}

/-! ### Reachability in width-bounded DRAT⁻ -/

/-- **A one-literal witness check.** The face `A` sets `x = ¬c`; every face of `H` that sets
`x = c` has another setting whose opposite `A` makes. Then `A` is a RAT line on `x := c`. -/
theorem srCheck_const_of {H : Finset (Pattern n)} {A : Pattern n} {x : Fin n} {c : Bool}
    (hA : (x, !c) ∈ A.fixed)
    (hH : ∀ P ∈ H, (x, c) ∈ P.fixed → ∃ l ∈ P.fixed, l.1 ≠ x ∧ (l.1, !l.2) ∈ A.fixed) :
    SRCheck H A (constAt x c) := by
  intro P hP
  rcases mem_insert.mp hP with rfl | hP
  · exact Or.inl (constAt_kills_iff.mpr hA)
  by_cases h1 : (x, !c) ∈ P.fixed
  · exact Or.inl (constAt_kills_iff.mpr h1)
  right
  rw [pull_constAt_eq_filter]
  by_cases h2 : (x, c) ∈ P.fixed
  · obtain ⟨⟨i, d⟩, hl, hix, hneg⟩ := hH P hP h2
    have hmem : (i, d) ∈ A.fixed ∪ P.fixed.filter (fun ib => ib.1 ≠ x) :=
      mem_union_right _ (mem_filter.mpr ⟨hl, hix⟩)
    have hmem' : (i, !d) ∈ A.fixed ∪ P.fixed.filter (fun ib => ib.1 ≠ x) := mem_union_left _ hneg
    cases d
    · exact .clash i hmem' hmem
    · exact .clash i hmem hmem'
  · refine .conflict hP fun ib hib => mem_union_right _ (mem_filter.mpr ⟨hib, ?_⟩)
    intro hx
    obtain ⟨i, d⟩ := ib
    simp only at hx
    subst hx
    cases d <;> cases c <;> simp_all

/-! ### Faces from sets of settings -/

/-! ### Unit-propagation implication -/

/-! ### The brute force -/

end DRATWidth

end Redundancy
