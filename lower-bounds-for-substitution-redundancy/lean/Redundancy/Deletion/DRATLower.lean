import Redundancy.Cnf.Blocked

/-!
# The repair map of a DRAT⁻ derivation

The repair map of a DRAT⁻ derivation, the cones of its variables, and a width lower bound for
derivations whose RAT steps are rigid or local. Used for Theorem 3.
-/

/-! ## DRAT⁻: repair maps, cones, and a width lower bound with deletion

A DRAT⁻ derivation (`DeletionLemmas.DelChecked` with one-literal witnesses)
changes the family of faces by sieve steps, RUP lines, erasures and RAT lines. A RAT line `A`
with pivot `x := c` does not keep the holes of the family, but it *repairs* them: a hole inside
`A` is moved by setting `x := c`. Composing the repairs gives a map `Φ` from corners to corners
which sends holes of the base to holes of the current family (`holes_flipMap`). The value of
`Φ v` at a variable `y` depends on `v` only on a set `κ y` of original variables, the **cone** of
`y` (`Repair.dep`), computed along the derivation:

* at the start `κ y = {y}`;
* a RAT line `A` on the pivot `x` replaces `κ x` by `κ x ∪ ⋃_{y ∈ A, y ≠ x} κ y` (`live`);
* if no face of the current family reads `x` (the variable was *freed* by erasures), the old cone
  of `x` is forgotten first: `κ x := ⋃_{y ∈ A, y ≠ x} κ y` (`fresh`). This is the only place
  where deletion enters, and it enters in favour of the lower bound: a freed and redefined
  variable is an extension variable whose cone is that of its current definition only.

So "delete → free → redefine by RAT → resolve" is, semantically, extended resolution in which
the `j`-th epoch of a variable is a function of its cone. No renaming is needed for this.

**The lower bound.** Let `H` be a `k`-consistency family for the base `F` (a Duplicator strategy for
the resolution-width game). Call a member `β` *forcing* for a face `P` when every corner `v` of
`β` has `Φ v ∈ P` (`Forces`). The invariant (`NoForce`): no member of width `≤ k − sW` forces a
face of the current family. It survives

* erasures (trivially: fewer faces);

- A RAT step on a pivot whose clauses were partly erased is neither safe nor (in general)
  local: it is counted as local with whatever cone it has.
- The cone rule is the semantic one of the repair map; it is the same rule as `LocalER.erCone`
  on gate definitions. -/

namespace Redundancy

namespace DRATLower

open Finset XorExpansion Cnf NearAutomorphism XorRigidity

variable {n : ℕ}

/-! ### Cones, forcing members -/

/-! ### The repair map of a derivation -/

/-! ### The system -/

/-- A RAT line on a variable that no face reads always passes the check. -/
theorem srCheck_of_unread {G : Finset (Pattern n)} {A : Pattern n} {x : Fin n} {c : Bool}
    (hxA : (x, !c) ∈ A.fixed) (hx : ∀ Q ∈ G, x ∉ Q.support) : SRCheck G A (constAt x c) := by
  intro P hP
  rcases mem_insert.mp hP with rfl | hP
  · exact Or.inl (constAt_kills hxA)
  · refine Or.inr (.conflict hP ?_)
    rw [pull_constAt_eq_filter]
    refine fun ib hib => mem_union_right _ (mem_filter.mpr ⟨hib, fun e => ?_⟩)
    exact hx P hP ((P.mem_support_iff x).mpr ⟨ib.2, by rw [← e]; exact hib⟩)

/-! ### The lower bounds -/

/-! ### Safe pivots from flip-closure: the base clauses of the pivot are kept -/

end DRATLower

end Redundancy
