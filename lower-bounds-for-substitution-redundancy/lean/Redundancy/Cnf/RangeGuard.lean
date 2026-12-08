import Redundancy.Systems.RulesDefs

/-!
# Single occurrences and blocked clauses

A variable with a single occurrence makes the clause through it blocked
(`singleOccurrence_blocked_first`, `singleOccurrence_blocked_step`): a lower bound for the core of a
formula does not transfer to the formula. Discussed in Section 8 (other formulas).
-/

/-! ## Guarded extension by blocked clauses, without new variables

Let `x` occur in `Γ` only in the clause `x ∨ a ∨ b` (`x̄` does not occur).
For any two literals `u`, `v` on other variables, the five clauses

`x ∨ ū ∨ v̄`,  `x̄ ∨ u ∨ ā`,  `x̄ ∨ u ∨ b̄`,  `x̄ ∨ v ∨ ā`,  `x̄ ∨ v ∨ b̄`

can be added one after the other by blocked-clause steps (Buss and Thapen Definition 1.6), with no
new
variable: `singleOccurrence_blocked_first`, `guard_def`. Together with `x ∨ a ∨ b` they say
`x ↔ (u ∧ v) ∨ (ā ∧ b̄)`. So `x` is an extension variable for `u ∧ v`, guarded by `a ∨ b`.

**Consequence.** In the model with `m = Δn` independent uniform clauses and Buss and Thapen's
convention
(variables = those that occur), a fraction `3Δ e^{−3Δ} > 0` of the variables occurs exactly
once. A size lower bound for BC⁻ … SR⁻ on that model is therefore a lower bound for refutations that
use
`Θ(n)` guarded extension variables. Deleting those clauses (they are blocked) leaves a core
with a lower bound only if the lower bound survives putting them back, and the systems are not
closed
under the restriction `x := 1` (`Redundancy.notClosedUnderRestrictions`). -/

namespace Redundancy.Systems

open Clausal Finset

variable {n : ℕ}

theorem tautology_of_mem_of_neg_mem {S : Clause n} {l : Lit n} (h : l ∈ S) (h' : l.neg ∈ S) :
    Taut S := by
  obtain ⟨y, c⟩ := l
  cases c
  · exact ⟨y, h', h⟩
  · exact ⟨y, h, h'⟩

/-- **The first step**: `x ∨ ū ∨ v̄` is blocked with respect to `x` when `x̄` does not occur. -/
theorem singleOccurrence_blocked_first {Γ : CNF n} {x : Fin n} (u v : Lit n)
    (hneg : ∀ D ∈ Γ, ((x, false) : Lit n) ∉ D) :
    Blocked Γ {(x, true), u.neg, v.neg} (x, true) :=
  ⟨by simp, fun D hD hx => absurd hx (hneg D hD)⟩

/-- **The definition steps**: if every clause of `Γ'` containing `x` is `x ∨ a ∨ b` or
`x ∨ ū ∨ v̄`, then `x̄ ∨ w ∨ c̄` is blocked with respect to `x̄` for `w ∈ {u, v}`, `c ∈ {a, b}`. -/
theorem guard_def {Γ' : CNF n} {x : Fin n} {a b u v w c : Lit n}
    (hpos : ∀ D ∈ Γ', ((x, true) : Lit n) ∈ D →
      D = {(x, true), a, b} ∨ D = {(x, true), u.neg, v.neg})
    (hw : w = u ∨ w = v) (hc : c = a ∨ c = b) (hwx : w.1 ≠ x) (hcx : c.1 ≠ x) :
    Blocked Γ' {(x, false), w, c.neg} (x, false) := by
  refine ⟨by simp, fun D hD hx => ?_⟩
  have hx' : ((x, true) : Lit n) ∈ D := hx
  have hw1 : w ∈ ({(x, false), w, c.neg} : Clause n).erase (x, false) :=
    mem_erase.mpr ⟨fun e => hwx (congrArg Prod.fst e), by simp⟩
  have hc1 : c.neg ∈ ({(x, false), w, c.neg} : Clause n).erase (x, false) :=
    mem_erase.mpr ⟨fun e => hcx (congrArg Prod.fst e), by simp⟩
  rcases hpos D hD hx' with rfl | rfl
  · have hc2 : c ∈ ({(x, true), a, b} : Clause n).erase (Lit.neg (x, false)) :=
      mem_erase.mpr ⟨fun e => hcx (congrArg Prod.fst e), by
        rcases hc with rfl | rfl <;> simp⟩
    refine tautology_of_mem_of_neg_mem (l := c) (mem_union_right _ hc2) (mem_union_left _ hc1)
  · have hw2 : w.neg ∈ ({(x, true), u.neg, v.neg} : Clause n).erase (Lit.neg (x, false)) :=
      mem_erase.mpr ⟨fun e => hwx (congrArg Prod.fst e), by
        rcases hw with rfl | rfl <;> simp⟩
    exact tautology_of_mem_of_neg_mem (l := w) (mem_union_left _ hw1) (mem_union_right _ hw2)

/-- **Guarded extension without new variables.** If `x` occurs in `Γ` only in `x ∨ a ∨ b`,
then after `x ∨ ū ∨ v̄`, each of `x̄ ∨ w ∨ c̄` (`w ∈ {u, v}`, `c ∈ {a, b}`) is blocked with
respect to `x̄` and `Γ ∪ {x ∨ ū ∨ v̄} ∪ S`, for every set `S` of clauses not containing `x`
(in particular the definition clauses already added). -/
theorem singleOccurrence_blocked_step {Γ S : CNF n} {x : Fin n} {a b u v w c : Lit n}
    (hpos : ∀ D ∈ Γ, ((x, true) : Lit n) ∈ D → D = {(x, true), a, b})
    (hS : ∀ D ∈ S, ((x, true) : Lit n) ∉ D)
    (hw : w = u ∨ w = v) (hc : c = a ∨ c = b) (hwx : w.1 ≠ x) (hcx : c.1 ≠ x) :
    Blocked (insert {(x, true), u.neg, v.neg} Γ ∪ S) {(x, false), w, c.neg} (x, false) := by
  refine guard_def (a := a) (b := b) (u := u) (v := v) (fun D hD hx => ?_) hw hc hwx hcx
  rcases mem_union.mp hD with hD | hD
  · rcases mem_insert.mp hD with rfl | hD
    · exact Or.inr rfl
    · exact Or.inl (hpos D hD hx)
  · exact absurd hx (hS D hD)

end Redundancy.Systems
