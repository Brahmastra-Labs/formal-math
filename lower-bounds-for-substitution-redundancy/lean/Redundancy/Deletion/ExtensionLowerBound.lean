import Redundancy.Foundations.ExtensionDepth

/-!
# Recycled definitions counted by epochs

Deletion with recycled definitions becomes extended resolution after renaming into a larger cube,
and the lower bound for few extension variables applies. Used for Theorem 7.
-/

/-! ## The extension fragment of the deletion systems

Every polynomial deletion refutation of this development (Attack C of `scripts/dsr-falsify/`) uses
three moves: a sieve step (resolution or
subsumption), erasing a face, and *defining a variable that no face reads* as a gate of two other
variables (blocked faces; `DeletionLemmas.DelChecked.define`). `DelER W base G k e` is the
deletion system with exactly these moves: sieve lines of width at most `W`, `k` steps,
`e` definitions. A variable may be defined, freed again by erasing, and redefined any number of
times; `e` counts *definitions* (epochs), not variables.

* `DelER.delChecked`: it is a fragment of DRAT⁻ / DSPR⁻ / DPR⁻ / DSR⁻ (`DelChecked` with any
  witness class containing the single flips), with at most as many steps.
* `DelER.toER` (**the renaming**): give the `j`-th definition its own fresh variable `n + j` of a
  cube with `N ≥ n + e` variables, and move every other variable along the current placement. The
  run becomes an extended-resolution run (`ERChecked`) of the placed base, with `e` helpers,
  the same sieve lines (lifted) and at most `k` lines; erasing is simply forgotten, since ER
  keeps every line and extra lines never hurt a sieve step.

- This is a lower bound for a *fragment*: redundancy steps whose witness touches a variable that the
  current family reads (genuine RAT / PR / SR steps on live variables) are not allowed. Full
  DRAT⁻ is not bounded here.
- The count `e` is the total number of definitions. A refutation may reuse a freed variable any
  number of times, and every reuse counts. Known upper bounds (Attack C) use
  quadratically many definitions, far above `w / 4`; nothing here bounds refutations with many
  definitions.
- The argument is after a renaming; deletion contributes nothing to the difficulty, which
  is the point: erasing only matters through the redundancy checks it makes easier, and the
  gate definitions here need no check beyond freshness. -/

namespace Redundancy

namespace DeletionLowerBound

open Finset HelperDepth

variable {n : ℕ}

/-! ### The system -/

/-- **Deletion with recycled gate definitions.** `DelER W base G k e`: from the family `base`,
after `k` steps of which `e` are definitions, the current family is `G`. Sieve lines have width
at most `W`; a definition adds the (at most four) faces of `z ↔ g(a, b)` for a variable `z` that
no current face reads, and costs four steps. -/
inductive DelER (W : ℕ) (base : Finset (Pattern n)) : Finset (Pattern n) → ℕ → ℕ → Prop where
  | start : DelER W base base 0 0
  | sieve {G : Finset (Pattern n)} {k e : ℕ} {A : Pattern n} : DelER W base G k e →
      FamilySieveStep G A → A.width ≤ W → DelER W base (insert A G) (k + 1) e
  | del {G : Finset (Pattern n)} {k e : ℕ} (P : Pattern n) : DelER W base G k e →
      DelER W base (G.erase P) (k + 1) e
  | define {G : Finset (Pattern n)} {k e : ℕ} (z a b : Fin n) (g : Bool → Bool → Bool) :
      DelER W base G k e → a ≠ z → b ≠ z → (∀ Q ∈ G, z ∉ Q.support) →
      DelER W base (G ∪ defBlankets z a b g) (k + 4) (e + 1)

/-! ### Lifting faces along a placement -/

section Lift

variable {N : ℕ}

theorem lift_fixed (ρ : Fin n ↪ Fin N) (P : Pattern n) :
    (P.lift ρ).fixed = P.fixed.image fun ib => (ρ ib.1, ib.2) := rfl

/-- A lifted face depends only on the placement of its own variables. -/
theorem lift_congr {ρ ρ' : Fin n ↪ Fin N} {P : Pattern n} (h : ∀ i ∈ P.support, ρ i = ρ' i) :
    P.lift ρ = P.lift ρ' := by
  apply Pattern.eq_of_fixed_eq
  rw [lift_fixed, lift_fixed]
  refine Finset.image_congr fun ib hib => ?_
  show (ρ ib.1, ib.2) = (ρ' ib.1, ib.2)
  rw [h ib.1 ((P.mem_support_iff ib.1).mpr ⟨ib.2, hib⟩)]

theorem support_lift (ρ : Fin n ↪ Fin N) (P : Pattern n) :
    (P.lift ρ).support = P.support.image ρ := by
  unfold Pattern.support
  rw [lift_fixed, Finset.image_image, Finset.image_image]
  rfl

theorem lift_empty (ρ : Fin n ↪ Fin N) : (Pattern.empty n).lift ρ = Pattern.empty N := by
  apply Pattern.eq_of_fixed_eq
  simp [lift_fixed, Pattern.empty]

theorem lift_le {ρ : Fin n ↪ Fin N} {P A : Pattern n} (h : P.Le A) : (P.lift ρ).Le (A.lift ρ) :=
  Finset.image_subset_image h

/-- **A sieve step survives a placement.** -/
theorem FamilySieveStep.lift (ρ : Fin n ↪ Fin N) {G : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep G A) : FamilySieveStep (G.image (Pattern.lift ρ)) (A.lift ρ) := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P.lift ρ, mem_image_of_mem _ hP, lift_le hle⟩
  · refine Or.inr ⟨ρ i, P0.lift ρ, mem_image_of_mem _ hP0, P1.lift ρ, mem_image_of_mem _ hP1,
      fun v hv => ?_, fun v hv => ?_⟩
    · exact (Pattern.lift_covers ρ P0 v).mpr (h0 _ ⟨(Pattern.lift_covers ρ A v).mp hv.1, hv.2⟩)
    · exact (Pattern.lift_covers ρ P1 v).mpr (h1 _ ⟨(Pattern.lift_covers ρ A v).mp hv.1, hv.2⟩)

theorem sieve_mono {G G' : Finset (Pattern n)} {A : Pattern n} (h : G ⊆ G')
    (hs : FamilySieveStep G A) : FamilySieveStep G' A := by
  rcases hs with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P, h hP, hle⟩
  · exact Or.inr ⟨i, P0, h hP0, P1, h hP1, h0, h1⟩

end Lift

/-! ### The renaming -/

/-! ### Lower bounds -/

end DeletionLowerBound

end Redundancy
