import Redundancy.Models.LayeredXor.Model

/-!
# Checked deletion on parity systems

A checked deletion system on parity systems, the reduction to a Tseitin subsystem, and the short
refutations of Tseitin formulas with deletion. Serves Theorem 6.
-/

/-! ## Scouting the deletion rung

observed that the systems contain a Tseitin sub-dependency, so that
deleting the other constraints leaves a Tseitin formula, which is easy for SPR⁻ by Buss–Thapen.
There was no deletion system in Lean. This section adds one and asks the same question for the
random layered systems .

**What a family hard with deletion would need** (an assessment, not a theorem).
1. *Every unsatisfiable subsystem must be hard.* A deletion system can pass to any sub-family
   (`DelChecked.of_subfamily`). For parity systems the unsatisfiable subsystems are the odd
   dependencies, so no odd dependency may be two-regular. On the layered systems the
   experiments find two-regular sets spanning all even sets, so this fails for them.
2. *Derived faces count too.* One may derive the sum of a few constraints by sieve steps and
   erase the summands, so no narrow change of basis of the constraints may lead to an easy
   system either.
3. *Freed variables are new variables*. Erasing the faces that read a variable, when the
   rest stays unsatisfiable or after deriving their resolvents on that variable, turns it into an
   extension variable. On a system of bounded variable degree this costs boundedly many steps per
   variable, so a lower bound must hold against extended resolution with linearly many reusable
   extension variables. The consistency-family arguments of speak about the original
   variables with their original meaning and do not survive this.

- `BT21Thm29` is a hypothesis. The abstract of the paper states that the Tseitin tautologies
  have small SPR⁻ refutations and that, with deletion, DRAT⁻, DSPR⁻, DPR⁻ and DBC⁻ are
  equivalent; the theorem number is the one used in and was not checked against the paper,
  and neither was the match between the paper's SPR⁻ and `LineCheckedBy SPRWitness`.
- No lower bound for a deletion system is proved here, and none is known to the authors of this
  file for DSPR⁻, DPR⁻ or DSR⁻. Nothing here decides `NP` versus `coNP`. -/

namespace Redundancy

namespace DeletionLemmas

open Finset NearAutomorphism XorExpansion RandomXor

variable {n : ℕ}

/-! ### A deletion system -/

/-- **A checked derivation with deletion.** `DelChecked S base G k`: starting from the family
`base`, after `k` steps the current family is `G`. Additions are checked against the current
family, so erasing faces can make more substitution steps valid. -/
inductive DelChecked (S : Pattern n → LitSubst n → Prop) (base : Finset (Pattern n)) :
    Finset (Pattern n) → ℕ → Prop where
  | start : DelChecked S base base 0
  | sieve {G : Finset (Pattern n)} {k : ℕ} {A : Pattern n} : DelChecked S base G k →
      FamilySieveStep G A → DelChecked S base (insert A G) (k + 1)
  | subst {G : Finset (Pattern n)} {k : ℕ} {A : Pattern n} (σ : LitSubst n) : S A σ →
      DelChecked S base G k → SRCheck G A σ → DelChecked S base (insert A G) (k + 1)
  | del {G : Finset (Pattern n)} {k : ℕ} (P : Pattern n) : DelChecked S base G k →
      DelChecked S base (G.erase P) (k + 1)

/-- **Deletion keeps the system sound**: a hole of the base family gives a hole of every
family reached. -/
theorem DelChecked.holes_nonempty {S : Pattern n → LitSubst n → Prop}
    {base G : Finset (Pattern n)} {k : ℕ} (h : DelChecked S base G k)
    (hb : (patternHoles base).Nonempty) : (patternHoles G).Nonempty := by
  induction h with
  | start => exact hb
  | sieve _ hstep ih => rw [hstep.patternHoles_insert]; exact ih
  | subst σ _ _ hcheck ih => exact hcheck.nonempty_iff.mpr ih
  | del P _ ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v, mem_patternHoles.mpr fun Q hQ => mem_patternHoles.mp hv Q (mem_of_mem_erase hQ)⟩

/-- **A deletion refutation proves there is no hole.** -/
theorem DelChecked.sound {S : Pattern n → LitSubst n → Prop} {base G : Finset (Pattern n)}
    {k : ℕ} (h : DelChecked S base G k) (href : Pattern.empty n ∈ G) : patternHoles base = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := h.holes_nonempty (nonempty_iff_ne_empty.mpr hne)
  exact mem_patternHoles.mp hv _ href (Pattern.empty_covers v)

/-- Erasing a set of faces costs one step per face. -/
theorem DelChecked.sdiff {S : Pattern n → LitSubst n → Prop} {base G : Finset (Pattern n)}
    {k : ℕ} (h : DelChecked S base G k) (s : Finset (Pattern n)) :
    DelChecked S base (G \ s) (k + s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    rw [sdiff_insert, card_insert_of_notMem ha, ← add_assoc]
    exact .del a ih

/-- Derivations compose. -/
theorem DelChecked.trans {S : Pattern n → LitSubst n → Prop} {base G H : Finset (Pattern n)}
    {k l : ℕ} (h : DelChecked S base G k) (h' : DelChecked S G H l) :
    DelChecked S base H (k + l) := by
  induction h' with
  | start => exact h
  | sieve _ hstep ih => exact .sieve ih hstep
  | subst σ hσ _ hcheck ih => exact .subst σ hσ ih hcheck
  | del P _ ih => exact .del P ih

/-! ### The Tseitin hypothesis -/

/-! ### The deletion step -/

/-! ### Two-regular sets and charges -/

/-! ### The layered systems -/

/-! ### Variable degree at most three -/

/-! ### Deletion turns a variable into an extension variable -/

end DeletionLemmas

end Redundancy
