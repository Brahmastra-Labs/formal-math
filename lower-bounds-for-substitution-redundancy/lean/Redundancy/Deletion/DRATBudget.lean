import Redundancy.Deletion.DRATSizeKeep
import Redundancy.Systems.DeletionChecked

/-!
# DRAT⁻ with the deleted input clauses recorded

DRAT⁻ derivations that record the deleted clauses of the input, the bookkeeping behind Theorem 3.
-/

/-! ## DRAT⁻ with a tracked set of erased initial clauses

`DelBud S ok base G L D` is DRAT⁻ (sieve steps, redundant lines with
witnesses in `S` checked against the current family `G`, erasure of any face) in which the
erasures of faces of `base` (initial clauses) are recorded in `D`, the erasures of other faces
(derived lines) are not, and each redundant step must satisfy a side condition `ok G D A σ`.
With `ok` always true it is DRAT⁻ itself with bookkeeping (`DelBud.delChecked`); with `D = ∅`
at the end it is the system `DelKeep` . -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity
open RandomXor Finset Filter DeletionLemmas Sparse

variable {n : ℕ}

/-! ### The system -/

/-- **DRAT⁻ with the erased initial clauses recorded.** From `base`, the current family is `G`,
`L` is the list of lines added (newest first) and `D` is the set of initial clauses erased so far.
Redundant steps are checked against the current family and must satisfy `ok G D A σ`. -/
inductive DelBud (S : Pattern n → LitSubst n → Prop)
    (ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop)
    (base : Finset (Pattern n)) :
    Finset (Pattern n) → List (Pattern n) → Finset (Pattern n) → Prop where
  | start : DelBud S ok base base [] ∅
  | sieve {G : Finset (Pattern n)} {L : List (Pattern n)} {D : Finset (Pattern n)}
      {A : Pattern n} : DelBud S ok base G L D → FamilySieveStep G A →
      DelBud S ok base (insert A G) (A :: L) D
  | subst {G : Finset (Pattern n)} {L : List (Pattern n)} {D : Finset (Pattern n)}
      {A : Pattern n} (σ : LitSubst n) : S A σ → DelBud S ok base G L D → SRCheck G A σ →
      ok G D A σ → DelBud S ok base (insert A G) (A :: L) D
  | delDerived {G : Finset (Pattern n)} {L : List (Pattern n)} {D : Finset (Pattern n)}
      (P : Pattern n) : DelBud S ok base G L D → P ∉ base → DelBud S ok base (G.erase P) L D
  | delInit {G : Finset (Pattern n)} {L : List (Pattern n)} {D : Finset (Pattern n)}
      (P : Pattern n) : DelBud S ok base G L D → P ∈ base →
      DelBud S ok base (G.erase P) L (insert P D)

/-- No side condition: DRAT⁻ (for `S = OneLitOrId`) with bookkeeping. -/
def AnyOk (_G _D : Finset (Pattern n)) (_A : Pattern n) (_σ : LitSubst n) : Prop := True

theorem DelBud.mono_ok {S : Pattern n → LitSubst n → Prop}
    {ok ok' : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    (hok : ∀ G D A σ, SRCheck G A σ → ok G D A σ → ok' G D A σ) {base G D : Finset (Pattern n)}
    {L : List (Pattern n)} (h : DelBud S ok base G L D) : DelBud S ok' base G L D := by
  induction h with
  | start => exact .start
  | sieve _ hs ih => exact .sieve ih hs
  | subst σ hσ _ hc ho ih => exact .subst σ hσ ih hc (hok _ _ _ _ hc ho)
  | delDerived P _ hP ih => exact .delDerived P ih hP
  | delInit P _ hP ih => exact .delInit P ih hP

/-- The erased set consists of initial clauses. -/
theorem DelBud.erased_subset {S : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {base G D : Finset (Pattern n)} {L : List (Pattern n)} (h : DelBud S ok base G L D) :
    D ⊆ base := by
  induction h with
  | start => exact empty_subset _
  | sieve _ _ ih => exact ih
  | subst _ _ _ _ _ ih => exact ih
  | delDerived _ _ _ ih => exact ih
  | delInit P _ hP ih => exact insert_subset hP ih

/-- Every initial clause is present or recorded as erased. -/
theorem DelBud.base_subset {S : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {base G D : Finset (Pattern n)} {L : List (Pattern n)} (h : DelBud S ok base G L D) :
    base ⊆ G ∪ D := by
  induction h with
  | start => exact subset_union_left
  | sieve _ _ ih => exact ih.trans (union_subset_union (subset_insert _ _) subset_rfl)
  | subst _ _ _ _ _ ih => exact ih.trans (union_subset_union (subset_insert _ _) subset_rfl)
  | @delDerived G L D P _ hP ih =>
    intro Q hQ
    rcases mem_union.mp (ih hQ) with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => hP (e ▸ hQ), h⟩)
    · exact mem_union_right _ h
  | @delInit G L D P _ _ ih =>
    intro Q hQ
    by_cases hQP : Q = P
    · exact mem_union_right _ (hQP ▸ mem_insert_self _ _)
    rcases mem_union.mp (ih hQ) with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨hQP, h⟩)
    · exact mem_union_right _ (mem_insert_of_mem h)

/-! ### Faithful derivations are `DelKeep` derivations -/

/-! ### Intact pivots are faithful -/

/-! ### The lower bounds on the layered model -/

end Cnf

end Redundancy
