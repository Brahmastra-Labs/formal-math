import Redundancy.Clausal.UnitPropagation

/-!
# Generic derivations over a step predicate

Derivations, refutations and refutations with deletion for an arbitrary step predicate
(`DerivationOf`, `RefutationOf`, `DRefutationOf`), and their instances for the rules of
`Definitions/BussThapen.lean` (`Derivation`, `Refutation`, `DRefutation`). `Bridge/Main.lean` proves
that the instances are `Derives`, `Refutes` and `DRefutes`.
-/

namespace Redundancy.Systems

open Clausal

variable {n : ℕ}

/-! ### The rules

The rules are those of `Definitions/BussThapen.lean` (`Blocked`, `RATon`, `Redundant`, `Step`). -/

/-- The variables of a clause. For `α = C̄` this is `dom α`. -/
def cvars (C : Clause n) : Finset (Fin n) := C.image Prod.fst

/-! ### Refutations without deletion, without new variables -/

/-- **A derivation from `F` without new variables**, newest line first, for a given kind `I` of
step. Every line `C` is a clause (not tautological), every variable of `C` occurs in `F`
(Buss and Thapen, Definition 1.18), and `C` is inferred from `F` together with the earlier lines
(Definition 1.16: `Γᵢ₊₁ = Γᵢ ∪ {C}`). -/
inductive DerivationOf (I : CNF n → Clause n → Prop) (F : CNF n) : List (Clause n) → Prop where
  | nil : DerivationOf I F []
  | step {C : Clause n} {L : List (Clause n)} : DerivationOf I F L → ¬ Taut C →
      (∀ l ∈ C, Occurs F l.1) → I (F ∪ L.toFinset) C → DerivationOf I F (C :: L)

/-- A refutation: a derivation after which the empty clause is present. Size: `L.length`. -/
def RefutationOf (I : CNF n → Clause n → Prop) (F : CNF n) (L : List (Clause n)) : Prop :=
  DerivationOf I F L ∧ (∅ : Clause n) ∈ F ∪ L.toFinset

/-- **A derivation in BC⁻, RAT⁻, SPR⁻, PR⁻ or SR⁻** (Buss and Thapen, Definitions 1.16 and 1.18). -/
abbrev Derivation (R : Rule) (F : CNF n) (L : List (Clause n)) : Prop :=
  DerivationOf (Step R) F L

/-- **A refutation in BC⁻, RAT⁻, SPR⁻, PR⁻ or SR⁻** (Buss and Thapen, Definitions 1.16 and 1.18).
Its size is
the number `L.length` of clauses added. -/
abbrev Refutation (R : Rule) (F : CNF n) (L : List (Clause n)) : Prop :=
  RefutationOf (Step R) F L

/-! ### Refutations with deletion, without new variables -/

/-- **A refutation with deletion of `F` from the current set `Γ`**, oldest step first, for a
given kind `I` of step (Buss and Thapen, Definitions 1.16, 1.17 and 1.18). An added clause is not
tautological, uses only variables that occur in `F`, and is inferred from the current set; a
deleted clause is in the current set ("`Γᵢ₊₁ = Γᵢ ∖ {C}` for some `C ∈ Γᵢ`"; clauses of `F` may
be deleted). At the end the empty clause is present. -/
def DRefutationOf (I : CNF n → Clause n → Prop) (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ I Γ C ∧
      DRefutationOf I F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ DRefutationOf I F (Γ.erase C) E

/-- **A refutation in DBC⁻, DRAT⁻, DSPR⁻, DPR⁻ or DSR⁻.** Its size is the number `E.length` of
steps, additions and deletions. -/
abbrev DRefutation (R : Rule) (F : CNF n) (E : List (DStep n)) : Prop :=
  DRefutationOf (Step R) F F E

end Redundancy.Systems
