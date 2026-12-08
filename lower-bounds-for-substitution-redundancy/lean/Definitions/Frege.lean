import Definitions.BussThapen

/-!
# A Frege system

A Frege system (S. Cook and R. Reckhow, *The relative efficiency of propositional proof systems*,
Journal of Symbolic Logic 44(1), 1979, Section 2) is given by a finite complete set of
connectives and a finite set of sound schematic inference rules that is implicationally complete;
a proof is a sequence of formulas, each inferred from earlier ones by a rule.

The system fixed here is known as Shoenfield's system (after J. Shoenfield, *Mathematical Logic*,
1967); it is stated with these rules in T. Pitassi, P. Ramakrishnan and L. Tan, arXiv:2111.07483,
Section 2.1 (their axiom is written `p ∨ ¬p`), and, with the associative rule in the other
direction, in R. Reckhow's thesis *On the lengths of proofs in the propositional calculus*
(Toronto, 1976), Section 5.1.1.1. Nothing in this file is new. That the rules are sound and
implicationally complete is proved in the library (`FregeRulesSound`,
`FregeImplicationallyComplete` in `Statement.lean`).

* **Connectives**: `¬` and `∨`.
* **Axiom scheme**: `¬A ∨ A`.
* **Rules**: expansion (from `A` infer `B ∨ A`), contraction (from `A ∨ A` infer `A`),
  associativity (from `A ∨ (B ∨ C)` infer `(A ∨ B) ∨ C`) and cut (from `A ∨ B` and `¬A ∨ C` infer
  `B ∨ C`).

A **derivation** from hypotheses is a sequence of formulas, each a hypothesis or inferred from
earlier ones by a rule. A **refutation** of a CNF formula `F` is a derivation from the clauses
of `F`, each written as a
disjunction of its literals in any order, that contains a formula together with its negation.
Its **size** is its number of symbols: one per occurrence of a variable and one per connective.

This file imports Mathlib and `Definitions/BussThapen.lean` only.
-/

namespace Redundancy

variable {n : ℕ}

/-- **A formula** over the connectives `¬` and `∨`. -/
inductive FregeFm (n : ℕ) where
  | var : Fin n → FregeFm n
  | neg : FregeFm n → FregeFm n
  | or : FregeFm n → FregeFm n → FregeFm n
  deriving DecidableEq

/-- The assignment `v` makes the formula true. -/
def FregeFm.Holds (v : Fin n → Bool) : FregeFm n → Prop
  | .var x => v x = true
  | .neg A => ¬ A.Holds v
  | .or A B => A.Holds v ∨ B.Holds v

/-- **The size of a formula**: its number of symbols, one per occurrence of a variable and one
per connective. -/
def FregeFm.size : FregeFm n → ℕ
  | .var _ => 1
  | .neg A => A.size + 1
  | .or A B => A.size + B.size + 1

/-- **The inference rules** of Shoenfield's system: `FregeRule ps A` says that `A` follows from
the list of premises `ps` by one rule. Every rule is a scheme: `A`, `B`, `C` range over all
formulas. -/
inductive FregeRule : List (FregeFm n) → FregeFm n → Prop where
  /-- The axiom scheme `¬A ∨ A`. -/
  | ax (A : FregeFm n) : FregeRule [] (.or (.neg A) A)
  /-- Expansion: from `A` infer `B ∨ A`. -/
  | expansion (A B : FregeFm n) : FregeRule [A] (.or B A)
  /-- Contraction: from `A ∨ A` infer `A`. -/
  | contraction (A : FregeFm n) : FregeRule [.or A A] A
  /-- Associativity: from `A ∨ (B ∨ C)` infer `(A ∨ B) ∨ C`. -/
  | assoc (A B C : FregeFm n) : FregeRule [.or A (.or B C)] (.or (.or A B) C)
  /-- Cut: from `A ∨ B` and `¬A ∨ C` infer `B ∨ C`. -/
  | cut (A B C : FregeFm n) : FregeRule [.or A B, .or (.neg A) C] (.or B C)

/-- A literal as a formula: `x` or `¬x`. -/
def litFm : Lit n → FregeFm n
  | (x, true) => .var x
  | (x, false) => .neg (.var x)

/-- The disjunction `l ∨ (l₁ ∨ (… ∨ l_k))` of a nonempty list of literals. -/
def clauseFm : Lit n → List (Lit n) → FregeFm n
  | l, [] => litFm l
  | l, l' :: ls => .or (litFm l) (clauseFm l' ls)

/-- **A Frege derivation from hypotheses**, newest formula first: every formula is a hypothesis
(satisfies `H`) or follows by one rule from formulas after it. -/
inductive FregeDerivation (H : FregeFm n → Prop) : List (FregeFm n) → Prop where
  | nil : FregeDerivation H []
  | hyp {π : List (FregeFm n)} (A : FregeFm n) : FregeDerivation H π → H A →
      FregeDerivation H (A :: π)
  | infer {π : List (FregeFm n)} (ps : List (FregeFm n)) (A : FregeFm n) :
      FregeDerivation H π → FregeRule ps A → (∀ P ∈ ps, P ∈ π) → FregeDerivation H (A :: π)

/-- The formula `A` is a clause of `F`, written as the disjunction of a list of literals whose
members are exactly the literals of the clause. -/
def IsClauseOf (F : CNF n) (A : FregeFm n) : Prop :=
  ∃ C ∈ F, ∃ (l : Lit n) (ls : List (Lit n)), (∀ l', l' ∈ l :: ls ↔ l' ∈ C) ∧ A = clauseFm l ls

/-- **A Frege derivation from the clauses of `F`.** -/
abbrev FregeProof (F : CNF n) (π : List (FregeFm n)) : Prop := FregeDerivation (IsClauseOf F) π

/-- **A Frege refutation of `F`**: a derivation from the clauses of `F` that contains a formula
and its negation. -/
def FregeRefutes (F : CNF n) (π : List (FregeFm n)) : Prop :=
  FregeProof F π ∧ ∃ A, A ∈ π ∧ FregeFm.neg A ∈ π

/-- **The size of a Frege derivation**: its number of symbols. -/
def fregeSize (π : List (FregeFm n)) : ℕ := (π.map FregeFm.size).sum

end Redundancy
