import Mathlib

/-!
# Clauses, unit propagation, and the redundancy rules BC, RAT, SPR, PR, SR

Definitions taken from the literature; nothing in this file is new. The source is

* S. Buss and N. Thapen, *DRAT and Propagation Redundancy Proofs Without New Variables*,
  Logical Methods in Computer Science 17(2:12), 2021, arXiv:1909.00520 (below: **Buss and Thapen**).

Quotations are verbatim from the TeX source of arXiv version 6. Definition numbers are those of
the arXiv TeX; check them against the published version. Where a docstring gives no quotation,
the text is a paraphrase.

The rules originate in: O. Kullmann, *On a generalization of extended resolution* (blocked
clauses); M. Järvisalo, M. Heule, A. Biere, *Inprocessing rules* (RAT); M. Heule, B. Kiesl,
A. Biere, *Short proofs without new variables* (PR, SPR); S. Buss and N. Thapen (SR). The
superscript `⁻` means that no new variables are used, and the prefix `D` that clauses may be
deleted.

There are `n` variables `x₀ … xₙ₋₁`. This file imports Mathlib only. `Definitions/Examples.lean`
contains checks that these definitions behave as expected.
-/

namespace Redundancy

open Finset

variable {n : ℕ}


/-! ### Formulas (Buss and Thapen, Section 1.1) -/

/-- A literal: `(x, true)` is `x`, `(x, false)` is `x̄`. -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- The complementary literal. -/
def Lit.neg (l : Lit n) : Lit n := (l.1, !l.2)

/-- A set of literals. Buss and Thapen: "A clause is a non-tautological set of literals";
non-tautology is
imposed where a clause is written into a proof. -/
abbrev Clause (n : ℕ) := Finset (Lit n)

/-- A CNF: a finite set of clauses over `n` variables. -/
abbrev CNF (n : ℕ) := Finset (Clause n)

/-- Buss and Thapen: "A set of literals is called tautological if it contains a pair of
complementary
literals". -/
def Taut (C : Clause n) : Prop := ∃ x, (x, true) ∈ C ∧ (x, false) ∈ C

/-- The total assignment `v` satisfies `C`. -/
def Satisfies (v : Fin n → Bool) (C : Clause n) : Prop := ∃ l ∈ C, v l.1 = l.2

/-- `F` is unsatisfiable. -/
def Unsat (F : CNF n) : Prop := ∀ v : Fin n → Bool, ∃ C ∈ F, ¬ Satisfies v C

/-- The variable `x` occurs in `F`. -/
def Occurs (F : CNF n) (x : Fin n) : Prop := ∃ C ∈ F, ∃ b, (x, b) ∈ C

/-- Buss and Thapen: resolution "from `p ∨ D` and `p̄ ∨ E` infer `D ∨ E`"; "If either D or E is
empty, then
the resolution inference is an instance of unit propagation. A refutation using only such
inferences is called a unit propagation refutation." `UnitRes Γ C`: `C` is derivable from `Γ` by
resolutions in which one premise is a unit clause `{p}`. -/
inductive UnitRes (Γ : CNF n) : Clause n → Prop where
  | ax {C : Clause n} : C ∈ Γ → UnitRes Γ C
  | res {C : Clause n} (p : Lit n) : UnitRes Γ {p} → UnitRes Γ C → p.neg ∈ C →
      UnitRes Γ (C.erase p.neg)

/-- Buss and Thapen Def. 1.2: "We write `Γ ⊢₁ ⊥` to denote that there is a unit propagation
refutation of
`Γ`. We define `Γ ⊢₁ C` to mean `Γ ∪ C̄ ⊢₁ ⊥`", `C̄` being "the set of unit clauses
`{p̄ : p ∈ C}`". -/
def UP (Γ : CNF n) : Prop := UnitRes Γ ∅

/-- `Γ ⊢₁ C`: the clause `C` is RUP with respect to `Γ`. -/
def RUP (Γ : CNF n) (C : Clause n) : Prop := UP (Γ ∪ C.image fun l => {l.neg})

/-- A substitution: each variable goes to a constant (`inl`) or to a literal (`inr`); `x` is
unchanged when it goes to the literal `(x, true)`. -/
abbrev Subst (n : ℕ) := Fin n → Bool ⊕ Lit n

/-- `τ(l)`. -/
def substLit (τ : Subst n) (l : Lit n) : Bool ⊕ Lit n :=
  match τ l.1 with
  | .inl c => .inl (c == l.2)
  | .inr p => .inr (p.1, p.2 == l.2)

/-- `τ(C)` without constants; this is `C|τ` when `τ ⊭ C`. -/
def substClause (τ : Subst n) (C : Clause n) : Clause n :=
  C.biUnion fun l => match substLit τ l with
    | .inl _ => ∅
    | .inr p => {p}

/-- `τ ⊨ C`: "`1 ∈ τ(C)` or `τ(C)` is tautological". -/
def SubstSat (τ : Subst n) (C : Clause n) : Prop :=
  (∃ l ∈ C, substLit τ l = .inl true) ∨ Taut (substClause τ C)

open Classical in
/-- `Γ|τ = { C|τ : C ∈ Γ, τ ⊭ C }`. -/
noncomputable def restrict (τ : Subst n) (Γ : CNF n) : CNF n :=
  (Γ.filter fun C => ¬ SubstSat τ C).image (substClause τ)

/-- `α = C̄`: the partial assignment falsifying `C`, identity outside the variables of `C`. -/
def falsifier (C : Clause n) : Subst n := fun x =>
  if (x, true) ∈ C then .inl false else if (x, false) ∈ C then .inl true else .inr (x, true)

/-- `τ` is a partial assignment: each variable is sent to a constant or left unchanged. -/
def IsAssignment (τ : Subst n) : Prop := ∀ x, (∃ c, τ x = .inl c) ∨ τ x = .inr (x, true)

/-- `dom τ`: "the set of variables `x` for which `τ(x) ≠ x`". -/
def dom (τ : Subst n) : Finset (Fin n) := univ.filter fun x => τ x ≠ .inr (x, true)

/-- Def. 1.6: "`C` is a blocked clause (BC) with respect to `p` and `Γ` if, for every clause `D`
of the form `p̄ ∨ D′` in `Γ`, the set `C′ ∪ D′` is tautological" (`C = p ∨ C′`). -/
def Blocked (Γ : CNF n) (C : Clause n) (p : Lit n) : Prop :=
  p ∈ C ∧ ∀ D ∈ Γ, p.neg ∈ D → Taut (C.erase p ∪ D.erase p.neg)

/-- Def. 1.7: "`C` is a resolution asymmetric tautology (RAT) with respect to `p` and `Γ` if, for
every clause `D` of the form `p̄ ∨ D′` in `Γ`, either `C′ ∪ D′` is tautological or
`Γ ⊢₁ p ∨ C′ ∨ D′`." -/
def RATon (Γ : CNF n) (C : Clause n) (p : Lit n) : Prop :=
  p ∈ C ∧ ∀ D ∈ Γ, p.neg ∈ D → Taut (C.erase p ∪ D.erase p.neg) ∨ RUP Γ (C ∪ D.erase p.neg)

/-- The common condition of Defs 1.11–1.13: "`τ ⊨ C` and `Γ|α ⊢₁ Γ|τ`", with `α = C̄`; that is,
`Γ|α ⊢₁ E` for every clause `E` of `Γ|τ`. The clause `C` itself is not checked. -/
def Witness (Γ : CNF n) (C : Clause n) (τ : Subst n) : Prop :=
  SubstSat τ C ∧ ∀ E ∈ restrict τ Γ, RUP (restrict (falsifier C) Γ) E

/-- The five rules; `BC ← RAT ← SPR ← PR ← SR` in increasing strength. -/
inductive Rule where
  | BC | RAT | SPR | PR | SR

/-- `C` is redundant w.r.t. `Γ`. SPR (1.11): "there is a partial assignment `τ` with
`dom(τ) = dom(α)` such that `τ ⊨ C` and `Γ|α ⊢₁ Γ|τ`". PR (1.12): the same without the domain
condition. SR (1.13): "there is a substitution `τ` such that `τ ⊨ C` and `Γ|α ⊢₁ Γ|τ`". -/
def Redundant : Rule → CNF n → Clause n → Prop
  | .BC, Γ, C => ∃ p, Blocked Γ C p
  | .RAT, Γ, C => ∃ p, RATon Γ C p
  | .SPR, Γ, C => ∃ τ, IsAssignment τ ∧ dom τ = C.image Prod.fst ∧ Witness Γ C τ
  | .PR, Γ, C => ∃ τ, IsAssignment τ ∧ Witness Γ C τ
  | .SR, Γ, C => ∃ τ, Witness Γ C τ

/-- One step (Def. 1.16): "either `Γᵢ ⊢₁ C` or `C` is BC, RAT, SPR, PR, or SR (respectively) with
respect to `Γᵢ`". -/
def Step (R : Rule) (Γ : CNF n) (C : Clause n) : Prop := RUP Γ C ∨ Redundant R Γ C

/-- Def. 1.16 with 1.18: a derivation in `R⁻` from `F`, **newest line first**: `Γᵢ₊₁ = Γᵢ ∪ {C}`.
Each line is non-tautological, uses "only variables from `Γ`" (here: variables occurring in `F`),
and is a `Step` from `F` and the earlier lines. Nothing is deleted. -/
def Derives (R : Rule) (F : CNF n) : List (Clause n) → Prop
  | [] => True
  | C :: L => Derives R F L ∧ ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ Step R (F ∪ L.toFinset) C

/-- **A refutation in BC⁻, RAT⁻, SPR⁻, PR⁻, SR⁻**: `⊥ ∈ Γₘ`. Size `L.length`. -/
def Refutes (R : Rule) (F : CNF n) (L : List (Clause n)) : Prop :=
  Derives R F L ∧ (∅ : Clause n) ∈ F ∪ L.toFinset

/-- A step of a refutation with deletion: add a clause, or (Def. 1.17) "`Γᵢ₊₁ = Γᵢ ∖ {C}` for
some `C ∈ Γᵢ`". -/
inductive DStep (n : ℕ) where
  | add (C : Clause n)
  | del (C : Clause n)

/-- A refutation with deletion of `F`, **oldest step first**, from the current set `Γ`. Any
clause present may be deleted, also a clause of `F`. -/
def DRefutesFrom (R : Rule) (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ Step R Γ C ∧
      DRefutesFrom R F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ DRefutesFrom R F (Γ.erase C) E

/-- **A refutation in DBC⁻, DRAT⁻, DSPR⁻, DPR⁻, DSR⁻.** Size `E.length`. -/
def DRefutes (R : Rule) (F : CNF n) (E : List (DStep n)) : Prop := DRefutesFrom R F F E

end Redundancy
