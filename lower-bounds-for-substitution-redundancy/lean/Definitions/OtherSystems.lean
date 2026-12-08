import Definitions.BussThapen

/-!
# Two further proof systems: Res(⊕) and the sequent calculus

Definitions from the literature, used in the statement of Proposition 11(a) (upper bounds for
random 3-XOR systems). The file also defines dag-like Res(⊕), RAT over Res(⊕) and semantic
depth-three polynomial calculus over `𝔽₂`, which appear only in supporting statements of
`Statement.lean` that are not in the paper. Nothing here is new.

* **Res(⊕)**: resolution over linear equations modulo two (Itsykson and Sokolov, *Resolution
  over linear equations modulo two*, Annals of Pure and Applied Logic 171(1), 2020), tree-like.
* **LK**: the propositional sequent calculus with cut, in one-sided (Tait) form, dag-like
  (S. Buss, *An introduction to proof theory*, in: *Handbook of Proof Theory*, 1998).

This file imports Mathlib and `Definitions/BussThapen.lean` only.
-/

namespace Redundancy

variable {n : ℕ}

/-! ### Resolution over parities, Res(⊕) -/

/-- **A linear equation over GF(2)**: the sum of the variables in `vars` is `rhs`. -/
structure LinEq (n : ℕ) where
  /-- the variables that occur -/
  vars : Finset (Fin n)
  /-- the right-hand side -/
  rhs : Bool
  deriving DecidableEq

/-- The assignment `v` satisfies the equation: the number of its variables that `v` makes true
is odd exactly when the right-hand side is `true`. -/
def LinEq.Holds (e : LinEq n) (v : Fin n → Bool) : Prop :=
  Odd (e.vars.filter fun x => v x = true).card ↔ e.rhs = true

/-- The opposite equation: the same sum, the other right-hand side. -/
def LinEq.neg (e : LinEq n) : LinEq n := ⟨e.vars, !e.rhs⟩

/-- A linear clause: a finite set of linear equations (their disjunction). -/
abbrev LinClause (n : ℕ) := Finset (LinEq n)

/-- The assignment `v` satisfies the linear clause: one of its equations holds. -/
def LinSatisfies (v : Fin n → Bool) (C : LinClause n) : Prop := ∃ e ∈ C, e.Holds v

/-- A literal as a linear equation: `x = 1` for `x`, `x = 0` for `x̄`. -/
def litEq (l : Lit n) : LinEq n := ⟨{l.1}, l.2⟩

/-- **Tree-like Res(⊕)** (Itsykson and Sokolov, *Resolution over linear equations modulo two*,
APAL 2020). `TreeResLin F C s` says: the linear clause `C` has a tree-like derivation from the CNF
`F` with `s` lines. The leaves are the clauses of `F`, read as linear clauses. The two rules are
those of Itsykson and Sokolov: the resolution rule (from `C₀ ∨ e` and `C₁ ∨ ¬e`, for a linear
equation `e`, infer `C₀ ∨ C₁`) and the semantic weakening rule (from `C₀` infer any `C` that
`C₀` implies). A refutation derives the empty linear clause. -/
inductive TreeResLin (F : CNF n) : LinClause n → ℕ → Prop where
  | axiom_ {C : Clause n} : C ∈ F → TreeResLin F (C.image litEq) 1
  | weaken {C C₀ : LinClause n} {s : ℕ} : TreeResLin F C₀ s →
      (∀ v, LinSatisfies v C₀ → LinSatisfies v C) → TreeResLin F C (s + 1)
  | resolve {C₀ C₁ : LinClause n} {s₀ s₁ : ℕ} (e : LinEq n) : TreeResLin F (insert e C₀) s₀ →
      TreeResLin F (insert e.neg C₁) s₁ → TreeResLin F (C₀ ∪ C₁) (s₀ + s₁ + 1)

/-! ### The propositional sequent calculus LK, in Tait form

* **Formulas** are in negation normal form: literals, and conjunctions `⋀ As` and disjunctions
  `⋁ As` of finite lists of formulas. `⋀ []` is the constant `⊤`, `⋁ []` is `⊥`. Negation `¬A`
  is defined by De Morgan's laws (`LKFm.neg`), as usual in the one-sided form.
* A **sequent** `⊢ Γ` is a finite list of formulas, read as their disjunction, and as the *set*
  of its members: two sequents with the same members are the same sequent (`SameSet`). So the
  structural rules of exchange and contraction are implicit.
* The **initial sequents** are, as in Buss, *Handbook of Proof Theory*, Chapter 1, §1.2.2, the
  atomic ones `⊢ p, ¬p` for every variable
  `p`, together with `⊢ ⊤` and, in a refutation of a CNF formula `F`, the sequent
  `⊢ l₁, …, l_k` of every clause `{l₁, …, l_k}` of `F`. (`⊢ A, ¬A` for a compound `A` is
  derived, not assumed.)
* The **rules** are weakening, the `∨`-rule (from `⊢ Θ, A` infer `⊢ Θ, ⋁ As` when `A` is a member
  of `As`), the `∧`-rule (from `⊢ Θ₁, A` and `⊢ Θ₂, ⋀ As` infer `⊢ Θ₁, Θ₂, ⋀ (A :: As)`;
  together with `⊢ ⊤` this gives `⋀ [A₁, …, A_k]` from `⊢ Θᵢ, Aᵢ`, one conjunct at a time), and
  cut (from `⊢ Θ₁, A` and `⊢ Θ₂, ¬A` infer `⊢ Θ₁, Θ₂`).
* A **proof** is a sequence of sequents, each an initial sequent or inferred from earlier ones
  (dag-like, as for Frege proofs); a **refutation** of `F` is a proof that contains the empty
  sequent. Its **size** is the number of symbols: one per literal, one per connective, and one
  per sequent (for the turnstile). -/

/-- **A formula of LK** in negation normal form: a literal, or the conjunction `⋀ As` or the
disjunction `⋁ As` of a list of formulas. -/
inductive LKFm (n : ℕ) where
  | lit : Lit n → LKFm n
  | and : List (LKFm n) → LKFm n
  | or : List (LKFm n) → LKFm n

/-- **Negation**, by De Morgan's laws. -/
def LKFm.neg : LKFm n → LKFm n
  | .lit l => .lit l.neg
  | .and As => .or (As.map LKFm.neg)
  | .or As => .and (As.map LKFm.neg)

/-- **The size of a formula**: its number of symbols, one per literal and one per connective. -/
def LKFm.size : LKFm n → ℕ
  | .lit _ => 1
  | .and As => (As.map LKFm.size).sum + 1
  | .or As => (As.map LKFm.size).sum + 1

/-- A sequent `⊢ Γ`: a list of formulas, read as the set of its members (their disjunction). -/
abbrev Sequent (n : ℕ) := List (LKFm n)

/-- Two sequents are equal as sets of formulas. -/
def SameSet (Γ Δ : Sequent n) : Prop := ∀ A, A ∈ Γ ↔ A ∈ Δ

/-- **One inference of LK**: the sequent `Γ` is an initial sequent, or follows by one rule from
sequents of `L`. -/
inductive LKRule (F : CNF n) (L : List (Sequent n)) : Sequent n → Prop where
  /-- The sequent `⊢ l₁, …, l_k` of a clause `{l₁, …, l_k}` of `F`. -/
  | clause {Γ : Sequent n} (C : Clause n) : C ∈ F → (∀ A, A ∈ Γ ↔ ∃ l ∈ C, A = .lit l) →
      LKRule F L Γ
  /-- The atomic initial sequent `⊢ p, ¬p` of the variable `p = x`. -/
  | em {Γ : Sequent n} (x : Fin n) : SameSet Γ [.lit (x, true), .lit (x, false)] → LKRule F L Γ
  /-- Truth: `⊢ ⊤`. -/
  | top {Γ : Sequent n} : SameSet Γ [.and []] → LKRule F L Γ
  /-- Weakening: from `⊢ Δ` infer `⊢ Γ` when every member of `Δ` is a member of `Γ`. -/
  | weak {Γ : Sequent n} (Δ : Sequent n) : Δ ∈ L → (∀ A ∈ Δ, A ∈ Γ) → LKRule F L Γ
  /-- `∨`: from `⊢ Θ, A` infer `⊢ Θ, ⋁ As`, when `A` is a member of `As`. -/
  | orI {Γ : Sequent n} (Δ Θ : Sequent n) (A : LKFm n) (As : List (LKFm n)) : Δ ∈ L →
      SameSet Δ (A :: Θ) → A ∈ As → SameSet Γ (.or As :: Θ) → LKRule F L Γ
  /-- `∧`: from `⊢ Θ₁, A` and `⊢ Θ₂, ⋀ As` infer `⊢ Θ₁, Θ₂, ⋀ (A :: As)`. -/
  | andI {Γ : Sequent n} (Δ₁ Δ₂ Θ₁ Θ₂ : Sequent n) (A : LKFm n) (As : List (LKFm n)) :
      Δ₁ ∈ L → Δ₂ ∈ L → SameSet Δ₁ (A :: Θ₁) → SameSet Δ₂ (.and As :: Θ₂) →
      SameSet Γ (.and (A :: As) :: (Θ₁ ++ Θ₂)) → LKRule F L Γ
  /-- Cut: from `⊢ Θ₁, A` and `⊢ Θ₂, ¬A` infer `⊢ Θ₁, Θ₂`. -/
  | cut {Γ : Sequent n} (Δ₁ Δ₂ Θ₁ Θ₂ : Sequent n) (A : LKFm n) : Δ₁ ∈ L → Δ₂ ∈ L →
      SameSet Δ₁ (A :: Θ₁) → SameSet Δ₂ (A.neg :: Θ₂) → SameSet Γ (Θ₁ ++ Θ₂) → LKRule F L Γ

/-- **An LK proof from the clauses of `F`**, newest sequent first: every sequent is an initial
sequent or follows by one rule from earlier sequents. -/
inductive LKProof (F : CNF n) : List (Sequent n) → Prop where
  | nil : LKProof F []
  | cons {Γ : Sequent n} {L : List (Sequent n)} : LKProof F L → LKRule F L Γ →
      LKProof F (Γ :: L)

/-- **An LK refutation of `F`**: a proof that contains the empty sequent. -/
def LKRefutes (F : CNF n) (L : List (Sequent n)) : Prop := LKProof F L ∧ [] ∈ L

/-- **The size of an LK proof**: its number of symbols, one per literal, one per connective and
one per sequent. -/
def lkSize (L : List (Sequent n)) : ℕ :=
  (L.map fun Γ => (Γ.map LKFm.size).sum + 1).sum

/-! ### Dag-like Res(⊕) -/

/-- **One step of dag-like Res(⊕)** (Itsykson and Sokolov) from the CNF `F` and the earlier
lines: the linear clause `C` is a clause of `F` read as a linear clause; or it follows by
semantic weakening from an earlier line (every assignment satisfying that line satisfies `C`);
or it contains the resolvent `C₀ ∖ {e} ∪ C₁ ∖ {¬e}` of two earlier lines `C₀ ∋ e`, `C₁ ∋ ¬e`. -/
def ResLinStep (F : CNF n) (earlier : List (LinClause n)) (C : LinClause n) : Prop :=
  (∃ D ∈ F, C = D.image litEq) ∨
  (∃ C₀ ∈ earlier, ∀ v, LinSatisfies v C₀ → LinSatisfies v C) ∨
  ∃ e : LinEq n, ∃ C₀ ∈ earlier, ∃ C₁ ∈ earlier, e ∈ C₀ ∧ e.neg ∈ C₁ ∧
    C₀.erase e ⊆ C ∧ C₁.erase e.neg ⊆ C

/-- **A dag-like Res(⊕) derivation** from `F`, newest line first: every line is a step from the
lines after it. Lines may be used any number of times. -/
inductive ResLinDerivation (F : CNF n) : List (LinClause n) → Prop where
  | nil : ResLinDerivation F []
  | cons {C : LinClause n} {L : List (LinClause n)} : ResLinStep F L C → ResLinDerivation F L →
      ResLinDerivation F (C :: L)

/-- **A dag-like Res(⊕) refutation** of `F`: a derivation containing the empty linear clause.
Its size is its number of lines. -/
def ResLinRefutes (F : CNF n) (L : List (LinClause n)) : Prop :=
  ResLinDerivation F L ∧ ∅ ∈ L

/-! ### RAT over Res(⊕)

The extension of dag-like Res(⊕) by one-variable RAT steps over linear clauses, without new
variables (the system "BC⁻/RAT⁻ over Res(⊕)" of a supporting statement that is not in the paper). A
linear clause `C` may be added with the witness "replace `x` by `g(x)`" when every assignment
falsifying `C` and moved by the witness to an assignment falsifying `C`, or a clause of `F`, or an
earlier line, is excluded by one available line (an earlier line or a clause of `F`). This is the
semantic form of the RAT condition, each unit propagation check replaced by one available line. -/

/-- An available line: an earlier line, or a clause of `F` read as a linear clause. -/
def LinAvail (F : CNF n) (earlier : List (LinClause n)) (B : LinClause n) : Prop :=
  B ∈ earlier ∨ ∃ D ∈ F, B = D.image litEq

/-- The set of assignments `S` is empty or falsifies an available line everywhere. -/
def LinCov (F : CNF n) (earlier : List (LinClause n)) (S : (Fin n → Bool) → Prop) : Prop :=
  (∀ v, ¬ S v) ∨ ∃ B, LinAvail F earlier B ∧ ∀ v, S v → ¬ LinSatisfies v B

/-- **A RAT step over linear clauses** with the witness `v ↦ v[x := g(v x)]`. -/
def LinRatStep (F : CNF n) (earlier : List (LinClause n)) (C : LinClause n) : Prop :=
  ∃ (x : Fin n) (g : Bool → Bool),
    LinCov F earlier (fun v => ¬ LinSatisfies v C ∧
      ¬ LinSatisfies (Function.update v x (g (v x))) C) ∧
    (∀ D ∈ F, LinCov F earlier (fun v => ¬ LinSatisfies v C ∧
      ¬ Satisfies (Function.update v x (g (v x))) D)) ∧
    ∀ D ∈ earlier, LinCov F earlier (fun v => ¬ LinSatisfies v C ∧
      ¬ LinSatisfies (Function.update v x (g (v x))) D)

/-- **A derivation in RAT over Res(⊕)**, newest line first: every line is a Res(⊕) step or a RAT
step from the lines after it. -/
inductive RatResLinDerivation (F : CNF n) : List (LinClause n) → Prop where
  | nil : RatResLinDerivation F []
  | step {C : LinClause n} {L : List (LinClause n)} : ResLinStep F L C →
      RatResLinDerivation F L → RatResLinDerivation F (C :: L)
  | rat {C : LinClause n} {L : List (LinClause n)} : LinRatStep F L C →
      RatResLinDerivation F L → RatResLinDerivation F (C :: L)

/-- **A refutation in RAT over Res(⊕)**: a derivation containing the empty linear clause. -/
def RatResLinRefutes (F : CNF n) (L : List (LinClause n)) : Prop :=
  RatResLinDerivation F L ∧ ∅ ∈ L

/-! ### Semantic depth-three polynomial calculus over 𝔽₂

Lines are sums of products of affine forms over `𝔽₂` (`ΣΠΣ` formulas); a product of affine
forms that are `0` or `1` is written as the list of linear equations whose solutions it
indicates. The rule is semantic: from two lines, any line that vanishes wherever both vanish.
The axiom of a clause is the indicator of the assignments falsifying it. Size is the number of
distinct nonzero product terms, as functions. -/

/-- A product term: the indicator of the common solutions of a list of linear equations. -/
abbrev PCTerm (n : ℕ) := List (LinEq n)

open Classical in
/-- The value of a product term. -/
noncomputable def PCTerm.eval (A : PCTerm n) (v : Fin n → Bool) : ZMod 2 :=
  if ∀ e ∈ A, e.Holds v then 1 else 0

/-- A line: a sum of product terms. -/
abbrev PCLine (n : ℕ) := List (PCTerm n)

/-- The value of a line. -/
noncomputable def PCLine.eval (P : PCLine n) (v : Fin n → Bool) : ZMod 2 :=
  (P.map fun A => A.eval v).sum

open Classical in
/-- The axiom of the clause `C`: `1` exactly at the assignments falsifying `C`. -/
noncomputable def clauseIndicator (C : Clause n) (v : Fin n → Bool) : ZMod 2 :=
  if Satisfies v C then 0 else 1

/-- **One semantic step**: the line is the axiom of a clause of `F`, or vanishes wherever two
earlier lines vanish. -/
def PCStep (F : CNF n) (earlier : List (PCLine n)) (P : PCLine n) : Prop :=
  (∃ C ∈ F, P.eval = clauseIndicator C) ∨ ∃ P₀ ∈ earlier, ∃ P₁ ∈ earlier,
    ∀ v, P₀.eval v = 0 → P₁.eval v = 0 → P.eval v = 0

/-- **A semantic `ΣΠΣ` derivation** from `F`, newest line first. -/
inductive PCDerivation (F : CNF n) : List (PCLine n) → Prop where
  | nil : PCDerivation F []
  | cons {P : PCLine n} {π : List (PCLine n)} : PCStep F π P → PCDerivation F π →
      PCDerivation F (P :: π)

/-- **A semantic `ΣΠΣ` refutation**: a derivation with a line equal to the constant `1`. -/
def PCRefutes (F : CNF n) (π : List (PCLine n)) : Prop :=
  PCDerivation F π ∧ ∃ P ∈ π, P.eval = fun _ => 1

open Classical in
/-- **The size** of a derivation: the number of distinct nonzero product terms, as functions. -/
noncomputable def pcSize (π : List (PCLine n)) : ℕ :=
  ((π.flatten.map PCTerm.eval).toFinset.erase 0).card

/-! ### Two facts on formulas -/

/-- Negation is an involution. -/
theorem LKFm.neg_neg : ∀ A : LKFm n, A.neg.neg = A
  | .lit l => by
    obtain ⟨x, b⟩ := l
    simp [LKFm.neg, Lit.neg]
  | .and As => by
    simp only [LKFm.neg, List.map_map, LKFm.and.injEq]
    conv_rhs => rw [← List.map_id As]
    exact List.map_congr_left fun A _ => LKFm.neg_neg A
  | .or As => by
    simp only [LKFm.neg, List.map_map, LKFm.or.injEq]
    conv_rhs => rw [← List.map_id As]
    exact List.map_congr_left fun A _ => LKFm.neg_neg A

/-- Negation preserves size. -/
theorem LKFm.size_neg : ∀ A : LKFm n, A.neg.size = A.size
  | .lit l => by simp [LKFm.neg, LKFm.size]
  | .and As => by
    simp only [LKFm.neg, LKFm.size, List.map_map]
    rw [List.map_congr_left fun A _ => show (LKFm.size ∘ LKFm.neg) A = LKFm.size A from
      LKFm.size_neg A]
  | .or As => by
    simp only [LKFm.neg, LKFm.size, List.map_map]
    rw [List.map_congr_left fun A _ => show (LKFm.size ∘ LKFm.neg) A = LKFm.size A from
      LKFm.size_neg A]

/-- Every formula has a symbol. -/
theorem LKFm.one_le_size : ∀ A : LKFm n, 1 ≤ A.size
  | .lit _ => by simp [LKFm.size]
  | .and _ => by simp [LKFm.size]
  | .or _ => by simp [LKFm.size]

/-- The size of a conjunction, one conjunct at a time. -/
theorem LKFm.size_and_cons (B : LKFm n) (Bs : List (LKFm n)) :
    (LKFm.and (B :: Bs)).size = B.size + (LKFm.and Bs).size := by
  simp only [LKFm.size, List.map_cons, List.sum_cons]; omega

end Redundancy
