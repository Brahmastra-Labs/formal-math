import PaperDefinitions

/-!
# The clause-level layer of the library

The library proves its lower bounds for sets of faces of the cube (`Redundancy.Pattern`); this
namespace connects them with the clause vocabulary of `Definitions/` and `PaperDefinitions.lean`,
which it uses directly. It adds unit propagation as a trail of set literals (`Propagate`), the
permissive witness condition `PermissiveWitness`, the systems SPR⁻, PR⁻, SR⁻ with both witness
conditions (`SystemRefutation`), and the resolution and extension steps of extended resolution.
-/

namespace Redundancy.Clausal

variable {n : ℕ}

/-! ### Negated clauses -/

/-- `¬C`, as the set of literals that must be true for `C` to be false. This is the partial
assignment `α = C̄` of Buss and Thapen. -/
def negate (C : Clause n) : Finset (Lit n) := C.image Lit.neg

/-- The unit clauses `{l}`, for `l` in `s`. -/
def units (s : Finset (Lit n)) : CNF n := s.image fun l => {l}

/-! ### Unit propagation as a trail -/

/-- **Unit propagation reaches a conflict.** `Propagate Γ a` says: with the literals of `a`
already set true, unit propagation on the clauses `Γ` finds a falsified clause. Either all
literals of some clause of `Γ` are false (`conflict`), or all literals but `l` of some clause of
`Γ` are false, and propagation continues with `l` set true (`unit`). A literal is false when its
negation has been set true. `Propagate Γ ∅` is equivalent to `UP Γ` (`up_iff_propagate`). -/
inductive Propagate (Γ : CNF n) : Finset (Lit n) → Prop where
  | conflict {a : Finset (Lit n)} {C : Clause n} : C ∈ Γ → (∀ l ∈ C, l.neg ∈ a) → Propagate Γ a
  | unit {a : Finset (Lit n)} {C : Clause n} (l : Lit n) : C ∈ Γ → l ∈ C →
      (∀ l' ∈ C, l' ≠ l → l'.neg ∈ a) → Propagate Γ (insert l a) → Propagate Γ a

/-! ### The witness conditions -/

/-- **Substitution redundancy, in the permissive form** `Γ ∧ α ⊢₁ (Γ ∧ C)|τ`, where `α = C̄`:
every clause `D` of `Γ ∪ {C}` has `τ ⊨ D` or `Γ ∧ ¬C ∧ ¬(D|τ) ⊢₁ ⊥`. It is equivalent to
`WeakWitness` of `PaperDefinitions.lean` and contains Buss and Thapen's condition `Witness`. -/
def PermissiveWitness (Γ : CNF n) (C : Clause n) (τ : Subst n) : Prop :=
  ∀ D ∈ insert C Γ,
    SubstSat τ D ∨ UP (Γ ∪ units (negate C) ∪ units (negate (substClause τ D)))

/-- The three proof systems SR⁻, PR⁻, SPR⁻. They differ only in the substitutions allowed as
witnesses. -/
inductive System where
  /-- substitution redundancy: any substitution -/
  | SR
  /-- propagation redundancy: any partial assignment -/
  | PR
  /-- subset propagation redundancy: a partial assignment with `dom τ = dom α` -/
  | SPR

/-- The witnesses `τ` allowed for the clause `C`. **SR**: every substitution (Buss and Thapen,
Definition 1.13). **PR**: every partial assignment (Definition 1.12). **SPR**: a partial
assignment whose domain is the set of variables of `C` (Definition 1.11). -/
def allowedWitness : System → Clause n → Subst n → Prop
  | .SR, _, _ => True
  | .PR, _, τ => IsAssignment τ
  | .SPR, C, τ => IsAssignment τ ∧ ∀ x, (∃ c, τ x = .inl c) ↔ ∃ b, (x, b) ∈ C

/-- **One inference.** The clause `C` may be added to `Γ` when it is RUP, or RAT, or redundant
with an allowed witness, in Buss and Thapen's form or in the permissive form. -/
def SystemStep (S : System) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ (∃ p, RATon Γ C p) ∨
    ∃ τ, allowedWitness S C τ ∧ (PermissiveWitness Γ C τ ∨ Witness Γ C τ)

/-- **A derivation from `F`**, newest line first: every line is inferred from `F` together with
all earlier lines. Nothing is deleted, and there are no new variables. -/
inductive SystemDerivation (S : System) (F : CNF n) : List (Clause n) → Prop where
  | nil : SystemDerivation S F []
  | step {C : Clause n} {L : List (Clause n)} : SystemDerivation S F L →
      SystemStep S (F ∪ L.toFinset) C → SystemDerivation S F (C :: L)

/-- **A refutation of `F`**: a derivation after which the empty clause is present. Its size is
the number `L.length` of clauses added. Because the steps also accept the permissive witness
condition and RAT, every SR⁻ (PR⁻, SPR⁻) refutation of Buss and Thapen is one. -/
def SystemRefutation (S : System) (F : CNF n) (L : List (Clause n)) : Prop :=
  SystemDerivation S F L ∧ (∅ : Clause n) ∈ F ∪ L.toFinset

/-! ### Extended resolution

The steps of `ERRefutes` (`Definitions/ExtendedResolution.lean`), as separate predicates. -/

/-- **The resolution rule**, exactly: from two clauses `C₀ ∋ x` and `C₁ ∋ x̄` of `Γ`, infer
`(C₀ ∖ {x}) ∪ (C₁ ∖ {x̄})`. There is no weakening. -/
def Resolves {N : ℕ} (Γ : CNF N) (A : Clause N) : Prop :=
  ∃ x : Fin N, ∃ C₀ ∈ Γ, ∃ C₁ ∈ Γ, (x, true) ∈ C₀ ∧ (x, false) ∈ C₁ ∧
    A = C₀.erase (x, true) ∪ C₁.erase (x, false)

/-- **The three clauses of the extension `z ↔ (a ∧ b)`**: `z̄ ∨ a`, `z̄ ∨ b`, `z ∨ ā ∨ b̄`. -/
def extClauses {N : ℕ} (z : Fin N) (a b : Lit N) : CNF N :=
  {{(z, false), a}, {(z, false), b}, {(z, true), a.neg, b.neg}}

/-- The size bound of the extended resolution refutations of 3-XOR systems:
`2448 (n + 2)(n + 1)`. -/
def erBound (n : ℕ) : ℕ := 2448 * ((n + 2) * (n + 1))

end Redundancy.Clausal
