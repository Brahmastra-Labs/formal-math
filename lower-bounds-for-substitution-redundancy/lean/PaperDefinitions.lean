import Definitions.ExtendedResolution
import Definitions.OtherSystems

/-!
# Definitions introduced in the paper

Everything in this file is specific to the paper or to the supporting statements of
`Statement.lean` (hosted extended resolution, registers, `Res(PC_r)`; not in the paper): the
deletion regimes of Theorems 3 and 4, the
lower bound predicates, 3-XOR systems and the two random models (random 3-XOR systems; simple
regular 3-CNF formulas and the configuration model), in-place extended resolution, DRAT⁻ with RAT
lines of width at most two, refutations with spare variables, chain padding, and the explicit
constants. The definitions from the literature are in `Definitions/`. This file imports Mathlib
only.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

/-- **The deletion regime "input clauses stay subsumed"**: after every deletion, each clause of
`F` contains a clause that is present. It holds when no clause of `F` is deleted (the regime of
Buss and Thapen Theorems 5.3, 5.4), and when an input clause is deleted after a subclause was
derived. -/
def InputSubsumed (F : CNF n) : CNF n → List (DStep n) → Prop
  | _, [] => True
  | Γ, .add C :: E => InputSubsumed F (insert C Γ) E
  | Γ, .del C :: E => (∀ D ∈ F, ∃ D' ∈ Γ.erase C, D' ⊆ D) ∧ InputSubsumed F (Γ.erase C) E

/-- The number of additions. -/
def additions : List (DStep n) → ℕ
  | [] => 0
  | .add _ :: E => additions E + 1
  | .del _ :: E => additions E

/-- **Lower bound without deletion**: every refutation in BC⁻, RAT⁻, SPR⁻, PR⁻, SR⁻ has `≥ 2^b / 2`
lines. -/
def LowerBoundNoDeletion (F : CNF n) (b : ℕ) : Prop := ∀ R L, Refutes R F L → 2 ^ b ≤ 2 * L.length

/-- **Lower bound with deletion, input kept subsumed**: every refutation in DBC⁻ … DSR⁻ satisfying
`InputSubsumed` makes `≥ 2^b / 2` additions. -/
def LowerBoundInputSubsumed (F : CNF n) (b : ℕ) : Prop :=
  ∀ R E, DRefutes R F E → InputSubsumed F F E → 2 ^ b ≤ 2 * additions E

/-- **The deletion regime "implied clauses only"**: every deletion step removes a clause `C`
with `Γ ∖ {C} ⊢₁ C`, `Γ` the current set: the deleted clause follows from the remaining ones by
unit propagation. Clauses of `F` may be deleted, at any time, as long as this holds; a
subsumed clause is a special case. -/
def ImpliedDeletions : CNF n → List (DStep n) → Prop
  | _, [] => True
  | Γ, .add C :: E => ImpliedDeletions (insert C Γ) E
  | Γ, .del C :: E => RUP (Γ.erase C) C ∧ ImpliedDeletions (Γ.erase C) E

/-- **Lower bound with deletion of implied clauses**: every refutation in DBC⁻ … DSR⁻ satisfying
`ImpliedDeletions`, with `a` additions, has `2^b ≤ 2a(2(|F| + a) + 1)`: `a ≥ 2^(b/2 − 1) − |F|`. -/
def LowerBoundImpliedDeletion (F : CNF n) (b : ℕ) : Prop :=
  ∀ R E, DRefutes R F E → ImpliedDeletions F E →
    2 ^ b ≤ 2 * (additions E * (2 * (F.card + additions E) + 1))

open Classical in
/-- The clauses of `F` that some step of `E` deletes. -/
noncomputable def deletedInput (F : CNF n) (E : List (DStep n)) : Finset (Clause n) :=
  F.filter fun C => DStep.del C ∈ E

/-- **Lower bound with deletion of at most `d` input clauses**: every refutation in DBC⁻ … DSR⁻ that
deletes at most `d` distinct clauses of `F` (at any time, any number of times, together with
any derived clauses, with no further condition) makes `≥ 2^b / 2` additions. -/
def LowerBoundBoundedInputDeletion (F : CNF n) (d b : ℕ) : Prop :=
  ∀ R E, DRefutes R F E → (deletedInput F E).card ≤ d → 2 ^ b ≤ 2 * additions E

/-- The variables of a clause. -/
def clauseVars (C : Clause n) : Finset (Fin n) := C.image Prod.fst

/-- The neighbourhood of the variable `x` in `F`: `x` and the variables of the clauses that
contain `x`. Two variables are *adjacent* when some clause contains both. -/
def varNbhd (F : CNF n) (x : Fin n) : Finset (Fin n) :=
  insert x ((F.filter fun C => x ∈ clauseVars C).biUnion clauseVars)

/-- `U` and `U'` are far apart: no variable is adjacent to (or equal to) both a variable of `U`
and a variable of `U'`. -/
def FarApart (F : CNF n) (U U' : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U', ∀ z ∈ varNbhd F u, z ∉ varNbhd F u'

/-- **Far-apart clusters.** The clusters are the *stars* of the variables of `X` (all clauses
containing `x`) and the single clauses of `Es`. Two variables of `X` have no neighbours with a
common neighbour (distance at least five in the graph of variables, ten in the clause–variable
incidence graph); two clauses of `Es` have no variables with a common neighbour; no variable of
a clause of `Es` has a common neighbour with a neighbour of a variable of `X`. -/
def ClustersFarApart (F : CNF n) (X : Finset (Fin n)) (Es : Finset (Clause n)) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → FarApart F (varNbhd F x) (varNbhd F x')) ∧
  (∀ E ∈ Es, ∀ E' ∈ Es, E ≠ E' → FarApart F (clauseVars E) (clauseVars E')) ∧
  ∀ x ∈ X, ∀ E ∈ Es, FarApart F (varNbhd F x) (clauseVars E)

/-- The loss of eliminating `k` released variables one after the other, each in at most `r`
input clauses: `s ↦ r² + 4(s + r)²`, iterated `k` times. So
`5·(eliminationBlowup r k s + r + 1) ≤ (5·(s + r + 1))^(2^k)`, and `eliminationBlowup r 0 s = s`. -/
def eliminationBlowup (r : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => r * r + 4 * (eliminationBlowup r k s + r) ^ 2

/-- **Lower bound with released variables (clusters).** Every refutation in DBC⁻ … DSR⁻ whose
deleted
clauses of `F` each contain a variable of the list `qs` or belong to `Es` — the clusters being
pairwise far apart and `2P·|qs| + |Es| + 6P + 5 ≤ W` — makes `s` additions with
`2^b ≤ 2·eliminationBlowup (2P) |qs| s`. All clauses of a variable of `qs` may be deleted, at any
time,
after which the variable may be reused without restriction. For `qs = []` this is
`2^b ≤ 2s`: any number `≤ W − 6P − 5` of pairwise far-apart deleted input clauses. -/
def LowerBoundFreedClusters (F : CNF n) (P b W : ℕ) : Prop :=
  ∀ R E, DRefutes R F E → ∀ (qs : List (Fin n)) (Es : Finset (Clause n)), qs.Nodup →
    2 * P * qs.length + Es.card + (6 * P + 5) ≤ W → ClustersFarApart F qs.toFinset Es →
    (∀ C ∈ deletedInput F E, (∃ x ∈ qs, x ∈ clauseVars C) ∨ C ∈ Es) →
    2 ^ b ≤ 2 * eliminationBlowup (2 * P) qs.length (additions E)

/-- **Lower bound with released variables used one at a time.** Every refutation in DBC⁻, DRAT⁻,
DSPR⁻ or DPR⁻ whose deleted clauses of `F` each contain a variable of `X` or belong to `Es` —
the clusters pairwise far apart, `2P·|X| + |Es| + 4 ≤ W` — and in which **every added clause
contains at most one variable of `X`**, makes at least `2^b` additions. The number of released
variables is only bounded through `W`. -/
def LowerBoundFreedOneAtATime (F : CNF n) (P b W : ℕ) : Prop :=
  ∀ R E, R ≠ Rule.SR → DRefutes R F E → ∀ (X : Finset (Fin n)) (Es : Finset (Clause n)),
    2 * P * X.card + Es.card + 4 ≤ W → ClustersFarApart F X Es →
    (∀ C ∈ deletedInput F E, (∃ x ∈ X, x ∈ clauseVars C) ∨ C ∈ Es) →
    (∀ C, DStep.add C ∈ E → (clauseVars C ∩ X).card ≤ 1) → 2 ^ b ≤ additions E

/-- `m` equations `x_i ⊕ x_j ⊕ x_k = rhs` on three distinct variables each. -/
structure Xor3 (n m : ℕ) where
  (i j k : Fin m → Fin n)
  hij : ∀ u, i u ≠ j u
  hik : ∀ u, i u ≠ k u
  hjk : ∀ u, j u ≠ k u
  rhs : Fin m → Bool

/-- `v` satisfies equation `u`. -/
def Xor3.Holds {m : ℕ} (X : Xor3 n m) (v : Fin n → Bool) (u : Fin m) : Prop :=
  ((v (X.i u) ^^ v (X.j u)) ^^ v (X.k u)) = X.rhs u

/-- The system has no solution. -/
def Xor3.Unsat {m : ℕ} (X : Xor3 n m) : Prop := ∀ v : Fin n → Bool, ∃ u, ¬ X.Holds v u

/-- The standard CNF: per equation, the four width-3 clauses excluding the wrong parities. -/
def Xor3.cnf {m : ℕ} (X : Xor3 n m) : CNF n :=
  (univ.filter fun t : Fin m × Bool × Bool × Bool =>
      ((t.2.1 ^^ t.2.2.1) ^^ t.2.2.2) ≠ X.rhs t.1).image fun t =>
    {(X.i t.1, !t.2.1), (X.j t.1, !t.2.2.1), (X.k t.1, !t.2.2.2)}

/-- **Layers.** `π : ι → Perm (Fin (N·3))` is one permutation of the `3N` variables per layer
`ℓ : ι`. The *position* `(ℓ, t)`, `t < N`, reads variable number `c < 3`: `π ℓ (3t + c)`
(`finProdFinEquiv (t, c)` is the slot `3t + c`). So each layer partitions the variables into
`N` triples. -/
def tripleVar {ι : Type*} {N : ℕ} (π : ι → Equiv.Perm (Fin (N * 3))) (k : ι × Fin N) (c : Fin 3) :
    Fin (N * 3) := π k.1 (finProdFinEquiv (k.2, c))

/-- The three variables of a position. -/
def tripleVars {ι : Type*} {N : ℕ} (π : ι → Equiv.Perm (Fin (N * 3))) (k : ι × Fin N) :
    Finset (Fin (N * 3)) := {tripleVar π k 0, tripleVar π k 1, tripleVar π k 2}

/-- A short configuration: `1 ≤ j ≤ 4` positions reading at most `2j` variables. -/
def Short {κ α : Type*} [DecidableEq α] (V : κ → Finset α) (E : Finset κ) : Prop :=
  E.Nonempty ∧ E.card ≤ 4 ∧ (E.biUnion V).card ≤ 2 * E.card

/-- An inclusion-minimal short configuration. -/
def MinShort {κ α : Type*} [DecidableEq α] (V : κ → Finset α) (E : Finset κ) : Prop :=
  Short V E ∧ ∀ E' ⊂ E, ¬ Short V E'

/-- **The cleanup rule.** For every inclusion-minimal short configuration `E`, the position
`h.choose` (`h : E.Nonempty`), i.e. `Classical.choose`, is deleted. *Specified:* the deleted
position belongs to `E`; one position is deleted for each minimal short configuration (two
configurations may share it); the deleted set is a function of the permutations alone.
*Not specified:* which position of `E`. No computable rule is given and no theorem depends on
the choice; the formulas are therefore not constructed by an algorithm in this file. -/
noncomputable def deleted {κ α : Type*} [Fintype κ] [DecidableEq α] (V : κ → Finset α) :
    Finset κ := by
  classical
  exact univ.filter fun k => ∃ E : Finset κ, ∃ h : E.Nonempty, MinShort V E ∧ h.choose = k

theorem tripleVar_ne {ι : Type*} {N : ℕ} (π : ι → Equiv.Perm (Fin (N * 3))) (k : ι × Fin N)
    {c c' : Fin 3} (h : c ≠ c') : tripleVar π k c ≠ tripleVar π k c' := fun e =>
  h (congrArg Prod.snd (finProdFinEquiv.injective ((π k.1).injective e)))

/-- **Layered 3-XOR sample**: six permutations of `n = 3N` variables, uniform (probability =
fraction of samples). `6N` positions, density 2 before cleanup, every variable in six positions. -/
abbrev XorSample (N : ℕ) := Fin 6 → Equiv.Perm (Fin (N * 3))

/-- The kept positions. -/
abbrev XorKept {N : ℕ} (ω : XorSample N) : Type := {k : Fin 6 × Fin N // k ∉ deleted (tripleVars ω)}

/-- **The layered 3-XOR system**: one equation per kept position, right-hand sides `rhs`
(arbitrary: the charges are *not* random in the theorems), numbered by `e`. -/
def layeredXor {N m : ℕ} (ω : XorSample N) (rhs : XorKept ω → Bool) (e : Fin m ≃ XorKept ω) :
    Xor3 (N * 3) m where
  i u := tripleVar ω (e u).1 0
  j u := tripleVar ω (e u).1 1
  k u := tripleVar ω (e u).1 2
  hij _ := tripleVar_ne ω _ (by decide)
  hik _ := tripleVar_ne ω _ (by decide)
  hjk _ := tripleVar_ne ω _ (by decide)
  rhs u := rhs (e u)

/-- **The walk system** (SR⁻ vs PR⁻): cycle variables `v_t = x_t` (`t < ℓ+2`), label variables
`s_a = x_{ℓ+2+a}` (`a < d`); equation `t` is `v_t ⊕ v_{t+1} ⊕ s_{lab t} = rhs t` (indices mod
`ℓ+2`). -/
def walkXor {ℓ d : ℕ} (lab : Fin (ℓ + 2) → Fin d) (rhs : Fin (ℓ + 2) → Bool) :
    Xor3 (ℓ + 2 + d) (ℓ + 2) where
  i t := Fin.castAdd d t
  j t := Fin.castAdd d (t + 1)
  k t := Fin.natAdd (ℓ + 2) (lab t)
  hij t h := by
    have h' := congrArg Fin.val (Fin.castAdd_injective _ _ h)
    rw [Fin.val_add_one] at h'
    split_ifs at h' with hl <;> [(subst hl; simp at h'); omega]
  hik t h := by
    have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  hjk t h := by
    have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := (t + 1).isLt; omega
  rhs := rhs

/-- **A simple `2P`-regular sign-balanced 3-CNF on `n = 3N` variables.** A set `F` of clauses
such that: every clause has three literals; each of the `6N` literals lies in exactly `P`
clauses; any `1 ≤ j ≤ 4` clauses contain at least `2j + 1` variables. By
`SimpleRegularCharacterisation`
the third condition says exactly: the three variables of a clause are distinct and the
hypergraph of clauses has no Berge cycle of length 2, 3 or 4; and `F` has exactly `2PN`
clauses (density `2P/3`). The probability space of Theorem 2 is the set of these `F` with the
uniform distribution. -/
def SimpleRegular (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  (∀ C ∈ F, C.card = 3) ∧
  (∀ l : Lit (N * 3), (F.filter fun C => l ∈ C).card = P) ∧
  ∀ E ⊆ F, E.Nonempty → E.card ≤ 4 → 2 * E.card + 1 ≤ (E.biUnion clauseVars).card

/-- **A Berge cycle of length `k`** in `F`: distinct clauses `c₀ … c_{k−1}` of `F` and distinct
variables `x₀ … x_{k−1}` with `xᵢ` in `cᵢ` and in `c_{i+1 mod k}`. For `k ≥ 2` this is a cycle of
length `2k` in the clause–variable incidence graph: `k = 2` is two clauses sharing two
variables, `k = 3` a triangle. -/
def BergeCycle (F : CNF n) (k : ℕ) : Prop :=
  ∃ (c : Fin k → Clause n) (x : Fin k → Fin n), Function.Injective c ∧ Function.Injective x ∧
    ∀ i, c i ∈ F ∧ x i ∈ clauseVars (c i) ∧ x i ∈ clauseVars (c (finRotate k i))

/-- **A sample of the configuration model** for `2P`-regular sign-balanced 3-CNF: each literal
`(x, b)` has `P` copies `(x, b, i)`; a sample is a bijection from the `6PN` slots (clause,
corner) to the `6PN` copies. -/
abbrev ConfigurationSample (P N : ℕ) := Fin (2 * P * N) × Fin 3 ≃ Fin (N * 3) × Bool × Fin P

/-- **The formula of a sample**: clause `t` is the set of the literals at its three corners. -/
def configurationCNF {P N : ℕ} (ω : ConfigurationSample P N) : CNF (N * 3) :=
  univ.image fun t : Fin (2 * P * N) =>
    univ.image fun c : Fin 3 => ((ω (t, c)).1, (ω (t, c)).2.1)

/-- `F` read over `N ≥ n` variables. -/
def embed {N : ℕ} (h : n ≤ N) (F : CNF n) : CNF N :=
  F.image fun C => C.image fun l => (Fin.castLE h l.1, l.2)

/-- The clauses of the definition `z ↔ g(a, b)`, `g` any binary gate: one clause per assignment
of `{z, a, b}` violating it (at most four). -/
def defClauses (z a b : Fin n) (g : Bool → Bool → Bool) : CNF n :=
  ((univ : Finset (Fin n → Bool)).filter fun v => v z ≠ g (v a) (v b)).image fun v =>
    ({z, a, b} : Finset (Fin n)).image fun i => (i, !v i)

/-- **In-place extended resolution on the pool `X`** (ER with deletion, names recycled):
`InPlaceER X F Γ k` means `Γ` is reached from `F` in `k` steps. Steps: resolution/weakening;
deletion of a present clause; **definition** `z ↔ g(a, b)` of a name `z ∈ X` that occurs in no
present clause (counted as 4 steps). A name may be redefined once nothing mentions it. Textbook
ER is the case where no clause is deleted, so each name is defined once. -/
inductive InPlaceER (X : Finset (Fin n)) (F : CNF n) : CNF n → ℕ → Prop where
  | start : InPlaceER X F F 0
  | res {Γ : CNF n} {k : ℕ} {C : Clause n} : InPlaceER X F Γ k → ResStep Γ C →
      InPlaceER X F (insert C Γ) (k + 1)
  | del {Γ : CNF n} {k : ℕ} (C : Clause n) : InPlaceER X F Γ k → C ∈ Γ →
      InPlaceER X F (Γ.erase C) (k + 1)
  | define {Γ : CNF n} {k : ℕ} (z a b : Fin n) (g : Bool → Bool → Bool) : InPlaceER X F Γ k →
      z ∈ X → a ≠ z → b ≠ z → ¬ Occurs Γ z → InPlaceER X F (Γ ∪ defClauses z a b g) (k + 4)

/-- A formula in which every variable occurs. `DRefutesFrom R (full n) Γ E` is a refutation
with deletion from `Γ` whose clauses may use all `n` variables: with new variables, if `Γ` uses
fewer. -/
def full (n : ℕ) : CNF n := univ.image fun x => {(x, true)}

/-- **A DRAT⁻₂ step**: `C` is RUP with respect to `Γ`, or `C` has at most two literals and is
RAT with respect to `Γ` on one of them (Buss and Thapen, Definition 1.7). RUP lines may be of any
width. -/
def WidthTwoStep (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ (C.card ≤ 2 ∧ ∃ p, RATon Γ C p)

/-- **A refutation in DRAT⁻₂** (DRAT⁻ whose RAT lines have width at most two), oldest step first,
from the current set `Γ`: `DRefutesFrom .RAT F` with `Step .RAT` replaced by `WidthTwoStep`.
Added clauses are not tautologies and use only variables occurring in `F`; any present clause may
be deleted; at the end the empty clause is present. -/
def WidthTwoDRefutesFrom (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ WidthTwoStep Γ C ∧
      WidthTwoDRefutesFrom F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ WidthTwoDRefutesFrom F (Γ.erase C) E

/-- **A DRAT⁻₂ refutation of `F`.** Size `E.length` (additions and deletions). -/
def WidthTwoDRefutes (F : CNF n) (E : List (DStep n)) : Prop := WidthTwoDRefutesFrom F F E

/-! ### DNF-resolution and DRAT with few pivot variables (Theorem 16)

DNF-resolution is resolution whose lines are disjunctions of conjunctions of literals; `Res(k)`
(Krajíček) is the subsystem in which every conjunction has at most `k` literals. A *term* is a
set of literals, read as their conjunction (the empty term is true); a *line* is a set of terms,
read as their disjunction (the empty line is false). -/

/-- A line of a DNF-resolution refutation: a set of terms, each a set of literals. -/
abbrev DNFLine (n : ℕ) := Finset (Finset (Lit n))

/-- The justification of a line; `i`, `j` are the indices of the premises. -/
inductive DNFInference (n : ℕ) where
  | ax (C : Clause n)
  | em (l : Lit n)
  | top
  | sub (i : ℕ)
  | cut (i j : ℕ) (T : Finset (Lit n))
  | andI (i j : ℕ) (T₁ T₂ : Finset (Lit n))

/-- Line `k` of `L` follows by the given inference; `V` are the usable variables and `w` bounds
the number of literals of a cut term.
* `ax C`: a clause `C` of `F`, as the line of its one-literal terms;
* `em l`: the line `l ∨ ¬l`;
* `top`: any line that contains the empty term;
* `sub i`: every term of line `i` contains a term of line `k` (weakening and ∧-elimination);
* `cut i j T`: from `A ∨ T` (line `i`) and `B ∨ ¬l₁ ∨ … ∨ ¬l_r` (line `j`), where
  `T = l₁ ∧ … ∧ l_r` is a consistent term of at most `w` literals on the variables `V`, infer
  any line containing `A ∨ B`;
* `andI i j T₁ T₂`: from `A ∨ T₁` (line `i`) and `B ∨ T₂` (line `j`) infer any line containing
  `A ∨ B ∨ (T₁ ∧ T₂)`. -/
def DNFOk (F : CNF n) (V : Fin n → Prop) (w : ℕ) (L : ℕ → DNFLine n) (k : ℕ) :
    DNFInference n → Prop
  | .ax C => C ∈ F ∧ L k = C.image fun l => ({l} : Finset (Lit n))
  | .em l => L k = {{l}, {l.neg}}
  | .top => (∅ : Finset (Lit n)) ∈ L k
  | .sub i => i < k ∧ ∀ T ∈ L i, ∃ T' ∈ L k, T' ⊆ T
  | .cut i j T => i < k ∧ j < k ∧ ¬ Taut (T.image Lit.neg) ∧ (∀ l ∈ T, V l.1) ∧ T.card ≤ w ∧
      L i ⊆ insert T (L k) ∧ L j ⊆ L k ∪ T.image fun l => ({l.neg} : Finset (Lit n))
  | .andI i j T₁ T₂ => i < k ∧ j < k ∧ T₁ ∪ T₂ ∈ L k ∧
      L i ⊆ insert T₁ (L k) ∧ L j ⊆ insert T₂ (L k)

/-- **A DNF-resolution refutation of `F`** on the variables `V`: lines `L 0, …, L (N − 1)`
(dag-like: a line may be used any number of times), the last one empty, line `k` justified by
`J k`; every line has at most `p` terms, and every term is consistent (it does not contain a
literal and its negation), has at most `w` literals and uses only variables in `V`. For `w = k`
this contains the refutations of `Res(k)`; for `w = 1` those of resolution with weakening. -/
structure DNFRefutes (F : CNF n) (V : Fin n → Prop) (N w p : ℕ) (L : ℕ → DNFLine n)
    (J : ℕ → DNFInference n) : Prop where
  pos : 0 < N
  last : L (N - 1) = ∅
  ok : ∀ k < N, DNFOk F V w L k (J k)
  cons : ∀ k < N, ∀ T ∈ L k, ¬ Taut (T.image Lit.neg)
  vars : ∀ k < N, ∀ T ∈ L k, ∀ l ∈ T, V l.1
  width : ∀ k < N, ∀ T ∈ L k, T.card ≤ w
  terms : ∀ k < N, (L k).card ≤ p

/-- **A DRAT step with pivot variable in `M`**: `C` is RUP with respect to `Γ`, or `C` is RAT
with respect to `Γ` on a literal whose variable is in `M` (Buss and Thapen, Definition 1.7). -/
def PivotStep (M : Finset (Fin n)) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ p, p.1 ∈ M ∧ RATon Γ C p

/-- A DRAT⁻ refutation, oldest step first, from the current set `Γ`, in which every added clause
that is not RUP is RAT on a variable of `M`: `DRefutesFrom .RAT F` with `Step .RAT` replaced by
`PivotStep M`. -/
def PivotDRefutesFrom (M : Finset (Fin n)) (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ PivotStep M Γ C ∧
      PivotDRefutesFrom M F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ PivotDRefutesFrom M F (Γ.erase C) E

/-- **A DRAT⁻ refutation of `F` with pivot variables in `M`.** Size `E.length`. -/
def PivotDRefutes (M : Finset (Fin n)) (F : CNF n) (E : List (DStep n)) : Prop :=
  PivotDRefutesFrom M F F E

/-- The cost of the pointer walk behind Theorem 16(a) on a decision DAG with `2 ^ K` nodes, at
most `g` branches and `p` pieces per node, for a formula with `f` clauses: of order
`8^K p + 4^K p g + 2^K f`. -/
def dnfWalkCost (K g p f : ℕ) : ℕ :=
  (2 * (K + (2 ^ K + 2 ^ K * p)) + f)
    + 2 ^ K * (2 * ((2 ^ K + g) * K + (2 ^ K + 2 ^ K * p) * (g + 1 + 2 ^ (K + 1)))
        + (f + (2 ^ K + 2 ^ K * p)))
    + 2 ^ (K + 1)

/-- The cost of Theorem 16(a) with one further name: the `4^K` assignments of the `2K` pointer
variables, each with one pointer walk. -/
def dnfCoverCost (K g p f : ℕ) : ℕ :=
  2 ^ (2 * K) * (2 * (f + (f + 2 * K) + dnfWalkCost K g p f) + 7 * f + 9 * 2 ^ (2 * K)
      + 2 * (2 * K) + 4)
    + 2 ^ (2 * K + 1)

/-- **The cost of Theorem 16(a) for DRAT⁻ when at least `2K` variables occur**: a bound for the
number of DRAT⁻ steps that replace a
DNF-resolution refutation with at most `2 ^ K` lines, at most `p` terms per line and at most `w`
literals per term, of a formula with `f` clauses. With `c = dnfCoverCost K (w + 1) (max p 1) f`,
which is of order `32^K p + 16^K p w + 8^K f`, it is `c (f + c + 2) (2M + 1 + 2 (2M + 1)²)`,
`M = f + c` (the further name is eliminated at a cost cubic in `f + c` per step): a polynomial
in `2 ^ K`, `w`, `p` and `f`, with no factor `2 ^ w`. -/
def dnfCost (K w p f : ℕ) : ℕ :=
  dnfCoverCost K (w + 1) (max p 1) f *
    ((f + dnfCoverCost K (w + 1) (max p 1) f + 2) *
      ((2 * (f + dnfCoverCost K (w + 1) (max p 1) f) + 1) +
        2 * ((2 * (f + dnfCoverCost K (w + 1) (max p 1) f) + 1) *
          (2 * (f + dnfCoverCost K (w + 1) (max p 1) f) + 1))))

/-- The number of terms per line in Theorem 16(b): `k` pivot variables, `f` clauses, `t` steps,
`n` variables. -/
def pivotTerms (n k f t : ℕ) : ℕ := 2 * (k + (f + t) + 1) + 6 * n + 2

/-- **The number of lines in Theorem 16(b)** for each of the `2 ^ K` nodes: with
`q = k + f + t + 1` and `B = f + (4n + 1) q + 4n + (2n + 1)²`, it is
`(2n + 2) ((q + 1) B + q) + B`, a polynomial in `n + k + f + t`. -/
def pivotLines (n k f t : ℕ) : ℕ :=
  (2 * n + 2) * (((k + (f + t) + 1) + 1) *
      (f + (4 * n + 1) * (k + (f + t) + 1) + 4 * n + (2 * n + 1) * (2 * n + 1))
      + (k + (f + t) + 1))
    + (f + (4 * n + 1) * (k + (f + t) + 1) + 4 * n + (2 * n + 1) * (2 * n + 1))

/-- **Lower bound with `t` spare variables, input kept subsumed**: every
refutation of `F` in DBC, DRAT, DSPR, DPR, DSR over `n + t` variables, all usable, that keeps
every clause of `F` subsumed makes `a` additions with `2^(b+1) ≤ (4a)^(2^t)`. For `t = 0` this
is `LowerBoundInputSubsumed`; it is exponential for constant `t` and void for `t ≥ log₂ b`. -/
def LowerBoundSpareVariables (F : CNF n) (b : ℕ) : Prop := ∀ (t : ℕ) (R : Rule) (E : List (DStep (n
    + t))),
  DRefutesFrom R (full (n + t)) (embed (Nat.le_add_right n t) F) E →
  InputSubsumed (embed (Nat.le_add_right n t) F) (embed (Nat.le_add_right n t) F) E →
    2 ^ (b + 1) ≤ (4 * additions E) ^ 2 ^ t

/-- **Lower bound on the pool**: an in-place ER refutation of `F` with pool `X` and `k` steps,
`|F| + k ≤ 2^a`, has `⌊log₂ ⌊(b − 1)/(a + 1)⌋⌋ ≤ |X|`. Unrestricted deletion. -/
def PoolSizeLowerBound (F : CNF n) (b : ℕ) : Prop := ∀ (X : Finset (Fin n)) (Γ : CNF n) (k a : ℕ),
  InPlaceER X F Γ k → (∅ : Clause n) ∈ Γ → F.card + k ≤ 2 ^ a → 1 ≤ a →
    Nat.log 2 ((b - 1) / (a + 1)) ≤ X.card

/-- **Polynomial refutations of a 3-XOR system in three further systems** (Proposition 11(a)):
an extended resolution refutation of its CNF, read over some `N ≥ n` variables, with at most
`2448 (n + 2)(n + 1)` clauses; an LK refutation with at most `66000 n³ (⌊log₂ n⌋ + 2)` symbols;
and a tree-like Res(⊕) refutation with at most `32m + 6` lines. -/
def EasyXor {m : ℕ} (X : Xor3 n m) : Prop :=
  (∃ (N : ℕ) (h : n ≤ N) (E : List (ERStep N)),
      ERRefutes (embed h X.cnf) E ∧ erSize E ≤ 2448 * ((n + 2) * (n + 1))) ∧
  (∃ L, LKRefutes X.cnf L ∧ lkSize L ≤ 66000 * n ^ 3 * (Nat.log 2 n + 2)) ∧
  (∃ s, TreeResLin X.cnf ∅ s ∧ s ≤ 32 * m + 6)

/-- The rate of the supporting dag-like Res(⊕) lower bound (not in the paper): `1 / (200 c_P²)` with
`c_P = 28 (108 P)^(4P + 1)`. -/
noncomputable def resLinRate (P : ℕ) : ℝ := 1 / (200 * ((28 * (108 * P) ^ (4 * P + 1) : ℕ) : ℝ) ^ 2)

/-- The degree parameter of the supporting lower bound for RAT over Res(⊕) (not in the paper),
linear in `n = 3N`: `⌊⌊⌊3N / (108P)^(4P+1)⌋ / (2P+1)⌋ / (2K)⌋ / (1 + W·K)` with `W = 1 + 6P` and
`K = (4P + 1)(2P)(2P + 2)`. -/
def ratResLinDegree (P N : ℕ) : ℕ :=
  N * 3 / (108 * P) ^ (4 * P + 1) / (2 * P + 1) / (2 * ((4 * P + 1) * (2 * P) * (2 * P + 2))) /
    (1 + (1 + 3 * (2 * P)) * ((4 * P + 1) * (2 * P) * (2 * P + 2)))

/-- The rate of the supporting lower bound for semantic `ΣΠΣ`-PC (not in the paper): `2c²` with
`c = 6((1 + 6P)³ + 2) · 28 (108 P)^(4P + 1)`. -/
def pcRate (P : ℕ) : ℕ :=
  2 * ((6 * ((1 + 2 * P * 3) ^ 3 + 2) * (28 * (108 * P) ^ (4 * P + 1))) *
    (6 * ((1 + 2 * P * 3) ^ 3 + 2) * (28 * (108 * P) ^ (4 * P + 1))))

/-- The degree parameter of Proposition 11(b), linear in `n = 3N`:
`⌊⌊3N / (108P)^(4P+1)⌋ / 28⌋`. -/
def boundedERDegree (P N : ℕ) : ℕ := N * 3 / (108 * P) ^ (4 * P + 1) / 28

/-- The base `C_P = 8 · 28 (108P)^(4P+1)` of the lower bound of Proposition 11(b). -/
def boundedERBase (P : ℕ) : ℕ := 8 * (28 * (108 * P) ^ (4 * P + 1))

/-- `q` is bounded by a polynomial. -/
def Poly (q : ℕ → ℕ) : Prop := ∃ C k, ∀ x, q x ≤ C * (x + 1) ^ k

/-- **DRAT⁻ polynomially simulates ER with bound `q`.** `F` has `n` variables, all occurring; the ER
refutation is over `N ≥ n` variables (extension variables `x_n … x_{N−1}`), of size `s`; the
DRAT⁻ refutation of `F` has `≤ q (N + |F| + s)` steps. -/
def DratSimulatesER (q : ℕ → ℕ) : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ E, ERRefutes (embed h F) E →
    ∃ D, DRefutes .RAT F D ∧ D.length ≤ q (N + F.card + erSize E)

/-- **In-place ER on the formula's own `n` names polynomially simulates ER with bound `q`.** -/
def InPlaceSimulatesER (q : ℕ → ℕ) : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ E, ERRefutes (embed h F) E →
    ∃ (Γ : CNF n) (k : ℕ), InPlaceER univ F Γ k ∧ (∅ : Clause n) ∈ Γ ∧
      k ≤ q (N + F.card + erSize E)

/-- **DSR⁻ polynomially simulates ER with bound `q`**: `DratSimulatesER` with DSR⁻ refutations in
place of DRAT⁻ refutations. -/
def DsrSimulatesER (q : ℕ → ℕ) : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ E, ERRefutes (embed h F) E →
    ∃ D, DRefutes .SR F D ∧ D.length ≤ q (N + F.card + erSize E)

/-! ### Chain padding (Corollary 8(iv), Proposition 18) -/

/-- A literal of `F` read over `n + m` variables. -/
def liftLit (m : ℕ) (l : Lit n) : Lit (n + m) := (Fin.castLE (Nat.le_add_right n m) l.1, l.2)

/-- The chain names `w₁, …, w_m`: the variables `n, …, n + m − 1`. -/
def chainNames (n m : ℕ) : List (Fin (n + m)) := List.ofFn fun i : Fin m => Fin.natAdd n i

/-- The variable `u` of `F` read over `n + m` variables (`w₀`). -/
def liftVar (m : ℕ) (u : Fin n) : Fin (n + m) := Fin.castLE (Nat.le_add_right n m) u

/-- The last chain name `w_m` (`u` itself when `m = 0`). -/
def chainTop (m : ℕ) (u : Fin n) : Fin (n + m) := (chainNames n m).getLastD (liftVar m u)

/-- The padded literal: `ū` becomes `w̄_m`, every other literal is unchanged. -/
def padLit (m : ℕ) (u : Fin n) (l : Lit n) : Lit (n + m) :=
  if l = (u, false) then (chainTop m u, false) else liftLit m l

/-- The padded clause. -/
def padClause (m : ℕ) (u : Fin n) (C : Clause n) : Clause (n + m) := C.image (padLit m u)

/-- The implication chain `a → b₁ → b₂ → ⋯`: the clauses `ā ∨ b₁`, `b̄₁ ∨ b₂`, …. -/
def implicationChain {N : ℕ} (a : Fin N) : List (Fin N) → CNF N
  | [] => ∅
  | b :: bs => insert {(a, false), (b, true)} (implicationChain b bs)

/-- **The chain padding `Pad_m(F, u)`**, a CNF on `n + m` variables: every negative occurrence
`ū` in `F` is replaced by `w̄_m`, the positive occurrences of `u` are kept, and the clauses
`ū ∨ w₁`, `w̄₁ ∨ w₂`, …, `w̄_{m−1} ∨ w_m` are added, where `w₁, …, w_m` are the `m` new
variables. `Pad_0(F, u)` is `F`. -/
def pad (F : CNF n) (u : Fin n) (m : ℕ) : CNF (n + m) :=
  F.image (padClause m u) ∪ implicationChain (liftVar m u) (chainNames n m)

/-- **DRAT⁻ undoes chain padding with bound `q`.** `F` has `n` variables, all occurring, and no
tautology; a DRAT⁻ refutation of `Pad_m(F, u)` with `s` steps gives a DRAT⁻ refutation of `F`
with `≤ q (n + m + |F| + s)` steps. -/
def Unpad (q : ℕ → ℕ) : Prop :=
  ∀ (n m : ℕ) (F : CNF n) (u : Fin n), (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    ∀ D : List (DStep (n + m)), DRefutes .RAT (pad F u m) D →
      ∃ D' : List (DStep n), DRefutes .RAT F D' ∧ D'.length ≤ q (n + m + F.card + D.length)

/-- The collapse `σ` on variables: every chain name is sent to `u`. -/
def collapseVar (m : ℕ) (u : Fin n) (x : Fin (n + m)) : Fin (n + m) :=
  if n ≤ x.val then liftVar m u else x

/-- The collapse `σ` on literals. -/
def collapseLit (m : ℕ) (u : Fin n) (l : Lit (n + m)) : Lit (n + m) := (collapseVar m u l.1, l.2)

/-- The collapse `σ` on clauses. -/
def collapseClause (m : ℕ) (u : Fin n) (C : Clause (n + m)) : Clause (n + m) :=
  C.image (collapseLit m u)

/-- **A collapsible line** (Proposition 18). The clause `C` follows from `Γ` by unit propagation
(it may contain chain names); or `C` is RAT on a literal `p` with respect to `Γ` and either
(A) some clause `p̄ ∨ E` of `Γ` has `σ(l) = σ(p)` for every literal `l` of `E`, or
(B) every clause `D` of `Γ` such that `σ(D)` is not a tautology and contains `σ(p̄)` contains
`p̄` itself, and no other literal of `D` is sent to `σ(p̄)`. -/
def Collapsible (m : ℕ) (u : Fin n) (Γ : CNF (n + m)) (C : Clause (n + m)) : Prop :=
  RUP Γ C ∨ ∃ p, RATon Γ C p ∧
    ((∃ D ∈ Γ, p.neg ∈ D ∧ ∀ l ∈ D.erase p.neg, collapseLit m u l = collapseLit m u p) ∨
     (∀ D ∈ Γ, ¬ Taut (collapseClause m u D) → collapseLit m u p.neg ∈ collapseClause m u D →
        p.neg ∈ D ∧ ∀ l ∈ D, l ≠ p.neg → collapseLit m u l ≠ collapseLit m u p.neg))

/-- **A DRAT refutation with deletion from `Γ`, on `n + m` variables, all of whose added lines
are collapsible**, oldest step first. Every such refutation of `Pad_m(F, u)`, `m ≥ 1`, is a
DRAT⁻ refutation (all `n + m` variables occur in the padded formula). -/
def CollapsibleRefutes (m : ℕ) (u : Fin n) : CNF (n + m) → List (DStep (n + m)) → Prop
  | Γ, [] => (∅ : Clause (n + m)) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ Collapsible m u Γ C ∧ CollapsibleRefutes m u (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ CollapsibleRefutes m u (Γ.erase C) E

/-- The SR⁻ constant `c₁`, given by its defining equations (a tower; the kernel cannot evaluate
it): `c₁ = 2^(42·⌊(E+173)/3⌋ + 4 + (E+167))`, `E = R^(R+1) + 201`, `R = 10⁶·2³⁰`. -/
def IsXorConstant (d : ℕ) : Prop :=
  ∃ R E : ℕ, R = 1000000 * 2 ^ 30 ∧ E = R * R ^ R + 201 ∧
    d = 2 ^ (42 * ((E + 173) / 3) + 4 + (E + 167))

/-- The cost of replaying one DRAT step in place, over `M` names and `h` clauses. -/
def ratCost (M h : ℕ) : ℕ :=
  (M + 1) * (h + 3 * M + 20) + ((h + 1) * (2 * M + 4) * 2 + 4 * h + M + 24)

/-- The cost of replaying one DRAT step by DBC steps, over `n` variables and `M` clauses. -/
def bcCost (n M : ℕ) : ℕ := 2 * (M * (2 * n)) + 2 * M + 1

/-! ### DBC⁻ and DNF-resolution; `Res(k)` (Theorem 16(a)) -/

/-- **The bound for DRAT⁻ in Theorem 16(a), with no condition on the number of
variables**, for a DNF-resolution refutation with `N` lines, at most `p` terms per line and at
most `w` literals per term, of a formula with `f` clauses: the cost `dnfCost` at
`K = ⌈log₂ N⌉` (`Nat.clog 2 N`), or `4^K` for a formula in which
fewer than `2K` variables occur, which is refuted by brute force. -/
def dnfCostDRAT (N w p f : ℕ) : ℕ :=
  max (dnfCost (Nat.clog 2 N) w p f) (2 ^ (2 * Nat.clog 2 N))

/-- **The bound for DBC⁻ in Theorem 16(a)**, for a DNF-resolution refutation
with `N` lines, at most `p` terms per line and at most `w` literals per term, of a formula with
`f` clauses on `n` variables: with `K = ⌈log₂ N⌉` (`Nat.clog 2 N`) and `d = dnfCost K w p f`, the
`d` DRAT⁻ steps of `dnfCost`, each replayed by `bcCost n (f + d)` DBC⁻ steps
(Theorem 7(c)); or `4^K` for a formula in which fewer than `2K` variables occur. -/
def dnfCostDBC (N w p f n : ℕ) : ℕ :=
  max (dnfCost (Nat.clog 2 N) w p f * bcCost n (f + dnfCost (Nat.clog 2 N) w p f))
    (2 ^ (2 * Nat.clog 2 N))

/-- The justification of a line of a `Res(k)` refutation, with the rules in the form "from
`A ∨ …` and `B ∨ …` infer `…`"; `i`, `j` are the indices of the premises, `A`, `B` the side
formulas. -/
inductive ResKInference (n : ℕ) where
  | ax (C : Clause n)
  | em (l : Lit n)
  | weak (i : ℕ) (B : DNFLine n)
  | andE (i : ℕ) (A : DNFLine n) (T T' : Finset (Lit n))
  | andI (i j : ℕ) (A B : DNFLine n) (T₁ T₂ : Finset (Lit n))
  | cut (i j : ℕ) (A B : DNFLine n) (T : Finset (Lit n))

/-- Line `m` of `L` follows by the given rule of `Res(k)`.
* `ax C`: a clause `C` of `F`, as the line of its one-literal terms;
* `em l`: the axiom `l ∨ ¬l` (present in some presentations of `Res(k)`);
* `weak i B`: from `A` (line `i`) infer `A ∨ B`;
* `andE i A T T'`: from `A ∨ T` (line `i`) infer `A ∨ T'`, for a sub-conjunction `T'` of `T`;
* `andI i j A B T₁ T₂`: from `A ∨ T₁` (line `i`) and `B ∨ T₂` (line `j`) infer
  `A ∨ B ∨ (T₁ ∧ T₂)`;
* `cut i j A B T`: from `A ∨ (l₁ ∧ … ∧ l_r)` (line `i`, `T = l₁ ∧ … ∧ l_r`) and
  `B ∨ ¬l₁ ∨ … ∨ ¬l_r` (line `j`) infer `A ∨ B`.

Lines are sets of terms, so `A ∨ T` is `insert T A` and `A ∨ B` is `A ∪ B`: the conclusion of
each rule is the stated line exactly, with no built-in weakening. -/
def ResKOk (F : CNF n) (L : ℕ → DNFLine n) (m : ℕ) : ResKInference n → Prop
  | .ax C => C ∈ F ∧ L m = C.image fun l => ({l} : Finset (Lit n))
  | .em l => L m = {{l}, {l.neg}}
  | .weak i B => i < m ∧ L m = L i ∪ B
  | .andE i A T T' => i < m ∧ T' ⊆ T ∧ L i = insert T A ∧ L m = insert T' A
  | .andI i j A B T₁ T₂ => i < m ∧ j < m ∧ L i = insert T₁ A ∧ L j = insert T₂ B ∧
      L m = insert (T₁ ∪ T₂) (A ∪ B)
  | .cut i j A B T => i < m ∧ j < m ∧ L i = insert T A ∧
      L j = B ∪ T.image (fun l => ({l.neg} : Finset (Lit n))) ∧ L m = A ∪ B

/-- **A `Res(k)` refutation of `F`** on the variables `V`: lines `L 0, …, L (N − 1)` (dag-like),
the last one empty, line `m` justified by the rule `J m` (`ResKOk`); every line has at most `p`
terms, and every term is consistent (it does not contain a literal and its negation), has at
most `k` literals and uses only variables in `V`. -/
structure ResKRefutes (F : CNF n) (V : Fin n → Prop) (N k p : ℕ) (L : ℕ → DNFLine n)
    (J : ℕ → ResKInference n) : Prop where
  pos : 0 < N
  last : L (N - 1) = ∅
  ok : ∀ m < N, ResKOk F L m (J m)
  cons : ∀ m < N, ∀ T ∈ L m, ¬ Taut (T.image Lit.neg)
  vars : ∀ m < N, ∀ T ∈ L m, ∀ l ∈ T, V l.1
  width : ∀ m < N, ∀ T ∈ L m, T.card ≤ k
  terms : ∀ m < N, (L m).card ≤ p

/-- The inference of DNF-resolution (`DNFInference`) that corresponds to a rule of `Res(k)`:
axioms to axioms, weakening and ∧-elimination to `sub`, ∧-introduction to `andI`, cut to `cut`;
the side formulas are dropped. -/
def ResKInference.toDNF : ResKInference n → DNFInference n
  | .ax C => .ax C
  | .em l => .em l
  | .weak i _ => .sub i
  | .andE i _ _ _ => .sub i
  | .andI i j _ _ T₁ T₂ => .andI i j T₁ T₂
  | .cut i j _ _ T => .cut i j T

/-- **The 3-CNF constant `c(P)`**, in closed form (a tower; `⌊log₂⌋` is `Nat.log 2`). The lower
bound
of Theorem 2 has exponent `⌊3N / c(P)⌋ − 1`. -/
def cnfConstant (P : ℕ) : ℕ :=
  let M := 1 + 3 * (2 * P)
  let D := (4 * P + 1) * (3 * (2 * P) + 3)
  let S := 6 * (2 * P) + 4
  let Y := 2 * P * 2 ^ (11 * S) + 8 + 2 * (2 * (M ^ 4 * 2 ^ M)) ^ (4 * D)
  let W := (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * D)) * 4
  let γ := 21 * ((2 * P / 3 - 1018) / 176) + 5 * ((2 * P / 3 - 1018) % 176 / 42) - 1
  let J := 128 * γ + 8
  let X := M ^ J
  let Z := M ^ (2 * (4 * D) + 2) * (1 + M * D)
  let L := 64 * J * (2 * P) * Z * X
  let C₀ := 56 * J * (2 * P) * (8 * X * W * L ^ (8 * (2 * P) * J)) * Z + 8 * J * (2 * P) * X
  let K := C₀ * (M + 1) * (2 * P) + X
  let A := 8 * D * (5 * M + 1) + 6 * S + (Nat.log 2 (16 * (W * K) * Y) + 1)
  W * K * (4 * 2 ^ A)

/-- **The 3-CNF constant `c₂(P)` for deletion of input clauses**: `cnfConstant` with the factor
`K` doubled. The lower bound of Theorem 3(c) has exponent
`⌊3N / c₂(P)⌋ − 1`. -/
def cnfDeletionConstant (P : ℕ) : ℕ :=
  let M := 1 + 3 * (2 * P)
  let D := (4 * P + 1) * (3 * (2 * P) + 3)
  let S := 6 * (2 * P) + 4
  let Y := 2 * P * 2 ^ (11 * S) + 8 + 2 * (2 * (M ^ 4 * 2 ^ M)) ^ (4 * D)
  let W := (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * D)) * 4
  let γ := 21 * ((2 * P / 3 - 1018) / 176) + 5 * ((2 * P / 3 - 1018) % 176 / 42) - 1
  let J := 128 * γ + 8
  let X := M ^ J
  let Z := M ^ (2 * (4 * D) + 2) * (1 + M * D)
  let L := 64 * J * (2 * P) * Z * X
  let C₀ := 56 * J * (2 * P) * (8 * X * W * L ^ (8 * (2 * P) * J)) * Z + 8 * J * (2 * P) * X
  let K := 2 * (C₀ * (M + 1) * (2 * P) + X)
  let A := 8 * D * (5 * M + 1) + 6 * S + (Nat.log 2 (16 * (W * K) * Y) + 1)
  W * K * (4 * 2 ^ A)

/-- **The width constant `w₂(P)`**: the width budgets of the released-variable lower bounds
(Theorem 4) are stated against `W = ⌊3N / w₂(P)⌋`, linear in `N`. -/
def cnfFreedWidth (P : ℕ) : ℕ :=
  let M := 1 + 3 * (2 * P)
  let D := (4 * P + 1) * (3 * (2 * P) + 3)
  let W := (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * D)) * 4
  let γ := 21 * ((2 * P / 3 - 1018) / 176) + 5 * ((2 * P / 3 - 1018) % 176 / 42) - 1
  let J := 128 * γ + 8
  let X := M ^ J
  let Z := M ^ (2 * (4 * D) + 2) * (1 + M * D)
  let L := 64 * J * (2 * P) * Z * X
  let C₀ := 56 * J * (2 * P) * (8 * X * W * L ^ (8 * (2 * P) * J)) * Z + 8 * J * (2 * P) * X
  let K := 2 * (C₀ * (M + 1) * (2 * P) + X)
  W * K

/-- **The 3-CNF constant `c₄(P)`**: `cnfConstant` with the factor `K` multiplied by four. The
lower bound for released variables used one at a time (Theorem 4(b)) has exponent
`⌊3N / c₄(P)⌋ − 1`. -/
def cnfFreedConstant (P : ℕ) : ℕ :=
  let M := 1 + 3 * (2 * P)
  let D := (4 * P + 1) * (3 * (2 * P) + 3)
  let S := 6 * (2 * P) + 4
  let Y := 2 * P * 2 ^ (11 * S) + 8 + 2 * (2 * (M ^ 4 * 2 ^ M)) ^ (4 * D)
  let W := (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * D)) * 4
  let γ := 21 * ((2 * P / 3 - 1018) / 176) + 5 * ((2 * P / 3 - 1018) % 176 / 42) - 1
  let J := 128 * γ + 8
  let X := M ^ J
  let Z := M ^ (2 * (4 * D) + 2) * (1 + M * D)
  let L := 64 * J * (2 * P) * Z * X
  let C₀ := 56 * J * (2 * P) * (8 * X * W * L ^ (8 * (2 * P) * J)) * Z + 8 * J * (2 * P) * X
  let K := 4 * (C₀ * (M + 1) * (2 * P) + X)
  let A := 8 * D * (5 * M + 1) + 6 * S + (Nat.log 2 (16 * (W * K) * Y) + 1)
  W * K * (4 * 2 ^ A)

/-! ### Spare variables (Theorem 9, Lemma 15, Proposition 17) -/

/-- **The permissive form of substitution redundancy**: `Γ ∧ C̄ ⊢₁ (Γ ∪ {C})|τ`. Every clause
`D` of `Γ ∪ {C}` is satisfied by `τ`, or `D|τ` follows by unit propagation from `Γ` together
with the negation of `C`. Buss and Thapen's rule (`Witness`) implies it: there `τ ⊨ C` is required,
and
`Γ|α ⊢₁ E` implies `Γ ∧ α ⊢₁ E`. The converse is not known; the lower bounds of the library
are proved for this larger rule. -/
def WeakWitness (Γ : CNF n) (C : Clause n) (τ : Subst n) : Prop :=
  ∀ D ∈ insert C Γ, SubstSat τ D ∨ RUP (Γ ∪ C.image fun l => {l.neg}) (substClause τ D)

/-- **Derivations that keep the input, permissive rule.** `KeepDerivation ok W F Γ k`: starting
from `F`, the current set `Γ` is reached with `k` additions. A step adds a non-tautological
clause that is RUP with respect to the current set, or has a permissive witness `τ` with `W τ`,
in both cases only when the current set satisfies `ok`; or it deletes any clause that is not a
clause of `F` (so the clauses of `F` are always present). Any of the `n` variables may be used. -/
inductive KeepDerivation (ok : CNF n → Prop) (W : Subst n → Prop) (F : CNF n) :
    CNF n → ℕ → Prop where
  | start : KeepDerivation ok W F F 0
  | rup {Γ : CNF n} {k : ℕ} {C : Clause n} : KeepDerivation ok W F Γ k → ok Γ → ¬ Taut C →
      RUP Γ C → KeepDerivation ok W F (insert C Γ) (k + 1)
  | sr {Γ : CNF n} {k : ℕ} {C : Clause n} (τ : Subst n) : KeepDerivation ok W F Γ k → ok Γ →
      ¬ Taut C → W τ → WeakWitness Γ C τ → KeepDerivation ok W F (insert C Γ) (k + 1)
  | del {Γ : CNF n} {k : ℕ} (C : Clause n) : KeepDerivation ok W F Γ k → C ∉ F →
      KeepDerivation ok W F (Γ.erase C) k

/-- **Lower bound with the input kept, permissive rule**: every derivation that keeps the input
and reaches a set containing the empty clause makes at least `2^b / 2` additions. This is the
hypothesis of Theorem 9 as formalised; it implies the lower bound for DSR⁻ refutations that
keep every clause of `F` present. -/
def LowerBoundKeepInput (F : CNF n) (b : ℕ) : Prop :=
  ∀ Γ k, KeepDerivation (fun _ => True) (fun _ => True) F Γ k → (∅ : Clause n) ∈ Γ →
    2 ^ b ≤ 2 * k

/-- The resolvent on the literal `q` of a clause `A ∋ q` and a clause `B ∋ q̄`. -/
def resolvent (q : Lit n) (A B : Clause n) : Clause n := A.erase q ∪ B.erase q.neg

open Classical in
/-- The non-tautological resolvents on the literal `q` of two clauses of `Γ`. -/
noncomputable def resolvents (q : Lit n) (Γ : CNF n) : CNF n :=
  (((Γ.filter fun A => q ∈ A) ×ˢ (Γ.filter fun B => q.neg ∈ B)).image
    fun x => resolvent q x.1 x.2).filter fun C => ¬ Taut C

open Classical in
/-- **Davis–Putnam elimination** `DP_p(Γ)`: the clauses of `Γ` without the variable `p`, and the
non-tautological resolvents on `p` of two clauses of `Γ`. -/
noncomputable def davisPutnam (p : Fin n) (Γ : CNF n) : CNF n :=
  (Γ.filter fun C => ∀ l ∈ C, l.1 ≠ p) ∪ (resolvents (p, true) Γ ∪ resolvents (p, false) Γ)

/-- The substitution `τ` leaves the variable `p` unchanged and sends no other variable to a
literal of `p`. -/
def LeavesAlone (p : Fin n) (τ : Subst n) : Prop :=
  τ p = .inr (p, true) ∧ ∀ x, x ≠ p → ∀ c, τ x ≠ .inr (p, c)

/-- At most `r` clauses of `Γ` contain the variable `p`. -/
def OccursAtMost (p : Fin n) (r : ℕ) (Γ : CNF n) : Prop :=
  (Γ.filter fun C => ∃ c, (p, c) ∈ C).card ≤ r

/-- A RUP clause, or a clause that is SR in the sense of Buss and Thapen (`Witness`) with a
witness `τ` satisfying `W τ`. -/
def BussThapenStep (W : Subst n → Prop) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, W τ ∧ Witness Γ C τ

/-- A RUP clause, or a clause with a permissive witness `τ` (`WeakWitness`) satisfying `W τ`. -/
def WeakStep (W : Subst n → Prop) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, W τ ∧ WeakWitness Γ C τ

/-- **A derivation that keeps the input.** `KeepRun line step F Γ k`: from `F`, the current set
`Γ` is reached with `k` additions. A step adds a non-tautological clause `C` with `line C` and
`step Γ C`, or deletes a clause that is not a clause of `F` (so every clause of `F` stays
present). Any of the `n` variables may be used. -/
inductive KeepRun (line : Clause n → Prop) (step : CNF n → Clause n → Prop) (F : CNF n) :
    CNF n → ℕ → Prop where
  | start : KeepRun line step F F 0
  | add {Γ : CNF n} {k : ℕ} {C : Clause n} : KeepRun line step F Γ k → ¬ Taut C → line C →
      step Γ C → KeepRun line step F (insert C Γ) (k + 1)
  | del {Γ : CNF n} {k : ℕ} (C : Clause n) : KeepRun line step F Γ k → C ∉ F →
      KeepRun line step F (Γ.erase C) k

/-- The clause does not contain the variable `p`. -/
def AvoidsVar (p : Fin n) (C : Clause n) : Prop := ∀ l ∈ C, l.1 ≠ p

/-- **Lower bound with the input kept, rule of Buss and Thapen**: every DSR⁻ refutation of `F`
(added clauses and witnesses may use all `n` variables) that never deletes a clause of `F`
makes at least `2^b / 2` additions. -/
def LowerBoundKeepInputSR (F : CNF n) (b : ℕ) : Prop :=
  ∀ E, DRefutesFrom .SR (full n) F E → (∀ C ∈ F, DStep.del C ∉ E) → 2 ^ b ≤ 2 * additions E

/-! ### Released variables: further regimes (Theorem 4) -/

/-- The width spent on a deleted core of `dd` clauses next to the released clusters:
`M^(2·(2·D·2dd)+3)·2dd + 2dd + dd + M + 4`, with `M = 1 + 6P` and `D = (4P+1)(6P+3)`. -/
def hybridSlack (P dd : ℕ) : ℕ :=
  (1 + 3 * (2 * P)) ^ (2 * (2 * ((4 * P + 1) * (3 * (2 * P) + 3)) * (2 * dd)) + 3) * (2 * dd) +
    2 * dd + dd + (1 + 3 * (2 * P)) + 4

/-- **Lower bound with a bounded core of deleted input clauses and released variables.** Every
refutation in DBC⁻ … DSR⁻ whose deleted clauses of `F` each lie in a set `Ec` of at most `dd`
clauses (anywhere in `F`), contain a variable of the list `qs`, or belong to `Es` — the stars of
the variables of `qs` and the clauses of `Es` pairwise far apart (`ClustersFarApart`, which
says nothing about `Ec`), `2P·|qs| + |Es| + hybridSlack P dd ≤ W` — makes `s` additions with
`2^b ≤ 2·eliminationBlowup (2P) |qs| s`. -/
def LowerBoundReleasedWithCore (F : CNF n) (P dd b W : ℕ) : Prop :=
  ∀ R E, DRefutes R F E → ∀ (qs : List (Fin n)) (Es Ec : Finset (Clause n)), qs.Nodup →
    Ec.card ≤ dd → 2 * P * qs.length + Es.card + hybridSlack P dd ≤ W →
    ClustersFarApart F qs.toFinset Es →
    (∀ C ∈ deletedInput F E, C ∈ Ec ∨ (∃ x ∈ qs, x ∈ clauseVars C) ∨ C ∈ Es) →
    2 ^ b ≤ 2 * eliminationBlowup (2 * P) qs.length (additions E)

/-- **Lower bound with released variables only.** Every refutation in DBC⁻ … DSR⁻ whose deleted
clauses of `F` each contain a variable of a set `X` of at most `t` variables (all clauses of
those variables may be deleted, at any time) makes `≥ 2^b / 2` additions. -/
def LowerBoundReleasedVariables (F : CNF n) (t b : ℕ) : Prop :=
  ∀ R E, DRefutes R F E → ∀ X : Finset (Fin n), X.card ≤ t →
    (∀ C ∈ deletedInput F E, ∃ x ∈ X, x ∈ clauseVars C) → 2 ^ b ≤ 2 * additions E


/-! ### In-place extended resolution with bounded definitions (Corollary 12) -/

/-- **In-place extended resolution with labelled definitions.** `InPlaceERLabelled ι κ ok X F Γ lab
k` is
`InPlaceER X F Γ k` (the same four moves) in which every name carries a label. The labels start
at `ι`; a definition `z ↔ g(a, b)` gives `z` the label `κ g (lab a) (lab b)`, replacing the label
of the earlier incarnation of `z`, and is allowed only if that label satisfies `ok`. Read
through the fresh renaming (every definition on a new variable, every later clause on the
current incarnation), the label of a definition is its cone, depth or Boolean function in terms
of the starting names. -/
inductive InPlaceERLabelled {α : Type} (ι : Fin n → α) (κ : (Bool → Bool → Bool) → α → α → α)
    (ok : α → Prop) (X : Finset (Fin n)) (F : CNF n) : CNF n → (Fin n → α) → ℕ → Prop where
  | start : InPlaceERLabelled ι κ ok X F F ι 0
  | res {Γ : CNF n} {lab : Fin n → α} {k : ℕ} {C : Clause n} :
      InPlaceERLabelled ι κ ok X F Γ lab k → ResStep Γ C →
        InPlaceERLabelled ι κ ok X F (insert C Γ) lab (k + 1)
  | del {Γ : CNF n} {lab : Fin n → α} {k : ℕ} (C : Clause n) :
      InPlaceERLabelled ι κ ok X F Γ lab k → C ∈ Γ →
        InPlaceERLabelled ι κ ok X F (Γ.erase C) lab (k + 1)
  | define {Γ : CNF n} {lab : Fin n → α} {k : ℕ} (z a b : Fin n) (g : Bool → Bool → Bool) :
      InPlaceERLabelled ι κ ok X F Γ lab k → z ∈ X → a ≠ z → b ≠ z → ¬ Occurs Γ z →
      ok (κ g (lab a) (lab b)) →
      InPlaceERLabelled ι κ ok X F (Γ ∪ defClauses z a b g)
        (Function.update lab z (κ g (lab a) (lab b))) (k + 4)

/-- **Every definition has cone `≤ s`**: through the earlier definitions it reads at most `s`
starting names (`cone x = {x}` at the start, `cone z = cone a ∪ cone b` for `z ↔ g(a, b)`). -/
def InPlaceERSupportAtMost (s : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ) : Prop :=
  ∃ c, InPlaceERLabelled (fun x => ({x} : Finset (Fin n))) (fun _ A B => A ∪ B)
    (fun A => A.card ≤ s)
    X F Γ c k

/-- **Every definition has nesting depth `≤ h`** (`0` at the start, `1 + max` for a
definition). -/
def InPlaceERDepthAtMost (h : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ) : Prop :=
  ∃ δ, InPlaceERLabelled (fun _ => (0 : ℕ)) (fun _ a b => max a b + 1) (fun a => a ≤ h) X F Γ δ k

/-- **Every definition has `𝔽₂`-degree `≤ d`** as a Boolean function of the starting names
(`x ↦ v x` at the start, `z ↦ g (f_a, f_b)` for `z ↔ g(a, b)`). -/
def InPlaceERDegreeAtMost (d : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ) : Prop :=
  ∃ φ, InPlaceERLabelled (fun x v => v x) (fun g f₁ f₂ v => g (f₁ v) (f₂ v))
    (fun f => F2DegreeLE d fun v => if f v then 1 else 0)
    X F Γ φ k

/-- An affine gate: no `ab` term over `𝔽₂` (constants, projections, negations, XOR, XNOR). -/
def IsAffineGate (g : Bool → Bool → Bool) : Prop :=
  g true true = xor (xor (g true false) (g false true)) (g false false)

/-- **In-place extended resolution with affine definitions only** (in-place Gaussian elimination).
-/
inductive InPlaceERAffine (X : Finset (Fin n)) (F : CNF n) : CNF n → ℕ → Prop where
  | start : InPlaceERAffine X F F 0
  | res {Γ : CNF n} {k : ℕ} {C : Clause n} : InPlaceERAffine X F Γ k → ResStep Γ C →
      InPlaceERAffine X F (insert C Γ) (k + 1)
  | del {Γ : CNF n} {k : ℕ} (C : Clause n) : InPlaceERAffine X F Γ k → C ∈ Γ →
      InPlaceERAffine X F (Γ.erase C) (k + 1)
  | define {Γ : CNF n} {k : ℕ} (z a b : Fin n) (g : Bool → Bool → Bool) :
      InPlaceERAffine X F Γ k → z ∈ X → a ≠ z → b ≠ z → ¬ Occurs Γ z → IsAffineGate g →
      InPlaceERAffine X F (Γ ∪ defClauses z a b g) (k + 4)

/-- **Lower bound for in-place extended resolution with bounded definitions.** For every number `t`
of
spare names, every pool `X` of the `3N + t` names, every `s ≥ 1` with `8s ≤ D`, and every
in-place ER refutation of `F` (read over `3N + t` names) with `k` steps, arbitrary deletion, in
which every definition has cone `≤ s`, or `𝔽₂`-degree `≤ s`, or (`s = 2^h`) depth `≤ h`:
`exp (⌊D/4s⌋ / (2 · boundedERBase P ^ s)) ≤ 2|F| + k`. -/
def LowerBoundInPlaceBoundedDefinitions (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  ∀ (t s : ℕ) (X : Finset (Fin (N * 3 + t))) (Γ : CNF (N * 3 + t)) (k : ℕ),
    1 ≤ s → 8 * s ≤ boundedERDegree P N → (∅ : Clause (N * 3 + t)) ∈ Γ →
    (InPlaceERSupportAtMost s X (embed (Nat.le_add_right (N * 3) t) F) Γ k ∨
      InPlaceERDegreeAtMost s X (embed (Nat.le_add_right (N * 3) t) F) Γ k ∨
      ∃ h, s = 2 ^ h ∧ InPlaceERDepthAtMost h X (embed (Nat.le_add_right (N * 3) t) F) Γ k) →
    Real.exp (((boundedERDegree P N / (4 * s) : ℕ) : ℝ) / (2 * ((boundedERBase P : ℕ) : ℝ) ^ s)) ≤
      ((2 * F.card + k : ℕ) : ℝ)


open Classical in
/-- **Every definition has multiplicative depth `≤ d`**: labels start at `0`; a definition
`z ↔ g(a, b)` gets `max (md a) (md b)` if `g` is affine (`IsAffineGate`: constants,
projections, negations, XOR, XNOR) and `max (md a) (md b) + 1` otherwise. -/
def InPlaceERMulDepthAtMost (d : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ) : Prop :=
  ∃ μ, InPlaceERLabelled (fun _ => (0 : ℕ))
    (fun g a b => if IsAffineGate g then max a b else max a b + 1) (fun a => a ≤ d) X F Γ μ k

/-- **Lower bound for in-place extended resolution with definitions of multiplicative depth
`≤ d`.** For every number `t` of spare names, every pool `X`, and every in-place ER refutation
of `F` (read over `3N + t` names) with `k` steps, arbitrary deletion and any number of affine
definitions, whose definitions all have multiplicative depth `≤ d`, where `8 · 2^d ≤ D`:
`exp (⌊D / (4 · 2^d)⌋ / (2 · boundedERBase P ^ (2^d))) ≤ 2|F| + k`. -/
def LowerBoundInPlaceMulDepth (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  ∀ (t d : ℕ) (X : Finset (Fin (N * 3 + t))) (Γ : CNF (N * 3 + t)) (k : ℕ),
    8 * 2 ^ d ≤ boundedERDegree P N → (∅ : Clause (N * 3 + t)) ∈ Γ →
    InPlaceERMulDepthAtMost d X (embed (Nat.le_add_right (N * 3) t) F) Γ k →
    Real.exp (((boundedERDegree P N / (4 * 2 ^ d) : ℕ) : ℝ) /
        (2 * ((boundedERBase P : ℕ) : ℝ) ^ 2 ^ d)) ≤
      ((2 * F.card + k : ℕ) : ℝ)

/-! ### Corollary 12, mixed definitions -/

/-- **Degree `≤ d` over a field `K`**: a `K`-linear combination of indicators of at most `d`
literals (`F2DegreeLE` is the case `K = 𝔽₂`). -/
def DegreeLE (K : Type) [Field K] (d : ℕ) (f : (Fin n → Bool) → K) : Prop :=
  f ∈ Submodule.span K
    {g | ∃ s : Finset (Lit n), s.card ≤ d ∧ g = fun v => if ∀ l ∈ s, v l.1 = l.2 then 1 else 0}

/-- **An `s`-bounded definition**: it depends on at most `s` coordinates, or has `𝔽₂`-degree
`≤ s`, or real degree `≤ s`, or is a threshold `[θ ≤ ∑ wᵢ xᵢ]` with `∑ |wᵢ| ≤ s`. -/
def MixedBounded (s : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  (∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ u v, (∀ i ∈ S, u i = v i) → f u = f v) ∨
  F2DegreeLE s (fun v => if f v then 1 else 0) ∨ DegreeLE ℝ s (fun v => if f v then 1 else 0) ∨
  ∃ (w : Fin n → ℤ) (θ : ℤ), ∑ i, |w i| ≤ s ∧
    f = fun v => decide (θ ≤ ∑ i, w i * if v i then 1 else 0)

/-- **Every definition is `s`-bounded** as a function of the starting names (as in
`InPlaceERDegreeAtMost`); different definitions may use different clauses of `MixedBounded`. -/
def InPlaceERMixedAtMost (s : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ) : Prop :=
  ∃ φ, InPlaceERLabelled (fun x v => v x) (fun g f₁ f₂ v => g (f₁ v) (f₂ v))
    (MixedBounded s) X F Γ φ k

/-- **`LowerBoundInPlaceBoundedDefinitions` for mixed definitions.** -/
def LowerBoundInPlaceMixed (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  ∀ (t s : ℕ) (X : Finset (Fin (N * 3 + t))) (Γ : CNF (N * 3 + t)) (k : ℕ),
    1 ≤ s → 8 * s ≤ boundedERDegree P N → (∅ : Clause (N * 3 + t)) ∈ Γ →
    InPlaceERMixedAtMost s X (embed (Nat.le_add_right (N * 3) t) F) Γ k →
    Real.exp (((boundedERDegree P N / (4 * s) : ℕ) : ℝ) / (2 * ((boundedERBase P : ℕ) : ℝ) ^ s)) ≤
      ((2 * F.card + k : ℕ) : ℝ)

/-! ### Separation from 3-XOR (Proposition 13) -/

/-- **The meanings after the definition `z ↔ g(a, b)`.** `Φ v x` is the value of the name `x`
at the assignment `v` of the `m` original variables; `z` now means `g(Φ_a, Φ_b)`. -/
def updMeaning {m : ℕ} (Φ : (Fin m → Bool) → Fin n → Bool) (z a b : Fin n)
    (g : Bool → Bool → Bool) : (Fin m → Bool) → Fin n → Bool :=
  fun v => Function.update (Φ v) z (g (Φ v a) (Φ v b))

/-- **In-place extended resolution with RUP lines, kept and eliminated names.**
`KRun d B F Φ₀ Γ T Φ k`: `Γ` is reached from `F` in `k` steps; `Φ` gives the meaning of every
name (`Φ₀` at the start); `T` lists the eliminated names. Steps: a RUP line, after which `B Γ T`
must hold; deletion of a present clause; a definition `z ↔ g(a, b)` of a name occurring in no
present clause (4 steps), either *eliminated* (`z` joins `T`), or *kept*: `a, b ∉ T`, the new
meaning of `z` has `𝔽₂`-degree `≤ d`, and `z` leaves `T`. -/
inductive KRun {m : ℕ} (d : ℕ) (B : CNF n → List (Fin n) → Prop) (F : CNF n)
    (Φ₀ : (Fin m → Bool) → Fin n → Bool) :
    CNF n → List (Fin n) → ((Fin m → Bool) → Fin n → Bool) → ℕ → Prop where
  | start : KRun d B F Φ₀ F [] Φ₀ 0
  | rup {Γ T Φ k} {C : Clause n} : KRun d B F Φ₀ Γ T Φ k → ¬ Taut C → RUP Γ C →
      B (insert C Γ) T → KRun d B F Φ₀ (insert C Γ) T Φ (k + 1)
  | del {Γ T Φ k} (C : Clause n) : KRun d B F Φ₀ Γ T Φ k → C ∈ Γ →
      KRun d B F Φ₀ (Γ.erase C) T Φ (k + 1)
  | high {Γ T Φ k} (z a b : Fin n) (g : Bool → Bool → Bool) : KRun d B F Φ₀ Γ T Φ k →
      a ≠ z → b ≠ z → ¬ Occurs Γ z →
      KRun d B F Φ₀ (Γ ∪ defClauses z a b g) (z :: T) (updMeaning Φ z a b g) (k + 4)
  | kept {Γ T Φ k} (z a b : Fin n) (g : Bool → Bool → Bool) : KRun d B F Φ₀ Γ T Φ k →
      a ≠ z → b ≠ z → ¬ Occurs Γ z → a ∉ T → b ∉ T →
      F2DegreeLE d (fun v => if updMeaning Φ z a b g v z then 1 else 0) →
      KRun d B F Φ₀ (Γ ∪ defClauses z a b g) (T.filter (· ≠ z)) (updMeaning Φ z a b g) (k + 4)

/-! ### Deleted input clauses of a 3-XOR system (Theorem 5) -/

/-- **Lower bound with released variables, for DBC⁻ and DRAT⁻.** Every refutation in DBC⁻ or DRAT⁻
whose deleted clauses of `F` each contain a variable of a set `X` (any set of variables, not
necessarily far apart; all clauses of those variables may be deleted, at any time, any number
of times, together with any derived clauses) makes `s` additions with
`2^b ≤ 2 · eliminationBlowup 24 (19·|X|) s`. -/
def LowerBoundXorReleasedRAT (F : CNF n) (b : ℕ) : Prop :=
  ∀ R, (R = Rule.BC ∨ R = Rule.RAT) → ∀ E, DRefutes R F E → ∀ X : Finset (Fin n),
    (∀ C ∈ deletedInput F E, ∃ x ∈ X, x ∈ clauseVars C) →
      2 ^ b ≤ 2 * eliminationBlowup 24 (19 * X.card) (additions E)

/-- **Lower bound with boundedly many deleted input clauses, for DBC⁻ and DRAT⁻.** Every refutation
in DBC⁻ or DRAT⁻ that deletes `d` distinct clauses of `F` (at any time, any number of times,
together with any derived clauses) makes `s` additions with `2^b ≤ 2 · eliminationBlowup 24 (19·d)
s`. -/
def LowerBoundXorBoundedDeletionRAT (F : CNF n) (b : ℕ) : Prop :=
  ∀ R, (R = Rule.BC ∨ R = Rule.RAT) → ∀ E, DRefutes R F E →
    2 ^ b ≤ 2 * eliminationBlowup 24 (19 * (deletedInput F E).card) (additions E)


/-! ### Evacuating a variable, and hosted extended resolution (supporting, not in the paper) -/

/-- The clauses of `Γ` containing the literal `l`. -/
def clausesWith (Γ : CNF n) (l : Lit n) : CNF n := Γ.filter fun C => l ∈ C

/-- The clauses of `Γ` containing the variable `x`. -/
def clausesOf (Γ : CNF n) (x : Fin n) : CNF n := Γ.filter fun C => x ∈ clauseVars C

open Classical in
/-- The non-tautological resolvents on `x` of a clause of `P` and a clause of `N`. -/
noncomputable def resolventsOn (P N : CNF n) (x : Fin n) : CNF n :=
  ((P ×ˢ N).image fun q => q.1.erase (x, true) ∪ q.2.erase (x, false)).filter fun C => ¬ Taut C

/-- **A hosted extended resolution run** over `N ≥ n` names (bases `< n`; the base `y` is
`Fin.castLE h y`), with
a host `host z : Fin n` for each extension name `z`, from `Γ₀`, with `s` events, reaching `Γ`
with live extension names `L`. A host `x` is *live* when it hosts a live name.
* `line`: the textbook resolvent `A = B₀ ∖ p ∪ B₁ ∖ p̄` of two present clauses, not a
  tautology, mentioning no live host;
* `ext`: the textbook extension `z ↔ a ∧ c` (`z ≥ n` new: in no clause, not live; `a`, `c` not
  on `z`, `a ≠ c̄`), with: the host `x` of `z` hosts no live name; `a`, `c` are each a base
  name other than `x` and the live hosts, or a live extension name; and **independence**: no
  present clause contains `x` together with a live extension name or a live host;
* `retire`: a live `z` is dropped with all clauses mentioning it;
* `del`: a present clause mentioning no live host is deleted. -/
inductive HostedRun {N : ℕ} (h : n ≤ N) (host : Fin N → Fin n) (Γ₀ : CNF N) :
    CNF N → Finset (Fin N) → ℕ → Prop where
  | start : HostedRun h host Γ₀ Γ₀ ∅ 0
  | line {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} {B₀ B₁ : Clause N} {p : Lit N} :
      HostedRun h host Γ₀ Γ L s → B₀ ∈ Γ → B₁ ∈ Γ → p ∈ B₀ → p.neg ∈ B₁ →
      ¬ Taut (B₀.erase p ∪ B₁.erase p.neg) →
      (∀ z ∈ L, Fin.castLE h (host z) ∉ clauseVars (B₀.erase p ∪ B₁.erase p.neg)) →
      HostedRun h host Γ₀ (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L (s + 1)
  | ext {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) (a c : Lit N) :
      HostedRun h host Γ₀ Γ L s → n ≤ z.val → z ∉ L → (∀ C ∈ Γ, z ∉ clauseVars C) →
      a.1 ≠ z → c.1 ≠ z → a ≠ c.neg → (∀ z' ∈ L, host z' ≠ host z) →
      ((a.1.val < n ∧ a.1 ≠ Fin.castLE h (host z) ∧ ∀ z' ∈ L, a.1 ≠ Fin.castLE h (host z')) ∨
        a.1 ∈ L) →
      ((c.1.val < n ∧ c.1 ≠ Fin.castLE h (host z) ∧ ∀ z' ∈ L, c.1 ≠ Fin.castLE h (host z')) ∨
        c.1 ∈ L) →
      (∀ C ∈ Γ, Fin.castLE h (host z) ∈ clauseVars C → ∀ v ∈ clauseVars C,
        v ∉ L ∧ ∀ z' ∈ L, v ≠ Fin.castLE h (host z')) →
      HostedRun h host Γ₀
        (Γ ∪ {{(z, false), a}, {(z, false), c}, {(z, true), a.neg, c.neg}}) (insert z L) (s + 1)
  | retire {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) :
      HostedRun h host Γ₀ Γ L s → z ∈ L →
      HostedRun h host Γ₀ (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) (s + 1)
  | del {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (C : Clause N) :
      HostedRun h host Γ₀ Γ L s → C ∈ Γ → (∀ z ∈ L, Fin.castLE h (host z) ∉ clauseVars C) →
      HostedRun h host Γ₀ (Γ.erase C) L (s + 1)


/-! ### Narrow witnesses on 3-XOR systems (supporting forms of Theorem 5) -/

/-- The three variables of equation `u`. -/
def Xor3.eqVars {m : ℕ} (X : Xor3 n m) (u : Fin m) : Finset (Fin n) := {X.i u, X.j u, X.k u}

/-- **`Y` is `r`-kernel-closed**: every set `K ⊄ Y` of at most `r` variables meets some
equation avoiding `Y` an odd number of times. (Flipping `K` then violates an equation none of
whose clauses meets `Y`.) For `r = 1` this says that `Y` contains every variable all of whose
equations meet `Y`. -/
def Xor3.KernelClosed {m : ℕ} (X : Xor3 n m) (Y : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ K : Finset (Fin n), K.card ≤ r → ¬ K ⊆ Y →
    ∃ u, Odd (X.eqVars u ∩ K).card ∧ Disjoint (X.eqVars u) Y

/-- **A step with a narrow witness**: `Γ ⊢₁ C`, or `C` is PR with respect to `Γ` (Buss and Thapen,
Definition 1.12)
with a partial assignment `τ` whose domain has at most `r` variables. SPR steps adding a clause
of width `≤ r` are of this kind. -/
def NarrowStep (r : ℕ) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, IsAssignment τ ∧ (dom τ).card ≤ r ∧ Witness Γ C τ

/-- A refutation with deletion (as `DRefutesFrom`) all of whose additions are narrow steps. -/
def NarrowDRefutesFrom (r : ℕ) (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ NarrowStep r Γ C ∧
      NarrowDRefutesFrom r F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ NarrowDRefutesFrom r F (Γ.erase C) E

/-- **A DPR⁻ refutation with witnesses of domain `≤ r`** (DSPR⁻ with SPR clauses of width
`≤ r` is a special case). Size `E.length`. -/
def NarrowDRefutes (r : ℕ) (F : CNF n) (E : List (DStep n)) : Prop := NarrowDRefutesFrom r F F E

/-- **The lower bound with narrow witnesses and released variables, for a 3-XOR system** at exponent
`b`: for every
`r ≤ n / 2¹⁹⁷`, every refutation with witnesses of domain `≤ r`, and every `r`-kernel-closed set
`Y` containing a variable of each deleted clause of the system (deleted at any time, any number
of times), `2^b ≤ 2 · eliminationBlowup 24 |Y| s`, `s` the number of additions. -/
def LowerBoundXorNarrowReleased {m : ℕ} (X : Xor3 n m) (b : ℕ) : Prop :=
  ∀ r, r ≤ n / 2 ^ 197 → ∀ E, NarrowDRefutes r X.cnf E → ∀ Y : Finset (Fin n),
    X.KernelClosed Y r → (∀ C ∈ deletedInput X.cnf E, ∃ x ∈ Y, x ∈ clauseVars C) →
      2 ^ b ≤ 2 * eliminationBlowup 24 Y.card (additions E)


/-! ### Resolution over polynomials of degree `r` (supporting, not in the paper) -/

/-- **A line of `Res(PC_r)`**: a finite set of polynomials `h`, read as `⋁ (h = 0)`. -/
abbrev ResPCLine (n : ℕ) := Finset ((Fin n → Bool) → ZMod 2)

/-- The equation of a literal: `0` exactly where the literal is true. -/
def litEqn (l : Lit n) : (Fin n → Bool) → ZMod 2 := fun v => if v l.1 = l.2 then 0 else 1

/-- **One step of `Res(PC_r)` over `𝔽₂`**, Pang's syntactic rules, conclusions may be weakened:
the axiom `(x = 0) ∨ (x − 1 = 0)`; the axiom `0 = 0`; a clause of `F` (each literal as its
equation); weakening, contraction and deletion of the false equation `1 = 0` from an earlier
line; linear combination `A ∨ (f = 0), B ∨ (g = 0) ⊢ A ∨ B ∨ (αf + βg = 0)`; multiplication
`A ∨ (f = 0) ⊢ A ∨ (f g = 0)`. -/
def ResPCStep (F : CNF n) (earlier : List (ResPCLine n)) (H : ResPCLine n) : Prop :=
  (∃ x : Fin n, litEqn (x, false) ∈ H ∧ litEqn (x, true) ∈ H) ∨
  (0 : (Fin n → Bool) → ZMod 2) ∈ H ∨
  (∃ C ∈ F, C.image litEqn ⊆ H) ∨
  (∃ H₀ ∈ earlier, ∀ h ∈ H₀, h = 1 ∨ h ∈ H) ∨
  (∃ H₀ ∈ earlier, ∃ H₁ ∈ earlier, ∃ f ∈ H₀, ∃ g ∈ H₁, ∃ α β : ZMod 2,
    insert (α • f + β • g) (H₀.erase f ∪ H₁.erase g) ⊆ H) ∨
  (∃ H₀ ∈ earlier, ∃ f ∈ H₀, ∃ g : (Fin n → Bool) → ZMod 2, insert (f * g) (H₀.erase f) ⊆ H)

/-- **A `Res(PC_r)` derivation**, newest line first; every polynomial has degree `≤ r`. -/
inductive ResPCDerivation (r : ℕ) (F : CNF n) : List (ResPCLine n) → Prop where
  | nil : ResPCDerivation r F []
  | cons {H : ResPCLine n} {L : List (ResPCLine n)} : (∀ h ∈ H, F2DegreeLE r h) →
      ResPCStep F L H → ResPCDerivation r F L → ResPCDerivation r F (H :: L)

/-- **A `Res(PC_r)` refutation**: a derivation containing the empty line. Size = lines. -/
def ResPCRefutes (r : ℕ) (F : CNF n) (L : List (ResPCLine n)) : Prop :=
  ResPCDerivation r F L ∧ ∅ ∈ L

/-- **Lower bound for `Res(PC_r)`**: every refutation with `L` lines, `1 ≤ r`, `8 r ≤ D`, has
`exp (⌊D/4r⌋ / (2 · boundedERBase P ^ r)) ≤ 2 L`. -/
def LowerBoundResPC (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  ∀ (r : ℕ) (L : List (ResPCLine (N * 3))), 1 ≤ r → 8 * r ≤ boundedERDegree P N →
    ResPCRefutes r F L →
    Real.exp (((boundedERDegree P N / (4 * r) : ℕ) : ℝ) / (2 * ((boundedERBase P : ℕ) : ℝ) ^ r)) ≤
      2 * (L.length : ℝ)

/-! ### Extended resolution with low-degree proxies -/

/-- **The low-degree ideal of `F`**: combinations of `m · [C falsified]`, `C ∈ F`, `m` a
conjunction of at most `c` literals. Its elements vanish on every assignment that satisfies
`F`. -/
def LowIdeal (F : CNF n) (c : ℕ) : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2)
    {x | ∃ C ∈ F, ∃ s : Finset (Lit n), s.card ≤ c ∧ x = litIndicator s * clauseIndicator C}

/-- The violation, by an assignment of functions `Ψ` to the names, of the definition
`z ↔ a ∧ b`: `1` where `Ψ_z ≠ Ψ_a ∧ Ψ_b`. -/
def extViol {N : ℕ} (Ψ : (Fin n → Bool) → Fin N → Bool) (z : Fin N) (a b : Lit N) :
    (Fin n → Bool) → ZMod 2 :=
  fun v => if Ψ v z = ((Ψ v a.1 == a.2) && (Ψ v b.1 == b.2)) then 0 else 1

/-- **Proxy class.** A textbook ER run `E` of `F` (placed in `N ≥ n` names) admits a *proxy* of
degree `d` modulo degree `c`: functions `Ψ_x` of the `n` inputs, `Ψ_x = x` on inputs, each of
`𝔽₂`-degree `≤ d`, satisfying every definition `z ↔ a ∧ b` of `E` up to an element of
`LowIdeal F c`. -/
def ERProxy {N : ℕ} (d c : ℕ) (h : n ≤ N) (F : CNF n) (E : List (ERStep N)) : Prop :=
  ∃ Ψ : (Fin n → Bool) → Fin N → Bool, (∀ v j, Ψ v (Fin.castLE h j) = v j) ∧
    (∀ i, F2DegreeLE d fun v => if Ψ v i then 1 else 0) ∧
    ∀ z a b, ERStep.ext z a b ∈ E → extViol Ψ z a b ∈ LowIdeal F c

/-- **Degree class** (textbook extended resolution, Proposition 11(b)): the definitions have an
*exact* solution of
degree `≤ d` (for textbook ER this is the degree of the extension variables themselves). -/
def ERDegExact {N : ℕ} (d : ℕ) (h : n ≤ N) (E : List (ERStep N)) : Prop :=
  ∃ Ψ : (Fin n → Bool) → Fin N → Bool, (∀ v j, Ψ v (Fin.castLE h j) = v j) ∧
    (∀ i, F2DegreeLE d fun v => if Ψ v i then 1 else 0) ∧
    ∀ z a b, ERStep.ext z a b ∈ E → extViol Ψ z a b = 0

/-- **Lower bound for extended resolution with proxies**: for every number `t` of spare names, `1 ≤
d`, `8 d ≤ D`,
`4 (c + 3d) ≤ D` (`c` may be linear in `n`), every textbook ER refutation `E` of `F` over
`3N + t` names in the proxy class has `exp (⌊D/4d⌋ / (2 · boundedERBase P ^ d)) ≤ 2|F| + erSize E`.
-/
def LowerBoundERProxy (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  ∀ (t d c : ℕ) (E : List (ERStep (N * 3 + t))), 1 ≤ d → 8 * d ≤ boundedERDegree P N →
    4 * (c + 3 * d) ≤ boundedERDegree P N → ERRefutes (embed (Nat.le_add_right (N * 3) t) F) E →
    ERProxy d c (Nat.le_add_right (N * 3) t) F E →
    Real.exp (((boundedERDegree P N / (4 * d) : ℕ) : ℝ) / (2 * ((boundedERBase P : ℕ) : ℝ) ^ d)) ≤
      ((2 * F.card + erSize E : ℕ) : ℝ)


/-! ### Released variables read as registers (supporting, not in the paper) -/

/-- **Lower bound with released variables read as registers.** Every refutation in DBC⁻, DRAT⁻,
DSPR⁻
or DPR⁻ whose deleted clauses of `F` each contain a variable of `X` or belong to `Es` (the
clusters pairwise far apart, `2P·|X| + |Es| + 4 ≤ W`), and whose added clauses read the
released variables *register by register* — each set `clauseVars C ∩ X` of an added clause has
at most `k` elements, and any two of these sets are equal or disjoint — makes at least `2^b`
additions. The registers are the sets `clauseVars C ∩ X`; an added clause reads no released
variable or all of one register. For `k = 1` the second condition is automatic and this is
`LowerBoundFreedOneAtATime`. -/
def LowerBoundReleasedRegisters (F : CNF n) (P k b W : ℕ) : Prop :=
  ∀ R E, R ≠ Rule.SR → DRefutes R F E → ∀ (X : Finset (Fin n)) (Es : Finset (Clause n)),
    2 * P * X.card + Es.card + 4 ≤ W → ClustersFarApart F X Es →
    (∀ C ∈ deletedInput F E, (∃ x ∈ X, x ∈ clauseVars C) ∨ C ∈ Es) →
    (∀ C, DStep.add C ∈ E → (clauseVars C ∩ X).card ≤ k) →
    (∀ C C', DStep.add C ∈ E → DStep.add C' ∈ E →
      clauseVars C ∩ X = clauseVars C' ∩ X ∨ Disjoint (clauseVars C ∩ X) (clauseVars C' ∩ X)) →
    2 ^ b ≤ additions E

/-- **The constant `c_reg(P, k)`**: `cnfFreedConstant` with the factor `K` multiplied by
`2^{k+1}`. The exponent of the register lower bound is `⌊3N / c_reg(P, k)⌋ − 1`; since `A` grows
like
`log₂ K`, `c_reg(P, k) = Θ_P(4^k)`. -/
def cnfRegisterConstant (P k : ℕ) : ℕ :=
  let M := 1 + 3 * (2 * P)
  let D := (4 * P + 1) * (3 * (2 * P) + 3)
  let S := 6 * (2 * P) + 4
  let Y := 2 * P * 2 ^ (11 * S) + 8 + 2 * (2 * (M ^ 4 * 2 ^ M)) ^ (4 * D)
  let W := (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * D)) * 4
  let γ := 21 * ((2 * P / 3 - 1018) / 176) + 5 * ((2 * P / 3 - 1018) % 176 / 42) - 1
  let J := 128 * γ + 8
  let X := M ^ J
  let Z := M ^ (2 * (4 * D) + 2) * (1 + M * D)
  let L := 64 * J * (2 * P) * Z * X
  let C₀ := 56 * J * (2 * P) * (8 * X * W * L ^ (8 * (2 * P) * J)) * Z + 8 * J * (2 * P) * X
  let K := 2 ^ (k + 1) * (4 * (C₀ * (M + 1) * (2 * P) + X))
  let A := 8 * D * (5 * M + 1) + 6 * S + (Nat.log 2 (16 * (W * K) * Y) + 1)
  W * K * (4 * 2 ^ A)


/-! ### Narrow witnesses and deleted input clauses on 3-XOR systems (Theorem 5, supporting form) -/

/-- **The lower bounds with narrow witnesses and deleted input clauses, for a 3-XOR system** at
exponent `b`: for every
`r ≤ n / 2¹⁹⁷` and every refutation with witnesses of domain `≤ r`,
(1) if every deleted clause of the system (at any time, any number of times) contains a
variable of a set `Z` of at most `n / 2¹⁹⁷` variables, then `2^b ≤ 2 · eliminationBlowup 24 (3|Z|)
s`;
(2) if `d ≤ n / 2¹⁹⁷` distinct clauses of the system are deleted, `2^b ≤ 2 · eliminationBlowup 24
(3d) s`.
Here `s` is the number of additions. -/
def LowerBoundXorNarrowDeletion {m : ℕ} (X : Xor3 n m) (b : ℕ) : Prop :=
  ∀ r, r ≤ n / 2 ^ 197 → ∀ E, NarrowDRefutes r X.cnf E →
    (∀ Z : Finset (Fin n), Z.card ≤ n / 2 ^ 197 →
      (∀ C ∈ deletedInput X.cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
        2 ^ b ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
    ((deletedInput X.cnf E).card ≤ n / 2 ^ 197 →
      2 ^ b ≤ 2 * eliminationBlowup 24 (3 * (deletedInput X.cnf E).card) (additions E))


/-! ### Hosted extended resolution with rehosting, and room (supporting, not in the paper) -/

/-- **A clear base.** With live names `L` and host map `host`, the base `y` hosts no live
name, and no clause of `Γ` contains `y` together with a live name or the host of a live name. -/
def ClearBase {B N : ℕ} (h : B ≤ N) (host : Fin N → Fin B) (Γ : CNF N) (L : Finset (Fin N))
    (y : Fin B) : Prop :=
  (∀ z ∈ L, host z ≠ y) ∧ ∀ C ∈ Γ, Fin.castLE h y ∈ clauseVars C →
    ∀ v ∈ clauseVars C, v ∉ L ∧ ∀ z ∈ L, v ≠ Fin.castLE h (host z)

/-- **A usable argument** of an extension hosted on `x`: a base other than `x` and the hosts
of live names, or a live name. -/
def UsableArg {B N : ℕ} (h : B ≤ N) (host : Fin N → Fin B) (L : Finset (Fin N)) (x : Fin B)
    (v : Fin N) : Prop :=
  (v.val < B ∧ v ≠ Fin.castLE h x ∧ ∀ z ∈ L, v ≠ Fin.castLE h (host z)) ∨ v ∈ L

/-- **Hosted extended resolution.** `Hosted h Γ₀ Γ L host s`: from `Γ₀`, `s` events reach the clause
set `Γ`,
with live extension names `L` and host map `host` (only its values on `L` matter).
* `line`: add the resolvent `A = B₀∖p ∪ B₁∖p̄` of two present clauses, `A` not a tautology;
  `A` mentions no host of a live name.
* `ext z a c x`: the textbook extension `z ↔ a ∧ c` (`z ≥ B` occurs in no clause and is not
  live; `a`, `c` not on `z`; `a ≠ c̄`), hosted on a clear base `x`, with usable arguments.
  `z` becomes live with host `x`.
* `rehost z y`: a live `z` moves to a clear base `y`. No clause changes.
* `retire z`: a live `z` stops being live; every clause mentioning `z` is deleted.
* `del C`: a present clause that mentions no host of a live name is deleted. -/
inductive Hosted {B N : ℕ} (h : B ≤ N) (Γ₀ : CNF N) :
    CNF N → Finset (Fin N) → (Fin N → Fin B) → ℕ → Prop where
  | start (host : Fin N → Fin B) : Hosted h Γ₀ Γ₀ ∅ host 0
  | line {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin B} {s : ℕ} {B₀ B₁ : Clause N}
      {p : Lit N} : Hosted h Γ₀ Γ L host s → B₀ ∈ Γ → B₁ ∈ Γ → p ∈ B₀ → p.neg ∈ B₁ →
      ¬ Taut (B₀.erase p ∪ B₁.erase p.neg) →
      (∀ z ∈ L, Fin.castLE h (host z) ∉ clauseVars (B₀.erase p ∪ B₁.erase p.neg)) →
      Hosted h Γ₀ (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L host (s + 1)
  | ext {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin B} {s : ℕ} (z : Fin N)
      (a c : Lit N) (x : Fin B) : Hosted h Γ₀ Γ L host s → B ≤ z.val → z ∉ L →
      (∀ C ∈ Γ, z ∉ clauseVars C) → a.1 ≠ z → c.1 ≠ z → a ≠ c.neg → ClearBase h host Γ L x →
      UsableArg h host L x a.1 → UsableArg h host L x c.1 →
      Hosted h Γ₀ (Γ ∪ {{(z, false), a}, {(z, false), c}, {(z, true), a.neg, c.neg}})
        (insert z L) (Function.update host z x) (s + 1)
  | rehost {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin B} {s : ℕ} (z : Fin N)
      (y : Fin B) : Hosted h Γ₀ Γ L host s → z ∈ L → ClearBase h host Γ L y →
      Hosted h Γ₀ Γ L (Function.update host z y) (s + 1)
  | retire {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin B} {s : ℕ} (z : Fin N) :
      Hosted h Γ₀ Γ L host s → z ∈ L →
      Hosted h Γ₀ (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) host (s + 1)
  | del {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin B} {s : ℕ} (C : Clause N) :
      Hosted h Γ₀ Γ L host s → C ∈ Γ → (∀ z ∈ L, Fin.castLE h (host z) ∉ clauseVars C) →
      Hosted h Γ₀ (Γ.erase C) L host (s + 1)

/-- The base `y` occurs in no clause of `Γ` together with an extension name (a name `≥ n`). -/
def FreeOfExt {N : ℕ} (h : n ≤ N) (Γ : CNF N) (y : Fin n) : Prop :=
  ∀ C ∈ Γ, Fin.castLE h y ∈ clauseVars C → ∀ v ∈ clauseVars C, v.val < n

instance {N : ℕ} (h : n ≤ N) (Γ : CNF N) : DecidablePred (FreeOfExt h Γ) := fun y => by
  unfold FreeOfExt; infer_instance

/-- **Room for `U`.** For some `d` such that every base free of extension names shares a
clause of `Γ` with at most `d` bases (itself included), the bases free of extension names and
outside `U` number more than `(d + 1)·|L|`. -/
def RoomFor {N : ℕ} (h : n ≤ N) (Γ : CNF N) (L : Finset (Fin N)) (U : Finset (Fin n)) : Prop :=
  ∃ d, (∀ x, FreeOfExt h Γ x → (univ.filter fun y => ∃ C ∈ Γ, Fin.castLE h x ∈ clauseVars C ∧
      Fin.castLE h y ∈ clauseVars C).card ≤ d) ∧
    (d + 1) * L.card < (univ.filter (FreeOfExt h Γ) \ U).card

/-- **Extended resolution with room**: an extended resolution refutation with deletions and
retirements (no hosts given),
in which before every line, extension and deletion there is room for the bases that the event
mentions (the new line; the two arguments; the deleted clause). Extension arguments are bases
or live names. -/
inductive RoomyER {N : ℕ} (h : n ≤ N) (Γ₀ : CNF N) : CNF N → Finset (Fin N) → ℕ → Prop where
  | start : RoomyER h Γ₀ Γ₀ ∅ 0
  | line {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} {B₀ B₁ : Clause N} {p : Lit N} :
      RoomyER h Γ₀ Γ L s → B₀ ∈ Γ → B₁ ∈ Γ → p ∈ B₀ → p.neg ∈ B₁ →
      ¬ Taut (B₀.erase p ∪ B₁.erase p.neg) →
      RoomFor h Γ L
        (univ.filter fun y => Fin.castLE h y ∈ clauseVars (B₀.erase p ∪ B₁.erase p.neg)) →
      RoomyER h Γ₀ (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L (s + 1)
  | ext {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) (a c : Lit N) :
      RoomyER h Γ₀ Γ L s → n ≤ z.val → z ∉ L → (∀ C ∈ Γ, z ∉ clauseVars C) →
      a.1 ≠ z → c.1 ≠ z → a ≠ c.neg → (a.1.val < n ∨ a.1 ∈ L) → (c.1.val < n ∨ c.1 ∈ L) →
      RoomFor h Γ L (univ.filter fun y => Fin.castLE h y = a.1 ∨ Fin.castLE h y = c.1) →
      RoomyER h Γ₀ (Γ ∪ {{(z, false), a}, {(z, false), c}, {(z, true), a.neg, c.neg}})
        (insert z L) (s + 1)
  | retire {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) :
      RoomyER h Γ₀ Γ L s → z ∈ L →
      RoomyER h Γ₀ (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) (s + 1)
  | del {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (C : Clause N) :
      RoomyER h Γ₀ Γ L s → C ∈ Γ →
      RoomFor h Γ L (univ.filter fun y => Fin.castLE h y ∈ clauseVars C) →
      RoomyER h Γ₀ (Γ.erase C) L (s + 1)

/-! ### Witnesses that are partial assignments or have a small domain (Theorem 5) -/

/-- **A mixed step**: `Γ ⊢₁ C`, or `C` is SR with respect to `Γ` with a substitution `τ` that is
a partial assignment (any domain) or has at most `e` variables of `dom τ` outside the
variables of `C`. Every SPR and PR step is one. -/
def MixedStep (e : ℕ) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, (IsAssignment τ ∨ (dom τ \ clauseVars C).card ≤ e) ∧ Witness Γ C τ

/-- A refutation with deletion (as `DRefutesFrom`) all of whose additions are `MixedStep e`. -/
def MixedDRefutesFrom (e : ℕ) (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ MixedStep e Γ C ∧
      MixedDRefutesFrom e F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ MixedDRefutesFrom e F (Γ.erase C) E

/-- **A DSR⁻ refutation each of whose witnesses is a partial assignment or moves at most `e`
variables outside its clause.** Size `E.length`. -/
def MixedDRefutes (e : ℕ) (F : CNF n) (E : List (DStep n)) : Prop := MixedDRefutesFrom e F F E

/-- `F ∖ star(Y)`: the clauses of `F` with no variable in `Y`. -/
def starFree (F : CNF n) (Y : Finset (Fin n)) : CNF n :=
  F.filter fun C => Disjoint (clauseVars C) Y

/-- **Robust unsatisfiability at depth `d`**: for every set `Y` of variables met by at most `d`
equations, the clauses of the system that avoid `Y` (`F ∖ star(Y)`) are unsatisfiable. -/
def RobustUnsat {m : ℕ} (X : Xor3 n m) (d : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), (univ.filter fun u => ¬ Disjoint (X.eqVars u) Y).card ≤ d →
    Unsat (starFree X.cnf Y)

open Classical in
/-- **Lower bound for DSPR⁻ with deleted input clauses on a 3-XOR system**, at exponent `b`
(SPR clauses of any width): for every DSPR⁻ refutation `E`, with `s = additions E`, (1) if every
deleted clause of the system contains a variable of a set `Z` of at most `n / 2¹⁹⁷` variables,
then `2^b ≤ 2 · eliminationBlowup 24 (3|Z|) s`; (2) if `d ≤ n / 2¹⁹⁷` distinct clauses of the
system are deleted, then `2^b ≤ 2 · eliminationBlowup 24 (3d) s`. -/
def LowerBoundXorSPRDeletion {m : ℕ} (X : Xor3 n m) (b : ℕ) : Prop :=
  ∀ E, DRefutes .SPR X.cnf E →
    (∀ Z : Finset (Fin n), Z.card ≤ n / 2 ^ 197 →
      (∀ C ∈ deletedInput X.cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
        2 ^ b ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
    ((deletedInput X.cnf E).card ≤ n / 2 ^ 197 →
      2 ^ b ≤ 2 * eliminationBlowup 24 (3 * (deletedInput X.cnf E).card) (additions E))

open Classical in
/-- **Lower bound for mixed witnesses with deleted input clauses on a 3-XOR system**, at
exponent `b`: as `LowerBoundXorSPRDeletion`, for every `e ≤ n / 2¹⁹⁷` and every refutation with
`MixedDRefutes e`. -/
def LowerBoundXorMixedDeletion {m : ℕ} (X : Xor3 n m) (b : ℕ) : Prop :=
  ∀ e, e ≤ n / 2 ^ 197 → ∀ E, MixedDRefutes e X.cnf E →
    (∀ Z : Finset (Fin n), Z.card ≤ n / 2 ^ 197 →
      (∀ C ∈ deletedInput X.cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
        2 ^ b ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
    ((deletedInput X.cnf E).card ≤ n / 2 ^ 197 →
      2 ^ b ≤ 2 * eliminationBlowup 24 (3 * (deletedInput X.cnf E).card) (additions E))

/-- The variables a substitution reads: those `x` with `τ y = ±x` for some `y`. -/
def readVars (τ : Subst n) : Finset (Fin n) := univ.filter fun x => ∃ y b, τ y = .inr (x, b)

/-- **A step with one of three witness kinds**: `Γ ⊢₁ C`, or `C` is SR with respect to `Γ` with
a substitution `τ` that is a partial assignment (any domain), or moves at most `e` variables
outside the variables of `C`, or reads at most `d` variables (any number of variables may be
moved, renamed, identified or fixed, as long as the image lies on at most `d` variables). -/
def MixedReadsStep (e d : ℕ) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, (IsAssignment τ ∨ (dom τ \ clauseVars C).card ≤ e ∨ (readVars τ).card ≤ d) ∧
    Witness Γ C τ

/-- A refutation with deletion (as `DRefutesFrom`) all of whose additions are
`MixedReadsStep e d`; a refutation of `F` is one from `Γ = F`. -/
def MixedReadsDRefutesFrom (e d : ℕ) (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ MixedReadsStep e d Γ C ∧
      MixedReadsDRefutesFrom e d F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ MixedReadsDRefutesFrom e d F (Γ.erase C) E

open Classical in
/-- **Lower bound for three witness kinds with deleted input clauses on a 3-XOR system**, at
exponent `b`: as `LowerBoundXorSPRDeletion`, for every `e ≤ n / 2¹⁹⁷`, every `d ≤ n / 2³⁰` and
every refutation of `X.cnf` with `MixedReadsDRefutesFrom e d`. -/
def LowerBoundXorMixedReadsDeletion {m : ℕ} (X : Xor3 n m) (b : ℕ) : Prop :=
  ∀ e d, e ≤ n / 2 ^ 197 → d ≤ n / 2 ^ 30 → ∀ E, MixedReadsDRefutesFrom e d X.cnf X.cnf E →
    (∀ Z : Finset (Fin n), Z.card ≤ n / 2 ^ 197 →
      (∀ C ∈ deletedInput X.cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
        2 ^ b ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
    ((deletedInput X.cnf E).card ≤ n / 2 ^ 197 →
      2 ^ b ≤ 2 * eliminationBlowup 24 (3 * (deletedInput X.cnf E).card) (additions E))

/-! ### DRAT⁻ with weighted RAT steps (Proposition 14) -/

/-- **DRAT⁻ with weighted RAT steps.** Weights start at `0` on `U` and `1` elsewhere. A RUP
line, and a deletion of any present clause (input clauses included), change nothing. A RAT line
`C` on the pivot `p` needs `|C| ≤ w` and costs `∑_{l ∈ C} δ(var l)`, which must be `≤ d` and
becomes the weight of `var p`. -/
inductive WeightedDRAT (U : Finset (Fin n)) (w d : ℕ) (F : CNF n) :
    CNF n → (Fin n → ℕ) → ℕ → Prop where
  | start : WeightedDRAT U w d F F (fun x => if x ∈ U then 0 else 1) 0
  | rup {Γ : CNF n} {δ : Fin n → ℕ} {k : ℕ} {C : Clause n} :
      WeightedDRAT U w d F Γ δ k → ¬ Taut C → RUP Γ C →
        WeightedDRAT U w d F (insert C Γ) δ (k + 1)
  | rat {Γ : CNF n} {δ : Fin n → ℕ} {k : ℕ} {C : Clause n} (p : Lit n) :
      WeightedDRAT U w d F Γ δ k → ¬ Taut C → RATon Γ C p → C.card ≤ w →
        (∑ l ∈ C, δ l.1) ≤ d →
        WeightedDRAT U w d F (insert C Γ) (Function.update δ p.1 (∑ l ∈ C, δ l.1)) (k + 1)
  | del {Γ : CNF n} {δ : Fin n → ℕ} {k : ℕ} (C : Clause n) :
      WeightedDRAT U w d F Γ δ k → C ∈ Γ → WeightedDRAT U w d F (Γ.erase C) δ (k + 1)

/-- **Lower bound for weighted DRAT⁻.** For every set `U` with `2|U| ≤ D`, every width `w`
(RAT lines of any width) and every weight budget `d ≥ 1` with `8d ≤ D − |U|`, every weighted
DRAT⁻ refutation of `F` with `k` steps has
`exp (⌊(D − |U|)/4d⌋ / (2 · (2 · boundedERBase P)^d)) ≤ 2|F| + k · ((|F| + k) · (3N + 4))`. -/
def LowerBoundWeightedDRAT (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  ∀ (U : Finset (Fin (N * 3))) (w d : ℕ) (Γ : CNF (N * 3)) (δ : Fin (N * 3) → ℕ) (k : ℕ),
    1 ≤ d → 2 * U.card ≤ boundedERDegree P N → 8 * d ≤ boundedERDegree P N - U.card →
    (∅ : Clause (N * 3)) ∈ Γ → WeightedDRAT U w d F Γ δ k →
    Real.exp ((((boundedERDegree P N - U.card) / (4 * d) : ℕ) : ℝ) /
        (2 * ((2 * boundedERBase P : ℕ) : ℝ) ^ d)) ≤
      ((2 * F.card + k * ((F.card + k) * (N * 3 + 4)) : ℕ) : ℝ)

/-! ### Superpolynomial lower bounds on random regular 3-CNF (Section 8) -/

/-- Every DRAT⁻ refutation of `F` has more than `b` steps. -/
def DratLong (F : CNF n) (b : ℕ) : Prop :=
  ∀ E : List (DStep n), DRefutes .RAT F E → b < E.length

/-- Every extended resolution refutation of `F`, over any `M ≥ n` variables, has
`M + |F| + erSize E > b` (the size measure of `DratSimulatesER`). -/
def ERLong (F : CNF n) (b : ℕ) : Prop := ∀ (M : ℕ) (h : n ≤ M) (E : List (ERStep M)),
  ERRefutes (embed h F) E → b < M + F.card + erSize E

open Classical in
/-- **Superpolynomial on random regular 3-CNF**: for every polynomial `c (N + 1)^K` and every
`ε > 0`, for all large `N`, at least a `1 − ε` fraction of the simple regular formulas `F` on
`3N` variables satisfy `Long N F (c (N + 1)^K)`. -/
def RegularSuperpoly (P : ℕ) (Long : ∀ N : ℕ, CNF (N * 3) → ℕ → Prop) : Prop :=
  ∀ c K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧
        Long N F (c * (N + 1) ^ K)).card : ℝ)

end Redundancy
