import PaperDefinitions

/-!
# Extended resolution with names from a fixed set

Clause-level definitions used by the in-place results: the variables of a set of clauses and
extended resolution with deletion in which every defined variable is taken from a fixed set `X`.
Used for Theorem 7 and Corollary 8.
-/

namespace Redundancy.Clausal.Parity

open Finset Clausal

variable {n : ℕ}

/-- A total assignment. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-! ### Blocked / RAT lines over linear clauses

A **one-variable witness** moves the variable `x` only: `v ↦ v[x := g (v x)]`, with
`g : Bool → Bool` (`g` constant `b` is Buss and Thapen's RAT / BC witness "set the pivot literal
`(x, b)`
true"; `g = not` flips `x`; `g = id` does nothing). A linear clause `A` may be added with such a
witness when, for each of the following events, the event is empty or lies inside *one available
line* (an earlier line, or the falsifying set of a clause of `F`):
* `v ∈ Sol A` and the moved assignment is still in `Sol A`;
* `v ∈ Sol A` and the moved assignment falsifies a clause `C ∈ F` (one event per `C`);
* `v ∈ Sol A` and the moved assignment falsifies an earlier line `D` (one event per `D`).

This is Buss and Thapen's RAT condition (Definition 1.7: "for every clause `D` of the form `p̄ ∨ D′`
in `Γ`,
`C′ ∪ D′` is tautological or `Γ ⊢₁ p ∨ C′ ∨ D′`") with two changes forced by the linear setting:
the check is taken against every line of the refutation so far and every clause of `F` (there is
no deletion), and the RUP certificate `Γ ⊢₁ C ∪ D′` is replaced by containment in one available
line (one semantic weakening). Each check is an affine-subspace inclusion, decidable by Gaussian
elimination, so the system is a Cook–Reckhow proof system; the size of a refutation is its number
of lines, and the checks are not charged extra lines. -/

/-! ### RAT⁻ over resolution with one-clause hints (a fragment)

Clause lines only; the rules are: a weakening of an available clause (in particular an axiom),
Buss and Thapen's resolution rule (1.1) with weakening applied to two earlier lines, and a RAT
clause on a
pivot `p ∈ C` whose every resolvent `C ∪ D′` (`D` an earlier line or a clause of `F` containing
`p̄`) is a tautology or contains an earlier line or a clause of `F` ("one-clause hints" in place of
RUP). A blocked clause (Buss and Thapen Definition 1.6, checked against `F` and all earlier lines)
is the case
where every resolvent is a tautology. -/

/-! ## Part 2. DRAT⁻

### DRAT and DRAT⁻ (Buss and Thapen, Definitions 1.16–1.18)

Buss and Thapen [bt21.txt:394–396], Definition 1.17: "A DBC, DRAT, DSPR, DPR or DSR proof allows the
same rules
of inference (respectively) as Definition 1.16, plus the deletion inference rule:
`Γᵢ₊₁ = Γᵢ ∖ {C}` for some `C ∈ Γᵢ`." [bt21.txt:402–403]: "we allow any clause to be deleted, even
the initial clauses from Γ". Definition 1.18: DRAT⁻ is DRAT "in which only variables from Γ
appear".

`DRATDeriv V keep F Γ a e`: from `F`, after `a` additions and `e` deletions, the current set is
`Γ`. Added clauses are non-tautological, use only variables in `V`, and are RUP or RAT (on a
specified pivot) with respect to the current set. With `keep = true` no clause of `F` is ever
deleted (Buss and Thapen Theorems 5.3, 5.4 (arXiv v6: 32, 33): "a DRAT⁻ refutation … in which no
clause of BPHPₙ is ever
deleted"). DRAT⁻ is `V = vars F`; `V = univ` is DRAT over the `n` given variables. The theorems
below hold for every `V`. Buss and Thapen's size of a refutation is `a + e`. -/

/-- The variables occurring in `F`. -/
def vars (F : CNF n) : Finset (Fin n) := F.biUnion fun C => C.image Prod.fst

/-! ### Repair maps and their degree

A DRAT⁻ derivation is followed by its **repair map** `Φ` (an assignment-to-assignment map). It
starts as the identity; a RAT step adding `C` on the pivot `p = (x, b)` composes it with
`repairStep C p`: "if `C` is falsified, set `x := b`". (For every model `v` of `F`, `Φ v` is a
model of the current set: this is the soundness proof of RAT.) Since the coordinates of a variable
that occurs in no current clause are irrelevant, they may be redefined at any time (`reset`): this
is how a DRAT⁻ derivation reuses an eliminated variable as an extension variable, and allowing it
only enlarges the class.

The **degree** of a function `f : {0,1}ⁿ → K` is `≤ d` when `f` is a `K`-linear combination of
indicators of sub-cubes of codimension `≤ d` (products of `≤ d` literals). Over `𝔽₂`, degree
`≤ 1` means affine. `DRATRepair K d W V F Γ Φ t`: a DRAT derivation with `t` steps (additions and
deletions), clauses added of width `≤ W`, and a repair map whose every coordinate has degree
`≤ d` over `K` after every RAT step and every reset. Every DRAT derivation has such an annotation
with `d = W = n` (`DRATRepairComplete`), so `d` and `W` measure a derivation; they do not change
the proof system. -/

/-! ## The constants -/

/-! ## The statements

In every statement, "with high probability" reads: for every `ε > 0`, for all large enough `N`,
all but an `ε` fraction of the samples `ω` (uniform on `Sample P N`) satisfy the property; the
formula `layeredCNF ω` has `n = 3N` variables.

**The constants are crude.** All bounds are `2^{Ω(n)}` (or `Ω(n)`) for fixed `P`, but e.g.
`C_8 = 28 · 864^{33} ≈ 10^{98}`, so no instance of practical size is covered.

**Counting conventions.** Theorems A and D count added lines only (in D deletions are free);
Theorem C counts additions and deletions (Buss and Thapen's size); Theorem B counts nothing. Since
every
deletion removes a clause that is present, deletions number at most `|F|` plus the additions, so
the conventions differ by a factor `≤ 2` plus `|F|`. -/

/-! ## Placing the systems -/

/-! ## Part 3. The deletion frontier

All systems below are Buss–Thapen's DRAT (Definitions 1.16–1.18, as in `DRATDeriv`) with some
extra data or a side condition; none changes the rules of Buss and Thapen.

### Width -/

/-! ### Degree-`d` repair maps with narrow RAT clauses

`DRATRepairNarrow d w V F Γ Φ t`: as `DRATRepair (ZMod 2) d`, except that only the **RAT** clauses
are bounded, by `w` literals; RUP clauses have any width. -/

/-! ### Runs, cones

A DRAT derivation as a **list of steps** (`DStep`), applied in order from `F`. Along a run, each
variable `x` carries a **cone** `J x`, a set of variables: `J x = {x}` at the start; a RAT step
adding `C` on the pivot `(x, b)` replaces `J x` by `J x ∪ ⋃_{y ∈ vars C} J y`; after every step,
a variable occurring in no current clause gets the cone `{x}` again. The cone of `x` contains
every original variable that the canonical repair coordinate of `x` can read. -/

/-! ### Erasing clauses of the formula

`DRATErased ok V F Γ a D`: a DRAT derivation (arbitrary deletion) from `F` with `a` additions,
current set `Γ`, in which `D` records the clauses **of `F`** deleted so far; every RAT step must
satisfy the side condition `ok Γ D C p`. -/

/-! ### Extended resolution with a fixed set of names

`ERNames X F Γ k`: extended resolution with deletion from `F`, `k` steps, current set `Γ`.
Steps: add a resolvent (Buss and Thapen's rule (1.1)) or a weakening of present clauses; delete a
clause;
**define** a variable `z ∈ X` that occurs in no current clause as `z ↔ g(a, b)` (four clauses,
counted as four steps). Only names in `X` are defined, so at most `|X|` extension variables are
live at a time; a name is reusable once no clause mentions it. -/

/-- **Extended resolution with deletion and names in `X`.** -/
inductive ERNames (X : Finset (Fin n)) (F : CNF n) : CNF n → ℕ → Prop where
  | start : ERNames X F F 0
  | res {Γ : CNF n} {k : ℕ} {C : Clause n} : ERNames X F Γ k → ResStep Γ C →
      ERNames X F (insert C Γ) (k + 1)
  | del {Γ : CNF n} {k : ℕ} (C : Clause n) : ERNames X F Γ k → C ∈ Γ →
      ERNames X F (Γ.erase C) (k + 1)
  | define {Γ : CNF n} {k : ℕ} (z a b : Fin n) (g : Bool → Bool → Bool) : ERNames X F Γ k →
      z ∈ X → a ≠ z → b ≠ z → z ∉ vars Γ → ERNames X F (Γ ∪ defClauses z a b g) (k + 4)

end Redundancy.Clausal.Parity
