import PaperDefinitions
import Definitions.Frege

/-!
# The theorems

Each `def … : Prop` below is a statement; `Solution.lean` proves each of them, and `Challenge.lean`
lists them with the proofs left open. Statements labelled with a theorem number are those of the
paper; statements labelled **Supporting** are not stated in the paper (auxiliary lemmas, variants,
and formalisations of further results) and are not claimed there. The definitions are in
`Definitions/BussThapen.lean`, `Definitions/ExtendedResolution.lean` and
`Definitions/OtherSystems.lean`, and `Definitions/Frege.lean` for the last section (taken from
the literature), and in `PaperDefinitions.lean`
(introduced in the paper). These files and this one import only Mathlib and one another.
Theorem numbers are those of the paper.

Size is the number of lines of a refutation without deletion, and the number of steps, or of
added clauses where stated, of a refutation with deletion.

-/

namespace Redundancy

open Finset

variable {n : ℕ}

/-- A good sample of the random 3-XOR model at exponent `b`. Some choice of right-hand sides is
unsatisfiable; and for *every* choice of right-hand sides the system has at most `2n` equations
and, if it is unsatisfiable, every variable occurs in it and the four lower bounds of
`PaperDefinitions.lean` hold at `b`: without deletion, with deletion keeping the input subsumed,
the same with spare variables, and the bound on the pool of in-place extended resolution. -/
def GoodXorSample (N b : ℕ) (ω : XorSample N) : Prop :=
  (∃ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat) ∧
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), m ≤ 2 * (N * 3) ∧
    ((layeredXor ω rhs e).Unsat → (∀ x, Occurs (layeredXor ω rhs e).cnf x) ∧
      LowerBoundNoDeletion (layeredXor ω rhs e).cnf b ∧
          LowerBoundInputSubsumed (layeredXor ω rhs e).cnf b ∧
      LowerBoundSpareVariables (layeredXor ω rhs e).cnf b ∧
          PoolSizeLowerBound (layeredXor ω rhs e).cnf b)

open Classical in
/-- **Theorem 1 and Theorem 3(a) for random 3-XOR systems** (and Theorem 9 applied to them).
For every `ε > 0` and all large `M`, at least a `1 − ε` fraction of the samples on
`n = 3·2³⁰·M` variables is good at exponent `⌊n / d⌋`, `d` the constant `IsXorConstant`. In
particular, whatever the right-hand sides, if the system is unsatisfiable then every refutation
in BC⁻, RAT⁻, SPR⁻, PR⁻ or SR⁻ has at least `2^⌊n/d⌋ / 2` lines. -/
def Random3XorLowerBounds : Prop := ∀ d, IsXorConstant d → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => GoodXorSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / d) ω).card : ℝ)

open Classical in
/-- **Theorem 3(b) for random 3-XOR systems.** For every `ε > 0` and all large `M`, at least a
`1 − ε` fraction of the samples on `n = 3·2³⁰·M` variables has the following property: whatever
the right-hand sides, if the system is unsatisfiable then every refutation in DBC⁻, …, DSR⁻ that
deletes only clauses implied by unit propagation, with `a` additions, satisfies
`2^⌊n/d⌋ ≤ 2a(2(|F| + a) + 1)`. -/
def Random3XorImpliedDeletionLowerBounds : Prop := ∀ d, IsXorConstant d → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ M : ℕ in Filter.atTop, (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤
    ((univ.filter fun ω : XorSample (2 ^ 30 * M) =>
      ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat →
        LowerBoundImpliedDeletion (layeredXor ω rhs e).cnf (2 ^ 30 * M * 3 / d)).card : ℝ)

open Classical in
/-- **Proposition 11(a).** For every `ε > 0` and all large `M`, at least a `1 − ε` fraction of
the samples on `n = 3·2³⁰·M` variables has the following property: whatever the right-hand
sides, if the system is unsatisfiable then it has polynomial refutations in extended
resolution, in the sequent calculus with cut, and in tree-like Res(⊕) (`EasyXor`). By
Theorem 1 the same systems need `2^Ω(n)` lines in SR⁻ with high probability. -/
def Random3XorUpperBounds : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤
    ((univ.filter fun ω : XorSample (2 ^ 30 * M) =>
      ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat →
        EasyXor (layeredXor ω rhs e)).card : ℝ)

/-- **Proposition 10 (SR⁻ against PR⁻).** For `s ≥ 2²³²` there is a 3-XOR system on
`n = 2317·s¹⁰` variables in which every variable occurs, which is unsatisfiable, has an SR⁻
refutation of at most `2n` lines, and every refutation of which in BC⁻, RAT⁻, SPR⁻ or PR⁻ has at
least `2^(⌊s²/(2¹⁴⁹·1986)⌋ − 3)` lines. -/
def SRSeparatedFromPR : Prop := ∀ s : ℕ, 2 ^ 232 ≤ s → ∀ ℓ : ℕ, ℓ + 2 = 1986 * s ^ 10 →
  ∃ (lab : Fin (ℓ + 2) → Fin (331 * s ^ 10)) (rhs : Fin (ℓ + 2) → Bool),
    (∀ x, Occurs (walkXor lab rhs).cnf x) ∧ (walkXor lab rhs).Unsat ∧
    (∃ L, Refutes .SR (walkXor lab rhs).cnf L ∧ L.length ≤ 2 * (ℓ + 2 + 331 * s ^ 10)) ∧
    ∀ R, R ≠ Rule.SR → ∀ L, Refutes R (walkXor lab rhs).cnf L →
      2 ^ (s ^ 2 / (2 ^ 149 * 1986) - 3) ≤ L.length

/-- **Theorem 6, for DRAT⁻.** Every unsatisfiable 3-XOR system in which each variable occurs
has a refutation of at most `|F| + 2²³(m+1)²` steps in DRAT⁻, DSPR⁻, DPR⁻ and DSR⁻. -/
def Xor3PolynomialDRAT : Prop := ∀ (n m : ℕ) (X : Xor3 n m), X.Unsat → (∀ x, Occurs X.cnf x) →
  ∀ R, R ≠ Rule.BC → ∃ E, DRefutes R X.cnf E ∧ E.length ≤ X.cnf.card + 2 ^ 23 * (m + 1) ^ 2

/-- **Theorem 7(c).** A DRAT⁻ refutation of `F` with `k` steps gives a DBC⁻ refutation with at
most `k · bcCost n (|F| + k)` steps. -/
def DBCSimulatesDRAT : Prop := ∀ (n : ℕ) (F : CNF n) (E : List (DStep n)), (∀ C ∈ F, ¬ Taut C) →
  DRefutes .RAT F E → ∃ E', DRefutes .BC F E' ∧ E'.length ≤ E.length * bcCost n (F.card + E.length)

/-- **Theorem 6.** Every unsatisfiable 3-XOR system in which each variable occurs has a DBC⁻
refutation of polynomial size: at most `B · bcCost n (|F| + B)` steps, `B = |F| + 2²³(m+1)²`. -/
def Xor3PolynomialDBC : Prop := ∀ (n m : ℕ) (X : Xor3 n m), X.Unsat → (∀ x, Occurs X.cnf x) →
  ∃ E, DRefutes .BC X.cnf E ∧ E.length ≤ (X.cnf.card + 2 ^ 23 * (m + 1) ^ 2) *
    bcCost n (X.cnf.card + (X.cnf.card + 2 ^ 23 * (m + 1) ^ 2))

/-- A good formula at exponent `b`: every variable occurs, the formula is unsatisfiable and
refutable in each of the five systems, and the four lower bounds of `GoodXorSample` hold at `b`. -/
def GoodFormula (F : CNF n) (b : ℕ) : Prop :=
  (∀ x, Occurs F x) ∧ Unsat F ∧ (∀ R, ∃ L, Refutes R F L) ∧ LowerBoundNoDeletion F b ∧
  LowerBoundInputSubsumed F b ∧ LowerBoundSpareVariables F b ∧ PoolSizeLowerBound F b

open Classical in
/-- **Theorem 2 and Theorem 3(a) for random regular 3-CNF formulas** (and Theorem 9 applied to
them). For `P ≥ 4304` (clause density `2P/3 ≥ 2870`), every `ε > 0` and all large `N`: simple
`2P`-regular sign-balanced 3-CNF formulas on `n = 3N` variables exist, and at least a `1 − ε`
fraction of them is good at the exponent `⌊n / c(P)⌋ − 1`, `c(P) = cnfConstant P`. The
probability space is the finite set of these formulas with the uniform distribution. -/
def RandomRegular3CnfLowerBounds : Prop := ∀ P : ℕ, 4304 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) =>
        SimpleRegular P N F ∧ GoodFormula F (N * 3 / cnfConstant P - 1)).card : ℝ)

open Classical in
/-- **Theorem 3(b), (c) for random regular 3-CNF formulas.** For `P ≥ 4304`, every `dd` with
`2·dd + 5 ≤ P`, every `ε > 0` and all large `N`: simple regular formulas exist, and at least a
`1 − ε` fraction of them is unsatisfiable, satisfies the lower bound for refutations that delete
only clauses implied by unit propagation at exponent `⌊n / c(P)⌋ − 1`, and the lower bound for
refutations that delete at most `dd` clauses of the formula (and any derived clauses) at exponent
`⌊n / c₂(P)⌋ − 1`, `c₂(P) = cnfDeletionConstant P`. Since `dd ≤ (P − 5)/2`, this regime removes
no variable from the formula. -/
def RandomRegular3CnfDeletionLowerBounds : Prop := ∀ P : ℕ, 4304 ≤ P → ∀ dd : ℕ, 2 * dd + 5 ≤ P →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundImpliedDeletion F (N * 3 / cnfConstant P - 1) ∧
        LowerBoundBoundedInputDeletion F dd (N * 3 / cnfDeletionConstant P - 1)).card : ℝ)

open Classical in
/-- **Theorem 4 (released variables).** For `P ≥ 4304`, every `ε > 0` and all large `N`: simple
regular formulas exist, and at least a `1 − ε` fraction of them is unsatisfiable and satisfies,
with `W = ⌊n / cnfFreedWidth P⌋`: the lower bound `LowerBoundFreedClusters` at exponent
`⌊n / c₂(P)⌋ − 1` (all clauses of pairwise far-apart variables may be deleted; the bound loses
one squaring per released variable), and the lower bound `LowerBoundFreedOneAtATime` at
exponent `⌊n / cnfFreedConstant P⌋ − 1` (linearly many released variables, for DPR⁻
refutations in which every added clause contains at most one of them). -/
def RandomRegular3CnfFreedVariableLowerBounds : Prop := ∀ P : ℕ, 4304 ≤ P →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundFreedClusters F P (N * 3 / cnfDeletionConstant P - 1) (N * 3 / cnfFreedWidth P) ∧
        LowerBoundFreedOneAtATime F P (N * 3 / cnfFreedConstant P - 1)
          (N * 3 / cnfFreedWidth P)).card : ℝ)

open Classical in
/-- **Supporting (not in the paper): dag-like Res(⊕).** For `P ≥ 8`, every `ε > 0` and all large `N`:
simple regular formulas exist, and at least a `1 − ε` fraction of them is unsatisfiable and has
no dag-like Res(⊕) refutation with fewer than `exp(r_P · N) / 2` lines, `r_P = resLinRate P`. -/
def RandomRegular3CnfResLinLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ L, ResLinRefutes F L → Real.exp (resLinRate P * N) ≤ 2 * L.length).card : ℝ)

open Classical in
/-- **Supporting (not in the paper): RAT over Res(⊕).** There is a constant `c > 0` such that for `P ≥ 8`,
every `ε > 0` and all large `N`: simple regular formulas exist, and at least a `1 − ε` fraction
of them is unsatisfiable and every refutation in RAT over Res(⊕) has `L` lines with
`2^⌊D²/(c·n)⌋ ≤ 6·2^(6P+1)·L`, `D = ratResLinDegree P N` linear in `n = 3N`. -/
def RandomRegular3CnfRatResLinLowerBound : Prop := ∃ c : ℕ, 0 < c ∧ ∀ P : ℕ, 8 ≤ P →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ L, RatResLinRefutes F L → 2 ^ (ratResLinDegree P N ^ 2 / (c * (N * 3))) ≤
          6 * 2 ^ (1 + 3 * (2 * P)) * L.length).card : ℝ)

open Classical in
/-- **Supporting (not in the paper): semantic depth-three polynomial calculus over `𝔽₂`.** For `P ≥ 8`,
every `ε > 0` and all large `N`: simple regular formulas exist, and at least a `1 − ε` fraction
of them is unsatisfiable and every semantic `ΣΠΣ` refutation has at least `2^⌊N / pcRate P⌋`
distinct product terms. -/
def RandomRegular3CnfPCLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ π, PCRefutes F π → 2 ^ (N / pcRate P) ≤ pcSize π).card : ℝ)

open Classical in
/-- **Proposition 11(b).** For `P ≥ 8`, every `ε > 0` and all large `N`: simple regular formulas
exist, and at least a `1 − ε` fraction of them is unsatisfiable and has the following property.
Let `E` be an extended resolution refutation of `F`, read over any number `M ≥ 3N` of variables,
and `s ≥ 1` with `8s ≤ D = boundedERDegree P N` (linear in `n = 3N`). If every extension
variable depends on at most `s` base variables (`ExtSupportAtMost`), or has `𝔽₂`-degree at most
`s` as a function of the variables of `F` (`ExtDegreeAtMost`), or `s = 2^k` and every extension
variable has nesting depth at most `k` (`ExtDepthAtMost`), then
`exp(⌊D / 4s⌋ / (2 C_P^s)) ≤ 2|F| + 2·erSize E`, `C_P = boundedERBase P`. The number of
extension variables is not restricted. -/
def RandomRegular3CnfBoundedERLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ (s M : ℕ) (h : N * 3 ≤ M) (E : List (ERStep M)), 1 ≤ s →
          8 * s ≤ boundedERDegree P N → ERRefutes (embed h F) E →
          (ExtSupportAtMost s E ∨ ExtDegreeAtMost s (N * 3) E ∨
            ∃ k, s = 2 ^ k ∧ ExtDepthAtMost k E) →
          Real.exp (((boundedERDegree P N / (4 * s) : ℕ) : ℝ) /
              (2 * (boundedERBase P : ℝ) ^ s)) ≤
            2 * F.card + 2 * erSize E).card : ℝ)

/-- **The regular model, characterised.** `SimpleRegular P N F` holds if and only if every
clause of `F` has three literals on three distinct variables, every literal lies in exactly `P`
clauses, and `F` has no Berge cycle of length 2, 3 or 4. Such a formula has exactly `2PN`
clauses, and every variable occurs in it if `P ≥ 1`. -/
def SimpleRegularCharacterisation : Prop := ∀ (P N : ℕ) (F : CNF (N * 3)),
  (SimpleRegular P N F ↔ (∀ C ∈ F, C.card = 3 ∧ (clauseVars C).card = 3) ∧
    (∀ l : Lit (N * 3), (F.filter fun C => l ∈ C).card = P) ∧
    ∀ k, 2 ≤ k → k ≤ 4 → ¬ BergeCycle F k) ∧
  (SimpleRegular P N F → F.card = 2 * P * N ∧ (1 ≤ P → ∀ x, Occurs F x))

/-- **The regular model is not empty**: simple regular formulas exist as soon as
`768 · 8¹² · P⁴ ≤ 3N`. -/
def SimpleRegularExists : Prop := ∀ P N : ℕ, 1 ≤ P → 768 * P ^ 4 * 8 ^ 12 ≤ N * 3 →
  ∃ F : CNF (N * 3), SimpleRegular P N F

open Classical in
/-- **The regular model is the conditioned configuration model.** Every simple regular `F` is
the formula of exactly `(2PN)! · 6^(2PN) · (P!)^(6N)` samples of the configuration model. The
number does not depend on `F`, so the configuration model conditioned on producing a simple
regular formula is the uniform distribution on simple regular formulas. -/
def ConfigurationModelFibres : Prop := ∀ (P N : ℕ) (F : CNF (N * 3)), SimpleRegular P N F →
  (univ.filter fun ω : ConfigurationSample P N => configurationCNF ω = F).card =
    (2 * P * N).factorial * 6 ^ (2 * P * N) * P.factorial ^ (6 * N)

/-- The cost of eliminating one variable from a run of `k` steps over `f` input clauses. -/
def elimBound (f k : ℕ) : ℕ :=
  k * ((f + k + 2) * ((2 * (f + k) + 1) + 2 * ((2 * (f + k) + 1) * (2 * (f + k) + 1))))

/-- A bound for the number of clauses of `DP_p(Γ)` when `Γ` has at most `f` clauses. -/
def dpBound (f : ℕ) : ℕ := f + 2 * (f * f)

/-- The cost of Theorem 7(a): a bound for the number of in-place steps that replace a DRAT⁻
refutation of `k` steps of a formula with `n` variables and `f` clauses. Two variables are
eliminated from the formula (at most `f + 2·dpBound f + dpBound (dpBound f)` steps) and from the
refutation (which then has at most `e = elimBound (dpBound f) (elimBound f k)` steps), and each
remaining step is replayed with at most `ratCost n (dpBound (dpBound f) + e)` steps. It is a
polynomial in `n + f + k`. -/
def ownNamesCost (n f k : ℕ) : ℕ :=
  3 + (f + 2 * dpBound f + dpBound (dpBound f)) +
    elimBound (dpBound f) (elimBound f k) *
      ratCost n (dpBound (dpBound f) + elimBound (dpBound f) (elimBound f k))

/-- **Theorem 7(a).** A DRAT⁻ refutation of `F` with `k` steps gives an in-place extended
resolution refutation of `F` whose pool is the set of the `n` variables of `F`, with at most
`ownNamesCost n |F| k` steps. No variable beyond those of `F` is used, and `F` need not mention
all of them. -/
def DRATToInPlace : Prop := ∀ (n : ℕ) (F : CNF n) (E : List (DStep n)),
  (∀ C ∈ F, ¬ Taut C) → DRefutes .RAT F E → ∃ (Γ : CNF n) (k : ℕ),
    InPlaceER univ F Γ k ∧ (∅ : Clause n) ∈ Γ ∧ k ≤ ownNamesCost n F.card E.length

/-- **Theorem 7(a), with two further names.** A DRAT⁻ refutation of `F` with `k` steps gives an
in-place extended resolution refutation of `F` over `n + 2` variables, all in the pool, with at
most `k · ratCost (n+2) (|F| + k)` steps. -/
def DRATToInPlaceTwoSpare : Prop := ∀ (n : ℕ) (F : CNF n) (E : List (DStep n)),
  (∀ C ∈ F, ¬ Taut C) → DRefutes .RAT F E → ∃ (Γ : CNF (n + 2)) (k : ℕ),
    InPlaceER univ (embed (Nat.le_add_right n 2) F) Γ k ∧ (∅ : Clause (n + 2)) ∈ Γ ∧
      k ≤ E.length * ratCost (n + 2) (F.card + E.length)

/-- **Theorem 7(b).** If every variable occurs in `F`, an in-place extended resolution
refutation of `F` whose pool is the set of the `n` variables of `F`, with `k` steps, gives a
refutation of at most `k` steps in DRAT⁻, DSPR⁻, DPR⁻ and DSR⁻. -/
def InPlaceToDRAT : Prop := ∀ (n : ℕ) (F Γ : CNF n) (k : ℕ), (∀ C ∈ F, ¬ Taut C) →
  (∀ x, Occurs F x) → InPlaceER univ F Γ k → (∅ : Clause n) ∈ Γ →
    ∀ R, R ≠ Rule.BC → ∃ E, DRefutes R F E ∧ E.length ≤ k

/-- **Theorem 7(b), with two further names.** If every variable occurs in `F`, an in-place
extended resolution refutation of `F` over `n + 2` variables, all in the pool, with `k` steps
gives a DRAT⁻ refutation of `F` on its own `n` variables with at most
`elimBound |F| (elimBound |F| k)` steps, a polynomial in `|F| + k`. -/
def InPlaceTwoSpareToDRAT : Prop := ∀ (n : ℕ) (F : CNF n) (Γ : CNF (n + 2)) (k : ℕ),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    InPlaceER univ (embed (Nat.le_add_right n 2) F) Γ k → (∅ : Clause (n + 2)) ∈ Γ →
      ∃ E, DRefutes .RAT F E ∧ E.length ≤ elimBound F.card (elimBound F.card k)

/-- The cost of `WidthTwoDRATSimulatesDRAT`: a bound for the number of DRAT⁻₂ steps that replace a
DRAT⁻ refutation of `k` steps of a formula with `n` variables and `f` clauses. One variable `v`
is eliminated from the formula (at most `dpBound f + f` steps) and from the refutation (which then
has at most `e = elimBound f k` steps), and each remaining step is replayed with at most
`12n + 6(dpBound f + e) + 10` steps of DRAT⁻₂, `v` serving as the free name. It is a polynomial
in `n + f + k`. -/
def widthTwoCost (n f k : ℕ) : ℕ :=
  dpBound f + f + elimBound f k * (12 * n + 6 * (dpBound f + elimBound f k) + 10)

/-- The cost of one DRAT⁻₂ step replayed by in-place extended resolution with one spare name, on
`M` variables, when at most `h` clauses are present. -/
def binaryCost (M h : ℕ) : ℕ := 2 * ((h + 1) * (M + 1)) + 5 * h + 2 * M + 40

/-- The cost of Theorem 7(a) with one further name: a DRAT⁻ refutation of `k` steps of a formula
with `n` variables and `f` clauses becomes a DRAT⁻₂ refutation of at most `s = widthTwoCost n f k`
steps, each replayed with at most `binaryCost (n + 1) (f + s)` in-place steps. It is a polynomial
in `n + f + k`. -/
def oneSpareCost (n f k : ℕ) : ℕ := widthTwoCost n f k * binaryCost (n + 1) (f + widthTwoCost n f k)

/-- **DRAT⁻ with RAT lines of width at most two polynomially simulates DRAT⁻** (no new
variables). A DRAT⁻ refutation of a tautology-free `F` with `k` steps gives a DRAT⁻₂ refutation of
`F` (`WidthTwoDRefutes`: every line that is not RUP is RAT and has at most two literals; only
variables occurring in `F`) with at most `widthTwoCost n |F| k` steps. -/
def WidthTwoDRATSimulatesDRAT : Prop := ∀ (n : ℕ) (F : CNF n) (E : List (DStep n)),
  (∀ C ∈ F, ¬ Taut C) → DRefutes .RAT F E →
    ∃ E', WidthTwoDRefutes F E' ∧ E'.length ≤ widthTwoCost n F.card E.length

/-- **Theorem 7(a) and (b), with one further name: DRAT⁻ is polynomially equivalent to in-place
extended resolution on `n + 1` names.** Let `F` be a tautology-free formula on `n` variables.
(→) A DRAT⁻ refutation of `F` with `k` steps gives an in-place extended resolution refutation of
`F` over `n + 1` variables, all in the pool, with at most `oneSpareCost n |F| k` steps.
(←) If every variable occurs in `F`, an in-place extended resolution refutation of `F` over
`n + 1` variables, all in the pool, with `k` steps gives a DRAT⁻ refutation of `F` on its own `n`
variables with at most `elimBound |F| k` steps. Both bounds are polynomials in `n + |F| + k`. -/
def DRATIffInPlaceOneSpare : Prop := ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
  (∀ E : List (DStep n), DRefutes .RAT F E → ∃ (Γ : CNF (n + 1)) (k : ℕ),
    InPlaceER univ (embed (Nat.le_add_right n 1) F) Γ k ∧ (∅ : Clause (n + 1)) ∈ Γ ∧
      k ≤ oneSpareCost n F.card E.length) ∧
  ((∀ x, Occurs F x) → ∀ (Γ : CNF (n + 1)) (k : ℕ),
    InPlaceER univ (embed (Nat.le_add_right n 1) F) Γ k → (∅ : Clause (n + 1)) ∈ Γ →
      ∃ E, DRefutes .RAT F E ∧ E.length ≤ elimBound F.card k)

/-- **Theorem 16(a), for DRAT⁻, when at least `2K` variables occur: DRAT⁻ polynomially simulates
DNF-resolution** (hence `Res(k)` for every `k`, with no factor `2^k`). Let `F` be a
tautology-free formula in which at least `2K` variables
occur. A DNF-resolution refutation of `F` (`DNFRefutes`, on the variables occurring in `F`) with
`N ≤ 2^K` lines, at most `p` terms per line and at most `w` literals per term gives a DRAT⁻
refutation of `F`, which uses only the variables occurring in `F`, with at most
`dnfCost K w p |F|` steps: a polynomial in `2^K`, `w`, `p` and `|F|`. For `K = ⌈log₂ N⌉` this
is a polynomial in `N`, `w`, `p` and `|F|`. -/
def DRATSimulatesDNFResolution : Prop := ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
  ∀ (K N w p : ℕ) (L : ℕ → DNFLine n) (J : ℕ → DNFInference n) (S : Finset (Fin n)),
    (∀ x ∈ S, Occurs F x) → 2 * K ≤ S.card → N ≤ 2 ^ K →
    DNFRefutes F (Occurs F) N w p L J →
      ∃ E, DRefutes .RAT F E ∧ E.length ≤ dnfCost K w p F.card

/-- **DNF-resolution is sound** (supporting Theorem 16; a check on the definition `DNFRefutes`): a
formula with a DNF-resolution refutation, on any set of variables and with any bounds, is
unsatisfiable. -/
def DNFResolutionSound : Prop := ∀ (n : ℕ) (F : CNF n) (V : Fin n → Prop) (N w p : ℕ)
  (L : ℕ → DNFLine n) (J : ℕ → DNFInference n), DNFRefutes F V N w p L J → Unsat F

/-- **Theorem 16(b): DRAT⁻ with few pivot variables is inside DNF-resolution.** Let `F` be a
tautology-free formula on `n` variables and `M` a set of variables occurring in `F`. A DRAT⁻
refutation of `F` with `t` steps in which every added clause that is not RUP is RAT on a
variable of `M` (`PivotDRefutes`) gives, for every `K` with `2^|M| (t + |M| + 2) ≤ 2^K`, a
DNF-resolution refutation of `F` on the variables occurring in `F` with at most
`2^K · pivotLines n |M| |F| t` lines, at most `pivotTerms n |M| |F| t` terms per line and at
most `2n` literals per term: size `2^|M|` times a polynomial in `n + |F| + t`. -/
def FewPivotsToDNFResolution : Prop := ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
  ∀ (M : Finset (Fin n)) (E : List (DStep n)) (K : ℕ), (∀ x ∈ M, Occurs F x) →
    PivotDRefutes M F E → 2 ^ M.card * (E.length + M.card + 2) ≤ 2 ^ K →
      ∃ (N : ℕ) (L : ℕ → DNFLine n) (J : ℕ → DNFInference n),
        DNFRefutes F (Occurs F) N (2 * n) (pivotTerms n M.card F.card E.length) L J ∧
        N ≤ 2 ^ K * pivotLines n M.card F.card E.length

/-- **Theorem 16(a), for DRAT⁻, with no condition on the number of variables: DRAT⁻
polynomially simulates DNF-resolution.** Let `F` be a tautology-free formula. A DNF-resolution
refutation of `F` (`DNFRefutes`, on the variables occurring in `F`) with `N` lines, at most `p`
terms per line and at most `w` literals per term gives a DRAT⁻ refutation of `F` with at most
`dnfCostDRAT N w p |F|` steps. Nothing is assumed about the number of variables occurring in `F`:
if fewer than `2⌈log₂ N⌉` occur, `F` is refuted by brute force (`BruteForceRefutation`). The
bound is a polynomial in `N + w + p + |F|` by `DNFCostDRATPoly`. -/
def DRATSimulatesDNFResolutionEveryFormula : Prop := ∀ (n : ℕ) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) →
  ∀ (N w p : ℕ) (L : ℕ → DNFLine n) (J : ℕ → DNFInference n),
    DNFRefutes F (Occurs F) N w p L J →
      ∃ E, DRefutes .RAT F E ∧ E.length ≤ dnfCostDRAT N w p F.card

/-- **The bound `dnfCostDRAT` of Theorem 16(a) for DRAT⁻ is a polynomial**: there are constants
`C`, `k` with
`dnfCostDRAT N w p f ≤ C (N + w + p + f + 1)^k` for all `N`, `w`, `p`, `f`. -/
def DNFCostDRATPoly : Prop :=
  ∃ C k, ∀ N w p f : ℕ, dnfCostDRAT N w p f ≤ C * (N + w + p + f + 1) ^ k

/-- **Theorem 16(a), for DBC⁻: DBC⁻ polynomially simulates DNF-resolution** (hence `Res(k)`
for every `k`, see `DBCSimulatesResK`). Let `F` be a tautology-free formula on `n` variables. A
DNF-resolution refutation of `F` (`DNFRefutes`, on the variables occurring in `F`) with `N`
lines, at most `p` terms per line and at most `w` literals per term gives a DBC⁻ refutation of
`F` (`DRefutes .BC`: every added clause is RUP or blocked and uses only variables occurring in
`F`; any clause may be deleted) with at most `dnfCostDBC N w p |F| n` steps. Nothing is assumed
about the number of variables occurring in `F`. The bound is a polynomial in
`N + w + p + |F| + n` by `DNFCostDBCPoly`. -/
def DBCSimulatesDNFResolution : Prop := ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
  ∀ (N w p : ℕ) (L : ℕ → DNFLine n) (J : ℕ → DNFInference n),
    DNFRefutes F (Occurs F) N w p L J →
      ∃ E, DRefutes .BC F E ∧ E.length ≤ dnfCostDBC N w p F.card n

/-- **The bound `dnfCostDBC` of Theorem 16(a) for DBC⁻ is a polynomial**: there are
constants `C`, `k` with `dnfCostDBC N w p f n ≤ C (N + w + p + f + n + 1)^k` for all `N`, `w`,
`p`, `f`, `n`. -/
def DNFCostDBCPoly : Prop :=
  ∃ C k, ∀ N w p f n : ℕ, dnfCostDBC N w p f n ≤ C * (N + w + p + f + n + 1) ^ k

/-- **Brute force** (supporting Theorem 16(a): the case of few variables). Let
`F` be an unsatisfiable formula and `S` a set that contains every variable occurring in `F`.
Then `F` has a refutation with at most `2^(|S| + 1)` steps in each of the systems DBC⁻, DRAT⁻,
DSPR⁻, DPR⁻, DSR⁻ (the proof uses RUP lines only and no deletion). -/
def BruteForceRefutation : Prop := ∀ (R : Rule) (n : ℕ) (F : CNF n), Unsat F →
  ∀ S : Finset (Fin n), (∀ x, Occurs F x → x ∈ S) →
    ∃ E, DRefutes R F E ∧ E.length ≤ 2 ^ (S.card + 1)

/-- **Theorem 16(a), `Res(k)`: `Res(k)` is DNF-resolution.** A `Res(k)` refutation
(`ResKRefutes`: the rules axiom, weakening, ∧-elimination, ∧-introduction and cut, each in the
form "from `A ∨ …` and `B ∨ …` infer `…`") of `F` on the variables `V` with `N` lines and at
most `p` terms per line is, with the same lines and the corresponding inferences
(`ResKInference.toDNF`), a DNF-resolution refutation (`DNFRefutes`) of `F` on `V` with `N`
lines, at most `p` terms per line and at most `k` literals per term. -/
def ResKIsDNFResolution : Prop := ∀ (n : ℕ) (F : CNF n) (V : Fin n → Prop) (N k p : ℕ)
  (L : ℕ → DNFLine n) (J : ℕ → ResKInference n), ResKRefutes F V N k p L J →
    DNFRefutes F V N k p L fun m => (J m).toDNF

/-- **Theorem 16(a), `Res(k)`: DBC⁻ polynomially simulates `Res(k)`, uniformly in
`k`.** A `Res(k)` refutation (`ResKRefutes`, on the variables occurring in `F`) of a
tautology-free formula `F` on `n` variables with `N` lines and at most `p` terms per line gives
a DBC⁻ refutation of `F` with at most `dnfCostDBC N k p |F| n` steps, a polynomial in
`N + k + p + |F| + n` by `DNFCostDBCPoly`. -/
def DBCSimulatesResK : Prop := ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
  ∀ (N k p : ℕ) (L : ℕ → DNFLine n) (J : ℕ → ResKInference n),
    ResKRefutes F (Occurs F) N k p L J →
      ∃ E, DRefutes .BC F E ∧ E.length ≤ dnfCostDBC N k p F.card n

/-- **Theorem 7(d): DRAT⁻ polynomially simulates DSR⁻.** There is a polynomial `q` such that
for every CNF `F` on `n` variables, without tautology and in which every variable occurs, every
DRAT⁻ refutation of `F` is a DSR⁻ refutation of `F`, and every DSR⁻ refutation of `F` with `s`
steps gives a DRAT⁻ refutation of `F` with at most `q (n + |F| + s)` steps. -/
def DRATSimulatesDSR : Prop := ∃ q, Poly q ∧ ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
  (∀ x, Occurs F x) →
    (∀ E, DRefutes .RAT F E → DRefutes .SR F E) ∧
    (∀ E, DRefutes .SR F E → ∃ D, DRefutes .RAT F D ∧ D.length ≤ q (n + F.card + E.length))

/-- **Theorem 7(d), for the simulation of extended resolution.** DSR⁻ polynomially simulates
extended resolution if and only if DRAT⁻ does. Neither side is known to hold. -/
def DsrSimulatesERIffDrat : Prop :=
  (∃ q, Poly q ∧ DsrSimulatesER q) ↔ ∃ q, Poly q ∧ DratSimulatesER q

/-- **Corollary 8, (i) ⇔ (ii).** On formulas in which every variable occurs, DRAT⁻ polynomially
simulates extended resolution if and only if in-place extended resolution with the variables of
the formula as pool does. Neither side is known to hold. -/
def DratSimulatesERIffInPlace : Prop :=
  (∃ q, Poly q ∧ DratSimulatesER q) ↔ ∃ q, Poly q ∧ InPlaceSimulatesER q

/-- **DRAT with `c` new variables polynomially simulates ER with bound `q`** (used for
Corollary 8(iii)). The hypotheses are those of `DratSimulatesER`: `F` has `n` variables, all
occurring, no tautology; the ER refutation is over `N ≥ n` variables, of size `s`. The DRAT
refutation (with deletion) is of `F` read over `n + c` variables, the last `c` of which occur
nowhere in `F`; every added clause may use all `n + c` variables (occurrence set `full (n + c)`).
It has `≤ q (N + |F| + s)` steps. For `c = 0` this is `DratSimulatesER q`. -/
def DratSpareSimulatesER (c : ℕ) (q : ℕ → ℕ) : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ E, ERRefutes (embed h F) E →
    ∃ D : List (DStep (n + c)),
      DRefutesFrom .RAT (full (n + c)) (embed (Nat.le_add_right n c) F) D ∧
        D.length ≤ q (N + F.card + erSize E)

/-- **Corollary 8, (i) ⇔ (iii).** For every constant `c`, DRAT⁻ polynomially simulates extended
resolution iff DRAT with `c` new variables does. The bound may depend on `c`. Neither side is
known to hold. -/
def DratSimulatesERIffSpare : Prop := ∀ c : ℕ,
  (∃ q, Poly q ∧ DratSimulatesER q) ↔ ∃ q, Poly q ∧ DratSpareSimulatesER c q

/-- **Corollary 8, (i) ⇔ (iv).** DRAT⁻ polynomially simulates extended resolution if and only
if it undoes chain padding at polynomial cost: for some polynomial `q`, every DRAT⁻ refutation
of `Pad_m(F, u)` with `s` steps gives a DRAT⁻ refutation of `F` with at most
`q (n + m + |F| + s)` steps. Neither side is known to hold. -/
def DratSimulatesERIffUnpad : Prop :=
  (∃ q, Poly q ∧ DratSimulatesER q) ↔ ∃ q, Poly q ∧ Unpad q

/-- **On padded formulas DRAT⁻ simulates extended resolution linearly** (after Corollary 8).
If every variable occurs in `F`, an extended resolution refutation of `F` of size `s` whose
extension variables are `t` further variables gives a DRAT⁻ refutation of `Pad_t(F, u)`, for
every variable `u`, with at most `2s + 2|F| + t` steps. -/
def PadOfER : Prop := ∀ (n t : ℕ) (F : CNF n) (u : Fin n), (∀ C ∈ F, ¬ Taut C) →
  (∀ x, Occurs F x) → ∀ E : List (ERStep (n + t)),
    ERRefutes (embed (Nat.le_add_right n t) F) E →
      ∃ D, DRefutes .RAT (pad F u t) D ∧ D.length ≤ 2 * erSize E + 2 * F.card + t

/-- **Unpadding is the elimination of new variables, additively** (after Corollary 8). A DRAT⁻
refutation of `Pad_m(F, u)` with `s` steps gives a DRAT refutation of `F` with `m` new variables
(as in `DratSpareSimulatesER`) with at most `s + 2|F| + 3m + 1` steps. Conversely, if `m ≥ 1`
and every variable occurs in `F`, a DRAT refutation of `F` with `m` new variables and `s` steps
gives a DRAT⁻ refutation of `Pad_m(F, u)` with at most `s + 2|F| + m` steps. -/
def PadIsSpare : Prop := ∀ (n m : ℕ) (F : CNF n) (u : Fin n), (∀ C ∈ F, ¬ Taut C) →
  (∀ D : List (DStep (n + m)), DRefutes .RAT (pad F u m) D →
    ∃ D', DRefutesFrom .RAT (full (n + m)) (embed (Nat.le_add_right n m) F) D' ∧
      D'.length ≤ D.length + 2 * F.card + 3 * m + 1) ∧
  (0 < m → (∀ x, Occurs F x) → ∀ D : List (DStep (n + m)),
    DRefutesFrom .RAT (full (n + m)) (embed (Nat.le_add_right n m) F) D →
      ∃ D', DRefutes .RAT (pad F u m) D' ∧ D'.length ≤ D.length + 2 * F.card + m)

/-- **Proposition 18 (collapsing the chain).** Let `m ≥ 1` and let every variable occur in `F`.
A DRAT⁻ refutation of `Pad_m(F, u)` all of whose added lines are collapsible gives a DRAT⁻
refutation of `F` with at most as many steps. Unit propagation lines and deletions are not
restricted and may involve the chain names. -/
def CollapsePadding : Prop := ∀ (n m : ℕ) (F : CNF n) (u : Fin n), 0 < m →
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ D : List (DStep (n + m)),
    CollapsibleRefutes m u (pad F u m) D →
      ∃ D' : List (DStep n), DRefutes .RAT F D' ∧ D'.length ≤ D.length

/-- **Proposition 18, a chain that is never touched.** Let `m ≥ 1` and let every variable occur
in `F`. A DRAT⁻ refutation of `Pad_m(F, u)` in which no added and no deleted clause contains a
chain name gives a DRAT⁻ refutation of `F` with at most as many steps. -/
def UnpadFrozen : Prop := ∀ (n m : ℕ) (F : CNF n) (u : Fin n), 0 < m →
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ D : List (DStep (n + m)),
    DRefutes .RAT (pad F u m) D →
    (∀ C, (DStep.add C ∈ D ∨ DStep.del C ∈ D) → ∀ l ∈ C, l.1.val < n) →
      ∃ D' : List (DStep n), DRefutes .RAT F D' ∧ D'.length ≤ D.length

/-- **Supporting (not in the paper): the pool of in-place extended resolution.** If resolution
with weakening and deletion needs at least `2^s` steps on `F`, then an in-place refutation with
pool `X`, `k` steps and `|F| + k ≤ 2^a` has `⌊log₂ ⌊s/(a+1)⌋⌋ ≤ |X|`. -/
def PoolLowerBound : Prop := ∀ (n : ℕ) (F Γ : CNF n) (X : Finset (Fin n)) (k s a : ℕ),
  (∀ C ∈ F, ¬ Taut C) →
  (∀ (Γ' : CNF n) (j : ℕ), InPlaceER ∅ F Γ' j → (∅ : Clause n) ∈ Γ' → 2 ^ s ≤ j) →
  InPlaceER X F Γ k → (∅ : Clause n) ∈ Γ → F.card + k ≤ 2 ^ a → 1 ≤ a →
    Nat.log 2 (s / (a + 1)) ≤ X.card

/-- **The hierarchy of the rules** (Buss and Thapen, Section 1.2). With respect to a set of clauses
without
tautologies, a non-tautological clause that is blocked is RAT, a RAT clause is SPR, an SPR clause
is PR, and a PR clause is SR. -/
def RuleHierarchy : Prop := ∀ (n : ℕ) (Γ : CNF n) (C : Clause n), (∀ D ∈ Γ, ¬ Taut D) → ¬ Taut C →
  (Redundant .BC Γ C → Redundant .RAT Γ C) ∧ (Redundant .RAT Γ C → Redundant .SPR Γ C) ∧
  (Redundant .SPR Γ C → Redundant .PR Γ C) ∧ (Redundant .PR Γ C → Redundant .SR Γ C)

/-- **Soundness and completeness of the five systems.** A refutation exists only of an
unsatisfiable formula, and every unsatisfiable formula in which each variable occurs has a
refutation in each system. -/
def SoundAndComplete : Prop := ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
  (∀ R L, Refutes R F L → Unsat F) ∧
  ((∀ x, Occurs F x) → Unsat F → ∀ R, ∃ L, Refutes R F L)

/-- **Theorem 9 (spare variables).** If every derivation of `F` that keeps the input and reaches
the empty clause makes at least `2^b / 2` additions, then every DSR⁻ refutation of `F` read over
`n + t` variables (all usable, in lines and witnesses) that keeps every clause of `F` subsumed
makes `a` additions with `2^(b+1) ≤ (4a)^(2^t)`; that is, with `S = 2^b / 2`,
`a ≥ (4S)^(1/2^t) / 4 ≥ S^(1/2^t) / 4`. -/
def SpareVariablesLowerBound : Prop := ∀ (n : ℕ) (F : CNF n) (b : ℕ), (∀ C ∈ F, ¬ Taut C) →
  LowerBoundKeepInput F b → LowerBoundSpareVariables F b

open Classical in
/-- **Theorem 9 on random 3-XOR systems, with the rules of Buss and Thapen.** For every `ε > 0`
and all large `M`, at least a `1 − ε` fraction of the samples on `n = 3·2³⁰·M` variables has the
following property. Whatever the right-hand sides, if the system is unsatisfiable, then every
refutation in DBC⁻, DRAT⁻, DSPR⁻, DPR⁻ or DSR⁻ of its CNF read over `n + t` variables (the `t`
spare variables may be used in lines and witnesses) that keeps every clause of the input
subsumed adds at least `2^⌊(⌊n/d⌋ + 1)/2^t⌋ / 4` clauses: `2^Ω(n/2^t)`. -/
def Random3XorSpareVariableLowerBounds : Prop := ∀ d, IsXorConstant d → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ M : ℕ in Filter.atTop, (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤
    ((univ.filter fun ω : XorSample (2 ^ 30 * M) =>
      ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat →
        ∀ (t : ℕ) (R : Rule) (E : List (DStep (2 ^ 30 * M * 3 + t))),
          DRefutesFrom R (full _) (embed (Nat.le_add_right _ t) (layeredXor ω rhs e).cnf) E →
          InputSubsumed (embed (Nat.le_add_right _ t) (layeredXor ω rhs e).cnf)
            (embed (Nat.le_add_right _ t) (layeredXor ω rhs e).cnf) E →
          2 ^ ((2 ^ 30 * M * 3 / d + 1) / 2 ^ t) ≤ 4 * additions E).card : ℝ)

open Classical in
/-- **Theorem 9 on random regular 3-CNF formulas, with the rules of Buss and Thapen.** For
`P ≥ 4304`, every `ε > 0` and all large `N`, at least a `1 − ε` fraction of the simple regular
formulas `F` on `n = 3N` variables is unsatisfiable and has the following property: every
refutation in DBC⁻, DRAT⁻, DSPR⁻, DPR⁻ or DSR⁻ of `F` read over `n + t` variables that keeps
every clause of `F` subsumed adds at least `2^⌊(b + 1)/2^t⌋ / 4` clauses, where
`b = ⌊n / c(P)⌋ − 1` and `c(P) = cnfConstant P`: `2^Ω(n/2^t)`. -/
def RandomRegular3CnfSpareVariableLowerBounds : Prop := ∀ P : ℕ, 4304 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop,
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ (t : ℕ) (R : Rule) (E : List (DStep (N * 3 + t))),
          DRefutesFrom R (full _) (embed (Nat.le_add_right _ t) F) E →
          InputSubsumed (embed (Nat.le_add_right _ t) F) (embed (Nat.le_add_right _ t) F) E →
          2 ^ ((N * 3 / cnfConstant P - 1 + 1) / 2 ^ t) ≤ 4 * additions E).card : ℝ)

/-- **Lemma 15.** If the clause `C` does not contain the variable `p` and `Γ ⊢₁ C`, then
`DP_p(Γ) ⊢₁ C`. -/
def RupDavisPutnam : Prop := ∀ (n : ℕ) (p : Fin n) (Γ : CNF n) (C : Clause n),
  (∀ l ∈ C, l.1 ≠ p) → RUP Γ C → RUP (davisPutnam p Γ) C

/-- **Proposition 17 (eliminating one spare variable).** Let `p` be a variable that does not
occur in `F`. A derivation of `F` that keeps the input and reaches `Γ` with `s` additions can be
replaced by one that reaches exactly `DP_p(Γ)`, in which no clause of the final set contains
`p`, every witness leaves `p` alone, and at most `4s²` clauses are added. If at most `r` clauses
of the current set contain `p` whenever a clause is added, `(8r + 4)s` additions suffice. In
particular, if `Γ` contains the empty clause, so does `DP_p(Γ)`. -/
def EliminateSpareVariable : Prop := ∀ (n : ℕ) (F : CNF n) (p : Fin n), (∀ C ∈ F, ¬ Taut C) →
  ¬ Occurs F p → ∀ (Γ : CNF n) (s : ℕ),
    (KeepDerivation (fun _ => True) (fun _ => True) F Γ s →
      ∃ s', KeepDerivation (fun _ => True) (LeavesAlone p) F (davisPutnam p Γ) s' ∧
        s' ≤ 4 * s ^ 2) ∧
    ∀ r, KeepDerivation (OccursAtMost p r) (fun _ => True) F Γ s →
      ∃ s', KeepDerivation (fun _ => True) (LeavesAlone p) F (davisPutnam p Γ) s' ∧
        s' ≤ (8 * r + 4) * s

/-- **Theorem 9 with the rule of Buss and Thapen in the hypothesis.** If every DSR⁻ refutation
of `F` that never deletes a clause of `F` adds at least `S = 2^b / 2` clauses, then every
refutation of `F` in DBC⁻ … DSR⁻ read over `n + t` variables that keeps every clause of `F`
subsumed adds `a` clauses with `2^(b − ⌈log₂(n+1)⌉ + 1) ≤ (4a)^(2^t)`; so
`a ≥ (S/(n+1))^(1/2^t) / 4`. -/
def SpareVariablesLowerBoundSR : Prop := ∀ (n : ℕ) (F : CNF n) (b : ℕ), (∀ C ∈ F, ¬ Taut C) →
  LowerBoundKeepInputSR F b → LowerBoundSpareVariables F (b - Nat.clog 2 (n + 1))

/-- **Proposition 17, strong form.** Let `p` not occur in `F`, and let a derivation that keeps
the input reach `Γ` with `s` additions. Then a derivation that keeps the input reaches exactly
`DP_p(Γ)`, no line of it contains `p`, and every witness leaves `p` alone, with (1) at most
`4s²` additions for RUP and permissive steps; (2) at most `(8r + 4)s` additions if at most `r`
clauses of the current set contain `p` whenever a clause is added; (3) at most `(n + 1) · 4s²`
additions with the rule of Buss and Thapen in both the hypothesis and the conclusion. -/
def EliminateSpareVariableStrong : Prop := ∀ (n : ℕ) (F : CNF n) (p : Fin n),
  (∀ C ∈ F, ¬ Taut C) → ¬ Occurs F p → ∀ (Γ : CNF n) (s : ℕ),
    (KeepRun (fun _ => True) (WeakStep fun _ => True) F Γ s →
      ∃ s', s' ≤ 4 * s ^ 2 ∧
        KeepRun (AvoidsVar p) (WeakStep (LeavesAlone p)) F (davisPutnam p Γ) s') ∧
    (∀ r, KeepRun (fun _ => True)
        (fun Γ' C => OccursAtMost p r Γ' ∧ WeakStep (fun _ => True) Γ' C) F Γ s →
      ∃ s', s' ≤ (8 * r + 4) * s ∧
        KeepRun (AvoidsVar p) (WeakStep (LeavesAlone p)) F (davisPutnam p Γ) s') ∧
    (KeepRun (fun _ => True) (BussThapenStep fun _ => True) F Γ s →
      ∃ s', s' ≤ (n + 1) * (4 * s ^ 2) ∧
        KeepRun (AvoidsVar p) (BussThapenStep (LeavesAlone p)) F (davisPutnam p Γ) s')

/-! ### Released variables: further regimes (Theorem 4) -/

open Classical in
/-- **Theorem 4(a) with a core of arbitrary deleted input clauses.** For `P ≥ 4304`, every
`dd` with `2·dd + 5 ≤ P`, every `ε > 0` and all large `N`: simple regular formulas exist, and at
least a `1 − ε` fraction of them is unsatisfiable and has `LowerBoundReleasedWithCore` at
exponent `⌊3N / cnfDeletionConstant P⌋ − 1` and width `⌊3N / cnfFreedWidth P⌋`: deleted input
clauses may lie in a core of at most `dd` arbitrary clauses, in the clauses of far-apart
released variables, or among far-apart single clauses. -/
def RandomRegular3CnfReleasedCoreLowerBounds : Prop := ∀ P : ℕ, 4304 ≤ P → ∀ dd : ℕ,
  2 * dd + 5 ≤ P → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
    (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundReleasedWithCore F P dd (N * 3 / cnfDeletionConstant P - 1)
          (N * 3 / cnfFreedWidth P)).card : ℝ)

/-- **Releasing the variables of a 3-XOR system costs at most 24 input clauses each.** For every
3-XOR system of the random model (any sample, any right-hand sides), a lower bound for
refutations that delete at most `24t` clauses of the system is a lower bound for refutations
all of whose deleted input clauses contain one of `t` variables (a variable lies in at most six
equations, each of four clauses). -/
def XorReleasedOfBoundedDeletion : Prop := ∀ (N : ℕ) (ω : XorSample N)
  (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω) (t b : ℕ),
  LowerBoundBoundedInputDeletion (layeredXor ω rhs e).cnf (24 * t) b →
    LowerBoundReleasedVariables (layeredXor ω rhs e).cnf t b

open Classical in
/-- **Discussion after Theorem 4: unsatisfiability survives the release of a tenth of the
variables.** For `P ≥ 26`, every `ε > 0` and all large `N`: simple regular formulas exist, and
at least a `1 − ε` fraction of them stays unsatisfiable after deleting every clause that meets
any set `U` of at most `⌊3N/10⌋` variables. This is not a lower bound. -/
def RandomRegular3CnfResidualUnsat : Prop := ∀ P : ℕ, 26 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧
        ∀ U : Finset (Fin (N * 3)), U.card ≤ N * 3 / 10 →
          Unsat (F.filter fun C => Disjoint (clauseVars C) U)).card : ℝ)

open Classical in
/-- **Supporting (not in the paper): released variables read as registers.** For `P ≥ 4304`, every register
size `k ≥ 1`, every `ε > 0` and all large `N`: simple regular formulas exist, and at least a
`1 − ε` fraction of them is unsatisfiable and has `LowerBoundReleasedRegisters` at exponent
`⌊3N / cnfRegisterConstant P k⌋ − 1` and width `⌊3N / cnfFreedWidth P⌋`, for DBC⁻, DRAT⁻,
DSPR⁻ and DPR⁻. -/
def RandomRegular3CnfRegisterLowerBounds : Prop := ∀ P : ℕ, 4304 ≤ P → ∀ k : ℕ, 1 ≤ k →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundReleasedRegisters F P k (N * 3 / cnfRegisterConstant P k - 1)
          (N * 3 / cnfFreedWidth P)).card : ℝ)

/-- **Supporting (not in the paper): registers of one variable are the one-at-a-time regime of
Theorem 4(b).** For `k ≥ 1` the lower bound with registers of at most `k` variables implies
`LowerBoundFreedOneAtATime`. -/
def RegistersGeneraliseOneAtATime : Prop := ∀ (n : ℕ) (F : CNF n) (P k b W : ℕ), 1 ≤ k →
  LowerBoundReleasedRegisters F P k b W → LowerBoundFreedOneAtATime F P b W

/-! ### Deleted input clauses of a 3-XOR system (Theorem 5) -/

open Classical in
/-- **Theorem 5, supporting form for DBC⁻ and DRAT⁻.** For every `ε > 0` and all large `M`, at least
a `1 − ε` fraction of the samples of the random 3-XOR model on `n = 3·2³⁰·M` variables has, for
every right-hand side that makes the system unsatisfiable, `LowerBoundXorReleasedRAT` and
`LowerBoundXorBoundedDeletionRAT` at exponent `⌊n / 2⁵⁴⁵⌋`: a DBC⁻ or DRAT⁻ refutation whose deleted
input clauses contain one of `t` variables, or which deletes `t` input clauses, adds
`2^Ω(n / 2^(19t))` clauses. -/
def Random3XorReleasedRATLowerBounds : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat →
        LowerBoundXorReleasedRAT (layeredXor ω rhs e).cnf (2 ^ 30 * M * 3 / 2 ^ 545) ∧
        LowerBoundXorBoundedDeletionRAT (layeredXor ω rhs e).cnf
          (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

/-- **DSPR⁻ with narrow added clauses has narrow witnesses.** A DSPR⁻ refutation all of whose
added clauses have at most `r` literals is a refutation whose witnesses assign at most `r`
variables. -/
def NarrowSPRIsNarrow : Prop := ∀ (n r : ℕ) (F : CNF n) (E : List (DStep n)),
  DRefutes .SPR F E → (∀ C, DStep.add C ∈ E → C.card ≤ r) → NarrowDRefutes r F E

open Classical in
/-- **Theorem 5, supporting form with narrow witnesses.** For every `ε > 0` and all large `M`, at
least a `1 − ε` fraction of the samples of the random 3-XOR model on `n = 3·2³⁰·M` variables has,
for every right-hand side that makes the system unsatisfiable, `LowerBoundXorNarrowDeletion` at
exponent `⌊n / 2⁵⁴⁵⌋`: a DPR⁻ refutation whose witnesses assign at most `n / 2¹⁹⁷` variables, and
whose deleted input clauses contain one of `t` variables (or which deletes `t` input clauses), adds
`2^Ω(n / 2^(3t))` clauses. -/
def Random3XorNarrowDeletionLowerBounds : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat →
        LowerBoundXorNarrowDeletion (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

open Classical in
/-- **Supporting (not in the paper): narrow witnesses and a kernel-closed set of released
variables.** For every `ε > 0` and all large `M`, at least a `1 − ε` fraction of the samples of the
random 3-XOR model on `n = 3·2³⁰·M` variables has, for every right-hand side that makes the system
unsatisfiable, `LowerBoundXorNarrowReleased` at exponent `⌊n / 2⁵⁴⁵⌋`. -/
def Random3XorNarrowReleasedLowerBounds : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat →
        LowerBoundXorNarrowReleased (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

open Classical in
/-- **Supporting (not in the paper): random right-hand sides are far from satisfiable.** For every
`ε > 0` and all large `M`, at least a `1 − ε` fraction of the samples (`N = 2³⁰·M`, `n = 3N`)
has: for every `d ≤ N/4`, at most a `2^(−N/4)` fraction of the right-hand sides admit an
assignment violating at most `d` equations. -/
def Random3XorFarRightHandSides : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (m : ℕ) (e : Fin m ≃ XorKept ω) (d : ℕ), 4 * d ≤ 2 ^ 30 * M →
      2 ^ (2 ^ 30 * M / 4) * (univ.filter fun rhs : XorKept ω → Bool =>
        ∃ v : Fin (2 ^ 30 * M * 3) → Bool,
          (univ.filter fun u => ¬ (layeredXor ω rhs e).Holds v u).card ≤ d).card ≤
        2 ^ m).card : ℝ)

open Classical in
/-- **Theorem 5, DSPR⁻.** For every `ε > 0` and all large `M`, at least a `1 − ε` fraction of
the samples of the random 3-XOR model on `n = 3·2³⁰·M` variables has, for every right-hand side
that makes the system unsatisfiable, `LowerBoundXorSPRDeletion` at exponent `⌊n / 2⁵⁴⁵⌋`: a
DSPR⁻ refutation (SPR clauses of any width) whose deleted input clauses contain one of
`t ≤ n / 2¹⁹⁷` variables, or which deletes `t` input clauses, adds `2^Ω(n / 2^(3t))` clauses. -/
def Random3XorSPRDeletion : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat →
        LowerBoundXorSPRDeletion (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

open Classical in
/-- **Theorem 5, mixed witnesses and random right-hand sides.** For every `ε > 0` and all large
`M`, at least a `1 − ε` fraction of the samples (`N = 2³⁰·M`, `n = 3N`) has: for every
numbering of the kept equations, all but a `2^(−N/4)` fraction of the right-hand sides satisfy
`LowerBoundXorMixedDeletion` at exponent `⌊n / 2⁵⁴⁵⌋`. So for a uniformly random right-hand
side, with probability `1 − o(1)`, every DSR⁻ refutation each of whose witnesses is a partial
assignment or moves at most `n / 2¹⁹⁷` variables outside its clause, and whose deleted input
clauses contain one of `t ≤ n / 2¹⁹⁷` variables, adds `2^Ω(n / 2^(3t))` clauses. -/
def Random3XorMixedDeletion : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (m : ℕ) (e : Fin m ≃ XorKept ω),
      2 ^ (2 ^ 30 * M / 4) * (univ.filter fun rhs : XorKept ω → Bool =>
        ¬ LowerBoundXorMixedDeletion (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545)).card ≤
          2 ^ m).card : ℝ)

open Classical in
/-- **Theorem 5, every right-hand side.** For every `ε > 0` and all large `M`, at least a
`1 − ε` fraction of the samples (`n = 3·2³⁰·M`) has, for every right-hand side that makes the
system unsatisfiable, `LowerBoundXorMixedDeletion` at exponent `⌊n / 2⁵⁴⁵⌋`: every DSR⁻
refutation each of whose witnesses is a partial assignment or moves at most `n / 2¹⁹⁷` variables
outside its clause, and whose deleted input clauses contain one of `t ≤ n / 2¹⁹⁷` variables (or
which deletes `t ≤ n / 2¹⁹⁷` input clauses), adds `2^Ω(n / 2^(3t))` clauses. This is
`Random3XorMixedDeletion` without the restriction to random right-hand sides. -/
def Random3XorMixedDeletionEveryRhs : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat →
        LowerBoundXorMixedDeletion (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

open Classical in
/-- **Theorem 5, DPR⁻, every right-hand side.** As `Random3XorSPRDeletion`, for DPR⁻ (PR
witnesses of any width): for every right-hand side that makes the system unsatisfiable, a DPR⁻
refutation whose deleted input clauses contain one of `t ≤ n / 2¹⁹⁷` variables, or which deletes
`t ≤ n / 2¹⁹⁷` input clauses, adds `2^Ω(n / 2^(3t))` clauses. -/
def Random3XorPRDeletionEveryRhs : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat → ∀ E, DRefutes .PR (layeredXor ω rhs e).cnf E →
      (∀ Z : Finset (Fin (2 ^ 30 * M * 3)), Z.card ≤ 2 ^ 30 * M * 3 / 2 ^ 197 →
        (∀ C ∈ deletedInput (layeredXor ω rhs e).cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
          2 ^ (2 ^ 30 * M * 3 / 2 ^ 545) ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
      ((deletedInput (layeredXor ω rhs e).cnf E).card ≤ 2 ^ 30 * M * 3 / 2 ^ 197 →
        2 ^ (2 ^ 30 * M * 3 / 2 ^ 545) ≤
          2 * eliminationBlowup 24 (3 * (deletedInput (layeredXor ω rhs e).cnf E).card)
            (additions E))).card : ℝ)

open Classical in
/-- **Theorem 5, witnesses reading few variables, every right-hand side.** As
`Random3XorMixedDeletionEveryRhs`, with `LowerBoundXorMixedReadsDeletion`: each witness may also
be any substitution that reads at most `n / 2³⁰` variables. -/
def Random3XorMixedReadsDeletionEveryRhs : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat →
        LowerBoundXorMixedReadsDeletion (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

open Classical in
/-- **Theorem 5, DSR⁻, arbitrary substitution witnesses, every right-hand side** (Theorem 1's
constant). Let `d` be the constant of **Theorem 1** (`IsXorConstant d`). For every `ε > 0` and all
large `M`, at least a `1 − ε` fraction of the samples of the random 3-XOR model on
`n = 3·2³⁰·M` variables has, for every right-hand side that makes the system unsatisfiable: every
DSR⁻ refutation (witnesses: arbitrary substitutions — renaming, identifying, negating or fixing
any number of variables) whose deleted input clauses contain one of `t ≤ n/d` variables (or which
deletes `t ≤ n/d` input clauses) adds `2^Ω(n/d)` clauses, `2^⌊n/d⌋ ≤ 2 · E(24, 3t, additions)`.
The exponent and the range of `t` use Theorem 1's constant `d` (astronomically large), not
Theorem 5's `2⁵⁴⁵` / `2¹⁹⁷`; Table 1 displays only `2^Ω(n)`. -/
def Random3XorSRDeletionEveryRhs : Prop := ∀ d, IsXorConstant d → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat → ∀ E, DRefutes .SR (layeredXor ω rhs e).cnf E →
      (∀ Z : Finset (Fin (2 ^ 30 * M * 3)), Z.card ≤ 2 ^ 30 * M * 3 / d →
        (∀ C ∈ deletedInput (layeredXor ω rhs e).cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
          2 ^ (2 ^ 30 * M * 3 / d) ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
      ((deletedInput (layeredXor ω rhs e).cnf E).card ≤ 2 ^ 30 * M * 3 / d →
        2 ^ (2 ^ 30 * M * 3 / d) ≤
          2 * eliminationBlowup 24 (3 * (deletedInput (layeredXor ω rhs e).cnf E).card)
            (additions E))).card : ℝ)

/-! ### In-place extended resolution with bounded definitions (Corollary 12) -/

open Classical in
/-- **Corollary 12.** For `P ≥ 8`, every `ε > 0` and all large `N`: simple regular formulas
exist, and at least a `1 − ε` fraction of them is unsatisfiable and has
`LowerBoundInPlaceBoundedDefinitions`: any pool, any number of spare variables, arbitrary
deletion, and every definition, read as a function of the starting variables, depends on at most
`s` of them, or has `𝔽₂`-degree at most `s`, or depth at most `log₂ s`. -/
def RandomRegular3CnfInPlaceBoundedLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundInPlaceBoundedDefinitions P N F).card : ℝ)

open Classical in
/-- **Corollary 12, multiplicative depth.** For `P ≥ 8`, every `ε > 0` and all large `N`:
simple regular formulas exist, and at least a `1 − ε` fraction of them is unsatisfiable and has
`LowerBoundInPlaceMulDepth`: in-place extended resolution with arbitrary deletion, any number of
affine definitions, and definitions of multiplicative depth `≤ d`. For constant `d` the bound is
`2^Ω(n)`. -/
def RandomRegular3CnfInPlaceMulDepthLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundInPlaceMulDepth P N F).card : ℝ)

/-! ### Corollary 12, mixed definitions -/

open Classical in
/-- **Corollary 12, mixed definitions.** For `P ≥ 8`, every `ε > 0` and all large `N`: simple
regular formulas exist, and at least a `1 − ε` fraction of them is unsatisfiable and satisfies
`LowerBoundInPlaceMixed`. -/
def RandomRegular3CnfInPlaceMixedLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundInPlaceMixed P N F).card : ℝ)

/-! ### Separation from 3-XOR (Proposition 13) -/

open Classical in
/-- **Proposition 13.** For `P ≥ 8`, every `ε > 0` and all large `N`: simple regular formulas
exist, and at least a `1 − ε` fraction of them is unsatisfiable and satisfies: for every number
`s` of spare names, every `1 ≤ d` with `8d ≤ D`, and every `KRun` from `F` (read over `3N + s`
names, the spare names meaning `false`) reaching `⊥` in `k` steps in which, after every RUP line,
at most `t` eliminated names occur and at most `M` clauses are present,
`exp (⌊D/4d⌋ / (2 C_P^d)) ≤ 2|F| + k ((2(3N + s) + 1) (3M)^(2^t) + 1)`. -/
def RandomRegular3CnfProjectedLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ (s d t M k : ℕ) (B : CNF (N * 3 + s) → List (Fin (N * 3 + s)) → Prop)
          (Γ : CNF (N * 3 + s)) (T : List (Fin (N * 3 + s)))
          (Φ : (Fin (N * 3) → Bool) → Fin (N * 3 + s) → Bool),
          1 ≤ d → 8 * d ≤ boundedERDegree P N →
          (∀ Γ T, B Γ T → (T.toFinset.filter (Occurs Γ)).card ≤ t ∧ Γ.card ≤ M) →
          KRun d B (embed (Nat.le_add_right (N * 3) s) F) padFalse Γ T Φ k →
          (∅ : Clause (N * 3 + s)) ∈ Γ →
          Real.exp (((boundedERDegree P N / (4 * d) : ℕ) : ℝ) /
              (2 * ((boundedERBase P : ℕ) : ℝ) ^ d)) ≤
            ((2 * F.card + k * ((2 * (N * 3 + s) + 1) * (3 * M) ^ 2 ^ t + 1) : ℕ) : ℝ)).card : ℝ)

/-- **Proposition 13, the 3-XOR refutation.** In-place extended resolution with affine definitions
only (`InPlaceERAffine`, in-place Gaussian elimination) is a `KRun` at `d = 1` that eliminates
no name, from any start `Φ₀` whose meanings have `𝔽₂`-degree `≤ 1`. -/
def AffineKRun : Prop := ∀ (m n : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ)
    (Φ₀ : (Fin m → Bool) → Fin n → Bool), (∀ i, F2DegreeLE 1 fun v => if Φ₀ v i then 1 else 0) →
  InPlaceERAffine X F Γ k → ∃ Φ, KRun 1 (fun _ T => T = []) F Φ₀ Γ [] Φ k

/-! ### Weighted DRAT⁻ (Proposition 14) -/

open Classical in
/-- **Proposition 14.** For `P ≥ 8`, every `ε > 0` and all large `N`: simple regular formulas
exist, and at least a `1 − ε` fraction of them is unsatisfiable and has
`LowerBoundWeightedDRAT` (RAT lines of any width). -/
def RandomRegular3CnfWeightedDRATLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundWeightedDRAT P N F).card : ℝ)

/-- **A labelled run is an in-place extended resolution run** (labels only restrict). -/
def InPlaceERLabelledSound : Prop := ∀ (n : ℕ) (α : Type) (ι : Fin n → α)
  (κ : (Bool → Bool → Bool) → α → α → α) (ok : α → Prop) (X : Finset (Fin n)) (F Γ : CNF n)
  (lab : Fin n → α) (k : ℕ), InPlaceERLabelled ι κ ok X F Γ lab k → InPlaceER X F Γ k

/-- **Every in-place extended resolution run is labelled by the functions of its
definitions**: with no restriction, the labelled runs are the in-place runs. -/
def InPlaceERLabelledComplete : Prop := ∀ (n : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ),
  InPlaceER X F Γ k →
    ∃ φ : Fin n → (Fin n → Bool) → Bool, InPlaceERLabelled (fun x v => v x)
      (fun g f₁ f₂ v => g (f₁ v) (f₂ v)) (fun _ => True) X F Γ φ k

/-- **XOR definitions have degree one** (the end of Corollary 12): every in-place run whose
definitions all use affine gates satisfies the degree restriction with `s = 1`. -/
def AffineInPlaceDegreeOne : Prop := ∀ (n : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ),
  InPlaceERAffine X F Γ k → InPlaceERDegreeAtMost 1 X F Γ k

/-- **The exponent `boundedERDegree P N` is linear in `n = 3N`.** -/
def BoundedERDegreeLinear : Prop := ∀ P N : ℕ, 1 ≤ P →
  N * 3 < (boundedERDegree P N + 1) * (28 * (108 * P) ^ (4 * P + 1))

/-! ### Resolution over polynomials of degree `r` (supporting, not in the paper) -/

open Classical in
/-- **Supporting (not in the paper): resolution over polynomials of degree `r`.** For `P ≥ 8`, every
`ε > 0` and all large `N`: simple regular formulas exist, and at least a `1 − ε` fraction of
them is unsatisfiable and has `LowerBoundResPC`: `2^Ω(n)` lines for every constant `r`. -/
def RandomRegular3CnfResPCLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundResPC P N F).card : ℝ)

/-! ### Extended resolution with low-degree proxies -/

open Classical in
/-- **Supporting (not in the paper): extended resolution with low-degree proxies.** For `P ≥ 8`, every `ε > 0` and all large
`N`: simple regular formulas exist, and at least a `1 − ε` fraction of them is unsatisfiable and
has `LowerBoundERProxy`. -/
def RandomRegular3CnfERProxyLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundERProxy P N F).card : ℝ)

/-- **Supporting (not in the paper): exact low-degree solutions are proxies**, for every `c`. -/
def ExactIsProxy : Prop := ∀ (n N d c : ℕ) (h : n ≤ N) (F : CNF n) (E : List (ERStep N)),
  ERDegExact d h E → ERProxy d c h F E

/-- **Supporting (not in the paper): proxies are more general than exact solutions.** For every `m`
there is a run of `m + 2` definitions on `m + 3` input variables, over a formula with one clause,
with a proxy of degree `2` modulo degree `0`, whose definitions have an exact solution, and in every
exact solution some extension variable has `𝔽₂`-degree greater than `m + 2`. -/
def ProxyStrict : Prop := ∀ m : ℕ, ∃ (N : ℕ) (h : m + 3 ≤ N) (F : CNF (m + 3))
  (E : List (ERStep N)) (i : Fin N), F.card = 1 ∧ ERProxy 2 0 h F E ∧
    (∃ Ψ : (Fin (m + 3) → Bool) → Fin N → Bool, (∀ v j, Ψ v (Fin.castLE h j) = v j) ∧
      ∀ z a b, ERStep.ext z a b ∈ E → extViol Ψ z a b = 0) ∧
    ∀ Ψ : (Fin (m + 3) → Bool) → Fin N → Bool, (∀ v j, Ψ v (Fin.castLE h j) = v j) →
      (∀ z a b, ERStep.ext z a b ∈ E → extViol Ψ z a b = 0) →
        ¬ F2DegreeLE (m + 2) fun v => if Ψ v i then 1 else 0

/-! ### Extension variables hosted in the input (supporting, not in the paper) -/

/-- **Supporting (not in the paper): evacuate and restore a variable inside DRAT⁻.** Let every
variable occur in `F`.
(1) *Evacuate*: `x` occurs in no clause of `DP_x(Γ)`, and every DRAT⁻ derivation from
`DP_x(Γ)` extends to one from `Γ` with `|R| + |Γ_x|` more steps (`R` the resolvents, `Γ_x` the
clauses of `x`, none a tautology). (2) *Restore*: if `x` occurs in no clause of `Δ` and `Δ`
contains the resolvents of `P` (clauses with `x`) and `N` (clauses with `x̄`), every DRAT⁻
derivation from `Δ ∪ P ∪ N` extends to one from `Δ` with `|P| + |N|` more steps. -/
def EvacuateRestore : Prop := ∀ (n : ℕ) (F : CNF n), (∀ x, Occurs F x) →
  (∀ (Γ : CNF n) (x : Fin n), (∀ C ∈ Γ, x ∈ clauseVars C → ¬ Taut C) →
    (∀ C ∈ davisPutnam x Γ, x ∉ clauseVars C) ∧
    ∀ E, DRefutesFrom .RAT F (davisPutnam x Γ) E → ∃ E', DRefutesFrom .RAT F Γ E' ∧
      E'.length = E.length +
        ((resolventsOn (clausesWith Γ (x, true)) (clausesWith Γ (x, false)) x).card +
          (clausesOf Γ x).card)) ∧
  (∀ (Δ P N : CNF n) (x : Fin n), (∀ A ∈ P, (x, true) ∈ A ∧ ¬ Taut A) →
    (∀ B ∈ N, (x, false) ∈ B ∧ ¬ Taut B) → (∀ C ∈ Δ, x ∉ clauseVars C) →
    resolventsOn P N x ⊆ Δ → ∀ E, DRefutesFrom .RAT F (Δ ∪ P ∪ N) E →
      ∃ E', DRefutesFrom .RAT F Δ E' ∧ E'.length = E.length + (P.card + N.card))

/-- **Supporting (not in the paper): hosting with fixed hosts.** A hosted extended resolution
refutation of `F` (every
variable occurring, no tautology) with `s` events gives a DRAT⁻ refutation of `F` on its own
`n` variables with at most `s·(M² + 3M + 3)` steps, `M = |F| + 3s`. -/
def HostingSimulation : Prop := ∀ (n N : ℕ) (h : n ≤ N) (host : Fin N → Fin n) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ (Γ : CNF N) (L : Finset (Fin N)) (s : ℕ),
    HostedRun h host (embed h F) Γ L s → (∅ : Clause N) ∈ Γ →
      ∃ E, DRefutes .RAT F E ∧
        E.length ≤ s * ((F.card + 3 * s) ^ 2 + 3 * (F.card + 3 * s) + 3)

/-- **Supporting (not in the paper): DRAT⁻ polynomially simulates hosted extended resolution**
(fixed hosts). -/
def HostedERInDRAT : Prop := ∃ q : ℕ → ℕ, Poly q ∧ ∀ (n N : ℕ) (h : n ≤ N)
  (host : Fin N → Fin n) (F : CNF n), (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    ∀ (Γ : CNF N) (L : Finset (Fin N)) (s : ℕ), HostedRun h host (embed h F) Γ L s →
      (∅ : Clause N) ∈ Γ → ∃ E, DRefutes .RAT F E ∧ E.length ≤ q (F.card + s)

/-- **Supporting (not in the paper): the limit of hosting.** Along a hosted run, the hosts of two
distinct extension variables
in use never occur in a common current clause, and at most `n` extension variables are in use
at once. -/
def HostingLimit : Prop := ∀ (n N : ℕ) (h : n ≤ N) (host : Fin N → Fin n) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ (Γ : CNF N) (L : Finset (Fin N)) (s : ℕ),
    HostedRun h host (embed h F) Γ L s →
      (∀ z ∈ L, ∀ z' ∈ L, z ≠ z' → ∀ C ∈ Γ,
        ¬ (Fin.castLE h (host z) ∈ clauseVars C ∧ Fin.castLE h (host z') ∈ clauseVars C)) ∧
      L.card ≤ n

/-- **Supporting (not in the paper): hosted extended resolution, with rehosting.** A hosted
extended resolution refutation of `F` (every
variable occurring, no tautology) with hosts on the input variables and `s` events (lines,
extensions, changes of host, retirements, deletions) gives a DRAT⁻ refutation of `F` on its own
`n` variables with at most `2s·(M² + 3M + 3)` steps, `M = |F| + 3s`. -/
def HostedInDRAT : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    ∀ (Γ : CNF N) (L : Finset (Fin N)) (host : Fin N → Fin n) (s : ℕ),
      Hosted h (embed h F) Γ L host s → (∅ : Clause N) ∈ Γ →
        ∃ E, DRefutes .RAT F E ∧
          E.length ≤ 2 * s * ((F.card + 3 * s) ^ 2 + 3 * (F.card + 3 * s) + 3)

/-- **Supporting (not in the paper): hosted extended resolution, with rehosting**: at most
`42·(|F| + s + 1)³` steps. -/
def HostedInDRATCubic : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    ∀ (Γ : CNF N) (L : Finset (Fin N)) (host : Fin N → Fin n) (s : ℕ),
      Hosted h (embed h F) Γ L host s → (∅ : Clause N) ∈ Γ →
        ∃ E, DRefutes .RAT F E ∧ E.length ≤ 42 * (F.card + s + 1) ^ 3

/-- **Supporting (not in the paper): hosts on the input variables and the two spare variables.**
The hosts range over the `n`
input variables and the variables `n`, `n + 1`, which occur nowhere in `F`; extension variables
are `≥ n + 2`. A hosted refutation with `s` events gives a DRAT⁻ refutation of `F` on its own
`n` variables with at most `elimBound |F| (elimBound |F| (2s·(M² + 3M + 3)))` steps,
`M = |F| + 3s` (the spare variables are removed as in Theorem 7(b)). -/
def SpareHostedInDRAT : Prop := ∀ (n N : ℕ) (h : n + 2 ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    ∀ (Γ : CNF N) (L : Finset (Fin N)) (host : Fin N → Fin (n + 2)) (s : ℕ),
      Hosted h (embed ((Nat.le_add_right n 2).trans h) F) Γ L host s → (∅ : Clause N) ∈ Γ →
        ∃ E, DRefutes .RAT F E ∧ E.length ≤ elimBound F.card (elimBound F.card
          (2 * s * ((F.card + 3 * s) ^ 2 + 3 * (F.card + 3 * s) + 3)))

/-- **Supporting (not in the paper): hosts can be found greedily.** An extended resolution
refutation of `F` with room before every event is hosted after greedy rehosting (at most `n`
moves per event), so it gives a DRAT⁻ refutation of `F` on its own `n` variables with at most
`2s'·(M² + 3M + 3)` steps, `s' = (n + 1)s`, `M = |F| + 3s'`. -/
def RoomyERInDRAT : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ (Γ : CNF N) (L : Finset (Fin N)) (s : ℕ),
    RoomyER h (embed h F) Γ L s → (∅ : Clause N) ∈ Γ →
      ∃ E, DRefutes .RAT F E ∧ E.length ≤ 2 * ((n + 1) * s) *
        ((F.card + 3 * ((n + 1) * s)) ^ 2 + 3 * (F.card + 3 * ((n + 1) * s)) + 3)

/-- **Supporting (not in the paper): room from bounded occurrences.** If every input variable occurs
in at most `Δ` clauses of `Γ`, every clause of `Γ` has at most `w` variables, `|U| ≤ w`, `m` clauses
of `Γ` contain an extension variable, and `(Δw + 1)·|L| + w·(m + 1) < n`, then there is room for
`U`. -/
def RoomOfBoundedOccurrence : Prop := ∀ (n N : ℕ) (h : n ≤ N) (Γ : CNF N)
  (L : Finset (Fin N)) (U : Finset (Fin n)) (Δ w m : ℕ),
  (∀ x : Fin n, (Γ.filter fun C => Fin.castLE h x ∈ clauseVars C).card ≤ Δ) →
  (∀ C ∈ Γ, (clauseVars C).card ≤ w) → U.card ≤ w →
  (Γ.filter fun C => ∃ v ∈ clauseVars C, n ≤ v.val).card = m →
  (Δ * w + 1) * L.card + w * (m + 1) < n → RoomFor h Γ L U

/-! ### The barrier (Section 8) -/

/-- **The barrier.** If DRAT⁻ refutations of random regular 3-CNF formulas need superpolynomial
size, then either DRAT⁻ does not polynomially simulate extended resolution, or extended
resolution refutations of random regular 3-CNF formulas need superpolynomial size. -/
def Barrier : Prop := ∀ P : ℕ, 1 ≤ P →
  RegularSuperpoly P (fun _ F b => DratLong F b) →
    (¬ ∃ q, Poly q ∧ DratSimulatesER q) ∨ RegularSuperpoly P (fun _ F b => ERLong F b)

/-! ### Soundness of the comparison systems

The three systems of Proposition 11(a) refute only unsatisfiable formulas. With these, an upper
bound in `EasyXor` is a refutation of an unsatisfiable formula, and the answers below compare
refutations of the same unsatisfiable formulas. -/

/-- **LK is sound.** If the sequent calculus refutes `F` (a proof from the clauses of `F` that
contains the empty sequent), then `F` is unsatisfiable. -/
def LKSound : Prop := ∀ (n : ℕ) (F : CNF n) (L : List (Sequent n)), LKRefutes F L → Unsat F

/-- **Extended resolution is sound.** If textbook extended resolution refutes `F` read over any
`N ≥ n` variables, then `F` is unsatisfiable. -/
def ERSound : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n) (E : List (ERStep N)),
  ERRefutes (embed h F) E → Unsat F

/-- **Tree-like Res(⊕) is sound.** If the empty linear clause has a tree-like Res(⊕) derivation
from `F`, of any size `s`, then `F` is unsatisfiable. -/
def TreeResLinSound : Prop := ∀ (n : ℕ) (F : CNF n) (s : ℕ), TreeResLin F ∅ s → Unsat F

/-! ### Answers to the questions of Buss and Thapen

The paper answers two questions of Buss and Thapen and reduces a third (Introduction): (1) does
SPR⁻ or SR⁻ simulate Frege systems; (2) do SPR⁻, DSPR⁻ or DSR⁻ refute all unsatisfiable 3-XOR
systems in polynomial size; (3) does DRAT⁻ simulate extended resolution. The two statements below answer
(1) and the half of (2) without deletion; they are consequences of Theorem 1
(`Random3XorLowerBounds`), Proposition 11(a) (`Random3XorUpperBounds`) and the soundness of LK.
LK is the sequent calculus with cut of `Definitions/OtherSystems.lean`. The same answer for a
Frege system is `SRDoesNotSimulateFrege`, in the last section of this file. Both apply the
polynomial to the size of the LK or Frege refutation alone; the same answers with the polynomial
applied to `n + |F| + s`, the size measure of the simulation statements, are
`SRDoesNotSimulateLKStrong`, `SRDoesNotSimulateFregeStrong`, `NoRuleSimulatesLK` and
`NoRuleSimulatesFrege`, after `SRDoesNotSimulateFrege`.

The answers about the systems with deletion are statements above, not repeated here.
**Question 2, deletion half:** `Xor3PolynomialDRAT` (Theorem 6): every unsatisfiable 3-XOR system
in which each variable occurs has a refutation of polynomial size in DRAT⁻, DSPR⁻, DPR⁻ and
DSR⁻, and `Xor3PolynomialDBC` gives the same for DBC⁻. **Question 3:** `DratSimulatesERIffInPlace`
(Corollary 8): on formulas in which every variable occurs, DRAT⁻ polynomially simulates extended
resolution if and only if in-place extended resolution on the formula's own variables does. -/

/-- **Question 1: SR⁻ does not polynomially simulate LK.** For every polynomial bound `q` there
is an unsatisfiable 3-XOR system `X` in which every variable occurs, with an LK refutation `L`,
such that every refutation of `X.cnf` in BC⁻, RAT⁻, SPR⁻, PR⁻ or SR⁻ has more than `q(lkSize L)`
lines. -/
def SRDoesNotSimulateLK : Prop := ∀ q : ℕ → ℕ, Poly q →
  ∃ (n m : ℕ) (X : Xor3 n m) (L : List (Sequent n)),
    X.Unsat ∧ Unsat X.cnf ∧ (∀ x, Occurs X.cnf x) ∧ LKRefutes X.cnf L ∧
    ∀ (R : Rule) (E : List (Clause n)), Refutes R X.cnf E → q (lkSize L) < E.length

/-- **Question 2, without deletion: no polynomial refutations of 3-XOR systems.** For each of
the five rules `R` (in particular for SPR and SR), there is no polynomial bound `q` such that
every unsatisfiable 3-XOR system in which every variable occurs has a refutation in `R⁻` with at most
`q(|F|)` lines, `F` its CNF. -/
def SPRNotPolyOn3Xor : Prop := ∀ R : Rule, ¬ ∃ q : ℕ → ℕ, Poly q ∧
  ∀ (n m : ℕ) (X : Xor3 n m), X.Unsat → (∀ x, Occurs X.cnf x) →
    ∃ L, Refutes R X.cnf L ∧ L.length ≤ q X.cnf.card

/-! ### A Frege system (Proposition 11(a) and question 1, for Frege)

The Frege system is the propositional calculus of Shoenfield, defined in
`Definitions/Frege.lean`: connectives `¬` and `∨`, the axiom scheme `¬A ∨ A`, and the rules of
expansion, contraction, associativity and cut. A refutation of a CNF formula is a derivation from
its clauses that contains a formula and its negation; size is the number of symbols. The rules
are sound and implicationally complete (`FregeRulesSound`, `FregeImplicationallyComplete`). -/

/-- **The rules of the Frege system are sound.** If a formula follows by one rule from premises
that hold under an assignment, it holds under that assignment. -/
def FregeRulesSound : Prop := ∀ (n : ℕ) (v : Fin n → Bool) (ps : List (FregeFm n))
  (A : FregeFm n), FregeRule ps A → (∀ P ∈ ps, P.Holds v) → A.Holds v

/-- **The Frege system is implicationally complete.** If every assignment that satisfies all
formulas of the list `As` satisfies `B`, then `B` has a derivation from the hypotheses `As`. With
`FregeRulesSound`, the system is a Frege system in the sense of Cook and Reckhow. -/
def FregeImplicationallyComplete : Prop := ∀ (n : ℕ) (As : List (FregeFm n)) (B : FregeFm n),
  (∀ v : Fin n → Bool, (∀ A ∈ As, A.Holds v) → B.Holds v) →
    ∃ π, FregeDerivation (fun A => A ∈ As) π ∧ B ∈ π

/-- **The Frege system is sound.** A CNF formula with a Frege refutation is unsatisfiable. -/
def FregeSound : Prop := ∀ (n : ℕ) (F : CNF n) (π : List (FregeFm n)),
  FregeRefutes F π → Unsat F

/-- **The Frege system simulates the sequent calculus with cut.** If no clause of `F` is empty,
an LK refutation of `F` with `s` symbols gives a Frege refutation of `F` with at most
`200000·s⁴` symbols. -/
def FregeSimulatesLK : Prop := ∀ (n : ℕ) (F : CNF n) (L : List (Sequent n)),
  (∅ : Clause n) ∉ F → LKRefutes F L →
    ∃ π, FregeRefutes F π ∧ fregeSize π ≤ 200000 * lkSize L ^ 4

open Classical in
/-- **Proposition 11(a), for Frege.** With high probability, for every choice of right-hand
sides, if the random 3-XOR system on `n = 3·2³⁰·M` variables is unsatisfiable then it has a Frege
refutation with at most `200000·(66000 n³(⌊log₂ n⌋ + 2))⁴` symbols. -/
def Random3XorFregeUpperBound : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤
    ((univ.filter fun ω : XorSample (2 ^ 30 * M) =>
      ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat →
        ∃ π, FregeRefutes (layeredXor ω rhs e).cnf π ∧ fregeSize π ≤
          200000 * (66000 * (2 ^ 30 * M * 3) ^ 3 * (Nat.log 2 (2 ^ 30 * M * 3) + 2)) ^ 4).card : ℝ)

/-- **Question 1, for Frege: SR⁻ does not polynomially simulate the Frege system.** For every
polynomial bound `q` there is an unsatisfiable 3-XOR system `X` in which every variable occurs,
with a Frege refutation `π`, such that every refutation of `X.cnf` in BC⁻, RAT⁻, SPR⁻, PR⁻ or
SR⁻ has more than `q(fregeSize π)` lines. -/
def SRDoesNotSimulateFrege : Prop := ∀ q : ℕ → ℕ, Poly q →
  ∃ (n m : ℕ) (X : Xor3 n m) (π : List (FregeFm n)),
    X.Unsat ∧ Unsat X.cnf ∧ (∀ x, Occurs X.cnf x) ∧ FregeRefutes X.cnf π ∧
    ∀ (R : Rule) (E : List (Clause n)), Refutes R X.cnf E → q (fregeSize π) < E.length

/-! ### Question 1 in the size measure of the simulations

The simulations of this file (`DRATSimulatesDSR`, `DratSimulatesER`) bound the size of the
simulating refutation by a polynomial in `n + |F| + s`: the number of variables, the number of
clauses and the size of the simulated refutation, for formulas `F` without tautology in which
every variable occurs. `SRDoesNotSimulateLK` and `SRDoesNotSimulateFrege` above apply the
polynomial to the size `s` alone. The four statements below use `n + |F| + s`. The first two
give the witness; the last two are the negations of the simulation statements in that form. -/

/-- **Question 1 with the bound `q(n + |F| + s)`, for LK.** For every polynomial bound `q` there
is an unsatisfiable 3-XOR system `X` on `n` variables, without tautology in its CNF and in which
every variable occurs, with an LK refutation `L`, such that every refutation of `X.cnf` in BC⁻,
RAT⁻, SPR⁻, PR⁻ or SR⁻ has more than `q(n + |X.cnf| + lkSize L)` lines. -/
def SRDoesNotSimulateLKStrong : Prop := ∀ q : ℕ → ℕ, Poly q →
  ∃ (n m : ℕ) (X : Xor3 n m) (L : List (Sequent n)),
    X.Unsat ∧ Unsat X.cnf ∧ (∀ C ∈ X.cnf, ¬ Taut C) ∧ (∀ x, Occurs X.cnf x) ∧ LKRefutes X.cnf L ∧
    ∀ (R : Rule) (E : List (Clause n)), Refutes R X.cnf E →
      q (n + X.cnf.card + lkSize L) < E.length

/-- **Question 1 with the bound `q(n + |F| + s)`, for Frege.** For every polynomial bound `q`
there is an unsatisfiable 3-XOR system `X` on `n` variables, without tautology in its CNF and in
which every variable occurs, with a Frege refutation `π`, such that every refutation of `X.cnf`
in BC⁻, RAT⁻, SPR⁻, PR⁻ or SR⁻ has more than `q(n + |X.cnf| + fregeSize π)` lines. -/
def SRDoesNotSimulateFregeStrong : Prop := ∀ q : ℕ → ℕ, Poly q →
  ∃ (n m : ℕ) (X : Xor3 n m) (π : List (FregeFm n)),
    X.Unsat ∧ Unsat X.cnf ∧ (∀ C ∈ X.cnf, ¬ Taut C) ∧ (∀ x, Occurs X.cnf x) ∧
    FregeRefutes X.cnf π ∧
    ∀ (R : Rule) (E : List (Clause n)), Refutes R X.cnf E →
      q (n + X.cnf.card + fregeSize π) < E.length

/-- **None of the five rules polynomially simulates LK.** For each rule `R` among BC, RAT, SPR,
PR and SR there is no polynomial bound `q` such that, for every CNF `F` on `n` variables without
tautology and in which every variable occurs, every LK refutation `L` of `F` gives a refutation
of `F` in `R⁻` with at most `q(n + |F| + lkSize L)` lines. -/
def NoRuleSimulatesLK : Prop := ∀ R : Rule, ¬ ∃ q : ℕ → ℕ, Poly q ∧
  ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    ∀ L, LKRefutes F L → ∃ E, Refutes R F E ∧ E.length ≤ q (n + F.card + lkSize L)

/-- **None of the five rules polynomially simulates the Frege system.** For each rule `R` among
BC, RAT, SPR, PR and SR there is no polynomial bound `q` such that, for every CNF `F` on `n`
variables without tautology and in which every variable occurs, every Frege refutation `π` of `F`
gives a refutation of `F` in `R⁻` with at most `q(n + |F| + fregeSize π)` lines. -/
def NoRuleSimulatesFrege : Prop := ∀ R : Rule, ¬ ∃ q : ℕ → ℕ, Poly q ∧
  ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) →
    ∀ π, FregeRefutes F π → ∃ E, Refutes R F E ∧ E.length ≤ q (n + F.card + fregeSize π)

/-! ### The closed form of the elimination loss (Theorems 4(a) and 5) -/

/-- **Closed form of `eliminationBlowup`.** `5·(E^r_k(s) + r + 1) ≤ (5(s + r + 1))^(2^k)`; hence
a bound `2^b ≤ 2·E^r_k(s)`, as in Theorems 4(a) and 5, gives `2^b ≤ (5(s + r + 1))^(2^k)`. -/
def EliminationBlowupClosedForm : Prop := ∀ r k s : ℕ,
  5 * (eliminationBlowup r k s + r + 1) ≤ (5 * (s + r + 1)) ^ 2 ^ k ∧
  ∀ b : ℕ, 2 ^ b ≤ 2 * eliminationBlowup r k s → 2 ^ b ≤ (5 * (s + r + 1)) ^ 2 ^ k

end Redundancy
