# Lower bounds for substitution redundancy and in-place extended resolution: Lean proofs

This directory is the Lean 4 formalisation of the paper *Lower Bounds for Substitution Redundancy
and Equivalence with In-Place Extended Resolution*, which is `paper/paper.pdf` in the submission
(`../paper/paper.pdf` from here). Every numbered result of the paper is stated in Lean and
proved, with no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

Licence: MIT (see `LICENSE`). Author: Tristen Harr. To cite, see
[`CITATION.cff`](../../CITATION.cff) at the root of the repository.

## Requirements

* [elan](https://github.com/leanprover/elan), the Lean toolchain manager. It installs the Lean
  version named in `lean-toolchain` (`leanprover/lean4:v4.33.1`) on first use.
* Mathlib, pinned in `lake-manifest.json` to revision
  `0df444a360eaa60ab8c11dca51a86af692955474`; `lake` fetches it.

## Build and check

From the root of the submission:

```
cd lean && lake exe cache get && ./check.sh
```

`lake exe cache get` downloads Mathlib's build products. `./check.sh` then builds the library and
`Solution.lean`, prints the axioms of every theorem, and searches the sources for forbidden
tokens; it prints one `PASS` or `FAIL` line per check. The time of a cold build of the final sources was
not recorded. The last line of the output is expected to be

```
ALL CHECKS PASSED
```

`./check.sh --no-build` skips the build. The build log and the axiom report are written to
`check-build.log` and `check-axioms.log`.

## Where to look

* **The statements** are in `Statement.lean`, one `def … : Prop` per result, labelled with the
  paper's numbering; statements labelled *Supporting* are formalised but not claimed in the
  paper. They use only the definition files `Definitions/BussThapen.lean`,
  `Definitions/ExtendedResolution.lean`, `Definitions/OtherSystems.lean`, `Definitions/Frege.lean`
  (definitions from the literature) and `PaperDefinitions.lean` (definitions introduced in the paper). These files and
  `Statement.lean` import only Mathlib and one another, so they can be read without the proofs.
* **The proofs.** `Solution.lean` proves every statement (`theorem name : Statement := …`); the
  proofs are in `Redundancy/`, described module by module in `MODULES.md`.
* **`Challenge.lean`** states the same theorems with `sorry` as their proofs, for comparison
  tools (`comparator.json`). This is intentional: it is the only file that contains `sorry`, it
  is not part of the default build, and `check.sh` verifies that no other source file contains
  `sorry`. `lake build Challenge` builds it with one `declaration uses sorry` warning per theorem.
* **Independent checks.** `leanchecker.log` is the output of a fresh kernel replay of `Solution`
  (`lake env leanchecker --fresh Solution`: exit code 0, 1091 s), and `comparator.log` that of a
  Comparator run, accepted by both the nanoda and the Lean kernel. Both cover all 108 theorems
  and were run on the sources listed in `sources.sha256` (one sha256 per source file; the logs
  record the sha256 of that list). Comparator's sandbox, landrun, needs Linux; the run used
  `scripts/sandbox-landrun.sh`, a wrapper around macOS `sandbox-exec` that denies network access
  and file writes outside the build directory `.lake` and `/dev`, but does not restrict reads or
  execution.
* **`REFEREE.md`** maps every result of the paper to its statement in `Statement.lean`, its
  theorem in `Solution.lean` and the folder of its proof, and lists the supporting statements
  separately.
* `STATEMENT_NOTES.md` explains the modelling choices of the statements, `AXIOMS.md` records the
  axiom report, and `HYGIENE.md` describes what `check.sh` checks.

## The answers, formally

The answers to the questions of Buss and Thapen are statements of `Statement.lean` (section
*Answers to the questions of Buss and Thapen*), each proved in `Solution.lean`:

1. **`SRDoesNotSimulateLK`** (question 1): for every polynomial `q` there is an unsatisfiable
   3-XOR system, every variable occurring, with an LK refutation `L` such that every refutation in
   BC⁻, RAT⁻, SPR⁻, PR⁻ or SR⁻ has more than `q(lkSize L)` lines. LK is the sequent calculus
   with cut. **`SRDoesNotSimulateFrege`** is the same statement for a Frege system, the
   propositional calculus of Shoenfield (`Definitions/Frege.lean`: connectives `¬`, `∨`; axiom
   scheme `¬A ∨ A`; rules expansion, contraction, associativity, cut; a refutation is a
   derivation from the clauses that contains a formula and its negation; size is the number of
   symbols). It follows from **`FregeSimulatesLK`**: an LK refutation of `s` symbols of a CNF
   without the empty clause gives a Frege refutation of at most `200000·s⁴` symbols. The rules
   are sound (`FregeRulesSound`, `FregeSound`) and implicationally complete
   (`FregeImplicationallyComplete`: whatever follows semantically from a list of formulas has a
   derivation from them), so the calculus is a Frege system in the sense of Cook and Reckhow.
   These two statements apply `q` to the size of the LK or Frege refutation alone. The simulation
   statements of this library (`DRATSimulatesDSR`, `DratSimulatesER`) bound sizes by
   `q(n + |F| + s)`, for formulas without tautology in which every variable occurs. The answer in
   that form is **`NoRuleSimulatesFrege`**: for each of the five rules `R` there is no polynomial
   `q` such that, for every such `F` on `n` variables, every Frege refutation `π` of `F` gives a
   refutation of `F` in `R⁻` with at most `q(n + |F| + fregeSize π)` lines.
   **`NoRuleSimulatesLK`** is the same for LK. Their witnesses are
   **`SRDoesNotSimulateFregeStrong`** and **`SRDoesNotSimulateLKStrong`**: the statements
   `SRDoesNotSimulateFrege` and `SRDoesNotSimulateLK` with `q(n + |X.cnf| + s)` in place of
   `q(s)`, and with the added conclusion that `X.cnf` has no tautology.
2. **`SPRNotPolyOn3Xor`** (question 2, without deletion): for each of the five rules, no
   polynomial bounds the refutations of all unsatisfiable 3-XOR systems in the size of the
   formula. With deletion the answer is `Xor3PolynomialDRAT` and `Xor3PolynomialDBC`
   (Theorem 6): polynomial refutations in DBC⁻, …, DSR⁻.
3. **`DratSimulatesERIffInPlace`** (question 3, Corollary 8): DRAT⁻ polynomially simulates
   extended resolution if and only if in-place extended resolution on the formula's own
   variables does. The two systems are polynomially equivalent (`DRATToInPlace`,
   `InPlaceToDRAT`, Theorem 7), and DRAT⁻ polynomially simulates DSR⁻ (`DRATSimulatesDSR`), so
   the question is the same for DSR⁻ (`DsrSimulatesERIffDrat`). Equivalently (`DratSimulatesERIffUnpad`), DRAT⁻ converts
   refutations of a formula in which one variable is replaced by a chain of copies into
   refutations of the formula, at polynomial cost.

The comparison systems are sound: **`LKSound`**, **`ERSound`** and **`TreeResLinSound`** say that
LK, textbook extended resolution and tree-like Res(⊕) refute only unsatisfiable formulas. So a
skeptic needs to trust only the definitions in `Definitions/` and `PaperDefinitions.lean`, these
statements, and the Lean kernel. The proofs are in `Redundancy/Bridge/Answers.lean`,
`Redundancy/Bridge/NonSimulation.lean` and `Redundancy/Bridge/SystemSoundness.lean`.

## Layout

| Path | Content |
|---|---|
| `Definitions/BussThapen.lean` | Clauses, unit propagation, substitutions, the rules BC, RAT, SPR, PR, SR, refutations with and without deletion (Buss and Thapen). |
| `Definitions/ExtendedResolution.lean` | Resolution with weakening, extended resolution, and the measures of extension variables (support, `𝔽₂`-degree, depth). |
| `Definitions/OtherSystems.lean` | Tree-like Res(⊕) and the sequent calculus LK; also dag-like Res(⊕), RAT over Res(⊕) and semantic depth-three polynomial calculus over `𝔽₂`, used only by supporting statements. |
| `Definitions/Frege.lean` | A Frege system: Shoenfield's system, derivations from hypotheses, refutations of CNF formulas, size in symbols. |
| `Definitions/Examples.lean` | Checked examples for the definitions. |
| `PaperDefinitions.lean` | Definitions introduced in the paper: deletion regimes, the random models, in-place extended resolution, DNF-resolution and `Res(k)`, spare variables, Davis–Putnam elimination, chain padding, constants; also the definitions used only by supporting statements (hosted extended resolution, registers, `Res(PC_r)`). |
| `Statement.lean` | Every result, as a `def … : Prop`. |
| `Solution.lean` | The results, proved. |
| `Challenge.lean` | The results with `sorry` for the proofs; not built by default. |
| `Redundancy/` | The proofs. `Redundancy/Clausal/` connects the definitions of `Definitions/` with the library's faces of the cube, and `Redundancy/Bridge/` proves the statements of `Statement.lean`. |
| `scripts/PrintAxioms.lean` | `#print axioms` for the 108 theorems of `Solution.lean` and for 79 theorems of the library `Redundancy/` behind them (187 in all). The 79 include most, not all, of the library statements named in `REFEREE.md`, section 4; the paper itself names no library theorem. |
| `check.sh` | Builds and runs all checks. |
| `scripts/sandbox-landrun.sh` | The `sandbox-exec` wrapper used in place of landrun for the Comparator run on macOS. |
| `sources.sha256` | The sha256 of every source file at the time of the recorded checks. |

## What the theorems do and do not say

* **Random 3-XOR.** Six uniform permutations of `n = 3N` variables, each cut into `N`
  consecutive triples: `2n` equations, every variable in six of them. From every
  inclusion-minimal set of `1 ≤ j ≤ 4` triples on at most `2j` variables one triple is removed
  (chosen by `Classical.choose`). The probability is over the permutations; the right-hand sides
  are arbitrary.
* **Random regular 3-CNF.** The uniform distribution on 3-CNF formulas on `n = 3N` variables in
  which every clause has three distinct variables, every literal occurs in exactly `P` clauses,
  and there is no Berge cycle of length 2, 3 or 4. Equivalently, the configuration model
  conditioned on these properties. Nothing is proved about formulas with independent clauses.
* **Density.** Theorems 2, 3 and 4 need `P ≥ 4304`, that is clause density `2P/3 > 2869`;
  Proposition 11(b), Corollary 12 and Propositions 13 and 14 need `P ≥ 8`.
* **Constants** are explicit and far from optimal. "With high probability" means: for every
  `ε > 0` the fraction of good samples is at least `1 − ε` from some size on.
* **Deletion.** The lower bounds with deletion hold under the stated restrictions only. With
  unrestricted deletion the 3-XOR systems have polynomial DBC⁻ refutations (Theorem 6).
* **Theorem 9 and Proposition 17** are stated in the paper's form, with the rule of Buss and
  Thapen (`SpareVariablesLowerBoundSR`, `EliminateSpareVariableStrong`), and also for the
  permissive form of substitution redundancy, which contains Buss and Thapen's rule; on the two
  random models Theorem 9 is stated with Buss and Thapen's rules only. See `STATEMENT_NOTES.md`.
* **Proposition 11(b)** measures extension variables by the base variables they depend on, by
  their `𝔽₂`-degree as functions of the formula's variables, and by their nesting depth
  (`Definitions/ExtendedResolution.lean`); `STATEMENT_NOTES.md` states the conventions.
* **Released variables and deleted input clauses** (Theorems 4 and 5) are lower bounds under
  the stated restrictions only: far-apart released variables, a bounded core of deleted input
  clauses (regular 3-CNF); on 3-XOR, for every right-hand side, DSR⁻ whose witnesses are partial
  assignments (DPR⁻, DSPR⁻), move at most `n/2¹⁹⁷` variables outside their clause, or read at most
  `n/2³⁰` variables, with a bound that becomes void when about `log n` variables are released. DSR⁻
  with arbitrary substitution witnesses (renaming any number of variables onto any number) is also
  covered for every right-hand side, with the constant `d` of Theorem 1 (`IsXorConstant d`) in
  place of `2⁵⁴⁵` and `t ≤ n/d` (`Random3XorSRDeletionEveryRhs`); Table 1 displays only `2^Ω(n)`.
* **Theorem 16.** Part (a) is `DBCSimulatesDNFResolution` (DBC⁻ polynomially simulates
  DNF-resolution) and `DRATSimulatesDNFResolutionEveryFormula` (DRAT⁻ does); their bounds are
  polynomials by `DNFCostDBCPoly` and `DNFCostDRATPoly`, and nothing is assumed about the number
  of variables of the formula. The form `DRATSimulatesDNFResolution`, used in the proof, needs at
  least `2⌈log₂ N⌉` variables in the formula, `N` the number of lines; a formula on fewer
  variables is refuted by brute force (`BruteForceRefutation`). For `Res(k)`,
  `ResKIsDNFResolution` says that a `Res(k)` refutation with the rules written out
  (`ResKRefutes`) is a DNF-resolution refutation with the same lines, so DBC⁻ simulates `Res(k)`
  (`DBCSimulatesResK`); that `ResKRefutes` is the `Res(k)` of the literature is a reading of the
  definition. Part (b) is `FewPivotsToDNFResolution`. None of these says that DRAT⁻ or DBC⁻
  simulates extended resolution, which remains open.
* **Hosted extended resolution** (`HostedInDRATCubic` and the statements around it) is a
  supporting statement that is not in the paper. It needs every variable to occur in the formula
  and the hosting conditions at every step; `STATEMENT_NOTES.md` lists them.
* **Theorems 4(a) and 5 in closed form.** `EliminationBlowupClosedForm`:
  `5·(eliminationBlowup r k s + r + 1) ≤ (5(s + r + 1))^(2^k)`, so a bound
  `2^b ≤ 2·eliminationBlowup r k s` gives `2^b ≤ (5(s + r + 1))^(2^k)`.
* **Not formalised** (cited in the paper): that all Frege systems polynomially simulate one
  another, so that the upper bound in one Frege system holds in all; the
  equivalences of the deletion systems up to DPR⁻ due to Buss and Thapen.
