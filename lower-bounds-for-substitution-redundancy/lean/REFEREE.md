# Guide for referees

Paths are relative to the directory of this file; theorem numbers are those of the paper
(`../paper/paper.pdf`).

## 1. The definitions taken from the literature

`Definitions/BussThapen.lean` imports Mathlib only; `Definitions/ExtendedResolution.lean` and
`Definitions/OtherSystems.lean` import `Definitions/BussThapen.lean` only. They contain nothing
new. Each definition
carries its source; the redundancy rules are quoted from Buss and Thapen, *DRAT and Propagation
Redundancy Proofs Without New Variables* (LMCS 17(2:12), 2021), Section 1 (definition numbers
of the arXiv TeX, version 6). `Definitions/OtherSystems.lean` defines tree-like Res(⊕) and the
sequent calculus LK, used in Proposition 11(a); it also defines dag-like Res(⊕), RAT over
Res(⊕) and semantic depth-three polynomial calculus over `𝔽₂`, which occur only in supporting
statements that the paper does not claim (table 2b). `Definitions/Frege.lean` (imports
`Definitions/BussThapen.lean` only) defines a Frege system, the propositional calculus of
Shoenfield: formulas over `¬` and `∨`, the axiom scheme `¬A ∨ A`, the rules expansion,
contraction, associativity and cut, derivations from hypotheses as sequences of formulas
(`FregeDerivation`), derivations from the clauses of a CNF formula (`FregeProof`), refutations (a derivation containing a formula and its negation) and size in
symbols.

`Definitions/Examples.lean` contains small checked examples: unit propagation is sound; on two
variables, a blocked clause, a RAT clause that is not blocked, a clause that is neither, a RUP
clause and a non-RUP clause; a clause that is SPR but not RAT, one that is PR but not SPR, and
one that is SR but not PR (five variables, twelve clauses); each "not" is checked by `decide`
over all candidate witnesses, with a finite certificate that unit propagation fails
(`UPStuck`); a DRAT⁻ refutation. `Definitions/ExtendedResolution.lean` also defines the three
measures of extension variables used in Proposition 11(b).

## 2. The paper's definitions and the statements

`PaperDefinitions.lean` (imports Mathlib and the definition files only): the deletion regimes, the two random models, in-place
extended resolution, DNF-resolution and `Res(k)`, spare variables, Davis–Putnam elimination,
chain padding and collapsible lines, the explicit constants; also the definitions used only by
supporting statements (hosted extended resolution, registers, `Res(PC_r)`).
`Statement.lean` (imports Mathlib, the definition files and `PaperDefinitions.lean` only): one `def … : Prop` per result. `Solution.lean` proves each of
them (`theorem name : Statement := …`), and `Challenge.lean` states them with `sorry`.
`STATEMENT_NOTES.md` explains every modelling choice.

### 2a. Results of the paper

| Paper | `Statement.lean` | Proved in `Solution.lean` as | In words |
|---|---|---|---|
| Theorem 1, Theorem 3(a) and Theorem 9 on 3-XOR | `Random3XorLowerBounds` | `random3Xor_lowerBounds` | W.h.p. every unsatisfiable random 3-XOR system needs `2^Ω(n)` lines in SR⁻, also with deletion keeping the input subsumed and with spare variables. |
| Theorem 2, Theorem 3(a) and Theorem 9 on 3-CNF | `RandomRegular3CnfLowerBounds` | `randomRegular3Cnf_lowerBounds` | For `P ≥ 4304`, w.h.p. a random `2P`-regular 3-CNF is unsatisfiable and needs `2^Ω(n)` lines in SR⁻ (same regimes). |
| Theorem 3(b) for 3-XOR | `Random3XorImpliedDeletionLowerBounds` | `random3Xor_impliedDeletionLowerBounds` | Deleting only clauses implied by unit propagation: `2^Ω(n)` additions. |
| Theorem 3(b), (c) for 3-CNF | `RandomRegular3CnfDeletionLowerBounds` | `randomRegular3Cnf_deletionLowerBounds` | Implied deletions, or at most `(P−5)/2` deleted input clauses: `2^Ω(n)` additions. |
| Theorem 4(a), (b) | `RandomRegular3CnfFreedVariableLowerBounds` | `randomRegular3Cnf_releaseLowerBounds` | Released far-apart variables: the bound loses one squaring per released variable (a); linearly many released variables, each added clause reading at most one of them, in DPR⁻ (b). |
| Theorem 4(a), with up to `(P−5)/2` arbitrary deleted input clauses | `RandomRegular3CnfReleasedCoreLowerBounds` | `randomRegular3Cnf_releasedCoreLowerBounds` | Far-apart released variables next to a core of at most `dd` arbitrary deleted input clauses (`2dd + 5 ≤ P`): the bound of Theorem 4(a) still holds. |
| Theorem 4, discussion after it | `RandomRegular3CnfResidualUnsat` | `randomRegular3Cnf_residualUnsat` | W.h.p. the formula stays unsatisfiable after deleting every clause that meets any `⌊n/10⌋` variables (not a lower bound). |
| Theorem 5, every right-hand side | `Random3XorMixedDeletionEveryRhs` | `random3Xor_mixedDeletionEveryRhs` | For every right-hand side that makes the system unsatisfiable, a DSR⁻ refutation whose witnesses are partial assignments (in particular DPR⁻) or move at most `n/2¹⁹⁷` variables outside their clause, and whose deleted input clauses contain one of `t ≤ n/2¹⁹⁷` variables (or which deletes `t` input clauses), adds `2^Ω(n/2^(3t))` clauses. |
| Theorem 5, DPR⁻, every right-hand side | `Random3XorPRDeletionEveryRhs` | `random3Xor_prDeletionEveryRhs` | The same for DPR⁻ (PR witnesses of any width), stated with `DRefutes .PR`. |
| Theorem 5, witnesses reading few variables, every right-hand side | `Random3XorMixedReadsDeletionEveryRhs` | `random3Xor_mixedReadsDeletionEveryRhs` | The same when each witness may also be any substitution that reads at most `n/2³⁰` variables (it may rename or identify any number of variables onto those). |
| Theorem 5, DSR⁻, arbitrary witnesses, every right-hand side (Theorem 1's constant) | `Random3XorSRDeletionEveryRhs` | `random3Xor_srDeletionEveryRhs` | For every right-hand side that makes the system unsatisfiable, a DSR⁻ refutation with **arbitrary** substitution witnesses (renaming, identifying, negating or fixing any number of variables), stated with `DRefutes .SR`, whose deleted input clauses contain one of `t ≤ n/d` variables (or which deletes `t ≤ n/d` input clauses), adds `2^Ω(n/d)` clauses. Here `d` is the constant of **Theorem 1** (`IsXorConstant d`, astronomically large), **not** Theorem 5's `2⁵⁴⁵` / `2¹⁹⁷`; Table 1 displays only `2^Ω(n)`. |
| Theorem 5, DSPR⁻, every right-hand side | `Random3XorSPRDeletion` | `random3Xor_sprDeletion` | A DSPR⁻ refutation whose deleted input clauses contain one of `t ≤ n/2¹⁹⁷` variables, or which deletes `t` input clauses, adds `2^Ω(n/2^(3t))` clauses. Also a consequence of `Random3XorMixedDeletionEveryRhs` (`Bridge.random3Xor_sprDeletion_of_everyRhs`). |
| Theorem 5, random right-hand side | `Random3XorMixedDeletion` | `random3Xor_mixedDeletion` | For a random right-hand side, w.h.p. the same for DSR⁻ whose witnesses are partial assignments (in particular DPR⁻) or move at most `n/2¹⁹⁷` variables outside their clause. Superseded by `Random3XorMixedDeletionEveryRhs`, which needs no assumption on the right-hand side. |
| Theorem 5, supporting forms | `Random3XorReleasedRATLowerBounds`, `XorReleasedOfBoundedDeletion`, `Random3XorNarrowDeletionLowerBounds`, `NarrowSPRIsNarrow` | `random3Xor_releasedRATLowerBounds`, `xor_releasedOfBoundedDeletion`, `random3Xor_narrowDeletionLowerBounds`, `narrowSPR_isNarrow` | DBC⁻ and DRAT⁻ with `2^Ω(n/2^(19t))`; DPR⁻ with witnesses on at most `n/2¹⁹⁷` variables, every right-hand side, with `2^Ω(n/2^(3t))`. |
| Theorem 6 | `Xor3PolynomialDBC`, `Xor3PolynomialDRAT` | `xor3_polynomialDBC`, `xor3_polynomialDRAT` | Every unsatisfiable 3-XOR system in which every variable occurs has polynomial DBC⁻ and DRAT⁻ refutations. |
| Theorem 7(a) | `DRATToInPlace` | `drat_to_inPlace` | A DRAT⁻ refutation with `k` steps gives an in-place extended resolution refutation whose pool is the set of the `n` variables of the formula, with at most `ownNamesCost n |F| k` steps (a polynomial). |
| Theorem 7(a), two further names | `DRATToInPlaceTwoSpare` | `drat_to_inPlace_twoSpare` | The same over `n + 2` variables, with at most `k · ratCost (n+2) (|F|+k)` steps. |
| Theorem 7(b) | `InPlaceToDRAT` | `inPlace_to_drat` | With the variables of the formula as pool, an in-place refutation with `k` steps gives a DRAT⁻ (DSPR⁻, DPR⁻, DSR⁻) refutation with at most `k` steps. |
| Theorem 7(b), two further names | `InPlaceTwoSpareToDRAT` | `inPlace_twoSpare_to_drat` | From a pool of `n + 2` variables back to DRAT⁻ on `n` variables, polynomially. |
| Theorem 7(a), (b), one further name | `DRATIffInPlaceOneSpare` | `drat_iff_inPlace_oneSpare` | DRAT⁻ is polynomially equivalent to in-place ER on `n + 1` names: a DRAT⁻ refutation with `k` steps gives an in-place refutation over `n + 1` variables with at most `oneSpareCost n |F| k` steps; conversely (every variable occurring) an in-place refutation over `n + 1` variables with `k` steps gives a DRAT⁻ refutation with at most `elimBound |F| k` steps. |
| Width-two RAT lines suffice | `WidthTwoDRATSimulatesDRAT` | `widthTwoDRAT_simulates_drat` | A DRAT⁻ refutation with `k` steps gives a DRAT⁻ refutation whose RAT lines have at most two literals (RUP lines and deletions unrestricted, no new variables) with at most `widthTwoCost n |F| k` steps. |
| Theorem 7(c) | `DBCSimulatesDRAT` | `dbcSimulatesDRAT` | DBC⁻ polynomially simulates DRAT⁻. |
| Theorem 7(d) | `DRATSimulatesDSR` | `dratSimulatesDSR` | There is a polynomial `q` such that, if every variable occurs in `F`, a DSR⁻ refutation with `s` steps gives a DRAT⁻ refutation with at most `q (n + |F| + s)` steps (and every DRAT⁻ refutation is a DSR⁻ refutation). |
| Theorem 16(a), DBC⁻ | `DBCSimulatesDNFResolution`, `DNFCostDBCPoly` | `dbcSimulatesDNFResolution`, `dnfCostDBC_poly` | A DNF-resolution refutation of a tautology-free `F` (on `n` variables) with `N` lines, at most `p` terms per line and `w` literals per term gives a DBC⁻ refutation of `F` with at most `dnfCostDBC N w p |F| n` steps; nothing is assumed about the number of variables of `F`. `dnfCostDBC N w p f n ≤ C (N + w + p + f + n + 1)^k` for constants `C`, `k`. |
| Theorem 16(a), DRAT⁻ | `DRATSimulatesDNFResolutionEveryFormula`, `DNFCostDRATPoly` | `dratSimulatesDNFResolution_everyFormula`, `dnfCostDRAT_poly` | The same refutation gives a DRAT⁻ refutation with at most `dnfCostDRAT N w p |F|` steps; nothing is assumed about the number of variables of `F`. `dnfCostDRAT N w p f ≤ C (N + w + p + f + 1)^k` for constants `C`, `k`. |
| Theorem 16(a), DRAT⁻, the form with a hypothesis on the number of variables | `DRATSimulatesDNFResolution` | `dratSimulatesDNFResolution` | DRAT⁻ polynomially simulates DNF-resolution, hence `Res(k)` for every `k`: if at least `2K` variables occur in the tautology-free `F`, a DNF-resolution refutation with `N ≤ 2^K` lines, at most `p` terms per line and `w` literals per term gives a DRAT⁻ refutation with at most `dnfCost K w p |F|` steps, polynomial in `2^K`, `w`, `p`, `|F|` (no factor `2^w`). |
| Theorem 16(a), `Res(k)` is DNF-resolution | `ResKIsDNFResolution` | `resKIsDNFResolution` | A `Res(k)` refutation with the rules written out (`ResKRefutes`: axiom, weakening, ∧-elimination, ∧-introduction, cut, with explicit side formulas) is a DNF-resolution refutation (`DNFRefutes`, `w = k`) with the same lines. |
| Theorem 16(a), DBC⁻ simulates `Res(k)` | `DBCSimulatesResK` | `dbcSimulatesResK` | A `Res(k)` refutation (`ResKRefutes`) of a tautology-free `F` with `N` lines and at most `p` terms per line gives a DBC⁻ refutation with at most `dnfCostDBC N k p |F| n` steps. |
| Theorem 16(a), supporting: the case of few variables | `BruteForceRefutation` | `bruteForceRefutation` | An unsatisfiable `F` whose variables lie in a set `S` has a refutation with at most `2^(|S|+1)` steps in each of DBC⁻, …, DSR⁻. |
| Theorem 16(b) | `FewPivotsToDNFResolution` | `fewPivotsToDNFResolution` | A DRAT⁻ refutation with `t` steps whose non-RUP lines are RAT on variables of a set `M` (occurring in `F`) gives a DNF-resolution refutation with at most `2^K · pivotLines n |M| |F| t` lines whenever `2^|M| (t + |M| + 2) ≤ 2^K`. |
| Theorem 16, supporting: check on the definition (soundness, Section 7) | `DNFResolutionSound` | `dnfResolutionSound` | A formula with a DNF-resolution refutation (`DNFRefutes`) is unsatisfiable. |
| Theorem 7(d) and Corollary 8(i) | `DsrSimulatesERIffDrat` | `dsrSimulatesER_iff_drat` | DSR⁻ polynomially simulates extended resolution iff DRAT⁻ does. |
| Corollary 8, (i) ⇔ (ii) | `DratSimulatesERIffInPlace` | `dratSimulatesER_iff_inPlace` | DRAT⁻ polynomially simulates extended resolution iff in-place ER with the formula's own variables as pool does. |
| Corollary 8, (i) ⇔ (iii) | `DratSimulatesERIffSpare` | `dratSimulatesER_iff_spare` | For every constant c, DRAT⁻ p-simulates ER iff DRAT with c new variables does. |
| Corollary 8, (i) ⇔ (iv) | `DratSimulatesERIffUnpad` | `dratSimulatesER_iff_unpad` | DRAT⁻ p-simulates ER iff it converts refutations of `Pad_m(F, u)` into refutations of `F` at polynomial cost. |
| Corollary 8, proof and discussion | `PadOfER`, `PadIsSpare` | `pad_of_er`, `pad_isSpare` | An ER refutation of size `s` with `t` extension variables gives a DRAT⁻ refutation of `Pad_t(F, u)` with at most `2s + 2|F| + t` steps; a DRAT⁻ refutation of `Pad_m(F, u)` and a DRAT refutation of `F` with `m` new variables differ by at most `2|F| + 3m + 1` steps one way and `2|F| + m` the other. |
| Theorem 9 | `SpareVariablesLowerBoundSR` | `spareVariables_lowerBound_sr` | A lower bound `S` for DSR⁻ refutations that keep the input gives `≥ (S/(n+1))^(1/2^t)/4` with `t` spare variables. |
| Theorem 9, permissive form | `SpareVariablesLowerBound` | `spareVariables_lowerBound` | A lower bound `S` for refutations with the permissive rule that keep the input gives `≥ S^(1/2^t)/4`. |
| Theorem 9 on the random models | `Random3XorSpareVariableLowerBounds`, `RandomRegular3CnfSpareVariableLowerBounds` | `random3Xor_spareVariableLowerBounds`, `randomRegular3Cnf_spareVariableLowerBounds` | W.h.p. every DBC⁻ … DSR⁻ refutation (Buss and Thapen's rules) with `t` spare variables that keeps the input subsumed adds `2^Ω(n/2^t)` clauses. |
| Proposition 10 | `SRSeparatedFromPR` | `srSeparatedFromPR` | 3-XOR systems with `O(n)`-line SR⁻ refutations and `2^Ω(n^(1/5))` PR⁻ lower bounds. |
| Proposition 11(a) | `Random3XorUpperBounds` | `random3Xor_upperBounds` | W.h.p. polynomial refutations of random 3-XOR in ER, LK and tree-like Res(⊕). |
| Proposition 11(b) | `RandomRegular3CnfBoundedERLowerBound` | `randomRegular3Cnf_boundedERLowerBound` | For `P ≥ 8`, w.h.p. ER refutations whose extension variables depend on `≤ s` base variables, or have `𝔽₂`-degree `≤ s`, or depth `≤ log₂ s`, have size at least `exp(Ω(n/s) C_P^(-s))/2 − |F|` (Lean: `exp(…) ≤ 2|F| + 2·size`); see `STATEMENT_NOTES.md`. |
| Corollary 12 | `RandomRegular3CnfInPlaceBoundedLowerBound`, `InPlaceERLabelledSound`, `InPlaceERLabelledComplete`, `AffineInPlaceDegreeOne`, `BoundedERDegreeLinear` | `randomRegular3Cnf_inPlaceBoundedLowerBound`, `inPlaceERLabelled_sound`, `inPlaceERLabelled_complete`, `affineInPlace_degreeOne`, `boundedERDegree_linear` | For `P ≥ 8`, w.h.p. in-place ER with any pool and deletion, whose definitions have support, `𝔽₂`-degree or depth bounded by `s` (resp. `log₂ s`), has size at least `exp(Ω(n/s) C_P^(-s)) − 2|F|` (Lean: `exp(…) ≤ 2|F| + k`); XOR definitions have degree one. |
| Corollary 12, multiplicative depth | `RandomRegular3CnfInPlaceMulDepthLowerBound` | `randomRegular3Cnf_inPlaceMulDepthLowerBound` | The same with definitions of multiplicative depth `≤ d` and any number of affine definitions, with `s = 2^d`. |
| Corollary 12, mixed definitions | `RandomRegular3CnfInPlaceMixedLowerBound` | `randomRegular3Cnf_inPlaceMixedLowerBound` | The same bound when each definition, separately, depends on at most `s` coordinates, or has `𝔽₂`-degree `≤ s`, or real degree `≤ s`, or is a threshold function of total weight `≤ s`. |
| Proposition 13 | `RandomRegular3CnfProjectedLowerBound` | `randomRegular3Cnf_projectedLowerBound` | For `P ≥ 8`, w.h.p. an in-place ER run with RUP lines (`KRun`) whose definitions of `𝔽₂`-degree `> d` are eliminated, with at most `t` eliminated names live and at most `M` clauses after each RUP line, has `k` steps with `exp(Ω(n/d) C_P^(-d)) ≤ 2|F| + k((2(3N+s)+1)(3M)^(2^t)+1)`. |
| Proposition 13, the 3-XOR refutation | `AffineKRun` | `affine_krun` | In-place Gaussian elimination (`InPlaceERAffine`) is a `KRun` at `d = 1` that eliminates no name (`t = 0` throughout). |
| Proposition 14 | `RandomRegular3CnfWeightedDRATLowerBound` | `randomRegular3Cnf_weightedDRATLowerBound` | For `P ≥ 8`, w.h.p. weighted DRAT⁻ (RAT lines of any width, arbitrary deletion) with weight budget `d` and `k` steps satisfies `exp(Ω(n/d) (2C_P)^(-d)) ≤ 2|F| + k(|F| + k)(n + 4)`; the base is `2C_P`, not the `C_P` of Proposition 11(b). |
| Lemma 15 | `RupDavisPutnam` | `rup_davisPutnam` | RUP survives Davis–Putnam elimination of a variable not in the clause. |
| Proposition 17 | `EliminateSpareVariableStrong` | `eliminate_spareVariable_strong` | Removing one spare variable with no line containing it, with the rule of Buss and Thapen throughout: at most `(n+1)·4s²` additions. |
| Proposition 17, permissive form | `EliminateSpareVariable` | `eliminate_spareVariable` | The same for the permissive rule: at most `4s²`, or `(8r+4)s`, additions. |
| Proposition 18 | `UnpadFrozen`, `CollapsePadding` | `unpadFrozen`, `collapsePadding` | A DRAT⁻ refutation of `Pad_m(F, u)` in which no added or deleted clause contains a chain name gives a DRAT⁻ refutation of `F` with at most as many steps (`UnpadFrozen`). So does one all of whose lines are collapsible (`CollapsePadding`): this is the condition on RAT steps for which the paper refers to the formal statement, conditions (A) and (B) of `Collapsible` in `PaperDefinitions.lean`; unit propagation lines and deletions are unrestricted. |
| Section 8 (open problems) | `Barrier` | `barrier` | A superpolynomial DRAT⁻ lower bound on random regular 3-CNF gives either no polynomial simulation of ER by DRAT⁻ or a superpolynomial ER lower bound. |
| The random regular model (Section 2, *Random formulas*) | `SimpleRegularCharacterisation`, `SimpleRegularExists`, `ConfigurationModelFibres` | `simpleRegular_characterisation`, `simpleRegular_exists`, `configurationModel_fibres` | The model is the conditioned configuration model, non-empty, characterised by girth. |
| Section 2 (order of the rules), and soundness and completeness | `RuleHierarchy`, `SoundAndComplete` | `ruleHierarchy`, `soundAndComplete` | BC ⊆ RAT ⊆ SPR ⊆ PR ⊆ SR; the five systems are sound and complete. |

**Table 1, the two 3-XOR rows (released variables, bounded input deletion).** These rows are now
fully covered and carry no `*` in the paper: the lower bounds hold for *every* right-hand side
that makes the system unsatisfiable and for *all* DSR⁻ witnesses — arbitrary substitutions that
rename, identify, negate or fix any number of variables (`Random3XorSRDeletionEveryRhs`). The
witnesses that read or move few variables are covered at Theorem 5's constants
(`Random3XorMixedDeletionEveryRhs`, `Random3XorPRDeletionEveryRhs`,
`Random3XorMixedReadsDeletionEveryRhs`: exponent `2^Ω(n/2⁵⁴⁵)`, `t ≤ n/2¹⁹⁷`); the remaining
wide-renaming witnesses are covered with the constant `d` of **Theorem 1** (`IsXorConstant d`,
astronomically large) in place of `2⁵⁴⁵`, i.e. exponent `2^Ω(n/d)` and `t ≤ n/d`. Table 1
displays only `2^Ω(n)`.

### 2a′. Answers and soundness

The answers to the questions of Buss and Thapen (Introduction of the paper) as single statements,
and the soundness of the three comparison systems of Proposition 11(a). Each answer is derived in
`Redundancy/Bridge/Answers.lean` from the statements of Theorem 1, Proposition 11(a) and the
soundness of LK; the asymptotic step (`2^⌊n/d⌋` eventually exceeds every polynomial in `n`) is
proved there. The soundness proofs, in `Redundancy/Bridge/SystemSoundness.lean`, use only the
definitions.

| Question or property | `Statement.lean` | Proved in `Solution.lean` as | In words |
|---|---|---|---|
| Question 1 (SPR⁻ or SR⁻ against Frege) | `SRDoesNotSimulateLK` | `srDoesNotSimulateLK` | For every polynomial `q` there is an unsatisfiable 3-XOR system, every variable occurring, with an LK refutation `L` such that every BC⁻, …, SR⁻ refutation has more than `q(lkSize L)` lines. LK with cut stands for Frege. |
| Question 1, for a Frege system | `SRDoesNotSimulateFrege` | `srDoesNotSimulateFrege` | The same with a refutation `π` in the Frege system of `Definitions/Frege.lean` and `q(fregeSize π)`. |
| Question 1, bound `q(n + |F| + s)`, witness | `SRDoesNotSimulateLKStrong`, `SRDoesNotSimulateFregeStrong` | `srDoesNotSimulateLKStrong`, `srDoesNotSimulateFregeStrong` | For every polynomial `q` there is an unsatisfiable 3-XOR system `X` on `n` variables, without tautology and with every variable occurring, with an LK refutation `L` (a Frege refutation `π`) such that every BC⁻, …, SR⁻ refutation has more than `q(n + |X.cnf| + lkSize L)` (`q(n + |X.cnf| + fregeSize π)`) lines. Proved in `Redundancy/Bridge/NonSimulation.lean` from Theorem 1 and Proposition 11(a) (for Frege, `Random3XorFregeUpperBound`). |
| Question 1, as the negation of a simulation | `NoRuleSimulatesLK`, `NoRuleSimulatesFrege` | `noRuleSimulatesLK`, `noRuleSimulatesFrege` | For each of the five rules `R` there is no polynomial `q` such that, for every CNF `F` on `n` variables without tautology in which every variable occurs, every LK refutation `L` (Frege refutation `π`) of `F` gives a refutation of `F` in `R⁻` with at most `q(n + |F| + lkSize L)` (`q(n + |F| + fregeSize π)`) lines. The size measure and the hypotheses on `F` are those of `DRATSimulatesDSR`. |
| Frege simulates LK | `FregeSimulatesLK` | `fregeSimulatesLK` | If no clause of `F` is empty, an LK refutation of `F` with `s` symbols gives a Frege refutation with at most `200000·s⁴` symbols. |
| Proposition 11(a), for Frege | `Random3XorFregeUpperBound` | `random3Xor_fregeUpperBound` | With high probability every unsatisfiable instance of the random 3-XOR system has a Frege refutation with at most `200000·(66000 n³(⌊log₂ n⌋+2))⁴` symbols. |
| Soundness of the Frege system | `FregeRulesSound`, `FregeSound` | `fregeRulesSound`, `fregeSound` | Each rule preserves truth under every assignment; a Frege refutation of `F` exists only if `F` is unsatisfiable. |
| Implicational completeness of the Frege system | `FregeImplicationallyComplete` | `fregeImplicationallyComplete` | If every assignment satisfying the formulas `As` satisfies `B`, then `B` has a derivation from the hypotheses `As`. No size bound is claimed. |
| Closed form for Theorems 4(a), 5 | `EliminationBlowupClosedForm` | `eliminationBlowup_closedForm` | `5(E^r_k(s)+r+1) ≤ (5(s+r+1))^(2^k)`; hence `2^b ≤ 2E^r_k(s)` implies `2^b ≤ (5(s+r+1))^(2^k)`. |
| Question 2, without deletion | `SPRNotPolyOn3Xor` | `sprNotPolyOn3Xor` | For each of the five rules, no polynomial `q` bounds the refutations of all unsatisfiable 3-XOR systems (every variable occurring) by `q(|F|)` lines. |
| Question 2, with deletion | `Xor3PolynomialDRAT`, `Xor3PolynomialDBC` (Theorem 6, table 2a) | `xor3_polynomialDRAT`, `xor3_polynomialDBC` | Polynomial refutations of every unsatisfiable 3-XOR system in DBC⁻, DRAT⁻, DSPR⁻, DPR⁻ and DSR⁻. |
| Question 3 (reduction) | `DratSimulatesERIffInPlace` (Corollary 8, table 2a) | `dratSimulatesER_iff_inPlace` | DRAT⁻ polynomially simulates ER iff in-place ER on the formula's own variables does. |
| Soundness of LK | `LKSound` | `lkSound` | An LK refutation of `F` exists only if `F` is unsatisfiable. |
| Soundness of extended resolution | `ERSound` | `erSound` | A textbook ER refutation of `F`, read over any `N ≥ n` variables, exists only if `F` is unsatisfiable. |
| Soundness of tree-like Res(⊕) | `TreeResLinSound` | `treeResLinSound` | A tree-like Res(⊕) derivation of the empty linear clause from `F` exists only if `F` is unsatisfiable. |

### 2b. Supporting statements (not claimed in the paper)

These are formalised and proved, but they are neither claimed nor refereed in the paper.

| `Statement.lean` | Proved in `Solution.lean` as | Topic |
|---|---|---|
| `RandomRegular3CnfResLinLowerBound` | `randomRegular3Cnf_resLinLowerBound` | Dag-like Res(⊕) on random regular 3-CNF. |
| `RandomRegular3CnfRatResLinLowerBound` | `randomRegular3Cnf_ratResLinLowerBound` | RAT over Res(⊕) on random regular 3-CNF. |
| `RandomRegular3CnfPCLowerBound` | `randomRegular3Cnf_pcLowerBound` | Semantic `ΣΠΣ`-PC over `𝔽₂` on random regular 3-CNF. |
| `RandomRegular3CnfResPCLowerBound` | `randomRegular3Cnf_resPCLowerBound` | `Res(PC_r)` over `𝔽₂` on random regular 3-CNF. |
| `RandomRegular3CnfRegisterLowerBounds`, `RegistersGeneraliseOneAtATime` | `randomRegular3Cnf_registerLowerBounds`, `registers_generaliseOneAtATime` | Released variables read as registers of at most `k` variables; registers of one variable are the regime of Theorem 4(b). |
| `RandomRegular3CnfERProxyLowerBound`, `ExactIsProxy`, `ProxyStrict` | `randomRegular3Cnf_erProxyLowerBound`, `exactIsProxy`, `proxyStrict` | Extended resolution whose extension variables are low-degree modulo the formula. |
| `PoolLowerBound` | `pool_lowerBound` | The size of the pool of in-place extended resolution. |
| `HostedInDRATCubic`, `HostedInDRAT`, `HostingSimulation`, `HostedERInDRAT`, `SpareHostedInDRAT`, `HostingLimit` | `hostedInDRATCubic`, `hostedInDRAT`, `hostingSimulation`, `hostedERInDRAT`, `spareHostedInDRAT`, `hostingLimit` | Hosted extended resolution (extension variables hosted on evacuated input variables). A hosted ER refutation with `s` steps and changes of host gives a DRAT⁻ refutation with at most `42(|F|+s+1)³` steps; hosts in use never share a clause. |
| `EvacuateRestore` | `evacuateRestore` | Evacuating a variable (Davis–Putnam) and restoring it (blocked, then RAT clauses) inside DRAT⁻, with exact step counts. |
| `RoomyERInDRAT`, `RoomOfBoundedOccurrence` | `roomyERInDRAT`, `roomOfBoundedOccurrence` | Finding hosts greedily when there is room; bounded occurrences give room. |
| `Random3XorNarrowReleasedLowerBounds` | `random3Xor_narrowReleasedLowerBounds` | Narrow witnesses with a kernel-closed set of released variables on 3-XOR. |
| `Random3XorFarRightHandSides` | `random3Xor_farRightHandSides` | Random right-hand sides of 3-XOR are far from satisfiable. |

## 3. Run the checks

```
lake exe cache get && ./check.sh
```

`check.sh` builds the library, prints the axioms of every theorem, and searches the sources for
`sorry`, `axiom` declarations, `native_decide`, `set_option`, `unsafe`, `implemented_by`, the
attributes `extern` and `csimp`, `opaque` and `partial def`, `debug.` options, and `macro`,
`elab` and `syntax` commands (one tactic macro in `Redundancy/Hosting/Example.lean` is exempt;
see the comment in `check.sh`). Expected output: one `PASS` line per check and
`ALL CHECKS PASSED`.

## 4. Where each proof lives

| Paper | Folder | Main library statement |
|---|---|---|
| Section 4, counting over restrictions | `Redundancy/Counting/` | `Redundancy.Counting.size_lowerBound_of_averageRigid` |
| Theorem 1 (3-XOR) | `Redundancy/Xor/`, `Redundancy/Models/LayeredXor/` | `Redundancy.RandomXor.random3Xor_sr_lowerBound_whp` |
| Theorem 2: two critical clauses | `Redundancy/Cnf/Critical/` | `Redundancy.Cnf.sr_lowerBound_of_twoCritical` |
| Theorem 2: local deficit | `Redundancy/Cnf/LocalDeficit/` | `Redundancy.Regular.regular_localDeficit_whp` |
| Theorem 2: clauses mapped onto clauses | `Redundancy/Cnf/MapBound/`, `Redundancy/Models/Regular/RegularMapBound.lean` | `Redundancy.Regular.regular_clauses_onto_clauses_whp` |
| Theorem 2: many moved variables | `Redundancy/Cnf/LargeWitness/` | `Redundancy.Cnf.Critical.count_forced_values` |
| Theorem 2: the regular model | `Redundancy/Models/Regular/` | `Redundancy.Regular.sr_lowerBound_of_nearRegularStructure` |
| Theorem 3 (deletion) | `Redundancy/Deletion/` | `Redundancy.KeepInput.inputSubsumed_lowerBound_of_hardFamily`, `Redundancy.ImpliedDeletion.impliedDeletion_lowerBound` |
| Theorem 4 (released variables) | `Redundancy/Deletion/Freed*.lean`, `Redundancy/Models/Regular/RegularFreedVariables.lean` | `Redundancy.Release.simulate_released_variable`, `Redundancy.Regular.releasedVariables_lowerBound_of_structure` |
| Theorem 4(a) with a core; the discussion after Theorem 4 | `Redundancy/Deletion/PinnedCoreSystems.lean`, `Redundancy/Models/Regular/ResidualUnsat*.lean` | `Redundancy.Regular.hybridRelease_lowerBound_of_structure3J`, `Redundancy.Systems.bussThapen_uniform_simpleRegularCNF_residualUnsat` |
| Theorem 5 | `Redundancy/Deletion/XorSmallDomain*.lean`, `Redundancy/Deletion/XorMixedWitnesses.lean`, `Redundancy/Deletion/XorEveryRhs*.lean`, `Redundancy/Deletion/XorReleased*.lean`, `Redundancy/Deletion/XorNarrow*.lean`, `Redundancy/Deletion/XorSRReleased.lean`, `Redundancy/Xor/KernelClosure*.lean` | `Redundancy.Systems.xorOutDel_whp`, `Redundancy.Systems.xorMix_whp`, `Redundancy.Systems.xorMixAll_whp`, `Redundancy.Systems.xorMix3All_whp`, `Redundancy.Systems.xorSRAll_whp` |
| Theorems 6, 7, Corollary 8, Lemma 15 | `Redundancy/InPlace/` | `Redundancy.InPlaceER.inPlace_simulates_rat_step`, `Redundancy.SpareElimination.eliminate_spare_run`, `Redundancy.SpareElimination.dbc_simulates_drat` |
| Theorem 7(a) on the formula's own variables | `Redundancy/InPlace/OwnNames.lean` | `Redundancy.OwnNames.inPlaceER_of_dratMinus` |
| Theorem 7(d) | `Redundancy/InPlace/SubstitutionRedundancy.lean` | `Redundancy.DsrVsDrat.sr_step_run`, `Redundancy.DsrVsDrat.dsr_to_drat` |
| Theorem 7(a), (b) with one further name | `Redundancy/InPlace/WidthTwo.lean`, `Redundancy/InPlace/OneSpare.lean`, `Redundancy/InPlace/OneSpareEquivalence.lean` | `Redundancy.Width2.drat2_simulates_drat`, `Redundancy.InPlaceER.NPlusOne.erLive_of_narrowDratMinus`, `Redundancy.InPlaceER.NPlusOne.dratMinus_of_erLive_succ`, `Redundancy.OneSpare.drat_iff_inPlace_oneSpare` |
| Theorem 16 | `Redundancy/InPlace/TwoWorlds.lean`, `PointerWalk.lean`, `PointerWalkInPlace.lean`, `DnfResolution.lean`, `FewPivots.lean`, `DagToDnf.lean`, `Redundancy/Bridge/DnfResolution.lean` | `Redundancy.TwoWorlds.cover`, `Redundancy.PointerWalk.walk`, `Redundancy.PointerWalk.walk_inplace`, `Redundancy.PointerWalk.dnf_isDAG`, `Redundancy.PointerWalk.dnf_restr`, `Redundancy.PointerWalk.drat_minus_simulates_dnf_resolution`, `Redundancy.PointerWalk.few_pivots_decision_dag`, `Redundancy.PointerWalk.dag_dnf_resolution`, `Redundancy.few_pivots_dnf_resolution` |
| Theorem 16(a) for DBC⁻ and `Res(k)`, and the case of few variables | `Redundancy/InPlace/DnfResolutionBC.lean`, `Redundancy/Bridge/DnfResolutionBC.lean` | `Redundancy.DnfBC.bruteForce`, `Redundancy.DnfBC.dnfCostDBC_poly`, `Redundancy.DnfBC.resK_isDNF`, `Redundancy.DnfBC.dbc_simulates_dnf_sub` |
| Corollary 8(iii) | `Redundancy/InPlace/ConstantSpare.lean` | `Redundancy.ConstantSpare.eliminate_spares`, `Redundancy.ConstantSpare.dratSimulatesER_iff_spare` |
| Corollary 8(iv) | `Redundancy/InPlace/Unpadding.lean` | `Redundancy.Unpadding.unpad_iff_dratSimulatesER`, `Redundancy.Unpadding.pad_of_er` |
| Proposition 18 | `Redundancy/InPlace/Collapse.lean` | `Redundancy.Unpadding.collapse`, `Redundancy.Unpadding.unpad_frozen` |
| Theorem 9, Proposition 17 | `Redundancy/Spare/` | `Redundancy.SpareVariable.eliminate_spare_variable` |
| Proposition 10 | `Redundancy/Separation/`, `Redundancy/WalkSeparation/` | `Redundancy.Systems.sr_separated_from_pr` |
| Proposition 11 | `Redundancy/OtherSystems/`, `Redundancy/Models/Regular/RegularOtherSystems.lean` | `Redundancy.Systems.random3Xor_upperBounds_whp`, `Redundancy.Regular.randomRegular3Cnf_boundedER_lowerBound` |
| Corollary 12 | `Redundancy/InPlace/BoundedDefinitions*.lean` | `Redundancy.BoundedDefinitions.DelERL.erRefutes`, `Redundancy.BoundedDefinitions.DelERL.local_lowerBound` |
| Corollary 12, mixed definitions | `Redundancy/Bridge/MixedDefinitions.lean` | `Redundancy.MixedDefinitions.degLE_of_charZero`, `Redundancy.MixedDefinitions.degLE_of_dependsOnly`, `Redundancy.MixedDefinitions.degLE_threshold` |
| Proposition 13 | `Redundancy/Bridge/ProjectedRuns.lean` | `ResPCProj.krun_refutes`, `ResPCProj.affine_krun` |
| Proposition 14 | `Redundancy/Deletion/WeightedDRAT*.lean` | `Redundancy.WeightedDRAT.DelW.lowerBoundW` |
| Supporting (table 2b): hosted extended resolution | `Redundancy/Hosting/`, `Redundancy/Bridge/Hosting.lean` | `Redundancy.Hosting.reach_evacuate`, `Redundancy.Hosting.reach_restore`, `Redundancy.Hosting.Host.hosted_dratMinus`, `Redundancy.Hosting.Host.rehosted_dratMinus` |
| Supporting statements (table 2b) | `Redundancy/OtherSystems/`, `Redundancy/Deletion/Registers*.lean`, `Redundancy/InPlace/PoolLowerBound*.lean`, `Redundancy/Hosting/Room.lean`, `Redundancy/Xor/FarRightHandSides.lean` | `Redundancy.ResPC.uniform_simpleRegular_pcr_size`, `Redundancy.LowDegreeProxy.uniform_simpleRegular_proxy_lowerBound`, `Redundancy.Registers.register_local_core`, `Redundancy.Hosting.Host.criterion_dratMinus` |
| Translation to `Statement.lean` | `Redundancy/Bridge/`, `Redundancy/Clausal/` | `Redundancy/Bridge/Main.lean`, `Spare.lean`, `OtherSystems.lean` |

`MODULES.md` lists every module with its size.

`scripts/PrintAxioms.lean` prints the axioms of the 108 theorems of `Solution.lean` and of 79
library theorems (187 reports). Sixteen library statements named in the table above are not among
them and have no line in `check-axioms.log`: `Redundancy.Systems.xorOutDel_whp`, `xorMix_whp`,
`xorMixAll_whp`, `xorMix3All_whp`, `xorSRAll_whp`; `Redundancy.DsrVsDrat.sr_step_run`;
`Redundancy.OneSpare.drat_iff_inPlace_oneSpare`;
`Redundancy.ConstantSpare.dratSimulatesER_iff_spare`; `Redundancy.Unpadding.pad_of_er`,
`unpad_frozen`; `Redundancy.MixedDefinitions.degLE_of_charZero`, `degLE_of_dependsOnly`,
`degLE_threshold`; `ResPCProj.krun_refutes`, `affine_krun`;
`Redundancy.WeightedDRAT.DelW.lowerBoundW`. A separate `#print axioms` for these sixteen, run once
on the sources of `sources.sha256` and not part of `check.sh`, reported `propext`,
`Classical.choice` and `Quot.sound` for each; its output is not among the logs of this directory.

## 5. Assumptions and caveats

1. **Random 3-XOR model.** Six uniform permutations of `n = 3N` variables, each cut into `N`
   triples; one triple is removed from every inclusion-minimal set of `1 ≤ j ≤ 4` triples on at
   most `2j` variables (chosen by `Classical.choose`). The right-hand sides are arbitrary.
2. **Random regular 3-CNF model.** Uniform on simple `2P`-regular sign-balanced 3-CNF formulas
   without Berge cycles of length at most 4; `P ≥ 4304` for Theorems 2–4, `P ≥ 8` for
   Proposition 11(b), Corollary 12 and Proposition 14.
3. **Constants** are explicit and unoptimised; the thresholds in `N` are not explicit.
4. **"Every variable occurs in `F`"** is a hypothesis of Theorem 6, Theorem 7(b) and (d), Corollary 8
   and Proposition 18, and of the supporting statements on hosted extended resolution. Theorem 16
   does not need it. One form of Theorem 16(a) for DRAT⁻ (`DRATSimulatesDNFResolution`) needs
   that at least `2K` variables occur in `F`, where `2^K` bounds the number of lines. A formula
   on fewer variables has a refutation of size exponential in their number
   (`BruteForceRefutation`), which is polynomial in the number of lines; so the statements of
   Theorem 16(a) (`DBCSimulatesDNFResolution`, `DRATSimulatesDNFResolutionEveryFormula`) assume
   nothing about the number of variables of `F`.
5. **The permissive rule.** The general Theorem 9 in its permissive form
   (`SpareVariablesLowerBound`) and Proposition 17 in its permissive form
   (`EliminateSpareVariable`) are stated for derivations that keep the input and use the
   permissive form of substitution redundancy (`WeakWitness`), which contains Buss and Thapen's
   rule. The forms with Buss and Thapen's rule are `SpareVariablesLowerBoundSR` and
   `EliminateSpareVariableStrong`; on the two random models the conclusion is stated outright,
   for Buss and Thapen's rules only (`Random3XorSpareVariableLowerBounds`,
   `RandomRegular3CnfSpareVariableLowerBounds`). `EliminateSpareVariable` asserts that the final
   set is exactly `DP_p(Γ)` and that every witness leaves `p` alone; it does not assert that no
   intermediate line contains `p` (`EliminateSpareVariableStrong` does).
6. **Proposition 11(b)** counts, as base variables, also variables outside the formula that a
   definition reads without defining them, and evaluates the degree with those variables set to
   false; see `STATEMENT_NOTES.md`.
7. **Frege.** Proposition 11(a) and the answer to question 1 are proved for the sequent calculus
   with cut and for one Frege system, Shoenfield's (`Definitions/Frege.lean`), by a translation
   of LK refutations (`FregeSimulatesLK`; proof in
   `Redundancy/OtherSystems/FregeSimulation.lean`). The translation needs the formula to have no
   empty clause, which holds for the CNF of a 3-XOR system. The calculus is sound and
   implicationally complete (`FregeRulesSound`, `FregeImplicationallyComplete`), that is, a
   Frege system in the sense of Cook and Reckhow, Definition 2.2. **Not formalised, cited in the
   paper:** that Frege systems polynomially simulate one another (Cook and Reckhow,
   Theorem 2.3); the equivalences of the deletion systems up to DPR⁻ due to
   Buss and Thapen.

## 6. Trusted base

The Lean 4 kernel (`leanprover/lean4:v4.33.1`), Mathlib at revision
`0df444a360eaa60ab8c11dca51a86af692955474`, and the axioms `propext`, `Classical.choice`,
`Quot.sound`. Two independent checks were run on the final sources, those listed with their
sha256 in `sources.sha256`; both logs record the sha256 of that list, and both cover all 108
theorems of `Solution.lean`:

* **Kernel replay.** `lake env leanchecker --fresh Solution` re-checks every declaration in the
  import closure of `Solution.lean` from scratch: no output, exit code 0, 1091 s
  (`leanchecker.log`).
* **Comparator** (all 108 theorems of `comparator.json`; permitted axioms `propext`,
  `Quot.sound`, `Classical.choice`). It checks that each theorem of `Solution.lean` has exactly the
  type stated in `Challenge.lean`, and replays the solution in two kernels: "Nanoda kernel accepts
  the solution", "Lean default kernel accepts the solution", "Your solution is okay!"
  (`comparator.log`, which records the tool versions and the command). It was run on macOS.
  Comparator's sandbox, landrun, needs Linux landlock; the run used `scripts/sandbox-landrun.sh`
  instead, a wrapper around macOS `sandbox-exec` that denies network access and all file writes
  outside the paths Comparator declares writable, and passes only the environment variables
  Comparator names. It does not restrict reads or execution, so it is weaker than landrun. To
  reproduce on Linux with landrun, see the Comparator README; from Lean v4.35 the same check is
  `lake comparator`.
