# Notes on the statements

For each statement of `Statement.lean`: what it says, the modelling choices, and the
correspondence with the paper and with Buss and Thapen (abbreviated BT below; numbering from the arXiv TeX, version
6; check against the published version).

## Conventions

* **Variables and clauses.** `n` variables `x₀ … xₙ₋₁`; a literal is a pair `(x, sign)`; a clause
  is a finite set of literals and a CNF a finite set of clauses. BT require clauses to be
  non-tautological; here non-tautology is required of every clause written into a refutation and
  assumed of the input where needed (`∀ C ∈ F, ¬ Taut C`).
* **One copy of the definitions.** The library uses the definitions of `Definitions/` directly
  (literals, clauses, `Taut`, unit resolution, RUP, substitutions, restrictions, the five rules,
  steps with deletion). Its own tools are stated in terms of them: unit propagation as a trail
  (`Clausal.Propagate`, equivalent to `UP` by `Clausal.up_iff_propagate`), the permissive witness
  condition (`Clausal.PermissiveWitness`, equivalent to `WeakWitness`), and derivations for an
  arbitrary step predicate (`Systems.DerivationOf`, proved equal to `Derives` in
  `Bridge/Main.lean`).
* **Unit propagation** (`UnitRes`, `UP`, `RUP`) is BT Definition 1.2: resolution in which one
  premise is a unit clause; `Γ ⊢₁ C` means `Γ ∪ C̄ ⊢₁ ⊥`.
* **Substitutions** send each variable to a constant or to a literal; `Γ|τ` is the set of
  `C|τ` for the clauses `C` of `Γ` not satisfied by `τ` (BT Section 1.1).
* **Rules.** `Blocked` (BT 1.6), `RATon` (1.7), and for SPR, PR, SR the condition
  "`τ ⊨ C` and `Γ|α ⊢₁ Γ|τ`" (`Witness`; BT 1.11 to 1.13), with `τ` a partial assignment with
  the domain of `α = C̄` (SPR), any partial assignment (PR), any substitution (SR).
* **Refutations without deletion** (`Derives`, `Refutes`; BT 1.16 with 1.18): a list of clauses,
  newest first; each line is not a tautology, uses only variables occurring in the input, and is
  RUP or redundant by the rule of the system with respect to the input and the earlier lines.
  The witness `τ` may be any substitution on the `n` variables. For lower bounds this can only
  enlarge the class of refutations.
* **Refutations with deletion** (`DRefutesFrom`, `DRefutes`; BT 1.17): a list of steps, oldest
  first; a step adds a clause as above or deletes a present clause, including a clause of the
  input.
* **Size.** `L.length` (lines) without deletion; `E.length` (steps) or `additions E` with
  deletion. Symbols are not counted.
* **Probability.** "With high probability" is written as: for every `ε > 0`, for all large `N`,
  the number of good samples is at least `(1 − ε)` times the number of samples. The sample
  spaces are finite types or finite sets with the uniform distribution.

## Modelling choices

* **Random 3-XOR systems** (`XorSample`, `layeredXor`). Six permutations of the `3N` variables,
  each cut into `N` consecutive triples, give `6N` candidate equations. `deleted` removes one
  triple from every inclusion-minimal set of `1 ≤ j ≤ 4` triples reading at most `2j` variables;
  the triple is `Classical.choose` of the set. The equations are the remaining triples with
  arbitrary right-hand sides; the CNF has four clauses per equation. The theorem quantifies over
  all right-hand sides and all enumerations of the remaining triples.
* **Random regular 3-CNF formulas** (`SimpleRegular P N F`). A set `F` of clauses on `3N`
  variables such that every clause has three literals, each of the `6N` literals lies in exactly
  `P` clauses, and any `1 ≤ j ≤ 4` clauses contain at least `2j + 1` variables.
  `simpleRegular_characterisation` restates the third condition as: three distinct variables in
  every clause and no Berge cycle of length 2, 3 or 4. `configurationModel_fibres` shows that
  every such formula arises from the same number of samples of the configuration model
  (`ConfigurationSample`: a bijection between the `6PN` clause positions and the `6PN` literal
  copies). The probability space of Theorems 2 to 4 is the set of simple regular formulas,
  uniform.
* **Deletion regimes.** `InputSubsumed`: after every deletion each input clause contains a
  present clause. `ImpliedDeletions`: a deleted clause follows from the remaining ones by unit
  propagation. `deletedInput`: the set of input clauses deleted at some time. The released
  variable regimes of Theorem 4 are `LowerBoundFreedClusters` and
  `LowerBoundFreedOneAtATime`, over sets of variables that are pairwise `FarApart`.
* **In-place extended resolution** (`InPlaceER X F Γ k`): resolution with weakening, deletion of
  any present clause, and definition `z ↔ g(a, b)` by an arbitrary binary gate of a variable
  `z ∈ X` that occurs in no present clause; a definition counts four steps. `X` is the pool.
* **DRAT⁻ with RAT lines of width at most two** (DRAT⁻₂, `WidthTwoDRefutes F E`): `DRefutes .RAT`
  with each added clause RUP (any width) or of at most two literals and RAT on one of them
  (`WidthTwoStep`); deletion is unrestricted and no new variable is available.
* **Textbook extended resolution** (`ERRefutes`): resolution without weakening and extension by
  `z ↔ (a ∧ b)` for literals `a`, `b` and a variable `z` occurring in no present clause.
* **Spare variables** (`LowerBoundSpareVariables`): the formula is read over `n + t` variables;
  clauses and witnesses may use all of them (`full` lifts BT's restriction to the variables of
  the input).
* **Constants.** `IsXorConstant d` fixes the constant of Theorem 1; `cnfConstant`,
  `cnfDeletionConstant`, `cnfFreedWidth`, `cnfFreedConstant` are closed-form functions of
  `P`; `ratCost`, `bcCost`, `elimBound`, `eliminationBlowup` are the polynomial costs of the
  conversions.

* **The permissive rule and derivations that keep the input** (`WeakWitness`,
  `KeepDerivation`; Theorem 9, Proposition 17). `WeakWitness Γ C τ` is `Γ ∧ C̄ ⊢₁ (Γ ∪ {C})|τ`:
  BT's condition with `τ ⊨ C` replaced by the unit-propagation check of `C|τ`. It contains BT's
  rule (if `τ ⊨ C`, then `C` drops out of the restriction, and `Γ|α ⊢₁ E` implies `Γ ∧ α ⊢₁ E`).
  `KeepDerivation ok W F Γ k` reaches `Γ` from `F` with `k` additions, each RUP or permissive SR
  with a witness in `W`, made only when the current set satisfies `ok`, and deletes only clauses
  that are not in `F`. Lines may use all `n` variables.
* **Theorem 9, permissive form** (`SpareVariablesLowerBound`). Hypothesis: every
  `KeepDerivation` reaching the empty clause makes `≥ 2^b / 2` additions (`LowerBoundKeepInput`).
  This is a lower bound for a system that contains DSR⁻ with the input kept, so the hypothesis
  is (formally) stronger than the paper's; the conclusion is exactly `LowerBoundSpareVariables`,
  `2^(b+1) ≤ (4a)^(2^t)`, which gives the paper's `S^(1/2^t)/4` with `S = 2^b / 2`, and it is
  about DBC⁻ … DSR⁻ refutations in Buss and Thapen's sense. The library's proof of the
  hypothesis-to-conclusion step goes through the permissive rule.
* **Theorem 9 as in the paper** (`SpareVariablesLowerBoundSR`). Hypothesis: every DSR⁻
  refutation that never deletes a clause of `F` makes `≥ 2^b / 2` additions
  (`LowerBoundKeepInputSR`, Buss and Thapen's rule). Conclusion: `LowerBoundSpareVariables` at
  exponent `b − ⌈log₂(n + 1)⌉`, which gives the paper's `(S/(n+1))^(1/2^t)/4`. One permissive
  step is at most `n + 1` steps of Buss and Thapen's rule or RUP.
* **Theorem 9 on the random models** (`Random3XorSpareVariableLowerBounds`,
  `RandomRegular3CnfSpareVariableLowerBounds`). The hypothesis of Theorem 9 is proved for the
  random models (for the permissive rule, which is stronger), so the conclusion holds outright:
  with high probability every DBC⁻, DRAT⁻, DSPR⁻, DPR⁻ or DSR⁻ refutation, in Buss and Thapen's
  sense, of the formula read over `n + t` variables that keeps every input clause subsumed adds
  at least `2^⌊(b + 1)/2^t⌋ / 4` clauses, `b` linear in `n`. These two statements are the clean
  form of Theorem 9 for the paper's formulas; no permissive rule appears in them.
* **Proposition 17, permissive form** (`EliminateSpareVariable`). For `p` not occurring in `F`, a
  `KeepDerivation` reaching `Γ` with `s` additions is replaced by one reaching exactly
  `DP_p(Γ)` (`davisPutnam`) with at most `4s²` additions (or `(8r+4)s` if at most `r` clauses
  of the current set contain `p` at each addition, `OccursAtMost`), all of whose witnesses
  leave `p` alone (`LeavesAlone`). No clause of `DP_p(Γ)` contains `p`. The statement does not
  say that no intermediate line contains `p`.
* **Proposition 17 as in the paper** (`EliminateSpareVariableStrong`). The same, and in
  addition no line of the new derivation contains `p` (`AvoidsVar p`); with Buss and Thapen's
  rule in both the hypothesis and the conclusion the bound is `(n + 1) · 4s²` additions.
* **Lemma 15** (`RupDavisPutnam`) uses the same `davisPutnam`.
* **Proposition 11(a)** (`Random3XorUpperBounds`, `EasyXor`). Extended resolution as in
  `Definitions/ExtendedResolution.lean` (over `N ≥ n` variables); LK as in
  `Definitions/OtherSystems.lean` (one-sided, dag-like, size in symbols); tree-like Res(⊕) of
  Itsykson and Sokolov (`TreeResLin`, size in lines).
* **Supporting, not in the paper** (`ResLinRefutes`, `RatResLinRefutes`, `PCRefutes`, `pcSize`;
  statements `RandomRegular3CnfResLinLowerBound`, `RandomRegular3CnfRatResLinLowerBound`,
  `RandomRegular3CnfPCLowerBound`). Dag-like
  Res(⊕) with semantic weakening; the RAT extension with one-variable witnesses
  `v ↦ v[x := g(v x)]`, each check discharged by one available line (the semantic form of the
  RAT condition); semantic `ΣΠΣ`-PC over `𝔽₂`, size = number of distinct nonzero product terms.
  The library's systems use a different encoding of lines (conjunctions of negated equations); a
  refutation of `Definitions/OtherSystems.lean` is translated into one of the library with at
  most twice as many lines, which is why the statements carry a factor `2` (Res(⊕)) or `6`
  instead of `3` (RAT over Res(⊕)).
* **Proposition 11(b)** (`RandomRegular3CnfBoundedERLowerBound`). Extended resolution as in
  `Definitions/ExtendedResolution.lean`, over any `M ≥ 3N` variables (the refuted formula is
  `embed h F`). The variable `z` of an extension step is an *extension variable*; every other
  variable is a *base variable*: the variables of `F` and any other variable that is used without
  being defined. The three measures (`Definitions/ExtendedResolution.lean`) are computed by
  running through the definitions in order: `extSupport E z`, the base variables reached by
  unfolding the definition of `z`; `extDepth E z`, its nesting depth; and its `𝔽₂`-degree
  (`F2DegreeLE`: an `𝔽₂`-linear combination of products of at most `d` literals) as a function of
  the `3N` variables of `F`. These are exactly the measures of the library (`LocalER.erCone`,
  `HelperDepth.erDepthFn`, `ERDegree.ERDegAtMost`); `Bridge/OtherSystems.lean` translates a
  refutation into the library's extended resolution on faces with the same list of definitions,
  so the measures coincide. Two conventions of the library are stated rather than changed:
  (i) the support counts every base variable, so a definition that reads a variable outside `F`
  without defining it is charged for it; when every base variable read by a definition is a
  variable of `F` (the situation of the paper) this is the paper's measure, otherwise the
  hypothesis is stronger than counting the variables of `F` only; (ii) for the degree, base
  variables outside `F` are set to false (`padFalse`); a degree bound as a function of all base
  variables implies this one, so the natural reading is covered. The bound is
  `exp(⌊D/4s⌋ / (2 C_P^s)) ≤ 2|F| + 2·erSize E`, `D = boundedERDegree P N` linear in `n`,
  `C_P = boundedERBase P`; the factor `2` in front of `erSize E` is the cost of the translation
  (two resolution lines per extension). For the depth, `s = 2^k` and the depth is at most `k`,
  the paper's "depth at most `log₂ s`".

## Conventions of the statements for Theorems 4(a) and 5, Corollary 12, and supporting statements

* **Released variables.** `LowerBoundReleasedWithCore` adds to the cluster regime of
  `LowerBoundFreedClusters` a core `Ec` of at most `dd` arbitrary deleted input clauses, with the
  larger slack `hybridSlack P dd` in the width. `LowerBoundReleasedRegisters` asks that each set
  `clauseVars C ∩ X` of an added clause has at most `k` elements and that any two of these sets
  are equal or disjoint; it is stated for `R ≠ SR` (supporting, not in the paper). The exponent uses `cnfRegisterConstant P k`,
  the constant of `cnfFreedConstant` with its factor `K` multiplied by `2^(k+1)`.
* **3-XOR with deleted input clauses** (`LowerBoundXorReleasedRAT`,
  `LowerBoundXorBoundedDeletionRAT`, `LowerBoundXorNarrowDeletion`). The bound is
  `2^b ≤ 2·eliminationBlowup 24 m s` with `m = 19t` (DBC⁻, DRAT⁻) or `m = 3t` (narrow witnesses),
  `s` the number of additions. Narrow witnesses (`NarrowStep`): RUP, or Buss and Thapen's PR
  condition with a partial assignment whose domain has at most `r ≤ n/2¹⁹⁷` variables.
  `Xor3.KernelClosed Y r`: every set `K ⊄ Y` of at most `r` variables meets oddly an equation
  that avoids `Y`.
* **Labelled in-place runs** (`InPlaceERLabelled`, Corollary 12). The same moves as `InPlaceER`;
  the label of a definition `z ↔ g(a, b)` is `κ g (lab a) (lab b)`, and replaces the label of the
  earlier use of `z`. Support: `cone x = {x}`, union at a definition; depth: `0`, `max + 1`;
  function: `x ↦ v x`, `g (f_a, f_b)`. The degree condition is written
  `F2DegreeLE d (fun v => if f v then 1 else 0)` with `F2DegreeLE` of
  `Definitions/ExtendedResolution.lean`. The exponent and the constant are `boundedERDegree P N`
  and `boundedERBase P` of Proposition 11(b).
* **Resolution over polynomials of degree `r`** (`ResPCStep`, `ResPCDerivation`; supporting, not
  in the paper). A line is a
  finite set of functions `(Fin n → Bool) → 𝔽₂`, read as the disjunction of their vanishing;
  every polynomial of a line has `F2DegreeLE r`. The rules are Pang's (axioms `x(x−1)`, `0`, the
  clauses of `F`; weakening, removal of `1`, linear combination, multiplication by any
  function). Size: number of lines.
* **Proxies** (`ERProxy`, `LowIdeal`; supporting, not in the paper). `LowIdeal F c` is spanned by the products
  `litIndicator s · clauseIndicator C` with `|s| ≤ c` and `C ∈ F` (`clauseIndicator` of
  `Definitions/OtherSystems.lean`, `1` exactly where `C` is false).
* **Davis–Putnam in `EvacuateRestore`** (supporting, not in the paper) is `davisPutnam x Γ` of `PaperDefinitions.lean`; the
  counts use `resolventsOn (clausesWith Γ (x, true)) (clausesWith Γ (x, false)) x`, the same set
  of resolvents (`Bridge/Hosting.lean`, `davisPutnam_eq_dp`).
* **Hosted extended resolution** (`HostedRun`: fixed hosts; `Hosted`: hosts may change;
  supporting, not in the paper). Over
  `N ≥ n` variables, the first `n` (or `B`) are input variables, which may host extension
  variables (`≥ n`); extensions are textbook (`z ↔ a ∧ c`, three clauses); `s` counts lines,
  extensions, changes of host, retirements and deletions. A *retirement* drops an extension
  variable with every clause containing it. `RoomyER` is a plain
  refutation of this kind without hosts, with `RoomFor` before every line, extension and
  deletion.

## The statements

Results of the paper:

| Proposition in `Statement.lean` | Paper | Remarks |
|---|---|---|
| `Random3XorLowerBounds` | Theorem 1; Theorem 3(a) for 3-XOR; Theorem 9 on these systems | Also asserts that some right-hand side is unsatisfiable and that every variable occurs. |
| `Random3XorImpliedDeletionLowerBounds` | Theorem 3(b) for 3-XOR | Bound `2^b ≤ 2a(2(|F|+a)+1)` in the additions `a`. |
| `RandomRegular3CnfLowerBounds` | Theorem 2; Theorem 3(a) for 3-CNF; Theorem 9 on these formulas | Asserts existence of simple regular formulas, unsatisfiability, and refutability in each system. |
| `RandomRegular3CnfDeletionLowerBounds` | Theorem 3(b), (c) for 3-CNF | (b) bound `2^b ≤ 2a(2(|F|+a)+1)` in the additions `a`. |
| `RandomRegular3CnfFreedVariableLowerBounds` | Theorem 4(a), (b) | (a) through `eliminationBlowup`; (b) for DPR⁻. |
| `RandomRegular3CnfReleasedCoreLowerBounds` | Theorem 4(a), with arbitrary deleted input clauses | `2·dd + 5 ≤ P`; exponent as in Theorem 4(a). |
| `RandomRegular3CnfResidualUnsat` | discussion after Theorem 4 | `P ≥ 26`; not a lower bound. |
| `Random3XorMixedDeletionEveryRhs` | Theorem 5, every right-hand side | DSR⁻ with partial-assignment witnesses (DPR⁻) or witnesses moving at most `n/2¹⁹⁷` variables outside their clause; every right-hand side making the system unsatisfiable. |
| `Random3XorPRDeletionEveryRhs` | Theorem 5, DPR⁻, every right-hand side | `DRefutes .PR`; `t ≤ n/2¹⁹⁷`. |
| `Random3XorMixedReadsDeletionEveryRhs` | Theorem 5, witnesses reading few variables, every right-hand side | `LowerBoundXorMixedReadsDeletion`: also witnesses with `|readVars τ| ≤ n/2³⁰`. |
| `Random3XorSRDeletionEveryRhs` | Theorem 5, DSR⁻, arbitrary substitution witnesses, every right-hand side | `DRefutes .SR`, any witness (rename/identify/negate/fix any number of variables); exponent `2^⌊n/d⌋` and `t ≤ n/d` with `d` **Theorem 1's** constant (`IsXorConstant d`), not `2⁵⁴⁵` / `2¹⁹⁷`. Table 1 displays only `2^Ω(n)`. |
| `Random3XorSPRDeletion` | Theorem 5, DSPR⁻, every right-hand side | DSPR⁻; `t ≤ n/2¹⁹⁷`. |
| `Random3XorMixedDeletion` | Theorem 5, random right-hand side | DSR⁻ with partial-assignment witnesses (DPR⁻) or witnesses moving at most `n/2¹⁹⁷` variables outside their clause. Implied by `Random3XorMixedDeletionEveryRhs`. |
| `Random3XorReleasedRATLowerBounds`, `XorReleasedOfBoundedDeletion` | Theorem 5, supporting form | DBC⁻ and DRAT⁻, `m = 19t`; every right-hand side making the system unsatisfiable. |
| `Random3XorNarrowDeletionLowerBounds`, `NarrowSPRIsNarrow` | Theorem 5, supporting form | Witness domain `≤ n/2¹⁹⁷`, released set `≤ n/2¹⁹⁷`. |
| `Xor3PolynomialDRAT`, `Xor3PolynomialDBC` | Theorem 6 | Hypothesis: every variable occurs. |
| `DRATToInPlace` | Theorem 7(a) | Pool = all `n` variables of the formula (`InPlaceER univ`). The bound `ownNamesCost n |F| k` is explicit; `F` need not mention every variable. |
| `DRATToInPlaceTwoSpare` | Theorem 7(a), two further names | |
| `InPlaceToDRAT` | Theorem 7(b) | Pool = the variables of the formula. Hypothesis: every variable occurs. |
| `InPlaceTwoSpareToDRAT` | Theorem 7(b), two further names | Hypothesis: every variable occurs. |
| `DRATIffInPlaceOneSpare` | Theorem 7(a), (b), one further name | Both directions in one statement, for tautology-free `F`; in-place ER over `n + 1` variables, all in the pool (`InPlaceER univ (embed … F)`, the same notion as `DRATToInPlaceTwoSpare`). (→) needs no occurrence hypothesis; bound `oneSpareCost n |F| k = s · binaryCost (n+1) (|F| + s)` with `s = widthTwoCost n |F| k`, `binaryCost M h = 2(h+1)(M+1) + 5h + 2M + 40`. (←) Hypothesis: every variable occurs; bound `elimBound |F| k` (one Davis–Putnam elimination, not two as for `n + 2`). Both are polynomials in `n + |F| + k`; the composite (→) has degree about 6 in `|F| + k`. The in-place run uses only OR, constant and copy gates. |
| `WidthTwoDRATSimulatesDRAT` | DRAT⁻₂ simulates DRAT⁻ (used for the one-name case) | `WidthTwoDRefutes` (see above); tautology-free `F`, no occurrence hypothesis (if no variable occurs, `∅ ∈ F`). Bound `widthTwoCost n |F| k = dpBound |F| + |F| + e · (12n + 6(dpBound |F| + e) + 10)`, `e = elimBound |F| k`. Construction: evacuate one variable `v` of `F` by Davis–Putnam, replay the refutation on `DP_v` (Lemma 15), and replace each wide RAT line by a segment of width-≤ 2 RAT lines, RUP lines and deletions that uses `v` as a free name. |
| `DBCSimulatesDRAT` | Theorem 7(c) | |
| `DRATSimulatesDSR` | Theorem 7(d) | One polynomial `q` for all formulas; hypotheses: no tautology, every variable occurs. The first conjunct (a DRAT⁻ refutation is a DSR⁻ refutation) is the inclusion of the rules. |
| `DRATSimulatesDNFResolution` | Theorem 16(a), DRAT⁻, the form with a hypothesis on the number of variables | **No unused index is assumed.** The conclusion `DRefutes .RAT F E` is a DRAT⁻ refutation: every added clause uses only variables occurring in `F` (`Definitions/BussThapen.lean`), and `F : CNF n` may mention all `n` indices. The proof needs one guard variable outside `F`; it reads `F` over `n + 1` indices (`PointerWalk.cover_inplace`), eliminates the guard from the run (`eliminate_spare_run`) and transports the run back to `n` indices (`run_unmap`), so the guard never appears in the statement. (The experimental version had a hypothesis `¬ Occurs F s` for some `s : Fin n`; it is removed.) Remaining hypotheses: `F` tautology-free; a set `S` of at least `2K` variables occurring in `F`, with `N ≤ 2^K` (the two banks of pointer variables; a formula with fewer than `2⌈log₂ N⌉` variables is not covered by this statement; `DRATSimulatesDNFResolutionEveryFormula` covers it). `DNFRefutes F (Occurs F) N w p L J`: see the next row. Bound `dnfCost K w p |F| = c (M + 2)(2M + 1 + 2(2M + 1)²)` with `M = |F| + c`, `c = dnfCoverCost K (w+1) (max p 1) |F|`, `c = O(32^K p + 16^K p w + 8^K |F|)`; for `2^K ≤ 2N` this is `O((N⁵p + N⁴pw + N³|F|)⁴)`. |
| `DNFResolutionSound` | Theorem 16, supporting: check on the definition of DNF-resolution (soundness, Section 7) | `DNFRefutes F V N w p L J` (in `PaperDefinitions.lean`): lines are sets of terms, terms sets of literals; dag-like (`i, j < k`); rules `ax` (a clause of `F` as one-literal terms), `em` (`l ∨ ¬l`), `top` (a line containing the empty term), `sub` (weakening and ∧-elimination), `cut` on a consistent term of at most `w` literals, `andI` (∧-introduction), the last three with built-in weakening; every term of every line is consistent, has at most `w` literals and variables in `V`; every line has at most `p` terms. `Res(k)` of Krajíček is `w = k`; `w = 1` contains resolution with weakening. Soundness holds for every `V`, `N`, `w`, `p`, so a satisfiable formula has no `DNFRefutes` and the hypothesis of (a) is not vacuous-by-triviality. `em` and `top` are sound extras (`top` makes the system closed under restriction, `PointerWalk.dnf_restr`). Completeness of `DNFRefutes` is not stated. |
| `FewPivotsToDNFResolution` | Theorem 16(b) | `PivotDRefutes M F E` is `DRefutes .RAT F E` with `Step .RAT` replaced by `PivotStep M` (RUP, or RAT on a literal whose variable is in `M`); a line that is both RUP and RAT on a variable outside `M` is allowed. `M` must consist of variables occurring in `F`. `K` is any number with `2^|M| (t + |M| + 2) ≤ 2^K`. The refutation obtained has terms of up to `2n` literals (it is DNF-resolution, not `Res(k)` for a fixed `k`), `pivotTerms n |M| |F| t = 2(|M| + |F| + t + 1) + 6n + 2` terms per line and at most `2^K · pivotLines n |M| |F| t` lines. The converse with the same parameter (that the DRAT⁻ refutation of (a) has few pivot variables) is not stated: the refutation of (a) is produced by eliminating a variable, which changes the pivots. |
| `DRATSimulatesDNFResolutionEveryFormula`, `DNFCostDRATPoly` | Theorem 16(a), DRAT⁻ (no condition on the number of variables) | Hypotheses: `F` tautology-free; `DNFRefutes F (Occurs F) N w p L J`. No set `S`, no `K`. Bound `dnfCostDRAT N w p |F| = max (dnfCost K w p |F|) (4^K)` with `K = ⌈log₂ N⌉` (`Nat.clog 2 N`; `K = 0` for `N ≤ 1`). Proof: if at least `2K` variables occur in `F`, the `DRATSimulatesDNFResolution` at this `K` (`N ≤ 2^K`); otherwise `F` is unsatisfiable (`DNFResolutionSound`) and has fewer than `2K` occurring variables, so `BruteForceRefutation` gives at most `2^(2K)` steps. The polynomial bound is a separate statement, `DNFCostDRATPoly`: `∃ C k, ∀ N w p f, dnfCostDRAT N w p f ≤ C (N + w + p + f + 1)^k`; the constants are not explicit in the statement (the proof gives `C = 2^k` for a fixed numeral `k`). |
| `DBCSimulatesDNFResolution`, `DNFCostDBCPoly` | Theorem 16(a), DBC⁻ | The conclusion `DRefutes .BC F E` is a DBC⁻ refutation: every added clause is RUP or blocked, non-tautological and on variables occurring in `F`; deletion is unrestricted; size is `E.length`, deletions included. Hypotheses as in the previous row. Bound `dnfCostDBC N w p |F| n = max (d · bcCost n (|F| + d)) (4^K)`, `d = dnfCost K w p |F|`, `K = ⌈log₂ N⌉`: the DRAT⁻ refutation of (a) with at most `d` steps, replayed by Theorem 7(c) (`DBCSimulatesDRAT`), or brute force. The bound depends on `n`, the number of variable indices of `F : CNF n` (through `bcCost`), not only on the variables that occur. `DNFCostDBCPoly`: `∃ C k, ∀ N w p f n, dnfCostDBC N w p f n ≤ C (N + w + p + f + n + 1)^k`. The statement is about refutations of `F` that may use every clause of `F`; the bound grows with `|F|` (the library lemma `Redundancy.DnfBC.dbc_simulates_dnf_sub` gives `|F ∖ F'| + dnfCostDBC N w p |F'| n` for a refutation of a subformula `F'`; it is not a statement of `Statement.lean`). |
| `BruteForceRefutation` | Theorem 16(a), supporting: the case of few variables | For every rule `R` of `Definitions/BussThapen.lean` (BC, RAT, SPR, PR, SR) and every unsatisfiable `F`; `S` is any finite set containing the occurring variables; the bound is `2^(|S|+1)` steps (the proof gives `2^(|S|+1) − 1` RUP additions and no deletion). `F` may contain tautologies. |
| `ResKIsDNFResolution` | Theorem 16(a), `Res(k)` is DNF-resolution | `ResKRefutes F V N k p L J` (in `PaperDefinitions.lean`) has the same fields as `DNFRefutes` with `ResKOk` in place of `DNFOk`. The rules of `ResKOk` are equalities between lines with explicit side formulas: `ax` (a clause of `F` as one-literal terms), `em` (`l ∨ ¬l`), `weak` (`L m = L i ∪ B`), `andE` (`L i = insert T A`, `L m = insert T' A`, `T' ⊆ T`), `andI` (`L i = insert T₁ A`, `L j = insert T₂ B`, `L m = insert (T₁ ∪ T₂) (A ∪ B)`), `cut` (`L i = insert T A`, `L j = B ∪ {¬l : l ∈ T}`, `L m = A ∪ B`). Lines are finite sets of terms, so contraction and exchange are implicit, and a term may also belong to the side formula. As in `DNFRefutes`, every term of every line is consistent, has at most `k` literals and variables in `V`, and every line has at most `p` terms; the rule `top` of `DNFRefutes` is not a rule of `ResKRefutes`. The conclusion is a `DNFRefutes` with the same `N`, `p`, the same lines `L` and `w = k`; the justifications are `(J m).toDNF` (`weak`, `andE` ↦ `sub`). The converse inclusion is not stated. That this is the system `Res(k)` of the literature is a reading of the definition, not a Lean statement. |
| `DBCSimulatesResK` | Theorem 16(a), DBC⁻ simulates `Res(k)` | `ResKIsDNFResolution` at `V = Occurs F`, then `DBCSimulatesDNFResolution` with `w = k`; the same bound `dnfCostDBC N k p |F| n`, polynomial in `N + k + p + |F| + n` (no factor `2^k`). |
| `DsrSimulatesERIffDrat` | Theorem 7(d), Corollary 8(i) | `DsrSimulatesER` is `DratSimulatesER` with `DRefutes .SR`. |
| `DratSimulatesERIffInPlace` | Corollary 8, (i) ⇔ (ii) | Both sides quantify over a polynomial bound in `N + |F| + size`. |
| `DratSimulatesERIffUnpad` | Corollary 8, (i) ⇔ (iv) | `Unpad q` (in `PaperDefinitions.lean`) bounds the refutation of `F` by `q (n + m + |F| + s)`. `pad F u m : CNF (n + m)`; the chain names are the last `m` variables; `Pad_0(F, u) = F`. |
| `PadOfER`, `PadIsSpare` | Corollary 8, proof and discussion | The ER refutation is over `n + t` variables; DRAT with `m` new variables is `DRefutesFrom .RAT (full (n + m)) (embed … F)`, as in `DratSpareSimulatesER`. |
| `CollapsePadding`, `UnpadFrozen` | Proposition 18 | `CollapsibleRefutes` requires every added clause to be collapsible and non-tautological, and puts no condition on deletions. `UnpadFrozen` asks that every literal of every added or deleted clause be on one of the first `n` variables. |
| `DratSpareSimulatesER`, `DratSimulatesERIffSpare` | Corollary 8, (i) ⇔ (iii) | The DRAT refutation is of `F` read over `n + c` variables (`embed`); the `c` new variables occur nowhere in `F`, and every added clause may use all `n + c` variables (occurrence set `full (n + c)`). Size counts all steps, deletions included. For each fixed `c` the bound is a polynomial whose degree grows with `c` (from a bound `C (x + 1)^k` with `c` new variables the proof gives one of degree `4^c · max(k, 1)`: removing one variable costs `|F| + s ↦ 21 (|F| + s + 1)⁴`). `c = 0` is `DratSimulatesER` (`ConstantSpare.dratSpareSimulatesER_zero_iff`). |
| `SpareVariablesLowerBoundSR` | Theorem 9 | Buss and Thapen's rule in the hypothesis; see above. |
| `SpareVariablesLowerBound` | Theorem 9, permissive form | Hypothesis for the permissive rule; see above. |
| `Random3XorSpareVariableLowerBounds`, `RandomRegular3CnfSpareVariableLowerBounds` | Theorem 9 on the random models | Buss and Thapen's rules only; `2^⌊(b+1)/2^t⌋ / 4` additions. |
| `SRSeparatedFromPR` | Proposition 10 | Explicit family; `n = 2317·s¹⁰`. |
| `Random3XorUpperBounds` | Proposition 11(a) | |
| `RandomRegular3CnfBoundedERLowerBound` | Proposition 11(b) | `P ≥ 8`; measures as above. |
| `RandomRegular3CnfInPlaceBoundedLowerBound`, `InPlaceERLabelledSound`, `InPlaceERLabelledComplete`, `AffineInPlaceDegreeOne`, `BoundedERDegreeLinear` | Corollary 12 | Any pool, any number of spare variables, arbitrary deletion. |
| `RandomRegular3CnfInPlaceMulDepthLowerBound` | Corollary 12, multiplicative depth | `s = 2^d`. |
| `RandomRegular3CnfInPlaceMixedLowerBound` | Corollary 12, mixed definitions | `P ≥ 8`. `LowerBoundInPlaceMixed`: every definition, as a function of the starting names, satisfies one clause of `MixedBounded s` (it depends on at most `s` coordinates; or has `𝔽₂`-degree `≤ s`; or real degree `≤ s`, `DegreeLE ℝ`; or is a threshold `[θ ≤ ∑ wᵢxᵢ]` with integer weights, `∑|wᵢ| ≤ s`), and different definitions may satisfy different clauses. Any pool, any number `t` of further names, arbitrary deletion; `1 ≤ s`, `8s ≤ D` with `D = boundedERDegree P N`; the bound is `exp(⌊D/4s⌋ / (2 C_P^s)) ≤ 2|F| + k`. The depth condition is not a clause of `MixedBounded`; it is in `RandomRegular3CnfInPlaceBoundedLowerBound`, for refutations all of whose definitions satisfy it. |
| `RandomRegular3CnfProjectedLowerBound` | Proposition 13 | `P ≥ 8`. A `KRun d B` is an in-place run with RUP lines in which every definition is labelled *eliminated* (its name joins the list `T`) or *kept* (it reads no name of `T`, its new meaning has `𝔽₂`-degree `≤ d`, and its name leaves `T`). `B` is any predicate that holds after every RUP line and implies that at most `t` names of `T` occur in the present clauses and that at most `M` clauses are present. The paper's high names are one such labelling. The formula is read over `3N + s` names, the paper's `n'`; the `s` further names mean `false` at the start (`padFalse`). `1 ≤ d`, `8d ≤ D`; the bound is `exp(⌊D/4d⌋ / (2 C_P^d)) ≤ 2|F| + k((2(3N + s) + 1)(3M)^(2^t) + 1)`. |
| `AffineKRun` | Proposition 13, the 3-XOR refutation (not stated in the paper) | In-place extended resolution with affine definitions only (`InPlaceERAffine`) is a `KRun 1 B` with `B Γ T ⇔ T = []`, so no name is eliminated, from any start whose meanings have `𝔽₂`-degree `≤ 1`. It holds for every formula and states no size bound; it shows that the restriction of Proposition 13 at `t = 0` does not exclude in-place Gaussian elimination. |
| `RandomRegular3CnfWeightedDRATLowerBound` | Proposition 14 | `P ≥ 8`. |
| `RupDavisPutnam` | Lemma 15 | |
| `EliminateSpareVariableStrong` | Proposition 17 | See above. |
| `EliminateSpareVariable` | Proposition 17, permissive form | See above. |
| `Barrier` | Section 8 | |
| `SimpleRegularCharacterisation`, `SimpleRegularExists`, `ConfigurationModelFibres` | the regular model (Section 2, *Random formulas*) | |
| `RuleHierarchy`, `SoundAndComplete` | Section 2 (order of the rules); soundness and completeness | |
| `SRDoesNotSimulateFrege`, `FregeSimulatesLK`, `Random3XorFregeUpperBound`, `FregeRulesSound`, `FregeImplicationallyComplete`, `FregeSound` | Introduction, question 1, and Proposition 11(a), for Frege | The Frege system is Shoenfield's (`Definitions/Frege.lean`). A clause enters a derivation as the disjunction `l ∨ (l₁ ∨ (… ∨ l_k))` of any list whose members are exactly its literals, so the empty clause cannot be written and `FregeSimulatesLK` assumes `∅ ∉ F`. A refutation contains some formula and its negation. Size counts one symbol per variable occurrence and per connective, as `lkSize` does for literals; variable indices are not counted. The language has no constants: the translation writes `⊤` as `¬x₀ ∨ x₀` for the first variable. `FregeImplicationallyComplete` is stated for derivations from an arbitrary finite list of formulas as hypotheses (`FregeDerivation`), of which derivations from clauses are the special case `FregeProof`; it carries no size bound. |
| `EliminationBlowupClosedForm` | Theorems 4(a) and 5 | Pure arithmetic on `eliminationBlowup`. |
| `SRDoesNotSimulateLK` | Introduction, question 1 (Theorem 1 with Proposition 11(a)) | LK is the sequent calculus with cut; for Frege see `SRDoesNotSimulateFrege`. The refutation `L` and the lower bound concern the same CNF `X.cnf`. `Poly q` only bounds `q` from above, so `q` need not be monotone. Asserts both `X.Unsat` and `Unsat X.cnf`, and that every variable occurs. |
| `SRDoesNotSimulateLKStrong`, `SRDoesNotSimulateFregeStrong`, `NoRuleSimulatesLK`, `NoRuleSimulatesFrege` | Section 7, the formal answer to question 1 (Theorem 1 with Proposition 11(a)) | The polynomial is applied to `n + |F| + s`, in this order, as in `DRATSimulatesDSR` and `DratSimulatesER`: `n` the number of variables, `|F|` the number of clauses, `s` the size of the LK or Frege refutation in symbols. The size of the refutation in BC⁻, …, SR⁻ is its number of lines. The first two statements add to `SRDoesNotSimulateLK` and `SRDoesNotSimulateFrege` the conclusion that `X.cnf` has no tautology. The last two quantify over the five rules and negate a simulation restricted to formulas without tautology in which every variable occurs, the hypotheses of `DRATSimulatesDSR`; this is stronger than negating a simulation of all formulas. They say nothing about the time to compute a conversion. |
| `SPRNotPolyOn3Xor` | Introduction, question 2, without deletion (Theorem 1) | Quantifies over all five rules, so it covers SPR⁻ and SR⁻; the size measure is `|F|`, the number of clauses of `X.cnf`. With deletion: `Xor3PolynomialDRAT`, `Xor3PolynomialDBC`. |
| `LKSound`, `ERSound`, `TreeResLinSound` | soundness of the systems of Proposition 11(a) | `ERSound` reads `F` over any `N ≥ n` variables, as `EasyXor` does. |

Supporting statements, formalised but neither claimed nor refereed in the paper:

| Proposition in `Statement.lean` | Remarks |
|---|---|
| `RandomRegular3CnfResLinLowerBound`, `RandomRegular3CnfRatResLinLowerBound`, `RandomRegular3CnfPCLowerBound` | Dag-like Res(⊕), RAT over Res(⊕), semantic `ΣΠΣ`-PC; `P ≥ 8`. |
| `RandomRegular3CnfResPCLowerBound` | `Res(PC_r)` over `𝔽₂`; `P ≥ 8`. |
| `RandomRegular3CnfRegisterLowerBounds`, `RegistersGeneraliseOneAtATime` | Registers; DBC⁻ … DPR⁻; `k = 1` is the regime of Theorem 4(b). |
| `RandomRegular3CnfERProxyLowerBound`, `ExactIsProxy`, `ProxyStrict` | Proxies modulo the low-degree ideal of the formula. |
| `PoolLowerBound` | The pool of in-place extended resolution. |
| `HostedInDRATCubic`, `HostedInDRAT`, `HostingSimulation`, `HostedERInDRAT`, `SpareHostedInDRAT`, `HostingLimit`, `EvacuateRestore` | Hosted extended resolution. Every variable occurs in `F`; no tautology in `F`. |
| `RoomyERInDRAT`, `RoomOfBoundedOccurrence` | Greedy hosting when there is room. |
| `Random3XorNarrowReleasedLowerBounds` | The size of the kernel-closed set is not bounded. |
| `Random3XorFarRightHandSides` | Random right-hand sides are far from satisfiable. |
