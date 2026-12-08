# Modules

Line counts include comments. `Challenge.lean` is not part of the default build.
Total: 421 modules, 119450 lines (without `Challenge.lean` and `scripts/`).

## Definitions from the literature

5 files, 1103 lines.

| Module | Lines | Title |
|---|---|---|
| `Definitions/BussThapen.lean` | 178 | Clauses, unit propagation, and the redundancy rules BC, RAT, SPR, PR, SR |
| `Definitions/ExtendedResolution.lean` | 128 | Resolution with weakening, and extended resolution |
| `Definitions/OtherSystems.lean` | 300 | Two further proof systems: Res(⊕) and the sequent calculus |
| `Definitions/Frege.lean` | 108 | A Frege system (Shoenfield's system) |
| `Definitions/Examples.lean` | 389 | Checks on the definitions of `Definitions/BussThapen.lean` |

## Definitions of the paper, statements, solutions

5 files, 3786 lines.

| Module | Lines | Title |
|---|---|---|
| `PaperDefinitions.lean` | 1487 | Definitions introduced in the paper |
| `Statement.lean` | 1246 | The theorems |
| `Challenge.lean` | 338 | The theorems, with the proofs left open |
| `Solution.lean` | 305 | The theorems, proved |
| `Redundancy.lean` | 410 |  |

## `Redundancy/Bridge/`: Translation to the statements of `Statement.lean`

31 files, 7017 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Bridge/Answers.lean` | 161 | Answers to the questions of Buss and Thapen |
| `Redundancy/Bridge/Barrier.lean` | 81 | The barrier of Section 8 |
| `Redundancy/Bridge/BoundedDefinitions.lean` | 308 | Bounded definitions, resolution over polynomials, proxies |
| `Redundancy/Bridge/Cnf.lean` | 84 | Lower bounds for random 3-CNF in the rules of Buss and Thapen |
| `Redundancy/Bridge/Corollaries.lean` | 127 | Consequences in the rules of Buss and Thapen |
| `Redundancy/Bridge/DnfResolution.lean` | 167 | Theorem 16: soundness of DNF-resolution, DRAT⁻ simulates it, few pivot variables |
| `Redundancy/Bridge/DnfResolutionBC.lean` | 163 | Theorem 16(a): DBC⁻ and DRAT⁻ simulate DNF-resolution and `Res(k)` |
| `Redundancy/Bridge/Frege.lean` | 103 | The Frege system: soundness, implicational completeness, simulation of LK, Proposition 11(a) and question 1 for Frege; closed form of the elimination loss |
| `Redundancy/Bridge/Hosting.lean` | 225 | Hosted extended resolution (supporting, not in the paper) |
| `Redundancy/Bridge/LowerBounds.lean` | 180 | Lower bound predicates on clauses |
| `Redundancy/Bridge/Main.lean` | 761 | From the library to the statements of `Statement.lean` |
| `Redundancy/Bridge/MixedDefinitions.lean` | 329 | Corollary 12, mixed definitions |
| `Redundancy/Bridge/MultiplicativeDepth.lean` | 92 | Corollary 12 for definitions of bounded multiplicative depth |
| `Redundancy/Bridge/NonSimulation.lean` | 129 | Question 1 in the size measure of the simulations |
| `Redundancy/Bridge/OtherSystems.lean` | 615 | Proposition 11: other proof systems |
| `Redundancy/Bridge/PoolLowerBound.lean` | 72 | The pool of in-place extended resolution (supporting, not in the paper) |
| `Redundancy/Bridge/ProjectedRuns.lean` | 1066 | Proposition 13: projecting in-place extended resolution onto its low-degree definitions |
| `Redundancy/Bridge/ReleasedVariables.lean` | 310 | Released variables: from the library to the statements |
| `Redundancy/Bridge/RestrictionGadget.lean` | 43 | Restrictions and Buss and Thapen's Lemma 2.2 |
| `Redundancy/Bridge/Spare.lean` | 365 | Spare variables: Theorem 9, Lemma 15, Proposition 17 |
| `Redundancy/Bridge/SpareSystems.lean` | 77 | Spare variables with the rule of Buss and Thapen |
| `Redundancy/Bridge/SystemSoundness.lean` | 233 | Soundness of the comparison systems |
| `Redundancy/Bridge/Systems.lean` | 264 | Set-blocked clauses and the systems on clauses |
| `Redundancy/Bridge/WeightedDRAT.lean` | 120 | Weighted DRAT⁻ |
| `Redundancy/Bridge/XorDichotomy.lean` | 118 | Deletion against no deletion on 3-XOR |
| `Redundancy/Bridge/XorEveryRhs.lean` | 121 | Theorem 5 for every right-hand side |
| `Redundancy/Bridge/XorLowerBounds.lean` | 96 | Lower bounds for random 3-XOR systems on clauses |
| `Redundancy/Bridge/XorNarrow.lean` | 161 | Narrow witnesses on 3-XOR systems |
| `Redundancy/Bridge/XorSRReleased.lean` | 55 | Theorem 5 for DSR⁻ with arbitrary witnesses, every right-hand side (Theorem 1's constant) |
| `Redundancy/Bridge/XorSmallDomain.lean` | 308 | Witnesses with a small domain, and mixed witnesses, on 3-XOR systems |
| `Redundancy/Bridge/XorUpperBounds.lean` | 83 | Upper bounds for random 3-XOR systems in other systems |

## `Redundancy/Clausal/`: The clause-level layer: the rules of `Definitions/` against the library's checked steps on faces

17 files, 3909 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Clausal/Basic.lean` | 102 | The clause-level layer of the library |
| `Redundancy/Clausal/Deletion.lean` | 480 | Refutations with deletion on clauses |
| `Redundancy/Clausal/ER.lean` | 534 | Extended resolution on clauses and in-place extended resolution |
| `Redundancy/Clausal/ExtendedResolution.lean` | 907 | Extended resolution on faces and on clauses |
| `Redundancy/Clausal/Faces.lean` | 64 | Clauses and faces of the cube |
| `Redundancy/Clausal/Parity/Basic.lean` | 156 | Extended resolution with names from a fixed set |
| `Redundancy/Clausal/Parity/Deletion.lean` | 52 | Upper bounds with deletion, on clauses |
| `Redundancy/Clausal/Parity/Frontier.lean` | 129 | Lower and upper bounds with deletion, on clauses |
| `Redundancy/Clausal/Parity/RATOverResLin.lean` | 52 | RAT over Res(⊕) on clauses |
| `Redundancy/Clausal/Parity/RepairMaps.lean` | 45 | DRAT⁻ derivations with repair maps on clauses |
| `Redundancy/Clausal/ParitySystems.lean` | 82 | Parity systems as 3-XOR systems |
| `Redundancy/Clausal/RandomXor.lean` | 77 | Random 3-XOR systems on clauses |
| `Redundancy/Clausal/ResLin.lean` | 145 | Res(⊕) on clauses |
| `Redundancy/Clausal/Rules.lean` | 582 | The redundancy rules as checked steps on faces |
| `Redundancy/Clausal/SequentCalculus.lean` | 292 | The sequent calculus on clauses |
| `Redundancy/Clausal/SequentCalculusSize.lean` | 30 | The size of a sequent |
| `Redundancy/Clausal/UnitPropagation.lean` | 180 | Unit resolution and unit propagation |

## `Redundancy/WalkSeparation/`: SR⁻ against PR⁻ on clauses (Proposition 10)

4 files, 836 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/WalkSeparation/Proof.lean` | 294 | The separation of SR⁻ from PR⁻ |
| `Redundancy/WalkSeparation/Statement.lean` | 63 | The walk systems and the SR⁻/PR⁻ separation |
| `Redundancy/WalkSeparation/SubstitutionSteps.lean` | 331 | Short SR⁻ refutations of walk systems |
| `Redundancy/WalkSeparation/Systems.lean` | 148 | Walk systems on clauses |

## `Redundancy/Cnf/`: 3-CNF lower bounds (Theorem 2)

55 files, 10319 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Cnf/Autarky.lean` | 39 | Autarkies and inert maps |
| `Redundancy/Cnf/Blocked.lean` | 139 | Constant witnesses, renamings and blocked clauses |
| `Redundancy/Cnf/Critical/Blocks.lean` | 351 | Blocks of critical clauses |
| `Redundancy/Cnf/Critical/GraphWalks.lean` | 469 | Counting connected sets by walks |
| `Redundancy/Cnf/Critical/Parameters.lean` | 71 | Constants of the restrictions for two critical clauses |
| `Redundancy/Cnf/Critical/Peeling.lean` | 464 | Peeling sets of centres |
| `Redundancy/Cnf/Critical/PinnedCore.lean` | 94 | A pinned core next to released clusters |
| `Redundancy/Cnf/Critical/RadiusConstants.lean` | 47 | Radii for the two-critical-clause families |
| `Redundancy/Cnf/Critical/RobustCentres.lean` | 350 | Robust centres and relative peeling |
| `Redundancy/Cnf/Critical/SmallSets.lean` | 414 | Small sets of centres |
| `Redundancy/Cnf/Critical/SparseFromExpansion.lean` | 46 | Local sparsity from expansion |
| `Redundancy/Cnf/Critical/TwoCritical.lean` | 289 | Two critical clauses: the SR⁻ lower bound |
| `Redundancy/Cnf/Critical/WidthParameters.lean` | 76 | Width parameters of the two-critical-clause argument |
| `Redundancy/Cnf/ExtensionOracle.lean` | 57 | The extension oracle of a CNF |
| `Redundancy/Cnf/Final.lean` | 79 | Conditional assembly for sparse 3-CNF formulas |
| `Redundancy/Cnf/Fold.lean` | 375 | Maps that are not injective |
| `Redundancy/Cnf/LargeWitness/ClosePackage.lean` | 81 | Restrictions at any line width |
| `Redundancy/Cnf/LargeWitness/Count.lean` | 433 | Counting witnesses with union-closed sets |
| `Redundancy/Cnf/LargeWitness/CountFinite.lean` | 294 | Union-closed witnesses from candidates |
| `Redundancy/Cnf/LargeWitness/CountLayered.lean` | 209 | Forced values: the counting step |
| `Redundancy/Cnf/LargeWitness/CountPool.lean` | 551 | Candidates for the forced-value count |
| `Redundancy/Cnf/LargeWitness/Finite.lean` | 376 | Union-closed sets of centres |
| `Redundancy/Cnf/LargeWitness/FinitePackage.lean` | 96 | The package with supports |
| `Redundancy/Cnf/LargeWitness/ThreeValues.lean` | 370 | Three values on a small set |
| `Redundancy/Cnf/LocalDeficit/Basic.lean` | 79 | Local deficit |
| `Redundancy/Cnf/LocalDeficit/NearRigid.lean` | 424 | Near-rigid signed maps |
| `Redundancy/Cnf/LocalDeficit/NearRigidDeficit.lean` | 63 | Local deficit from paired signs |
| `Redundancy/Cnf/LocalDeficit/NearRigidLarge.lean` | 193 | Near-rigidity for many moved variables |
| `Redundancy/Cnf/LocalDeficit/NearRigidLayered.lean` | 37 | Structural hypotheses of near-rigidity |
| `Redundancy/Cnf/LocalDeficit/NearRigidLonely.lean` | 228 | Local deficit from lonely clauses |
| `Redundancy/Cnf/LocalDeficit/Sharp.lean` | 75 | Local deficit with a better slope |
| `Redundancy/Cnf/LocalDeficit/SharpClose.lean` | 38 | Local deficit above the heavy count |
| `Redundancy/Cnf/LocalDeficit/SharpLonely.lean` | 398 | Lonely clauses: the second moment |
| `Redundancy/Cnf/LocalDeficit/SharpTail.lean` | 171 | The sign first moment with the exact rate |
| `Redundancy/Cnf/MapBound/CoveredHeavy.lean` | 121 | Covered clauses and the local deficit |
| `Redundancy/Cnf/MapBound/CoveredHeavyBound.lean` | 45 | The obstruction bound for every witness |
| `Redundancy/Cnf/MapBound/HeavyFinal.lean` | 58 | The heavy part of the map bound |
| `Redundancy/Cnf/MapBound/HeavyWhp.lean` | 170 | Heavy mapped clauses |
| `Redundancy/Cnf/MapBound/LightMaps.lean` | 57 | Light vertex maps |
| `Redundancy/Cnf/MapBound/LightMapsClauses.lean` | 79 | Light maps and mapped clauses |
| `Redundancy/Cnf/MapBound/LightMapsCount.lean` | 96 | Counting light vertex maps |
| `Redundancy/Cnf/MapBound/LightMapsProbability.lean` | 62 | The light count with any failure probability |
| `Redundancy/Cnf/Range.lean` | 427 | SR⁻ lower bounds with a range of literal degrees |
| `Redundancy/Cnf/RangeGuard.lean` | 91 | Single occurrences and blocked clauses |
| `Redundancy/Cnf/SafeRestrictions.lean` | 513 | Safe restrictions |
| `Redundancy/Cnf/SafeRestrictionsChain.lean` | 145 | The PR⁻ chain with safe restrictions |
| `Redundancy/Cnf/SmallThreshold.lean` | 95 | Witnesses moving few variables |
| `Redundancy/Cnf/Sparse/Binomials.lean` | 106 | Binomial estimates |
| `Redundancy/Cnf/Sparse/ConstantBounds.lean` | 68 | Bounds on the constants |
| `Redundancy/Cnf/Sparse/Constants.lean` | 52 | Constants for sparse 3-CNF formulas |
| `Redundancy/Cnf/Sparse/Inequalities.lean` | 126 | Elementary inequalities for occurrence sparsity |
| `Redundancy/Cnf/Sparse/Numerics.lean` | 52 | A numerical inequality |
| `Redundancy/Cnf/Sparse/Restrictions.lean` | 290 | Restrictions for sparse 3-CNF formulas of bounded degree |
| `Redundancy/Cnf/Sparse/Signs.lean` | 48 | Sign vectors |
| `Redundancy/Cnf/SpreadRestrictions.lean` | 142 | Spread restrictions for sparse 3-CNF formulas |

## `Redundancy/Counting/`: Counting over restrictions (Section 4)

3 files, 430 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Counting/MetaTheorem.lean` | 351 | Counting over restrictions |
| `Redundancy/Counting/MetaTheoremExp.lean` | 51 | Expansion families for an arbitrary CNF |
| `Redundancy/Counting/MetaTheoremXor.lean` | 28 | The meta-theorem on random 3-XOR systems |

## `Redundancy/Deletion/`: Deletion regimes (Theorems 3, 4, 5, Proposition 14)

48 files, 15340 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Deletion/BoundedErasure.lean` | 477 | Deletion of boundedly many input clauses: the families |
| `Redundancy/Deletion/BoundedErasureHall.lean` | 322 | Hall's condition for few deleted clauses |
| `Redundancy/Deletion/BoundedErasureLocal.lean` | 36 | Hitting few clauses twice |
| `Redundancy/Deletion/BoundedErasureLowerBound.lean` | 52 | Deletion of boundedly many input clauses: the zone |
| `Redundancy/Deletion/BoundedErasureMany.lean` | 40 | The sparsity radius for deleted clauses |
| `Redundancy/Deletion/BoundedErasureSystems.lean` | 114 | Deletion of boundedly many input clauses, in Buss and Thapen's systems |
| `Redundancy/Deletion/DRATBudget.lean` | 106 | DRAT⁻ with the deleted input clauses recorded |
| `Redundancy/Deletion/DRATGlobal.lean` | 58 | Faces of parity systems |
| `Redundancy/Deletion/DRATLower.lean` | 73 | The repair map of a DRAT⁻ derivation |
| `Redundancy/Deletion/DRATRepairDegree.lean` | 180 | A size lower bound for DRAT⁻ with low-degree repair maps |
| `Redundancy/Deletion/DRATRepairDegreeRandom.lean` | 65 | Low-degree repair maps on random 3-CNF |
| `Redundancy/Deletion/DRATRepairMaps.lean` | 326 | DRAT⁻ and the degree of its repair map |
| `Redundancy/Deletion/DRATRepairTseitin.lean` | 161 | Repair maps on Tseitin formulas |
| `Redundancy/Deletion/DRATRestrictionTradeoff.lean` | 158 | A size–restriction trade-off for DRAT⁻ |
| `Redundancy/Deletion/DRATSizeKeep.lean` | 320 | DRAT⁻ that keeps the input |
| `Redundancy/Deletion/DRATTight.lean` | 84 | Tight sets of parity constraints |
| `Redundancy/Deletion/DRATWidth.lean` | 79 | Narrow DRAT⁻ refutations |
| `Redundancy/Deletion/DRATXorChain.lean` | 302 | Gaussian elimination in place |
| `Redundancy/Deletion/DeletionBudget.lean` | 323 | Rigidity for the residual formula |
| `Redundancy/Deletion/EliminationLowerBound.lean` | 143 | Releasing variables by elimination |
| `Redundancy/Deletion/ExtensionLowerBound.lean` | 118 | Recycled definitions counted by epochs |
| `Redundancy/Deletion/FreedVariable.lean` | 363 | Derivations with released variables |
| `Redundancy/Deletion/FreedVariableLowerBound.lean` | 475 | Released variables and far-apart deleted clauses |
| `Redundancy/Deletion/FreedVariableSystems.lean` | 416 | Released variables in Buss and Thapen's systems |
| `Redundancy/Deletion/FreedVariables.lean` | 796 | Lines that read few released variables |
| `Redundancy/Deletion/Implied.lean` | 456 | Deletion of implied clauses |
| `Redundancy/Deletion/ImpliedDeletionSystems.lean` | 47 | Implied deletion against arbitrary deletion on 3-XOR |
| `Redundancy/Deletion/KeepInput.lean` | 190 | Deletion that keeps the input |
| `Redundancy/Deletion/KeepInputSystems.lean` | 180 | Deletion that keeps the input, in Buss and Thapen's systems |
| `Redundancy/Deletion/KeepInputXor.lean` | 264 | Deletion that keeps the input on random 3-XOR systems |
| `Redundancy/Deletion/PinnedCoreSystems.lean` | 198 | A core of deleted clauses on random regular 3-CNF |
| `Redundancy/Deletion/Registers.lean` | 844 | Released variables read as registers (supporting, not in the paper) |
| `Redundancy/Deletion/RegistersSystems.lean` | 326 | Registers on random regular 3-CNF (supporting, not in the paper) |
| `Redundancy/Deletion/WeightedDRAT.lean` | 198 | DRAT⁻ with weighted RAT steps, on faces |
| `Redundancy/Deletion/WeightedDRATLowerBound.lean` | 192 | The lower bound for weighted DRAT⁻ |
| `Redundancy/Deletion/WeightedDRATRestriction.lean` | 746 | Restrictions of Res(PC) refutations on a set of variables |
| `Redundancy/Deletion/XorEasyWithDeletion.lean` | 137 | Parity constraints and deletion |
| `Redundancy/Deletion/XorEveryRhs.lean` | 613 | Deleted input clauses of 3-XOR systems: mixed witnesses for every right-hand side |
| `Redundancy/Deletion/XorEveryRhsReads.lean` | 385 | Deleted input clauses of 3-XOR systems: witnesses reading few variables |
| `Redundancy/Deletion/XorMixedWitnesses.lean` | 371 | Deleted input clauses of 3-XOR systems: mixed witnesses |
| `Redundancy/Deletion/XorNarrow.lean` | 466 | Narrow witnesses on 3-XOR systems |
| `Redundancy/Deletion/XorNarrowSystems.lean` | 162 | Narrow witnesses and deleted input clauses |
| `Redundancy/Deletion/XorReleased.lean` | 507 | Released variables on 3-XOR systems |
| `Redundancy/Deletion/XorReleasedSystems.lean` | 211 | Released variables on random 3-XOR systems |
| `Redundancy/Deletion/XorRobust.lean` | 366 | Rigidity relative to the equations avoiding a set of variables |
| `Redundancy/Deletion/XorSRReleased.lean` | 2013 | DSR⁻ with released variables and arbitrary substitution witnesses, every right-hand side (Theorem 1's constant) |
| `Redundancy/Deletion/XorSmallDomain.lean` | 424 | Deleted input clauses of 3-XOR systems: witnesses of small domain |
| `Redundancy/Deletion/XorSmallDomainSimulation.lean` | 457 | Released variables with witnesses of small domain: the simulation |

## `Redundancy/Foundations/`: Shared infrastructure: faces of the cube, resolution, polynomials

25 files, 5428 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Foundations/CaseSplitER.lean` | 56 | Case splits by sunflowers |
| `Redundancy/Foundations/Certificates.lean` | 82 | Linear equations over 𝔽₂ |
| `Redundancy/Foundations/Circuits.lean` | 196 | Multilinear polynomials on the cube |
| `Redundancy/Foundations/CoveringFamilies.lean` | 102 | Resolution with weakening on faces |
| `Redundancy/Foundations/Cube.lean` | 97 | The cube and three-literal faces |
| `Redundancy/Foundations/Expanders.lean` | 124 | Counting permutations into a set |
| `Redundancy/Foundations/ExtensionDepth.lean` | 145 | Extension variables by number and depth |
| `Redundancy/Foundations/Functional.lean` | 101 | Polynomials as functions on the corners of the cube |
| `Redundancy/Foundations/Magnification.lean` | 183 | Hardness magnification for extended resolution |
| `Redundancy/Foundations/MinimalCovers.lean` | 747 | Faces of the cube: counting and halving |
| `Redundancy/Foundations/Patterns.lean` | 351 | Faces of the cube |
| `Redundancy/Foundations/Pigeonhole.lean` | 41 | The pigeonhole principle |
| `Redundancy/Foundations/PolynomialCalculus.lean` | 189 | Polynomial calculus on the cube |
| `Redundancy/Foundations/PolynomialCalculusSize.lean` | 96 | Degree of multilinearised polynomials |
| `Redundancy/Foundations/RandomClauses/CenterBounds.lean` | 42 | Union bounds and a matching criterion |
| `Redundancy/Foundations/RandomClauses/Clauses.lean` | 37 | Signed variable sets and clauses |
| `Redundancy/Foundations/RandomClauses/Expansion.lean` | 58 | Expansion of random clause sets |
| `Redundancy/Foundations/RandomClauses/FiniteMean.lean` | 42 | Finite expectations |
| `Redundancy/Foundations/RandomClauses/Replacement.lean` | 35 | Replacing a short clause |
| `Redundancy/Foundations/Resolution.lean` | 2043 | Resolution, substitution redundancy and extended resolution on faces |
| `Redundancy/Foundations/RigidFamilyProof.lean` | 94 | Reindexing sparse families |
| `Redundancy/Foundations/RigidLarge.lean` | 32 | Unique neighbours in 3-XOR systems |
| `Redundancy/Foundations/Spectral.lean` | 62 | Polynomials of literals |
| `Redundancy/Foundations/Subcubes.lean` | 366 | Faces and substitutions on a subcube |
| `Redundancy/Foundations/WitnessImage.lean` | 107 | The image of a witness for the first line |

## `Redundancy/Hosting/`: Extension variables hosted in the input (supporting, not in the paper)

6 files, 2523 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Hosting/EvacuateRestore.lean` | 504 | Evacuating and restoring a variable inside DRAT⁻ |
| `Redundancy/Hosting/Example.lean` | 100 | A small hosted refutation |
| `Redundancy/Hosting/HostedRuns.lean` | 964 | Hosted extended resolution with fixed hosts |
| `Redundancy/Hosting/Rehosting.lean` | 630 | Changing hosts |
| `Redundancy/Hosting/Room.lean` | 251 | Room for hosts |
| `Redundancy/Hosting/SpareHosts.lean` | 74 | The two spare variables as hosts |

## `Redundancy/InPlace/`: In-place extended resolution, DRAT⁻ and DBC⁻ (Theorems 6, 7, 16, Corollaries 8, 12, Lemma 15, Proposition 18)

34 files, 14734 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/InPlace/BlockedClauses.lean` | 185 | RAT steps by blocked clauses |
| `Redundancy/InPlace/BlockedReplay.lean` | 297 | Restricting runs of in-place extended resolution |
| `Redundancy/InPlace/BoundedDefinitions.lean` | 365 | In-place extended resolution with labelled definitions |
| `Redundancy/InPlace/BoundedDefinitionsLowerBound.lean` | 181 | Lower bounds for in-place extended resolution with bounded definitions |
| `Redundancy/InPlace/Collapse.lean` | 445 | Collapsing the chain of a padded formula (Proposition 18) |
| `Redundancy/InPlace/ConstantSpare.lean` | 278 | A constant number of new variables (Corollary 8(iii)) |
| `Redundancy/InPlace/DagToDnf.lean` | 796 | A decision DAG is a DNF-resolution refutation of polynomial size |
| `Redundancy/InPlace/Defs.lean` | 241 | DRAT⁻ and extended resolution with recycled names |
| `Redundancy/InPlace/DnfResolution.lean` | 613 | DRAT⁻ polynomially simulates DNF-resolution (`Res(k)` for every `k`) |
| `Redundancy/InPlace/DnfResolutionBC.lean` | 385 | Brute force, the polynomial bounds, and `Res(k)` inside DNF-resolution |
| `Redundancy/InPlace/Equivalence.lean` | 501 | In-place elimination and its inverse |
| `Redundancy/InPlace/FewPivots.lean` | 878 | DRAT with few pivot variables gives a decision DAG |
| `Redundancy/InPlace/FreeCost.lean` | 70 | The cost of freeing names in DRAT⁻ |
| `Redundancy/InPlace/Main.lean` | 200 | DRAT⁻ and in-place extended resolution |
| `Redundancy/InPlace/MultiplicativeDepth.lean` | 73 | Multiplicative depth of definitions |
| `Redundancy/InPlace/OneSpare.lean` | 916 | DRAT⁻ on `n` names inside in-place extended resolution on `n + 1` names (Theorem 7(a), (b) with one further name) |
| `Redundancy/InPlace/OneSpareEquivalence.lean` | 170 | DRAT⁻ is polynomially equivalent to in-place extended resolution on `n + 1` names |
| `Redundancy/InPlace/OwnNames.lean` | 228 | DRAT⁻ inside in-place extended resolution on the formula's own names (Theorem 7(a)) |
| `Redundancy/InPlace/PointerWalk.lean` | 930 | The pointer walk: a decision DAG gives a DRAT refutation with `2K` pointer variables |
| `Redundancy/InPlace/PointerWalkInPlace.lean` | 334 | The pointer walk on the formula's own variables |
| `Redundancy/InPlace/PoolLowerBound.lean` | 127 | Sieve steps between slices of a corner (supporting, not in the paper) |
| `Redundancy/InPlace/PoolLowerBoundFixed.lean` | 439 | The pool of in-place extended resolution (supporting, not in the paper) |
| `Redundancy/InPlace/RatSimulation.lean` | 1028 | In-place simulation of RAT steps |
| `Redundancy/InPlace/Renaming.lean` | 324 | Renaming variables |
| `Redundancy/InPlace/Restrict.lean` | 51 | Restrictions that keep the variables |
| `Redundancy/InPlace/SeparatingMaps.lean` | 112 | Extended resolution simulates DSR⁻ |
| `Redundancy/InPlace/Space.lean` | 51 | Extended resolution in its own cube |
| `Redundancy/InPlace/SpaceVariables.lean` | 55 | Faces read on slots |
| `Redundancy/InPlace/SpareElimination.lean` | 693 | Eliminating a spare variable |
| `Redundancy/InPlace/SubstitutionRedundancy.lean` | 1070 | DRAT⁻ polynomially simulates DSR⁻ (Theorem 7(d)) |
| `Redundancy/InPlace/TwoWorlds.lean` | 536 | Two clause sets on one set of variables, guarded by a spare variable; cube covers |
| `Redundancy/InPlace/UnitPropagation.lean` | 433 | Fixpoints of unit propagation |
| `Redundancy/InPlace/Unpadding.lean` | 849 | Chain padding and unpadding (Corollary 8(iv)) |
| `Redundancy/InPlace/WidthTwo.lean` | 880 | DRAT⁻ with RAT lines of width at most two simulates DRAT⁻ (no new variables) |

## `Redundancy/Models/`: The random models (Theorems 1 to 4; Section 2, *Random formulas*)

48 files, 13703 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Models/LayeredXor/BadEvents.lean` | 208 | Random 3-XOR systems: the bad events |
| `Redundancy/Models/LayeredXor/Basic.lean` | 106 | Random 3-XOR systems: rigidity of flip witnesses |
| `Redundancy/Models/LayeredXor/Count.lean` | 405 | Random 3-XOR systems: first moments |
| `Redundancy/Models/LayeredXor/Cut.lean` | 647 | Random 3-XOR systems: cut expansion |
| `Redundancy/Models/LayeredXor/Deterministic.lean` | 259 | Random 3-XOR systems: the deterministic step |
| `Redundancy/Models/LayeredXor/EvenSets.lean` | 341 | Random 3-XOR systems: large even sets |
| `Redundancy/Models/LayeredXor/GoodSampleMasses.lean` | 501 | Random 3-XOR systems: probabilities of the bad events |
| `Redundancy/Models/LayeredXor/GoodSamples.lean` | 227 | Random 3-XOR systems: good samples |
| `Redundancy/Models/LayeredXor/Kernel.lean` | 360 | Random 3-XOR systems: the kernel |
| `Redundancy/Models/LayeredXor/Model.lean` | 405 | The random 3-XOR model |
| `Redundancy/Models/LayeredXor/ProbabilityForm.lean` | 93 | Random 3-XOR systems: the lower bound in probability form |
| `Redundancy/Models/LayeredXor/Ratio.lean` | 325 | Random 3-XOR systems: a ratio of binomials |
| `Redundancy/Models/LayeredXor/Whp.lean` | 61 | Random 3-XOR systems: the SR⁻ lower bound with high probability |
| `Redundancy/Models/Regular/BinomialEstimates.lean` | 99 | Binomial terms |
| `Redundancy/Models/Regular/ConfigurationCount.lean` | 286 | The configuration model: first moments |
| `Redundancy/Models/Regular/ConfigurationExpansion.lean` | 358 | The configuration model: expansion |
| `Redundancy/Models/Regular/ConfigurationFields.lean` | 89 | The configuration model: the structural event |
| `Redundancy/Models/Regular/ConfigurationLight.lean` | 558 | The configuration model: light vertex maps |
| `Redundancy/Models/Regular/ConfigurationLocalDeficit.lean` | 294 | The configuration model: local deficit |
| `Redundancy/Models/Regular/ConfigurationMapBound.lean` | 202 | The configuration model: the map bound |
| `Redundancy/Models/Regular/ConfigurationOccurrences.lean` | 426 | The configuration model: occurrence sparsity |
| `Redundancy/Models/Regular/ConfigurationSign.lean` | 479 | The configuration model: signs |
| `Redundancy/Models/Regular/ConfigurationSimple.lean` | 601 | The configuration model: no short configuration |
| `Redundancy/Models/Regular/ConfigurationSimpleLLL.lean` | 384 | The lopsided local lemma on a finite uniform space |
| `Redundancy/Models/Regular/ConfigurationSimpleLowerBound.lean` | 112 | The configuration model conditioned on simplicity |
| `Redundancy/Models/Regular/ConfigurationStructure.lean` | 408 | The structure theorem with balance deficit two |
| `Redundancy/Models/Regular/ConfigurationUnsat.lean` | 375 | The configuration model is unsatisfiable |
| `Redundancy/Models/Regular/Formula.lean` | 426 | From samples to formulas |
| `Redundancy/Models/Regular/FormulaCNF.lean` | 271 | Simple regular 3-CNF formulas as sets of clauses |
| `Redundancy/Models/Regular/FormulaGirth.lean` | 291 | No short configuration and girth |
| `Redundancy/Models/Regular/FormulaLowerBound.lean` | 119 | Lower bounds for simple regular 3-CNF formulas |
| `Redundancy/Models/Regular/LargeExpansion.lean` | 73 | Expansion with a large parameter |
| `Redundancy/Models/Regular/RegularCNF.lean` | 122 | Deletion lower bounds for simple regular formulas |
| `Redundancy/Models/Regular/RegularDeletion.lean` | 301 | Deletion lower bounds from the structure |
| `Redundancy/Models/Regular/RegularDeletionSystems.lean` | 130 | Implied deletion in Buss and Thapen's systems |
| `Redundancy/Models/Regular/RegularFreedVariables.lean` | 336 | Released variables for regular formulas |
| `Redundancy/Models/Regular/RegularLocalDeficit.lean` | 230 | Local deficit for the configuration model |
| `Redundancy/Models/Regular/RegularMapBound.lean` | 249 | The map bound for the configuration model |
| `Redundancy/Models/Regular/RegularOtherSystems.lean` | 468 | Other proof systems on random regular 3-CNF formulas |
| `Redundancy/Models/Regular/RegularPinnedCore.lean` | 270 | A core of deleted clauses and released variables |
| `Redundancy/Models/Regular/RegularStructure.lean` | 496 | The structure theorem with a free deficit constant |
| `Redundancy/Models/Regular/ResidualUnsat.lean` | 84 | Satisfying the residual formula |
| `Redundancy/Models/Regular/ResidualUnsatCount.lean` | 281 | Counting satisfiable residual formulas |
| `Redundancy/Models/Regular/ResidualUnsatEntropy.lean` | 158 | Entropy estimates for the residual formula |
| `Redundancy/Models/Regular/ResidualUnsatEvenDegree.lean` | 34 | The base of the first moment |
| `Redundancy/Models/Regular/ResidualUnsatSystems.lean` | 365 | Unsatisfiability after releasing a tenth of the variables |
| `Redundancy/Models/Regular/Uniform.lean` | 178 | The structure behind the SR⁻ lower bound |
| `Redundancy/Models/Regular/UniformConfiguration.lean` | 212 | The random regular sign-balanced 3-CNF |

## `Redundancy/OtherSystems/`: Other proof systems (Proposition 11, and supporting lower bounds for Res(⊕), RAT over Res(⊕), `ΣΠΣ`-PC and `Res(PC_r)` that are not in the paper)

41 files, 12283 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/OtherSystems/BCClosure.lean` | 66 | Block peeling for BC⁻ and RAT⁻ |
| `Redundancy/OtherSystems/BCClosureExpansion.lean` | 60 | Expansion of the clause sets up to a linear radius |
| `Redundancy/OtherSystems/BCClosurePeeling.lean` | 111 | Double counting through centres |
| `Redundancy/OtherSystems/BCClosureRandom.lean` | 63 | BC⁻ and RAT⁻ widths on random 3-CNF |
| `Redundancy/OtherSystems/BCLower.lean` | 64 | BC⁻ and RAT⁻ from flip-closed families |
| `Redundancy/OtherSystems/BCRestrictions.lean` | 55 | Restrictions for BC⁻ and RAT⁻ |
| `Redundancy/OtherSystems/BCRestrictionsSmallSupport.lean` | 280 | BC⁻ and RAT⁻ size lower bounds with restrictions of small support |
| `Redundancy/OtherSystems/BCXor.lean` | 353 | RAT over Res(⊕) |
| `Redundancy/OtherSystems/BCXorCriticality.lean` | 530 | Criticality constraints for RAT over Res(⊕) |
| `Redundancy/OtherSystems/BCXorDegree.lean` | 520 | A degree lower bound with criticality constraints |
| `Redundancy/OtherSystems/BCXorExpansion.lean` | 417 | Expansion of the two-sorted system |
| `Redundancy/OtherSystems/DegreeCover.lean` | 87 | The degree of a pattern |
| `Redundancy/OtherSystems/DegreeCoverPoints.lean` | 120 | Indicators of points |
| `Redundancy/OtherSystems/DegreeSize.lean` | 193 | Pang's degree–size relation for Res(⊕) |
| `Redundancy/OtherSystems/DegreeSizeCorollaries.lean` | 57 | Consequences of Pang's degree–size relation |
| `Redundancy/OtherSystems/DegreeSizeForms.lean` | 74 | The degree–size relation in the forms used |
| `Redundancy/OtherSystems/DegreeSizeKernel.lean` | 461 | Kernel growth and the common multiplier |
| `Redundancy/OtherSystems/DegreeSizeKernelHigher.lean` | 319 | Kernel growth for generators of higher degree |
| `Redundancy/OtherSystems/DepthThreePC.lean` | 704 | Semantic depth-three polynomial calculus |
| `Redundancy/OtherSystems/DepthThreePCRandom.lean` | 43 | Depth-three polynomial calculus on random 3-CNF |
| `Redundancy/OtherSystems/DepthThreePCRank.lean` | 490 | Rank of the expansion operators |
| `Redundancy/OtherSystems/ERDegree.lean` | 102 | Extended resolution with low-degree extension variables |
| `Redundancy/OtherSystems/ERDepth.lean` | 448 | Extended resolution with local extension variables |
| `Redundancy/OtherSystems/FregeSimulation.lean` | 1212 | Shoenfield's Frege system: soundness, a simulation of the sequent calculus, implicational completeness |
| `Redundancy/OtherSystems/LocalER.lean` | 71 | Local extended resolution: the width bound |
| `Redundancy/OtherSystems/LocalERSize.lean` | 95 | Local extended resolution: the size bound |
| `Redundancy/OtherSystems/LowDegreeProxies.lean` | 1048 | Extended resolution with low-degree proxies (supporting, not in the paper) |
| `Redundancy/OtherSystems/PCDegreeLowerBound.lean` | 779 | The Alekhnovich–Razborov degree lower bound |
| `Redundancy/OtherSystems/PCDegreeRandomCnf.lean` | 62 | Polynomial calculus degree on random 3-CNF |
| `Redundancy/OtherSystems/PCMultilinear.lean` | 346 | Polynomial calculus with Boolean axioms |
| `Redundancy/OtherSystems/ParityER.lean` | 239 | Extended resolution refutes parity systems |
| `Redundancy/OtherSystems/ParityERQuadratic.lean` | 215 | Small contradictory subsystems |
| `Redundancy/OtherSystems/ResLin.lean` | 184 | Res(⊕) |
| `Redundancy/OtherSystems/ResLinSimulation.lean` | 367 | Res(⊕) in the polynomial calculus |
| `Redundancy/OtherSystems/ResLinTseitin.lean` | 261 | Res(⊕) refutes Tseitin formulas |
| `Redundancy/OtherSystems/ResPCLowerBound.lean` | 299 | Resolution over polynomials of degree `r` (supporting, not in the paper) |
| `Redundancy/OtherSystems/ResPCSimulation.lean` | 393 | Resolution over low-degree polynomials |
| `Redundancy/OtherSystems/SequentCalculus.lean` | 66 | A syntactic sequent calculus on faces |
| `Redundancy/OtherSystems/SequentCalculusParity.lean` | 203 | The sequent calculus refutes parity systems |
| `Redundancy/OtherSystems/SequentCalculusParityEm.lean` | 482 | Parity systems in LK with atomic excluded middle |
| `Redundancy/OtherSystems/StandardMonomials.lean` | 344 | Standard monomials |

## `Redundancy/Separation/`: SR⁻ against PR⁻ (Proposition 10)

15 files, 4866 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Separation/SRVersusPR.lean` | 579 | SR⁻ against PR⁻: flips and walk systems |
| `Redundancy/Separation/WalkCutBalanced.lean` | 209 | Balanced label unions |
| `Redundancy/Separation/WalkCutFirstMoment.lean` | 39 | The cut condition: first moment |
| `Redundancy/Separation/WalkCutReduce.lean` | 207 | Reducing the cut condition |
| `Redundancy/Separation/WalkCutSmall.lean` | 547 | Small label unions |
| `Redundancy/Separation/WalkCutWhole.lean` | 355 | Label unions close to the whole set |
| `Redundancy/Separation/WalkCutWin.lean` | 282 | The separation of SR⁻ from PR⁻ on random walk systems |
| `Redundancy/Separation/WalkCutWinChain.lean` | 233 | The PR⁻ lower bound with a windowed cut condition |
| `Redundancy/Separation/WalkFacts.lean` | 463 | Deterministic facts on walk systems |
| `Redundancy/Separation/WalkFactsExp.lean` | 301 | Expansion of random walk systems |
| `Redundancy/Separation/WalkFactsLift.lean` | 382 | Lifted walk systems |
| `Redundancy/Separation/WalkSeparationConditional.lean` | 78 | The separation conditional on the cut condition |
| `Redundancy/Separation/WalkUniqueNeighbours.lean` | 563 | Unique neighbours on walk systems |
| `Redundancy/Separation/WalkUniqueNeighboursBound.lean` | 224 | Unique neighbours: the numerical side |
| `Redundancy/Separation/WalkUniqueNeighboursFirstMoment.lean` | 404 | Unique neighbours: the first moment |

## `Redundancy/Spare/`: Spare variables (Theorem 9, Proposition 17; the lifted ordering principle and live spare variables support `PoolLowerBound`, not in the paper)

18 files, 5185 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Spare/FewExtensionVariables.lean` | 49 | Extended resolution with few extension variables |
| `Redundancy/Spare/FreshFree.lean` | 52 | A free variable and consistency families |
| `Redundancy/Spare/FreshGlue.lean` | 43 | Gluing refutations of slices |
| `Redundancy/Spare/FreshHybrid.lean` | 137 | SR⁻ with a few definitions |
| `Redundancy/Spare/FreshMany.lean` | 49 | Many spare variables |
| `Redundancy/Spare/FreshProduct.lean` | 542 | One spare variable costs at most a square |
| `Redundancy/Spare/LiftedOrdering.lean` | 1163 | The lifted ordering principle in place |
| `Redundancy/Spare/LiftedOrderingWalk.lean` | 885 | The in-place refutation of the lifted ordering principle |
| `Redundancy/Spare/OneSpare.lean` | 450 | Eliminating one spare variable |
| `Redundancy/Spare/OneSpareBoundedOccurrence.lean` | 163 | A spare variable of bounded occurrence |
| `Redundancy/Spare/OneSpareLowerBound.lean` | 164 | Lower bounds with reusable spare variables |
| `Redundancy/Spare/OneSpareStrong.lean` | 449 | Eliminating one spare variable, strong form |
| `Redundancy/Spare/OneSpareSubsumed.lean` | 71 | Spare variables with the input subsumed |
| `Redundancy/Spare/PermissiveSteps.lean` | 452 | The permissive rule inside the rule of Buss and Thapen |
| `Redundancy/Spare/PermissiveStepsLowerBound.lean` | 136 | Theorem 9 with the rule of Buss and Thapen in the hypothesis |
| `Redundancy/Spare/SpareSimulation.lean` | 271 | In-place runs with a fixed set of names |
| `Redundancy/Spare/SpareVariables.lean` | 52 | In-place refutations with few names |
| `Redundancy/Spare/SpareVariablesLive.lean` | 57 | Live spare variables |

## `Redundancy/Systems/`: The proof systems on faces

6 files, 2924 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Systems/DeletionChecked.lean` | 116 | Checked deletion on parity systems |
| `Redundancy/Systems/DeletionLowerBound.lean` | 65 | The hypothesis for lower bounds with deletion |
| `Redundancy/Systems/ExtendedResolution.lean` | 1055 | Extended resolution simulates SR with definitions |
| `Redundancy/Systems/Rules.lean` | 838 | Buss and Thapen's systems as checked runs |
| `Redundancy/Systems/RulesDefs.lean` | 68 | Generic derivations over a step predicate |
| `Redundancy/Systems/SubstitutionRedundancy.lean` | 782 | Substitution redundancy on faces |

## `Redundancy/Xor/`: 3-XOR systems (Theorems 1, 5 and 6, Proposition 10)

61 files, 15402 lines.

| Module | Lines | Title |
|---|---|---|
| `Redundancy/Xor/Assemble.lean` | 126 | The SR⁻ lower bound on random 3-XOR systems: assembly |
| `Redundancy/Xor/AssembleGood.lean` | 65 | Good samples, extensibly |
| `Redundancy/Xor/AutomorphismTools.lean` | 237 | Counting tools for automorphisms |
| `Redundancy/Xor/AutomorphismsCount.lean` | 686 | Large automorphisms are rare |
| `Redundancy/Xor/AutomorphismsGood.lean` | 108 | No large automorphisms |
| `Redundancy/Xor/Charge.lean` | 47 | Right-hand sides transported by inert substitutions |
| `Redundancy/Xor/Defect.lean` | 439 | Inert substitutions modulo a pattern |
| `Redundancy/Xor/DefectCore.lean` | 347 | The moved core of an inert substitution |
| `Redundancy/Xor/Expansion.lean` | 451 | Consistency families and expansion |
| `Redundancy/Xor/FarRightHandSides.lean` | 108 | Right-hand sides far from satisfiable (supporting, not in the paper) |
| `Redundancy/Xor/FixedValues.lean` | 331 | Parity systems with fixed values |
| `Redundancy/Xor/FixedValuesStep.lean` | 229 | The value-sensitive extension step |
| `Redundancy/Xor/FlipWitnesses.lean` | 171 | Flip witnesses and even sets |
| `Redundancy/Xor/Fold.lean` | 340 | Endomorphisms of parity systems |
| `Redundancy/Xor/Generators.lean` | 247 | The linear generator of a parity system |
| `Redundancy/Xor/InertRemainder.lean` | 183 | The remainder of inert substitutions |
| `Redundancy/Xor/InertSubstitutions.lean` | 388 | Inert substitutions on locally sparse systems |
| `Redundancy/Xor/InertSubstitutionsLinear.lean` | 55 | Inert substitutions outside a set |
| `Redundancy/Xor/InertSubstitutionsSystems.lean` | 30 | Inert substitutions on the random systems |
| `Redundancy/Xor/KernelClosure.lean` | 129 | Kernel-closed sets of variables |
| `Redundancy/Xor/KernelClosureExpansion.lean` | 111 | Small kernel closures from expansion |
| `Redundancy/Xor/KernelExemptions.lean` | 113 | The kernel with exemptions |
| `Redundancy/Xor/KernelExemptionsCount.lean` | 330 | The kernel with exemptions: first moment |
| `Redundancy/Xor/Light.lean` | 319 | Light partial maps |
| `Redundancy/Xor/LightCount.lean` | 531 | Light partial maps: first moment |
| `Redundancy/Xor/LightDef.lean` | 73 | The light event |
| `Redundancy/Xor/LightSystems.lean` | 224 | The light case on good samples |
| `Redundancy/Xor/NearAutomorphisms.lean` | 540 | Near-automorphisms |
| `Redundancy/Xor/NearFree.lean` | 224 | Local freeness next to closed members |
| `Redundancy/Xor/NearFreeAssemble.lean` | 109 | The remainder from a relative form |
| `Redundancy/Xor/PRMiddleWidth.lean` | 111 | The PR⁻ lower bound on random 3-XOR systems |
| `Redundancy/Xor/PRMiddleWidthFamily.lean` | 338 | Restrictions with a separate width threshold |
| `Redundancy/Xor/PRMiddleWidthFreeness.lean` | 659 | Closure and local freeness for PR witnesses |
| `Redundancy/Xor/PRMiddleWidthSystems.lean` | 70 | Boundary variables of small constraint sets |
| `Redundancy/Xor/Propagation/PRClosedSets.lean` | 68 | Closed sets of variables |
| `Redundancy/Xor/Propagation/PRFewVariables.lean` | 269 | PR⁻ witnesses that read few variables |
| `Redundancy/Xor/Propagation/PRFull.lean` | 89 | PR⁻ on rigid 3-XOR systems |
| `Redundancy/Xor/Propagation/PRRelativeRigidity.lean` | 65 | Relative rigidity |
| `Redundancy/Xor/Propagation/PseudoReductionRank.lean` | 114 | Pseudo-reduction operators with rank |
| `Redundancy/Xor/Propagation/SPRReduction.lean` | 395 | SPR⁻ on expanding 3-XOR systems |
| `Redundancy/Xor/Propagation/SPRSafeRestrictions.lean` | 923 | Safe restrictions for expanding 3-XOR systems |
| `Redundancy/Xor/Residual.lean` | 236 | The remaining case of SR⁻ on 3-XOR |
| `Redundancy/Xor/Retractions.lean` | 504 | Large retractions |
| `Redundancy/Xor/RetractionsCount.lean` | 390 | Large retractions: first moment |
| `Redundancy/Xor/RetractionsGood.lean` | 87 | No large retractions |
| `Redundancy/Xor/SmallExemptBudget.lean` | 175 | A smaller exempt budget |
| `Redundancy/Xor/StarFree.lean` | 86 | The equations avoiding a set of variables |
| `Redundancy/Xor/StarFreeBasic.lean` | 32 | Clauses of the equations of a 3-XOR system |
| `Redundancy/Xor/StarFreeRestriction.lean` | 46 | The system clauses meeting a set of variables |
| `Redundancy/Xor/Tight.lean` | 296 | Polynomial DRAT⁻ refutations of 3-XOR systems |
| `Redundancy/Xor/TightBase.lean` | 366 | Tight XOR systems |
| `Redundancy/Xor/TightGraph.lean` | 521 | Variables read twice |
| `Redundancy/Xor/TightMoves.lean` | 669 | The moves of the construction |
| `Redundancy/Xor/TightRun.lean` | 193 | DRAT⁻ runs carrying XOR equations |
| `Redundancy/Xor/UniqueNeighboursCount.lean` | 573 | Unique neighbours at linear scale: first moment |
| `Redundancy/Xor/UniqueNeighboursGood.lean` | 86 | Unique neighbours at linear scale |
| `Redundancy/Xor/ValueSensitive.lean` | 416 | The value-sensitive statement |
| `Redundancy/Xor/ValueSensitiveAssemble.lean` | 79 | SR⁻ from the value-sensitive statement |
| `Redundancy/Xor/Virtual.lean` | 97 | Virtual constraints |
| `Redundancy/Xor/VirtualCount.lean` | 79 | No excess up to a fixed size |
| `Redundancy/Xor/VirtualSystems.lean` | 79 | Systems without excess up to nine constraints |
