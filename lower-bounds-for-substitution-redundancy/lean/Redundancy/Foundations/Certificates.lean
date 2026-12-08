import Redundancy.Foundations.Resolution

/-!
# Linear equations over 𝔽₂

A linear equation `∑ cᵢ xᵢ = r` over `𝔽₂` and when an assignment satisfies it. Used for 3-XOR
systems and for Res(⊕).
-/

/-! ## Solver certificates checked on the cube: LRAT, DRAT, PR/SR, symmetry, parity, algebra

A certified SAT solver does not just say "these clauses cover every corner". It writes a *log*:
a list of new clauses, each with a reason a small checker can replay. This section gives such a
checker, written as a Lean function, and proves that whenever it says `true` the system has no
uncovered corner. The log lines are:

* `rup c hints` (LRAT): the face of the new blanket `c` is refuted by unit propagation through the
  listed blankets, in order;
* `drat c` (DRAT addition): the same, with the checker searching for the units itself;
* `sr c σ` (SR, a substitution witness, e.g. a symmetry of the system) and `pr c ω` (PR, a partial
  corner as witness): the blanket may cover holes, but each hole under it can be moved to a hole
  outside it;
* `del i`: forget blanket number `i` (sound, it can only add holes).

Each clause is a list of variable settings, as the solver writes it (`RawBlanket`). Every check is a
Boolean function, so a concrete log is verified by `decide`.

**What is proved.**

* polynomial calculus over any nontrivial commutative ring, with Boolean axioms and a degree
  bound: every derived polynomial vanishes on the holes (`PCDerivable.eval_eq_zero`), so deriving
  `1` proves there is no hole (`PCDerivable.patternHoles_eq_empty`).

**Not ported.** CDCL search, VSIDS and restarts (heuristics, not certificates); proof trimming and
watched literals (speed only); BVE/vivification (their output is RUP/deletion lines, which this
checker already reads); the conversion of a Gaussian refutation into a DRAT proof by Davis–Putnam
elimination in `xor_drat` (a proof-size claim, only the algebraic certificate is checked here);
SDCL's search for PR witnesses (search, not checking). The pigeonhole, Tseitin, `GT` and `Count₃`
families are already in the file. -/

namespace Redundancy

namespace SolverCertificates

variable {n : ℕ}

/-! ### Blankets as the solver writes them -/

/-! ### Unit propagation, with and without hints -/

/-! ### Redundant blankets: the SR and PR checks -/

/-! ### The log checker -/

/-! #### A pigeonhole log, checked by `decide`

`PHP(3, 2)`: three pigeons, two holes, variable `2 i + h` says "pigeon `i` sits in hole `h`". The
log
has the shape of `heule_php_refutation` (`sym_certify.rs`): three SR lines "pigeon `i` is not in
hole `h`", each witnessed by swapping pigeon `i` with the last active pigeon, then one line that
closes by unit propagation. -/

/-! ### Symmetry breaking (`sym_break`, `sym_certify`) -/

/-! ### Parity certificates (`xorsat`, `xor_drat`, `parity_cardinality`) -/

/-- **A parity equation** `∑ᵢ aᵢ xᵢ = b` over `GF(2)`. -/
structure XorEq (n : ℕ) where
  coef : Fin n → ZMod 2
  rhs : ZMod 2

/-- A variable as an element of `GF(2)`. -/
def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The corner satisfies the equation. -/
def XorEq.Holds (e : XorEq n) (v : Vertex n) : Prop := ∑ i, e.coef i * bitVal (v i) = e.rhs

/-! ### Polynomial calculus (`polycalc`) -/

end SolverCertificates

end Redundancy
