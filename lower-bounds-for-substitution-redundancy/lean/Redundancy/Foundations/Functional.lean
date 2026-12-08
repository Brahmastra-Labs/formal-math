import Redundancy.Foundations.Resolution

/-!
# Polynomials as functions on the corners of the cube

The function that a polynomial takes on the corners of the cube. Used by the polynomial calculus
arguments of Proposition 11(b) and of
the supporting lower bounds for other systems (not in the paper).
-/

namespace Redundancy

namespace Functional

open MvPolynomial Finset

/-! ### The membrane lemma -/

/-! ### Finite differences of `1/(t − β)` -/

/-! ### Subset sum: every coefficient of `1/(∑ xᵢ − β)` is alive -/

section SubsetSum

variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]

section Consequences

variable {β : K} (hβ : ∀ j ≤ Fintype.card σ, (j : K) ≠ β)
  (hfac : ((Fintype.card σ).factorial : K) ≠ 0)
include hβ hfac

end Consequences

end SubsetSum

/-! ### The rank meter on the functional inverse -/

/-! ### The transfer theorem: from functional lower bounds to IPS lower bounds -/

/-! ### Subset sum in `IPS_LIN'`: `2ⁿ` monomials and degree `n` -/

/-! ### Systems: an algebraic refutation is a membrane-crossing certificate -/

/-! ### The membrane cost of a system, and the filter conditions -/

/-! ### Headlines in characteristic `0` -/

end Functional

end Redundancy

/-! ## Designs: Nullstellensatz lower bounds for CNF systems (Buss–Pitassi, BCEIP, Grigoriev)

**The picture.** A membrane certificate of degree `D` for a system (`MembraneDegLE`) is a
family of multipliers `g_B`, one per blanket, with `∑_B g_B · B = 1` on every corner of the cube
and every `deg (g_B · B) ≤ D`. A *design* of degree `D` is a linear functional `Λ` on functions
on the corners with `Λ(1) = 1` and `Λ(g · B) = 0` whenever `deg (g · B) ≤ D`. Applying `Λ` to a
certificate gives `1 = 0`. Since `Λ` acts on corner functions, it automatically respects the
membrane `⟨x² − x⟩`.

* These are lower bounds for the *Nullstellensatz* (static, degree-measured) proof system with
  the Boolean axioms, a weak algebraic system. They say nothing about resolution size, ER, SR,
  Polynomial Calculus, or full IPS, and they do not decide `NP` vs `coNP`.
* The lower bounds need characteristic `≠ 2`. Over `𝔽₂` the same systems have degree-`3`
  certificates, so the obstruction is arithmetic, not combinatorial. -/

namespace Redundancy

namespace Functional

open MvPolynomial Finset

/-! ### Designs and their completeness -/

section Designs

variable {σ : Type} {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The function a polynomial leaves on the corners of the cube (its trace across the
membrane). -/
noncomputable def cornerFn (p : MvPolynomial σ K) : (σ → Bool) → K :=
  fun v => eval (cubePoint K v) p

end Designs

/-! ### Characters on the corners -/

/-! ### Designs for parity systems -/

/-! ### Tseitin formulas of edge expanders -/

/-! ### An explicit family: the split torus -/

/-! ### The collapse in characteristic `2` -/

/-! ### Headlines over `ℚ` and `𝔽₃` -/

end Functional

end Redundancy
