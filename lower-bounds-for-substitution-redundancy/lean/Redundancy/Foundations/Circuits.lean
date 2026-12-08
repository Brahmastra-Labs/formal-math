import Redundancy.Foundations.Patterns

/-!
# Multilinear polynomials on the cube

Corners of the cube as points, multilinear polynomials and multilinearisation: a multilinear
polynomial is determined by its values at the corners. Used by the polynomial calculus arguments of
Proposition 11(b) and of the supporting lower bounds for other systems (not in the paper).
-/

open Computability Turing

universe u

namespace Redundancy

open MvPolynomial

/-! ### Closure properties of `Statement.Computes` -/

/-! ### Compiling `PolyExpr` to `MvPolynomial` -/

/-- The point of `Rⁿ` (more generally `R^σ`) with `0/1` coordinates given by a Boolean vertex.
This is `PolyExpr.boolAssignment` without the restriction to `Fin n` and to universe `0`. -/
def cubePoint (R : Type u) [Zero R] [One R] {σ : Type*} (v : σ → Bool) : σ → R :=
  fun i => if v i then 1 else 0

/-- Cube points are idempotent coordinatewise: they satisfy the Boolean axioms. -/
theorem cubePoint_mul_self (R : Type u) [MulZeroOneClass R] {σ : Type*} (v : σ → Bool)
    (i : σ) : cubePoint R v i * cubePoint R v i = cubePoint R v i := by
  unfold cubePoint
  split <;> simp

/-! ### Semantic Nullstellensatz refutations

`NullstellensatzCertificate.Refutes` asks for the *syntactic* equality
`C.conclusion = PolyExpr.one`. The conclusion is built by `PolyExpr.sumList`, which only ever
returns `PolyExpr.zero` or a `PolyExpr.add` node, so that equality never holds
(`NullstellensatzCertificate.not_refutes`) and every theorem with a `Refutes` hypothesis is
vacuous. The repair is to compare the *denoted polynomials*: `RefutesOver R` says that the
conclusion compiles to the polynomial `1` over `R`. -/

/-! ### Balanced coordinate cuts and boundary expansion

A coordinate cut `U ⊆ [n]` is *crossed* by a blocker whose support meets both `U` and its
complement. `BlockerFamily.SeparatedBy Bs U` says that no blocker of `Bs` crosses `U`; the
quantitative version counts the crossing blockers, and `HasBalancedCrossing Bs w` asks for at
least `w` of them across every balanced cut.

**Caveat.** This crossing count is an edge-expansion-style (cut-width) measure of the
clause–variable incidence structure. It is *not* the boundary expansion of
Ben-Sasson–Wigderson, which drives resolution width and size lower bounds: boundary expansion
counts, for a *set of clauses* `S`, the variables occurring in exactly one clause of `S`.
A family can have many blockers across every balanced cut and still have small boundaries
(for instance when the crossing blockers share their variables). The Ben-Sasson–Wigderson
notion is defined separately below as `BlockerFamily.IsBoundaryExpander`; no implication
between the two is claimed. -/

/-! #### Ben-Sasson–Wigderson boundary expansion -/

end Redundancy

namespace Redundancy

open MvPolynomial

/-! ### Straight-line programs as lists -/

/-! ### Boolean straight-line programs (DAG circuits) -/

/-! ### The dictionary over `𝔽₂` -/

/-! ### Formulas, interpolation, and polynomial-size families -/

/-! ### Multilinearization: the algebra of "functional versus formal"

Modulo the Boolean axioms `xᵢ² = xᵢ` every polynomial has exactly one multilinear
representative, and two polynomials agree on the cube exactly when their representatives are
equal. So `FunctionallyComputes f s` is formal computation of *some* polynomial with the same
multilinearization as `f` (`functionallyComputes_iff_multilinearize`). A formal lower bound
speaks about one member of this class; a functional lower bound speaks about all of them. -/

section Multilinear

variable {σ : Type} {R : Type u}

/-- A polynomial is multilinear if no variable occurs with exponent above `1`. -/
def IsMultilinear [CommSemiring R] (p : MvPolynomial σ R) : Prop :=
  ∀ d ∈ p.support, ∀ i, d i ≤ 1

/-- Cap every exponent of a monomial at `1`. -/
noncomputable def capExponent (d : σ →₀ ℕ) : σ →₀ ℕ :=
  d.mapRange (fun k => min k 1) (Nat.zero_min 1)

@[simp] theorem capExponent_apply (d : σ →₀ ℕ) (i : σ) : capExponent d i = min (d i) 1 :=
  Finsupp.mapRange_apply (hf := Nat.zero_min 1)

theorem capExponent_eq_self {d : σ →₀ ℕ} (h : ∀ i, d i ≤ 1) : capExponent d = d := by
  ext i
  rw [capExponent_apply]
  exact min_eq_left (h i)

/-- **Multilinearization**: reduce a polynomial modulo the Boolean axioms `xᵢ² = xᵢ`, by
capping every exponent at `1`. -/
noncomputable def multilinearize [CommSemiring R] (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ p.support, monomial (capExponent d) (coeff d p)

/-- The multilinearization is multilinear. -/
theorem isMultilinear_multilinearize [CommSemiring R] (p : MvPolynomial σ R) :
    IsMultilinear (multilinearize p) := by
  classical
  intro e he i
  obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  have he' : e = capExponent d := Finset.mem_singleton.mp (support_monomial_subset hd)
  rw [he', capExponent_apply]
  exact min_le_right _ _

/-- **Multilinearization does not change the values on the cube.** -/
theorem eval_cubePoint_multilinearize [CommSemiring R] (p : MvPolynomial σ R) (v : σ → Bool) :
    MvPolynomial.eval (cubePoint R v) (multilinearize p) = MvPolynomial.eval (cubePoint R v) p := by
  have hmono : ∀ (d : σ →₀ ℕ) (a : R),
      MvPolynomial.eval (cubePoint R v) (monomial (capExponent d) a) =
        MvPolynomial.eval (cubePoint R v) (monomial d a) := by
    intro d a
    rw [eval_monomial, eval_monomial, capExponent,
      Finsupp.prod_mapRange_index (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hidem : IsIdempotentElem (cubePoint R v i) := cubePoint_mul_self R v i
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdi
    have hmin : min (d i) 1 = 1 := by omega
    show cubePoint R v i ^ min (d i) 1 = cubePoint R v i ^ d i
    rw [hmin, pow_one, hk, hidem.pow_succ_eq]
  conv_rhs => rw [← p.support_sum_monomial_coeff]
  unfold multilinearize
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => hmono d _

/-- **A multilinear polynomial vanishing on the cube is zero.** No hypothesis on the
coefficient ring is needed: evaluating at the indicator of a minimal monomial of the support
returns its coefficient. -/
theorem IsMultilinear.eq_zero_of_eval_cubePoint [CommSemiring R] {p : MvPolynomial σ R}
    (h : IsMultilinear p) (hp : ∀ v : σ → Bool, MvPolynomial.eval (cubePoint R v) p = 0) :
    p = 0 := by
  classical
  by_contra hne
  obtain ⟨d₀, hd₀, hmin⟩ := Finset.exists_min_image p.support (fun d => d.support.card)
    (MvPolynomial.support_nonempty.mpr hne)
  have key : MvPolynomial.eval (cubePoint R fun i => decide (d₀ i ≠ 0)) p = coeff d₀ p := by
    rw [MvPolynomial.eval_eq, Finset.sum_eq_single d₀]
    · rw [Finset.prod_eq_one, mul_one]
      intro i hi
      have hdi : d₀ i ≠ 0 := Finsupp.mem_support_iff.mp hi
      simp [cubePoint, hdi]
    · intro d hd hdne
      have hex : ∃ i ∈ d.support, d₀ i = 0 := by
        by_contra hall
        have hsub : d.support ⊆ d₀.support := fun i hi =>
          Finsupp.mem_support_iff.mpr fun hi0 => hall ⟨i, hi, hi0⟩
        have heq : d.support = d₀.support :=
          Finset.eq_of_subset_of_card_le hsub (hmin d hd)
        apply hdne
        ext i
        have h1 := h d hd i
        have h2 := h d₀ hd₀ i
        have h3 : d i ≠ 0 ↔ d₀ i ≠ 0 := by
          rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff, heq]
        omega
      obtain ⟨i, hi, hi0⟩ := hex
      rw [Finset.prod_eq_zero hi, mul_zero]
      have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
      simp [cubePoint, hi0, hdi]
    · intro hd
      exact absurd hd₀ hd
  exact (MvPolynomial.mem_support_iff.mp hd₀) (key ▸ hp _)

/-- **Uniqueness of the multilinear representative.** Two multilinear polynomials with the
same values on the cube are equal. -/
theorem IsMultilinear.eq_of_eval_cubePoint [CommRing R] {p q : MvPolynomial σ R}
    (hp : IsMultilinear p) (hq : IsMultilinear q)
    (h : ∀ v : σ → Bool,
      MvPolynomial.eval (cubePoint R v) p = MvPolynomial.eval (cubePoint R v) q) : p = q := by
  classical
  have hsub : IsMultilinear (p - q) := by
    intro d hd i
    rcases Finset.mem_union.mp (MvPolynomial.support_sub σ p q hd) with hd | hd
    · exact hp d hd i
    · exact hq d hd i
  exact sub_eq_zero.mp
    (hsub.eq_zero_of_eval_cubePoint fun v => by rw [map_sub, h v, sub_self])

end Multilinear

end Redundancy

