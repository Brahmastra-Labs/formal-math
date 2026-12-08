import Redundancy.Foundations.PolynomialCalculus

/-!
# Degree of multilinearised polynomials

Multilinearisation preserves the values at the corners and does not increase the degree. Used for
Proposition 11(b) and the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Polynomial calculus size: from degree lower bounds to size lower bounds

**The picture.** measures a polynomial calculus proof by its *degree*: the widest line.
Here a proof is written out as a list of lines (polynomials in the variables), each a blanket
polynomial, a membrane axiom `xᵢ² − xᵢ`, a linear combination of two earlier lines, or an
earlier line times a variable. Its *size* is the number of monomials written, summed over all
lines. A proof may be huge in degree and still small in size; the size–degree relation says it
cannot be small in both senses at once by much: a small proof has few *fat* monomials (on many
variables), and fat monomials can be cleared by setting variables.

* The degree-reduction lands in polynomial calculus *across the membrane* (`CornerRefutes`,
  Boolean axioms free), which is where the lower bounds live and which every polynomial line
  enters (`PCLine.toCorner`). It does not produce a `PCLine` refutation with explicit Boolean
  axioms; for the lower bound this is the stronger statement.
* The size counts monomials over the variables `x` only (polynomial calculus, not PCR with
  negated variables `x̄`).
* Polynomial calculus is far weaker than ER, SR or full IPS. These size lower bounds say nothing
  about those systems and do not decide `NP` vs `coNP`. Over `𝔽₂` the same systems are easy.
* The constants (`exp(N / 518400)`, i.e. `exp(n / 41990400)` in the number `n = 81 N` of
  variables) are explicit and far from optimal; they come from the `1 / 30` degree lower bound of
  and the
  crude choice
  `t + 1 = b = k`.
-/

namespace Redundancy

namespace PCSize

open MvPolynomial Finset Functional PolyCalc

/-! ### Setting a variable -/

/-! ### Proofs as lists of lines; the size measure -/

/-! ### Fat monomials -/

/-! ### Thin proofs are low-degree proofs on the corners -/

section Corner

variable {σ : Type} [DecidableEq σ] {K : Type*} [Field K] {ι : Type*}

omit [DecidableEq σ] in
theorem cornerFn_multilinearize (p : MvPolynomial σ K) :
    cornerFn (multilinearize p) = cornerFn p := by
  funext v; exact eval_cubePoint_multilinearize p v

omit [DecidableEq σ] in
theorem totalDegree_multilinearize_le {t : ℕ} {p : MvPolynomial σ K}
    (h : ∀ d ∈ p.support, d.support.card ≤ t) : (multilinearize p).totalDegree ≤ t := by
  unfold multilinearize
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (h d hd)
  unfold Finsupp.sum
  refine (sum_le_sum fun i _ => ?_).trans ((sum_const 1).trans_le ?_)
  · show min (d i) 1 ≤ 1
    exact min_le_right _ _
  · rw [smul_eq_mul, mul_one]
    refine card_le_card fun i hi => ?_
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h0; apply hi; show min (d i) 1 = 0; rw [h0]; rfl

/-! #### Gluing the two halves -/

end Corner

/-! ### The size–degree relation -/

/-! ### Sums of generators have polynomial size -/

section Sums

variable {σ : Type} {K : Type*} [Field K] {ι : Type*}

theorem totalDegree_C_mul_add_le (a b : K) (p q : MvPolynomial σ K) :
    (C a * p + C b * q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  refine (totalDegree_add _ _).trans (max_le_max ?_ ?_) <;>
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]

end Sums

end PCSize

end Redundancy
