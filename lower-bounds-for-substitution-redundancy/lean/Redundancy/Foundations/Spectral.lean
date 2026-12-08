import Redundancy.Foundations.Circuits

/-!
# Polynomials of literals

The polynomial `xᵢ` or `1 − xᵢ` of a literal, its value at a corner and its degree. Used for
Proposition 11(b) and the supporting lower bounds for other systems (not in the paper).
-/

open Computability Turing

universe u

namespace Redundancy

open MvPolynomial

/-! ### The blocker polynomial: a local cubic -/

section BlockerPoly

variable {n : ℕ} {R : Type u}

/-- The polynomial of one literal: `xᵢ` for the bit `true`, `1 - xᵢ` for the bit `false`. On
the cube it is the indicator of `v i = b`. -/
noncomputable def litPoly (R : Type u) [CommRing R] {σ : Type} (i : σ) (b : Bool) :
    MvPolynomial σ R :=
  if b then X i else 1 - X i

theorem eval_cubePoint_litPoly [CommRing R] {σ : Type} (i : σ) (b : Bool) (v : σ → Bool) :
    eval (cubePoint R v) (litPoly R i b) = if v i = b then 1 else 0 := by
  cases b <;> cases h : v i <;> simp [litPoly, cubePoint, h]

theorem totalDegree_litPoly_le [CommRing R] {σ : Type} (i : σ) (b : Bool) :
    (litPoly R i b).totalDegree ≤ 1 := by
  have hX : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
    refine (totalDegree_monomial_le _ _).trans ?_
    simp
  cases b
  · simp only [litPoly, Bool.false_eq_true, if_false]
    refine (totalDegree_sub _ _).trans (max_le ?_ hX)
    simp
  · simpa [litPoly] using hX

end BlockerPoly

/-! ### The hole polynomial -/

/-! ### Counting is a coefficient formula -/

/-! ### Frobenius on the cube: when squaring is free

Two different facts are often run together.

It fails for `x + y` over `ℤ` (`multilinearize_sq_ne_int`: the cross term `2xy` survives), and
characteristic `2` alone does not repair it: for a constant `a` it says `a² = a`
(`multilinearize_C_sq_eq_iff`), which fails in `𝔽₄`. -/

/-! ### Characters: the Fourier basis of the cube -/

end Redundancy

