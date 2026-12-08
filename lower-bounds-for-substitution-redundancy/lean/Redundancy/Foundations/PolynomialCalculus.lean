import Redundancy.Foundations.Certificates
import Redundancy.Foundations.Functional

/-!
# Polynomial calculus on the cube

Polynomial calculus lines and refutations, their values at the corners of the cube, and Razborov's
pseudo-reduction criterion for degree lower bounds. Used for Proposition 11(b) and
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Polynomial calculus: the dynamic membrane lower bounds

**The picture.** measure a system by its *static* membrane cost: one certificate
`∑_B g_B · B = 1` on the corners, every product of degree `≤ D` (Nullstellensatz). Polynomial
calculus is the *dynamic* version: a proof is a sequence of lines, each a polynomial of degree
`≤ D`, starting from the blanket polynomials (the clause polynomials `B.poly`) and the membrane
axioms `xᵢ² − xᵢ`, and closed under `K`-linear combination and multiplication by a variable
`xᵢ`, never leaving degree `D`. A refutation reaches the line `1`. Lines may cancel along the
way, so polynomial calculus can be much cheaper than Nullstellensatz (it simulates it in the
same degree, `MembraneDegLE.cornerRefutes`).

* Polynomial calculus is an algebraic proof system, stronger than Nullstellensatz and resolution
  in the degree measure used here, but much weaker than ER, SR or full IPS. These lower bounds say
  nothing about those systems and do not decide `NP` vs `coNP`.
* The linear lower bound needs characteristic `≠ 2`; over `𝔽₂` the systems are refuted in degree
  `3`.
* The constants (`1/30` against `1/10` for Nullstellensatz ) are explicit and far from
  optimal; the loss comes from requiring `3m ≤ N` so that sums of two small witnesses stay
  distinguishable from complements.
-/

namespace Redundancy

namespace PolyCalc

open MvPolynomial Finset Functional

/-! ### Lines, refutations, soundness -/

section Lines

variable {σ : Type} {K : Type*} [Field K] {ι : Type*}

/-- **Degree-`D` polynomial calculus** from generators `P` (for a system, the blanket polynomials
`boardGens`): the lines are polynomials of degree `≤ D`, starting from the generators and the
membrane axioms `xᵢ² − xᵢ`, closed under `K`-linear combination and multiplication by a variable
`xᵢ`, every line staying within degree `D` (Clegg–Edmonds–Impagliazzo). -/
inductive PCLine (P : ι → MvPolynomial σ K) (D : ℕ) : MvPolynomial σ K → Prop
  | gen (j : ι) : (P j).totalDegree ≤ D → PCLine P D (P j)
  | boolean (i : σ) : 2 ≤ D → PCLine P D (X i * X i - X i)
  | lin {p q : MvPolynomial σ K} (a b : K) : PCLine P D p → PCLine P D q →
      (C a * p + C b * q).totalDegree ≤ D → PCLine P D (C a * p + C b * q)
  | mulVar {p : MvPolynomial σ K} (i : σ) : PCLine P D p →
      (X i * p).totalDegree ≤ D → PCLine P D (X i * p)

/-- A degree-`D` refutation: the line `1`. -/
def PCRefutes (P : ι → MvPolynomial σ K) (D : ℕ) : Prop := PCLine P D 1

theorem eval_cubePoint_boolean (v : σ → Bool) (i : σ) :
    eval (cubePoint K v) (X i * X i - X i : MvPolynomial σ K) = 0 := by
  simp only [map_sub, map_mul, eval_X, cubePoint]
  split_ifs <;> simp

end Lines

/-! ### Systems and the `polycalc` checker of -/

/-! ### Polynomial calculus across the membrane -/

section Corners

variable {σ : Type} {K : Type*} [Field K] {ι : Type*}

/-- **Polynomial calculus on the corners** (across the membrane `⟨x² − x⟩`). A line is the
function a polynomial leaves on the corners of the cube: the generators (of degree `≤ D`), linear
combinations, and `xᵢ · f` when `f` is left by a polynomial of degree `< D`. The membrane axioms
are free, since they leave `0`. -/
inductive CornerLine (P : ι → MvPolynomial σ K) (D : ℕ) : ((σ → Bool) → K) → Prop
  | zero : CornerLine P D 0
  | gen (j : ι) : (P j).totalDegree ≤ D → CornerLine P D (cornerFn (P j))
  | lin {f g : (σ → Bool) → K} (a b : K) : CornerLine P D f → CornerLine P D g →
      CornerLine P D (a • f + b • g)
  | mulVar {f : (σ → Bool) → K} (i : σ) (p : MvPolynomial σ K) : CornerLine P D f →
      p.totalDegree < D → cornerFn p = f → CornerLine P D (cornerFn (X i * p))

/-- A corner refutation: the constant function `1`. -/
def CornerRefutes (P : ι → MvPolynomial σ K) (D : ℕ) : Prop := CornerLine P D fun _ => 1

theorem cornerFn_X_mul (i : σ) (p : MvPolynomial σ K) :
    cornerFn (X i * p) = fun x => cubePoint K x i * cornerFn p x := by
  funext x; simp [cornerFn]

/-- **Every polynomial line crosses the membrane to a corner line.** -/
theorem PCLine.toCorner {P : ι → MvPolynomial σ K} {D : ℕ} {p : MvPolynomial σ K}
    (h : PCLine P D p) : CornerLine P D (cornerFn p) := by
  induction h with
  | gen j hj => exact .gen j hj
  | boolean i _ =>
    have : cornerFn (X i * X i - X i : MvPolynomial σ K) = 0 := by
      funext x; exact eval_cubePoint_boolean x i
    rw [this]; exact .zero
  | @lin p q a b _ _ _ ihp ihq =>
    have : cornerFn (C a * p + C b * q) = a • cornerFn p + b • cornerFn q := by
      funext x; simp [cornerFn]
    rw [this]; exact .lin a b ihp ihq
  | @mulVar p i _ hd ih =>
    by_cases hp : p = 0
    · have : cornerFn (X i * p) = 0 := by funext x; simp [cornerFn, hp]
      rw [this]; exact .zero
    · have hdeg : p.totalDegree < D := by
        rw [totalDegree_mul_of_isDomain (X_ne_zero i) hp, totalDegree_X] at hd
        omega
      exact .mulVar i p ih hdeg rfl

theorem PCRefutes.toCorner {P : ι → MvPolynomial σ K} {D : ℕ} (h : PCRefutes P D) :
    CornerRefutes P D := by
  have := PCLine.toCorner h
  have e : cornerFn (1 : MvPolynomial σ K) = fun _ => 1 := by funext x; simp [cornerFn]
  rwa [e] at this

/-- **The Razborov criterion on the corners.** A linear operator on corner functions that kills
the generators and satisfies `R(xᵢ f) = R(xᵢ R(f))` whenever `f` is left by a polynomial of
degree `< D` kills every corner line. -/
theorem CornerLine.razborov {P : ι → MvPolynomial σ K} {D : ℕ}
    (R : ((σ → Bool) → K) →ₗ[K] ((σ → Bool) → K))
    (hgen : ∀ j, (P j).totalDegree ≤ D → R (cornerFn (P j)) = 0)
    (hmul : ∀ (i : σ) (p : MvPolynomial σ K), p.totalDegree < D →
      R (fun x => cubePoint K x i * cornerFn p x) =
        R (fun x => cubePoint K x i * R (cornerFn p) x))
    {f : (σ → Bool) → K} (h : CornerLine P D f) : R f = 0 := by
  induction h with
  | zero => exact map_zero R
  | gen j hj => exact hgen j hj
  | lin a b _ _ ihp ihq => rw [map_add, map_smul, map_smul, ihp, ihq]; simp
  | mulVar i p _ hd hpf ih =>
    rw [cornerFn_X_mul, hmul i p hd, hpf, ih]
    have : (fun x => cubePoint K x i * (0 : (σ → Bool) → K) x) = 0 := by funext x; simp
    rw [this, map_zero]

theorem not_cornerRefutes_of_razborov {P : ι → MvPolynomial σ K} {D : ℕ}
    (R : ((σ → Bool) → K) →ₗ[K] ((σ → Bool) → K)) (h1 : R (fun _ => 1) ≠ 0)
    (hgen : ∀ j, (P j).totalDegree ≤ D → R (cornerFn (P j)) = 0)
    (hmul : ∀ (i : σ) (p : MvPolynomial σ K), p.totalDegree < D →
      R (fun x => cubePoint K x i * cornerFn p x) =
        R (fun x => cubePoint K x i * R (cornerFn p) x)) :
    ¬ CornerRefutes P D := fun h => h1 (CornerLine.razborov R hgen hmul h)

theorem CornerLine.smul {P : ι → MvPolynomial σ K} {D : ℕ} {f : (σ → Bool) → K}
    (c : K) (h : CornerLine P D f) : CornerLine P D (c • f) := by
  simpa using CornerLine.lin c 0 h h

end Corners

/-! ### The pseudo-reduction of an odd parity system -/

/-! ### Tseitin formulas of edge expanders -/

/-! ### The collapse in characteristic `2`, dynamically -/

section CharTwo

variable {σ : Type} {K : Type*} [Field K] {ι : Type*}

theorem isMultilinear_C_mul {c : K} {p : MvPolynomial σ K} (hp : IsMultilinear p) :
    IsMultilinear (C c * p) := by
  intro d hd i
  refine hp d ?_ i
  rw [mem_support_iff, coeff_C_mul] at hd
  rw [mem_support_iff]
  exact right_ne_zero_of_mul hd

theorem isMultilinear_one : IsMultilinear (1 : MvPolynomial σ K) := by
  intro d hd i
  classical
  rw [← C_1, support_C, if_neg one_ne_zero, mem_singleton] at hd
  simp [hd]

variable {n : ℕ} [Fintype ι] [DecidableEq ι]

end CharTwo

/-! ### The expander family of -/

/-! ### The split torus `𝒢ₖ` -/

end PolyCalc

end Redundancy
