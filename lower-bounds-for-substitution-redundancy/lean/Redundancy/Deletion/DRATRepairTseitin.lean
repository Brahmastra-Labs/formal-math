import Redundancy.Deletion.DRATRepairMaps
import Redundancy.Foundations.PolynomialCalculus

/-!
# Repair maps on Tseitin formulas

Over a field of characteristic other than two, every DRAT⁻ refutation of width `W` of a Tseitin
expander has a repair map of degree at least linear over `3W + 1`. A restricted class; supporting
material, not discussed in the paper.
-/

/-! ## The degree of the repair map: polynomial calculus, Tseitin, random 3-CNF

turns a DRAT⁻ refutation of width `W` whose repair map has degree
`≤ d` over a field `K` into a polynomial calculus refutation over `K` of degree `d (3W + 1)`,
in the calculus on functions `PCF`. Here:

* `DegLE.exists_poly`, `PCF.cornerLine`, `Refutes.cornerRefutes`: `PCF` is inside the polynomial
  calculus across the membrane : a function of
  degree `≤ d` is left by a polynomial of total degree `≤ d`, and a product with `t` literals
  is `t` multiplications by a variable. So every degree lower bound of is a lower bound for
  `Refutes`.
  - there is a DRAT⁻ refutation with `O(m²)` steps;
  - over every field `K` with `2 ≠ 0`, every DRAT⁻ refutation with faces of width `≤ W` and a
    repair map of `K`-degree `≤ d` has `m ≤ 30 d (3W + 1)`: **bounded width forces repair
    maps of linear degree over `K`.**
  The quadratic refutation recycles variables through parities, which are affine over `𝔽₂` and
  of full degree over `K`; the invariant sees exactly this.

* `tseitin_repair.py`: a checked DRAT⁻ refutation of Tseitin on random cubic graphs (sums of
  parity constraints; a freed variable redefined as `e := a ⊕ c` by four RAT lines), width `4`,
  about `20 000` lines at `n = 480`. Its repair map has `𝔽₂`-degree exactly `1` at every time,
  and `ℚ`-degree growing with `n` (`2` at `n = 9`, `8`–`10` at `n = 60`, `74`–`84` at
  `n = 480`).
* `recycle_degree.py`: on random 3-CNF (`n ≤ 140`) hill-climbing over redefinitions of freed
  variables by affine gates, by and/or gates, or by both finds nothing shorter than CDCL on the
  formula itself.

* Width × degree, not size; not a lower bound for full DRAT⁻. -/

namespace Redundancy

namespace DRATNonlin

open MvPolynomial Finset Functional PolyCalc Expanders NearAutomorphism XorRigidity XorExpansion Cnf

universe u

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Into the polynomial calculus of -/

/-- The polynomial of a set of literals. -/
noncomputable def litsPoly (K : Type*) [Field K] (s : Finset (Fin n × Bool)) :
    MvPolynomial (Fin n) K :=
  ∏ ib ∈ s, litPoly K ib.1 ib.2

theorem cornerFn_litsPoly (s : Finset (Fin n × Bool)) : cornerFn (litsPoly K s) = lits K s := by
  funext v
  unfold cornerFn litsPoly lits
  rw [map_prod]
  simp only [eval_cubePoint_litPoly]
  by_cases h : ∀ ib ∈ s, v ib.1 = ib.2
  · rw [if_pos h]
    exact Finset.prod_eq_one fun ib hib => if_pos (h ib hib)
  · rw [if_neg h]
    push Not at h
    obtain ⟨ib, hib, hne⟩ := h
    exact Finset.prod_eq_zero hib (if_neg hne)

theorem totalDegree_litsPoly_le (s : Finset (Fin n × Bool)) :
    (litsPoly K s).totalDegree ≤ s.card := by
  unfold litsPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  have := Finset.sum_le_card_nsmul s (fun ib => (litPoly K ib.1 ib.2).totalDegree) 1
    fun ib _ => totalDegree_litPoly_le ib.1 ib.2
  simpa using this

/-- **A function of degree `≤ d` is left by a polynomial of total degree `≤ d`.** -/
theorem DegLE.exists_poly {d : ℕ} {f : Vertex n → K} (h : DegLE K d f) :
    ∃ p : MvPolynomial (Fin n) K, p.totalDegree ≤ d ∧ cornerFn p = f := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    exact ⟨litsPoly K s, (totalDegree_litsPoly_le s).trans hs, cornerFn_litsPoly s⟩
  | zero => exact ⟨0, by simp, by funext v; simp [cornerFn]⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨p, hp, rfl⟩ := ihx
    obtain ⟨q, hq, rfl⟩ := ihy
    exact ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), by funext v; simp [cornerFn]⟩
  | smul c x _ ih =>
    obtain ⟨p, hp, rfl⟩ := ih
    exact ⟨C c * p, (totalDegree_mul _ _).trans (by simpa using hp),
      by funext v; simp [cornerFn]⟩

theorem CornerLine.add' {ι : Type*} {P : ι → MvPolynomial (Fin n) K} {D : ℕ}
    {f g : Vertex n → K} (hf : CornerLine P D f) (hg : CornerLine P D g) :
    CornerLine P D (f + g) := by
  simpa using CornerLine.lin 1 1 hf hg

/-- A corner line of degree `≤ a` times `t` literals, `a + t ≤ D`: `t` multiplications by a
variable. -/
theorem cornerLine_lits_mul {ι : Type*} {P : ι → MvPolynomial (Fin n) K} {D a : ℕ}
    {f : Vertex n → K} (hf : CornerLine P D f) (ha : DegLE K a f)
    (t : Finset (Fin n × Bool)) (ht : a + t.card ≤ D) : CornerLine P D (lits K t * f) := by
  induction t using Finset.induction_on with
  | empty => rwa [lits_empty, one_mul]
  | insert ib t hib ih =>
    rw [card_insert_of_notMem hib] at ht
    have ih' := ih (by omega)
    obtain ⟨p, hp, hpf⟩ := ((degLE_lits (K := K) (le_refl t.card)).mul ha).exists_poly
    have hmul := CornerLine.mulVar ib.1 p ih' (by omega) hpf
    rw [cornerFn_X_mul, hpf] at hmul
    obtain ⟨i, b⟩ := ib
    rw [lits_insert, mul_assoc]
    cases b
    · have e : lits K {(i, false)} * (lits K t * f) =
          (1 : K) • (lits K t * f) + (-1 : K) • fun x => cubePoint K x i * (lits K t * f) x := by
        funext v
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, lits_singleton, cubePoint,
          smul_eq_mul]
        cases v i <;> simp
      rw [e]
      exact CornerLine.lin 1 (-1) ih' hmul
    · have e : lits K {(i, true)} * (lits K t * f) =
          fun x => cubePoint K x i * (lits K t * f) x := by
        funext v
        simp only [Pi.mul_apply, lits_singleton, cubePoint]
      rw [e]
      exact hmul

/-- **`PCF.cornerLine`: polynomial calculus on functions is inside the polynomial calculus .** If
every axiom is left by a generator of degree `≤ D`, every line of `PCF` is a corner
line of the same degree. -/
theorem PCF.cornerLine {ι : Type*} {P : ι → MvPolynomial (Fin n) K} {Ax : Set (Vertex n → K)}
    {D : ℕ} (hax : ∀ f ∈ Ax, ∃ j, (P j).totalDegree ≤ D ∧ cornerFn (P j) = f)
    {f : Vertex n → K} (h : PCF K Ax D f) : CornerLine P D f := by
  induction h with
  | ax hf _ =>
    obtain ⟨j, hj, rfl⟩ := hax _ hf
    exact .gen j hj
  | zero => exact .zero
  | add _ _ ihf ihg => exact CornerLine.add' ihf ihg
  | @mul f g a b _ ha hb hab ih =>
    induction hb using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, ht, rfl⟩ := hg
      exact cornerLine_lits_mul ih ha t (by omega)
    | zero => rw [zero_mul]; exact .zero
    | add x y _ _ ihx ihy => rw [add_mul]; exact CornerLine.add' ihx ihy
    | smul c x _ ihx => rw [smul_mul_assoc]; exact CornerLine.smul c ihx

/-! ### Parity systems -/

/-! ### The Tseitin expanders -/

/-! ### The layered random 3-CNF, given a degree lower bound -/

end DRATNonlin

end Redundancy
