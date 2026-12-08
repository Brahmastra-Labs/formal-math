import Redundancy.Foundations.PolynomialCalculusSize

/-!
# Polynomial calculus with Boolean axioms

The polynomial calculus on the corners refutes exactly what the polynomial calculus with the Boolean
axioms refutes, in the same degree. Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Multilinearization inside the polynomial calculus

maps every line of `PCLine` to a corner line (`PCLine.toCorner`). The
converse: the Boolean axioms `xᵢ² − xᵢ` derive, within the degree of a line, the difference
between the line and its multilinearization (`pcLine_monomial_sub_cap`,
**`pcLine_multilinearize`**), so every corner line is left by a multilinear line
(`exists_pcLine_of_cornerLine`) and
**`cornerRefutes_iff_pcRefutes : CornerRefutes P D ↔ PCRefutes P D`**. Any field. -/

namespace Redundancy

namespace DegreeSize

open MvPolynomial Functional PolyCalc

variable {σ : Type} {K : Type*} [Field K] {ι : Type*}

/-! ### Multilinearization inside the polynomial calculus -/

/-- Every line has degree `≤ D`. -/
theorem pcLine_totalDegree_le {P : ι → MvPolynomial σ K} {D : ℕ} {p : MvPolynomial σ K}
    (h : PCLine P D p) : p.totalDegree ≤ D := by
  induction h with
  | gen j hj => exact hj
  | boolean i hi =>
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      exact hi
    · rw [totalDegree_X]
      omega
  | lin a b _ _ hd _ _ => exact hd
  | mulVar i _ hd _ => exact hd

theorem totalDegree_bool_le (i : σ) :
    (X i * X i - X i : MvPolynomial σ K).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
  · rw [totalDegree_X]
    omega

/-- A monomial times a Boolean axiom is a line, within the degree. -/
theorem pcLine_monomial_mul_bool [DecidableEq σ] {P : ι → MvPolynomial σ K} {D : ℕ} (i : σ) :
    ∀ (s : ℕ) (e : σ →₀ ℕ), (e.sum fun _ k => k) = s → s + 2 ≤ D →
      PCLine P D (monomial e 1 * (X i * X i - X i)) := by
  intro s
  induction s with
  | zero =>
    intro e he hD
    have he0 : e = 0 := by
      ext j
      by_contra hj
      have hmem : j ∈ e.support := Finsupp.mem_support_iff.mpr hj
      have hle : e j ≤ e.sum fun _ k => k :=
        Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) hmem
      rw [he] at hle
      exact hj (Nat.le_zero.mp hle)
    rw [he0]
    have : (monomial (0 : σ →₀ ℕ) (1 : K)) = 1 := rfl
    rw [this, one_mul]
    exact .boolean i (by omega)
  | succ s ih =>
    intro e he hD
    have hne : e ≠ 0 := by
      rintro rfl
      simp at he
    obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hne (Finsupp.ext hno)
    set e' : σ →₀ ℕ := e - Finsupp.single j 1 with he'
    have hsplit : e = e' + Finsupp.single j 1 := by
      ext k
      rw [he', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hk : j = k
      · subst hk
        rw [if_pos rfl]
        omega
      · rw [if_neg hk]
        omega
    have hsum : (e'.sum fun _ k => k) = s := by
      have h1 : (e.sum fun _ k => k) = (e'.sum fun _ k => k) +
          ((Finsupp.single j 1 : σ →₀ ℕ).sum fun _ k => k) := by
        rw [hsplit]
        exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [Finsupp.sum_single_index rfl] at h1
      omega
    have hline := ih e' hsum (by omega)
    have hmon : monomial e (1 : K) = X j * monomial e' 1 := by
      rw [hsplit, monomial_add_single, pow_one, mul_comm]
    rw [hmon, mul_assoc]
    refine .mulVar j hline ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 := totalDegree_mul (monomial e' (1 : K)) (X i * X i - X i)
    have h2 : (monomial e' (1 : K)).totalDegree ≤ e'.sum fun _ k => k :=
      totalDegree_monomial_le e' (1 : K)
    have h3 := totalDegree_bool_le (K := K) i
    omega

/-- Lowering one exponent `≥ 2`. -/
theorem pcLine_lower [DecidableEq σ] {P : ι → MvPolynomial σ K} {D : ℕ} {d : σ →₀ ℕ} {i : σ}
    (hi : 2 ≤ d i) (hD : (d.sum fun _ k => k) ≤ D) :
    PCLine P D (monomial d 1 - monomial (d - Finsupp.single i 1) 1) := by
  set e : σ →₀ ℕ := d - Finsupp.single i 2 with he
  have h1 : d = e + Finsupp.single i 2 := by
    ext k
    rw [he, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hk : i = k
    · subst hk
      rw [if_pos rfl]
      omega
    · rw [if_neg hk]
      omega
  have h2 : d - Finsupp.single i 1 = e + Finsupp.single i 1 := by
    ext k
    simp only [he, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hk : i = k
    · subst hk
      simp only [if_true]
      omega
    · simp only [if_neg hk]
      omega
  have hsum : (d.sum fun _ k => k) = (e.sum fun _ k => k) + 2 := by
    have h3 : (d.sum fun _ k => k) = (e.sum fun _ k => k) +
        ((Finsupp.single i 2 : σ →₀ ℕ).sum fun _ k => k) := by
      conv_lhs => rw [h1]
      exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [Finsupp.sum_single_index rfl] at h3
    exact h3
  have hline := pcLine_monomial_mul_bool (P := P) (D := D) i _ e rfl (by omega)
  have e3 : monomial d (1 : K) - monomial (d - Finsupp.single i 1) 1 =
      monomial e 1 * (X i * X i - X i) := by
    rw [h2]
    conv_lhs => rw [h1]
    rw [monomial_add_single, monomial_add_single]
    ring
  rw [e3]
  exact hline

/-- **A monomial minus its multilinearization is a line**, or the monomial is multilinear. -/
theorem pcLine_monomial_sub_cap [DecidableEq σ] {P : ι → MvPolynomial σ K} {D : ℕ} :
    ∀ (s : ℕ) (d : σ →₀ ℕ), (d.sum fun _ k => k) = s → s ≤ D →
      capExponent d = d ∨ PCLine P D (monomial d 1 - monomial (capExponent d) 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro d hd hD
    by_cases hall : ∀ i, d i ≤ 1
    · exact Or.inl (capExponent_eq_self hall)
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      set d' : σ →₀ ℕ := d - Finsupp.single i 1 with hd'
      have hsplit : d = d' + Finsupp.single i 1 := by
        ext k
        rw [hd', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hk : i = k
        · subst hk
          rw [if_pos rfl]
          omega
        · rw [if_neg hk]
          omega
      have hsum : (d.sum fun _ k => k) = (d'.sum fun _ k => k) + 1 := by
        have h3 : (d.sum fun _ k => k) = (d'.sum fun _ k => k) +
            ((Finsupp.single i 1 : σ →₀ ℕ).sum fun _ k => k) := by
          conv_lhs => rw [hsplit]
          exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [Finsupp.sum_single_index rfl] at h3
        exact h3
      have hcap : capExponent d' = capExponent d := by
        ext k
        rw [capExponent_apply, capExponent_apply, hd', Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hk : i = k
        · subst hk
          rw [if_pos rfl]
          omega
        · rw [if_neg hk]
          rfl
      have hlow : PCLine P D (monomial d 1 - monomial d' 1) :=
        pcLine_lower (by omega) (by omega)
      rcases ih (d'.sum fun _ k => k) (by omega) d' rfl (by omega) with h | h
      · rw [← hcap, h]
        exact hlow
      · have hlin := PCLine.lin 1 1 hlow h
          ((PCSize.totalDegree_C_mul_add_le _ _ _ _).trans
            (max_le (pcLine_totalDegree_le hlow) (pcLine_totalDegree_le h)))
        have e : C (1 : K) * (monomial d 1 - monomial d' 1) +
            C 1 * (monomial d' 1 - monomial (capExponent d') 1) =
            monomial d 1 - monomial (capExponent d) 1 := by
          rw [hcap, C_1]
          ring
        rwa [e] at hlin

/-- **The multilinearization of a line is a line.** -/
theorem pcLine_multilinearize [DecidableEq σ] {P : ι → MvPolynomial σ K} {D : ℕ}
    {p : MvPolynomial σ K} (h : PCLine P D p) : PCLine P D (multilinearize p) := by
  have hdeg := pcLine_totalDegree_le h
  have key : ∀ s : Finset (σ →₀ ℕ), s ⊆ p.support →
      PCLine P D (p + ∑ d ∈ s, (monomial (capExponent d) (coeff d p) - monomial d (coeff d p))) :=
          by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, add_zero]
      exact h
    | insert d s hds ih =>
      intro hs
      have ih' := ih fun x hx => hs (Finset.mem_insert_of_mem hx)
      rw [Finset.sum_insert hds]
      have hdD : (d.sum fun _ k => k) ≤ D :=
        (le_totalDegree (hs (Finset.mem_insert_self d s))).trans hdeg
      rcases pcLine_monomial_sub_cap (P := P) (D := D) _ d rfl hdD with hc | hc
      · rw [hc, sub_self, zero_add]
        exact ih'
      · have hlin := PCLine.lin 1 (-(coeff d p)) ih' hc
          ((PCSize.totalDegree_C_mul_add_le _ _ _ _).trans
            (max_le (pcLine_totalDegree_le ih') (pcLine_totalDegree_le hc)))
        have e : C (1 : K) * (p + ∑ d ∈ s,
              (monomial (capExponent d) (coeff d p) - monomial d (coeff d p))) +
            C (-(coeff d p)) * (monomial d 1 - monomial (capExponent d) 1) =
            p + ((monomial (capExponent d) (coeff d p) - monomial d (coeff d p)) +
              ∑ d ∈ s, (monomial (capExponent d) (coeff d p) - monomial d (coeff d p))) := by
          have e1 : monomial d (coeff d p) = C (coeff d p) * monomial d 1 := by
            rw [C_mul_monomial, mul_one]
          have e2 : monomial (capExponent d) (coeff d p) =
              C (coeff d p) * monomial (capExponent d) 1 := by
            rw [C_mul_monomial, mul_one]
          rw [e1, e2, C_1, C_neg]
          ring
        rwa [e] at hlin
  have hfull := key p.support (Finset.Subset.refl _)
  have e : p + ∑ d ∈ p.support, (monomial (capExponent d) (coeff d p) - monomial d (coeff d p)) =
      multilinearize p := by
    rw [Finset.sum_sub_distrib, support_sum_monomial_coeff]
    unfold multilinearize
    ring
  rwa [e] at hfull

/-! ### From the corners back to polynomials -/

theorem isMultilinear_C_mul_add {a b : K} {p q : MvPolynomial σ K} (hp : IsMultilinear p)
    (hq : IsMultilinear q) : IsMultilinear (C a * p + C b * q) := by
  classical
  intro d hd i
  rcases Finset.mem_union.mp (support_add hd) with h | h
  · exact isMultilinear_C_mul hp d h i
  · exact isMultilinear_C_mul hq d h i

/-- **Every corner line is left by a multilinear line of the polynomial calculus**, given one
line to start from. -/
theorem exists_pcLine_of_cornerLine [Finite σ] {P : ι → MvPolynomial σ K} {D : ℕ}
    {q₀ : MvPolynomial σ K} (h0 : PCLine P D q₀) {f : (σ → Bool) → K}
    (h : CornerLine P D f) :
    ∃ p, PCLine P D p ∧ IsMultilinear p ∧ cornerFn p = f := by
  classical
  induction h with
  | zero =>
    have hl := PCLine.lin 0 0 h0 h0 (by simp)
    have e : C (0 : K) * q₀ + C 0 * q₀ = 0 := by simp
    rw [e] at hl
    refine ⟨0, hl, fun d hd => ?_, ?_⟩
    · simp at hd
    · funext v
      simp [cornerFn]
  | gen j hj =>
    exact ⟨multilinearize (P j), pcLine_multilinearize (.gen j hj),
      isMultilinear_multilinearize _, PCSize.cornerFn_multilinearize _⟩
  | lin a b _ _ ihf ihg =>
    obtain ⟨pf, hlf, hmf, rfl⟩ := ihf
    obtain ⟨pg, hlg, hmg, rfl⟩ := ihg
    refine ⟨C a * pf + C b * pg, .lin a b hlf hlg ?_, isMultilinear_C_mul_add hmf hmg, ?_⟩
    · exact (PCSize.totalDegree_C_mul_add_le _ _ _ _).trans
        (max_le (pcLine_totalDegree_le hlf) (pcLine_totalDegree_le hlg))
    · funext v
      simp [cornerFn]
  | mulVar i q _ hd hqf ih =>
    obtain ⟨pf, hl, hm, hc⟩ := ih
    have hpf : pf = multilinearize q :=
      hm.eq_of_eval_cubePoint (isMultilinear_multilinearize q) fun v => by
        rw [eval_cubePoint_multilinearize]
        exact congrFun (hc.trans hqf.symm) v
    have hdeg : pf.totalDegree ≤ q.totalDegree := by
      rw [hpf]
      refine PCSize.totalDegree_multilinearize_le fun d hd' => ?_
      have h1 := le_totalDegree hd'
      have h2 : d.support.card ≤ d.sum fun _ e => e := by
        rw [Finsupp.sum, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun i hi =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      omega
    have hl2 : PCLine P D (X i * pf) := by
      refine .mulVar i hl ((totalDegree_mul _ _).trans ?_)
      rw [totalDegree_X]
      omega
    refine ⟨multilinearize (X i * pf), pcLine_multilinearize hl2,
      isMultilinear_multilinearize _, ?_⟩
    rw [PCSize.cornerFn_multilinearize, cornerFn_X_mul, cornerFn_X_mul, hc, hqf]

theorem exists_gen_of_cornerLine {P : ι → MvPolynomial σ K} {D : ℕ} {f : (σ → Bool) → K}
    (h : CornerLine P D f) (hne : f ≠ 0) : ∃ j, (P j).totalDegree ≤ D := by
  induction h with
  | zero => exact absurd rfl hne
  | gen j hj => exact ⟨j, hj⟩
  | @lin f g a b _ _ ihf ihg =>
    by_cases hf : f = 0
    · by_cases hg : g = 0
      · subst hf hg
        simp at hne
      · exact ihg hg
    · exact ihf hf
  | mulVar i p _ _ hpf ih =>
    refine ih fun hf0 => hne ?_
    rw [cornerFn_X_mul, hpf, hf0]
    funext v
    simp

/-- **A refutation on the corners is a refutation in the polynomial calculus**, of the same
degree: the Boolean axioms multilinearize every line. -/
theorem pcRefutes_of_cornerRefutes [Finite σ] {P : ι → MvPolynomial σ K} {D : ℕ}
    (h : CornerRefutes P D) : PCRefutes P D := by
  obtain ⟨j, hj⟩ := exists_gen_of_cornerLine h (fun h0 => by
    have := congrFun h0 fun _ => false
    simp at this)
  obtain ⟨p, hl, hm, hc⟩ := exists_pcLine_of_cornerLine (.gen j hj) h
  have hp1 : p = 1 := hm.eq_of_eval_cubePoint isMultilinear_one fun v => by
    have := congrFun hc v
    simpa [cornerFn] using this
  rw [hp1] at hl
  exact hl

end DegreeSize

end Redundancy
