import Redundancy.Cnf.Sparse.Restrictions

/-!
# Safe restrictions

A safe-restriction lemma with selection probability `2^(-a)` for any depth `a` and conditioning loss
`O(m p²)`. Used for Theorems 1, 2 and Proposition 10.
-/

/-! ## Safe restrictions with quadratic conditioning loss

The restrictions of select every variable independently with
probability `p` (all of `a` random choices land, `p = 2^{-a}`), condition on *no connected set of at
most `R` constraints being dense* (dense: fewer than `|E| / 7` boundary variables left free),
and set the selected variables uniformly. took `a = 42 τ` and bounded the probability
that a set `K` of `k` constraints is dense by `8^k θ^{45 + 4k}` (`θ = 2^{-τ}`): this is
`p^{45/42}` per set at best, so the conditioning loss `2 m θ^{45}` had to stay below the spread
`θ^{42} w / 4`, i.e. `θ³ ≲ w / m`, which forced `w ≳ m^{14/15}` (`ScaledParams.exponent_bound`).

The point here: a dense set must have at least **two** of its boundary variables selected,
for every size (`exponent_bound2`), and at least `(k + 1) / 6` of them. So

* `exponent_bound2`: with `j = |∂K| - ⌊(k - 1)/7⌋`, `2 ≤ j` and `k + 1 ≤ 6 j` (from
  `5/3` expansion and local sparsity at four, the same facts as ).
* `qDense_le2`: if `16 D ≤ 2^s` and `6 s ≤ a`, then
  `P[K dense] · (2 D)^k ≤ 2^{11 s} p²`. (`D` is the count base of connected sets.)
* `sum_qDense_le2`: at degree `Δ`, with `16 (3Δ)² ≤ 2^s`, `6 s ≤ a`, the dense sets
  have total probability at most `m · 2^{11 s} · p²`. `sparseCoins_ge2`: the sparse random choice
  sets
  have proportion at least `exp(-2 m 2^{11 s} p²)` (Harris–Kleitman).
* `two_pow_mul_card_compat_le_gen`: the spread count for any random choice depth `a`.
* `smallSafeRestrictions2` (**the new lemma**): at degree `Δ`, `16 (3Δ)² ≤ 2^s`,
  `6 s ≤ a`, `8 m 2^{11 s} ≤ (w + 1) 2^a`, `4 b 2^a ≤ w + 1`,
  `n p + 2 m 2^{11 s} p² ≤ K / 2`: restrictions that are relative expanders (constant `7`, up
  to `R`), of support at most `K`, with every face wider than `w` compatible with at most a
  `2 · 2^{-b}` fraction. The conditioning condition is now `p ≲ w / m`, the spread
  `b ≲ p w`, so `b ≈ w² / m` and the support is `≈ p n ≈ w n / m`.
  (`smallSafeRestrictions2_six`: the case `Δ = 6`, `s = 13`, `2^{11 s} = 2^{143}`.)
* `cnfSafeRestrictions2`: the same for sparse 3-CNFs of degree `Δ` (`CNF3SparseD`), via
  the clause system.

**Why condition rather than close.** A closure-style restriction (extend `supp ρ` to the
closure `Cl(supp ρ)`) keeps the spread for free, since compatibility is antitone in `ρ`, but
the values on `Cl \ supp ρ` must satisfy every closure constraint *together with the random
values on `supp ρ`*; for parity constraints this can fail, and its probability is again a
union bound over small dense sets, i.e. the same `O(m p²)`. Conditioning is therefore kept;
with `p ≈ K / n` its loss is `≈ K² / n`, against a spread `≈ K w / n`, so it costs a constant
factor exactly when `K ≲ w`, which `scale_bound` (support and width both `≤ t`) allows anyway.
The exponent `2` is sharp for these hypotheses (`exponent_two_attained`: six constraints,
ten variables, two boundary variables), so a loss `o(m p²)` needs stronger local facts.

The scaled PR⁻ chain built on it, and its consequences, are in
`Redundancy.Cnf.SafeRestrictionsChain`. -/

namespace Redundancy

namespace SafeRestrictions

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Every dense set needs two selected boundary variables -/

omit [Fintype ι] [DecidableEq ι] in
/-- **The sharp exponent bound.** For a nonempty set `K` of `k` constraints reading at least
`5k/3` variables, and at least `2k + 1` when `k ≤ 4`, the number
`j = |∂K| - ⌊(k-1)/7⌋` of boundary variables that a dense `K` must have selected satisfies
`2 ≤ j` and `k + 1 ≤ 6 j`. -/
theorem exponent_bound2 (T : ParityBoard n ι) [DecidableEq ι] {K : Finset ι} (hne : K.Nonempty)
    (hG : 5 * K.card ≤ 3 * (K.biUnion (vars T)).card)
    (hLS : K.card ≤ 4 → 2 * K.card + 1 ≤ (K.biUnion (vars T)).card) :
    (K.card - 1) / 7 ≤ (bdry T K).card ∧ 2 ≤ (bdry T K).card - (K.card - 1) / 7 ∧
      K.card + 1 ≤ 6 * ((bdry T K).card - (K.card - 1) / 7) := by
  have h2 := two_mul_card_biUnion_le T K
  have hpos := hne.card_pos
  generalize K.card = k at *
  generalize (K.biUnion (vars T)).card = v at *
  generalize (bdry T K).card = β at *
  by_cases h9 : k ≤ 9
  · interval_cases k <;> omega
  · omega

/-! ### A dense set is rare, sharply -/

omit [Fintype ι] in
/-- **A dense set is rare (sharp form).** With `a` random choices per variable (`p = 2^{-a}`), if
`16 D ≤ 2^s` and `6 s ≤ a`, then `P[K dense] · (2 D)^k ≤ 2^{11 s} p²`. -/
theorem qDense_le2 (T : ParityBoard n ι) {a s D : ℕ} {K : Finset ι} (hne : K.Nonempty)
    (hG : 5 * K.card ≤ 3 * (K.biUnion (vars T)).card)
    (hLS : K.card ≤ 4 → 2 * K.card + 1 ≤ (K.biUnion (vars T)).card)
    (hs : 16 * D ≤ 2 ^ s) (ha : 6 * s ≤ a) :
    qDense T a K * (2 * D : ℝ) ^ K.card ≤ 2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2 := by
  obtain ⟨hj0, hj2, hj6⟩ := exponent_bound2 T hne hG hLS
  set j := (bdry T K).card - (K.card - 1) / 7 with hjdef
  set k := K.card with hk
  set β := (bdry T K).card with hβ
  have hbn : β ≤ n := by
    have := card_le_univ (bdry T K); simpa using this
  have hjn : j ≤ n := by omega
  have hb3 : β ≤ 3 * k := card_bdry_le T K
  have hc := card_violates_le (t := a) T K
  rw [← hjdef] at hc
  -- the exponent arithmetic: `s k + 2 a ≤ 11 s + a j`
  have key : s * k + 2 * a ≤ 11 * s + a * j := by
    obtain ⟨i, hi⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [hi] at hj6 ⊢
    have h1 : s * k ≤ s * (6 * i + 11) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 6 * s * i ≤ a * i := Nat.mul_le_mul_right _ ha
    nlinarith
  -- in naturals: `count · (2D)^k · 2^{2a} ≤ 2^{11 s} · 2^{n a}`
  have hnat : ((univ : Finset (Finset (Fin n × Fin a))).filter
      fun c => Violates T (sel c) 7 K).card * (2 * D) ^ k * 2 ^ (2 * a) ≤
        2 ^ (11 * s) * 2 ^ (n * a) := by
    have hexp : n * a - a * j + a * j = n * a := by
      have : a * j ≤ n * a := by rw [mul_comm n]; exact Nat.mul_le_mul_left _ hjn
      omega
    have h8 : 2 ^ β ≤ 8 ^ k := by
      calc 2 ^ β ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) hb3
        _ = 8 ^ k := by rw [pow_mul]; norm_num
    have h16 : 8 ^ k * (2 * D) ^ k ≤ 2 ^ (s * k) := by
      rw [← mul_pow, pow_mul]
      exact Nat.pow_le_pow_left (by omega) k
    calc ((univ : Finset (Finset (Fin n × Fin a))).filter
          fun c => Violates T (sel c) 7 K).card * (2 * D) ^ k * 2 ^ (2 * a)
        ≤ 2 ^ β * 2 ^ (n * a - a * j) * (2 * D) ^ k * 2 ^ (2 * a) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ ≤ 8 ^ k * 2 ^ (n * a - a * j) * (2 * D) ^ k * 2 ^ (2 * a) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8))
      _ = (8 ^ k * (2 * D) ^ k) * 2 ^ (2 * a) * 2 ^ (n * a - a * j) := by ring
      _ ≤ 2 ^ (s * k) * 2 ^ (2 * a) * 2 ^ (n * a - a * j) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h16)
      _ = 2 ^ (s * k + 2 * a) * 2 ^ (n * a - a * j) := by rw [← pow_add]
      _ ≤ 2 ^ (11 * s + a * j) * 2 ^ (n * a - a * j) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) key)
      _ = 2 ^ (11 * s) * 2 ^ (n * a) := by
          have hexp' : a * j + (n * a - a * j) = n * a := by omega
          rw [pow_add, mul_assoc, ← pow_add, hexp']
  unfold qDense
  have h2N : (0 : ℝ) < 2 ^ (n * a) := by positivity
  have hr : (((univ : Finset (Finset (Fin n × Fin a))).filter
      fun c => Violates T (sel c) 7 K).card : ℝ) * (2 * D) ^ k * 2 ^ (2 * a) ≤
        2 ^ (11 * s) * 2 ^ (n * a) := by exact_mod_cast hnat
  have hp : ((1 / 2 : ℝ) ^ a) ^ 2 * 2 ^ (2 * a) = 1 := by
    rw [← pow_mul, mul_comm a 2, ← mul_pow]; norm_num
  have h22 : (0 : ℝ) < 2 ^ (2 * a) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2N]
  have : (((univ : Finset (Finset (Fin n × Fin a))).filter
      fun c => Violates T (sel c) 7 K).card : ℝ) * (2 * D) ^ k ≤
        2 ^ (11 * s) * 2 ^ (n * a) * ((1 / 2 : ℝ) ^ a) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ a) ^ 2)
    rw [mul_assoc _ (2 ^ (2 * a) : ℝ), mul_comm (2 ^ (2 * a) : ℝ), hp, mul_one] at this
    exact this
  linarith

/-! ### The dense sets have total probability `O(m p²)` -/

/-- `∑_{k=1}^{R} 2^{-k} = 1 - 2^{-R}`. -/
theorem sum_Icc_half_pow (R : ℕ) : ∑ k ∈ Icc 1 R, (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_Icc_succ_top (by omega), ih, pow_succ]
    ring

/-- Every connected set of at most `R` constraints is nonempty, of size at most `R`. -/
theorem mem_connSets {T : ParityBoard n ι} {R : ℕ} {K : Finset ι} (hK : K ∈ connSets T R) :
    K.Nonempty ∧ K.card ≤ R := by
  obtain ⟨u, -, hu⟩ := mem_biUnion.mp hK
  obtain ⟨k, hk, hKk⟩ := mem_biUnion.mp hu
  obtain ⟨hKg, hKc⟩ := mem_grownSets.mp hKk
  exact ⟨⟨u, hKg.root_mem⟩, by rw [hKc]; exact (mem_Icc.mp hk).2⟩

/-- **The dense sets have total probability at most `m 2^{11 s} p²`.** At degree `Δ ≥ 1`,
with `16 (3Δ)² ≤ 2^s` and `6 s ≤ a`. -/
theorem sum_qDense_le2 (T : ParityBoard n ι) {R a s Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ Δ)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (hs : 16 * (3 * Δ) ^ 2 ≤ 2 ^ s) (ha : 6 * s ≤ a) :
    ∑ K ∈ connSets T R, qDense T a K ≤
      Fintype.card ι * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2) := by
  set C : ℝ := 2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set D : ℕ := (3 * Δ) ^ 2 with hD
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD1
  have hN : ∀ u, (nbhd T u).card ≤ 3 * Δ := fun u => card_nbhd_le T hdeg u
  have h1 := sum_biUnion_le_of_nonneg univ (fun u => (Icc 1 R).biUnion (grownSets T u))
    (qDense T a) (fun K => qDense_nonneg T K)
  refine h1.trans ?_
  have hper : ∀ u : ι, ∑ K ∈ (Icc 1 R).biUnion (grownSets T u), qDense T a K ≤ C := by
    intro u
    refine (sum_biUnion_le_of_nonneg _ _ _ fun K => qDense_nonneg T K).trans ?_
    have hk : ∀ k ∈ Icc 1 R, ∑ K ∈ grownSets T u k, qDense T a K ≤ C * (1 / 2 : ℝ) ^ k := by
      intro k hk
      obtain ⟨hk1, hkR⟩ := mem_Icc.mp hk
      have hb : ∀ K ∈ grownSets T u k, qDense T a K ≤ C / (2 * D : ℝ) ^ k := by
        intro K hK
        obtain ⟨hKg, hKk⟩ := mem_grownSets.mp hK
        have hne : K.Nonempty := ⟨u, hKg.root_mem⟩
        have := qDense_le2 T (a := a) (s := s) (D := D) hne (hG K hne (by omega))
          (fun h4 => hLS K hne h4) hs ha
        rw [hKk] at this
        rw [le_div_iff₀ (by positivity)]
        exact this
      have hcnt : ((grownSets T u k).card : ℝ) ≤ (D : ℝ) ^ k := by
        have h := card_grown_le T hN u k
        have h' : (3 * Δ) ^ (2 * (k - 1)) ≤ D ^ k := by
          rw [hD, ← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h.trans h'
      calc ∑ K ∈ grownSets T u k, qDense T a K
          ≤ ∑ _K ∈ grownSets T u k, C / (2 * D : ℝ) ^ k := sum_le_sum hb
        _ = (grownSets T u k).card * (C / (2 * D : ℝ) ^ k) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) ^ k * (C / (2 * D : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ = C * (1 / 2 : ℝ) ^ k := by
            rw [mul_pow]
            field_simp
            rw [mul_assoc, ← mul_pow]; norm_num
    refine (sum_le_sum hk).trans ?_
    rw [← mul_sum, sum_Icc_half_pow]
    have : (0 : ℝ) ≤ (1 / 2) ^ R := by positivity
    nlinarith
  calc ∑ u, ∑ K ∈ (Icc 1 R).biUnion (grownSets T u), qDense T a K
      ≤ ∑ _u : ι, C := sum_le_sum fun u _ => hper u
    _ = Fintype.card ι * C := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Sparse random choice sets are not rare, sharply** (Harris–Kleitman). At degree `Δ ≥ 1`, with
`16 (3Δ)² ≤ 2^s` and `6 s ≤ a`, their proportion is at least `exp(-2 m 2^{11 s} p²)`. -/
theorem sparseCoins_ge2 (T : ParityBoard n ι) {R a s Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ Δ)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (hs : 16 * (3 * Δ) ^ 2 ≤ 2 ^ s) (ha : 6 * s ≤ a) :
    Real.exp (-(2 * (Fintype.card ι * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2)))) ≤
      ((sparseCoins T R a).card : ℝ) / 2 ^ (n * a) := by
  set C : ℝ := 2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2 with hC
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hs
      have : 1 ≤ (3 * Δ) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    · exact h
  have hChalf : C ≤ 1 / 2 := by
    have e1 : ((1 / 2 : ℝ) ^ a) ^ 2 ≤ (1 / 2) ^ (11 * s) * (1 / 2) ^ s := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ (11 * s) * (1 / 2) ^ (11 * s) = 1 := by rw [← mul_pow]; norm_num
    have e3 : (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
        _ = 1 / 2 := pow_one _
    calc C ≤ 2 ^ (11 * s) * ((1 / 2) ^ (11 * s) * (1 / 2) ^ s) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = (1 / 2) ^ s := by rw [← mul_assoc, e2, one_mul]
      _ ≤ 1 / 2 := e3
  set D : ℕ := (3 * Δ) ^ 2 with hD
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hcardα : Fintype.card (Fin n × Fin a) = n * a := by simp
  have hH := harris_prod (α := Fin n × Fin a) (fun K c => ¬ Violates T (sel c) 7 K)
    (fun K x y hyx hx hv => hx (by
      unfold Violates at hv ⊢
      have : (bdry T K \ sel x).card ≤ (bdry T K \ sel y).card :=
        card_le_card (sdiff_subset_sdiff le_rfl (sel_mono hyx))
      calc 7 * (bdry T K \ sel x).card ≤ 7 * (bdry T K \ sel y).card :=
            Nat.mul_le_mul_left _ this
        _ < K.card := hv)) (connSets T R)
  rw [hcardα] at hH
  have hfac : ∀ K ∈ connSets T R,
      Real.exp (-(2 * qDense T a K)) ≤
        (((univ : Finset (Finset (Fin n × Fin a))).filter
          fun c => ¬ Violates T (sel c) 7 K).card : ℝ) / 2 ^ (n * a) := by
    intro K hK
    have hq : (((univ : Finset (Finset (Fin n × Fin a))).filter
        fun c => ¬ Violates T (sel c) 7 K).card : ℝ) / 2 ^ (n * a) = 1 - qDense T a K := by
      rw [Cnf.Sparse.one_sub_prop_eq]
      rfl
    rw [hq]
    refine exp_neg_two_mul_le (qDense_nonneg T K) ?_
    obtain ⟨hne, hKR⟩ := mem_connSets hK
    have hb := qDense_le2 T (a := a) (s := s) (D := D) hne (hG K hne hKR)
      (fun h4 => hLS K hne h4) hs ha
    have h1 : (1 : ℝ) ≤ (2 * D : ℝ) ^ K.card := by
      have : (1 : ℝ) ≤ 2 * D := by
        have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
        linarith
      exact one_le_pow₀ this
    have h0 := qDense_nonneg (t := a) T K
    nlinarith
  have hsum := sum_qDense_le2 T hΔ hdeg hG hLS hs ha (R := R)
  rw [← hC] at hsum
  calc Real.exp (-(2 * (Fintype.card ι * C)))
      ≤ Real.exp (-(2 * ∑ K ∈ connSets T R, qDense T a K)) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = ∏ K ∈ connSets T R, Real.exp (-(2 * qDense T a K)) := by
        rw [← Real.exp_sum]; congr 1; rw [mul_sum, ← sum_neg_distrib]
    _ ≤ ∏ K ∈ connSets T R, (((univ : Finset (Finset (Fin n × Fin a))).filter
          fun c => ¬ Violates T (sel c) 7 K).card : ℝ) / 2 ^ (n * a) :=
        prod_le_prod (fun K _ => (Real.exp_pos _).le) hfac
    _ ≤ _ := le_of_le_of_eq hH (by
        congr 3
        unfold sparseCoins
        ext c
        simp)

/-! ### The spread count at any random choice depth -/

/-- **The spread count at random choice depth `a`.** For any family `Sp` of random choice sets of
proportion at
least `exp(-y)`, with `y ≤ p (w + 1) / 4` (`p = 2^{-a}`) and `4 b 2^a ≤ w + 1`, the sample points
compatible with a face wider than `w` are at most a `2^{-b}` fraction. -/
theorem two_pow_mul_card_compat_le_gen {a w b : ℕ} (Sp : Finset (Finset (Fin n × Fin a)))
    {y : ℝ} (hSpge : Real.exp (-y) ≤ (Sp.card : ℝ) / 2 ^ (n * a))
    (hy : y ≤ (1 / 2 : ℝ) ^ a * (w + 1) / 4)
    (hb : 4 * b * 2 ^ a ≤ w + 1) (A : Pattern n) (hA : w < A.width) :
    2 ^ b * ((Sp ×ˢ (univ : Finset (Fin n → Bool))).filter
      fun ω => Compat (rpat ω.1 ω.2) A).card ≤ (Sp ×ˢ (univ : Finset (Fin n → Bool))).card := by
  classical
  set q : ℝ := (1 / 2 : ℝ) ^ a with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set Ω := Sp ×ˢ (univ : Finset (Fin n → Bool)) with hΩ
  have h2N : (0 : ℝ) < 2 ^ (n * a) := by positivity
  have hΩc : Ω.card = Sp.card * 2 ^ n := by
    rw [hΩ, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  set P : Finset (Fin n × Fin a) × (Fin n → Bool) → Prop :=
    fun ω => Compat (rpat ω.1 ω.2) A with hP
  set X := A.support with hX
  have hℓ : w + 1 ≤ X.card := by rw [hX, ← width_eq_card_support]; omega
  have hcount : (Ω.filter P).card ≤
      ∑ c : Finset (Fin n × Fin a), 2 ^ (n - (X ∩ sel c).card) := by
    have hsub : Ω.filter P ⊆ (univ : Finset (Finset (Fin n × Fin a))).biUnion
        fun c => ((univ : Finset (Fin n → Bool)).filter fun v => Compat (rpat c v) A).image
          fun v => (c, v) := by
      intro ω hω
      refine mem_biUnion.mpr ⟨ω.1, mem_univ _, mem_image.mpr ⟨ω.2,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2⟩, rfl⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun c _ => ?_))
    refine card_image_le.trans ?_
    have := card_compat_le c A
    rwa [inter_comm] at this ⊢
  have hreal : ((Ω.filter P).card : ℝ) ≤
      2 ^ n * (((2 : ℝ) ^ a) ^ n * (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ X.card) := by
    rw [← sum_half_pow_sel X, mul_sum]
    have hc : ((Ω.filter P).card : ℝ) ≤
        ∑ c : Finset (Fin n × Fin a), ((2 ^ (n - (X ∩ sel c).card) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    refine hc.trans (sum_le_sum fun c _ => le_of_eq ?_)
    have hle : (X ∩ sel c).card ≤ n := by
      have := card_le_univ (X ∩ sel c); simpa using this
    push_cast
    rw [← mul_one ((2 : ℝ) ^ (n - (X ∩ sel c).card))]
    rw [show (2 : ℝ) ^ n = 2 ^ (n - (X ∩ sel c).card) * 2 ^ (X ∩ sel c).card by
      rw [← pow_add]; congr 1; omega]
    rw [mul_assoc, ← mul_pow]
    norm_num
  have hΩr : (Ω.card : ℝ) ≥ Real.exp (-y) * 2 ^ (n * a) * 2 ^ n := by
    rw [hΩc]; push_cast
    have := (le_div_iff₀ h2N).mp hSpge
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hpow : ((2 : ℝ) ^ a) ^ n = 2 ^ (n * a) := by rw [← pow_mul, mul_comm]
  rw [hpow] at hreal
  have hqa : q * 2 ^ a = 1 := by rw [hqdef, ← mul_pow]; norm_num
  have hpp : (1 / 2 : ℝ) ^ (a + 1) = q / 2 := by rw [pow_succ, hqdef]; ring
  have hexp1 : (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ X.card ≤ Real.exp (-(q / 2 * X.card)) := by
    rw [hpp]
    have h1 : 0 ≤ 1 - q / 2 := by linarith
    calc (1 - q / 2) ^ X.card ≤ (Real.exp (-(q / 2))) ^ X.card :=
          pow_le_pow_left₀ h1 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-(q / 2 * X.card)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h2b : (2 : ℝ) ^ b ≤ Real.exp b := by
    calc (2 : ℝ) ^ b ≤ (Real.exp 1) ^ b := by
          gcongr
          have := Real.add_one_le_exp 1; linarith
      _ = Real.exp b := by rw [← Real.exp_nat_mul, mul_one]
  have hbr : (b : ℝ) ≤ q * (w + 1) / 4 := by
    have : ((4 * b * 2 ^ a : ℕ) : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    have : (b : ℝ) * 4 * 2 ^ a * q ≤ (w + 1) * q := by nlinarith
    nlinarith [hqa]
  have hℓr : ((w : ℝ) + 1) ≤ X.card := by exact_mod_cast hℓ
  have hkey : (2 : ℝ) ^ b * (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ X.card ≤ Real.exp (-y) := by
    calc (2 : ℝ) ^ b * (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ X.card
        ≤ Real.exp b * Real.exp (-(q / 2 * X.card)) :=
          mul_le_mul h2b hexp1 (pow_nonneg (by rw [hpp]; linarith) _) (Real.exp_pos _).le
      _ = Real.exp (b - q / 2 * X.card) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-y) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  have hfin : (2 : ℝ) ^ b * ((Ω.filter P).card : ℝ) ≤ (Ω.card : ℝ) := by
    calc (2 : ℝ) ^ b * ((Ω.filter P).card : ℝ)
        ≤ 2 ^ b * (2 ^ n * (2 ^ (n * a) * (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ X.card)) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = (2 ^ b * (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ X.card) * (2 ^ (n * a) * 2 ^ n) := by ring
      _ ≤ Real.exp (-y) * (2 ^ (n * a) * 2 ^ n) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ ≤ (Ω.card : ℝ) := by rw [← mul_assoc]; exact hΩr
  exact_mod_cast hfin

/-! ### The new safe-restriction lemma -/

/-- **Safe restrictions with quadratic conditioning loss.** On a system of degree at most
`Δ ≥ 1` with `5/3` expansion up to `R` and local sparsity at four, let `p = 2^{-a}` with
`16 (3Δ)² ≤ 2^s`, `6 s ≤ a`, and
* (conditioning) `8 m 2^{11 s} ≤ (w + 1) 2^a`,
* (spread) `4 b 2^a ≤ w + 1`,
* (support) `n p + 2 m 2^{11 s} p² ≤ K / 2`.
Then there are indexed restrictions, each a relative expander with constant `7` up to `R` and
of support at most `K`, such that every face wider than `w` is compatible with at most a
`2 · 2^{-b}` fraction. Compared with `smallSafeRestrictions`: the random choice depth `a` is free
and
the conditioning condition is `p ≲ w / m` instead of `p^{1/14} ≲ w / m`. -/
theorem smallSafeRestrictions2 (T : ParityBoard n ι) {R w b a s Δ K : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ Δ)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (hs : 16 * (3 * Δ) ^ 2 ≤ 2 ^ s) (ha : 6 * s ≤ a)
    (hm : 8 * Fintype.card ι * 2 ^ (11 * s) ≤ (w + 1) * 2 ^ a)
    (hb : 4 * b * 2 ^ a ≤ w + 1)
    (hK : (n : ℝ) * (1 / 2 : ℝ) ^ a +
      2 * (Fintype.card ι * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2)) ≤ (K : ℝ) / 2) :
    ∃ (N : ℕ) (ρ : Fin N → Pattern n), 0 < N ∧ (∀ i, RelExpander T (ρ i) R 7) ∧
      (∀ i, (ρ i).support.card ≤ K) ∧
      ∀ A : Pattern n, w < A.width → 2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ 2 * N :=
          by
  classical
  set Sp := sparseCoins T R a with hSp
  set y : ℝ := 2 * (Fintype.card ι * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2)) with hydef
  have hSpge : Real.exp (-y) ≤ (Sp.card : ℝ) / 2 ^ (n * a) :=
    sparseCoins_ge2 T hΔ hdeg hG hLS hs ha
  have hy : y ≤ (1 / 2 : ℝ) ^ a * (w + 1) / 4 := by
    have hmr : (8 * Fintype.card ι * 2 ^ (11 * s) : ℝ) ≤ ((w : ℝ) + 1) * 2 ^ a := by
      exact_mod_cast hm
    have hqa : (1 / 2 : ℝ) ^ a * 2 ^ a = 1 := by rw [← mul_pow]; norm_num
    have hq0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
    rw [hydef]
    have := mul_le_mul_of_nonneg_right hmr (by positivity : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ a) ^ 2)
    have e : ((w : ℝ) + 1) * 2 ^ a * ((1 / 2 : ℝ) ^ a) ^ 2 = ((w : ℝ) + 1) * (1 / 2 : ℝ) ^ a := by
      rw [sq, ← mul_assoc, mul_assoc ((w : ℝ) + 1), mul_comm (2 ^ a : ℝ), hqa]; ring
    rw [e] at this
    nlinarith
  obtain ⟨hhalf, hΩpos⟩ := Cnf.Sparse.half_of_lower (K := K) Sp hSpge hK
  set Ω := Sp ×ˢ (univ : Finset (Fin n → Bool)) with hΩ
  set Ω' := Ω.filter fun ω => (sel ω.1).card ≤ K with hΩ'
  set e := Ω'.equivFin
  refine ⟨Ω'.card, fun i => rpat (e.symm i).1.1 (e.symm i).1.2, by omega, fun i => ?_,
    fun i => ?_, fun A hA => ?_⟩
  · exact relExpander_rpat T (mem_product.mp (mem_filter.mp (e.symm i).2).1).1 _
  · rw [support_rpat]
    exact (mem_filter.mp (e.symm i).2).2
  · have hcard1 : ((univ : Finset (Fin Ω'.card)).filter fun i =>
        Compat (rpat (e.symm i).1.1 (e.symm i).1.2) A).card =
        (Ω'.filter fun ω => Compat (rpat ω.1 ω.2) A).card := by
      have h1 : ((univ : Finset (Fin Ω'.card)).filter fun i =>
          Compat (rpat (e.symm i).1.1 (e.symm i).1.2) A).card =
          ((univ : Finset Ω').filter fun x => Compat (rpat x.1.1 x.1.2) A).card :=
        card_equiv e.symm (fun i => by simp)
      rw [h1]
      refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
        (fun ω hω => ⟨⟨ω, (mem_filter.mp hω).1⟩, by simpa using (mem_filter.mp hω).2, rfl⟩)
      exact mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩
    rw [hcard1]
    have hsub : (Ω'.filter fun ω => Compat (rpat ω.1 ω.2) A) ⊆
        Ω.filter fun ω => Compat (rpat ω.1 ω.2) A := fun ω hω =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hω).1).1, (mem_filter.mp hω).2⟩
    have := two_pow_mul_card_compat_le_gen (w := w) (b := b) Sp hSpge hy hb A hA
    calc 2 ^ b * (Ω'.filter fun ω => Compat (rpat ω.1 ω.2) A).card
        ≤ 2 ^ b * (Ω.filter fun ω => Compat (rpat ω.1 ω.2) A).card :=
          Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ Ω.card := this
      _ ≤ 2 * Ω'.card := hhalf

/-- **The case of degree six** (`s = 13`, `2^{11 s} = 2^{143}`), with the conditions in
naturals: `78 ≤ a`, `2^{146} m ≤ (w + 1) 2^a`, `4 b 2^a ≤ w + 1`,
`2 (n 2^a + 2^{144} m) ≤ K 2^{2a}`. -/
theorem smallSafeRestrictions2_six (T : ParityBoard n ι) {R w b a K : ℕ}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (ha : 78 ≤ a)
    (hm : 2 ^ 146 * Fintype.card ι ≤ (w + 1) * 2 ^ a)
    (hb : 4 * b * 2 ^ a ≤ w + 1)
    (hK : 2 * (n * 2 ^ a + 2 ^ 144 * Fintype.card ι) ≤ K * 2 ^ (2 * a)) :
    ∃ (N : ℕ) (ρ : Fin N → Pattern n), 0 < N ∧ (∀ i, RelExpander T (ρ i) R 7) ∧
      (∀ i, (ρ i).support.card ≤ K) ∧
      ∀ A : Pattern n, w < A.width → 2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ 2 * N :=
          by
  refine smallSafeRestrictions2 T (s := 13) (Δ := 6) (by norm_num) hdeg hG hLS (by norm_num)
    (by omega) (by
      have e : 8 * Fintype.card ι * 2 ^ (11 * 13) = 2 ^ 146 * Fintype.card ι := by ring
      rw [e]; exact hm) hb ?_
  set m : ℕ := Fintype.card ι
  set q : ℝ := (1 / 2 : ℝ) ^ a with hq
  have hqa : q * 2 ^ a = 1 := by rw [hq, ← mul_pow]; norm_num
  have hKr : (2 * (n * 2 ^ a + 2 ^ 144 * m) : ℝ) ≤ K * 2 ^ (2 * a) := by exact_mod_cast hK
  have e2 : (2 : ℝ) ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
  rw [e2] at hKr
  have hq0 : 0 ≤ q := by positivity
  have e3 : (2 : ℝ) ^ (11 * 13) = 2 ^ 143 := by norm_num
  rw [e3]
  have := mul_le_mul_of_nonneg_right hKr (by positivity : (0 : ℝ) ≤ q ^ 2)
  have e4 : (K : ℝ) * (2 ^ a * 2 ^ a) * q ^ 2 = K := by
    have : (2 ^ a * 2 ^ a : ℝ) * q ^ 2 = 1 := by rw [sq]; nlinarith [hqa]
    rw [mul_assoc, this, mul_one]
  rw [e4] at this
  have e5 : (2 * (n * 2 ^ a + 2 ^ 144 * m) : ℝ) * q ^ 2 =
      2 * (n * q * (q * 2 ^ a)) + 2 ^ 145 * m * q ^ 2 := by ring
  rw [e5, hqa] at this
  nlinarith

/-! ### Sparse 3-CNFs of degree `Δ` -/

end SafeRestrictions

end Redundancy
