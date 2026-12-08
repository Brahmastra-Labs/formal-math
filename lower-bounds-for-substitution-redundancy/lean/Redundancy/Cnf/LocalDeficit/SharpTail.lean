import Redundancy.Cnf.LocalDeficit.NearRigidDeficit

/-!
# The sign first moment with the exact rate

The lower tail of the number of covered positions with the exact Chernoff rate, and the union bound
over sets. Used for Theorem 2.
-/

/-! ## The sign first moment, sharp

Fix the permutations `π`, a corner `v` and a set `K` of positions; a sign
vector avoids a set `R` of positions with probability at most `(7/8)^{|R|}`
(`card_avoidK_le`).

* `pow_lt_of_not_deficit_gen` (Markov over corners, ratio `m`): if
  `m Σ_w touchCov F M (V w) < (m − 1) k 2^n` then more than a `1/m` fraction of the corners `w`
  have `touchCov (V w) < k`, hence `2^n < m 2^{|M|} #{u : touchCov u < k}`.
  `exists_bad_of_not_localDeficit_gen`: `¬ LocalDeficit F γn γd T` gives such an `M` with
  `k = κ |M|` whenever `m ≥ 1` and `γn m ≤ κ γd (m − 1)`. The threshold is `κ = γ m/(m − 1)`, not `2
  γ`.
* `sum_pow_card_le_gen` (union over `M`): `Σ_{|M| ≥ T} q^{|M|} ≤ ρ^T / (1 − ρ)` when
  `e n q ≤ ρ T`.

**Constants.** Per moved variable the condition is
`⌊2P/3⌋ ln(8/(7 + y)) ≥ κ ln(1/y) + ln(2 e n/(ρ T))`. The slope `ln(8/(7+y)) / ln(1/y)` is
`0.0931` at `y = 1/2`, `0.1104` at `y = 3/4`, and tends to `1/8` as `y → 1` (then
`γ → (2P/3)/8 = P/12`); had `ln(1/(y + 7/8)) / (2 ln(1/y))`, at most `0.0143`. -/

namespace Redundancy

namespace Cnf

open Finset RandomXor Counting

variable {n : ℕ}

/-! ### Markov over corners with a general ratio (any CNF) -/

/-- **Markov over corners, ratio `m`.** If `m Σ_w touchCov F M (V w) < (m − 1) k 2^n`, then
`2^n < m 2^{|M|} #{u : touchCov F M u < k}`. -/
theorem pow_lt_of_not_deficit_gen {F : Finset (Pattern n)} {M : Finset (Fin n)}
    {V : Vertex n → Vertex n} (hV : LocalRecolor M V) {k m : ℕ}
    (h : m * ∑ w, touchCov F M (V w) < (m - 1) * k * 2 ^ n) :
    2 ^ n < m * 2 ^ M.card * ((univ : Finset (Vertex n)).filter fun u =>
      touchCov F M u < k).card := by
  classical
  set Bad := (univ : Finset (Vertex n)).filter fun w => touchCov F M (V w) < k with hBad
  set Good := (univ : Finset (Vertex n)).filter fun w => ¬ touchCov F M (V w) < k with hGood
  have hsplit : Bad.card + Good.card = 2 ^ n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Vertex n)))
      (fun w => touchCov F M (V w) < k)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact this
  have hmk : k * Good.card ≤ ∑ w, touchCov F M (V w) := by
    calc k * Good.card = ∑ _w ∈ Good, k := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ Good, touchCov F M (V w) :=
          sum_le_sum fun w hw => not_lt.mp (mem_filter.mp hw).2
      _ ≤ ∑ w, touchCov F M (V w) := sum_le_sum_of_subset (filter_subset _ _)
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  have hG : m * Good.card < (m - 1) * 2 ^ n := by
    have h1 : k * (m * Good.card) < k * ((m - 1) * 2 ^ n) := by
      calc k * (m * Good.card) = m * (k * Good.card) := by ring
        _ ≤ m * ∑ w, touchCov F M (V w) := Nat.mul_le_mul_left _ hmk
        _ < (m - 1) * k * 2 ^ n := h
        _ = k * ((m - 1) * 2 ^ n) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hB : 2 ^ n < m * Bad.card := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel] at hG
    have e : (j + 1) * (Bad.card + Good.card) = (j + 1) * 2 ^ n := by rw [hsplit]
    nlinarith
  have hfib : Bad.card ≤ 2 ^ M.card * (Bad.image V).card := by
    refine card_le_mul_card_image Bad _ fun a _ => ?_
    refine le_trans (card_le_card fun w hw => ?_) (card_agree_le M a)
    obtain ⟨-, hwa⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    rw [← hV w i hi, hwa]
  have himg : Bad.image V ⊆ (univ : Finset (Vertex n)).filter fun u => touchCov F M u < k := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  have h2 := Nat.mul_le_mul_left (2 ^ M.card) (card_le_card himg)
  calc 2 ^ n < m * Bad.card := hB
    _ ≤ m * (2 ^ M.card * ((univ : Finset (Vertex n)).filter fun u =>
          touchCov F M u < k).card) := Nat.mul_le_mul_left _ (hfib.trans h2)
    _ = _ := by ring

/-- **`¬ LocalDeficit` gives a set `M` with many corners below `κ |M|`**, as soon as
`γn m ≤ κ γd (m − 1)`. -/
theorem exists_bad_of_not_localDeficit_gen {F : Finset (Pattern n)} {γn γd κ m T : ℕ}
    (hm : 1 ≤ m) (hκ : γn * m ≤ κ * γd * (m - 1)) (h : ¬ LocalDeficit F γn γd T) :
    ∃ M : Finset (Fin n), T ≤ M.card ∧ 2 ^ n < m * 2 ^ M.card *
      ((univ : Finset (Vertex n)).filter fun u => touchCov F M u < κ * M.card).card := by
  unfold LocalDeficit at h
  push Not at h
  obtain ⟨M, hT, V, hV, hlt⟩ := h
  refine ⟨M, hT, pow_lt_of_not_deficit_gen hV ?_⟩
  have : γd * (m * ∑ w, touchCov F M (V w)) < γd * ((m - 1) * (κ * M.card) * 2 ^ n) := by
    calc γd * (m * ∑ w, touchCov F M (V w)) = m * (γd * ∑ w, touchCov F M (V w)) := by ring
      _ < m * (γn * M.card * 2 ^ n) := by
          exact Nat.mul_lt_mul_of_pos_left hlt hm
      _ = γn * m * (M.card * 2 ^ n) := by ring
      _ ≤ κ * γd * (m - 1) * (M.card * 2 ^ n) := Nat.mul_le_mul_right _ hκ
      _ = γd * ((m - 1) * (κ * M.card) * 2 ^ n) := by ring
  exact Nat.lt_of_mul_lt_mul_left this

namespace Sparse

variable {P N : ℕ}

/-! ### The Chernoff lower tail -/

/-! ### Markov over signs and the union over `M` -/

/-- **One binomial term**: if `e n q ≤ ρ t` then `C(n,t) q^t ≤ ρ^t`. -/
theorem choose_mul_pow_le_gen (n t : ℕ) {q ρ : ℝ} (hq0 : 0 ≤ q) (ht : 1 ≤ t)
    (h : Real.exp 1 * n * q ≤ ρ * t) : (n.choose t : ℝ) * q ^ t ≤ ρ ^ t := by
  have h1 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t n
  have h2 : (t : ℝ) ^ t / t.factorial ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp (t : ℝ) (by positivity) t
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hfac : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have hr : Real.exp 1 * n * q / t ≤ ρ := by
    rw [div_le_iff₀ htpos]; exact h
  have hr0 : 0 ≤ Real.exp 1 * n * q / t := by positivity
  calc (n.choose t : ℝ) * q ^ t ≤ (n : ℝ) ^ t / t.factorial * q ^ t :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((n * q / t) ^ t) * ((t : ℝ) ^ t / t.factorial) := by
        rw [div_pow, mul_pow]; field_simp
    _ ≤ ((n * q / t) ^ t) * Real.exp t := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * n * q / t) ^ t := by
        rw [← Real.exp_one_pow, ← mul_pow]; congr 1; ring
    _ ≤ ρ ^ t := pow_le_pow_left₀ hr0 hr t

/-- **The union over `M`**: `Σ_{|M| ≥ T} q^{|M|} ≤ ρ^T / (1 − ρ)` when `e n q ≤ ρ T`. -/
theorem sum_pow_card_le_gen (n T : ℕ) (hT : 1 ≤ T) {q ρ : ℝ} (hq0 : 0 ≤ q) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (h : Real.exp 1 * n * q ≤ ρ * T) :
    ∑ M ∈ (univ : Finset (Finset (Fin n))).filter (fun M => T ≤ M.card), q ^ M.card ≤
      ρ ^ T / (1 - ρ) := by
  rw [sum_filter, ← powerset_univ,
    sum_powerset_apply_card (f := fun m => if T ≤ m then q ^ m else 0), card_univ,
    Fintype.card_fin]
  have hterm : ∀ t ∈ range (n + 1), (n.choose t) • (if T ≤ t then q ^ t else 0) ≤
      if T ≤ t then ρ ^ t else 0 := by
    intro t _
    rw [nsmul_eq_mul]
    split_ifs with hTt
    · refine choose_mul_pow_le_gen n t hq0 (hT.trans hTt) (h.trans ?_)
      have : (T : ℝ) ≤ t := by exact_mod_cast hTt
      exact mul_le_mul_of_nonneg_left this hρ0
    · simp
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Ico T (n + 1)) (fun t ht => ?_)
    fun _ _ _ => by positivity) (geom_sum_Ico_le_of_lt_one hρ0 hρ1)
  obtain ⟨h1, h2⟩ := mem_filter.mp ht
  exact mem_Ico.mpr ⟨h2, mem_range.mp h1⟩

end Sparse

end Cnf

end Redundancy
