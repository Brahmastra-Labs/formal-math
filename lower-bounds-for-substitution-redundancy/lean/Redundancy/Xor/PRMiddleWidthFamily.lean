import Redundancy.Xor.Propagation.SPRSafeRestrictions

/-!
# Restrictions with a separate width threshold

Safe restrictions with a separate line-width threshold and small support. Used for Theorem 1 and
Proposition 10.
-/

/-! ## Safe restrictions of small support, and boundaries of small sets

* **Few random choice sets select many variables** (`sum_two_pow_sel`, `card_sel_gt_mul_le`):
  `∑_c 2^{|sel c|} = (2^a + 1)^n` for `a` random choices per variable, so at most
  `(2^a + 1)^n / 2^{K+1}` random choice sets select more than `K` variables (an exponential Markov
  bound).
* **Safe restrictions of small support** (`smallSafeRestrictions`). Discard the sample
  points that select more than `K` variables. If `n 2^{-a} + 2 m θ^{45} ≤ K / 2`, at most half
  of the sparse sample points are discarded, so every remaining restriction is a relative
  expander with `|supp ρ| ≤ K`, and every face wider than `w` is compatible with at most a
  `2 · 2^{-b}` fraction. This is the typicality of `ρ` that needs, enforced at every
  index. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The spread count on the sample space -/

/-- **The spread count on the sample space.** On sparse random choices times values, the sample
points
compatible with a face wider than `w` are at most a `2^{-b}` fraction. -/
theorem two_pow_mul_card_compat_le (T : ParityBoard n ι) {R w b τ : ℕ}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (hθ : 2592 * ((1 / 2 : ℝ) ^ τ) ^ 4 ≤ 1 / 2)
    (hm : 8 * (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) ^ τ) ^ 3 ≤ w + 1)
    (hb : 4 * b * 2 ^ (42 * τ) ≤ w + 1) (A : Pattern n) (hA : w < A.width) :
    2 ^ b * ((sparseCoins T R (42 * τ) ×ˢ (univ : Finset (Fin n → Bool))).filter
      fun ω => Compat (rpat ω.1 ω.2) A).card ≤
        (sparseCoins T R (42 * τ) ×ˢ (univ : Finset (Fin n → Bool))).card := by
  classical
  set θ : ℝ := (1 / 2 : ℝ) ^ τ with hθdef
  have hθ0 : 0 < θ := by positivity
  set Sp := sparseCoins T R (42 * τ) with hSp
  set Ω := Sp ×ˢ (univ : Finset (Fin n → Bool)) with hΩ
  have hSpge := sparseCoins_ge T hdeg hG hLS hθ
  rw [← hθdef, ← hSp] at hSpge
  have h2N : (0 : ℝ) < 2 ^ (n * (42 * τ)) := by positivity
  have hΩc : Ω.card = Sp.card * 2 ^ n := by
    rw [hΩ, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  set P : Finset (Fin n × Fin (42 * τ)) × (Fin n → Bool) → Prop :=
    fun ω => Compat (rpat ω.1 ω.2) A with hP
  set X := A.support with hX
  have hℓ : w + 1 ≤ X.card := by rw [hX, ← width_eq_card_support]; omega
  -- count by random choice sets
  have hcount : (Ω.filter P).card ≤
      ∑ c : Finset (Fin n × Fin (42 * τ)), 2 ^ (n - (X ∩ sel c).card) := by
    have hsub : Ω.filter P ⊆ (univ : Finset (Finset (Fin n × Fin (42 * τ)))).biUnion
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
      2 ^ n * (((2 : ℝ) ^ (42 * τ)) ^ n * (1 - (1 / 2 : ℝ) ^ (42 * τ + 1)) ^ X.card) := by
    rw [← sum_half_pow_sel X, mul_sum]
    have hc : ((Ω.filter P).card : ℝ) ≤
        ∑ c : Finset (Fin n × Fin (42 * τ)), ((2 ^ (n - (X ∩ sel c).card) : ℕ) : ℝ) := by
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
  -- the final inequality
  have hΩr : (Ω.card : ℝ) ≥ Real.exp (-(2 * (Fintype.card ι * θ ^ 45))) *
      2 ^ (n * (42 * τ)) * 2 ^ n := by
    rw [hΩc]; push_cast
    have := (le_div_iff₀ h2N).mp hSpge
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hpow : ((2 : ℝ) ^ (42 * τ)) ^ n = 2 ^ (n * (42 * τ)) := by rw [← pow_mul, mul_comm]
  rw [hpow] at hreal
  have hθ42 : θ ^ 42 * 2 ^ (42 * τ) = 1 := by
    rw [hθdef, ← pow_mul, mul_comm τ 42, ← mul_pow]; norm_num
  have hpp : (1 / 2 : ℝ) ^ (42 * τ + 1) = θ ^ 42 / 2 := by
    rw [pow_succ, hθdef, ← pow_mul, mul_comm τ 42]; ring
  -- `(1 - θ^42/2)^ℓ ≤ exp(-θ^42 ℓ / 2)`
  have hexp1 : (1 - (1 / 2 : ℝ) ^ (42 * τ + 1)) ^ X.card ≤
      Real.exp (-(θ ^ 42 / 2 * X.card)) := by
    rw [hpp]
    have h1 : 0 ≤ 1 - θ ^ 42 / 2 := by
      have : θ ^ 42 ≤ 1 := pow_le_one₀ hθ0.le (pow_le_one₀ (by norm_num) (by norm_num))
      linarith
    calc (1 - θ ^ 42 / 2) ^ X.card ≤ (Real.exp (-(θ ^ 42 / 2))) ^ X.card :=
          pow_le_pow_left₀ h1 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-(θ ^ 42 / 2 * X.card)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h2b : (2 : ℝ) ^ b ≤ Real.exp b := by
    calc (2 : ℝ) ^ b ≤ (Real.exp 1) ^ b := by
          gcongr
          have := Real.add_one_le_exp 1; linarith
      _ = Real.exp b := by rw [← Real.exp_nat_mul, mul_one]
  have hbr : (b : ℝ) ≤ θ ^ 42 * (w + 1) / 4 := by
    have : ((4 * b * 2 ^ (42 * τ) : ℕ) : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    have hpos2 : (0 : ℝ) < 2 ^ (42 * τ) := by positivity
    have : (b : ℝ) * 4 * 2 ^ (42 * τ) * θ ^ 42 ≤ (w + 1) * θ ^ 42 := by
      nlinarith [pow_pos hθ0 42]
    nlinarith [hθ42]
  have hmr : 2 * (Fintype.card ι * θ ^ 45) ≤ θ ^ 42 * (w + 1) / 4 := by
    have : θ ^ 45 = θ ^ 3 * θ ^ 42 := by rw [← pow_add]
    rw [this]
    nlinarith [pow_pos hθ0 42]
  have hℓr : ((w : ℝ) + 1) ≤ X.card := by exact_mod_cast hℓ
  have hkey : (2 : ℝ) ^ b * (1 - (1 / 2 : ℝ) ^ (42 * τ + 1)) ^ X.card ≤
      Real.exp (-(2 * (Fintype.card ι * θ ^ 45))) := by
    calc (2 : ℝ) ^ b * (1 - (1 / 2 : ℝ) ^ (42 * τ + 1)) ^ X.card
        ≤ Real.exp b * Real.exp (-(θ ^ 42 / 2 * X.card)) :=
          mul_le_mul h2b hexp1 (pow_nonneg (by
            rw [hpp]
            have : θ ^ 42 ≤ 1 := pow_le_one₀ hθ0.le (pow_le_one₀ (by norm_num) (by norm_num))
            linarith) _) (Real.exp_pos _).le
      _ = Real.exp (b - θ ^ 42 / 2 * X.card) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(2 * (Fintype.card ι * θ ^ 45))) := by
          apply Real.exp_le_exp.mpr
          nlinarith [pow_pos hθ0 42]
  have hfin : (2 : ℝ) ^ b * ((Ω.filter P).card : ℝ) ≤ (Ω.card : ℝ) := by
    calc (2 : ℝ) ^ b * ((Ω.filter P).card : ℝ)
        ≤ 2 ^ b * (2 ^ n * (2 ^ (n * (42 * τ)) *
            (1 - (1 / 2 : ℝ) ^ (42 * τ + 1)) ^ X.card)) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = (2 ^ b * (1 - (1 / 2 : ℝ) ^ (42 * τ + 1)) ^ X.card) *
            (2 ^ (n * (42 * τ)) * 2 ^ n) := by ring
      _ ≤ Real.exp (-(2 * (Fintype.card ι * θ ^ 45))) * (2 ^ (n * (42 * τ)) * 2 ^ n) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ ≤ (Ω.card : ℝ) := by rw [← mul_assoc]; exact hΩr
  exact_mod_cast hfin

/-! ### Few random choice sets select many variables -/

section Select

variable {t : ℕ}

/-- **The exponential selection sum.** `∑_c 2^{|sel c|} = (2^t + 1)^n`. -/
theorem sum_two_pow_sel :
    ∑ c : Finset (Fin n × Fin t), 2 ^ (sel c).card = (2 ^ t + 1) ^ n := by
  classical
  rw [← Fintype.sum_equiv coinEquiv (fun χ => 2 ^ (sel (coinEquiv χ)).card) _ (fun _ => rfl)]
  have hterm : ∀ χ : Fin n → Finset (Fin t), 2 ^ (sel (coinEquiv χ)).card =
      ∏ x, (if χ x = univ then 2 else 1) := by
    intro χ
    rw [prod_ite, prod_const, prod_const_one, mul_one, sel_coinEquiv]
  simp_rw [hterm]
  rw [← Fintype.piFinset_univ,
    sum_prod_piFinset univ (fun _ s => if s = (univ : Finset (Fin t)) then 2 else 1)]
  have hfac : ∑ s : Finset (Fin t), (if s = univ then 2 else 1) = 2 ^ t + 1 := by
    have : ∀ s : Finset (Fin t), (if s = univ then 2 else 1) =
        1 + (if s = univ then 1 else 0) := by
      intro s; split_ifs <;> rfl
    simp_rw [this]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin,
      smul_eq_mul, mul_one, sum_ite_eq']
    simp
  rw [prod_congr rfl fun _ _ => hfac, prod_const, card_univ, Fintype.card_fin]

/-- **Exponential Markov.** The random choice sets selecting more than `K` variables, times
`2^{K+1}`, are
at most `(2^t + 1)^n`. -/
theorem card_sel_gt_mul_le (K : ℕ) :
    (univ.filter fun c : Finset (Fin n × Fin t) => K < (sel c).card).card * 2 ^ (K + 1) ≤
      (2 ^ t + 1) ^ n := by
  classical
  rw [← sum_two_pow_sel, card_eq_sum_ones, sum_mul]
  calc ∑ c ∈ univ.filter (fun c : Finset (Fin n × Fin t) => K < (sel c).card), 1 * 2 ^ (K + 1)
      ≤ ∑ c ∈ univ.filter (fun c : Finset (Fin n × Fin t) => K < (sel c).card),
          2 ^ (sel c).card := sum_le_sum fun c hc => by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hc).2
    _ ≤ ∑ c : Finset (Fin n × Fin t), 2 ^ (sel c).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

end Select

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

/-! ### Safe restrictions of small support -/

/-- **Safe restrictions of small support.** On a system of degree at most six with `5/3`
expansion up to `R` and local sparsity at four: if `2592 θ⁴ ≤ 1/2`, `8 m θ³ ≤ w + 1`,
`4 b 2^{42τ} ≤ w + 1` and `n 2^{-42τ} + 2 m θ^{45} ≤ K / 2` (`θ = 2^{-τ}`), there are indexed
restrictions, each a relative expander with constant `7` up to `R` and of support at most `K`,
such that every face wider than `w` is compatible with at most a `2 · 2^{-b}` fraction. -/
theorem smallSafeRestrictions (T : ParityBoard n ι) {R w b τ K : ℕ}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (hθ : 2592 * ((1 / 2 : ℝ) ^ τ) ^ 4 ≤ 1 / 2)
    (hm : 8 * (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) ^ τ) ^ 3 ≤ w + 1)
    (hb : 4 * b * 2 ^ (42 * τ) ≤ w + 1)
    (hK : (n : ℝ) * (1 / 2 : ℝ) ^ (42 * τ) + 2 * (Fintype.card ι * ((1 / 2 : ℝ) ^ τ) ^ 45) ≤
      (K : ℝ) / 2) :
    ∃ (N : ℕ) (ρ : Fin N → Pattern n), 0 < N ∧ (∀ i, RelExpander T (ρ i) R 7) ∧
      (∀ i, (ρ i).support.card ≤ K) ∧
      ∀ A : Pattern n, w < A.width → 2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ 2 * N :=
          by
  classical
  set a := 42 * τ with ha
  set θ : ℝ := (1 / 2 : ℝ) ^ τ with hθdef
  set Sp := sparseCoins T R a with hSp
  set Ω := Sp ×ˢ (univ : Finset (Fin n → Bool)) with hΩ
  set Ω' := Ω.filter fun ω => (sel ω.1).card ≤ K with hΩ'
  have hSpge := sparseCoins_ge T hdeg hG hLS hθ
  rw [← hθdef, ← ha, ← hSp] at hSpge
  have h2N : (0 : ℝ) < 2 ^ (n * a) := by positivity
  have hΩc : Ω.card = Sp.card * 2 ^ n := by
    rw [hΩ, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- few sparse random choice sets select more than `K` variables
  set Bad := univ.filter fun c : Finset (Fin n × Fin a) => K < (sel c).card with hBad
  have hBadc := card_sel_gt_mul_le (n := n) (t := a) K
  rw [← hBad] at hBadc
  have h2Bad : 2 * (Bad.card : ℝ) ≤ Sp.card := by
    have hy : (0 : ℝ) ≤ 2 * (Fintype.card ι * θ ^ 45) := by positivity
    set y := 2 * (Fintype.card ι * θ ^ 45) with hydef
    have hSp' : Real.exp (-y) * 2 ^ (n * a) ≤ Sp.card := (le_div_iff₀ h2N).mp hSpge
    have hB : (Bad.card : ℝ) * 2 ^ (K + 1) ≤ ((2 : ℝ) ^ a + 1) ^ n := by exact_mod_cast hBadc
    -- `(2^a + 1)^n ≤ 2^{na} exp(n 2^{-a})`
    have hq : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
    have h1 : ((2 : ℝ) ^ a + 1) ^ n ≤ 2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) := by
      have e1 : (2 : ℝ) ^ a + 1 = 2 ^ a * (1 + (1 / 2 : ℝ) ^ a) := by
        rw [mul_add, mul_one, ← mul_pow]; norm_num
      rw [e1, mul_pow, ← pow_mul, mul_comm a n]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + (1 / 2 : ℝ) ^ a) ^ n ≤ Real.exp ((1 / 2 : ℝ) ^ a) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ a)]) n
        _ = Real.exp (n * (1 / 2 : ℝ) ^ a) := by rw [← Real.exp_nat_mul]
    -- `exp(n 2^{-a} + y) ≤ 2^K`
    have h2 : Real.exp (n * (1 / 2 : ℝ) ^ a + y) ≤ 2 ^ K := by
      calc Real.exp (n * (1 / 2 : ℝ) ^ a + y) ≤ Real.exp (1 / 2 * K) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1 / 2) ^ K := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ 2 ^ K := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two K
    have hpos : (0 : ℝ) < 2 ^ (K + 1) := by positivity
    have hexp : Real.exp (n * (1 / 2 : ℝ) ^ a) * Real.exp y ≤ 2 ^ K := by
      rw [← Real.exp_add]; exact h2
    have hey : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have hBad' : (Bad.card : ℝ) * 2 ^ (K + 1) ≤
        2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) := hB.trans h1
    -- multiply out
    have hey0 : 0 < Real.exp y := Real.exp_pos y
    have hk2 : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    rw [hk2] at hBad'
    have : 2 * (Bad.card : ℝ) * 2 ^ K * Real.exp y ≤
        2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) * Real.exp y := by
      have := mul_le_mul_of_nonneg_right hBad' hey0.le
      linarith
    have h3 : 2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) * Real.exp y ≤ 2 ^ (n * a) * 2 ^ K := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have h4 : 2 * (Bad.card : ℝ) * Real.exp y ≤ 2 ^ (n * a) := by
      have h2K : (0 : ℝ) < 2 ^ K := by positivity
      nlinarith
    have h5 : 2 * (Bad.card : ℝ) ≤ Real.exp (-y) * 2 ^ (n * a) := by
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-y)).le
      nlinarith
    exact h5.trans hSp'
  have hΩbad : Ω.filter (fun ω => ¬ (sel ω.1).card ≤ K) ⊆ (Sp.filter fun c => K < (sel c).card) ×ˢ
      (univ : Finset (Fin n → Bool)) := by
    intro ω hω
    obtain ⟨h1, h2⟩ := mem_filter.mp hω
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp h1).1, by omega⟩, mem_univ _⟩
  have hSpB : (Sp.filter fun c => K < (sel c).card).card ≤ Bad.card :=
    card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
  have hhalf : Ω.card ≤ 2 * Ω'.card := by
    have hsplit := card_filter_add_card_filter_not (s := Ω) (p := fun ω => (sel ω.1).card ≤ K)
    have hb1 := card_le_card hΩbad
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hb1
    have hb2 : (Ω.filter (fun ω => ¬ (sel ω.1).card ≤ K)).card ≤ Bad.card * 2 ^ n :=
      hb1.trans (Nat.mul_le_mul_right _ hSpB)
    have h2B : 2 * Bad.card ≤ Sp.card := by exact_mod_cast h2Bad
    have : 2 * (Bad.card * 2 ^ n) ≤ Ω.card := by
      rw [hΩc, ← mul_assoc]; exact Nat.mul_le_mul_right _ h2B
    rw [← hΩ'] at hsplit
    omega
  have hSppos : (0 : ℝ) < Sp.card := by
    have := (Real.exp_pos _).trans_le hSpge
    rwa [div_pos_iff_of_pos_right h2N] at this
  have hΩpos : 0 < Ω.card := by
    rw [hΩc]
    have : 0 < Sp.card := by exact_mod_cast hSppos
    positivity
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
    have := two_pow_mul_card_compat_le T hdeg hG hLS hθ hm hb A hA
    rw [← ha, ← hSp, ← hΩ] at this
    calc 2 ^ b * (Ω'.filter fun ω => Compat (rpat ω.1 ω.2) A).card
        ≤ 2 ^ b * (Ω.filter fun ω => Compat (rpat ω.1 ω.2) A).card :=
          Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ Ω.card := this
      _ ≤ 2 * Ω'.card := hhalf

end XorRigidity

end Redundancy
