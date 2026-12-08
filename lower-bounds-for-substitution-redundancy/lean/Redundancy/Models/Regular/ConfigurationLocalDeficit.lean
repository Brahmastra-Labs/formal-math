import Redundancy.Models.Regular.ConfigurationOccurrences
import Redundancy.Models.Regular.ConfigurationSign
import Redundancy.Cnf.LocalDeficit.Basic
import Redundancy.Cnf.LocalDeficit.Sharp
import Redundancy.Cnf.LocalDeficit.SharpLonely

/-!
# The configuration model: local deficit

Local deficit for the configuration model with high probability, for `P ≥ 28116`. Used for Theorem
2.
-/

/-! ## local deficit and the lower bound on the configuration model

* `cdelDeg ω x`: the number of slots of deleted clauses holding a copy of `x`; their sum is
  `3 |cdeleted ω|` (`sum_cdelDeg`). `cfgF_bal_del`: every literal is forbidden by at least
  `P − cdelDeg ω x` kept clauses (no event needed).
* `localDeficit_cfg_sharp` (one sample `ω`): the two regimes of glued. Moderate sets are
  deterministic from occurrence sparsity and `cfgF_bal_del`
  (`localDeficit_of_lonely_sharp`); large sets are the sign first moment of over the
  twists `ctwS ω s`.
* `card_bad_mul_signs` (**the pair presentation**): since `ω ↦ ctwS ω s` is a bijection for
  every `s`, `#{ω : Q ω} · #signs = #{(ω, s) : Q (ctwS ω s)}`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### The deterministic inputs of the moderate regime -/

open Classical in
/-- The number of slots of deleted clauses holding a copy of `x`. -/
noncomputable def cdelDeg (ω : CSample P N) (x : Fin (N * 3)) : ℕ :=
  ((univ : Finset (CSlot P N)).filter fun a => a.1 ∈ cdeleted ω ∧ (ω a).1 = x).card

open Classical in
theorem sum_cdelDeg (ω : CSample P N) : ∑ x, cdelDeg ω x = 3 * (cdeleted ω).card := by
  have h := card_eq_sum_card_fiberwise (s := (cdeleted ω) ×ˢ (univ : Finset (Fin 3)))
    (t := (univ : Finset (Fin (N * 3)))) (f := fun a : CSlot P N => (ω a).1)
    (fun _ _ => mem_univ _)
  rw [card_product, card_univ, Fintype.card_fin, mul_comm] at h
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  unfold cdelDeg
  congr 1
  ext a
  simp [mem_product]

open Classical in
/-- **Every literal is forbidden by at least `P − cdelDeg ω x` clauses.** -/
theorem cfgF_bal_del (ω : CSample P N) (x : Fin (N * 3)) (b : Bool) :
    P ≤ ((cfgF ω).filter fun Q => (x, b) ∈ Q.fixed).card + cdelDeg ω x := by
  let t : Fin P → Fin (2 * P * N) := fun i => (ω.symm (x, b, i)).1
  set Kd := univ.filter fun i => t i ∈ cdeleted ω with hKd
  set Kk := univ.filter fun i => t i ∉ cdeleted ω with hKk
  have hsplit : Kd.card + Kk.card = P := by
    rw [hKd, hKk, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hd : Kd.card ≤ cdelDeg ω x := by
    unfold cdelDeg
    refine card_le_card_of_injOn (fun i => ω.symm (x, b, i)) (fun i hi => ?_)
      (fun i _ j _ h => by
        have := ω.symm.injective h
        simpa using this)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hi)).2, ?_⟩)
    rw [Equiv.apply_symm_apply]
  have htinj : Set.InjOn t Kk := by
    intro i hi j hj hij
    have hkept : t i ∉ cdeleted ω := (mem_filter.mp hi).2
    have hc : (ω.symm (x, b, i)).2 = (ω.symm (x, b, j)).2 := by
      refine cvar_injective_of_kept hkept ?_
      show (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, i)).2)).1 =
        (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, j)).2)).1
      have hij' : (ω.symm (x, b, i)).1 = (ω.symm (x, b, j)).1 := hij
      rw [Prod.mk.eta, hij', Prod.mk.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have he : ω.symm (x, b, i) = ω.symm (x, b, j) := Prod.ext hij hc
    have := ω.symm.injective he
    simpa using this
  have hKk' : Kk.card ≤ ((cfgF ω).filter fun Q => (x, b) ∈ Q.fixed).card := by
    refine card_le_card_of_injOn (fun i => cclause ω (t i)) (fun i hi => ?_) ?_
    · exact mem_filter.mpr ⟨mem_cfgF.mpr ⟨t i, (mem_filter.mp hi).2, rfl⟩,
        mem_cclause_of_copy x b i (mem_filter.mp hi).2⟩
    · intro i hi j hj h
      exact htinj hi hj (cclause_inj_kept (mem_filter.mp hi).2 (mem_filter.mp hj).2 h)
  omega

/-- **Two clauses share at most one variable.** -/
theorem cfgF_pair (ω : CSample P N) : ∀ Q ∈ cfgF ω, ∀ Q' ∈ cfgF ω, Q ≠ Q' →
    (Q.support ∩ Q'.support).card ≤ 1 := by
  classical
  intro Q hQ Q' hQ' hne
  have h := cfgF_ls ω {Q, Q'} (by
    intro R hR
    rcases mem_insert.mp hR with rfl | hR
    · exact hQ
    · rw [mem_singleton.mp hR]; exact hQ') (insert_nonempty _ _)
    (by rw [card_pair hne]; norm_num)
  rw [card_pair hne, biUnion_insert, singleton_biUnion] at h
  have hu3 := card_union_add_card_inter Q.support Q'.support
  rw [cfgF_supp3 ω Q hQ, cfgF_supp3 ω Q' hQ'] at hu3
  omega

theorem cOccSparse_ctwS {ω : CSample P N} {C T : ℕ} (h : COccSparse ω C T) (s : Signs P N) :
    COccSparse (ctwS ω s) C T := h

/-! ### One sample -/

open Classical in
/-- **`LocalDeficit` for the twists of one sample at every threshold `T`.** -/
theorem localDeficit_cfg_sharp (ω : CSample P N) {γn γd κ m C tmax T D : ℕ}
    (hocc : COccSparse ω C tmax) (hN : 4 ≤ N * 3) (hm : 1 ≤ m)
    (hκ : γn * m ≤ κ * γd * (m - 1))
    (hP : 256 * γn + (58 * C + 256) * γd ≤ 58 * γd * P)
    (hT : (256 * γn + (58 * C + 256) * γd) * T + 58 * γd * (3 * D) ≤ 58 * γd * P * T)
    (hD : (cdeleted ω).card ≤ D) {y ρ : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hq : Real.exp 1 * (N * 3 : ℕ) * (2 * ((7 + y) / 8) ^ ((2 * P) / 3) / y ^ κ) ≤
      ρ * ((tmax + 1 : ℕ) : ℝ)) :
    (((univ : Finset (Signs P N)).filter fun s =>
        ¬ LocalDeficit (cfgF (ctwS ω s)) γn γd T).card : ℝ) ≤
      (8 ^ N) ^ P * (m / ((7 + y) / 8) ^ D) * (ρ ^ (tmax + 1) / (1 - ρ)) := by
  have hsub : ((univ : Finset (Signs P N)).filter fun s =>
      ¬ LocalDeficit (cfgF (ctwS ω s)) γn γd T) ⊆ (univ : Finset (Signs P N)).filter fun s =>
      ¬ LocalDeficit (cfgF (ctwS ω s)) γn γd (tmax + 1) := by
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _, fun hL => (mem_filter.mp hs).2 ?_⟩
    have hδ : ∑ x, cdelDeg (ctwS ω s) x ≤ 3 * D := by
      rw [sum_cdelDeg, cdeleted_ctwS]; exact Nat.mul_le_mul_left _ hD
    have hδ' : 58 * γd * ∑ x, cdelDeg (ctwS ω s) x ≤ 58 * γd * (3 * D) :=
      Nat.mul_le_mul_left _ hδ
    refine localDeficit_combine (localDeficit_of_lonely_sharp (cfgF_supp3 (ctwS ω s))
      (cfgF_pair (ctwS ω s)) (cfgF_bal_del (ctwS ω s))
      (occSparse_of_cOccSparse (cOccSparse_ctwS hocc s)) hN hP (by linarith)) hL
  have hc : (((univ : Finset (Signs P N)).filter fun s =>
        ¬ LocalDeficit (cfgF (ctwS ω s)) γn γd T).card : ℝ) ≤
      (((univ : Finset (Signs P N)).filter fun s =>
        ¬ LocalDeficit (cfgF (ctwS ω s)) γn γd (tmax + 1)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hc.trans (ccard_not_localDeficit_sharp ω hm hκ (by omega) hD hy0 hy1 hρ0 hρ1 hq)

/-! ### The pair presentation -/

open Classical in
/-- **The pair presentation**: an event of the sample is as frequent as its pull-back to
`(sample, signs)` under the twist. -/
theorem card_bad_mul_signs (Q : CSample P N → Prop) :
    ((univ : Finset (CSample P N)).filter Q).card * Fintype.card (Signs P N) =
      ((univ : Finset (CSample P N × Signs P N)).filter fun p => Q (ctwS p.1 p.2)).card := by
  have h : ∀ s : Signs P N,
      ((univ : Finset (CSample P N)).filter fun ω => Q (ctwS ω s)).card =
        ((univ : Finset (CSample P N)).filter Q).card := fun s => by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ((ctwEquiv s).subtypeEquiv fun ω => Iff.rfl)
  have hR : ((univ : Finset (CSample P N × Signs P N)).filter fun p => Q (ctwS p.1 p.2)).card =
      ∑ s : Signs P N, ((univ : Finset (CSample P N)).filter fun ω => Q (ctwS ω s)).card := by
    rw [card_filter, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun s _ => (card_filter _ _).symm
  rw [hR, sum_congr rfl fun s _ => h s, sum_const, card_univ, smul_eq_mul, mul_comm]

/-! ### local deficit with high probability -/

open Classical in
/-- **local deficit for the configuration model with high probability, general form** (the statement
of
`h1_sharp_whp_of`). -/
theorem cfgH1_sharp_whp_of {γn γd κ m : ℕ} (hP : 40 ≤ P) (hm : 1 ≤ m)
    (hκ : γn * m ≤ κ * γd * (m - 1))
    (hmod : 256 * γn + (58 * ((P + 3) / 4) + 256) * γd + 1 ≤ 58 * γd * P) {y ρ : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsign : Real.exp 1 * 2 ^ 17 * ((7 + y) / 8) ^ ((2 * P) / 3) ≤ ρ * y ^ κ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    uniformProbability (fun ω : CSample P N =>
      ¬ LocalDeficit (cfgF ω) γn γd (deficitRadius P N)) ≤ ε := by
  set C := (P + 3) / 4 with hCdef
  have hC4 : P ≤ 4 * C := by omega
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 * (1 / 2 : ℝ) ^ J < ε / 6 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))).exists
  have t1 : Tendsto (fun N : ℕ => (J : ℝ) ^ 2 * 3 / ((N * 3 : ℕ) : ℝ)) atTop (nhds 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat ((J : ℝ) ^ 2 * 3 / 3)
    refine this.congr fun N => ?_
    push_cast; field_simp
  set A : ℝ := 4 * (54 * P) ^ 4 with hA
  obtain ⟨D, hD⟩ : ∃ D : ℕ, A / (D + 1) ≤ ε / 3 := by
    obtain ⟨D, hD⟩ := exists_nat_gt (3 * A / ε)
    refine ⟨D, ?_⟩
    have hA0 : 0 ≤ A := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : 3 * A < ε * D := by rw [div_lt_iff₀ hε] at hD; linarith
    nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  set K : ℝ := m / ((7 + y) / 8) ^ D / (1 - ρ) with hK
  have hK0 : 0 ≤ K := by positivity
  have t3 : Tendsto (fun N : ℕ => K * ρ ^ ((N * 3) / occurrenceConstant + 1)) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hidx : Tendsto (fun N : ℕ => (N * 3) / occurrenceConstant + 1) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ⟨b * occurrenceConstant, fun N hN => ?_⟩
      have : b ≤ N * 3 / occurrenceConstant := by
        rw [Nat.le_div_iff_mul_le (by unfold occurrenceConstant; positivity)]
        nlinarith
      omega
    simpa using (hpow.comp hidx).const_mul K
  filter_upwards [t1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6)),
    t3.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)),
    eventually_le_layT (P := P) (by omega) (58 * γd * (3 * D)), eventually_ge_atTop 3]
    with N h1 h3 hT hN3
  have hN : 0 < N := by omega
  have hTD : (256 * γn + (58 * C + 256) * γd) * deficitRadius P N + 58 * γd * (3 * D) ≤
      58 * γd * P * deficitRadius P N := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hmod
    rw [he]
    nlinarith [Nat.zero_le (e * deficitRadius P N)]
  -- the bad samples of the first coordinate
  set S := (univ.filter fun ω : CSample P N => ¬ COccSparse ω C ((N * 3) / occurrenceConstant)) ∪
    cdelBad P N D with hS
  have hgood : ∀ ω ∉ S, (((univ : Finset (Signs P N)).filter fun s =>
      ¬ LocalDeficit (cfgF (ctwS ω s)) γn γd (deficitRadius P N)).card : ℝ) ≤
      (8 ^ N) ^ P * (K * ρ ^ ((N * 3) / occurrenceConstant + 1)) := by
    intro ω hω
    simp only [hS, mem_union, mem_filter, mem_univ, true_and, not_or, not_not, cdelBad,
      not_lt] at hω
    have h := localDeficit_cfg_sharp ω (γn := γn) (γd := γd) (κ := κ) (m := m) (C := C)
      (tmax := (N * 3) / occurrenceConstant) (T := deficitRadius P N) (D := D)
      hω.1 (by omega) hm hκ
      ((Nat.le_succ _).trans hmod) hTD hω.2 hy0 hy1 hρ0 hρ1 (hq_sharp hy0 hρ0 hsign N)
    refine h.trans (le_of_eq ?_)
    rw [hK]; ring
  have hsplit := card_prod_bad_le (fun p : CSample P N × Signs P N =>
    ¬ LocalDeficit (cfgF (ctwS p.1 p.2)) γn γd (deficitRadius P N)) S hgood (by positivity)
  have hpair := card_bad_mul_signs (P := P) (N := N)
    (fun ω => ¬ LocalDeficit (cfgF ω) γn γd (deficitRadius P N))
  -- the size of the bad first coordinates
  have hS1 := card_not_cOccSparse_le_const (P := P) (N := N) hN hP hC4 J
  have hS2 := ccard_delBad_le (P := P) (N := N) (by omega) (by omega) (by omega) D
  set F := ((6 * P * N).factorial : ℝ) with hF
  have hF0 : 0 < F := by positivity
  have hS2' : ((cdelBad P N D).card : ℝ) ≤ F * (A / (D + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have hScard : (S.card : ℝ) ≤ F * (ε / 6 + ε / 6) + F * (ε / 3) := by
    have hu : (S.card : ℝ) ≤ ((univ.filter fun ω : CSample P N =>
        ¬ COccSparse ω C ((N * 3) / occurrenceConstant)).card : ℝ) + (cdelBad P N D).card := by
      exact_mod_cast card_union_le _ _
    have hb1 : ((univ.filter fun ω : CSample P N =>
        ¬ COccSparse ω C ((N * 3) / occurrenceConstant)).card : ℝ) ≤ F * (ε / 6 + ε / 6) := by
      refine hS1.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) hF0.le
    have hb2 : F * (A / (D + 1)) ≤ F * (ε / 3) := mul_le_mul_of_nonneg_left hD hF0.le
    linarith
  -- assemble
  have hcardS : (Fintype.card (Signs P N) : ℝ) = (8 ^ N) ^ P := by
    rw [card_signs]; push_cast
    rw [show (2 : ℝ) ^ (N * 3) = 8 ^ N by rw [mul_comm, pow_mul]; norm_num]
  have hcardO : (Fintype.card (CSample P N) : ℝ) = F := by rw [card_csample]
  have hE8 : (0 : ℝ) < (8 ^ N) ^ P := by positivity
  have hpair' : (((univ : Finset (CSample P N)).filter fun ω =>
      ¬ LocalDeficit (cfgF ω) γn γd (deficitRadius P N)).card : ℝ) * (8 ^ N) ^ P =
      (((univ : Finset (CSample P N × Signs P N)).filter fun p =>
        ¬ LocalDeficit (cfgF (ctwS p.1 p.2)) γn γd (deficitRadius P N)).card : ℝ) := by
    rw [← hcardS]
    norm_cast
    convert hpair
  rw [hcardS, hcardO] at hsplit
  have h3' : K * ρ ^ ((N * 3) / occurrenceConstant + 1) ≤ ε / 3 := h3.le
  refine prob_le_of_card_le _ ?_
  rw [hcardO]
  refine le_of_mul_le_mul_right ?_ hE8
  calc (((univ : Finset (CSample P N)).filter fun ω =>
        ¬ LocalDeficit (cfgF ω) γn γd (deficitRadius P N)).card : ℝ) * (8 ^ N) ^ P
      ≤ S.card * (8 ^ N) ^ P + F * ((8 ^ N) ^ P * (K * ρ ^ ((N * 3) /
        occurrenceConstant + 1))) := by
        rw [hpair']; exact hsplit
    _ ≤ (F * (ε / 6 + ε / 6) + F * (ε / 3)) * (8 ^ N) ^ P + F * ((8 ^ N) ^ P * (ε / 3)) := by
        gcongr
    _ = ε * F * (8 ^ N) ^ P := by ring

/-! ### The lower bound -/

end Regular

end Redundancy
