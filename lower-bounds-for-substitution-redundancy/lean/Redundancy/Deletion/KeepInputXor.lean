import Redundancy.Deletion.KeepInput
import Redundancy.Models.LayeredXor.GoodSampleMasses

/-!
# Deletion that keeps the input on random 3-XOR systems

The SR⁻ lower bound on random 3-XOR systems for refutations with deletion of derived lines, with
probability tending to one. Serves Theorem 3(a).
-/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology KeepInput

/-- **Full SR⁻ from `InertOutsideRemainder`, deterministically** (the target-independent
step). Let `T` be a system with the facts on `n ≥ prBs K` variables, `K ≥ 30`. Suppose
that every indexed family of restrictions `ρ` that is relatively expanding, of support at most
`n / prWs K` and with near sets of at most `n / 2^{K+6}` variables has `InertOutsideRemainder`.
Then every full SR⁻ refutation `L` of the system has `2^{n / prBs K} ≤ 2 |L|`. Any repair of the
normalised form only has to supply this hypothesis. -/
theorem srKeep_lowerBound_of_remainder {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hR : ∀ (N : ℕ) (ρ : Fin N → Pattern n),
      (∀ i, RelExpander T (ρ i) (2 * (7 * (3 * (n / tkA) + 8))) 7) →
      (∀ i, (ρ i).support.card ≤ n / prWs K) →
      (∀ i (A : Pattern n), A.width ≤ n / prWs K →
        (nearSet T (ρ i) A 7 (2 * (7 * (3 * (n / tkA) + 8)))).card ≤ n / 2 ^ (K + 6)) →
      InertOutsideRemainder T ρ 7 (3 * (n / tkA) + 8) (n / prWs K) (n / prBs K) (n / tkA)
        (2 * (7 * (3 * (n / tkA) + 8)))) :
    ∀ (G : Finset (Pattern n)) (L : List (Pattern n)),
      Cnf.DelKeep (fun _ _ => True) (board T) G L →
        RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  obtain ⟨hD, hK', ht3, hU, hdeg, hG, hLS, hm, hLB, hcut, -, hX9, -⟩ := hP
  obtain ⟨hp1, hp2, hp3⟩ := prParams_small K hm hn
  obtain ⟨N, ρ, hN, hexp, hsupp, hspread⟩ := smallSafeRestrictions T hdeg hG hLS
    (theta_four_le (by unfold prTs; omega)) hp1 hp2 hp3
  set t := n / tkA with htdef
  set R := 2 * (7 * (3 * t + 8)) with hRdef
  obtain ⟨hb1, hb2, hb3⟩ := divK_bounds n hK
  have hnear : ∀ i (A : Pattern n), A.width ≤ n / prWs K →
      (nearSet T (ρ i) A 7 R).card ≤ n / 2 ^ (K + 6) := by
    intro i A hA
    refine (card_nearSet_le13 (hexp i) hdeg).trans (le_trans ?_ (nearSet_smallK n K))
    refine Nat.mul_le_mul_left _ ?_
    have := hsupp i
    have : 43 * A.width ≤ 43 * (n / prWs K) := Nat.mul_le_mul_left _ hA
    omega
  have hrem : InertOutsideRemainder T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K) t R :=
    hR N ρ hexp hsupp hnear
  have hG41 : ∀ E : Finset (Fin m), E.Nonempty → E.card ≤ 41 →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card := fun E hE hc => hG E hE (by omega)
  have hiffI : ∀ (X : Finset (Fin n)) (σ : LitSubst n),
      NearInert T (2 * 7 * 3) X σ ↔ InertOutside T X σ :=
    nearInert_iff_inertOutside hLS hLB hG41 hX9 (by norm_num)
  have hwt : n / prWs K ≤ t := by omega
  have hspread' : ∀ A : Pattern n, n / prWs K < A.width →
      2 ^ (n / prBs K) * (univ.filter fun i => Compat (ρ i) A).card ≤ N := by
    intro A hA
    have h := hspread A hA
    rw [pow_succ] at h
    generalize 2 ^ (n / prBs K) = P at h ⊢
    have e : P * 2 * (univ.filter fun i => Compat (ρ i) A).card =
        2 * (P * (univ.filter fun i => Compat (ρ i) A).card) := by ring
    omega
  have hpr : ∀ i (A : Pattern n) (σ : LitSubst n), PRWidthAtMost n σ → A.width ≤ n / prWs K →
      RelMem T (ρ i) 7 (3 * t + 8) A → RelRigidConclusion T (ρ i) 7 (3 * t + 8) A σ := by
    intro i A σ hσ hA hmem
    have hsm := prMid_smallK n hK
    exact relRigidConclusion_prMinus hD hU hdeg hLB hcut hwt (hexp i)
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := hsupp i; omega)))
        hsm) hσ hA hmem
  have hk : 7 * (3 * t + 8) ≤ R := by omega
  have hkw : 3 * (n / prWs K) + 3 ≤ 3 * t + 8 := by omega
  have hRw : 2 * 7 * (n / prWs K) + 7 * (n / prWs K + 3) ≤ R := by omega
  have hiff := avgRigid_nonPR_iff_nearInert (b := n / prBs K) hexp hk hkw hRw ht3
  have hiff' : AvgRigid T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K)
      (fun A σ => Residual T t A σ ∧ ¬ PRWidthAtMost n σ) ↔
        InertOutsideRemainder T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K) t R :=
    hiff.trans (nearInertRemainder_iff hiffI)
  intro G L hL href
  have hrig := hiff'.mpr hrem
  have hck : 1 ≤ 7 * (3 * t + 8) := by omega
  have hk2 : 2 * (7 * (3 * t + 8)) ≤ R := le_rfl
  have hmv : RestrictedRigid T (3 * t + 8) (n / prWs K) (fun _ σ => MovesAtMost t σ) :=
    restrictedRigid_movesAtMost T hU (by omega) fun _ _ h _ => h
  have hlc : RestrictedRigid T (3 * t + 8) (n / prWs K) (fun _ σ => LocalCoreAtMost T t σ) :=
    restrictedRigid_localCoreAtMost T (by omega) fun _ _ h _ => h
  have hall' : AvgRigid T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K) (fun _ _ => True) := by
    refine (((((RelRigid.of_restrictedRigid hmv hk2 hck).avgRigid hexp).or
      ((RelRigid.of_restrictedRigid hlc hk2 hck).avgRigid hexp)).or
      (avgRigid_prMinus hpr)).or hrig).mono fun A σ _ _ => ?_
    by_cases h1 : MovesAtMost t σ
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : LocalCoreAtMost T t σ
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : PRWidthAtMost n σ
        · exact Or.inl (Or.inr h3)
        · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  exact srKeep_size_lowerBound_of_avgRigid hN hexp hspread' hk2 hck (by omega) hall' hL href

/-- **Full SR⁻ from the full-radius value-sensitive target, deterministically.** -/
theorem srKeep_lowerBound_of_noNormInertRuinV' {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hno : NoNormInertRuinV' T 28 (7 * (3 * (n / tkA) + 8) + 1) (n / 2 ^ K) (n / tkA)) :
    ∀ (G : Finset (Pattern n)) (L : List (Pattern n)),
      Cnf.DelKeep (fun _ _ => True) (board T) G L →
        RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  obtain ⟨hb1, hb2, hb3⟩ := divK_bounds n hK
  exact srKeep_lowerBound_of_remainder K hK hn hP fun N ρ hexp hsupp hnear =>
    inertOutsideRemainder_of_noNormInertRuinV' (s₀ := n / 2 ^ (K + 6)) (w₀ := n / prWs K)
      (by norm_num) hexp le_rfl hsupp hnear (by omega) (by omega) le_rfl hno

/-- **Full SR⁻ from cases (b1) and (b2) of the full-radius target.** -/
theorem srKeep_lowerBound_of_constV' {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hR : NoLargeRetr T (n / 128))
    (hc : ConstInertRuinFreeV' T 28 (7 * (3 * (n / tkA) + 8) + 1) (n / 2 ^ K) (n / tkA)) :
    ∀ (G : Finset (Pattern n)) (L : List (Pattern n)),
      Cnf.DelKeep (fun _ _ => True) (board T) G L →
        RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  have hP' := hP
  obtain ⟨-, hK', -, -, -, -, hLS, -, -, -, hUl, -, hA⟩ := hP'
  exact srKeep_lowerBound_of_noNormInertRuinV' K hK hn hP
    (noNormInertRuinV'_of_const (hLS.mono (by norm_num)) hK' hUl hA hR hc)

/-- **Full SR⁻ from the blanket-free statement of case (b2).** -/
theorem srKeep_lowerBound_of_defectFree {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hR : NoLargeRetr T (n / 128))
    (hc : DefectFree T 28 (7 * (3 * (n / tkA) + 8) + 1) (n / 2 ^ K) (n / tkA)) :
    ∀ (G : Finset (Pattern n)) (L : List (Pattern n)),
      Cnf.DelKeep (fun _ _ => True) (board T) G L →
        RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  have hP' := hP
  obtain ⟨hD, -, -, -, hdeg, -, hLS, -, hLB, -, -, -, -⟩ := hP'
  exact srKeep_lowerBound_of_constV' K hK hn hP hR
    (constInertRuinFreeV'_of_defectFree hD hdeg (hLS.mono (by norm_num)) hLB (by omega) hc)

/-- **The SR⁻ lower bound as a property of a sample.** Some nonempty set of kept positions reads
every
variable evenly, and for every charge vector and every indexing by `Fin m` the kept system has a
trivial kernel, `m ≤ 2 n` equations, and, if it has an odd dependency, the SR⁻ size lower bound. -/
def SRKeepLowerBoundSample (M : ℕ) (ω : Sample (tkA * M)) : Prop :=
  (∃ D : Finset (Kept ω), D.Nonempty ∧ ∀ p, Even (D.filter fun w => p ∈ rv ω w.1).card) ∧
    ∀ (χ : Kept ω → Bool) (m : ℕ) (e : Fin m ≃ Kept ω),
      TrivialKernel (reindex (keptBoard ω χ) e) ∧ m ≤ 2 * (tkA * M * 3) ∧
        ∀ D : Finset (Fin m), OddDependency (reindex (keptBoard ω χ) e) D →
          ∀ (G : Finset (Pattern (tkA * M * 3))) (L : List (Pattern (tkA * M * 3))),
            Cnf.DelKeep (fun _ _ => True) (board (reindex (keptBoard ω χ) e)) G L →
              RedundancyRefutes (board (reindex (keptBoard ω χ) e)) L →
                2 ^ (tkA * M * 3 / prBs lpK) ≤ 2 * L.length

/-- The lower bound with deletion of derived lines implies the lower bound without deletion. -/
theorem SRKeepLowerBoundSample.srLowerBoundSample {M : ℕ} {ω : Sample (tkA * M)}
    (h : SRKeepLowerBoundSample M ω) : SRLowerBoundSample M ω :=
  ⟨h.1, fun χ m e => ⟨(h.2 χ m e).1, (h.2 χ m e).2.1, fun D hD L hL href =>
    (h.2 χ m e).2.2 D hD _ L (Cnf.DelKeep.of_lineCheckedBy hL) href⟩⟩

/-- **Outside the bad events the sample has the SR⁻ lower bound**, with at most `L` deletions. -/
theorem GoodSampleL.srKeepLowerBoundSample {L M : ℕ} {ω : Sample (tkA * M)} (hg : GoodSampleL L M ω)
    (hMd : 1000000 * L ≤ M) (hMp : prBs lpK ≤ M) (hker : ω ∉ kerExBad M)
    (hlight : ω ∉ lightBad (tkA * M) retrG (M / 800))
    (hlp : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) : SRKeepLowerBoundSample M ω := by
  classical
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  obtain ⟨χ₀, D₀, hall⟩ := hg.exists_board
  obtain ⟨hM1, -, -, -, -, hx9, hexp, hdel, htk, hcut, -, -⟩ := hg
  refine ⟨?_, fun χ m e => ?_⟩
  · have h0 := hall _ (Fintype.equivFin (Kept ω)).symm
    refine ⟨_, h0.nonempty.map (f := (Fintype.equivFin (Kept ω)).symm.toEmbedding),
      fun p => ?_⟩
    rw [Finset.filter_map, Finset.card_map]
    exact h0.1.1 p
  · obtain ⟨-, hK, ht3, hU, hdeg, hG, hLS, hm, hLB, hcut', hUl, hX9, hA⟩ := hall m e
    refine ⟨hK, hm, fun D hD => ?_⟩
    have hprops : SRBoardProps (reindex (keptBoard ω χ) e) D :=
      ⟨hD, hK, ht3, hU, hdeg, hG, hLS, hm, hLB, hcut', hUl, hX9, hA⟩
    have hR := noLargeRetr_reindex e (kept_noLargeRetr (fun _ hidem he =>
      card_movedSet_le_of_eventsL hM1 (by omega) hx9 hexp hdel htk hcut hlight hidem he) χ)
    have hc := defectFree_of_not_lightPartialBadL (keptLike_reindex ω χ e) hprops
      (kerExPropsL hx9 hdel (by omega) hker χ e) hMd hdel hcut hlp (K := lpK) (le_refl _)
    exact srKeep_lowerBound_of_defectFree lpK (by unfold lpK; omega) (hMp.trans hMn) hprops hR hc

/-- **The SR⁻ lower bound from the events.** At most `L` deletions, no excess up to nine, expansion,
cuts, unique neighbours and no large automorphism at level `L`, and the sample outside
`kerExBad`, `lightBad` and `LightPartialBad`. The kernel event at level `L` comes from
`kerExBad`. -/
theorem srKeepLowerBoundSample_of_events {L M : ℕ} {ω : Sample (tkA * M)} (hM1 : 1 ≤ M)
    (hMd : 1000000 * L ≤ M) (hMp : prBs lpK ≤ M) (hx9 : NoExcessUpTo ω 9)
    (hexp : ExpOK ω (radiusOf M)) (hdel : DelOK ω L) (hcut : CutOK ω (3 * M))
    (hun : UNOK ω L (3 * M + 1) (tkA * M * 3 / 128))
    (haut : ∀ π : Equiv.Perm (Fin (tkA * M * 3)), AutKept ω π →
      π.support.card ≤ tkA * M * 3 / 128)
    (hker : ω ∉ kerExBad M) (hlight : ω ∉ lightBad (tkA * M) retrG (M / 800))
    (hlp : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) : SRKeepLowerBoundSample M ω := by
  have hNM : 9 * M ≤ tkA * M := by unfold tkA; omega
  have htk : TKOK ω L (21 * M + 1) :=
    (tkOK_of_not_mem_kerExBad hker).mono (by unfold kerExL; omega) (by omega)
  exact GoodSampleL.srKeepLowerBoundSample
    ⟨hM1, by omega, by omega, by omega, by omega, hx9, hexp, hdel, htk, hcut, hun, haut⟩
    hMd hMp hker hlight hlp

/-- **Outside `whpBad L M` the sample has the SR⁻ lower bound.** -/
theorem srKeepLowerBoundSample_of_not_mem_whpBad {L M : ℕ} (hM1 : 1 ≤ M) (hMd : 1000000 * L ≤ M)
    (hMp : prBs lpK ≤ M) {ω : Sample (tkA * M)}
      (hω : ω ∉ whpBad L M) : SRKeepLowerBoundSample M ω := by
  classical
  simp only [whpBad, Finset.mem_union, not_or] at hω
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hω
  have hdel : DelOK ω L := by
    by_contra h
    exact h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine srKeepLowerBoundSample_of_events hM1 hMd hMp (noExcessUpTo_of_not_mem h1)
    (expOK_of_not_mem h2)
    hdel ?_ ?_ ?_ h7 h8 h9
  · by_contra h
    exact h4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · by_contra h
    exact h5 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · intro π hπ
    by_contra h
    exact h6 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel, π, by omega, hπ⟩)

open Classical in
/-- **The size lower bound of full SR⁻ holds with high probability.** For every `ε > 0` and all
large `M`, at least a `1 − ε` fraction of the `(n!)^6` samples of the layered distribution on
`n = 3 · tkA · M` variables has `SRKeepLowerBoundSample M ω`. -/
theorem srKeep_lowerBound_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) => SRKeepLowerBoundSample M ω).card : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈(8 * 108 ^ 4 : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  have hLε : (8 * 108 ^ 4 : ℝ) / ε ≤ L := by rw [hL]; exact Nat.le_ceil _
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdel : 4 * 108 ^ 4 / ((L : ℝ) + 1) ≤ ε / 2 := by
    have h1 : (8 * 108 ^ 4 : ℝ) ≤ L * ε := (div_le_iff₀ hε).mp hLε
    rw [div_le_iff₀ hL1]
    nlinarith
  filter_upwards [eventually_card_whpBad L (ε := ε / 16) (by positivity)] with M hM
  obtain ⟨⟨hM1, hMd, hMp⟩, hc⟩ := hM
  have hsub : (univ.filter fun ω : Sample
    (tkA * M) => ¬ SRKeepLowerBoundSample M ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2 (srKeepLowerBoundSample_of_not_mem_whpBad hM1 hMd hMp hcon)
  have h1 : ((univ.filter fun ω : Sample (tkA * M) => ¬ SRKeepLowerBoundSample M ω).card : ℝ) ≤
      ((whpBad L M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Sample (tkA * M)))) (fun ω => SRKeepLowerBoundSample M ω)
  rw [Finset.card_univ, card_sample] at htot
  have htot' : ((univ.filter fun ω : Sample (tkA * M) => SRKeepLowerBoundSample M ω).card : ℝ) +
      ((univ.filter fun ω : Sample (tkA * M) => ¬ SRKeepLowerBoundSample M ω).card : ℝ) =
      (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
    exact_mod_cast htot
  have hF : (0 : ℝ) ≤ (((tkA * M) * 3).factorial : ℝ) ^ 6 := by positivity
  have h2 : (4 * 108 ^ 4 / ((L : ℝ) + 1) + 8 * (ε / 16)) *
      (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith) hF
  linarith

end RandomXor

end Redundancy
