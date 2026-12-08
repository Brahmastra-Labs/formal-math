import Redundancy.Models.LayeredXor.ProbabilityForm

/-!
# Random 3-XOR systems: good samples

The deterministic step of the SR⁻ lower bound with the number of deleted triples as a parameter.
Used for Theorem 1.
-/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter

/-- **A good sample with at most `L` deletions**: `GoodSample` with `L` in place of `delL`. -/
def GoodSampleL (L M : ℕ) (ω : Sample (tkA * M)) : Prop :=
  1 ≤ M ∧ 12 * L + 8 ≤ tkA * M ∧ 3 * L + 1 ≤ 21 * M + 1 ∧
    L < 3 * (tkA * M) ∧ 200 * L ≤ 3 * M ∧
    NoExcessUpTo ω 9 ∧ ExpOK ω (radiusOf M) ∧ DelOK ω L ∧
    TKOK ω L (21 * M + 1) ∧ CutOK ω (3 * M) ∧
    UNOK ω L (3 * M + 1) (tkA * M * 3 / 128) ∧
    ∀ π : Equiv.Perm (Fin (tkA * M * 3)), AutKept ω π → π.support.card ≤ tkA * M * 3 / 128

/-- **The kept system of a good sample at level `L` has the system facts.** -/
theorem GoodSampleL.exists_board {L M : ℕ} {ω : Sample (tkA * M)} (hg : GoodSampleL L M ω) :
    ∃ (χ₀ : Kept ω → Bool) (D : Finset (Kept ω)), ∀ (m : ℕ) (e : Fin m ≃ Kept ω),
      SRBoardProps (reindex (keptBoard ω χ₀) e) (D.map e.symm.toEmbedding) := by
  classical
  obtain ⟨hM1, hNL, hsL, hLN, h200, hx9, hexp, hdel, htk, hcut, hun, haut⟩ := hg
  have hx : NoExcess ω := hx9.noExcess (by norm_num)
  have ht : (tkA * M * 3) / tkA = 3 * M := n_div_tkA M
  obtain ⟨χ, D, hD, hK, hU, hdeg, hE, hLS⟩ := kept_facts (t := 3 * M) hx hexp hdel htk
    (fun s hs => by unfold radiusOf; omega) (by unfold radiusOf; omega) hLN
  have hUl := kept_hasUniqueNbr_linear hx hexp hdel hun
    (fun s hs => by unfold radiusOf; omega) χ
  refine ⟨χ, D, fun m e => ?_⟩
  set T := keptBoard ω χ
  have hm : Fintype.card (Kept ω) ≤ 6 * (tkA * M) := by rw [card_kept]; omega
  have hme : m = Fintype.card (Kept ω) := by simpa using Fintype.card_congr e
  have hdeg' : ∀ p, (univ.filter fun u => p ∈ vars (reindex T e) u).card ≤ 6 := by
    intro p; rw [readers_reindex]; exact hdeg p
  have hE' : ∀ E : Finset (Fin m), E.Nonempty →
      E.card ≤ 2 * (7 * (3 * ((tkA * M * 3) / tkA) + 8)) →
      5 * E.card ≤ 3 * (E.biUnion (vars (reindex T e))).card := by
    rw [ht]
    exact expansion_reindex e (fun E hne hc => hE E hne (by unfold radiusOf at *; omega))
  have hLS' := locallySparse_reindex e hLS
  have hX' := noExcess_reindex e (kept_noExcess hx χ)
  have hX9 := noExcessUpTo_reindex e (kept_noExcessUpTo hx9 χ)
  have hcut0 : ∀ W : Finset (Fin (tkA * M * 3)), (tkA * M * 3) / tkA ≤ W.card →
      (tkA * M * 3) / tkA ≤ tkA * M * 3 - W.card →
      min W.card (tkA * M * 3 - W.card) ≤ 200 * (univ.filter fun u =>
        (vars (reindex T e) u ∩ W).Nonempty ∧ ¬ vars (reindex T e) u ⊆ W).card := by
    rw [ht]
    intro W h1 h2
    rw [card_filter_vars_reindex T e (fun V => (V ∩ W).Nonempty ∧ ¬ V ⊆ W)]
    have := kept_cut_expansion hcut hdel h200 χ W h1 h2
    convert this using 3
    ext u
    simp only [crossKept, Finset.mem_filter, Finset.mem_univ, true_and, T]
  refine ⟨oddDependency_reindex e hD, trivialKernel_reindex e hK, ?_, ?_, hdeg', hE', hLS', ?_,
    fun K hK hK28 => three_le_bdry hLS' hX' (fun E hne hc => hE' E hne (by rw [ht]; omega))
      K hK hK28, fun W X h1 h2 => ?_, hasUniqueNbr_reindex e hUl, hX9,
      noLargeAut_reindex e (kept_noLargeAut haut χ)⟩
  · rw [ht]; omega
  · rw [ht]; exact hasUniqueNbr_reindex e hU
  · omega
  · have := card_cross_le_avoiding (reindex T e) hdeg' W X
    have := hcut0 W h1 h2
    omega

/-- **No large retraction outside the light event**, with at most `L` deletions. -/
theorem card_movedSet_le_of_eventsL {L M : ℕ} {ω : Sample (tkA * M)} (hM1 : 1 ≤ M)
    (hM : 1200 * L ≤ M) (hx : NoExcessUpTo ω 9) (hexp : ExpOK ω (radiusOf M))
    (hdel : DelOK ω L) (htk : TKOK ω L (21 * M + 1)) (hcut : CutOK ω (3 * M))
    (hω : ω ∉ lightBad (tkA * M) retrG (M / 800))
    {e : Fin (tkA * M * 3) → Fin (tkA * M * 3)} (hidem : ∀ x, e (e x) = e x)
    (hF : FoldKept ω e) : (movedSet e).card ≤ tkA * M * 3 / 128 := by
  by_contra hbig
  push Not at hbig
  have hN : 0 < tkA * M := Nat.mul_pos (by unfold tkA; norm_num) (by omega)
  refine hω (mem_lightBad_of_retr (R := radiusOf M) (L := L) (s₀ := 21 * M + 1)
    (t := 3 * M) (g₀ := retrG0) (K := retrK) (m := retrK) (k₀ := M / 800)
    (s₁ := tkA * M * 3 / 128) hN (by unfold retrG0 tkA; norm_num) retrK_pos retrK_pos
    (hx.noExcess (by norm_num)) hexp hdel htk (fun s hs => by unfold radiusOf; omega) hcut
    (by unfold radiusOf; omega) (by unfold tkA; omega) ?_ hidem hF hbig)
  intro h mm y x h1 h2 h3 h4
  unfold retrG0 tkA at h1
  rw [retrK_eq] at h2 h3
  unfold tkA at h2 h3
  constructor <;> omega

/-- **The companion system property outside `kerExBad M`**, with at most `L ≤ M / 2048`
deletions. -/
theorem kerExPropsL {L M : ℕ} {ω : Sample (tkA * M)} (hx9 : NoExcessUpTo ω 9)
    (hdel : DelOK ω L) (hL : 2048 * L ≤ M) (hω : ω ∉ kerExBad M) (χ : Kept ω → Bool) {m : ℕ}
    (e : Fin m ≃ Kept ω) : SRKerExProps (reindex (keptBoard ω χ) e) := by
  refine ⟨kept_five_readers_reindex (hx9.noExcess (by norm_num)) χ e, ?_⟩
  have htk : TKOK ω (tkA * M * 3 / 2 ^ 40 + L) (18 * M) :=
    (tkOK_of_not_mem_kerExBad hω).mono (by unfold kerExL tkA; omega) le_rfl
  intro S hS O hO
  rw [n_div_tkA] at hS
  exact kept_kerEx_reindex hdel htk χ e S (by omega) O hO

/-- **Outside the light partial event the core is small**, with at most `L` deletions. -/
theorem core_lt_of_not_lightPartialBadL {ι : Type*} [Fintype ι] [DecidableEq ι] {L M : ℕ}
    {ω : Sample (tkA * M)} {T : ParityBoard (tkA * M * 3) ι} (hT : KeptLike ω T)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hM : 1000000 * L ≤ M) (hdel : DelOK ω L) (hcut : CutOK ω (3 * M))
    (hω : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) {K : ℕ} (hK : lpG + 200 ≤ K)
    {A : Finset (Fin (tkA * M * 3))} {σ : LitSubst (tkA * M * 3)}
    (hA : A.card ≤ tkA * M * 3 / 2 ^ K) (h1 : OntoRule T σ) (h2 : FoldRule T 28 A σ)
    (hsrc : 7 * (3 * (3 * M) + 8) + 1 ≤ 6 * (19 ^ 28 * A.card) + 6 * (sources σ univ).card) :
    (coreMoved σ).card < 3 * M := by
  classical
  by_contra hge
  push Not at hge
  have hP := partialFold_of_rules hT h1 h2
  have hBc := card_nearVars_le hdeg 28 A
  have hsmall := lp_small hK hA
  have hI := card_idPart σ
  have hN : tkA * M * 3 = 2 ^ 30 * M * 3 := rfl
  have eK : retrK = 1000000 * 2 ^ 30 := retrK_eq
  obtain ⟨hv, hhv⟩ : ∃ hv, hv = (heavySet (srcMap σ) retrK).card := ⟨_, rfl⟩
  have hh : hv * (1000000 * 2 ^ 30) ≤ tkA * M * 3 := by
    calc hv * (1000000 * 2 ^ 30) = (heavySet (srcMap σ) retrK).card * retrK := by rw [hhv, eK]
      _ ≤ tkA * M * 3 := card_heavySet_mul_le (srcMap σ) retrK
  have hGpos : 0 < retrK * retrK ^ retrK := Nat.mul_pos retrK_pos (pow_pos retrK_pos _)
  have haG : 19 ^ 28 * A.card ≤ 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hGpos)
  have hB : (nearVars T 28 A).card * (retrK * retrK ^ retrK) ≤
      18 * (19 ^ 28 * (A.card * (retrK * retrK ^ retrK))) := by
    calc (nearVars T 28 A).card * (retrK * retrK ^ retrK)
        ≤ 18 * (19 ^ 28 * A.card) * (retrK * retrK ^ retrK) := Nat.mul_le_mul_right _ hBc
      _ = _ := by ring
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) := ⟨_, rfl⟩
  rw [← hbb] at hsmall haG hB
  obtain ⟨ba, hba⟩ : ∃ ba, ba = 19 ^ 28 * A.card := ⟨_, rfl⟩
  rw [← hba] at haG hBc hsrc
  have hx₀ : M / 250 ≤ (lightMoved (srcMap σ) retrK).card := by
    by_cases hIt : 3 * M ≤ (fixSet (srcMap σ) \ constSet σ).card
    · have hc := hP.cut hdel hcut hIt (by omega) retrK
      rw [← hhv] at hc
      omega
    · have h3 := card_image_nonconst_le (srcMap σ) (constSet σ) retrK
      have h4 := card_le_card (sources_univ_subset σ)
      rw [← hhv] at h3
      omega
  refine hω (hP.mem_lightPartialBad (L := L) (g₀ := retrK) (K := retrK) (m := retrK)
    (k₀ := M / 250) (x₀ := M / 250) (bB := 18 * bb) retrK_pos retrK_pos hdel hB hx₀ ?_)
  intro mm y x e1 e2 e3
  rw [retrK_eq] at e1 e2
  unfold tkA at e1 e2
  constructor <;> omega

/-- **`DefectFree` outside the light partial event**, with at most `L` deletions. -/
theorem defectFree_of_not_lightPartialBadL {L M m : ℕ} {ω : Sample (tkA * M)}
    {T : ParityBoard (tkA * M * 3) (Fin m)} {D : Finset (Fin m)} (hT : KeptLike ω T)
    (hB : SRBoardProps T D) (hKx : SRKerExProps T) (hM : 1000000 * L ≤ M)
    (hdel : DelOK ω L) (hcut : CutOK ω (3 * M))
    (hω : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) {K : ℕ} (hK : lpG + 200 ≤ K) :
    DefectFree T 28 (7 * (3 * (tkA * M * 3 / tkA) + 8) + 1) (tkA * M * 3 / 2 ^ K)
      (tkA * M * 3 / tkA) := by
  intro A σ hA _ _ h1 h2 hsrc
  rw [n_div_tkA] at hsrc ⊢
  have hcore := core_lt_of_not_lightPartialBadL hT hB.2.2.2.2.1 hM hdel hcut hω hK hA h1 h2 hsrc
  have hsmall := lp_small hK hA
  have hGpos : 0 < retrK * retrK ^ retrK := Nat.mul_pos retrK_pos (pow_pos retrK_pos _)
  have haG : 19 ^ 28 * A.card ≤ 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hGpos)
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) := ⟨_, rfl⟩
  rw [← hbb] at hsmall haG
  have hmv : MovesAtMost (216 * (19 ^ 28 * A.card)) σ :=
    movesAtMost_of_core_small_board hB hKx h1 h2 (by rw [n_div_tkA]; omega) (by
      have hN : tkA * M * 3 = 2 ^ 30 * M * 3 := rfl
      omega)
  unfold MovesAtMost at hmv ⊢
  omega

/-- **Outside the bad events the sample has the SR⁻ lower bound**, with at most `L` deletions. -/
theorem GoodSampleL.srLowerBoundSample {L M : ℕ} {ω : Sample (tkA * M)} (hg : GoodSampleL L M ω)
    (hMd : 1000000 * L ≤ M) (hMp : prBs lpK ≤ M) (hker : ω ∉ kerExBad M)
    (hlight : ω ∉ lightBad (tkA * M) retrG (M / 800))
    (hlp : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) : SRLowerBoundSample M ω := by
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
    exact srMinus_lowerBound_of_defectFree lpK (by unfold lpK; omega) (hMp.trans hMn) hprops hR hc

/-- **The SR⁻ lower bound from the events.** At most `L` deletions, no excess up to nine, expansion,
cuts, unique neighbours and no large automorphism at level `L`, and the sample outside
`kerExBad`, `lightBad` and `LightPartialBad`. The kernel event at level `L` comes from
`kerExBad`. -/
theorem srLowerBoundSample_of_events {L M : ℕ} {ω : Sample (tkA * M)} (hM1 : 1 ≤ M)
    (hMd : 1000000 * L ≤ M) (hMp : prBs lpK ≤ M) (hx9 : NoExcessUpTo ω 9)
    (hexp : ExpOK ω (radiusOf M)) (hdel : DelOK ω L) (hcut : CutOK ω (3 * M))
    (hun : UNOK ω L (3 * M + 1) (tkA * M * 3 / 128))
    (haut : ∀ π : Equiv.Perm (Fin (tkA * M * 3)), AutKept ω π →
      π.support.card ≤ tkA * M * 3 / 128)
    (hker : ω ∉ kerExBad M) (hlight : ω ∉ lightBad (tkA * M) retrG (M / 800))
    (hlp : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) : SRLowerBoundSample M ω := by
  have hNM : 9 * M ≤ tkA * M := by unfold tkA; omega
  have htk : TKOK ω L (21 * M + 1) :=
    (tkOK_of_not_mem_kerExBad hker).mono (by unfold kerExL; omega) (by omega)
  exact GoodSampleL.srLowerBoundSample
    ⟨hM1, by omega, by omega, by omega, by omega, hx9, hexp, hdel, htk, hcut, hun, haut⟩
    hMd hMp hker hlight hlp

end RandomXor

end Redundancy
