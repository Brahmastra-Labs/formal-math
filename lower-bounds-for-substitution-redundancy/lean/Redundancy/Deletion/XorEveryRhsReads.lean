import Redundancy.Deletion.XorEveryRhs

/-!
# Deleted input clauses of 3-XOR systems: witnesses reading few variables

A substitution that reads at most `r ≤ n/2³⁰` variables (every variable is sent to a constant or
to a literal of one of `r` variables) is handled by the soundness argument of
`Deletion/XorEveryRhs.lean`, for every right-hand side. This covers witnesses that rename or
identify arbitrarily many variables, as long as the image lies on few variables.
-/

namespace Redundancy

namespace XorSmallDomain

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow XorRobust

variable {n : ℕ}

theorem sources_tauW_subset (p : Fin n) (b : Bool) (σ : LitSubst n) :
    sources (tauW p b σ) univ ⊆ insert p (sources σ univ) := by
  intro x hx
  obtain ⟨i, -, hx⟩ := mem_biUnion.mp hx
  unfold tauW at hx
  by_cases hip : i = p
  · rw [if_pos hip] at hx
    simp only [srcVar, mem_singleton] at hx
    exact mem_insert.mpr (Or.inl hx)
  · rw [if_neg hip] at hx
    cases hσ : σ i with
    | inl c => rw [hσ] at hx; simp [srcVar] at hx
    | inr q =>
      obtain ⟨j, f⟩ := q
      rw [hσ] at hx
      by_cases hj : j = p
      · simp [hj, srcVar] at hx
      · simp only [hj, if_false, srcVar, mem_singleton] at hx
        refine mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩)
        rw [hσ, hx]
        simp [srcVar]

theorem card_sources_tauW_le (p : Fin n) (b : Bool) (σ : LitSubst n) :
    (sources (tauW p b σ) univ).card ≤ (sources σ univ).card + 1 :=
  (card_le_card (sources_tauW_subset p b σ)).trans (card_insert_le _ _)

/-- The mixed class with a third disjunct, after releasing `qs`. -/
def RelMix3 (e r : ℕ) (qs : List (Fin n)) (A : Pattern n) (σ : LitSubst n) : Prop :=
  (AsgW n σ ∨ OutW e A σ ∨ (sources σ univ).card ≤ r + qs.length) ∧ ∀ q ∈ qs, FixP q σ

theorem release_many_mix3 {S₀ : Pattern n → LitSubst n → Prop}
    {ok₀ : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {F : Finset (Pattern n)} {r e d : ℕ}
    (h0 : ∀ A σ, S₀ A σ → AsgW n σ ∨ OutW e A σ ∨ (sources σ univ).card ≤ d) :
    ∀ (qs : List (Fin n)), qs.Nodup → (∀ q ∈ qs, (readers F q).card ≤ r) →
      ∀ {G D : Finset (Pattern n)} {L : List (Pattern n)}, DelBud S₀ ok₀ F G L D →
      Pattern.empty n ∈ G →
      ∃ (K : Finset (Pattern n)) (L' : List (Pattern n)) (D' : Finset (Pattern n)),
        DelBud (RelMix3 e d qs) AnyOk F K L' D' ∧
        L'.length ≤ blowR r qs.length L.length ∧ Pattern.empty n ∈ K ∧
        ∀ Q ∈ D', Q ∈ D ∨ ∃ q ∈ qs, Q ∈ readers F q := by
  intro qs
  induction qs with
  | nil =>
    intro _ _ G D L h hemp
    exact ⟨G, L, D, (h.mono_witness (fun A σ hσ => ⟨by simpa using h0 A σ hσ, by simp⟩)).mono_ok
      (fun _ _ _ _ _ _ => trivial), by simp [blowR], hemp, fun Q hQ => Or.inl hQ⟩
  | cons q qs ih =>
    intro hnd hr G D L h hemp
    obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨K1, L1, D1, h1, hl1, he1, hD1⟩ :=
      ih hnd' (fun q' hq' => hr q' (by simp [hq'])) h hemp
    obtain ⟨K2, L2, D2, h2, hl2, h3, hD2⟩ := release_sim_shp (S := RelMix3 e d (q :: qs)) (p := q)
      (fun A σ hσ Q b hQ => ⟨hσ.1.elim (fun h => Or.inl (asgW_tauW h q b))
        (fun h => h.elim (fun h => Or.inr (Or.inl (outW_tauW h hQ b)))
          (fun h => Or.inr (Or.inr (by
            have := card_sources_tauW_le q b σ
            simp only [List.length_cons]
            omega)))), fun q' hq' => by
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact tauW_self _ b σ
        · exact tauW_fix (hσ.2 q' hq') (fun he => hq (he ▸ hq'))⟩)
      (hr q (by simp)) h1
    have he2 : Pattern.empty n ∈ K2 :=
      (h3 _).mpr (Or.inl ⟨he1, by simp [Pattern.empty]⟩)
    refine ⟨K2, L2, D2, h2, hl2.trans ?_, he2, fun Q hQ => ?_⟩
    · simp only [List.length_cons, blowR]
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hl1 r) 2
      omega
    · rcases mem_union.mp (hD2 hQ) with h' | h'
      · rcases hD1 Q h' with h'' | ⟨q', hq', h''⟩
        · exact Or.inl h''
        · exact Or.inr ⟨q', by simp [hq'], h''⟩
      · exact Or.inr ⟨q, by simp, h'⟩

open SRversusPR SafeRestrictions RandomXor Cnf.Critical in
/-- **Released variables, three witness classes, any right-hand side.** Witnesses are partial
assignments, or move at most `e ≤ n/2^197` variables outside their line, or read at most
`d ≤ n/2^30` variables. -/
theorem xorReleaseMix3_lowerBound_of_facts_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e d : ℕ} (he : e ≤ n / 2 ^ 197) (hd : d ≤ n / tkA)
    (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y (2 * (n / tkA))) (hYc : 1200 * Y.card ≤ n / tkA)
    {S₀ : Pattern n → LitSubst n → Prop}
    (hS₀ : ∀ A σ, S₀ A σ → AsgW n σ ∨ OutW e A σ ∨ (sources σ univ).card ≤ d)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S₀ ok (board T) G L D)
    (hD : ∀ Q ∈ D, ∃ x ∈ Y, x ∈ Q.support) (href : Pattern.empty n ∈ G) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card L.length := by
  classical
  obtain ⟨-, -, hdeg, hG, hLS, hm, hLB, hcut⟩ := hF
  obtain ⟨K, L', D', hK, hlen, hemp, hD'⟩ := release_many_mix3 (r := 24) (e := e) (d := d) hS₀
    Y.toList (nodup_toList Y) (fun q _ => card_readers_system_le T hdeg q) hL href
  rw [length_toList] at hlen
  set F' := board T \ StarFree.starOf T Y with hF'
  have e545 : 2 * 197 + 151 = 545 := by norm_num
  have hp := scaledParams2_linear (n := n) (m := m) (W := 197) le_rfl hm (by rw [e545]; exact hn)
  rw [e545] at hp
  have hwt := hp.w_le
  obtain ⟨ha, hm', hb, hK', hbud⟩ := hp
  obtain ⟨N, ρ, hN, hexp, hsupp, hspread⟩ := smallSafeRestrictions2_six T hdeg hG hLS ha
    (by rwa [Fintype.card_fin]) hb (by rwa [Fintype.card_fin])
  set t := n / tkA with ht
  set w := n / 2 ^ 197 with hw
  set b := n / 2 ^ 545 with hb'
  have h8 := Systems.eight_mul_div_le n
  have hspread' : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N := by
    intro A hA
    have h := hspread A hA
    rw [pow_succ] at h
    generalize 2 ^ b = P at h ⊢
    have e : P * 2 * (univ.filter fun i => Compat (ρ i) A).card =
        2 * (P * (univ.filter fun i => Compat (ρ i) A).card) := by ring
    omega
  have hk : 2 * (7 * (3 * t + 8)) ≤ 2 * (7 * (3 * t + 8)) := le_rfl
  have hck : 1 ≤ 7 * (3 * t + 8) := by omega
  set H : Fin N → ConsistencyFamily (board T) (3 * t + 8) := fun i =>
    relFamily T (ρ i) (hexp i) hk hck with hH
  set fam : Fin N → ConsistencyFamily F' (3 * t + 8) := fun i =>
    weaken (H i) (sdiff_subset (t := StarFree.starOf T Y)) with hfam
  have hρb : ∀ i, 1200 * (19 ^ 28 * ((ρ i).support.card + 43 * w)) ≤ t := fun i =>
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := hsupp i; omega))) hbud
  have hkeep : ∀ u, Disjoint (vars T u) Y → ∀ B ∈ T.group u, B.toPattern ∈ F' := by
    intro u hdis B hB
    refine mem_sdiff.mpr ⟨mem_board.mpr ⟨u, B, hB, rfl⟩, fun hBE => ?_⟩
    unfold StarFree.starOf at hBE
    obtain ⟨-, y, hyY, hyB⟩ := mem_filter.mp hBE
    obtain ⟨c', hc'⟩ := (Pattern.mem_support_iff _ y).mp hyB
    exact disjoint_left.mp hdis (mem_vars_of_blocker hB hc') hyY
  have h2w : 2 * w ≤ t := by
    have := hρb ⟨0, hN⟩
    have e2 : 2 * w ≤ 19 ^ 28 * ((ρ ⟨0, hN⟩).support.card + 43 * w) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  have hrig : ∀ (A : Pattern n) (σ : LitSubst n), RelMix3 e d Y.toList A σ → A.width ≤ w →
      ¬ (w + (sources σ univ).card + max w 3 + 1 < 3 * t + 8) →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N := by
    intro A σ hS hAw hnf
    have hzero : (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ ⟨hmem, hnr⟩ => hnr ?_
      have hfix : ∀ q ∈ Y, FixP q σ := fun q hq => hS.2 q (mem_toList.mpr hq)
      rcases hS.1 with hA | hO | hR
      · rcases rigidAt_widePR_or_few Y hdeg hLB hcut (hexp i) hck (hρb i) hYc hY hwt hAw hA
          hfix hmem with h | h
        · exact h
        · exact absurd h hnf
      · have hmv := moved_card_le_of_outW hO
        exact rigidAt_moves_release (fam i) hmem (r := w + e) (by omega) (by omega)
          (kernelClosed_mono hY (by omega)) hfix hkeep
      · exfalso
        apply hnf
        rw [length_toList] at hR
        have hmx : max w 3 ≤ w + 3 := max_le (by omega) (by omega)
        omega
    rw [hzero, card_empty, mul_zero]
    exact Nat.zero_le _
  have hfl := budget_lowerBound_few (F := board T) (F' := F') (q := 3) (k := 3 * t + 8)
    (w := w) (b := b) (ρ := ρ) (fam := fam) (by norm_num) (board_width_le T) sdiff_subset hN
    (fun i => adaptedTo_weaken (adaptedTo_relFamily T (ρ i) (hexp i) hk hck) sdiff_subset)
    (fun i Q hQ _ => (H i).avoids Q hQ) hspread' (by
      rcases le_total w 3 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega) hrig hK (fun Q hQ hQF' => ?_) hemp
  · calc 2 ^ b ≤ 2 * L'.length := hfl
      _ ≤ 2 * blowR 24 Y.card L.length := Nat.mul_le_mul_left _ hlen
  · have hQb : Q ∈ board T := hK.erased_subset hQ
    refine (mem_sdiff.mp hQF').2 (mem_filter.mpr ⟨hQb, ?_⟩)
    rcases hD' Q hQ with h | ⟨q, hq, h⟩
    · exact hD Q h
    · obtain ⟨-, a, ha⟩ := mem_readers.mp h
      exact ⟨q, mem_toList.mp hq, Cnf.mem_support_of_fixed ha⟩

end XorSmallDomain

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR XorNarrow

open XorRobust XorSmallDomain

open Finset Filter

variable {n : ℕ}

theorem sources_toLit_subset (τ : Subst n) : sources (toLit τ) univ ⊆ readVars τ := by
  intro x hx
  obtain ⟨i, -, hx⟩ := mem_biUnion.mp hx
  unfold toLit at hx
  cases hτ : τ i with
  | inl c => rw [hτ] at hx; simp [srcVar] at hx
  | inr p =>
    rw [hτ] at hx
    simp only [srcVar, mem_singleton] at hx
    exact mem_filter.mpr ⟨mem_univ _, i, p.2, by rw [hτ, hx]⟩

theorem inferenceMix3_check {e d : ℕ} {Γ : CNF n} {A : Pattern n}
    (h : MixedReadsStep e d Γ (clauseOf A)) :
    ∃ σ, (AsgW n σ ∨ OutW e A σ ∨ (sources σ univ).card ≤ d) ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | ⟨τ, hd | hd | hd, hsr⟩
  · obtain ⟨σ, hσ, hc⟩ := inferenceMix_check (e := e) (Or.inl h)
    exact ⟨σ, hσ.elim Or.inl (fun h => Or.inr (Or.inl h)), hc⟩
  · obtain ⟨σ, hσ, hc⟩ := inferenceMix_check (e := e) (Or.inr ⟨τ, Or.inl hd, hsr⟩)
    exact ⟨σ, hσ.elim Or.inl (fun h => Or.inr (Or.inl h)), hc⟩
  · obtain ⟨σ, hσ, hc⟩ := inferenceMix_check (e := e) (Or.inr ⟨τ, Or.inr hd, hsr⟩)
    exact ⟨σ, hσ.elim Or.inl (fun h => Or.inr (Or.inl h)), hc⟩
  · exact ⟨toLit τ, Or.inr (Or.inr ((card_le_card (sources_toLit_subset τ)).trans hd)),
      sr_bridge (srLiteral_sr hsr)⟩

theorem bussThapen_xorReleaseMix3_lowerBound_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e d : ℕ} (he : e ≤ n / 2 ^ 197) (hd : d ≤ n / tkA)
    (E : List (DStep n))
    (hE : DRefutationOf (MixedReadsStep e d) (cnfOf (board T)) (cnfOf (board T)) E)
    (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y (2 * (n / tkA))) (hYc : 1200 * Y.card ≤ n / tkA)
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ Y, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card (addCount E) := by
  classical
  have hstart : DelBud (fun A σ => AsgW n σ ∨ OutW e A σ ∨ (sources σ univ).card ≤ d) AnyOk
      (board T) (pats (cnfOf (board T))) [] ∅ := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_track
    (fun _ _ h => inferenceMix3_check h) E _ [] ∅ hstart hE
  have h3' : L'.length ≤ addCount E := by simpa using h3
  have hD : ∀ Q ∈ D', ∃ x ∈ Y, x ∈ Q.support := by
    intro Q hQ
    have hQ' : Q ∈ inputDeleted (board T) E := by simpa using h4 hQ
    unfold inputDeleted at hQ'
    obtain ⟨hQb, hdel⟩ := mem_filter.mp hQ'
    have hC : clauseOf Q ∈ delInput (cnfOf (board T)) E := by
      unfold delInput
      exact mem_filter.mpr ⟨mem_image.mpr ⟨Q, hQb, rfl⟩, hdel⟩
    obtain ⟨x, hx, hxC⟩ := hX _ hC
    rw [cvars_clauseOf_support] at hxC
    exact ⟨x, hx, hxC⟩
  have hfl := xorReleaseMix3_lowerBound_of_facts_all hn hF he hd Y hY hYc (fun A σ h => h) h1 hD h2
  exact hfl.trans (Nat.mul_le_mul_left _ (blowR_mono_right 24 _ h3'))

theorem bussThapen_xorMix3Release_lowerBound_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e d : ℕ} (he : e ≤ n / 2 ^ 197)
    (hd : d ≤ n / tkA) (E : List (DStep n))
    (hE : DRefutationOf (MixedReadsStep e d) (cnfOf (board T)) (cnfOf (board T)) E)
    (X : Finset (Fin n)) (hXc : X.card ≤ n / 2 ^ 197)
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ X, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (3 * X.card) (addCount E) := by
  classical
  have hF' := hF
  obtain ⟨-, -, hdeg, hG, -, -, -, -⟩ := hF'
  have h8 := eight_mul_div_le n
  have h36 := div197_small n
  obtain ⟨Y, hXY, hY, hYc⟩ := XorKernel.exists_small_kernelClosure (vars T)
    (R := 2 * (7 * (3 * (n / tkA) + 8))) (fun u => (card_vars T u).le) hlo hdeg hG X
    (2 * (n / tkA)) (by omega)
  have h := bussThapen_xorReleaseMix3_lowerBound_all hn hF he hd E hE Y hY (by omega)
    fun C hC => by
      obtain ⟨x, hx, hxC⟩ := hX C hC
      exact ⟨x, hXY hx, hxC⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ hYc))

theorem bussThapen_xorMix3Del_lowerBound_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e d : ℕ} (he : e ≤ n / 2 ^ 197)
    (hd : d ≤ n / tkA) (E : List (DStep n))
    (hE : DRefutationOf (MixedReadsStep e d) (cnfOf (board T)) (cnfOf (board T)) E)
    {c : ℕ} (hc : (delInput (cnfOf (board T)) E).card ≤ c) (hcn : c ≤ n / 2 ^ 197) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (3 * c) (addCount E) := by
  classical
  have hne : ∀ C ∈ delInput (cnfOf (board T)) E, (cvars C).Nonempty := by
    intro C hC
    unfold delInput at hC
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    rw [cvars_clauseOf_support]
    obtain ⟨u, B, -, rfl⟩ := mem_board.mp hQ
    exact ⟨B.i, by rw [Blocker.toPattern_support]; simp⟩
  set X := (delInput (cnfOf (board T)) E).attach.image fun C => (hne C.1 C.2).choose with hXd
  have hXc : X.card ≤ c := card_image_le.trans (card_attach.le.trans hc)
  have h := bussThapen_xorMix3Release_lowerBound_all hn hF hlo he hd E hE X (hXc.trans hcn)
    fun C hC =>
    ⟨(hne C hC).choose, mem_image.mpr ⟨⟨C, hC⟩, mem_attach _ _, rfl⟩, (hne C hC).choose_spec⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ (Nat.mul_le_mul_left _ hXc)))

def XorMix3SampleAll (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat →
    ∀ (r d : ℕ), r ≤ N * 3 / 2 ^ 197 → d ≤ N * 3 / tkA →
    ∀ E : List (DStep (N * 3)),
      DRefutationOf (MixedReadsStep r d) (layeredXor ω rhs e).cnf (layeredXor ω rhs e).cnf E →
      (∀ X : Finset (Fin (N * 3)), X.card ≤ N * 3 / 2 ^ 197 →
        (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ X, x ∈ cvars C) →
          2 ^ b ≤ 2 * blowR 24 (3 * X.card) (addCount E)) ∧
      ∀ c : ℕ, (delInput (layeredXor ω rhs e).cnf E).card ≤ c → c ≤ N * 3 / 2 ^ 197 →
          2 ^ b ≤ 2 * blowR 24 (3 * c) (addCount E)

theorem xorMix3SampleAll_of_good {L M : ℕ} {ω : Sample (tkA * M)}
    (hg : GoodSampleL L M ω) (hM : 2 ^ 545 ≤ M) :
    XorMix3SampleAll (tkA * M) (tkA * M * 3 / 2 ^ 545) ω := by
  classical
  intro rhs m e hu r d hr hd E hE
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  have hx : NoExcess ω := hg.2.2.2.2.2.1.noExcess (by norm_num)
  rw [layeredXor_eq] at hE hu ⊢
  set T := reindex (keptBoard ω fun u => !rhs u) e with hT
  have hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card := by
    intro p
    have h5 := five_le_card_readers hx (fun u => !rhs u) p
    have hc : (univ.filter fun u => p ∈ vars T u).card =
        (univ.filter fun u : Kept ω => p ∈ vars (keptBoard ω fun u => !rhs u) u).card :=
      card_equiv e fun u => by simp [hT, vars, reindex]
    rw [hc]; exact h5
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hu
  have hF := PRFacts.of_systemProps (hg.systemProps (fun u => !rhs u) e hD)
  rw [← cnfOf_board] at hE ⊢
  refine ⟨fun X hXc hX => ?_, fun c hc hcn => ?_⟩
  · exact bussThapen_xorMix3Release_lowerBound_all (hM.trans hMn) hF hlo hr hd E hE X hXc hX
  · exact bussThapen_xorMix3Del_lowerBound_all (hM.trans hMn) hF hlo hr hd E hE hc hcn

open Classical in
theorem xorMix3All_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        XorMix3SampleAll (tkA * M) (tkA * M * 3 / 2 ^ 545) ω).card : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈(8 * 108 ^ 4 : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  have hLε : (8 * 108 ^ 4 : ℝ) / ε ≤ L := by rw [hL]; exact Nat.le_ceil _
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdel : 4 * 108 ^ 4 / ((L : ℝ) + 1) ≤ ε / 2 := by
    have h1 : (8 * 108 ^ 4 : ℝ) ≤ L * ε := (div_le_iff₀ hε).mp hLε
    rw [div_le_iff₀ hL1]
    nlinarith
  filter_upwards [eventually_card_whpBad L (ε := ε / 16) (by positivity),
    eventually_ge_atTop (2 ^ 545)] with M hM hMs
  obtain ⟨⟨hM1, hMd, -⟩, hc⟩ := hM
  set P : Sample (tkA * M) → Prop :=
    fun ω => XorMix3SampleAll (tkA * M) (tkA * M * 3 / 2 ^ 545) ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2
      (xorMix3SampleAll_of_good (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1 hMs)
  have h1 : ((univ.filter fun ω : Sample (tkA * M) => ¬ P ω).card : ℝ) ≤
      ((whpBad L M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Sample (tkA * M)))) P
  rw [Finset.card_univ, card_sample] at htot
  have htot' : ((univ.filter fun ω : Sample (tkA * M) => P ω).card : ℝ) +
      ((univ.filter fun ω : Sample (tkA * M) => ¬ P ω).card : ℝ) =
      (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
    exact_mod_cast htot
  have hF : (0 : ℝ) ≤ (((tkA * M) * 3).factorial : ℝ) ^ 6 := by positivity
  have h2 : (4 * 108 ^ 4 / ((L : ℝ) + 1) + 8 * (ε / 16)) *
      (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith) hF
  linarith

end Systems

end Redundancy
