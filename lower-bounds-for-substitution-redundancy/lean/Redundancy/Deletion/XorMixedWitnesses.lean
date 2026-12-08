import Redundancy.Deletion.XorSmallDomain
import Redundancy.Deletion.XorRobust

/-!
# Deleted input clauses of 3-XOR systems: mixed witnesses

The lower bounds of Theorem 5 for refutations whose witnesses are partial assignments or move
few variables outside their clause, under robust unsatisfiability of the equations avoiding a
set of variables.
-/

namespace Redundancy

namespace XorSmallDomain

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow XorRobust

variable {n : ℕ}

/-- The mixed class after releasing `qs`. -/
def RelMix (e : ℕ) (qs : List (Fin n)) (A : Pattern n) (σ : LitSubst n) : Prop :=
  (AsgW n σ ∨ OutW e A σ) ∧ ∀ q ∈ qs, FixP q σ

/-- **The product simulation for a list of variables**, keeping the mixed class. -/
theorem release_many_mix {S₀ : Pattern n → LitSubst n → Prop}
    {ok₀ : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {F : Finset (Pattern n)} {r e : ℕ} (h0 : ∀ A σ, S₀ A σ → AsgW n σ ∨ OutW e A σ) :
    ∀ (qs : List (Fin n)), qs.Nodup → (∀ q ∈ qs, (readers F q).card ≤ r) →
      ∀ {G D : Finset (Pattern n)} {L : List (Pattern n)}, DelBud S₀ ok₀ F G L D →
      Pattern.empty n ∈ G →
      ∃ (K : Finset (Pattern n)) (L' : List (Pattern n)) (D' : Finset (Pattern n)),
        DelBud (RelMix e qs) AnyOk F K L' D' ∧
        L'.length ≤ blowR r qs.length L.length ∧ Pattern.empty n ∈ K ∧
        ∀ Q ∈ D', Q ∈ D ∨ ∃ q ∈ qs, Q ∈ readers F q := by
  intro qs
  induction qs with
  | nil =>
    intro _ _ G D L h hemp
    exact ⟨G, L, D, (h.mono_witness (fun A σ hσ => ⟨h0 A σ hσ, by simp⟩)).mono_ok
      (fun _ _ _ _ _ _ => trivial), by simp [blowR], hemp, fun Q hQ => Or.inl hQ⟩
  | cons q qs ih =>
    intro hnd hr G D L h hemp
    obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨K1, L1, D1, h1, hl1, he1, hD1⟩ :=
      ih hnd' (fun q' hq' => hr q' (by simp [hq'])) h hemp
    obtain ⟨K2, L2, D2, h2, hl2, h3, hD2⟩ := release_sim_shp (S := RelMix e (q :: qs)) (p := q)
      (fun A σ hσ Q b hQ => ⟨hσ.1.elim (fun h => Or.inl (asgW_tauW h q b))
        (fun h => Or.inr (outW_tauW h hQ b)), fun q' hq' => by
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

theorem kernelClosed_mono {ι α : Type*} [Fintype ι] [DecidableEq α] {V : ι → Finset α}
    {Y : Finset α} {r r' : ℕ} (h : XorKernel.KernelClosed V Y r) (hr : r' ≤ r) :
    XorKernel.KernelClosed V Y r' := fun K hK => h K (hK.trans hr)

open SRversusPR SafeRestrictions RandomXor Cnf.Critical in
/-- **Released variables, mixed witnesses.** On a system with `PRFacts` (`n ≥ 2^545`), for a
`2⌊n/2^30⌋`-kernel-closed set `Y` with `1200 |Y| ≤ ⌊n/2^30⌋` and an odd dependency of
equations avoiding `Y`: every derivation of the empty clause whose witnesses are partial
assignments (any width) or substitutions moving at most `e ≤ n/2^197` variables outside their
line, erasing derived lines freely and system clauses meeting `Y` at any time, makes `s`
additions with `2^{⌊n/2^545⌋} ≤ 2 · blowR 24 |Y| s`. -/
theorem xorReleaseMix_lowerBound_of_facts {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e : ℕ} (he : e ≤ n / 2 ^ 197) (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y (2 * (n / tkA))) (hYc : 1200 * Y.card ≤ n / tkA)
    {D₀ : Finset (Fin m)} (hD₀ : OddDependency T D₀) (hD₀Y : ∀ u ∈ D₀, Disjoint (vars T u) Y)
    {S₀ : Pattern n → LitSubst n → Prop} (hS₀ : ∀ A σ, S₀ A σ → AsgW n σ ∨ OutW e A σ)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S₀ ok (board T) G L D)
    (hD : ∀ Q ∈ D, ∃ x ∈ Y, x ∈ Q.support) (href : Pattern.empty n ∈ G) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card L.length := by
  classical
  obtain ⟨-, -, hdeg, hG, hLS, hm, hLB, hcut⟩ := hF
  obtain ⟨K, L', D', hK, hlen, hemp, hD'⟩ := release_many_mix (r := 24) (e := e) hS₀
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
  have hrig : AvgRigidAt F' fam w b (RelMix e Y.toList) := by
    intro A σ hS hAw
    have hzero : (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ ⟨hmem, hnr⟩ => hnr ?_
      have hfix : ∀ q ∈ Y, FixP q σ := fun q hq => hS.2 q (mem_toList.mpr hq)
      rcases hS.1 with hA | hO
      · exact rigidAt_widePR Y hdeg hLB hcut (hexp i) hck (hρb i) hYc hY hD₀ hD₀Y hwt hAw hA
          hfix hmem
      · have hmv := moved_card_le_of_outW hO
        exact rigidAt_moves_release (fam i) hmem (r := w + e) (by omega) (by omega)
          (kernelClosed_mono hY (by omega)) hfix hkeep
    rw [hzero, card_empty, mul_zero]
    exact Nat.zero_le _
  have hfl := budget_lowerBound_of_avgRigidAt (F := board T) (F' := F') (q := 3) (k := 3 * t + 8)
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

end Redundancy

namespace Redundancy

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR XorNarrow

open XorRobust XorSmallDomain

open Finset Filter

variable {n : ℕ}

/-- **A mixed step**: `Γ ⊢₁ C`, or `C` is SR with respect to `Γ` with a substitution `τ` that is
a partial assignment (any domain) or moves at most `e` variables outside `vars C`. Every BC,
RAT, SPR, PR step is one (for every `e`). -/
def InferenceMix (e : ℕ) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, (IsAssignment τ ∨ (dom τ \ cvars C).card ≤ e) ∧ Witness Γ C τ

theorem inferenceMix_check {e : ℕ} {Γ : CNF n} {A : Pattern n}
    (h : InferenceMix e Γ (clauseOf A)) :
    ∃ σ, (AsgW n σ ∨ OutW e A σ) ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | ⟨τ, hd | hd, hsr⟩
  · obtain ⟨σ, hσ, hc⟩ := inferenceSROut_check (e := e) (Or.inl h)
    exact ⟨σ, Or.inr hσ, hc⟩
  · refine ⟨toLit τ, Or.inl ?_, sr_bridge (srLiteral_sr hsr)⟩
    rw [toLit_eq_ofPattern hd]
    exact asgW_ofPattern _
  · obtain ⟨σ, hσ, hc⟩ := inferenceSROut_check (e := e) (Or.inr ⟨τ, hd, hsr⟩)
    exact ⟨σ, Or.inr hσ, hc⟩

/-- **Mixed witnesses, released variables, an odd dependency avoiding them.** -/
theorem bussThapen_xorReleaseMix_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin
    m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e : ℕ} (he : e ≤ n / 2 ^ 197) (E : List (DStep n))
    (hE : DRefutationOf (InferenceMix e) (cnfOf (board T)) (cnfOf (board T)) E)
    (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y (2 * (n / tkA))) (hYc : 1200 * Y.card ≤ n / tkA)
    (hrhs : ∀ v : Vertex n, ∃ u, Disjoint (vars T u) Y ∧ u ∈ T.violated v)
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ Y, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card (addCount E) := by
  classical
  have hstart : DelBud (fun A σ => AsgW n σ ∨ OutW e A σ) AnyOk (board T)
      (pats (cnfOf (board T))) [] ∅ := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_track
    (fun _ _ h => inferenceMix_check h) E _ [] ∅ hstart hE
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
  obtain ⟨D₀, hD₀, hD₀Y⟩ := oddDependency_avoid T Y hrhs
  have hfl := xorReleaseMix_lowerBound_of_facts hn hF he Y hY hYc hD₀ hD₀Y (fun A σ h => h) h1 hD h2
  exact hfl.trans (Nat.mul_le_mul_left _ (blowR_mono_right 24 _ h3'))

/-- **The mixed cell, deleted input clauses meeting `X`.** If every set `Y` met by at most
`18 |X|` equations leaves the equations avoiding it unsatisfiable, every refutation with mixed
witnesses whose deleted input clauses meet `X`, `|X| ≤ n/2^197`, has
`2^{⌊n/2^545⌋} ≤ 2 · blowR 24 (3|X|) s`. -/
theorem bussThapen_xorMixRelease_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin
    m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e : ℕ} (he : e ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferenceMix e) (cnfOf (board T)) (cnfOf (board T)) E)
    (X : Finset (Fin n)) (hXc : X.card ≤ n / 2 ^ 197)
    (hrhs : ∀ Y : Finset (Fin n),
      (univ.filter fun u => ¬ Disjoint (vars T u) Y).card ≤ 18 * X.card →
        ∀ v : Vertex n, ∃ u, Disjoint (vars T u) Y ∧ u ∈ T.violated v)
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
  have hmeet : (univ.filter fun u => ¬ Disjoint (vars T u) Y).card ≤ 18 * X.card :=
    (card_meet_le T hdeg Y).trans (by omega)
  have h := bussThapen_xorReleaseMix_lowerBound hn hF he E hE Y hY (by omega) (hrhs Y hmeet) fun C
      hC => by
    obtain ⟨x, hx, hxC⟩ := hX C hC
    exact ⟨x, hXY hx, hxC⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ hYc))

/-- **The mixed cell, at most `d` deleted input clauses.** -/
theorem bussThapen_xorMixDel_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e : ℕ} (he : e ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferenceMix e) (cnfOf (board T)) (cnfOf (board T)) E)
    {d : ℕ} (hd : (delInput (cnfOf (board T)) E).card ≤ d) (hdn : d ≤ n / 2 ^ 197)
    (hrhs : ∀ Y : Finset (Fin n),
      (univ.filter fun u => ¬ Disjoint (vars T u) Y).card ≤ 18 * d →
        ∀ v : Vertex n, ∃ u, Disjoint (vars T u) Y ∧ u ∈ T.violated v) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (3 * d) (addCount E) := by
  classical
  have hne : ∀ C ∈ delInput (cnfOf (board T)) E, (cvars C).Nonempty := by
    intro C hC
    unfold delInput at hC
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    rw [cvars_clauseOf_support]
    obtain ⟨u, B, -, rfl⟩ := mem_board.mp hQ
    exact ⟨B.i, by rw [Blocker.toPattern_support]; simp⟩
  set X := (delInput (cnfOf (board T)) E).attach.image fun C => (hne C.1 C.2).choose with hXd
  have hXc : X.card ≤ d := card_image_le.trans (card_attach.le.trans hd)
  have h := bussThapen_xorMixRelease_lowerBound hn hF hlo he E hE X (hXc.trans hdn)
    (fun Y hY => hrhs Y (hY.trans (by omega))) fun C hC =>
    ⟨(hne C hC).choose, mem_image.mpr ⟨⟨C, hC⟩, mem_attach _ _, rfl⟩, (hne C hC).choose_spec⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ (Nat.mul_le_mul_left _ hXc)))

/-- **The mixed deletion lower bounds as a property of a sample.** -/
def XorMixSample (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω) (r : ℕ), r ≤ N * 3 / 2 ^ 197 →
    ∀ E : List (DStep (N * 3)),
      DRefutationOf (InferenceMix r) (layeredXor ω rhs e).cnf (layeredXor ω rhs e).cnf E →
      (∀ X : Finset (Fin (N * 3)), X.card ≤ N * 3 / 2 ^ 197 →
        RobustUnsat (layeredXor ω rhs e) (18 * X.card) →
        (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ X, x ∈ cvars C) →
          2 ^ b ≤ 2 * blowR 24 (3 * X.card) (addCount E)) ∧
      ∀ d : ℕ, (delInput (layeredXor ω rhs e).cnf E).card ≤ d → d ≤ N * 3 / 2 ^ 197 →
        RobustUnsat (layeredXor ω rhs e) (18 * d) →
          2 ^ b ≤ 2 * blowR 24 (3 * d) (addCount E)

theorem xorMixSample_of_good {L M : ℕ} {ω : Sample (tkA * M)}
    (hg : GoodSampleL L M ω) (hM : 2 ^ 545 ≤ M) :
    XorMixSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω := by
  classical
  intro rhs m e r hr E hE
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  have hx : NoExcess ω := hg.2.2.2.2.2.1.noExcess (by norm_num)
  rw [layeredXor_eq] at hE ⊢
  set T := reindex (keptBoard ω fun u => !rhs u) e with hT
  have hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card := by
    intro p
    have h5 := five_le_card_readers hx (fun u => !rhs u) p
    have hc : (univ.filter fun u => p ∈ vars T u).card =
        (univ.filter fun u : Kept ω => p ∈ vars (keptBoard ω fun u => !rhs u) u).card :=
      card_equiv e fun u => by simp [hT, vars, reindex]
    rw [hc]; exact h5
  have hfacts : ∀ d, RobustUnsat (xorOf T) d → ∃ Dd, PRFacts T Dd := by
    intro d hrob
    have hunsat : ∀ v : Fin (tkA * M * 3) → Bool, ∃ u, ¬ (xorOf T).Holds v u := by
      intro v
      obtain ⟨u, hu, -⟩ := hrob ∅ (by simp) v
      exact ⟨u, hu⟩
    obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
    exact ⟨D, PRFacts.of_systemProps (hg.systemProps (fun u => !rhs u) e hD)⟩
  rw [← cnfOf_board] at hE ⊢
  refine ⟨fun X hXc hrob hX => ?_, fun d hd hdn hrob => ?_⟩
  · obtain ⟨Dd, hF⟩ := hfacts _ hrob
    exact bussThapen_xorMixRelease_lowerBound (hM.trans hMn) hF hlo hr E hE X hXc (rhs_of_robust
        hrob) hX
  · obtain ⟨Dd, hF⟩ := hfacts _ hrob
    exact bussThapen_xorMixDel_lowerBound (hM.trans hMn) hF hlo hr E hE hd hdn (rhs_of_robust hrob)

open Classical in
/-- **With high probability** the layered sample has `XorMixSample` at exponent
`⌊n / 2^545⌋`. -/
theorem xorMix_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        XorMixSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω).card : ℝ) := by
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
    fun ω => XorMixSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2
      (xorMixSample_of_good (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1 hMs)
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
