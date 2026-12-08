import Redundancy.Deletion.XorSmallDomainSimulation
import Redundancy.Deletion.XorNarrowSystems

/-!
# Deleted input clauses of 3-XOR systems: witnesses of small domain

The lower bounds of Theorem 5 for refutations whose witnesses move few variables outside
their clause (every DSPR⁻ refutation is one), on parity systems and on the random 3-XOR model.
-/

namespace Redundancy

namespace XorSmallDomain

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow

variable {n : ℕ}

section Rigid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A substitution moving at most `r` variables and fixing a kernel-closed set is rigid** at
every member of width `≤ k − 2r − 3`, for every consistency family of a set `F'` containing the
clauses of every equation that avoids `Y`. Any substitution: constants, renamings, negations. -/
theorem rigidAt_moves_release {T : ParityBoard n ι} {F' : Finset (Pattern n)} {k r : ℕ}
    (H : ConsistencyFamily F' k) {A : Pattern n} (hA : H.mem A) (hw : A.width + 2 * r + 3 ≤ k)
    {σ : LitSubst n} (hσ : (moved σ).card ≤ r) {Y : Finset (Fin n)}
    (hY : XorKernel.KernelClosed (vars T) Y r) (hfix : ∀ q ∈ Y, FixP q σ)
    (hkeep : ∀ u, Disjoint (vars T u) Y → ∀ B ∈ T.group u, B.toPattern ∈ F') :
    RigidAt F' H A σ := by
  classical
  set M := moved σ with hM
  set Rd := M ∪ sources σ M with hRd
  have hRdc : Rd.card ≤ 2 * r := by
    have h1 : Rd.card ≤ M.card + (sources σ M).card := card_union_le _ _
    have h2 := card_sources_le σ M
    omega
  obtain ⟨β₁, hβ₁, hle₁, hw₁, hR₁⟩ := H.extend_to Rd hA (by omega)
  have hsrcM : ∀ i ∈ M, srcVar (σ i) ⊆ β₁.support := fun i hi =>
    (subset_biUnion_of_mem (fun i => srcVar (σ i)) hi).trans
      (subset_union_right.trans hR₁)
  have hid : ∀ i, i ∉ M → σ i = .inr (i, false) := fun i hi => eq_of_not_mem_moved hi
  have hMs : M ⊆ β₁.support := subset_union_left.trans hR₁
  -- the value of the image at a moved variable is read inside `β₁`
  have happ : ∀ β : Pattern n, β₁.Le β → ∀ i ∈ M, σ.apply (vtx β) i = σ.apply (vtx β₁) i := by
    intro β hle i hi
    simp only [LitSubst.apply]
    cases hσi : σ i with
    | inl c => rfl
    | inr q =>
      have hq : q.1 ∈ β₁.support := hsrcM i hi (by rw [hσi]; simp [srcVar])
      simp only [LitSubst.eval]
      rw [vtx_eq_of_le hle hq]
  set v₁ := vtx β₁ with hv₁
  set K := M.filter fun i => σ.apply v₁ i ≠ v₁ i with hK
  by_cases hKe : K = ∅
  · -- the image of the corner stays in the line
    have hfix₁ : ∀ i, σ.apply v₁ i = v₁ i := by
      intro i
      by_cases hi : i ∈ M
      · by_contra hne
        have : i ∈ K := mem_filter.mpr ⟨hi, hne⟩
        rw [hKe] at this
        exact absurd this (notMem_empty _)
      · simp [LitSubst.apply, hid i hi, LitSubst.eval]
    obtain ⟨hk, hp⟩ := pull_subset β₁ σ A
      (fun ib hib => by rw [hfix₁]; exact covers_vtx β₁ ib (hle₁ hib))
      (fun ib hib => by
        by_cases hi : ib.1 ∈ M
        · exact hsrcM _ hi
        · rw [hid _ hi]
          simp only [srcVar, singleton_subset_iff]
          exact (Pattern.mem_support_iff β₁ ib.1).mpr ⟨ib.2, hle₁ hib⟩)
    exact ⟨A, mem_insert_self _ _, hk, β₁, hβ₁, union_subset (fun x hx => hle₁ hx) hp⟩
  -- a nonempty disagreement set outside `Y`
  obtain ⟨i0, hi0K⟩ := nonempty_iff_ne_empty.mpr hKe
  have hi0M : i0 ∈ M := (mem_filter.mp hi0K).1
  have hi0Y : i0 ∉ Y := fun h => by
    have := hfix i0 h
    have h' : i0 ∉ moved σ := by
      simp only [moved, mem_filter, mem_univ, true_and, not_not]
      exact this
    exact h' hi0M
  have hKr : K.card ≤ r := (card_filter_le _ _).trans hσ
  have hKY : ¬ K ⊆ Y := fun h => hi0Y (h hi0K)
  obtain ⟨u, hodd, hdis⟩ := XorKernel.odd_avoid_of_closed hY hKr hKY
  have hwβ₁ : β₁.width + (vars T u).card ≤ k := by rw [card_vars]; omega
  obtain ⟨β₂, hβ₂, hle₂, -, hsub₂⟩ := H.extend_to (vars T u) hβ₁ hwβ₁
  have hkeep' := hkeep u hdis
  -- `β₂` satisfies `u`
  have hnv : u ∉ T.violated (vtx β₂) := by
    intro hv
    obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hv
    have hfixB : B.toPattern.fixed ⊆ β₂.fixed := by
      intro ib hib
      have hsup : ib.1 ∈ β₂.support := hsub₂ (mem_vars_of_blocker hB hib)
      have hcv := (Blocker.toPattern_covers_iff B (vtx β₂)).mpr hBc ib hib
      have := mem_fixed_vtx hsup
      rw [hcv] at this
      exact this
    exact H.avoids _ (hkeep' B hB) (H.down hβ₂ hfixB)
  -- on `vars u`, applying `σ` is flipping `K`
  have hagree : ∀ p ∈ vars T u, σ.apply (vtx β₂) p = flipSet (vtx β₂) K p := by
    intro p _
    by_cases hpM : p ∈ M
    · have e1 := happ β₂ hle₂ p hpM
      have e2 : vtx β₂ p = v₁ p := vtx_eq_of_le hle₂ (hMs hpM)
      simp only [flipSet]
      rw [e1, e2]
      by_cases hpK : p ∈ K
      · rw [if_pos hpK]
        have hne := (mem_filter.mp hpK).2
        revert hne
        cases σ.apply v₁ p <;> cases v₁ p <;> simp
      · rw [if_neg hpK]
        by_contra hne
        exact hpK (mem_filter.mpr ⟨hpM, hne⟩)
    · have hpK : p ∉ K := fun h => hpM (mem_filter.mp h).1
      simp [LitSubst.apply, flipSet, hid p hpM, LitSubst.eval, hpK]
  have hv : u ∈ T.violated (σ.apply (vtx β₂)) := by
    rw [violated_congr hagree, violated_flipSet]
    have hne : ¬ Even (vars T u ∩ K).card := Nat.not_even_iff_odd.mpr hodd
    tauto
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hv
  obtain ⟨hk', hp⟩ := pull_subset β₂ σ B.toPattern
    ((Blocker.toPattern_covers_iff _ _).mpr hBc) (fun ib hib => by
      by_cases hi : ib.1 ∈ M
      · exact (hsrcM _ hi).trans (PoolBound.support_mono hle₂)
      · rw [hid _ hi]
        simp only [srcVar, singleton_subset_iff]
        exact hsub₂ (mem_vars_of_blocker hB hib))
  exact ⟨B.toPattern, mem_insert_of_mem (hkeep' B hB), hk', β₂, hβ₂,
    union_subset (fun x hx => hle₂ (hle₁ hx)) hp⟩

end Rigid

theorem moved_card_le_of_outW {e : ℕ} {A : Pattern n} {σ : LitSubst n} (h : OutW e A σ) :
    (moved σ).card ≤ A.width + e := by
  have hsub : moved σ ⊆ (moved σ \ A.support) ∪ A.support := by
    intro i hi
    by_cases hA : i ∈ A.support
    · exact mem_union_right _ hA
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, hA⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := A.support_card_le_width
  unfold OutW at h
  omega

open SRversusPR SafeRestrictions RandomXor Cnf.Critical in
/-- **Released variables on a parity system, witnesses moving few variables outside their
line.** Let `T` be a parity system with `PRFacts` (`n ≥ 2^545`), `e ≤ n / 2^197`, and `Y` a set
of variables that is kernel-closed up to `n/2^197 + e`. Every derivation of the empty clause from
the system by sieve lines and substitution lines whose witnesses move at most `e` variables
outside the line (any substitutions), which erases derived lines freely and erases, at any time,
clauses of the system that contain a variable of `Y`, makes `s` additions with
`2^{⌊n/2^545⌋} ≤ 2 · blowR 24 |Y| s`. -/
theorem xorReleaseOut_lowerBound_of_facts {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e : ℕ} (he : e ≤ n / 2 ^ 197) (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y (n / 2 ^ 197 + e))
    {S₀ : Pattern n → LitSubst n → Prop} (hS₀ : ∀ A σ, S₀ A σ → OutW e A σ)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S₀ ok (board T) G L D)
    (hD : ∀ Q ∈ D, ∃ x ∈ Y, x ∈ Q.support) (href : Pattern.empty n ∈ G) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card L.length := by
  classical
  obtain ⟨-, -, hdeg, hG, hLS, hm, -, -⟩ := hF
  -- release `Y`, keeping the line of each witness
  obtain ⟨K, L', D', hK, hlen, hemp, hD'⟩ := release_many_shp (r := 24) (t := e) hS₀
    Y.toList (nodup_toList Y) (fun q _ => card_readers_system_le T hdeg q) hL href
  rw [length_toList] at hlen
  set Er := (board T).filter fun Q => ∃ x ∈ Y, x ∈ Q.support with hEr
  set F' := board T \ Er with hF'
  have e545 : 2 * 197 + 151 = 545 := by norm_num
  have hp := scaledParams2_linear (n := n) (m := m) (W := 197) le_rfl hm (by rw [e545]; exact hn)
  rw [e545] at hp
  have hwt := hp.w_le
  obtain ⟨ha, hm', hb, hK', -⟩ := hp
  obtain ⟨N, ρ, hN, hexp, -, hspread⟩ := smallSafeRestrictions2_six T hdeg hG hLS ha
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
    weaken (H i) (sdiff_subset (t := Er)) with hfam
  have hkeep : ∀ u, Disjoint (vars T u) Y → ∀ B ∈ T.group u, B.toPattern ∈ F' := by
    intro u hdis B hB
    refine mem_sdiff.mpr ⟨mem_board.mpr ⟨u, B, hB, rfl⟩, fun hBE => ?_⟩
    obtain ⟨-, y, hyY, hyB⟩ := mem_filter.mp hBE
    obtain ⟨c', hc'⟩ := (Pattern.mem_support_iff _ y).mp hyB
    exact disjoint_left.mp hdis (mem_vars_of_blocker hB hc') hyY
  have hrig : AvgRigidAt F' fam w b (RelCls e Y.toList) := by
    intro A σ hS hAw
    have hzero : (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ ⟨hmem, hnr⟩ => hnr ?_
      have hmv := moved_card_le_of_outW hS.1
      exact rigidAt_moves_release (fam i) hmem (r := w + e) (by omega) (by omega) hY
        (fun q hq => hS.2 q (mem_toList.mpr hq)) hkeep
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

open XorSmallDomain

open Finset Filter

variable {n : ℕ}

/-- **A step whose witness moves few variables outside its clause**: `Γ ⊢₁ C`, or `C` is SR
with respect to `Γ` with a substitution `τ` moving at most `e` variables outside `vars C`. -/
def InferenceSROut (e : ℕ) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, (dom τ \ cvars C).card ≤ e ∧ Witness Γ C τ

/-- **Every such step is a checked step with a witness in `OutW e`.** -/
theorem inferenceSROut_check {e : ℕ} {Γ : CNF n} {A : Pattern n}
    (h : InferenceSROut e Γ (clauseOf A)) : ∃ σ, OutW e A σ ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | ⟨τ, hd, hsr⟩
  · refine ⟨LitSubst.id n, ?_, srCheck_id_of_rup h⟩
    have : moved (LitSubst.id n) = ∅ := by
      ext x; simp [moved, LitSubst.id]
    unfold OutW
    rw [this]; simp
  · refine ⟨toLit τ, ?_, sr_bridge (srLiteral_sr hsr)⟩
    unfold OutW
    rwa [moved_toLit, ← cvars_clauseOf_support]

/-- **Refutations with witnesses moving few variables outside their clause, released
variables.** -/
theorem bussThapen_xorReleaseOut_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin
    m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e : ℕ} (he : e ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferenceSROut e) (cnfOf (board T)) (cnfOf (board T)) E)
    (Y : Finset (Fin n)) (hY : XorKernel.KernelClosed (vars T) Y (n / 2 ^ 197 + e))
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ Y, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card (addCount E) := by
  classical
  have hstart : DelBud (fun A σ => OutW e A σ) AnyOk (board T) (pats (cnfOf (board T))) [] ∅ := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_track
    (fun _ _ h => inferenceSROut_check h) E _ [] ∅ hstart hE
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
  have hfl := xorReleaseOut_lowerBound_of_facts hn hF he Y hY (fun A σ h => h) h1 hD h2
  exact hfl.trans (Nat.mul_le_mul_left _ (blowR_mono_right 24 _ h3'))

/-- **Deleted input clauses meeting a set `X`, minimum degree five.** Every refutation whose
witnesses move at most `e ≤ n/2^197` variables outside their clause (all DSPR⁻ refutations for
`e = 0`) and whose deleted input clauses meet `X`, `|X| ≤ n/2^197`, has
`2^{⌊n/2^545⌋} ≤ 2 · blowR 24 (3|X|) s`. -/
theorem bussThapen_xorOutRelease_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin
    m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e : ℕ} (he : e ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferenceSROut e) (cnfOf (board T)) (cnfOf (board T)) E)
    (X : Finset (Fin n)) (hXc : X.card ≤ n / 2 ^ 197)
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ X, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (3 * X.card) (addCount E) := by
  classical
  have hF' := hF
  obtain ⟨-, -, hdeg, hG, -, -, -, -⟩ := hF'
  have h8 := eight_mul_div_le n
  obtain ⟨Y, hXY, hY, hYc⟩ := XorKernel.exists_small_kernelClosure (vars T)
    (R := 2 * (7 * (3 * (n / tkA) + 8))) (fun u => (card_vars T u).le) hlo hdeg hG X
    (n / 2 ^ 197 + e) (by omega)
  have h := bussThapen_xorReleaseOut_lowerBound hn hF he E hE Y hY fun C hC => by
    obtain ⟨x, hx, hxC⟩ := hX C hC
    exact ⟨x, hXY hx, hxC⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ hYc))

/-- **At most `d` deleted input clauses.** -/
theorem bussThapen_xorOutDel_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e : ℕ} (he : e ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferenceSROut e) (cnfOf (board T)) (cnfOf (board T)) E) {d : ℕ}
    (hd : (delInput (cnfOf (board T)) E).card ≤ d) (hdn : d ≤ n / 2 ^ 197) :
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
  have h := bussThapen_xorOutRelease_lowerBound hn hF hlo he E hE X (hXc.trans hdn) fun C hC =>
    ⟨(hne C hC).choose, mem_image.mpr ⟨⟨C, hC⟩, mem_attach _ _, rfl⟩, (hne C hC).choose_spec⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ (Nat.mul_le_mul_left _ hXc)))

/-- **The deletion lower bounds with witnesses moving few variables outside their clause, as a
property of a sample.** -/
def XorOutDelSample (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
    (∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
      ∀ r : ℕ, r ≤ N * 3 / 2 ^ 197 → ∀ E : List (DStep (N * 3)),
        DRefutationOf (InferenceSROut r) (layeredXor ω rhs e).cnf (layeredXor ω rhs e).cnf E →
          (∀ X : Finset (Fin (N * 3)), X.card ≤ N * 3 / 2 ^ 197 →
            (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ X, x ∈ cvars C) →
              2 ^ b ≤ 2 * blowR 24 (3 * X.card) (addCount E)) ∧
          ∀ d : ℕ, (delInput (layeredXor ω rhs e).cnf E).card ≤ d → d ≤ N * 3 / 2 ^ 197 →
              2 ^ b ≤ 2 * blowR 24 (3 * d) (addCount E)

theorem xorOutDelSample_of_good {L M : ℕ} {ω : Sample (tkA * M)}
    (hg : GoodSampleL L M ω) (hM : 2 ^ 545 ≤ M) :
    XorOutDelSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω := by
  classical
  intro rhs m e hunsat r hr E hE
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  have hx : NoExcess ω := hg.2.2.2.2.2.1.noExcess (by norm_num)
  rw [layeredXor_eq] at hunsat hE ⊢
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
  have hF := PRFacts.of_systemProps (hg.systemProps (fun u => !rhs u) e hD)
  have hlo : ∀ p, 5 ≤ (univ.filter fun u =>
      p ∈ vars (reindex (keptBoard ω fun u => !rhs u) e) u).card := by
    intro p
    have h5 := five_le_card_readers hx (fun u => !rhs u) p
    have hc : (univ.filter fun u => p ∈ vars (reindex (keptBoard ω fun u => !rhs u) e) u).card =
        (univ.filter fun u : Kept ω => p ∈ vars (keptBoard ω fun u => !rhs u) u).card :=
      card_equiv e fun u => by simp [vars, reindex]
    rw [hc]; exact h5
  rw [← cnfOf_board] at hE ⊢
  exact ⟨fun X hXc hX => bussThapen_xorOutRelease_lowerBound (hM.trans hMn) hF hlo hr E hE X hXc hX,
    fun d hd hdn => bussThapen_xorOutDel_lowerBound (hM.trans hMn) hF hlo hr E hE hd hdn⟩

open Classical in
/-- **With high probability** the layered sample has `XorOutDelSample` at exponent
`⌊n / 2^545⌋`. -/
theorem xorOutDel_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        XorOutDelSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω).card : ℝ) := by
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
    fun ω => XorOutDelSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2
      (xorOutDelSample_of_good (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1 hMs)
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
