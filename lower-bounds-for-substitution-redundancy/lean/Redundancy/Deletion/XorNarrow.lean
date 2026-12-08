import Redundancy.Deletion.XorReleasedSystems
import Redundancy.Xor.KernelClosure

/-!
# Narrow witnesses on 3-XOR systems

Witnesses that are partial assignments of bounded domain, the release of a kernel-closed set of
variables, and the lower bound for DPR⁻ refutations with narrow witnesses
(`xorReleaseAsg_lowerBound_of_facts`), with high probability over the random model
(`xorReleaseAsg_whp`). Serves Theorem 5 (supporting
form with narrow witnesses).
-/

namespace Redundancy

namespace Systems

open Clausal Redundancy XorRigidity XorExpansion

open DeletionLemmas Cnf

variable {n : ℕ}

/-- The variables moved by the substitution `toLit τ` are the domain of Buss and Thapen's
substitution. -/
theorem nrMovedSet_toLit (τ : Subst n) : nrMovedSet (toLit τ) = dom τ := by
  ext x
  simp only [mem_nrMovedSet, NRMoved, dom, Finset.mem_filter, Finset.mem_univ, true_and, toLit]
  cases hτ : τ x with
  | inl c => simp
  | inr p =>
    obtain ⟨y, c⟩ := p
    cases c <;> simp

end Systems

end Redundancy

namespace Redundancy

namespace XorNarrow

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease

variable {n : ℕ}

/-- **Narrow partial assignments**: every variable is set to a constant or left alone, and at
most `r` variables are moved. -/
def AsgW (r : ℕ) (σ : LitSubst n) : Prop :=
  (∀ i, (∃ c, σ i = .inl c) ∨ σ i = .inr (i, false)) ∧ (moved σ).card ≤ r

theorem asgW_tauW {r : ℕ} {σ : LitSubst n} (h : AsgW r σ) (p : Fin n) (b : Bool) :
    AsgW r (tauW p b σ) := by
  classical
  obtain ⟨h1, h2⟩ := h
  have hval : ∀ i, tauW p b σ i = σ i ∨ tauW p b σ i = .inr (i, false) := by
    intro i
    unfold tauW
    by_cases hi : i = p
    · subst hi; right; simp
    · rw [if_neg hi]
      rcases h1 i with ⟨c, hc⟩ | hc
      · left; rw [hc]
      · left; rw [hc]; simp [hi]
  refine ⟨fun i => ?_, (card_le_card fun i hi => ?_).trans h2⟩
  · rcases hval i with h | h
    · rw [h]; exact h1 i
    · exact Or.inr h
  · simp only [moved, mem_filter, mem_univ, true_and] at hi ⊢
    rcases hval i with h | h
    · rwa [h] at hi
    · exact absurd h hi

/-- The value of a narrow assignment at a moved variable is a constant. -/
theorem const_of_moved {r : ℕ} {σ : LitSubst n} (h : AsgW r σ) {i : Fin n} (hi : i ∈ moved σ) :
    ∃ c, σ i = .inl c := by
  rcases h.1 i with h' | h'
  · exact h'
  · simp [moved, h'] at hi

/-- Flip every variable of `S`. -/
def flipSet (v : Vertex n) (S : Finset (Fin n)) : Vertex n := fun p => if p ∈ S then !(v p) else v p

section Flip

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem violated_flipSet (T : ParityBoard n ι) (v : Vertex n) (u : ι) (S : Finset (Fin n)) :
    u ∈ T.violated (flipSet v S) ↔ (u ∈ T.violated v ↔ Even (vars T u ∩ S).card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : flipSet v ∅ = v := by funext p; simp [flipSet]
    rw [this]; simp
  | @insert a S ha ih =>
    have he : flipSet v (insert a S) = flipVertex (flipSet v S) a := by
      funext p
      by_cases hp : p = a
      · subst hp; simp [flipSet, flipVertex, ha]
      · simp [flipSet, flipVertex, hp]
    rw [he]
    by_cases hau : a ∈ vars T u
    · rw [violated_flip_of_mem hau, ih, inter_insert_of_mem hau,
        card_insert_of_notMem (fun h => ha (mem_inter.mp h).2), Nat.even_add_one]
      tauto
    · rw [violated_flip_of_not_mem hau, ih, inter_insert_of_notMem hau]

end Flip

section Rigid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A narrow assignment fixing a kernel-closed set is rigid** at every member of width
`≤ k − r − 3`, for every consistency family of a set `F'` containing the clauses of every
equation that avoids `Y`. -/
theorem rigidAt_asg_release {T : ParityBoard n ι} {F' : Finset (Pattern n)} {k r : ℕ}
    (H : ConsistencyFamily F' k) {A : Pattern n} (hA : H.mem A) (hw : A.width + r + 3 ≤ k)
    {σ : LitSubst n} (hσ : AsgW r σ) {Y : Finset (Fin n)} (hY : XorKernel.KernelClosed (vars T) Y r)
    (hfix : ∀ q ∈ Y, FixP q σ)
    (hkeep : ∀ u, Disjoint (vars T u) Y → ∀ B ∈ T.group u, B.toPattern ∈ F') :
    RigidAt F' H A σ := by
  classical
  by_cases hk : σ.Kills A.fixed
  swap
  · refine ⟨A, mem_insert_self _ _, hk, A, hA, union_subset subset_rfl fun jb hjb => ?_⟩
    obtain ⟨ib, hib, hmem⟩ := mem_biUnion.mp hjb
    rcases hσ.1 ib.1 with ⟨c, hc⟩ | hc
    · rw [hc] at hmem; simp [LitSubst.litPull] at hmem
    · rw [hc] at hmem
      simp only [LitSubst.litPull, mem_singleton, Bool.xor_false] at hmem
      rw [hmem]; exact hib
  obtain ⟨⟨i0, b0⟩, hi0A, hi0σ⟩ := hk
  set M := moved σ with hM
  have hMr : M.card ≤ r := hσ.2
  obtain ⟨β₁, hβ₁, hle₁, hw₁, hM₁⟩ := H.extend_to M hA (by omega)
  set K := M.filter fun i => σ i = .inl (!(vtx β₁ i)) with hK
  have hvtx₁ : ∀ ib ∈ A.fixed, vtx β₁ ib.1 = ib.2 := fun ib hib => covers_vtx β₁ ib (hle₁ hib)
  have hi0M : i0 ∈ M := by
    simp only [hM, moved, mem_filter, mem_univ, true_and]
    rw [hi0σ]; simp
  have hi0K : i0 ∈ K := mem_filter.mpr ⟨hi0M, by rw [hi0σ, hvtx₁ _ hi0A]⟩
  have hi0Y : i0 ∉ Y := fun h => by
    have := hfix i0 h
    unfold FixP at this
    rw [hi0σ] at this
    cases this
  have hKr : K.card ≤ r := (card_filter_le _ _).trans hσ.2
  have hKY : ¬ K ⊆ Y := fun h => hi0Y (h hi0K)
  obtain ⟨u, hodd, hdis⟩ := XorKernel.odd_avoid_of_closed hY hKr hKY
  obtain ⟨β₂, hβ₂, hle₂, -, hsub₂⟩ := H.extend_to (vars T u) hβ₁ (by rw [card_vars]; omega)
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
    have h12 : p ∈ M → vtx β₂ p = vtx β₁ p := by
      intro hpM
      obtain ⟨c, hc⟩ := (Pattern.mem_support_iff β₁ p).mp (hM₁ hpM)
      rw [covers_vtx β₂ (p, c) (hle₂ hc), covers_vtx β₁ (p, c) hc]
    by_cases hpM : p ∈ M
    · obtain ⟨c, hc⟩ := const_of_moved hσ hpM
      simp only [LitSubst.apply, flipSet, hc, LitSubst.eval]
      by_cases hpK : p ∈ K
      · rw [if_pos hpK, h12 hpM]
        have := (mem_filter.mp hpK).2
        rw [hc] at this
        exact Sum.inl.inj this
      · rw [if_neg hpK, h12 hpM]
        have hne : σ p ≠ .inl (!(vtx β₁ p)) := fun h => hpK (mem_filter.mpr ⟨hpM, h⟩)
        rw [hc] at hne
        cases c <;> cases hv : vtx β₁ p <;> simp_all
    · have hid : σ p = .inr (p, false) := by
        simpa [hM, moved] using hpM
      have hpK : p ∉ K := fun h => hpM (mem_filter.mp h).1
      simp [LitSubst.apply, flipSet, hid, LitSubst.eval, hpK]
  have hv : u ∈ T.violated (σ.apply (vtx β₂)) := by
    rw [violated_congr hagree, violated_flipSet]
    have hne : ¬ Even (vars T u ∩ K).card := Nat.not_even_iff_odd.mpr hodd
    tauto
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hv
  obtain ⟨hk', hp⟩ := pull_subset β₂ σ B.toPattern
    ((Blocker.toPattern_covers_iff _ _).mpr hBc) (fun ib hib => by
      rcases hσ.1 ib.1 with ⟨c, hc⟩ | hc
      · simp [hc, srcVar]
      · simp only [hc, srcVar, singleton_subset_iff]
        exact hsub₂ (mem_vars_of_blocker hB hib))
  exact ⟨B.toPattern, mem_insert_of_mem (hkeep' B hB), hk', β₂, hβ₂,
    union_subset (fun x hx => hle₂ (hle₁ hx)) hp⟩

end Rigid

open SRversusPR SafeRestrictions RandomXor Cnf.Critical in
/-- **Released variables on a parity system, narrow partial-assignment witnesses.** Let `T` be a
parity system with `PRFacts` (`n ≥ 2^545`), `r ≤ n / 2^197`, and `Y` an `r`-kernel-closed set of
variables. Every derivation of the empty clause from the system by sieve lines and lines whose
witnesses are partial assignments moving at most `r` variables, which erases derived lines
freely and erases, at any time, clauses of the system that contain a variable of `Y`, makes `s`
additions with `2^{⌊n/2^545⌋} ≤ 2 · blowR 24 |Y| s`. -/
theorem xorReleaseAsg_lowerBound_of_facts {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {r : ℕ} (hr : r ≤ n / 2 ^ 197) (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y r)
    {S₀ : Pattern n → LitSubst n → Prop} (hS₀ : ∀ A σ, S₀ A σ → AsgW r σ)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S₀ ok (board T) G L D)
    (hD : ∀ Q ∈ D, ∃ x ∈ Y, x ∈ Q.support) (href : Pattern.empty n ∈ G) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card L.length := by
  classical
  obtain ⟨-, -, hdeg, hG, hLS, hm, -, -⟩ := hF
  -- release `Y`
  obtain ⟨K, L', D', hK, hlen, hemp, hD'⟩ := release_many_cls (r := 24) (Sc := AsgW r)
    (fun σ hσ p b => asgW_tauW hσ p b) hS₀ Y.toList (nodup_toList Y)
    (fun q _ => card_readers_system_le T hdeg q) hL href
  rw [length_toList] at hlen
  -- the kept clauses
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
  have hwk : w + r + 3 ≤ 3 * t + 8 := by
    have h1 : w ≤ t := hwt
    omega
  have hrig : AvgRigidAt F' fam w b (fun _ τ => AsgW r τ ∧ ∀ q ∈ Y.toList, FixP q τ) := by
    intro A σ hS hAw
    have hzero : (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ ⟨hmem, hnr⟩ => hnr ?_
      exact rigidAt_asg_release (fam i) hmem (by omega) hS.1 hY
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

end XorNarrow

end Redundancy

namespace Redundancy

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR XorNarrow

open Finset Filter

variable {n : ℕ}

/-- **A step with a narrow witness**: `Γ ⊢₁ C`, or `C` is PR with respect to `Γ` with a partial
assignment `τ` whose domain has at most `r` variables. DRAT⁻ steps are of this kind for `r = 1`
(up to the choice of witness), SPR steps adding a clause of width `≤ r` and PR steps with a
witness of domain `≤ r` for `r`. -/
def InferencePRDom (r : ℕ) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, IsAssignment τ ∧ (dom τ).card ≤ r ∧ Witness Γ C τ

theorem moved_toLit (τ : Subst n) : moved (toLit τ) = dom τ := by
  rw [← nrMovedSet_toLit]
  ext x
  simp [moved, mem_nrMovedSet, NRMoved]

/-- **Every narrow step is a checked step with a narrow-assignment witness.** -/
theorem inferencePRDom_check {r : ℕ} {Γ : CNF n} {A : Pattern n}
    (h : InferencePRDom r Γ (clauseOf A)) : ∃ σ, AsgW r σ ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | ⟨τ, ha, hd, hsr⟩
  · refine ⟨LitSubst.id n, ⟨fun i => Or.inr rfl, ?_⟩, srCheck_id_of_rup h⟩
    have : moved (LitSubst.id n) = ∅ := by
      ext x; simp [moved, LitSubst.id]
    rw [this]; simp
  · refine ⟨toLit τ, ⟨fun i => ?_, by rwa [moved_toLit]⟩, sr_bridge (srLiteral_sr hsr)⟩
    rcases ha i with ⟨c, hc⟩ | hc
    · exact Or.inl ⟨c, by simp [toLit, hc]⟩
    · exact Or.inr (by simp [toLit, hc])

/-- **Narrow-witness refutations with released variables on a parity system.** -/
theorem bussThapen_xorReleaseAsg_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin
    m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {r : ℕ} (hr : r ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferencePRDom r) (cnfOf (board T)) (cnfOf (board T)) E)
    (Y : Finset (Fin n)) (hY : XorKernel.KernelClosed (vars T) Y r)
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ Y, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 Y.card (addCount E) := by
  classical
  have hstart : DelBud (fun A σ => AsgW r σ) AnyOk (board T) (pats (cnfOf (board T))) [] ∅ := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_track
    (fun _ _ h => inferencePRDom_check h) E _ [] ∅ hstart hE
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
  have hfl := xorReleaseAsg_lowerBound_of_facts hn hF hr Y hY (fun A σ h => h) h1 hD h2
  exact hfl.trans (Nat.mul_le_mul_left _ (blowR_mono_right 24 _ h3'))

/-- **The narrow-witness released-variable lower bound as a property of a sample**: for every
right-hand side making the system unsatisfiable, every `r ≤ n / 2^197`, every refutation with
narrow witnesses (domain `≤ r`) and every `r`-kernel-closed set `Y` of variables (for the
equations of the system) containing a variable of each deleted input clause, the number `s` of
additions satisfies `2^b ≤ 2 · blowR 24 |Y| s`. -/
def XorReleaseAsgSample (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
    (∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
      ∀ r : ℕ, r ≤ N * 3 / 2 ^ 197 → ∀ E : List (DStep (N * 3)),
        DRefutationOf (InferencePRDom r) (layeredXor ω rhs e).cnf (layeredXor ω rhs e).cnf E →
          ∀ Y : Finset (Fin (N * 3)),
            XorKernel.KernelClosed (fun u => ({(layeredXor ω rhs e).i u, (layeredXor ω rhs e).j u,
              (layeredXor ω rhs e).k u} : Finset (Fin (N * 3)))) Y r →
            (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ Y, x ∈ cvars C) →
              2 ^ b ≤ 2 * blowR 24 Y.card (addCount E)

theorem xorReleaseAsgSample_of_good {L M : ℕ} {ω : Sample (tkA * M)}
    (hg : GoodSampleL L M ω) (hM : 2 ^ 545 ≤ M) :
    XorReleaseAsgSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω := by
  intro rhs m e hunsat r hr E hE Y hY hX
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  rw [layeredXor_eq] at hunsat hE hY hX
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
  have hF := PRFacts.of_systemProps (hg.systemProps (fun u => !rhs u) e hD)
  rw [← cnfOf_board] at hE hX
  exact bussThapen_xorReleaseAsg_lowerBound (hM.trans hMn) hF hr E hE Y hY hX

open Classical in
/-- **With high probability** the layered 3-XOR sample has `XorReleaseAsgSample` at exponent
`⌊n / 2^545⌋`, `n = 3 · 2^30 · M`. -/
theorem xorReleaseAsg_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        XorReleaseAsgSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω).card : ℝ) := by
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
    fun ω => XorReleaseAsgSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2
      (xorReleaseAsgSample_of_good (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1 hMs)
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

/-- **Few cleaned positions, with high probability**: at most `N = 2^30 M` of the `6N` positions
are deleted by the cleanup, so at least `5N` equations are kept. -/
theorem fewDeleted_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        (RandomXor.deleted (rv ω)).card ≤ tkA * M).card : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈(8 * 108 ^ 4 : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  have hLε : (8 * 108 ^ 4 : ℝ) / ε ≤ L := by rw [hL]; exact Nat.le_ceil _
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdel : 4 * 108 ^ 4 / ((L : ℝ) + 1) ≤ ε / 2 := by
    have h1 : (8 * 108 ^ 4 : ℝ) ≤ L * ε := (div_le_iff₀ hε).mp hLε
    rw [div_le_iff₀ hL1]
    nlinarith
  filter_upwards [eventually_card_whpBad L (ε := ε / 16) (by positivity)] with M hM
  obtain ⟨⟨hM1, hMd, -⟩, hc⟩ := hM
  set P : Sample (tkA * M) → Prop := fun ω => (RandomXor.deleted (rv ω)).card ≤ tkA * M with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    have hg := (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1
    obtain ⟨-, hNL, -, -, -, -, -, hdl, -⟩ := hg
    exact (mem_filter.mp hω).2 ((show (RandomXor.deleted (rv ω)).card ≤ L from hdl).trans (by
        omega))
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
