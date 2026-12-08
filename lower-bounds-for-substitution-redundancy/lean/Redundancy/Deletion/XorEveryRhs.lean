import Redundancy.Deletion.XorMixedWitnesses

/-!
# Deleted input clauses of 3-XOR systems: mixed witnesses for every right-hand side

`Deletion/XorMixedWitnesses.lean` proves the mixed-witness bound (partial assignments, or
witnesses moving few variables outside their clause) under an odd dependency avoiding the
released variables, which holds for a random right-hand side. The only use of it is the case of a
partial-assignment witness that leaves at most `2t` variables unassigned
(`XorRobust.rigidAt_widePR`, second case).

Here that case is handled without any assumption on the right-hand side. A witness `σ` that reads
few variables (`sources σ univ` small) is never a problem: extend the line `A` to a member `β`
fixing every variable `σ` reads; the current clause set `G` is unsatisfiable (the derivation is
sound and ends with the empty clause), so the image `σ(vtx β)` falls under some current line `Q`;
the check of the step against `Q` gives a unit refutation of a face inside `β`, contradicting the
invariant. The obstruction is a current line, not a clause of `F ∖ star(Y)`, so the right-hand
side plays no role.
-/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity
open RandomXor Finset Filter DeletionLemmas Sparse

variable {n : ℕ}

theorem patternHoles_erase_superset (G : Finset (Pattern n)) (P : Pattern n) :
    patternHoles G ⊆ patternHoles (G.erase P) := by
  intro v hv
  rw [mem_patternHoles] at hv ⊢
  exact fun Q hQ => hv Q (mem_of_mem_erase hQ)

theorem patternHoles_empty_of_mem_empty {G : Finset (Pattern n)} (h : Pattern.empty n ∈ G) :
    ¬ (patternHoles G).Nonempty := by
  rintro ⟨v, hv⟩
  rw [mem_patternHoles] at hv
  exact hv _ h (fun ib hib => by simp [Pattern.empty] at hib)

/-- **The invariant, with few-source witnesses handled by soundness.** As
`DelBud.not_mem_of_rigidAt_resid`, but a witness need only be rigid for `F'` *or* read few
variables. The conclusion: the current family has a hole, or none of its faces is a member. -/
theorem DelBud.holes_or_not_mem {F F' : Finset (Pattern n)} {q k w : ℕ} {ρ : Pattern n}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    (H : ConsistencyFamily F' k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hsat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P)
    (hout : ∀ Q ∈ F, Q ∉ F' → ¬ H.mem Q)
    (hk2 : w + 2 * max w q + 1 < k) {S : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → H.mem A →
      RigidAt F' H A σ ∨ w + (sources σ univ).card + max w q + 1 < k)
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (hLw : ∀ A ∈ L, Compat ρ A → A.width ≤ w) :
    (patternHoles G).Nonempty ∨ ∀ P ∈ G, ¬ H.mem P := by
  induction hL with
  | start =>
    refine Or.inr fun P hP => ?_
    by_cases h : P ∈ F'
    · exact H.avoids P h
    · exact hout P hP h
  | @sieve G L D A _ hstep ih =>
    rcases ih hD fun B hB => hLw B (List.mem_cons_of_mem _ hB) with hh | ih'
    · left
      rw [hstep.patternHoles_insert]
      exact hh
    refine Or.inr ?_
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hA
      have hAw := hLw P List.mem_cons_self (hclash P hA)
      rcases hstep with ⟨Q, hQ, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
      · exact ih' Q hQ (H.down hA hle)
      · obtain ⟨β, hβ, hle, -, hi⟩ := H.exists_fixing hA (by omega) i
        obtain ⟨c, hc'⟩ := (Pattern.mem_support_iff β i).mp hi
        have hcov : ∀ v, β.Covers v → P.Covers v ∧ v i = c := fun v hv =>
          ⟨Pattern.covers_of_le hle v hv, hv _ hc'⟩
        cases c
        · exact ih' P0 hP0 (H.down hβ (le_of_covers fun v hv => h0 v (hcov v hv)))
        · exact ih' P1 hP1 (H.down hβ (le_of_covers fun v hv => h1 v (hcov v hv)))
    · exact ih' P hP
  | @subst G L D A σ hσ h' hcheck _ ih =>
    have hLw' : ∀ B ∈ L, Compat ρ B → B.width ≤ w := fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    rcases ih hD hLw' with hh | ih'
    · exact Or.inl ((hcheck.nonempty_iff).mpr hh)
    have hbase := h'.base_subset
    have hsubG := h'.subset
    have hGw : ∀ B ∈ G, Compat ρ B → B.width ≤ max w q := by
      intro B hB hc
      rcases mem_union.mp (hsubG hB) with h | h
      · exact (hFw B h).trans (le_max_right _ _)
      · exact (hLw' B (List.mem_toFinset.mp h) hc).trans (le_max_left _ _)
    have hMk : max w q ≤ k := by omega
    by_cases hhG : (patternHoles G).Nonempty
    · exact Or.inl ((hcheck.nonempty_iff).mpr hhG)
    refine Or.inr ?_
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hmem
      have hA : P.width ≤ w := hLw P List.mem_cons_self (hclash P hmem)
      rcases hrig P σ hσ hA hmem with hR | hfew
      · obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hR
        have hQG : Q ∈ insert P G := by
          rcases mem_insert.mp hQ with rfl | hQF
          · exact mem_insert_self _ _
          · rcases mem_union.mp (hbase (hF' hQF)) with h | h
            · exact mem_insert_of_mem h
            · exact absurd hQF (hD Q h)
        have hQw : Q.width ≤ max w q := by
          rcases mem_insert.mp hQ with rfl | hQ
          · exact hA.trans (le_max_left _ _)
          · exact (hFw Q (hF' hQ)).trans (le_max_right _ _)
        have hsk : (P.fixed ∪ σ.pull Q.fixed).card + max w q + 1 < k := by
          have h1 := card_union_le P.fixed (σ.pull Q.fixed)
          have h2 := card_pull_le σ Q.fixed
          have h3 : P.fixed.card ≤ w := hA
          have h4 : Q.fixed.card ≤ max w q := hQw
          omega
        rcases hcheck Q hQG with hk' | hup
        · exact hkill hk'
        · exact upContra hq H hclash hsat (fun B hB => ih' B hB) (le_max_right _ _) hMk hGw hβ
            hsub hsk hup
      · -- few sources: the obstruction is a current line, found by soundness
        obtain ⟨β, hβ, hle, hβw, hXβ⟩ := H.extend_to (sources σ univ) hmem (by omega)
        have hv : σ.apply (vtx β) ∉ patternHoles G := fun hv => hhG ⟨_, hv⟩
        rw [mem_patternHoles] at hv
        push Not at hv
        obtain ⟨Q, hQ, hcov⟩ := hv
        have hsrc : ∀ ib ∈ Q.fixed, srcVar (σ ib.1) ⊆ β.support := fun ib _ =>
          (subset_biUnion_of_mem (fun i => srcVar (σ i)) (mem_univ ib.1)).trans hXβ
        obtain ⟨hkill, hpull⟩ := pull_subset β σ Q hcov hsrc
        have hsub : P.fixed ∪ σ.pull Q.fixed ⊆ β.fixed := union_subset (fun _ h => hle h) hpull
        have hsk : (P.fixed ∪ σ.pull Q.fixed).card + max w q + 1 < k := by
          have h1 := card_le_card hsub
          have h2 : β.fixed.card = β.width := rfl
          omega
        rcases hcheck Q (mem_insert_of_mem hQ) with hk' | hup
        · exact hkill hk'
        · exact upContra hq H hclash hsat (fun B hB => ih' B hB) (le_max_right _ _) hMk hGw hβ
            hsub hsk hup
    · exact ih' P hP
  | @delDerived G L D P _ _ ih =>
    rcases ih hD hLw with hh | ih'
    · exact Or.inl (hh.mono (patternHoles_erase_superset G P))
    · exact Or.inr fun Q hQ => ih' Q (mem_of_mem_erase hQ)
  | @delInit G L D P _ _ ih =>
    rcases ih (fun Q hQ => hD Q (mem_insert_of_mem hQ)) hLw with hh | ih'
    · exact Or.inl (hh.mono (patternHoles_erase_superset G P))
    · exact Or.inr fun Q hQ => ih' Q (mem_of_mem_erase hQ)

open Classical in
/-- **The counting, with few-source witnesses exempt from rigidity.** As
`budget_tradeoff_core`; averaged rigidity is required only of witnesses reading many variables. -/
theorem budget_tradeoff_core_few {ι : Type} [Fintype ι] {F F' : Finset (Pattern n)}
    {q k w b N : ℕ} (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    {ρ : ι → Pattern n} {fam : ι → ConsistencyFamily F' k}
    (had : ∀ i, AdaptedTo F' (ρ i) (fam i))
    (hout : ∀ i, ∀ Q ∈ F, Q ∉ F' → ¬ (fam i).mem Q)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w →
      ¬ (w + (sources σ univ).card + max w q + 1 < k) →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (href : Pattern.empty n ∈ G) :
    2 ^ b * Fintype.card ι ≤ 2 * L.length * N := by
  classical
  obtain ⟨W, hWc, hWS, hLW⟩ := hL.exists_witnesses
  by_contra hlt
  push Not at hlt
  set Few : LitSubst n → Prop := fun σ => w + (sources σ univ).card + max w q + 1 < k with hFew
  set Wide := L.toFinset.filter fun A => w < A.width with hWide
  set Nar := W.filter fun p => p.1.width ≤ w with hNar
  set Bad1 := Wide.biUnion fun A => (univ : Finset ι).filter fun i => Compat (ρ i) A
  set Bad2 := Nar.biUnion fun p => (univ : Finset ι).filter fun i =>
    (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)
  have hWidec : Wide.card ≤ L.length := (card_filter_le _ _).trans (List.toFinset_card_le L)
  have hNarc : Nar.card ≤ L.length := (card_filter_le _ _).trans hWc
  have h1 : 2 ^ b * Bad1.card ≤ Wide.card * N := by
    calc 2 ^ b * Bad1.card ≤ 2 ^ b * ∑ A ∈ Wide,
          ((univ : Finset ι).filter fun i => Compat (ρ i) A).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ A ∈ Wide, 2 ^ b * ((univ : Finset ι).filter fun i => Compat (ρ i) A).card := by
          rw [mul_sum]
      _ ≤ ∑ _A ∈ Wide, N := sum_le_sum fun A hA => hspread A (mem_filter.mp hA).2
      _ = Wide.card * N := by rw [sum_const, smul_eq_mul]
  have h2 : 2 ^ b * Bad2.card ≤ Nar.card * N := by
    calc 2 ^ b * Bad2.card ≤ 2 ^ b * ∑ p ∈ Nar, ((univ : Finset ι).filter fun i =>
          (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Nar, 2 ^ b * ((univ : Finset ι).filter fun i =>
          (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)).card := by
          rw [mul_sum]
      _ ≤ ∑ _p ∈ Nar, N := sum_le_sum fun p hp => by
          obtain ⟨hpW, hpw⟩ := mem_filter.mp hp
          by_cases hf : Few p.2
          · have he : ((univ : Finset ι).filter fun i =>
                (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)) = ∅ :=
              filter_eq_empty_iff.mpr fun i _ h => h.2 (Or.inr hf)
            rw [he, card_empty, mul_zero]
            exact Nat.zero_le _
          · refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_))
              (hrig p.1 p.2 (hWS p hpW) hpw hf)
            obtain ⟨-, hm, hn⟩ := mem_filter.mp hi
            exact mem_filter.mpr ⟨mem_univ _, hm, fun h => hn (Or.inl h)⟩
      _ = Nar.card * N := by rw [sum_const, smul_eq_mul]
  have hlt2 : (Bad1 ∪ Bad2).card < Fintype.card ι := by
    by_contra hge
    push Not at hge
    have hu := card_union_le Bad1 Bad2
    have : 2 ^ b * Fintype.card ι ≤ 2 * L.length * N := by
      calc 2 ^ b * Fintype.card ι ≤ 2 ^ b * (Bad1 ∪ Bad2).card := Nat.mul_le_mul_left _ hge
        _ ≤ 2 ^ b * (Bad1.card + Bad2.card) := Nat.mul_le_mul_left _ hu
        _ = 2 ^ b * Bad1.card + 2 ^ b * Bad2.card := by ring
        _ ≤ Wide.card * N + Nar.card * N := Nat.add_le_add h1 h2
        _ = (Wide.card + Nar.card) * N := by ring
        _ ≤ (2 * L.length) * N := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨i, hiBad⟩ : ∃ i, i ∉ Bad1 ∪ Bad2 := by
    by_contra hno
    push Not at hno
    have : Fintype.card ι ≤ (Bad1 ∪ Bad2).card := by
      rw [← card_univ]
      exact card_le_card fun i _ => hno i
    omega
  have hLw : ∀ A ∈ L, Compat (ρ i) A → A.width ≤ w := by
    intro A hA hc
    by_contra hw
    push Not at hw
    exact hiBad (mem_union_left _ (mem_biUnion.mpr ⟨A, mem_filter.mpr
      ⟨List.mem_toFinset.mpr hA, hw⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩))
  have hr : ∀ (A : Pattern n) (σ : LitSubst n), (A, σ) ∈ W → A.width ≤ w → (fam i).mem A →
      RigidAt F' (fam i) A σ ∨ Few σ := by
    intro A σ hp hA hmem
    by_contra hno
    exact hiBad (mem_union_right _ (mem_biUnion.mpr ⟨(A, σ), mem_filter.mpr ⟨hp, hA⟩,
      mem_filter.mpr ⟨mem_univ _, hmem, hno⟩⟩))
  rcases DelBud.holes_or_not_mem hq hFw hF' (fam i) (had i).clash (had i).sat (hout i)
    hk2 hr hLW hD hLw with hh | hno
  · exact patternHoles_empty_of_mem_empty href hh
  · exact hno _ href (fam i).empty_mem

open Classical in
/-- **The residual-family lower bound, few-source witnesses exempt.** -/
theorem budget_lowerBound_few {F F' : Finset (Pattern n)} {q k w b N : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    {ρ : Fin N → Pattern n} {fam : Fin N → ConsistencyFamily F' k} (hN : 0 < N)
    (had : ∀ i, AdaptedTo F' (ρ i) (fam i))
    (hout : ∀ i, ∀ Q ∈ F, Q ∉ F' → ¬ (fam i).mem Q)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w →
      ¬ (w + (sources σ univ).card + max w q + 1 < k) →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (href : Pattern.empty n ∈ G) : 2 ^ b ≤ 2 * L.length := by
  have h := budget_tradeoff_core_few hq hFw hF' had hout hspread hk2
    (fun A σ hS hA hf => by convert hrig A σ hS hA hf using 3) hL hD href
  rw [Fintype.card_fin] at h
  exact Nat.le_of_mul_le_mul_right h hN

end Cnf

end Redundancy

namespace Redundancy

namespace XorRobust

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow Cnf.Critical

variable {n : ℕ}

/-- **`rigidAt_widePR` without an odd dependency.** Every partial-assignment witness fixing `Y`
of a line of width `≤ w` in the expansion family is rigid relative to `F ∖ star(Y)`, or reads at
most `2t` variables (and then `w + |sources σ| + max w 3 + 1 < 3t + 8`). No condition on the
right-hand side. -/
theorem rigidAt_widePR_or_few {m : ℕ} {T : ParityBoard n (Fin m)} (Y : Finset (Fin n)) {t w : ℕ}
    {ρ : Pattern n}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ K : Finset (Fin m), K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card)
    (hcut : ∀ W X : Finset (Fin n), t ≤ W.card → t ≤ n - W.card →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
          Disjoint (vars T u) X).card + 1200 * X.card)
    (hR : RelExpander T ρ (2 * (7 * (3 * t + 8))) 7) (hck : 1 ≤ 7 * (3 * t + 8))
    (hρ : 1200 * (19 ^ 28 * (ρ.support.card + 43 * w)) ≤ t) (hYc : 1200 * Y.card ≤ t)
    (hY : XorKernel.KernelClosed (vars T) Y (2 * t))
    (hwt : w ≤ t) {A : Pattern n} (hA : A.width ≤ w)
    {σ : LitSubst n} (hσ : AsgW n σ) (hfix : ∀ q ∈ Y, FixP q σ)
    (hmem : RelMem T ρ 7 (3 * t + 8) A) :
    RigidAt (board T \ StarFree.starOf T Y)
      (weaken (relFamily T ρ hR le_rfl hck) sdiff_subset) A σ ∨
      w + (sources σ univ).card + max w 3 + 1 < 3 * t + 8 := by
  classical
  have hmemH : (weaken (relFamily T ρ hR le_rfl hck)
      (sdiff_subset (t := StarFree.starOf T Y))).mem A := hmem
  by_cases h1 : (moved σ).card ≤ 2 * t
  · exact Or.inl (rigidAt_asg_release _ hmemH (by omega) ⟨hσ.1, h1⟩ hY hfix
      (StarFree.keep_of_disjoint T Y))
  have hσω : LitSubst.ofPattern (patOf σ) = σ := ofPattern_patOf hσ
  by_cases h2 : n ≤ (patOf σ).width + 2 * t
  · have hrd : ReadsAtMost (2 * t) σ := hσω ▸ readsAtMost_ofPattern h2
    unfold ReadsAtMost at hrd
    have h43 : 2 * w ≤ t := by
      have e1 : 2 * w ≤ ρ.support.card + 43 * w := by omega
      have e2 : ρ.support.card + 43 * w ≤ 19 ^ 28 * (ρ.support.card + 43 * w) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    right
    have hmx : max w 3 ≤ w + 3 := max_le (by omega) (by omega)
    omega
  · left
    have e28 : (19 : ℕ) ^ (4 * 7) = 19 ^ 28 := by norm_num
    have e1 : 19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width) ≤
        19 ^ 28 * (ρ.support.card + 43 * w) := by
      rw [e28]; exact Nat.mul_le_mul_left _ (by omega)
    have hsm : 1200 * (19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width)) +
        1200 * Y.card < min (patOf σ).width (n - (patOf σ).width) := by
      generalize 19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width) = a at e1 ⊢
      generalize 19 ^ 28 * (ρ.support.card + 43 * w) = a' at e1 hρ
      have hmw := card_moved_le_width hσ
      have : 2 * t < min (patOf σ).width (n - (patOf σ).width) := by
        rw [lt_min_iff]; omega
      omega
    obtain ⟨u₀, hu₀, B, hB, hk, β, hβ, hsub⟩ := prMid_avoid (c := 7) (k := 3 * t + 8) (t := t)
      hR (by omega) hmem hdeg (fun K hK hK4 => hLB K hK (by omega)) hcut (by omega) (by omega)
      (by have := card_moved_le_width hσ; omega) (by omega) Y hsm
    rw [hσω] at hk hsub
    exact ⟨B.toPattern, mem_insert_of_mem (StarFree.keep_of_disjoint T Y u₀ hu₀ B hB), hk, β,
      hβ, hsub⟩

end XorRobust

end Redundancy

namespace Redundancy

namespace XorSmallDomain

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow XorRobust

variable {n : ℕ}

open SRversusPR SafeRestrictions RandomXor Cnf.Critical in
/-- **Released variables, mixed witnesses, no odd dependency avoiding `Y`.** As
`xorReleaseMix_lowerBound_of_facts` without the hypothesis on the right-hand side. -/
theorem xorReleaseMix_lowerBound_of_facts_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e : ℕ} (he : e ≤ n / 2 ^ 197) (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y (2 * (n / tkA))) (hYc : 1200 * Y.card ≤ n / tkA)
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
  have hrig : ∀ (A : Pattern n) (σ : LitSubst n), RelMix e Y.toList A σ → A.width ≤ w →
      ¬ (w + (sources σ univ).card + max w 3 + 1 < 3 * t + 8) →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N := by
    intro A σ hS hAw hnf
    have hzero : (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ ⟨hmem, hnr⟩ => hnr ?_
      have hfix : ∀ q ∈ Y, FixP q σ := fun q hq => hS.2 q (mem_toList.mpr hq)
      rcases hS.1 with hA | hO
      · rcases rigidAt_widePR_or_few Y hdeg hLB hcut (hexp i) hck (hρb i) hYc hY hwt hAw hA
          hfix hmem with h | h
        · exact h
        · exact absurd h hnf
      · have hmv := moved_card_le_of_outW hO
        exact rigidAt_moves_release (fam i) hmem (r := w + e) (by omega) (by omega)
          (kernelClosed_mono hY (by omega)) hfix hkeep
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

end Redundancy

namespace Redundancy

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR XorNarrow

open XorRobust XorSmallDomain

open Finset Filter

variable {n : ℕ}

/-- **Mixed witnesses, released variables, any right-hand side.** -/
theorem bussThapen_xorReleaseMix_lowerBound_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) {e : ℕ} (he : e ≤ n / 2 ^ 197) (E : List (DStep n))
    (hE : DRefutationOf (InferenceMix e) (cnfOf (board T)) (cnfOf (board T)) E)
    (Y : Finset (Fin n))
    (hY : XorKernel.KernelClosed (vars T) Y (2 * (n / tkA))) (hYc : 1200 * Y.card ≤ n / tkA)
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
  have hfl := xorReleaseMix_lowerBound_of_facts_all hn hF he Y hY hYc (fun A σ h => h) h1 hD h2
  exact hfl.trans (Nat.mul_le_mul_left _ (blowR_mono_right 24 _ h3'))

/-- **The mixed cell, deleted input clauses meeting `X`, any right-hand side.** -/
theorem bussThapen_xorMixRelease_lowerBound_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e : ℕ} (he : e ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferenceMix e) (cnfOf (board T)) (cnfOf (board T)) E)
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
  have h := bussThapen_xorReleaseMix_lowerBound_all hn hF he E hE Y hY (by omega) fun C hC => by
    obtain ⟨x, hx, hxC⟩ := hX C hC
    exact ⟨x, hXY hx, hxC⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ hYc))

/-- **The mixed cell, at most `d` deleted input clauses, any right-hand side.** -/
theorem bussThapen_xorMixDel_lowerBound_all {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {e : ℕ} (he : e ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferenceMix e) (cnfOf (board T)) (cnfOf (board T)) E)
    {d : ℕ} (hd : (delInput (cnfOf (board T)) E).card ≤ d) (hdn : d ≤ n / 2 ^ 197) :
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
  have h := bussThapen_xorMixRelease_lowerBound_all hn hF hlo he E hE X (hXc.trans hdn) fun C hC =>
    ⟨(hne C hC).choose, mem_image.mpr ⟨⟨C, hC⟩, mem_attach _ _, rfl⟩, (hne C hC).choose_spec⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ (Nat.mul_le_mul_left _ hXc)))

/-- **The mixed deletion lower bounds for every unsatisfiable right-hand side.** -/
def XorMixSampleAll (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat →
    ∀ (r : ℕ), r ≤ N * 3 / 2 ^ 197 →
    ∀ E : List (DStep (N * 3)),
      DRefutationOf (InferenceMix r) (layeredXor ω rhs e).cnf (layeredXor ω rhs e).cnf E →
      (∀ X : Finset (Fin (N * 3)), X.card ≤ N * 3 / 2 ^ 197 →
        (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ X, x ∈ cvars C) →
          2 ^ b ≤ 2 * blowR 24 (3 * X.card) (addCount E)) ∧
      ∀ d : ℕ, (delInput (layeredXor ω rhs e).cnf E).card ≤ d → d ≤ N * 3 / 2 ^ 197 →
          2 ^ b ≤ 2 * blowR 24 (3 * d) (addCount E)

theorem xorMixSampleAll_of_good {L M : ℕ} {ω : Sample (tkA * M)}
    (hg : GoodSampleL L M ω) (hM : 2 ^ 545 ≤ M) :
    XorMixSampleAll (tkA * M) (tkA * M * 3 / 2 ^ 545) ω := by
  classical
  intro rhs m e hu r hr E hE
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
  refine ⟨fun X hXc hX => ?_, fun d hd hdn => ?_⟩
  · exact bussThapen_xorMixRelease_lowerBound_all (hM.trans hMn) hF hlo hr E hE X hXc hX
  · exact bussThapen_xorMixDel_lowerBound_all (hM.trans hMn) hF hlo hr E hE hd hdn

open Classical in
/-- **With high probability** the layered sample has `XorMixSampleAll` at exponent
`⌊n / 2^545⌋`. -/
theorem xorMixAll_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        XorMixSampleAll (tkA * M) (tkA * M * 3 / 2 ^ 545) ω).card : ℝ) := by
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
    fun ω => XorMixSampleAll (tkA * M) (tkA * M * 3 / 2 ^ 545) ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2
      (xorMixSampleAll_of_good (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1 hMs)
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
