import Redundancy.Deletion.FreedVariable
import Redundancy.Deletion.XorReleased

/-!
# Released variables with witnesses of small domain: the simulation

The product simulation of released variables, for witnesses that move at most `r` variables
outside their line (`OutW r`). Used for Theorem 5 with DSPR⁻ refutations of any width.
-/

namespace Redundancy

namespace XorSmallDomain

open Finset FreshVariables XorRigidity FreshProduct Cnf SpareVariable Release Counting
    NearAutomorphism XorExpansion

variable {N : ℕ}

/-- `Q` contains every setting of `C` off the variable `p`. -/
def Shp (p : Fin N) (C Q : Pattern N) : Prop := ∀ ib ∈ C.fixed, ib.1 ≠ p → ib ∈ Q.fixed

theorem shp_of_sdiff {p : Fin N} {b : Bool} {C Q : Pattern N}
    (h : C.fixed \ {(p, b)} ⊆ Q.fixed) : Shp p C Q := fun ib hib hne =>
  h (mem_sdiff.mpr ⟨hib, fun hm => hne (by rw [mem_singleton.mp hm])⟩)

/-- **`FreshProduct.batch` with the shape of its lines**: every new line contains `C|b`. -/
theorem batch_shp {S : LitSubst N → Prop} {base G : Finset (Pattern N)} {C : Pattern N}
    {p : Fin N} {b : Bool}
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hC : (p, !b) ∉ C.fixed) :
    ∀ (Rs L' : List (Pattern N)), (∀ R ∈ Rs, R ∈ insert C G ∧ (p, b) ∉ R.fixed) →
      RedundancyCheckedBy S base L' →
      (∀ Q ∈ base ∪ L'.toFinset, Form p (insert C G) Q) →
      (∀ R ∈ Rs, ∀ R' ∈ G, (p, !b) ∉ R'.fixed →
        Incons (R'.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∨
        ∃ Q ∈ base ∪ L'.toFinset, Q.fixed ⊆ R'.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) →
      ∃ ext : List (Pattern N), RedundancyCheckedBy S base (ext ++ L') ∧
        ext.length ≤ 3 * Rs.length ∧
        (∀ Q ∈ base ∪ (ext ++ L').toFinset, Form p (insert C G) Q) ∧
        (∀ R ∈ Rs, Incons (C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∨
          ∃ Q ∈ base ∪ (ext ++ L').toFinset,
            Q.fixed ⊆ C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∧
        ∀ Q ∈ ext, C.fixed \ {(p, b)} ⊆ Q.fixed := by
  intro Rs
  induction Rs with
  | nil =>
    intro L' _ hL' hform _
    exact ⟨[], by simpa using hL', by simp, by simpa using hform, by simp, by simp⟩
  | cons R Rs ih =>
    intro L' hRs hL' hform hpair
    obtain ⟨hRG, hRb⟩ := hRs R (List.mem_cons_self ..)
    have first : ∃ ext : List (Pattern N), RedundancyCheckedBy S base (ext ++ L') ∧
        ext.length ≤ 3 ∧ (∀ Q ∈ base ∪ (ext ++ L').toFinset, Form p (insert C G) Q) ∧
        (Incons (C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∨
          ∃ Q ∈ base ∪ (ext ++ L').toFinset,
            Q.fixed ⊆ C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∧
        ∀ Q ∈ ext, C.fixed \ {(p, b)} ⊆ Q.fixed := by
      by_cases hinc : Incons (C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)})
      · exact ⟨[], by simpa using hL', by simp, by simpa using hform, Or.inl hinc, by simp⟩
      set Nf := ofSet _ hinc
      have hNform : Form p (insert C G) Nf := by
        intro c
        cases hcb : (c == b)
        · have hc : c = !b := by cases c <;> cases b <;> simp_all
          subst hc
          exact ⟨R, hRG, by simpa using hRb, subset_union_right⟩
        · have hc : c = b := by simpa using hcb
          subst hc
          exact ⟨C, mem_insert_self _ _, hC, subset_union_left⟩
      have hemu : Emu p b G (base ∪ L'.toFinset) Nf := by
        intro A hA
        obtain ⟨R', hR', hc, rfl⟩ := PatternFamily.mem_restrictBy.mp hA
        have hR'b : (p, !b) ∉ R'.fixed := fun h => hc _ h (by simp)
        have e : (R'.restrictBy (Pattern.lit p b)).fixed = R'.fixed \ {(p, b)} := by simp
        rw [e]
        have hsub : R'.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)} ⊆
            R'.fixed \ {(p, b)} ∪ Nf.fixed :=
          union_subset_union subset_rfl (by simp [Nf])
        rcases hpair R (List.mem_cons_self ..) R' hR' hR'b with h | ⟨Q, hQ, hQs⟩
        · exact Or.inl (incons_mono h hsub)
        · exact Or.inr ⟨Q, hQ, hQs.trans hsub⟩
      have hNC : C.fixed \ {(p, b)} ⊆ Nf.fixed := by simp [Nf]
      obtain ⟨ext, hext, hlen, hmem, hsup⟩ := partner hstep hC hNC hNform hL' hform hemu
      refine ⟨ext, hext, hlen, ?_, Or.inr ⟨Nf, ?_, by simp [Nf]⟩,
        fun Q hQ => hNC.trans (hsup Q hQ)⟩
      · intro Q hQ
        rcases mem_union.mp hQ with hQ | hQ
        · exact hform Q (mem_union_left _ hQ)
        · rw [List.mem_toFinset, List.mem_append] at hQ
          rcases hQ with hQ | hQ
          · exact hNform.mono subset_rfl (hsup Q hQ)
          · exact hform Q (mem_union_right _ (List.mem_toFinset.mpr hQ))
      · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ hmem))
    obtain ⟨e1, he1, hl1, hf1, hc1, hs1⟩ := first
    have hK : base ∪ L'.toFinset ⊆ base ∪ (e1 ++ L').toFinset :=
      union_subset_union subset_rfl (by intro x; simp; tauto)
    obtain ⟨e2, he2, hl2, hf2, hc2, hs2⟩ := ih (e1 ++ L')
      (fun R hR => hRs R (List.mem_cons_of_mem _ hR))
      he1 hf1 (fun R hR R' hR' hb => by
        rcases hpair R (List.mem_cons_of_mem _ hR) R' hR' hb with h | ⟨Q, hQ, hQs⟩
        · exact Or.inl h
        · exact Or.inr ⟨Q, hK hQ, hQs⟩)
    have hK2 : base ∪ (e1 ++ L').toFinset ⊆ base ∪ (e2 ++ (e1 ++ L')).toFinset :=
      union_subset_union subset_rfl (by intro x; simp; tauto)
    refine ⟨e2 ++ e1, by simpa using he2, by simp; omega, by simpa using hf2, ?_, ?_⟩
    · intro R0 hR0
      rw [List.append_assoc]
      rcases List.mem_cons.mp hR0 with rfl | hR0
      · rcases hc1 with h | ⟨Q, hQ, hQs⟩
        · exact Or.inl h
        · exact Or.inr ⟨Q, hK2 hQ, hQs⟩
      · exact hc2 R0 hR0
    · intro Q hQ
      rcases List.mem_append.mp hQ with hQ | hQ
      · exact hs2 Q hQ
      · exact hs1 Q hQ

/-- **`SpareVariable.step_del` with the shape of its lines**: every new line contains `C` off
`p`. -/
theorem step_del_shp {S : LitSubst N → Prop} {G K : Finset (Pattern N)} {C : Pattern N}
    {p : Fin N}
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hform : ∀ Q ∈ K, Form p G Q) (hcov : Cov p G K)
    (Ps : List (Pattern N)) (hPsG : ∀ R ∈ Ps, R ∈ G)
    (hPs : ∀ R ∈ G, R ∉ Ps → R ∈ K ∧ ∀ a, (p, a) ∉ R.fixed) :
    ∃ ext : List (Pattern N), RedundancyCheckedBy S K ext ∧ ext.length ≤ 6 * Ps.length + 3 ∧
      Cov p (insert C G) (K ∪ ext.toFinset) ∧ ∀ Q ∈ ext, Shp p C Q := by
  have hform' : ∀ Q ∈ K ∪ ([] : List (Pattern N)).toFinset, Form p (insert C G) Q := by
    intro Q hQ
    exact (hform Q (by simpa using hQ)).mono (subset_insert _ _) subset_rfl
  have hself : ∀ R ∈ G, R ∉ Ps → ∀ (a : Bool) (t : Finset (Fin N × Bool))
      (K' : Finset (Pattern N)), K ⊆ K' →
      Incons (R.fixed \ {(p, a)} ∪ t) ∨ ∃ Q ∈ K', Q.fixed ⊆ R.fixed \ {(p, a)} ∪ t := by
    intro R hR hn a t K' hK
    obtain ⟨h1, h2⟩ := hPs R hR hn
    refine Or.inr ⟨R, hK h1, fun x hx => mem_union_left _ (mem_sdiff.mpr ⟨hx, ?_⟩)⟩
    rw [mem_singleton]
    rintro rfl
    exact h2 a hx
  -- world 0
  obtain ⟨e0, he0, hl0, hf0, hc0, hs0⟩ : ∃ e0 : List (Pattern N),
      RedundancyCheckedBy S K e0 ∧ e0.length ≤ 3 * Ps.length ∧
      (∀ Q ∈ K ∪ e0.toFinset, Form p (insert C G) Q) ∧
      ((p, true) ∉ C.fixed → ∀ R ∈ G, (p, false) ∉ R.fixed →
        Incons (C.fixed \ {(p, false)} ∪ R.fixed \ {(p, true)}) ∨
        ∃ Q ∈ K ∪ e0.toFinset, Q.fixed ⊆ C.fixed \ {(p, false)} ∪ R.fixed \ {(p, true)}) ∧
      ∀ Q ∈ e0, Shp p C Q := by
    by_cases h0 : (p, true) ∉ C.fixed
    · obtain ⟨ext, hext, hlen0, hfx, hcx, hsx⟩ := batch_shp hstep (b := false)
        (by simpa using h0)
        (Ps.filter fun R => decide ((p, false) ∉ R.fixed)) []
        (fun R hR => by
          rw [List.mem_filter] at hR
          exact ⟨mem_insert_of_mem (hPsG R hR.1), by simpa using hR.2⟩)
        .nil hform'
        (fun R hR R' hR' hb => by
          rw [List.mem_filter] at hR
          simpa using hcov R' hR' R (hPsG R hR.1) (by simpa using hb) (by simpa using hR.2))
      rw [List.append_nil] at hext hfx hcx
      refine ⟨ext, hext, hlen0.trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _)), hfx,
        ?_, fun Q hQ => shp_of_sdiff (hsx Q hQ)⟩
      intro _ R hR hRf
      by_cases hRP : R ∈ Ps
      · simpa using hcx R (List.mem_filter.mpr ⟨hRP, by simpa using hRf⟩)
      · exact cov_or_comm (hself R hR hRP true _ _ subset_union_left)
    · exact ⟨[], .nil, by simp, hform', fun h => absurd h h0, by simp⟩
  -- world 1
  obtain ⟨e1, he1, hl1, hf1, hc1, hs1⟩ : ∃ e1 : List (Pattern N),
      RedundancyCheckedBy S K (e1 ++ e0) ∧ e1.length ≤ 3 * (Ps.length + 1) ∧
      (∀ Q ∈ K ∪ (e1 ++ e0).toFinset, Form p (insert C G) Q) ∧
      ((p, false) ∉ C.fixed → ∀ R ∈ C :: Ps, (p, true) ∉ R.fixed →
        Incons (C.fixed \ {(p, true)} ∪ R.fixed \ {(p, false)}) ∨
        ∃ Q ∈ K ∪ (e1 ++ e0).toFinset,
          Q.fixed ⊆ C.fixed \ {(p, true)} ∪ R.fixed \ {(p, false)}) ∧
      ∀ Q ∈ e1, Shp p C Q := by
    by_cases h1 : (p, false) ∉ C.fixed
    · obtain ⟨ext, hext, hlen1, hfx, hcx, hsx⟩ := batch_shp hstep (b := true)
        (by simpa using h1)
        ((C :: Ps).filter fun R => decide ((p, true) ∉ R.fixed)) e0
        (fun R hR => by
          rw [List.mem_filter] at hR
          refine ⟨?_, by simpa using hR.2⟩
          rcases List.mem_cons.mp hR.1 with rfl | h
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (hPsG R h))
        he0 hf0
        (fun R hR R' hR' hb => by
          rw [List.mem_filter] at hR
          have hRt : (p, true) ∉ R.fixed := by simpa using hR.2
          have hb' : (p, false) ∉ R'.fixed := by simpa using hb
          simp only [Bool.not_true]
          rcases List.mem_cons.mp hR.1 with rfl | h
          · exact cov_or_comm (hc0 hRt R' hR' hb')
          · exact cov_or_comm (cov_or_mono subset_union_left
              (hcov R (hPsG R h) R' hR' hRt hb')))
      refine ⟨ext, hext, hlen1.trans (Nat.mul_le_mul_left _ ?_), hfx, ?_,
        fun Q hQ => shp_of_sdiff (hsx Q hQ)⟩
      · simpa using List.length_filter_le _ (C :: Ps)
      · intro _ R hR hRt
        simpa using hcx R (List.mem_filter.mpr ⟨hR, by simpa using hRt⟩)
    · exact ⟨[], by simpa using he0, by simp, by simpa using hf0, fun h => absurd h h1, by simp⟩
  refine ⟨e1 ++ e0, he1, ?_, ?_, fun Q hQ => ?_⟩
  · rw [List.length_append]
    omega
  · intro R0 hR0 R1 hR1 h0 h1
    have hKK : K ∪ e0.toFinset ⊆ K ∪ (e1 ++ e0).toFinset := kmono _ _ _
    have hKK' : K ⊆ K ∪ (e1 ++ e0).toFinset := subset_union_left
    rcases mem_insert.mp hR1 with hRC | hR1
    · rw [hRC] at h1 ⊢
      rcases mem_insert.mp hR0 with hR0C | hR0
      · rw [hR0C] at h0 ⊢
        exact cov_or_comm (hc1 h1 C List.mem_cons_self h0)
      · by_cases hRP : R0 ∈ Ps
        · exact cov_or_comm (hc1 h1 R0 (List.mem_cons_of_mem _ hRP) h0)
        · exact hself R0 hR0 hRP false _ _ hKK'
    · rcases mem_insert.mp hR0 with hR0C | hR0
      · rw [hR0C] at h0 ⊢
        exact cov_or_mono hKK (hc0 h0 R1 hR1 h1)
      · exact cov_or_mono hKK' (hcov R0 hR0 R1 hR1 h0 h1)
  · rcases List.mem_append.mp hQ with hQ | hQ
    · exact hs1 Q hQ
    · exact hs0 Q hQ

/-- **Running a checked derivation with shaped lines from the current family**, into a
derivation with a line-dependent class. -/
theorem delBud_append_shp {S : LitSubst N → Prop} {S' : Pattern N → LitSubst N → Prop}
    {P : Pattern N → Prop} (hSP : ∀ Q τ, S τ → P Q → S' Q τ)
    {base K D : Finset (Pattern N)} {L' : List (Pattern N)}
    (h : DelBud S' AnyOk base K L' D) :
    ∀ {ext : List (Pattern N)}, RedundancyCheckedBy S K ext → (∀ Q ∈ ext, P Q) →
      DelBud S' AnyOk base (K ∪ ext.toFinset) (ext ++ L') D := by
  intro ext he
  induction he with
  | nil => intro _; simpa using h
  | sieve _ hs ih =>
    intro hP
    rw [union_toFinset_cons, List.cons_append]
    exact .sieve (ih fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)) hs
  | @subst A L σ hσ _ hc ih =>
    intro hP
    rw [union_toFinset_cons, List.cons_append]
    exact .subst σ (hSP A σ hσ (hP A List.mem_cons_self))
      (ih fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)) hc trivial

/-- **An added line**, with line-dependent classes. -/
theorem release_add_shp {S₀ S : Pattern N → LitSubst N → Prop}
    {ok₀ : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {F G K D D' : Finset (Pattern N)} {L L' : List (Pattern N)} {C : Pattern N} {p : Fin N}
    {r : ℕ} (hr : (readers F p).card ≤ r) (hG : DelBud S₀ ok₀ F G L D)
    (hG' : DelBud S₀ ok₀ F (insert C G) (C :: L) D)
    (hstep : FamilySieveStep G C ∨
      ∃ σ, SRCheck G C σ ∧ ∀ Q b', Shp p C Q → S Q (tauW p b' σ))
    (hK : DelBud S AnyOk F K L' D') (hlen : L'.length ≤ r * r + 4 * (L.length + r) ^ 2)
    (hKG : ∀ Q, Q ∈ K ↔ InPhi p G Q) (hD' : D' ⊆ D ∪ readers F p) :
    ∃ (K₂ : Finset (Pattern N)) (L₂ : List (Pattern N)) (D₂ : Finset (Pattern N)),
      DelBud S AnyOk F K₂ L₂ D₂ ∧
      L₂.length ≤ r * r + 4 * (L.length + 1 + r) ^ 2 ∧
      (∀ Q, Q ∈ K₂ ↔ InPhi p (insert C G) Q) ∧ D₂ ⊆ D ∪ readers F p := by
  classical
  set Sw : LitSubst N → Prop := fun τ => ∃ σ, (∀ Q b', Shp p C Q → S Q (tauW p b' σ)) ∧
    ∃ b', τ = tauW p b' σ with hSw
  have hstep' : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', Sw (tauW p b' σ) := by
    rcases hstep with h | ⟨σ, hc, hS⟩
    · exact Or.inl h
    · exact Or.inr ⟨σ, hc, fun b' => ⟨σ, hS, b', rfl⟩⟩
  have hSP : ∀ Q τ, Sw τ → Shp p C Q → S Q τ := by
    rintro Q τ ⟨σ, hS, b', rfl⟩ hQ
    exact hS Q b' hQ
  set Rd := G.filter fun R => ∃ a, (p, a) ∈ R.fixed with hRd
  have hcard : Rd.card ≤ L.length + r := by
    have h1 : Rd ⊆ readers F p ∪ L.toFinset := by
      intro R hR
      obtain ⟨hRG, ha⟩ := mem_filter.mp hR
      rcases mem_union.mp (hG.subset hRG) with h | h
      · exact mem_union_left _ (mem_readers.mpr ⟨h, ha⟩)
      · exact mem_union_right _ h
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := List.toFinset_card_le L
    omega
  have hnr : ∀ R ∈ G, R ∉ Rd.toList → ∀ a, (p, a) ∉ R.fixed := fun R hR hn a ha =>
    hn (mem_toList.mpr (mem_filter.mpr ⟨hR, a, ha⟩))
  obtain ⟨ext, hext, hel, hc, hshp⟩ := step_del_shp hstep' (fun Q hQ => ((hKG Q).mp hQ).form)
    (cov_of_inPhi fun Q hQ => (hKG Q).mpr hQ) Rd.toList
    (fun R hR => (mem_filter.mp (mem_toList.mp hR)).1)
    (fun R hR hn => ⟨(hKG R).mpr (Or.inl ⟨hR, hnr R hR hn⟩), hnr R hR hn⟩)
  rw [length_toList] at hel
  have h1 := delBud_append_shp hSP hK hext hshp
  set cand : Finset (Pattern N) :=
    insert C (Rd.image (pf p C) ∪ Rd.image fun R => pf p R C) with hcand
  set news : List (Pattern N) := (cand.filter (InPhi p (insert C G))).toList with hnews
  have hnl : news.length ≤ 2 * (L.length + r) + 1 := by
    rw [hnews, length_toList]
    refine (card_filter_le _ _).trans ?_
    rw [hcand]
    refine (card_insert_le _ _).trans ?_
    have h2 := card_union_le (Rd.image (pf p C)) (Rd.image fun R => pf p R C)
    have h3 := card_image_le (s := Rd) (f := pf p C)
    have h4 := card_image_le (s := Rd) (f := fun R => pf p R C)
    omega
  have h2 := delBud_add_sieve h1 news fun X hX => by
    rw [hnews, mem_toList, mem_filter] at hX
    obtain ⟨Q, hQ, hQX⟩ := covered_of_inPhi hc hX.2
    exact Or.inl ⟨Q, hQ, hQX⟩
  obtain ⟨D₂, h3, h4⟩ := delBud_shrink h2
    (filter_subset (InPhi p (insert C G)) ((K ∪ ext.toFinset) ∪ news.toFinset))
  refine ⟨_, _, D₂, h3, ?_, fun Q => ⟨fun h => (mem_filter.mp h).2, fun h =>
    mem_filter.mpr ⟨?_, h⟩⟩, ?_⟩
  · simp only [List.length_append]
    have e : 4 * (L.length + 1 + r) ^ 2 = 4 * (L.length + r) ^ 2 + 8 * (L.length + r) + 4 := by
      ring
    omega
  · by_cases hQK : Q ∈ K
    · exact mem_union_left _ (mem_union_left _ hQK)
    refine mem_union_right _ ?_
    rw [hnews, List.mem_toFinset, mem_toList, mem_filter]
    refine ⟨?_, h⟩
    have hnb : ∀ R ∈ G, ∀ a, (p, a) ∈ R.fixed → R ∈ Rd := fun R hR a ha =>
      mem_filter.mpr ⟨hR, a, ha⟩
    rw [hcand]
    rcases h with ⟨h1, h2⟩ | ⟨R0, h0, R1, h1, h2, h3, h4⟩
    · rcases mem_insert.mp h1 with rfl | h1
      · exact mem_insert_self _ _
      · exact absurd ((hKG Q).mpr (Or.inl ⟨h1, h2⟩)) hQK
    · rcases mem_insert.mp h0 with e0 | h0
      · rcases mem_insert.mp h1 with e1 | h1
        · rw [e0] at h2
          rw [e1] at h3
          exact absurd ⟨h3, h2⟩ (C.consistent p)
        · rw [e0] at h4
          exact mem_insert_of_mem (mem_union_left _
            (mem_image.mpr ⟨R1, hnb R1 h1 _ h3, pf_eq h4⟩))
      · rcases mem_insert.mp h1 with e1 | h1
        · rw [e1] at h4
          exact mem_insert_of_mem (mem_union_right _
            (mem_image.mpr ⟨R0, hnb R0 h0 _ h2, pf_eq h4⟩))
        · exact absurd ((hKG Q).mpr (Or.inr ⟨R0, h0, R1, h1, h2, h3, h4⟩)) hQK
  · exact erased_sub h3.erased_subset h4 hD' hG'.base_subset fun Q _ hQ =>
      mem_filter.mpr ⟨‹_›, hQ⟩

/-- **The product simulation for a variable of the formula, with line-dependent classes.** -/
theorem release_sim_shp {S₀ S : Pattern N → LitSubst N → Prop}
    {ok₀ : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {F : Finset (Pattern N)} {p : Fin N}
    (hS : ∀ A σ, S₀ A σ → ∀ Q b, Shp p A Q → S Q (tauW p b σ))
    {r : ℕ} (hr : (readers F p).card ≤ r)
    {G D : Finset (Pattern N)} {L : List (Pattern N)} (h : DelBud S₀ ok₀ F G L D) :
    ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)) (D' : Finset (Pattern N)),
      DelBud S AnyOk F K L' D' ∧ L'.length ≤ r * r + 4 * (L.length + r) ^ 2 ∧
      (∀ Q, Q ∈ K ↔ InPhi p G Q) ∧ D' ⊆ D ∪ readers F p := by
  induction h with
  | start =>
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := release_start S AnyOk F p hr
    exact ⟨K, L', D', h1, h2.trans (Nat.le_add_right _ _), h3,
      h4.trans subset_union_right⟩
  | sieve hd hs ih =>
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := ih
    simpa only [List.length_cons] using
      release_add_shp hr hd (.sieve hd hs) (Or.inl hs) h1 h2 h3 h4
  | subst σ hσ hd hc ho ih =>
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := ih
    simpa only [List.length_cons] using
      release_add_shp hr hd (.subst σ hσ hd hc ho) (Or.inr ⟨σ, hc, fun Q b hQ => hS _ σ hσ Q b hQ⟩)
        h1 h2 h3 h4
  | @delDerived G L D P hd hP ih =>
    classical
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := ih
    obtain ⟨D₂, h5, h6⟩ := delBud_shrink h1 (filter_subset (InPhi p (G.erase P)) K)
    refine ⟨_, L', D₂, h5, h2, fun Q => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
      ⟨(h3 Q).mpr (h.mono (erase_subset _ _)), h⟩⟩, ?_⟩
    exact erased_sub h5.erased_subset h6 h4 (DelBud.delDerived P hd hP).base_subset
      fun Q hQK hQ => mem_filter.mpr ⟨hQK, hQ⟩
  | @delInit G L D P hd hP ih =>
    classical
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := ih
    obtain ⟨D₂, h5, h6⟩ := delBud_shrink h1 (filter_subset (InPhi p (G.erase P)) K)
    refine ⟨_, L', D₂, h5, h2, fun Q => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
      ⟨(h3 Q).mpr (h.mono (erase_subset _ _)), h⟩⟩, ?_⟩
    refine erased_sub h5.erased_subset h6 (h4.trans ?_) (DelBud.delInit P hd hP).base_subset
      fun Q hQK hQ => mem_filter.mpr ⟨hQK, hQ⟩
    exact union_subset_union (subset_insert _ _) subset_rfl

/-- **`σ` moves at most `r` variables outside the support of the line `A`.** An SPR witness
moves only variables of its clause (`r = 0`); a PR or SR witness of domain `≤ r` is in the class
for every line. -/
def OutW (r : ℕ) (A : Pattern N) (σ : LitSubst N) : Prop := (moved σ \ A.support).card ≤ r

theorem moved_tauW_subset (p : Fin N) (b : Bool) (σ : LitSubst N) :
    moved (tauW p b σ) ⊆ (moved σ).erase p := by
  intro i hi
  simp only [moved, mem_filter, mem_univ, true_and] at hi
  by_cases hip : i = p
  · subst hip
    exact absurd (tauW_self i b σ) hi
  refine mem_erase.mpr ⟨hip, ?_⟩
  simp only [moved, mem_filter, mem_univ, true_and]
  intro hσ
  apply hi
  simp [tauW, hip, hσ]

theorem outW_tauW {r : ℕ} {p : Fin N} {A Q : Pattern N} {σ : LitSubst N} (h : OutW r A σ)
    (hQ : Shp p A Q) (b : Bool) : OutW r Q (tauW p b σ) := by
  refine (card_le_card fun i hi => ?_).trans h
  obtain ⟨hm, hQs⟩ := mem_sdiff.mp hi
  obtain ⟨hip, hmσ⟩ := mem_erase.mp (moved_tauW_subset p b σ hm)
  refine mem_sdiff.mpr ⟨hmσ, fun hA => hQs ?_⟩
  obtain ⟨c, hc⟩ := (Pattern.mem_support_iff A i).mp hA
  exact (Pattern.mem_support_iff Q i).mpr ⟨c, hQ _ hc hip⟩

/-- The class after releasing `qs`: few moved variables outside the line, every variable of
`qs` fixed. -/
def RelCls (r : ℕ) (qs : List (Fin N)) (A : Pattern N) (σ : LitSubst N) : Prop :=
  OutW r A σ ∧ ∀ q ∈ qs, FixP q σ

/-- **The product simulation for a list of variables**, keeping `OutW r`. -/
theorem release_many_shp {S₀ : Pattern N → LitSubst N → Prop}
    {ok₀ : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {F : Finset (Pattern N)} {r t : ℕ} (h0 : ∀ A σ, S₀ A σ → OutW t A σ) :
    ∀ (qs : List (Fin N)), qs.Nodup → (∀ q ∈ qs, (readers F q).card ≤ r) →
      ∀ {G D : Finset (Pattern N)} {L : List (Pattern N)}, DelBud S₀ ok₀ F G L D →
      Pattern.empty N ∈ G →
      ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)) (D' : Finset (Pattern N)),
        DelBud (RelCls t qs) AnyOk F K L' D' ∧
        L'.length ≤ blowR r qs.length L.length ∧ Pattern.empty N ∈ K ∧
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
    obtain ⟨K2, L2, D2, h2, hl2, h3, hD2⟩ := release_sim_shp (S := RelCls t (q :: qs)) (p := q)
      (fun A σ hσ Q b hQ => ⟨outW_tauW hσ.1 hQ b, fun q' hq' => by
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact tauW_self _ b σ
        · exact tauW_fix (hσ.2 q' hq') (fun he => hq (he ▸ hq'))⟩)
      (hr q (by simp)) h1
    have he2 : Pattern.empty N ∈ K2 :=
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

end XorSmallDomain

end Redundancy
