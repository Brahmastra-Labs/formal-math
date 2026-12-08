import Redundancy.Deletion.DRATRestrictionTradeoff
import Redundancy.Spare.OneSpare

/-!
# Derivations with released variables

Deletion down to a subfamily, running a derivation without deletion, adding lines: the moves of a
derivation in which variables are released. Used for Theorem 4.
-/

/-! ## The product simulation for a variable of the formula

The system is `Cnf.DelBud S₀ ok F G L D`: sieve lines and
substitution-redundant lines with witnesses in `S₀`, checked against the current family; derived
lines erased freely; clauses of `F` erased at any time and recorded in `D`. Fix a variable `p`.
Unlike, `p` **may occur in `F`**.

* **`simulate_released_variable`**: every such derivation gives a `DelBud` derivation from the same
  `F`
  - whose witnesses are world witnesses `tauW p b σ` (they fix `p`),
  - whose current family is exactly the current family of the original with `p` eliminated
    (`InPhi p G`: the clauses not reading `p` and the resolvents on `p`),
  - which adds at most `r² + 4 (|L| + r)²` lines, `r` the number of clauses of `F` reading `p`,
  - and which erases only clauses of `F` that the original erased or that read `p`.
  The simulation first adds the resolvents on `p` of the clauses of `F` and erases the clauses
  of `F` that read `p`; from then on it is the simulation .
* `release_sim_refutes`: the refutation form.
* **`release_many`**: the same for a list of variables, with `blowR r t |L|` lines. -/

namespace Redundancy

namespace Release

open Finset FreshVariables XorRigidity FreshProduct Cnf SpareVariable

variable {N : ℕ}

/-! ### Three moves of `DelBud` -/

/-- **Erasing down to any subfamily**; the erased clauses of the base are recorded. -/
theorem delBud_shrink {S : Pattern N → LitSubst N → Prop}
    {ok : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {base G G₂ D : Finset (Pattern N)} {L : List (Pattern N)} (h : DelBud S ok base G L D)
    (hG : G₂ ⊆ G) : ∃ D₂, DelBud S ok base G₂ L D₂ ∧ D₂ ⊆ D ∪ (G \ G₂) := by
  classical
  have key : ∀ s : Finset (Pattern N), ∃ D₂, DelBud S ok base (G \ s) L D₂ ∧ D₂ ⊆ D ∪ s := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨D, by simpa using h, by simp⟩
    | insert a s ha ih =>
      obtain ⟨D₂, h1, h2⟩ := ih
      have e : G \ insert a s = (G \ s).erase a := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [e]
      by_cases hb : a ∈ base
      · refine ⟨insert a D₂, .delInit a h1 hb, fun Q hQ => ?_⟩
        rcases mem_insert.mp hQ with rfl | hQ
        · exact mem_union_right _ (mem_insert_self _ _)
        · rcases mem_union.mp (h2 hQ) with h' | h'
          · exact mem_union_left _ h'
          · exact mem_union_right _ (mem_insert_of_mem h')
      · exact ⟨D₂, .delDerived a h1 hb,
          h2.trans (union_subset_union subset_rfl (subset_insert _ _))⟩
  obtain ⟨D₂, h1, h2⟩ := key (G \ G₂)
  rw [Finset.sdiff_sdiff_eq_self hG] at h1
  exact ⟨D₂, h1, h2⟩

/-- **Running a derivation without deletion from the current family.** -/
theorem delBud_append_checked {S : LitSubst N → Prop} {base K D : Finset (Pattern N)}
    {L' ext : List (Pattern N)} (h : DelBud (fun _ => S) AnyOk base K L' D)
    (he : RedundancyCheckedBy S K ext) :
    DelBud (fun _ => S) AnyOk base (K ∪ ext.toFinset) (ext ++ L') D := by
  induction he with
  | nil => simpa using h
  | sieve _ hs ih =>
    rw [union_toFinset_cons, List.cons_append]
    exact .sieve ih hs
  | subst σ hσ _ hc ih =>
    rw [union_toFinset_cons, List.cons_append]
    exact .subst σ hσ ih hc trivial

/-- **Adding faces by sieve steps from the current family.** -/
theorem delBud_add_sieve {S : Pattern N → LitSubst N → Prop}
    {ok : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {base K D : Finset (Pattern N)} {L' : List (Pattern N)} (h : DelBud S ok base K L' D) :
    ∀ Xs : List (Pattern N), (∀ X ∈ Xs, FamilySieveStep K X) →
      DelBud S ok base (K ∪ Xs.toFinset) (Xs ++ L') D
  | [], _ => by simpa using h
  | X :: Xs, hX => by
    have ih := delBud_add_sieve h Xs fun Y hY => hX Y (List.mem_cons_of_mem _ hY)
    rw [union_toFinset_cons, List.cons_append]
    exact .sieve ih ((hX X List.mem_cons_self).mono subset_union_left)

/-! ### The bookkeeping of erased clauses -/

/-- The clauses of `F` that read `p`. -/
noncomputable def readers (F : Finset (Pattern N)) (p : Fin N) : Finset (Pattern N) := by
  classical exact F.filter fun Q => ∃ a, (p, a) ∈ Q.fixed

theorem mem_readers {F : Finset (Pattern N)} {p : Fin N} {Q : Pattern N} :
    Q ∈ readers F p ↔ Q ∈ F ∧ ∃ a, (p, a) ∈ Q.fixed := by
  classical
  simp [readers]

/-- A clause of `F` erased while shrinking to the eliminated family of `G` was erased by the
original derivation or reads `p`. -/
theorem erased_sub {F G D D' D₂ Kb K₂ : Finset (Pattern N)} {p : Fin N}
    (hD₂F : D₂ ⊆ F) (h2 : D₂ ⊆ D' ∪ (Kb \ K₂)) (hD' : D' ⊆ D ∪ readers F p)
    (hbase : F ⊆ G ∪ D) (hK₂ : ∀ Q ∈ Kb, InPhi p G Q → Q ∈ K₂) : D₂ ⊆ D ∪ readers F p := by
  intro Q hQ
  rcases mem_union.mp (h2 hQ) with h | h
  · exact hD' h
  · obtain ⟨hQK, hQn⟩ := mem_sdiff.mp h
    by_cases hr : ∃ a, (p, a) ∈ Q.fixed
    · exact mem_union_right _ (mem_readers.mpr ⟨hD₂F hQ, hr⟩)
    · rcases mem_union.mp (hbase (hD₂F hQ)) with hG | hD
      · exact absurd (hK₂ Q hQK (Or.inl ⟨hG, fun a ha => hr ⟨a, ha⟩⟩)) hQn
      · exact mem_union_left _ hD

/-! ### The simulation -/

/-- **An added line.** -/
theorem release_add {S₀ : Pattern N → LitSubst N → Prop} {S : LitSubst N → Prop}
    {ok₀ : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {F G K D D' : Finset (Pattern N)} {L L' : List (Pattern N)} {C : Pattern N} {p : Fin N}
    {r : ℕ} (hr : (readers F p).card ≤ r) (hG : DelBud S₀ ok₀ F G L D)
    (hG' : DelBud S₀ ok₀ F (insert C G) (C :: L) D)
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hK : DelBud (fun _ => S) AnyOk F K L' D') (hlen : L'.length ≤ r * r + 4 * (L.length + r) ^ 2)
    (hKG : ∀ Q, Q ∈ K ↔ InPhi p G Q) (hD' : D' ⊆ D ∪ readers F p) :
    ∃ (K₂ : Finset (Pattern N)) (L₂ : List (Pattern N)) (D₂ : Finset (Pattern N)),
      DelBud (fun _ => S) AnyOk F K₂ L₂ D₂ ∧
      L₂.length ≤ r * r + 4 * (L.length + 1 + r) ^ 2 ∧
      (∀ Q, Q ∈ K₂ ↔ InPhi p (insert C G) Q) ∧ D₂ ⊆ D ∪ readers F p := by
  classical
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
  obtain ⟨ext, hext, hel, -, hc⟩ := step_del hstep (fun Q hQ => ((hKG Q).mp hQ).form)
    (cov_of_inPhi fun Q hQ => (hKG Q).mpr hQ) Rd.toList
    (fun R hR => (mem_filter.mp (mem_toList.mp hR)).1)
    (fun R hR hn => ⟨(hKG R).mpr (Or.inl ⟨hR, hnr R hR hn⟩), hnr R hR hn⟩)
  rw [length_toList] at hel
  have h1 := delBud_append_checked hK hext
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

/-- **The start**: the resolvents on `p` of the clauses of `F` are added, and the clauses of `F`
reading `p` erased. -/
theorem release_start (S : Pattern N → LitSubst N → Prop)
    (ok : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop)
    (F : Finset (Pattern N)) (p : Fin N) {r : ℕ} (hr : (readers F p).card ≤ r) :
    ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)) (D' : Finset (Pattern N)),
      DelBud S ok F K L' D' ∧ L'.length ≤ r * r ∧ (∀ Q, Q ∈ K ↔ InPhi p F Q) ∧
      D' ⊆ readers F p := by
  classical
  set cand : Finset (Pattern N) :=
    (readers F p ×ˢ readers F p).image fun ab => pf p ab.1 ab.2 with hcand
  set news : List (Pattern N) :=
    (cand.filter fun Q => ∃ R0 ∈ F, ∃ R1 ∈ F, (p, false) ∈ R0.fixed ∧ (p, true) ∈ R1.fixed ∧
      Q.fixed = R0.fixed \ {(p, false)} ∪ R1.fixed \ {(p, true)}).toList with hnews
  have hnl : news.length ≤ r * r := by
    rw [hnews, length_toList]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_product]
    exact Nat.mul_le_mul hr hr
  have h2 := delBud_add_sieve (DelBud.start (S := S) (ok := ok) (base := F)) news fun X hX => by
    rw [hnews, mem_toList, mem_filter] at hX
    obtain ⟨-, R0, h0, R1, h1, hf, ht, hX⟩ := hX
    refine Or.inr ⟨p, R0, h0, R1, h1, fun v hv ib hib => ?_, fun v hv ib hib => ?_⟩
    · by_cases he : ib = (p, false)
      · rw [he]
        exact hv.2
      · exact hv.1 ib (by rw [hX]; exact mem_union_left _ (mem_sdiff.mpr ⟨hib, by simpa using he⟩))
    · by_cases he : ib = (p, true)
      · rw [he]
        exact hv.2
      · exact hv.1 ib (by rw [hX]; exact mem_union_right _ (mem_sdiff.mpr ⟨hib, by simpa using he⟩))
  obtain ⟨D₂, h3, h4⟩ := delBud_shrink h2 (filter_subset (InPhi p F) (F ∪ news.toFinset))
  refine ⟨_, _, D₂, h3, by simpa using hnl, fun Q => ⟨fun h => (mem_filter.mp h).2, fun h =>
    mem_filter.mpr ⟨?_, h⟩⟩, ?_⟩
  · rcases h with ⟨h1, -⟩ | ⟨R0, h0, R1, h1, hf, ht, hQ⟩
    · exact mem_union_left _ h1
    · refine mem_union_right _ ?_
      rw [hnews, List.mem_toFinset, mem_toList, mem_filter]
      refine ⟨?_, R0, h0, R1, h1, hf, ht, hQ⟩
      rw [hcand]
      exact mem_image.mpr ⟨(R0, R1), mem_product.mpr
        ⟨mem_readers.mpr ⟨h0, _, hf⟩, mem_readers.mpr ⟨h1, _, ht⟩⟩, pf_eq hQ⟩
  · have := erased_sub (D := ∅) (D' := ∅) (p := p) h3.erased_subset (by simpa using h4)
      (empty_subset _) (G := F) (by simp) fun Q hQK hQ => mem_filter.mpr ⟨hQK, hQ⟩
    simpa using this

/-- **The product simulation for a variable of the formula.** Every derivation from `F` with
erasure of derived lines and of clauses of `F` gives a derivation from `F` whose witnesses are
world witnesses for `p`, whose current family is the original one with `p` eliminated, with at
most `r² + 4 (|L| + r)²` added lines (`r` bounds the number of clauses of `F` reading `p`), and
which erases only clauses of `F` that the original erased or that read `p`. -/
theorem simulate_released_variable {S₀ : Pattern N → LitSubst N → Prop} {S : LitSubst N → Prop}
    {ok₀ : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {F : Finset (Pattern N)} {p : Fin N} (hS : ∀ A σ, S₀ A σ → ∀ b, S (tauW p b σ))
    {r : ℕ} (hr : (readers F p).card ≤ r)
    {G D : Finset (Pattern N)} {L : List (Pattern N)} (h : DelBud S₀ ok₀ F G L D) :
    ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)) (D' : Finset (Pattern N)),
      DelBud (fun _ => S) AnyOk F K L' D' ∧ L'.length ≤ r * r + 4 * (L.length + r) ^ 2 ∧
      (∀ Q, Q ∈ K ↔ InPhi p G Q) ∧ D' ⊆ D ∪ readers F p := by
  induction h with
  | start =>
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := release_start (fun _ => S) AnyOk F p hr
    exact ⟨K, L', D', h1, h2.trans (Nat.le_add_right _ _), h3,
      h4.trans subset_union_right⟩
  | sieve hd hs ih =>
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := ih
    simpa only [List.length_cons] using
      release_add hr hd (.sieve hd hs) (Or.inl hs) h1 h2 h3 h4
  | subst σ hσ hd hc ho ih =>
    obtain ⟨K, L', D', h1, h2, h3, h4⟩ := ih
    simpa only [List.length_cons] using
      release_add hr hd (.subst σ hσ hd hc ho) (Or.inr ⟨σ, hc, hS _ σ hσ⟩) h1 h2 h3 h4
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

/-- **The refutation form.** -/
theorem release_sim_refutes {S₀ : Pattern N → LitSubst N → Prop} {S : LitSubst N → Prop}
    {ok₀ : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {F : Finset (Pattern N)} {p : Fin N} (hS : ∀ A σ, S₀ A σ → ∀ b, S (tauW p b σ))
    {r : ℕ} (hr : (readers F p).card ≤ r)
    {G D : Finset (Pattern N)} {L : List (Pattern N)} (h : DelBud S₀ ok₀ F G L D)
    (hemp : Pattern.empty N ∈ G) :
    ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)) (D' : Finset (Pattern N)),
      DelBud (fun _ => S) AnyOk F K L' D' ∧ L'.length ≤ r * r + 4 * (L.length + r) ^ 2 ∧
      Pattern.empty N ∈ K ∧ D' ⊆ D ∪ readers F p := by
  obtain ⟨K, L', D', h1, h2, h3, h4⟩ := simulate_released_variable hS hr h
  exact ⟨K, L', D', h1, h2, (h3 _).mpr (Or.inl ⟨hemp, by simp [Pattern.empty]⟩), h4⟩

/-! ### Several variables -/

/-- The number of added lines after eliminating `k` variables, each read by at most `r` clauses
of the formula. -/
def blowR (r : ℕ) : ℕ → ℕ → ℕ
  | 0, ℓ => ℓ
  | k + 1, ℓ => r * r + 4 * (blowR r k ℓ + r) ^ 2

/-- **The product simulation for a list of variables of the formula.** The witnesses of the
resulting derivation fix every variable of the list; it erases only clauses of `F` that the
original erased or that read a variable of the list. -/
theorem release_many {S₀ : Pattern N → LitSubst N → Prop}
    {ok₀ : Finset (Pattern N) → Finset (Pattern N) → Pattern N → LitSubst N → Prop}
    {F : Finset (Pattern N)} {r : ℕ} :
    ∀ (qs : List (Fin N)), qs.Nodup → (∀ q ∈ qs, (readers F q).card ≤ r) →
      ∀ {G D : Finset (Pattern N)} {L : List (Pattern N)}, DelBud S₀ ok₀ F G L D →
      Pattern.empty N ∈ G →
      ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)) (D' : Finset (Pattern N)),
        DelBud (fun _ τ => ∀ q ∈ qs, FixP q τ) AnyOk F K L' D' ∧
        L'.length ≤ blowR r qs.length L.length ∧ Pattern.empty N ∈ K ∧
        ∀ Q ∈ D', Q ∈ D ∨ ∃ q ∈ qs, Q ∈ readers F q := by
  intro qs
  induction qs with
  | nil =>
    intro _ _ G D L h hemp
    exact ⟨G, L, D, (h.mono_witness (by simp)).mono_ok (fun _ _ _ _ _ _ => trivial),
      by simp [blowR], hemp, fun Q hQ => Or.inl hQ⟩
  | cons q qs ih =>
    intro hnd hr G D L h hemp
    obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨K1, L1, D1, h1, hl1, he1, hD1⟩ :=
      ih hnd' (fun q' hq' => hr q' (by simp [hq'])) h hemp
    obtain ⟨K2, L2, D2, h2, hl2, he2, hD2⟩ := release_sim_refutes
      (S := fun τ => ∀ q' ∈ q :: qs, FixP q' τ) (p := q)
      (fun _ σ hσ b q' hq' => by
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact tauW_self _ b σ
        · exact tauW_fix (hσ q' hq') (fun he => hq (he ▸ hq')))
      (hr q (by simp)) h1 he1
    refine ⟨K2, L2, D2, h2, hl2.trans ?_, he2, fun Q hQ => ?_⟩
    · simp only [List.length_cons, blowR]
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hl1 r) 2
      omega
    · rcases mem_union.mp (hD2 hQ) with h' | h'
      · rcases hD1 Q h' with h'' | ⟨q', hq', h''⟩
        · exact Or.inl h''
        · exact Or.inr ⟨q', by simp [hq'], h''⟩
      · exact Or.inr ⟨q, by simp, h'⟩

end Release

end Redundancy
