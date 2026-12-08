import Redundancy.Deletion.KeepInputSystems

/-!
# Set-blocked clauses and the systems on clauses

Set-blocked clauses (Yolcu and Heule), the generic derivations on clauses, deletion that keeps the
input subsumed, and their translation into the library's checked runs on faces. Shared by the
bridges of Theorems 1 to 4.
-/

namespace Redundancy.Systems

open Clausal Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.KeepInput

variable {n : ℕ}

/-! ### Set-blocked clauses -/

/-- **Yolcu–Heule, Definition 3.3.** `C` is set-blocked for the nonempty `L ⊆ C` with respect to
`Γ`: for every `D ∈ Γ` with `D ∩ L̄ ≠ ∅` and `D ∩ L = ∅`, the set `(C ∖ L) ∪ (D ∖ L̄)` is
tautological. -/
def SetBlockedFor (Γ : CNF n) (C : Clause n) (L : Finset (Lit n)) : Prop :=
  L.Nonempty ∧ L ⊆ C ∧ ∀ D ∈ Γ, (D ∩ negate L).Nonempty → D ∩ L = ∅ →
    Taut ((C \ L) ∪ (D \ negate L))

/-- `C` is a set-blocked clause with respect to `Γ`. -/
def SetBlocked (Γ : CNF n) (C : Clause n) : Prop := ∃ L, SetBlockedFor Γ C L

/-- **One step of the set-blocked clauses system**: `Γ ⊢₁ C`, or `C` is set-blocked. -/
def SBCInference (Γ : CNF n) (C : Clause n) : Prop := RUP Γ C ∨ SetBlocked Γ C

/-- The partial assignment that makes the literals of `L` true. -/
def litsPat (L : Finset (Lit n)) (h : ¬ Taut L) : Pattern n where
  fixed := L
  consistent i hi := h ⟨i, hi.1, hi.2⟩

/-- **A set-blocked line is a checked line**, with the witness "make the literals of `L` true",
a partial assignment on variables of the line. -/
theorem srCheck_of_setBlocked {Γ : CNF n} {A : Pattern n} (h : SetBlocked Γ (clauseOf A)) :
    ∃ σ, BTSPRWitness A σ ∧ SRCheck (pats Γ) A σ := by
  classical
  obtain ⟨L, hne, hLC, hbl⟩ := h
  have hLt : ¬ Taut L := fun ⟨x, h1, h2⟩ =>
    not_tautology_clauseOf A ⟨x, hLC h1, hLC h2⟩
  refine ⟨LitSubst.ofPattern (litsPat L hLt), ⟨litsPat L hLt, ?_, rfl⟩, ?_⟩
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨Lit.neg l, mem_clauseOf.mp (hLC hl), rfl⟩
  · intro P hP
    rw [kills_ofPattern_iff, pull_ofPattern_eq]
    by_cases h1 : ∃ l ∈ clauseOf P, l ∈ L
    · obtain ⟨l, hlP, hlL⟩ := h1
      refine Or.inl ⟨l.neg, mem_clauseOf.mp hlP, ?_⟩
      change (l.1, !!l.2) ∈ L
      rw [Bool.not_not]
      exact hlL
    · have h1' : ∀ l ∈ clauseOf P, l ∉ L := fun l hl hL => h1 ⟨l, hl, hL⟩
      rcases Finset.mem_insert.mp hP with rfl | hPΓ
      · obtain ⟨l, hl⟩ := hne
        exact (h1' l (hLC hl) hl).elim
      · right
        have hD : clauseOf P ∈ Γ := mem_pats.mp hPΓ
        by_cases h2 : ∃ l ∈ clauseOf P, l ∈ negate L
        · obtain ⟨l, hl, hl'⟩ := h2
          have hI : clauseOf P ∩ L = ∅ := Finset.eq_empty_of_forall_notMem fun l hl =>
            h1' l (Finset.mem_inter.mp hl).1 (Finset.mem_inter.mp hl).2
          obtain ⟨x, ht, hf⟩ := hbl _ hD ⟨l, Finset.mem_inter.mpr ⟨hl, hl'⟩⟩ hI
          rcases Finset.mem_union.mp ht with ht | ht <;>
            rcases Finset.mem_union.mp hf with hf | hf
          · exact (not_tautology_clauseOf A
              ⟨x, (Finset.mem_sdiff.mp ht).1, (Finset.mem_sdiff.mp hf).1⟩).elim
          · obtain ⟨htC, htL⟩ := Finset.mem_sdiff.mp ht
            obtain ⟨hfD, -⟩ := Finset.mem_sdiff.mp hf
            exact .clash x
              (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨mem_clauseOf.mp hfD, htL, h1' _ hfD⟩))
              (Finset.mem_union_left _ (mem_clauseOf.mp htC))
          · obtain ⟨htD, -⟩ := Finset.mem_sdiff.mp ht
            obtain ⟨hfC, hfL⟩ := Finset.mem_sdiff.mp hf
            exact .clash x (Finset.mem_union_left _ (mem_clauseOf.mp hfC))
              (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨mem_clauseOf.mp htD, h1' _ htD, hfL⟩))
          · exact (not_tautology_clauseOf P
              ⟨x, (Finset.mem_sdiff.mp ht).1, (Finset.mem_sdiff.mp hf).1⟩).elim
        · refine .conflict hPΓ fun ib hib => Finset.mem_union_right _ ?_
          have hn : Lit.neg ib ∈ clauseOf P :=
              mem_clauseOf.mpr (by rw [Clausal.neg_neg]; exact hib)
          have key : ∀ c, (ib.1, c) ∉ L := by
            intro c hc
            by_cases hcb : c = ib.2
            · subst hcb
              exact h2 ⟨Lit.neg ib, hn,
                  mem_negate.mpr (by rw [Clausal.neg_neg]; exact hc)⟩
            · have hc' : c = !ib.2 := by
                cases c <;> cases hb : ib.2 <;> simp_all
              subst hc'
              exact h1' _ hn hc
          exact Finset.mem_filter.mpr ⟨hib, key true, key false⟩

/-- An SBC step is a checked step with a witness of Buss and Thapen's SPR kind. -/
theorem sbcInference_check {Γ : CNF n} {A : Pattern n} (h : SBCInference Γ (clauseOf A)) :
    ∃ σ, BTSPRWitness A σ ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | h
  · exact ⟨LitSubst.id n, ⟨Pattern.empty n, by simp [Pattern.empty], ofPattern_empty.symm⟩,
      srCheck_id_of_rup h⟩
  · exact srCheck_of_setBlocked h

/-- A CNF without tautological clauses is the CNF of its faces. -/
theorem cnfOf_pats {Γ : CNF n} (hΓ : ∀ D ∈ Γ, ¬ Taut D) : cnfOf (pats Γ) = Γ := by
  ext D
  simp only [cnfOf, Finset.mem_image, mem_pats]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact hP
  · intro hD
    exact ⟨patOf D (hΓ D hD), by rwa [clauseOf_patOf], clauseOf_patOf _ _⟩

/-! ### Deletion that keeps the input subsumed -/

/-- **Every input clause stays subsumed.** Along the steps `E` from the current set `Γ`: after
every deletion, each clause of `F` contains a clause that is present. -/
def SubsumesInput (F : CNF n) : CNF n → List (DStep n) → Prop
  | _, [] => True
  | Γ, .add C :: E => SubsumesInput F (insert C Γ) E
  | Γ, .del C :: E => (∀ D ∈ F, ∃ D' ∈ Γ.erase C, D' ⊆ D) ∧ SubsumesInput F (Γ.erase C) E

/-- **A checked step stays checked when subsumed clauses are put back.** If every face of `B`
contains a face of `G`, a step checked against `G` is checked against `G ∪ B`. -/
theorem srCheck_union_of_subsumed {G B : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (hB : ∀ P ∈ B, ∃ Q ∈ G, Q.fixed ⊆ P.fixed) (h : SRCheck G A σ) : SRCheck (G ∪ B) A σ := by
  intro P hP
  have hmono : ∀ {s : Finset (Fin n × Bool)}, UnitRefutable G s → UnitRefutable (G ∪ B) s :=
    fun hs => hs.mono Finset.subset_union_left
  rcases Finset.mem_insert.mp hP with rfl | hP
  · exact (h _ (Finset.mem_insert_self _ _)).imp_right hmono
  rcases Finset.mem_union.mp hP with hP | hP
  · exact (h P (Finset.mem_insert_of_mem hP)).imp_right hmono
  · obtain ⟨Q, hQ, hQP⟩ := hB P hP
    rcases h Q (Finset.mem_insert_of_mem hQ) with hk | hu
    · obtain ⟨ib, hib, hσ⟩ := hk
      exact Or.inl ⟨ib, hQP hib, hσ⟩
    · refine Or.inr (hmono (hu.mono_set (Finset.union_subset_union_right ?_)))
      unfold LitSubst.pull
      exact Finset.biUnion_subset_biUnion_of_subset_left _ hQP

/-- **A refutation with deletion that keeps the input subsumed is a `DelKeep` derivation**,
addition for addition: the input faces are never erased, which keeps every step checked. -/
theorem delKeep_of_subsumesInput {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, S A σ ∧ SRCheck (pats Γ) A σ)
    {base : Finset (Pattern n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n) (L : List (Pattern n)),
      DelKeep S base (pats Γ ∪ base) L → (∀ P ∈ base, ∃ Q ∈ pats Γ, Q.fixed ⊆ P.fixed) →
      DRefutationOf I F Γ E → SubsumesInput (cnfOf base) Γ E →
      ∃ (G' : Finset (Pattern n)) (L' : List (Pattern n)), DelKeep S base G' L' ∧
        Pattern.empty n ∈ G' ∧ L'.length ≤ L.length + addCount E
  | [], Γ, L, hd, _, hE, _ => by
    refine ⟨_, L, hd, Finset.mem_union_left _ ?_, by simp [addCount]⟩
    rw [mem_pats, clauseOf_empty]
    exact hE
  | .add C :: E, Γ, L, hd, hinv, hE, hk => by
    obtain ⟨ht, -, hinf, hE'⟩ := hE
    have hinf' : I Γ (clauseOf (patOf C ht)) := by rwa [clauseOf_patOf]
    obtain ⟨σ, h1, h2⟩ := hI _ _ hinf'
    have hp : pats (insert C Γ) = insert (patOf C ht) (pats Γ) := by
      ext P
      rw [mem_pats, Finset.mem_insert, Finset.mem_insert, mem_pats]
      constructor
      · rintro (h | h)
        · exact Or.inl (clauseOf_injective (h.trans (clauseOf_patOf C ht).symm))
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (h ▸ clauseOf_patOf C ht)
        · exact Or.inr h
    have hd' : DelKeep S base (pats (insert C Γ) ∪ base) (patOf C ht :: L) := by
      rw [hp, Finset.insert_union]
      exact .subst σ h1 hd (srCheck_union_of_subsumed hinv h2)
    have hinv' : ∀ P ∈ base, ∃ Q ∈ pats (insert C Γ), Q.fixed ⊆ P.fixed := fun P hP => by
      obtain ⟨Q, hQ, hQP⟩ := hinv P hP
      exact ⟨Q, hp ▸ Finset.mem_insert_of_mem hQ, hQP⟩
    obtain ⟨G', L', h3, h4, h5⟩ := delKeep_of_subsumesInput hI E _ _ hd' hinv' hE' hk
    refine ⟨G', L', h3, h4, ?_⟩
    simp only [addCount, List.length_cons] at h5 ⊢
    omega
  | .del C :: E, Γ, L, hd, _, hE, hk => by
    classical
    obtain ⟨-, hE'⟩ := hE
    obtain ⟨hsub, hk'⟩ := hk
    have hinv' : ∀ P ∈ base, ∃ Q ∈ pats (Γ.erase C), Q.fixed ⊆ P.fixed := fun P hP => by
      obtain ⟨D', hD', hD'P⟩ := hsub (clauseOf P) (Finset.mem_image_of_mem _ hP)
      have ht : ¬ Taut D' := fun ⟨x, h1, h2⟩ =>
        not_tautology_clauseOf P ⟨x, hD'P h1, hD'P h2⟩
      refine ⟨patOf D' ht, by rwa [mem_pats, clauseOf_patOf], fun ib hib => ?_⟩
      have h1 : Lit.neg ib ∈ clauseOf P := hD'P (mem_negate.mp hib)
      have h2 := mem_clauseOf.mp h1
      rwa [Clausal.neg_neg] at h2
    have hd' : DelKeep S base (pats (Γ.erase C) ∪ base) L := by
      by_cases hC : ∃ P, clauseOf P = C ∧ P ∉ base
      · obtain ⟨P, rfl, hP⟩ := hC
        have hp : pats (Γ.erase (clauseOf P)) ∪ base = (pats Γ ∪ base).erase P := by
          ext Q
          simp only [Finset.mem_union, mem_pats, Finset.mem_erase, clauseOf_injective.ne_iff]
          constructor
          · rintro (⟨h1, h2⟩ | h)
            · exact ⟨h1, Or.inl h2⟩
            · exact ⟨fun e => hP (e ▸ h), Or.inr h⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h2
        rw [hp]
        exact .del P hd hP
      · have hp : pats (Γ.erase C) ∪ base = pats Γ ∪ base := by
          ext Q
          simp only [Finset.mem_union, mem_pats, Finset.mem_erase]
          constructor
          · rintro (⟨-, h⟩ | h)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · by_cases hQ : clauseOf Q = C
              · exact Or.inr (by_contra fun hb => hC ⟨Q, hQ, hb⟩)
              · exact Or.inl ⟨hQ, h⟩
            · exact Or.inr h
        rw [hp]
        exact hd
    obtain ⟨G', L', h3, h4, h5⟩ := delKeep_of_subsumesInput hI E _ _ hd' hinv' hE' hk'
    exact ⟨G', L', h3, h4, by simpa only [addCount] using h5⟩

/-- **Transfer of the lower bound with deletion of derived lines**, for any kind of step that is a
checked step: every refutation with deletion of `cnfOf G` that keeps the input subsumed makes
at least `2^b / 2` additions. -/
theorem keepLowerBound_transferOf_subsumed {I : CNF n → Clause n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, SRCheck (pats Γ) A σ)
    {G : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound G b)
    (E : List (DStep n)) (hE : DRefutationOf I (cnfOf G) (cnfOf G) E)
    (hk : SubsumesInput (cnfOf G) (cnfOf G) E) : 2 ^ b ≤ 2 * addCount E := by
  have hstart : DelKeep (fun _ _ => True) G (pats (cnfOf G) ∪ G) [] := by
    rw [pats_cnfOf, Finset.union_self]
    exact .start
  obtain ⟨G', L', h1, h2, h3⟩ := delKeep_of_subsumesInput (S := fun _ _ => True)
    (fun Γ A hA => (hI Γ A hA).imp fun _ hσ => ⟨trivial, hσ⟩) E _ [] hstart
    (fun P hP => ⟨P, by rwa [pats_cnfOf], subset_rfl⟩) hE hk
  have h4 := h G' L' h1 (refutes_of_mem h1 h2)
  simp only [List.length_nil, zero_add] at h3
  omega

/-- **The lower bound for Buss and Thapen's systems with deletion, when the input stays subsumed.**
-/
theorem keepLowerBound_transfer_subsumed {G : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound G b)
    (R : Rule) (E : List (DStep n)) (hE : DRefutation R (cnfOf G) E)
    (hk : SubsumesInput (cnfOf G) (cnfOf G) E) : 2 ^ b ≤ 2 * addCount E :=
  keepLowerBound_transferOf_subsumed
    (fun _ _ hA => (inference_wcls (R := R) hA).imp fun _ hσ => hσ.2) h E hE hk

/-- **The lower bound for the SBC system with deletion, when the input stays subsumed.** -/
theorem keepLowerBound_transfer_subsumed_sbc {G : Finset (Pattern n)} {b : ℕ}
    (h : KeepLowerBound G b)
    (E : List (DStep n)) (hE : DRefutationOf SBCInference (cnfOf G) (cnfOf G) E)
    (hk : SubsumesInput (cnfOf G) (cnfOf G) E) : 2 ^ b ≤ 2 * addCount E :=
  keepLowerBound_transferOf_subsumed
    (fun _ _ hA => (sbcInference_check hA).imp fun _ hσ => hσ.2) h E hE hk

end Redundancy.Systems
