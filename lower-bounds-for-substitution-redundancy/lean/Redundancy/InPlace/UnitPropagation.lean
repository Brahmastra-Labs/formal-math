import Redundancy.Systems.RulesDefs

/-!
# Fixpoints of unit propagation

Consistent sets of literals closed under unit propagation, and the characterisations of `Γ ⊢₁ ⊥` and
`Γ ⊢₁ C` by them. Used for Theorem 7 and Lemma 15.
-/

namespace Redundancy.SpareElimination

open Clausal Systems

variable {n : ℕ}

/-! ### Literals and tautologies -/

theorem neg_neg (l : Lit n) : l.neg.neg = l := by
  rcases l with ⟨x, b⟩
  simp [Lit.neg]

theorem neg_ne (l : Lit n) : l.neg ≠ l := by
  rcases l with ⟨x, b⟩
  simp [Lit.neg]

theorem neg_fst (l : Lit n) : l.neg.1 = l.1 := rfl

theorem neg_inj {l l' : Lit n} (h : l.neg = l'.neg) : l = l' := by
  rw [← neg_neg l, h, neg_neg]

theorem eq_or_eq_neg {l q : Lit n} (h : l.1 = q.1) : l = q ∨ l = q.neg := by
  rcases l with ⟨x, b⟩
  rcases q with ⟨y, c⟩
  simp only [Lit.neg] at *
  subst h
  cases b <;> cases c <;> simp

theorem taut_iff {C : Clause n} : Taut C ↔ ∃ l, l ∈ C ∧ l.neg ∈ C := by
  constructor
  · rintro ⟨x, h1, h2⟩
    exact ⟨(x, true), h1, h2⟩
  · rintro ⟨⟨x, b⟩, h1, h2⟩
    cases b
    · exact ⟨x, h2, h1⟩
    · exact ⟨x, h1, h2⟩

theorem taut_mono {C D : Clause n} (h : C ⊆ D) (hC : Taut C) : Taut D := by
  obtain ⟨x, h1, h2⟩ := hC
  exact ⟨x, h h1, h h2⟩

/-- A tautology stays one when a literal whose negation is absent is removed. -/
theorem taut_erase {C : Clause n} {q : Lit n} (hC : Taut C) (hq : q.neg ∉ C) :
    Taut (C.erase q) := by
  obtain ⟨l, h1, h2⟩ := taut_iff.mp hC
  refine taut_iff.mpr ⟨l, Finset.mem_erase.mpr ⟨?_, h1⟩, Finset.mem_erase.mpr ⟨?_, h2⟩⟩
  · rintro rfl
    exact hq h2
  · intro h
    rw [← h, neg_neg] at hq
    exact hq h1

theorem not_taut_insert {C : Clause n} {l : Lit n} (hC : ¬ Taut C) (hl : l.neg ∉ C) :
    ¬ Taut (insert l C) := by
  intro h
  obtain ⟨m, h1, h2⟩ := taut_iff.mp h
  rcases Finset.mem_insert.mp h1 with rfl | h1
  · rcases Finset.mem_insert.mp h2 with h2 | h2
    · exact neg_ne _ h2
    · exact hl h2
  · rcases Finset.mem_insert.mp h2 with h2 | h2
    · rw [← h2, neg_neg] at hl
      exact hl h1
    · exact hC (taut_iff.mpr ⟨m, h1, h2⟩)

/-! ### Fixpoints of unit propagation -/

/-- The clause `C` has a literal true in `b`, or two literals that are not false in `b`. -/
def Live (b : Finset (Lit n)) (C : Clause n) : Prop :=
  (∃ l ∈ C, l ∈ b) ∨ ∃ l ∈ C, ∃ l' ∈ C, l ≠ l' ∧ l.neg ∉ b ∧ l'.neg ∉ b

/-- No literal is both true and false. -/
def Cons (b : Finset (Lit n)) : Prop := ∀ l ∈ b, l.neg ∉ b

/-- A consistent set of literals on which unit propagation on `Γ` is stuck without conflict. -/
def Model (Γ : CNF n) (b : Finset (Lit n)) : Prop := Cons b ∧ ∀ C ∈ Γ, Live b C

theorem Live.unit {b : Finset (Lit n)} {C : Clause n} (h : Live b C) (hb : Cons b) {l : Lit n}
    (hl : ∀ l' ∈ C, l' ≠ l → l'.neg ∈ b) : l ∈ C ∧ l ∈ b := by
  rcases h with ⟨l₀, h0, h0b⟩ | ⟨l₁, h1, l₂, h2, hne, hn1, hn2⟩
  · by_cases e : l₀ = l
    · subst e
      exact ⟨h0, h0b⟩
    · exact absurd (hl l₀ h0 e) (hb l₀ h0b)
  · by_cases e : l₁ = l
    · subst e
      exact absurd (hl l₂ h2 (Ne.symm hne)) hn2
    · exact absurd (hl l₁ h1 e) hn1

theorem Live.not_all_false {b : Finset (Lit n)} {C : Clause n} (h : Live b C) (hb : Cons b) :
    ¬ ∀ l ∈ C, l.neg ∈ b := by
  intro hall
  rcases h with ⟨l₀, h0, h0b⟩ | ⟨l₁, h1, -, -, -, hn1, -⟩
  · exact hb l₀ h0b (hall l₀ h0)
  · exact hn1 (hall l₁ h1)

theorem live_of_taut {b : Finset (Lit n)} {C : Clause n} (hC : Taut C) :
    Live b C := by
  obtain ⟨l, h1, h2⟩ := taut_iff.mp hC
  by_cases e1 : l ∈ b
  · exact Or.inl ⟨l, h1, e1⟩
  · by_cases e2 : l.neg ∈ b
    · exact Or.inl ⟨l.neg, h2, e2⟩
    · exact Or.inr ⟨l, h1, l.neg, h2, (neg_ne l).symm, e2, by rwa [neg_neg]⟩

/-- `Live` only depends on the values of the literals of the clause. -/
theorem live_congr {b b' : Finset (Lit n)} {C : Clause n}
    (h : ∀ l ∈ C, (l ∈ b → l ∈ b') ∧ (l.neg ∈ b' → l.neg ∈ b)) (hl : Live b C) : Live b' C := by
  rcases hl with ⟨l₀, h0, h0b⟩ | ⟨l₁, h1, l₂, h2, hne, hn1, hn2⟩
  · exact Or.inl ⟨l₀, h0, (h l₀ h0).1 h0b⟩
  · exact Or.inr ⟨l₁, h1, l₂, h2, hne, fun e => hn1 ((h l₁ h1).2 e), fun e => hn2 ((h l₂ h2).2 e)⟩

theorem Model.mono {Γ Γ' : CNF n} {b : Finset (Lit n)} (h : Γ ⊆ Γ') (hm : Model Γ' b) :
    Model Γ b := ⟨hm.1, fun C hC => hm.2 C (h hC)⟩

theorem Model.unit {Γ : CNF n} {b : Finset (Lit n)} (hm : Model Γ b) {C : Clause n} (hC : C ∈ Γ)
    {l : Lit n} (hl : ∀ l' ∈ C, l' ≠ l → l'.neg ∈ b) : l ∈ b := ((hm.2 C hC).unit hm.1 hl).2

theorem Model.not_all_false {Γ : CNF n} {b : Finset (Lit n)} (hm : Model Γ b) {C : Clause n}
    (hC : C ∈ Γ) : ¬ ∀ l ∈ C, l.neg ∈ b := (hm.2 C hC).not_all_false hm.1

theorem not_propagate {Γ : CNF n} {b : Finset (Lit n)} (hm : Model Γ b) :
    ∀ {a : Finset (Lit n)}, Propagate Γ a → a ⊆ b → False := by
  intro a h
  induction h with
  | conflict hC hall => exact fun hab => hm.not_all_false hC fun l hl => hab (hall l hl)
  | unit l hC _ hall _ ih =>
    exact fun hab => ih (Finset.insert_subset (hm.unit hC fun l' h1 h2 => hab (hall l' h1 h2)) hab)

theorem exists_model {Γ : CNF n} : ∀ (k : ℕ) (a : Finset (Lit n)),
    (Finset.univ \ a).card = k → Cons a → ¬ Propagate Γ a → ∃ b, a ⊆ b ∧ Model Γ b := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk ha hp
    by_cases hall : ∀ C ∈ Γ, Live a C
    · exact ⟨a, subset_rfl, ha, hall⟩
    · push Not at hall
      obtain ⟨C, hC, hnl⟩ := hall
      by_cases hf : ∀ l ∈ C, l.neg ∈ a
      · exact absurd (Propagate.conflict hC hf) hp
      · push Not at hf
        obtain ⟨l, hl, hln⟩ := hf
        have hothers : ∀ l' ∈ C, l' ≠ l → l'.neg ∈ a := by
          intro l' hl' hne
          by_contra hc
          exact hnl (Or.inr ⟨l', hl', l, hl, hne, hc, hln⟩)
        have hla : l ∉ a := fun h => hnl (Or.inl ⟨l, hl, h⟩)
        have hp' : ¬ Propagate Γ (insert l a) := fun h => hp (Propagate.unit l hC hl hothers h)
        have hcons : Cons (insert l a) := by
          intro m hm hmn
          rcases Finset.mem_insert.mp hm with rfl | hm
          · rcases Finset.mem_insert.mp hmn with e | e
            · exact neg_ne _ e
            · exact hln e
          · rcases Finset.mem_insert.mp hmn with e | e
            · rw [← e, neg_neg] at hln
              exact hln hm
            · exact ha m hm e
        have hlt : (Finset.univ \ insert l a).card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨l, ?_, ?_⟩)
          · exact Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert l a)
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hla⟩
          · simp
        obtain ⟨b, hb, hm⟩ := ih _ hlt (insert l a) rfl hcons hp'
        exact ⟨b, (Finset.subset_insert l a).trans hb, hm⟩

/-- **`Γ ⊢₁ ⊥` iff unit propagation has no conflict-free fixpoint.** -/
theorem upRefutes_iff {Γ : CNF n} : UP Γ ↔ ¬ ∃ b, Model Γ b := by
  rw [Clausal.up_iff_propagate]
  constructor
  · rintro h ⟨b, hb⟩
    exact not_propagate hb h (Finset.empty_subset b)
  · intro h
    by_contra hp
    obtain ⟨b, -, hb⟩ := exists_model _ ∅ rfl (fun l hl => absurd hl (Finset.notMem_empty l)) hp
    exact h ⟨b, hb⟩

/-- **`Γ ⊢₁ C` iff every fixpoint of `Γ` leaves a literal of `C` not false.** -/
theorem rup_iff {Γ : CNF n} {C : Clause n} :
    RUP Γ C ↔ ∀ b, Model Γ b → ∃ l ∈ C, l.neg ∉ b := by
  have key : ∀ b, Model (Γ ∪ units (negate C)) b ↔ Model Γ b ∧ ∀ l ∈ C, l.neg ∈ b := by
    intro b
    constructor
    · intro hm
      refine ⟨hm.mono Finset.subset_union_left, fun l hl => ?_⟩
      have hmem : ({l.neg} : Clause n) ∈ Γ ∪ units (negate C) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hl))
      exact hm.unit hmem (l := l.neg) fun l' h1 h2 => absurd (Finset.mem_singleton.mp h1) h2
    · rintro ⟨hm, hall⟩
      refine ⟨hm.1, fun D hD => ?_⟩
      rcases Finset.mem_union.mp hD with hD | hD
      · exact hm.2 D hD
      · obtain ⟨m, hm', rfl⟩ := Finset.mem_image.mp hD
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm'
        exact Or.inl ⟨l.neg, Finset.mem_singleton_self _, hall l hl⟩
  rw [Clausal.rup_iff_propagate, ← Clausal.up_iff_propagate, upRefutes_iff]
  constructor
  · intro h b hb
    by_contra hc
    push Not at hc
    exact h ⟨b, (key b).mpr ⟨hb, hc⟩⟩
  · rintro h ⟨b, hb⟩
    obtain ⟨hb, hall⟩ := (key b).mp hb
    obtain ⟨l, hl, hn⟩ := h b hb
    exact hn (hall l hl)

theorem rup_mono {Γ Γ' : CNF n} {C : Clause n} (h : Γ ⊆ Γ') (hr : RUP Γ C) : RUP Γ' C :=
  rup_iff.mpr fun b hb => rup_iff.mp hr b (hb.mono h)

/-- A clause that contains a present clause is RUP. -/
theorem rup_of_subset {Γ : CNF n} {C D : Clause n} (hD : D ∈ Γ) (h : D ⊆ C) : RUP Γ C := by
  refine rup_iff.mpr fun b hb => ?_
  by_contra hc
  push Not at hc
  exact hb.not_all_false hD fun l hl => hc l (h hl)

/-! ### Runs -/

/-- **A run with deletion.** From `Γ`, the steps `E` (oldest first) lead to `Γ'`: an added
clause is not tautological, has its variables in `V`, and is inferred from the current set by
`I`; a deleted clause is present. -/
def Run (I : CNF n → Clause n → Prop) (V : Fin n → Prop) :
    CNF n → List (DStep n) → CNF n → Prop
  | Γ, [], Γ' => Γ = Γ'
  | Γ, .add C :: E, Γ' => ¬ Taut C ∧ (∀ l ∈ C, V l.1) ∧ I Γ C ∧ Run I V (insert C Γ) E Γ'
  | Γ, .del C :: E, Γ' => C ∈ Γ ∧ Run I V (Γ.erase C) E Γ'

/-- **Buss and Thapen's refutations with deletion are the runs that reach the empty clause.** -/
theorem dRefutationOf_iff {I : CNF n → Clause n → Prop} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n),
      DRefutationOf I F Γ E ↔ ∃ Γ', Run I (Occurs F) Γ E Γ' ∧ (∅ : Clause n) ∈ Γ' := by
  intro E
  induction E with
  | nil =>
    intro Γ
    constructor
    · exact fun h => ⟨Γ, rfl, h⟩
    · rintro ⟨Γ', rfl, h⟩
      exact h
  | cons s E ih =>
    intro Γ
    cases s with
    | add C =>
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨Γ', h5, h6⟩ := (ih _).mp h4
        exact ⟨Γ', ⟨h1, h2, h3, h5⟩, h6⟩
      · rintro ⟨Γ', ⟨h1, h2, h3, h5⟩, h6⟩
        exact ⟨h1, h2, h3, (ih _).mpr ⟨Γ', h5, h6⟩⟩
    | del C =>
      constructor
      · rintro ⟨h1, h4⟩
        obtain ⟨Γ', h5, h6⟩ := (ih _).mp h4
        exact ⟨Γ', ⟨h1, h5⟩, h6⟩
      · rintro ⟨Γ', ⟨h1, h5⟩, h6⟩
        exact ⟨h1, (ih _).mpr ⟨Γ', h5, h6⟩⟩

variable {I : CNF n → Clause n → Prop} {V : Fin n → Prop}

theorem run_append : ∀ {E₁ : List (DStep n)} {Γ Γ₁ Γ₂ : CNF n} {E₂ : List (DStep n)},
    Run I V Γ E₁ Γ₁ → Run I V Γ₁ E₂ Γ₂ → Run I V Γ (E₁ ++ E₂) Γ₂ := by
  intro E₁
  induction E₁ with
  | nil =>
    rintro Γ Γ₁ Γ₂ E₂ rfl h2
    exact h2
  | cons s E ih =>
    intro Γ Γ₁ Γ₂ E₂ h1 h2
    cases s with
    | add C => exact ⟨h1.1, h1.2.1, h1.2.2.1, ih h1.2.2.2 h2⟩
    | del C => exact ⟨h1.1, ih h1.2 h2⟩

theorem run_mono {I' : CNF n → Clause n → Prop} {V' : Fin n → Prop}
    (hI : ∀ Γ C, ¬ Taut C → I Γ C → I' Γ C) (hV : ∀ x, V x → V' x) :
    ∀ {E : List (DStep n)} {Γ Γ' : CNF n}, Run I V Γ E Γ' → Run I' V' Γ E Γ' := by
  intro E
  induction E with
  | nil => exact fun h => h
  | cons s E ih =>
    intro Γ Γ' h
    cases s with
    | add C => exact ⟨h.1, fun l hl => hV _ (h.2.1 l hl), hI _ _ h.1 h.2.2.1, ih h.2.2.2⟩
    | del C => exact ⟨h.1, ih h.2⟩

/-- Adding a list of clauses, each of which is inferred from every intermediate set. -/
theorem run_adds : ∀ (L : List (Clause n)) (Γ : CNF n),
    (∀ C ∈ L, ∀ Γ', Γ ⊆ Γ' → Γ' ⊆ Γ ∪ L.toFinset →
      ¬ Taut C ∧ (∀ l ∈ C, V l.1) ∧ I Γ' C) →
    Run I V Γ (L.map .add) (Γ ∪ L.toFinset) := by
  intro L
  induction L with
  | nil =>
    intro Γ _
    show Γ = _
    simp
  | cons C L ih =>
    intro Γ h
    obtain ⟨h1, h2, h3⟩ := h C List.mem_cons_self Γ subset_rfl Finset.subset_union_left
    refine ⟨h1, h2, h3, ?_⟩
    have e : Γ ∪ (C :: L).toFinset = insert C Γ ∪ L.toFinset := by
      ext D
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    refine ih _ fun C' hC' Γ' h1 h2 => h C' (List.mem_cons_of_mem _ hC') Γ'
      ((Finset.subset_insert _ _).trans h1) ?_
    rw [e]
    exact h2

/-- Adding a finite set of clauses. -/
theorem run_adds_finset (S : Finset (Clause n)) (Γ : CNF n)
    (h : ∀ C ∈ S, ∀ Γ', Γ ⊆ Γ' → Γ' ⊆ Γ ∪ S →
      ¬ Taut C ∧ (∀ l ∈ C, V l.1) ∧ I Γ' C) :
    ∃ E, Run I V Γ E (Γ ∪ S) ∧ E.length = S.card := by
  refine ⟨S.toList.map .add, ?_, by simp⟩
  have := run_adds (I := I) (V := V) S.toList Γ (by
    intro C hC Γ' h1 h2
    rw [Finset.toList_toFinset] at h2
    exact h C (Finset.mem_toList.mp hC) Γ' h1 h2)
  rwa [Finset.toList_toFinset] at this

theorem run_dels : ∀ (L : List (Clause n)) (Γ : CNF n), L.Nodup → (∀ C ∈ L, C ∈ Γ) →
    Run I V Γ (L.map .del) (Γ \ L.toFinset) := by
  intro L
  induction L with
  | nil =>
    intro Γ _ _
    show Γ = _
    simp
  | cons C L ih =>
    intro Γ hnd h
    obtain ⟨hC, hnd⟩ := List.nodup_cons.mp hnd
    refine ⟨h C List.mem_cons_self, ?_⟩
    have e : Γ \ (C :: L).toFinset = Γ.erase C \ L.toFinset := by
      ext D
      simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [e]
    refine ih _ hnd fun C' hC' => Finset.mem_erase.mpr ⟨?_, h C' (List.mem_cons_of_mem _ hC')⟩
    rintro rfl
    exact hC hC'

/-- Deleting a finite set of present clauses. -/
theorem run_dels_finset (S : Finset (Clause n)) (Γ : CNF n) (h : S ⊆ Γ) :
    ∃ E, Run I V Γ E (Γ \ S) ∧ E.length = S.card := by
  refine ⟨S.toList.map .del, ?_, by simp⟩
  have := run_dels (I := I) (V := V) S.toList Γ S.nodup_toList
    fun C hC => h (Finset.mem_toList.mp hC)
  rwa [Finset.toList_toFinset] at this

/-- **Step-by-step simulation.** If every addition and every deletion of the source system, at a
set of fewer than `M` clauses (at most `M` for deletions) satisfying the invariant `P`, is
matched by at most `c` steps of the target system between the images under `φ`, then a run of
the source from `Γ` with `|Γ| + |E| ≤ M` is matched by a run of at most `|E| · c` steps. -/
theorem sim {n' : ℕ} {I' : CNF n' → Clause n' → Prop} {V' : Fin n' → Prop}
    (φ : CNF n → CNF n') (P : CNF n → Prop) (M c : ℕ)
    (hadd : ∀ Γ C, P Γ → Γ.card < M → ¬ Taut C → (∀ l ∈ C, V l.1) → I Γ C →
      P (insert C Γ) ∧ ∃ E', Run I' V' (φ Γ) E' (φ (insert C Γ)) ∧ E'.length ≤ c)
    (hdel : ∀ Γ C, P Γ → Γ.card ≤ M → C ∈ Γ →
      P (Γ.erase C) ∧ ∃ E', Run I' V' (φ Γ) E' (φ (Γ.erase C)) ∧ E'.length ≤ c) :
    ∀ (E : List (DStep n)) (Γ Γ' : CNF n), P Γ → Γ.card + E.length ≤ M → Run I V Γ E Γ' →
      P Γ' ∧ ∃ E', Run I' V' (φ Γ) E' (φ Γ') ∧ E'.length ≤ E.length * c := by
  intro E
  induction E with
  | nil =>
    rintro Γ Γ' hP - rfl
    exact ⟨hP, [], rfl, by simp⟩
  | cons s E ih =>
    intro Γ Γ' hP hM h
    rw [List.length_cons] at hM
    cases s with
    | add C =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨hP', E₁, hE₁, hl₁⟩ := hadd Γ C hP (by omega) h1 h2 h3
      have hc : (insert C Γ).card + E.length ≤ M := by
        have := Finset.card_insert_le C Γ
        omega
      obtain ⟨hP'', E₂, hE₂, hl₂⟩ := ih _ Γ' hP' hc h4
      refine ⟨hP'', E₁ ++ E₂, run_append hE₁ hE₂, ?_⟩
      rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | del C =>
      obtain ⟨h1, h4⟩ := h
      obtain ⟨hP', E₁, hE₁, hl₁⟩ := hdel Γ C hP (by omega) h1
      have hc : (Γ.erase C).card + E.length ≤ M := by
        have := Finset.card_erase_le (s := Γ) (a := C)
        omega
      obtain ⟨hP'', E₂, hE₂, hl₂⟩ := ih _ Γ' hP' hc h4
      refine ⟨hP'', E₁ ++ E₂, run_append hE₁ hE₂, ?_⟩
      rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-! ### Invariants -/

/-- No clause of `Γ` is tautological. -/
def TautFree (Γ : CNF n) : Prop := ∀ D ∈ Γ, ¬ Taut D

/-- Every variable of `Γ` satisfies `V`. -/
def VarsIn (V : Fin n → Prop) (Γ : CNF n) : Prop := ∀ D ∈ Γ, ∀ l ∈ D, V l.1

theorem TautFree.insert {Γ : CNF n} {C : Clause n} (h : TautFree Γ) (hC : ¬ Taut C) :
    TautFree (insert C Γ) := by
  intro D hD
  rcases Finset.mem_insert.mp hD with rfl | hD
  · exact hC
  · exact h D hD

theorem VarsIn.insert {Γ : CNF n} {C : Clause n} (h : VarsIn V Γ) (hC : ∀ l ∈ C, V l.1) :
    VarsIn V (insert C Γ) := by
  intro D hD
  rcases Finset.mem_insert.mp hD with rfl | hD
  · exact hC
  · exact h D hD

theorem varsIn_occurs (F : CNF n) : VarsIn (Occurs F) F :=
  fun D hD l hl => ⟨D, hD, l.2, hl⟩

theorem card_clause_le (C : Clause n) : C.card ≤ 2 * n := by
  have := Finset.card_le_univ C
  simpa [Nat.mul_comm] using this

end Redundancy.SpareElimination
