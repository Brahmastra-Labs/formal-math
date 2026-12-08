import Redundancy.Clausal.Basic

/-!
# Unit resolution and unit propagation

Unit resolution (`UnitRes`, Buss and Thapen's Definition 1.2) and unit propagation as a trail of set
literals (`Clausal.Propagate`) refute the same sets of clauses (`Clausal.up_iff_propagate`). The
lemmas convert RUP and Buss and Thapen's witness condition into the trail form used by the proofs.
-/

namespace Redundancy

variable {n : ℕ}

namespace UnitRes

/-- From a clause of `Γ` whose literals outside `S` are refuted by unit clauses of `Γ`, unit
resolution derives the clause minus those literals. -/
theorem erase_all {Γ : CNF n} {C : Clause n} (hC : UnitRes Γ C) :
    ∀ S : Finset (Lit n), (∀ l ∈ S, ({l.neg} : Clause n) ∈ Γ) → UnitRes Γ (C \ S) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simpa using hC
  | insert l S _ ih =>
    intro hS
    have h := ih fun l' hl' => hS l' (Finset.mem_insert_of_mem hl')
    by_cases hl : l ∈ C \ S
    · have hu : UnitRes Γ {l.neg} := .ax (hS l (Finset.mem_insert_self _ _))
      have h' := UnitRes.res l.neg hu h (by simpa [Lit.neg] using hl)
      have e : (C \ S).erase l.neg.neg = C \ insert l S := by
        ext l'
        simp only [Lit.neg, Bool.not_not, Prod.mk.eta, Finset.mem_erase, Finset.mem_sdiff,
          Finset.mem_insert, not_or]
        tauto
      rwa [e] at h'
    · have e : C \ insert l S = C \ S := by
        ext l'
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun e => hl ?_, h2⟩
          subst e
          exact Finset.mem_sdiff.mpr ⟨h1, h2⟩
      rwa [e]

/-- **Cut.** A derivation from `Γ ∪ {D}` and a derivation of `D` from `Γ` give a derivation from
`Γ`. -/
theorem cut {Γ : CNF n} {D : Clause n} (hD : UnitRes Γ D) {C : Clause n}
    (h : UnitRes (insert D Γ) C) : UnitRes Γ C := by
  induction h with
  | ax hC =>
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hD
    · exact .ax hC
  | res l _ _ hl ih₁ ih₂ => exact .res l ih₁ ih₂ hl

theorem mono {Γ Γ' : CNF n} (hΓ : Γ ⊆ Γ') {C : Clause n} (h : UnitRes Γ C) :
    UnitRes Γ' C := by
  induction h with
  | ax hC => exact .ax (hΓ hC)
  | res l _ _ hl ih₁ ih₂ => exact .res l ih₁ ih₂ hl

end UnitRes

namespace Clausal

theorem units_insert (l : Lit n) (a : Finset (Lit n)) :
    units (insert l a) = insert {l} (units a) := by
  simp [units, Finset.image_insert]

/-- **Unit propagation, read as unit resolution.** If propagation from the settings `a` reaches
a conflict on `Γ`, unit resolution refutes `Γ` together with the unit clauses of `a`. -/
theorem Propagate.unitResolution {Γ : CNF n} {a : Finset (Lit n)} (h : Propagate Γ a) :
    UnitRes (Γ ∪ units a) ∅ := by
  classical
  induction h with
  | @conflict a C hC hall =>
    have h := UnitRes.erase_all (Γ := Γ ∪ units a) (.ax (Finset.mem_union_left _ hC))
      C (fun l hl => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l.neg, hall l hl, rfl⟩))
    simpa using h
  | @unit a C l hC hl hall _ ih =>
    have hS : ∀ l' ∈ C.erase l, ({l'.neg} : Clause n) ∈ Γ ∪ units a := fun l' hl' =>
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨l'.neg, hall l' (Finset.mem_of_mem_erase hl') (Finset.ne_of_mem_erase hl'), rfl⟩)
    have h := UnitRes.erase_all (Γ := Γ ∪ units a) (.ax (Finset.mem_union_left _ hC))
      _ hS
    have e : C \ C.erase l = {l} := by
      ext l'
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hne
        exact h2 ⟨hne, h1⟩
      · rintro rfl
        exact ⟨hl, fun h => h.1 rfl⟩
    rw [e] at h
    refine UnitRes.cut h ?_
    rw [units_insert] at ih
    refine UnitRes.mono (fun D hD => ?_) ih
    simp only [Finset.mem_union, Finset.mem_insert] at hD ⊢
    tauto

theorem neg_neg (l : Lit n) : l.neg.neg = l := by simp [Lit.neg]

theorem Propagate.mono {Γ Γ' : CNF n} (hΓ : Γ ⊆ Γ') {a : Finset (Lit n)} (h : Propagate Γ a) :
    ∀ {a' : Finset (Lit n)}, a ⊆ a' → Propagate Γ' a' := by
  induction h with
  | conflict hC hall => exact fun ha => .conflict (hΓ hC) fun l hl => ha (hall l hl)
  | unit l hC hl hall _ ih =>
    exact fun ha => .unit l (hΓ hC) hl (fun l' h1 h2 => ha (hall l' h1 h2))
      (ih (Finset.insert_subset_insert _ ha))

/-- Every unit resolution refutation is found by propagation. -/
theorem propagate_of_up {Γ : CNF n} (h : UP Γ) : Propagate Γ ∅ := by
  -- every derived clause can be used by propagation like a clause of `Γ`
  have key : ∀ C : Clause n, UnitRes Γ C →
      (∀ a : Finset (Lit n), (∀ l ∈ C, l.neg ∈ a) → Propagate Γ a) ∧
      ∀ a : Finset (Lit n), ∀ l ∈ C, (∀ l' ∈ C, l' ≠ l → l'.neg ∈ a) →
        Propagate Γ (insert l a) → Propagate Γ a := by
    intro C hC
    induction hC with
    | ax hC =>
      exact ⟨fun a ha => .conflict hC ha, fun a l hl ha h => .unit l hC hl ha h⟩
    | @res C l _ _ hlC ihl ihC =>
      have hunit : ∀ a : Finset (Lit n), Propagate Γ (insert l a) → Propagate Γ a := fun a h =>
        ihl.2 a l (Finset.mem_singleton_self l)
          (fun l' h1 h2 => absurd (Finset.mem_singleton.mp h1) h2) h
      constructor
      · intro a ha
        refine hunit a (ihC.1 _ fun l' hl' => ?_)
        by_cases e : l' = l.neg
        · rw [e, neg_neg]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (ha l' (Finset.mem_erase.mpr ⟨e, hl'⟩))
      · intro a l₀ hl₀ ha h
        refine hunit a (ihC.2 _ l₀ (Finset.mem_of_mem_erase hl₀) (fun l' hl' hne => ?_) ?_)
        · by_cases e : l' = l.neg
          · rw [e, neg_neg]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (ha l' (Finset.mem_erase.mpr ⟨e, hl'⟩) hne)
        · exact h.mono le_rfl (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  exact (key ∅ h).1 ∅ (by simp)

/-- **Unit resolution and propagation refute the same sets.** -/
theorem up_iff_propagate {Γ : CNF n} : UP Γ ↔ Propagate Γ ∅ := by
  refine ⟨propagate_of_up, fun h => ?_⟩
  have := Propagate.unitResolution h
  simpa [units, UP] using this

theorem units_negate (C : Clause n) : units (negate C) = C.image fun l => {l.neg} := by
  rw [units, negate, Finset.image_image]
  rfl

/-- `Γ ⊢₁ C` as propagation from the unit clauses of `C̄`. -/
theorem rup_iff_propagate {Γ : CNF n} {C : Clause n} :
    RUP Γ C ↔ Propagate (Γ ∪ units (negate C)) ∅ := by
  rw [RUP, ← units_negate]
  exact up_iff_propagate

open Classical in
/-- **Buss and Thapen's witness condition, clause by clause**: `τ ⊨ C`, and every clause `D` of
`Γ` is satisfied by `τ` or `D|τ` follows from `Γ|α` by propagation. -/
theorem witness_iff_propagate {Γ : CNF n} {C : Clause n} {τ : Subst n} :
    Witness Γ C τ ↔ SubstSat τ C ∧ ∀ D ∈ Γ,
      SubstSat τ D ∨ Propagate (restrict (falsifier C) Γ ∪ units (negate (substClause τ D))) ∅ := by
  unfold Witness
  refine and_congr Iff.rfl ⟨fun h D hD => ?_, fun h E hE => ?_⟩
  · by_cases hs : SubstSat τ D
    · exact Or.inl hs
    · exact Or.inr (rup_iff_propagate.mp (h _ (Finset.mem_image.mpr
        ⟨D, Finset.mem_filter.mpr ⟨hD, hs⟩, rfl⟩)))
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hD, hs⟩ := Finset.mem_filter.mp hD
    exact rup_iff_propagate.mpr ((h D hD).resolve_left hs)

end Clausal

end Redundancy
