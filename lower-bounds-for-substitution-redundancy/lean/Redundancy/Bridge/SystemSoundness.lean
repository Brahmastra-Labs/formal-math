import Statement

/-!
# Soundness of the comparison systems

`LKSound`, `ERSound` and `TreeResLinSound` of `Statement.lean`: the sequent calculus, textbook
extended resolution and tree-like Res(⊕) of `Definitions/` refute only unsatisfiable formulas.
The proofs use the definitions only.

* **LK.** A formula is evaluated by its connectives (`lkVal`), negation by De Morgan's laws
  inverts the value, and a sequent is read as the disjunction of its members. By induction along
  the proof, every sequent holds at every assignment satisfying `F`; the empty sequent holds at
  none.
* **Extended resolution.** An extension `z ↔ (a ∧ b)` needs `z` to occur in no present clause and
  to differ from the variables of `a` and `b`, so setting `z` to the value of `a ∧ b` keeps every
  present clause satisfied and satisfies the three new clauses. Resolvents of satisfied clauses
  are satisfied. The empty clause is not.
* **Tree-like Res(⊕).** The leaves are satisfied, semantic weakening preserves truth, and in the
  resolution rule an equation and its negation cannot both hold.
-/

namespace Redundancy


open Finset

variable {n : ℕ}

/-! ### LK -/

namespace SystemSoundness

/-- The value of an LK formula under an assignment. -/
def lkVal (v : Fin n → Bool) : LKFm n → Bool
  | .lit l => v l.1 == l.2
  | .and As => (As.map (lkVal v)).all id
  | .or As => (As.map (lkVal v)).any id

theorem lkVal_neg (v : Fin n → Bool) : ∀ A : LKFm n, lkVal v A.neg = !lkVal v A
  | .lit l => by
    simp only [LKFm.neg, lkVal, Lit.neg]
    cases v l.1 <;> cases l.2 <;> rfl
  | .and As => by
    simp only [LKFm.neg, lkVal, List.map_map]
    rw [List.map_congr_left fun A _ => show (lkVal v ∘ LKFm.neg) A = (not ∘ lkVal v) A from
      lkVal_neg v A]
    simp only [List.any_map, List.all_map, Function.comp_def, id]
    induction As with
    | nil => rfl
    | cons A As ih => simp only [List.any_cons, List.all_cons, ih, Bool.not_and]
  | .or As => by
    simp only [LKFm.neg, lkVal, List.map_map]
    rw [List.map_congr_left fun A _ => show (lkVal v ∘ LKFm.neg) A = (not ∘ lkVal v) A from
      lkVal_neg v A]
    simp only [List.any_map, List.all_map, Function.comp_def, id]
    induction As with
    | nil => rfl
    | cons A As ih => simp only [List.any_cons, List.all_cons, ih, Bool.not_or]

/-- The sequent is true under `v`: one of its members is. -/
def SeqTrue (v : Fin n → Bool) (Γ : Sequent n) : Prop := ∃ A ∈ Γ, lkVal v A = true

theorem lkProof_true {F : CNF n} {v : Fin n → Bool} (hv : ∀ C ∈ F, Satisfies v C) :
    ∀ {L : List (Sequent n)}, LKProof F L → ∀ Γ ∈ L, SeqTrue v Γ := by
  intro L hL
  induction hL with
  | nil => intro Γ h; simp at h
  | @cons Γ L _ hr ih =>
    intro Γ' hΓ'
    rcases List.mem_cons.mp hΓ' with rfl | hΓ'
    · cases hr with
      | clause C hC hiff =>
        obtain ⟨l, hl, hvl⟩ := hv C hC
        exact ⟨.lit l, (hiff _).mpr ⟨l, hl, rfl⟩, by simp [lkVal, hvl]⟩
      | em x hs =>
        cases hx : v x
        · exact ⟨.lit (x, false), (hs _).mpr (by simp), by simp [lkVal, hx]⟩
        · exact ⟨.lit (x, true), (hs _).mpr (by simp), by simp [lkVal, hx]⟩
      | top hs => exact ⟨.and [], (hs _).mpr (by simp), by simp [lkVal]⟩
      | weak Δ hΔ hsub =>
        obtain ⟨A, hA, hvA⟩ := ih Δ hΔ
        exact ⟨A, hsub A hA, hvA⟩
      | orI Δ Θ A As hΔ hs hA hs' =>
        obtain ⟨B, hB, hvB⟩ := ih Δ hΔ
        rcases List.mem_cons.mp ((hs B).mp hB) with rfl | hB'
        · refine ⟨.or As, (hs' _).mpr (by simp), ?_⟩
          simp only [lkVal, List.any_map, List.any_eq_true, Function.comp_apply, id]
          exact ⟨B, hA, hvB⟩
        · exact ⟨B, (hs' _).mpr (List.mem_cons_of_mem _ hB'), hvB⟩
      | andI Δ₁ Δ₂ Θ₁ Θ₂ A As h₁ h₂ hs₁ hs₂ hs =>
        obtain ⟨B₁, hB₁, hv₁⟩ := ih Δ₁ h₁
        obtain ⟨B₂, hB₂, hv₂⟩ := ih Δ₂ h₂
        rcases List.mem_cons.mp ((hs₁ B₁).mp hB₁) with rfl | hB₁'
        · rcases List.mem_cons.mp ((hs₂ B₂).mp hB₂) with rfl | hB₂'
          · refine ⟨.and (B₁ :: As), (hs _).mpr (by simp), ?_⟩
            simp only [lkVal, List.all_map, List.all_eq_true, Function.comp_apply, id] at hv₂ ⊢
            intro C hC
            rcases List.mem_cons.mp hC with rfl | hC
            · exact hv₁
            · exact hv₂ C hC
          · exact ⟨B₂, (hs _).mpr (by simp [hB₂']), hv₂⟩
        · exact ⟨B₁, (hs _).mpr (by simp [hB₁']), hv₁⟩
      | cut Δ₁ Δ₂ Θ₁ Θ₂ A h₁ h₂ hs₁ hs₂ hs =>
        obtain ⟨B₁, hB₁, hv₁⟩ := ih Δ₁ h₁
        obtain ⟨B₂, hB₂, hv₂⟩ := ih Δ₂ h₂
        rcases List.mem_cons.mp ((hs₁ B₁).mp hB₁) with rfl | hB₁'
        · rcases List.mem_cons.mp ((hs₂ B₂).mp hB₂) with rfl | hB₂'
          · rw [lkVal_neg, hv₁] at hv₂
            exact absurd hv₂ (by decide)
          · exact ⟨B₂, (hs _).mpr (by simp [hB₂']), hv₂⟩
        · exact ⟨B₁, (hs _).mpr (by simp [hB₁']), hv₁⟩
    · exact ih Γ' hΓ'

end SystemSoundness

/-- **LK is sound**: every sequent of a proof from `F` holds at every assignment satisfying `F`,
and the empty sequent holds at none. -/
theorem Bridge.lkSound : LKSound := by
  intro n F L ⟨hL, hnil⟩ v
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  obtain ⟨A, hA, -⟩ := SystemSoundness.lkProof_true h hL [] hnil
  simp at hA

/-! ### Extended resolution -/

namespace SystemSoundness

theorem er_sound_aux {N : ℕ} : ∀ (E : List (ERStep N)) (Γ : CNF N) (w : Fin N → Bool),
    (∀ C ∈ Γ, Satisfies w C) → ¬ ERRefutes Γ E
  | [], Γ, w, hw, h => by
    obtain ⟨l, hl, -⟩ := hw ∅ h
    simp at hl
  | .line A :: E, Γ, w, hw, h => by
    obtain ⟨-, ⟨x, C₀, h₀, C₁, h₁, hx₀, hx₁, rfl⟩, hE⟩ := h
    refine er_sound_aux E _ w ?_ hE
    intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · cases hx : w x
      · obtain ⟨l, hl, hwl⟩ := hw C₀ h₀
        refine ⟨l, mem_union_left _ (mem_erase.mpr ⟨?_, hl⟩), hwl⟩
        rintro rfl
        simp [hx] at hwl
      · obtain ⟨l, hl, hwl⟩ := hw C₁ h₁
        refine ⟨l, mem_union_right _ (mem_erase.mpr ⟨?_, hl⟩), hwl⟩
        rintro rfl
        simp [hx] at hwl
    · exact hw C hC
  | .ext z a b :: E, Γ, w, hw, h => by
    obtain ⟨ha, hb, -, hz, hE⟩ := h
    refine er_sound_aux E _ (Function.update w z ((w a.1 == a.2) && (w b.1 == b.2))) ?_ hE
    have hwa : Function.update w z ((w a.1 == a.2) && (w b.1 == b.2)) a.1 = w a.1 :=
      Function.update_of_ne ha _ _
    have hwb : Function.update w z ((w a.1 == a.2) && (w b.1 == b.2)) b.1 = w b.1 :=
      Function.update_of_ne hb _ _
    intro C hC
    rcases mem_union.mp hC with hC | hC
    · obtain ⟨l, hl, hwl⟩ := hw C hC
      exact ⟨l, hl, by rw [Function.update_of_ne (hz C hC l hl)]; exact hwl⟩
    · simp only [mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · by_cases h1 : w a.1 = a.2
        · exact ⟨a, by simp, by rw [hwa, h1]⟩
        · exact ⟨(z, false), by simp, by simp [h1]⟩
      · by_cases h1 : w b.1 = b.2
        · exact ⟨b, by simp, by rw [hwb, h1]⟩
        · exact ⟨(z, false), by simp, by simp [h1]⟩
      · by_cases h1 : w a.1 = a.2
        · by_cases h2 : w b.1 = b.2
          · exact ⟨(z, true), by simp, by simp [h1, h2]⟩
          · refine ⟨b.neg, by simp, ?_⟩
            simp only [Lit.neg, hwb]
            cases hb' : b.2 <;> simp_all
        · refine ⟨a.neg, by simp, ?_⟩
          simp only [Lit.neg, hwa]
          cases ha' : a.2 <;> simp_all

end SystemSoundness

/-- **Extended resolution is sound**: extend an assignment satisfying `F` by `false` on the
other variables and evaluate each definition when it is introduced. -/
theorem Bridge.erSound : ERSound := by
  intro n N h F E hE v
  by_contra hv
  simp only [not_exists, not_and, not_not] at hv
  refine SystemSoundness.er_sound_aux E _
    (fun x => if hx : (x : ℕ) < n then v ⟨x, hx⟩ else false) ?_ hE
  intro C hC
  obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
  obtain ⟨l, hl, hvl⟩ := hv D hD
  exact ⟨(Fin.castLE h l.1, l.2), mem_image_of_mem _ hl, by simpa using hvl⟩

/-! ### Tree-like Res(⊕) -/

namespace SystemSoundness

theorem linEq_holds_neg (e : LinEq n) (v : Fin n → Bool) : e.neg.Holds v ↔ ¬ e.Holds v := by
  obtain ⟨s, r⟩ := e
  cases r <;> simp [LinEq.neg, LinEq.Holds]

theorem treeResLin_true {F : CNF n} {v : Fin n → Bool} (hv : ∀ C ∈ F, Satisfies v C) :
    ∀ {C : LinClause n} {s : ℕ}, TreeResLin F C s → LinSatisfies v C := by
  intro C s h
  induction h with
  | axiom_ hC =>
    obtain ⟨l, hl, hvl⟩ := hv _ hC
    refine ⟨litEq l, mem_image_of_mem _ hl, ?_⟩
    obtain ⟨x, b⟩ := l
    simp only at hvl
    subst hvl
    cases hx : v x <;> simp [LinEq.Holds, litEq, Finset.filter_singleton, hx]
  | weaken _ himp ih => exact himp v ih
  | resolve e _ _ ih₀ ih₁ =>
    obtain ⟨f₀, hf₀, h₀⟩ := ih₀
    obtain ⟨f₁, hf₁, h₁⟩ := ih₁
    rcases mem_insert.mp hf₀ with rfl | hf₀
    · rcases mem_insert.mp hf₁ with rfl | hf₁
      · exact absurd h₀ ((linEq_holds_neg _ v).mp h₁)
      · exact ⟨f₁, mem_union_right _ hf₁, h₁⟩
    · exact ⟨f₀, mem_union_left _ hf₀, h₀⟩

end SystemSoundness

/-- **Tree-like Res(⊕) is sound**: every derived linear clause holds at every assignment
satisfying `F`, and the empty linear clause holds at none. -/
theorem Bridge.treeResLinSound : TreeResLinSound := by
  intro n F s h v
  by_contra hv
  simp only [not_exists, not_and, not_not] at hv
  obtain ⟨e, he, -⟩ := SystemSoundness.treeResLin_true hv h
  simp at he

end Redundancy
