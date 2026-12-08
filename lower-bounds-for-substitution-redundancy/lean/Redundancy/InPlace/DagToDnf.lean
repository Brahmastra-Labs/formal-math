import Redundancy.InPlace.DnfResolution

/-!
# A decision DAG is a DNF-resolution refutation of polynomial size

The converse of `dnf_isDAG`.  Node `j` of a decision DAG (`IsDAG`) becomes the line
`Lam P j = ⋁_{R ∈ P j} ¬R` ("some piece of `j` is false"); the lines are derived from the last node
down to the root, whose line is empty.

* `Proof F V c π`: a DNF-resolution derivation presented as a list of lines (every line has at most
  `c` terms, consistent and on the names `V`); `refutation_of_proof` turns a derivation containing
  the empty line into a `DNFRefutes`.
* `cut_all`: a list of cuts.
* `up_derive`: **unit propagation as a derivation of linear length**: if the clause set `Γ` has no
  propagation fixpoint and every clause `D ∈ Γ` has an available line `Λ ∨ D`, then `Λ` is derived
  in at most `(2n + 1)²` lines (one round per propagated literal).
* `rup_line`: `F ∪ Q ∪ S ⊢₁ R` gives the line `⋁_{D ∈ Q} ¬D ∨ ¬S ∨ R`.
* **`dag_dnf_resolution`**: `IsDAG F V K g p P br` gives a `DNFRefutes` with at most
  `2 ^ K * (g * ((p + 1) * B + p) + B)` lines, `B = |F| + (4n+1) p + 4n + (2n+1)²`, at most
  `2p + 6n + 2` terms per line; terms are negated pieces and single literals, so their width is
  not bounded by anything but `2n`.
-/

namespace Redundancy.PointerWalk

open Finset SpareElimination TwoWorlds

variable {n : ℕ}

/-! ### Terms and lines -/

/-- The line `¬l₁ ∨ … ∨ ¬l_w` for the term `T = l₁ ∧ … ∧ l_w`. -/
def nunits (T : Finset (Lit n)) : DNFLine n := T.image fun l => ({l.neg} : Finset (Lit n))

theorem card_lits_le (T : Finset (Lit n)) : T.card ≤ 2 * n := by
  have h := Finset.card_le_univ T
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

theorem negc_negc (T : Finset (Lit n)) : negc (negc T) = T := by
  ext l
  rw [mem_negc, mem_negc, SpareElimination.neg_neg]

theorem taut_mono {A B : Clause n} (h : A ⊆ B) : Taut A → Taut B :=
  fun ⟨x, h1, h2⟩ => ⟨x, h h1, h h2⟩

theorem not_taut_single (l : Lit n) : ¬ Taut ({l} : Clause n) := by
  rintro ⟨x, h1, h2⟩
  have e1 := mem_singleton.mp h1
  have e2 := mem_singleton.mp h2
  rw [← e1] at e2
  exact Bool.false_ne_true (congrArg Prod.snd e2)

theorem nunits_negc (T : Finset (Lit n)) : nunits (negc T) = units T := by
  ext X
  simp only [nunits, negc, units, mem_image]
  constructor
  · rintro ⟨m, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, by rw [SpareElimination.neg_neg]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.neg, ⟨l, hl, rfl⟩, by rw [SpareElimination.neg_neg]⟩

theorem units_negc (T : Finset (Lit n)) : units (negc T) = nunits T := by
  ext X
  simp only [nunits, negc, units, mem_image]
  constructor
  · rintro ⟨m, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.neg, ⟨l, hl, rfl⟩, rfl⟩

theorem negc_insert' (m : Lit n) (D : Finset (Lit n)) :
    negc D ∪ {m.neg} = negc (insert m D) := by
  ext l
  rw [mem_union, mem_singleton, mem_negc, mem_negc, mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by rw [h, SpareElimination.neg_neg])
  · rintro (h | h)
    · exact Or.inr (by rw [← h, SpareElimination.neg_neg])
    · exact Or.inl h

/-- Terms are consistent and on the names `V`. -/
def WF0 (V : Fin n → Prop) (Λ : DNFLine n) : Prop :=
  (∀ T ∈ Λ, ¬ Taut (negc T)) ∧ ∀ T ∈ Λ, ∀ l ∈ T, V l.1

theorem wf0_union {V : Fin n → Prop} {A B : DNFLine n} (hA : WF0 V A) (hB : WF0 V B) :
    WF0 V (A ∪ B) :=
  ⟨fun T hT => (mem_union.mp hT).elim (hA.1 T) (hB.1 T),
    fun T hT => (mem_union.mp hT).elim (hA.2 T) (hB.2 T)⟩

theorem wf0_single {V : Fin n → Prop} {T : Finset (Lit n)} (h1 : ¬ Taut (negc T))
    (h2 : ∀ l ∈ T, V l.1) : WF0 V ({T} : DNFLine n) :=
  ⟨fun T' hT => by rw [mem_singleton.mp hT]; exact h1,
    fun T' hT => by rw [mem_singleton.mp hT]; exact h2⟩

theorem wf0_insert {V : Fin n → Prop} {T : Finset (Lit n)} {A : DNFLine n} (h1 : ¬ Taut (negc T))
    (h2 : ∀ l ∈ T, V l.1) (hA : WF0 V A) : WF0 V (insert T A) := by
  rw [insert_eq]
  exact wf0_union (wf0_single h1 h2) hA

theorem wf0_units {V : Fin n → Prop} {C : Finset (Lit n)} (h : ∀ l ∈ C, V l.1) :
    WF0 V (units C) := by
  constructor
  · intro T hT
    obtain ⟨l, -, rfl⟩ := mem_image.mp hT
    rw [negc_single]
    exact not_taut_single _
  · intro T hT m hm
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hT
    rw [mem_singleton.mp hm]
    exact h l hl

theorem wf0_nunits {V : Fin n → Prop} {C : Finset (Lit n)} (h : ∀ l ∈ C, V l.1) :
    WF0 V (nunits C) := by
  rw [← units_negc]
  exact wf0_units fun l hl => h l.neg (mem_negc.mp hl)

theorem wf0_negs {V : Fin n → Prop} {Q : CNF n} (h1 : TautFree Q) (h2 : VarsIn V Q) :
    WF0 V (Q.image negc) := by
  constructor
  · intro T hT
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hT
    rw [negc_negc]
    exact h1 D hD
  · intro T hT m hm
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hT
    exact h2 D hD m.neg (mem_negc.mp hm)

/-! ### Derivations as lists -/

/-- The line `Λ` (at most `c` terms) follows from the lines of `π` by one rule of
DNF-resolution. -/
def Follows (F : CNF n) (V : Fin n → Prop) (c : ℕ) (π : List (DNFLine n)) (Λ : DNFLine n) : Prop :=
  (WF0 V Λ ∧ Λ.card ≤ c) ∧
    ((∃ C ∈ F, Λ = units C) ∨ (∃ l : Lit n, Λ = {{l}, {l.neg}}) ∨ (∅ : Finset (Lit n)) ∈ Λ ∨
      (∃ Λ' ∈ π, ∀ T ∈ Λ', ∃ T' ∈ Λ, T' ⊆ T) ∨
      (∃ Λ₁ ∈ π, ∃ Λ₂ ∈ π, ∃ T : Finset (Lit n), ¬ Taut (negc T) ∧ (∀ l ∈ T, V l.1) ∧
        Λ₁ ⊆ insert T Λ ∧ Λ₂ ⊆ Λ ∪ nunits T) ∨
      (∃ Λ₁ ∈ π, ∃ Λ₂ ∈ π, ∃ T₁ T₂ : Finset (Lit n), T₁ ∪ T₂ ∈ Λ ∧
        Λ₁ ⊆ insert T₁ Λ ∧ Λ₂ ⊆ insert T₂ Λ))

/-- A DNF-resolution derivation from `F`, oldest line first. -/
inductive Proof (F : CNF n) (V : Fin n → Prop) (c : ℕ) : List (DNFLine n) → Prop where
  | nil : Proof F V c []
  | snoc {π : List (DNFLine n)} {Λ : DNFLine n} : Proof F V c π → Follows F V c π Λ →
      Proof F V c (π ++ [Λ])

/-- Some line of `π` is contained in `X`. -/
def Sub (π : List (DNFLine n)) (X : DNFLine n) : Prop := ∃ M ∈ π, M ⊆ X

theorem Sub.mono {π : List (DNFLine n)} {X Y : DNFLine n} (h : Sub π X) (hXY : X ⊆ Y) : Sub π Y := by
  obtain ⟨M, hM, hs⟩ := h
  exact ⟨M, hM, hs.trans hXY⟩

theorem Sub.app {π : List (DNFLine n)} {X : DNFLine n} (h : Sub π X) (π' : List (DNFLine n)) :
    Sub (π ++ π') X := by
  obtain ⟨M, hM, hs⟩ := h
  exact ⟨M, List.mem_append_left _ hM, hs⟩

theorem sub_of_mem {π : List (DNFLine n)} {X : DNFLine n} (h : X ∈ π) : Sub π X :=
  ⟨X, h, Subset.refl _⟩

/-- `π` extends by at most `m` lines to a derivation with the property `Q`. -/
def Ext (F : CNF n) (V : Fin n → Prop) (c : ℕ) (π : List (DNFLine n)) (m : ℕ)
    (Q : List (DNFLine n) → Prop) : Prop :=
  ∃ π', Proof F V c (π ++ π') ∧ π'.length ≤ m ∧ Q (π ++ π')

section Derivations

variable {F : CNF n} {V : Fin n → Prop} {c : ℕ}

theorem ext_nil {π : List (DNFLine n)} {Q : List (DNFLine n) → Prop} (hp : Proof F V c π) (hq : Q π) :
    Ext F V c π 0 Q :=
  ⟨[], by rwa [List.append_nil], Nat.le_refl _, by rwa [List.append_nil]⟩

theorem ext_mono {π : List (DNFLine n)} {m m' : ℕ} {Q Q' : List (DNFLine n) → Prop} (hm : m ≤ m')
    (hQ : ∀ π', Q π' → Q' π') (h : Ext F V c π m Q) : Ext F V c π m' Q' := by
  obtain ⟨π', hp, hl, hq⟩ := h
  exact ⟨π', hp, hl.trans hm, hQ _ hq⟩

theorem ext_bind {π : List (DNFLine n)} {m m' : ℕ} {Q Q' : List (DNFLine n) → Prop}
    (h : Ext F V c π m Q)
    (h2 : ∀ π', Proof F V c (π ++ π') → Q (π ++ π') → Ext F V c (π ++ π') m' Q') :
    Ext F V c π (m + m') Q' := by
  obtain ⟨π₁, hp1, hl1, hq1⟩ := h
  obtain ⟨π₂, hp2, hl2, hq2⟩ := h2 π₁ hp1 hq1
  refine ⟨π₁ ++ π₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
  rw [List.length_append]
  omega

theorem ext_line {π : List (DNFLine n)} {Λ : DNFLine n} (hp : Proof F V c π)
    (hf : Follows F V c π Λ) : Ext F V c π 1 (fun π' => Λ ∈ π') :=
  ⟨[Λ], Proof.snoc hp hf, Nat.le_refl _, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- One extension per element of a finite set. -/
theorem for_each {α : Type} [DecidableEq α] (Q : α → List (DNFLine n) → Prop)
    (I : List (DNFLine n) → Prop) (hQ : ∀ x π π', Q x π → Q x (π ++ π'))
    (hI : ∀ π π', I π → I (π ++ π')) (m : ℕ) (S : Finset α) :
    (∀ x ∈ S, ∀ π, Proof F V c π → I π → Ext F V c π m (Q x)) →
    ∀ π, Proof F V c π → I π → Ext F V c π (m * S.card) (fun π' => ∀ x ∈ S, Q x π') := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ π hp _
    exact ext_mono (Nat.zero_le _) (fun _ _ => fun x hx => absurd hx (notMem_empty x))
      (ext_nil (Q := fun _ => True) hp trivial)
  | insert x S hx ih =>
    intro hstep π hp hi
    obtain ⟨π₁, hp1, hl1, hq1⟩ := ih (fun y hy => hstep y (mem_insert_of_mem hy)) π hp hi
    obtain ⟨π₂, hp2, hl2, hq2⟩ := hstep x (mem_insert_self _ _) (π ++ π₁) hp1 (hI _ _ hi)
    refine ⟨π₁ ++ π₂, by rwa [← List.append_assoc], ?_, ?_⟩
    · rw [List.length_append, card_insert_of_notMem hx, Nat.mul_succ]
      omega
    · intro y hy
      rw [← List.append_assoc]
      rcases mem_insert.mp hy with rfl | hy
      · exact hq2
      · exact hQ _ _ _ (hq1 y hy)

/-! ### Cuts -/

/-- **A list of cuts.** From a line inside `Λ₀ ∨ ⋁ Ts` and, for every term `T ∈ Ts`, a line
inside `Λ₀ ∨ ¬T`, a line inside `Λ₀` in `|Ts|` steps. -/
theorem cut_all {Λ₀ : DNFLine n} (h0 : WF0 V Λ₀) : ∀ Ts : Finset (Finset (Lit n)), WF0 V Ts →
    (Λ₀ ∪ Ts).card ≤ c → ∀ π, Proof F V c π → Sub π (Λ₀ ∪ Ts) →
    (∀ T ∈ Ts, Sub π (Λ₀ ∪ nunits T)) → Ext F V c π Ts.card (fun π' => Sub π' Λ₀) := by
  intro Ts
  induction Ts using Finset.induction_on with
  | empty =>
    intro _ _ π hp hs _
    rw [union_empty] at hs
    exact ext_nil hp hs
  | insert T Ts hT ih =>
    intro hw hc π hp hs hun
    obtain ⟨M, hM, hMs⟩ := hs
    obtain ⟨M', hM', hMs'⟩ := hun T (mem_insert_self _ _)
    have hw' : WF0 V Ts :=
      ⟨fun T' h => hw.1 T' (mem_insert_of_mem h), fun T' h => hw.2 T' (mem_insert_of_mem h)⟩
    have hc' : (Λ₀ ∪ Ts).card ≤ c :=
      (card_le_card (union_subset_union_right (subset_insert _ _))).trans hc
    have hf : Follows F V c π (Λ₀ ∪ Ts) := by
      refine ⟨⟨wf0_union h0 hw', hc'⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨M, hM, M', hM', T, hw.1 T (mem_insert_self _ _), hw.2 T (mem_insert_self _ _),
          ?_, ?_⟩))))⟩
      · intro Y hY
        rcases mem_union.mp (hMs hY) with h | h
        · exact mem_insert_of_mem (mem_union_left _ h)
        · rcases mem_insert.mp h with rfl | h
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_right _ h)
      · exact hMs'.trans (union_subset_union_left subset_union_left)
    obtain ⟨π₂, hp2, hl2, hq2⟩ := ih hw' hc' (π ++ [Λ₀ ∪ Ts]) (Proof.snoc hp hf)
      (sub_of_mem (List.mem_append_right _ (List.mem_singleton_self _)))
      (fun T' h => (hun T' (mem_insert_of_mem h)).app _)
    refine ⟨[Λ₀ ∪ Ts] ++ π₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
    rw [List.length_append, List.length_singleton, card_insert_of_notMem hT]
    omega

/-! ### Unit propagation as a derivation -/

/-- **Unit propagation in DNF-resolution, linear length.** `Γ` on the names `V`; every clause
`D ∈ Γ` has an available line inside `Λ ∨ D`; the consistent set `a` of literals has been
propagated (lines inside `Λ ∨ l`, `l ∈ a`); no propagation fixpoint of `Γ` contains `a`.  Then a
line inside `Λ` is derived with at most `2n + 1` lines per literal not yet in `a`. -/
theorem up_derive {Γ : CNF n} (hΓV : VarsIn V Γ) {Λ : DNFLine n} (hΛ : WF0 V Λ)
    (hc : Λ.card + 2 * n + 1 ≤ c) : ∀ (k : ℕ) (a : Finset (Lit n)), (univ \ a).card = k →
    Cons a → (¬ ∃ b, a ⊆ b ∧ Model Γ b) → ∀ π, Proof F V c π →
    (∀ D ∈ Γ, Sub π (Λ ∪ units D)) → (∀ l ∈ a, Sub π (insert {l} Λ)) →
    Ext F V c π ((k + 1) * (2 * n + 1)) (fun π' => Sub π' Λ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk ha hno π hp hΓ hun
    by_cases hall : ∀ C ∈ Γ, Live a C
    · exact absurd ⟨a, Subset.refl _, ha, hall⟩ hno
    · push Not at hall
      obtain ⟨C, hC, hnl⟩ := hall
      have hCV : ∀ l ∈ C, V l.1 := hΓV C hC
      have hk1 : 2 * n + 1 ≤ (k + 1) * (2 * n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      by_cases hf : ∀ l ∈ C, l.neg ∈ a
      · have h := cut_all (F := F) (c := c) hΛ (units C) (wf0_units hCV)
          (by
            have h1 := card_union_le Λ (units C)
            have h2 : (units C).card ≤ C.card := card_image_le
            have h3 := card_lits_le C
            omega) π hp (hΓ C hC) (fun T hT => by
            obtain ⟨m, hm, rfl⟩ := mem_image.mp hT
            refine (hun m.neg (hf m hm)).mono fun Y hY => ?_
            rcases mem_insert.mp hY with rfl | h
            · exact mem_union_right _ (mem_image.mpr ⟨m, mem_singleton_self _, rfl⟩)
            · exact mem_union_left _ h)
        refine ext_mono ?_ (fun _ h => h) h
        have h2 : (units C).card ≤ C.card := card_image_le
        have h3 := card_lits_le C
        omega
      · push Not at hf
        obtain ⟨l, hl, hln⟩ := hf
        have hothers : ∀ l' ∈ C, l' ≠ l → l'.neg ∈ a := by
          intro l' hl' hne
          by_contra hcn
          exact hnl (Or.inr ⟨l', hl', l, hl, hne, hcn, hln⟩)
        have hla : l ∉ a := fun h => hnl (Or.inl ⟨l, hl, h⟩)
        have hcons : Cons (insert l a) := by
          intro m hm hmn
          rcases mem_insert.mp hm with rfl | hm
          · rcases mem_insert.mp hmn with e | e
            · exact SpareElimination.neg_ne _ e
            · exact hln e
          · rcases mem_insert.mp hmn with e | e
            · rw [← e, SpareElimination.neg_neg] at hln
              exact hln hm
            · exact ha m hm e
        have hlt : (univ \ insert l a).card < k := by
          rw [← hk]
          refine card_lt_card ((ssubset_iff_of_subset ?_).mpr ⟨l, ?_, ?_⟩)
          · exact sdiff_subset_sdiff (Subset.refl _) (subset_insert l a)
          · exact mem_sdiff.mpr ⟨mem_univ _, hla⟩
          · exact fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
        have hw : WF0 V (insert ({l} : Finset (Lit n)) Λ) :=
          wf0_insert (by rw [negc_single]; exact not_taut_single _)
            (fun m hm => by rw [mem_singleton.mp hm]; exact hCV l hl) hΛ
        have h2 : (units (C.erase l)).card ≤ 2 * n :=
          card_image_le.trans (card_lits_le _)
        obtain ⟨π₁, hp1, hl1, hq1⟩ := cut_all (F := F) (c := c) hw (units (C.erase l))
          (wf0_units fun m hm => hCV m (mem_of_mem_erase hm))
          (by
            have h1 := card_union_le (insert ({l} : Finset (Lit n)) Λ) (units (C.erase l))
            have h3 := card_insert_le ({l} : Finset (Lit n)) Λ
            omega) π hp
          ((hΓ C hC).mono fun Y hY => by
            rcases mem_union.mp hY with h | h
            · exact mem_union_left _ (mem_insert_of_mem h)
            · obtain ⟨m, hm, rfl⟩ := mem_image.mp h
              by_cases e : m = l
              · rw [e]
                exact mem_union_left _ (mem_insert_self _ _)
              · exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨e, hm⟩)))
          (fun T hT => by
            obtain ⟨m, hm, rfl⟩ := mem_image.mp hT
            refine (hun m.neg (hothers m (mem_of_mem_erase hm) (ne_of_mem_erase hm))).mono
              fun Y hY => ?_
            rcases mem_insert.mp hY with rfl | h
            · exact mem_union_right _ (mem_image.mpr ⟨m, mem_singleton_self _, rfl⟩)
            · exact mem_union_left _ (mem_insert_of_mem h))
        obtain ⟨π₂, hp2, hl2, hq2⟩ := ih _ hlt (insert l a) rfl hcons
          (fun ⟨b, hb, hm⟩ => hno ⟨b, (subset_insert l a).trans hb, hm⟩) (π ++ π₁) hp1
          (fun D hD => (hΓ D hD).app _)
          (fun m hm => by
            rcases mem_insert.mp hm with rfl | hm
            · exact hq1
            · exact (hun m hm).app _)
        refine ⟨π₁ ++ π₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
        have h4 : ((univ \ insert l a).card + 1) * (2 * n + 1) ≤ k * (2 * n + 1) :=
          Nat.mul_le_mul_right _ hlt
        have h5 : (k + 1) * (2 * n + 1) = k * (2 * n + 1) + (2 * n + 1) := Nat.succ_mul _ _
        rw [List.length_append]
        omega

/-! ### Standard lines -/

theorem ax_lines (hFV : VarsIn V F) (hc : 2 * n ≤ c) : ∀ π, Proof F V c π →
    Ext F V c π (1 * F.card) (fun π' => ∀ C ∈ F, Sub π' (units C)) := by
  intro π hp
  refine for_each (fun C π' => Sub π' (units C)) (fun _ => True) (fun _ _ π' h => h.app π')
    (fun _ _ _ => trivial) 1 F (fun C hC π₁ hp1 _ => ?_) π hp trivial
  refine ext_mono (Nat.le_refl _) (fun _ h => sub_of_mem h) (ext_line hp1 ⟨⟨wf0_units (hFV C hC), ?_⟩,
    Or.inl ⟨C, hC, rfl⟩⟩)
  exact (card_image_le.trans (card_lits_le C)).trans hc

theorem wf0_em {l : Lit n} (hl : V l.1) : WF0 V ({{l}, {l.neg}} : DNFLine n) :=
  wf0_insert (by rw [negc_single]; exact not_taut_single _)
    (fun m hm => by rw [mem_singleton.mp hm]; exact hl)
    (wf0_single (by rw [negc_single]; exact not_taut_single _)
      (fun m hm => by rw [mem_singleton.mp hm]; exact hl))

theorem em_follows {π : List (DNFLine n)} {l : Lit n} (hl : V l.1) (hc : 2 ≤ c) :
    Follows F V c π ({{l}, {l.neg}} : DNFLine n) := by
  refine ⟨⟨wf0_em hl, ?_⟩, Or.inr (Or.inl ⟨l, rfl⟩)⟩
  have h := card_insert_le ({l} : Finset (Lit n)) ({{l.neg}} : DNFLine n)
  rw [card_singleton] at h
  omega

theorem em_lines (hc : 2 ≤ c) (S : Finset (Lit n)) (hS : ∀ l ∈ S, V l.1) : ∀ π, Proof F V c π →
    Ext F V c π (1 * S.card) (fun π' => ∀ l ∈ S, Sub π' ({{l}, {l.neg}} : DNFLine n)) := by
  intro π hp
  refine for_each (fun l π' => Sub π' ({{l}, {l.neg}} : DNFLine n)) (fun _ => True)
    (fun _ _ π' h => h.app π') (fun _ _ _ => trivial) 1 S (fun l hl π₁ hp1 _ => ?_) π hp trivial
  exact ext_mono (Nat.le_refl _) (fun _ h => sub_of_mem h) (ext_line hp1 (em_follows (hS l hl) hc))

/-- The tautology `¬D ∨ l₁ ∨ … ∨ l_w` for a clause `D = l₁ ∨ … ∨ l_w`. -/
theorem taut_line (hc : 2 * n + 1 ≤ c) : ∀ D : Finset (Lit n), ¬ Taut D → (∀ l ∈ D, V l.1) →
    ∀ π, Proof F V c π →
    Ext F V c π (2 * D.card + 1) (fun π' => insert (negc D) (units D) ∈ π') := by
  have wf : ∀ D : Finset (Lit n), ¬ Taut D → (∀ l ∈ D, V l.1) →
      WF0 V (insert (negc D) (units D)) ∧ (insert (negc D) (units D)).card ≤ c := by
    intro D hD hV
    refine ⟨wf0_insert (by rwa [negc_negc]) (fun l hl => hV l.neg (mem_negc.mp hl))
      (wf0_units hV), ?_⟩
    have h1 := card_insert_le (negc D) (units D)
    have h2 : (units D).card ≤ D.card := card_image_le
    have h3 := card_lits_le D
    omega
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro hD hV π hp
    refine ext_mono (by omega) (fun _ h => h) (ext_line hp ⟨wf ∅ hD hV, Or.inr (Or.inr (Or.inl ?_))⟩)
    rw [negc_empty]
    exact mem_insert_self _ _
  | insert m D hm ih =>
    intro hD hV π hp
    have hD' : ¬ Taut D := fun h => hD (taut_mono (subset_insert _ _) h)
    have hV' : ∀ l ∈ D, V l.1 := fun l hl => hV l (mem_insert_of_mem hl)
    have hn : 0 < n := m.1.pos
    obtain ⟨π₁, hp1, hl1, hq1⟩ := ih hD' hV' π hp
    have hem : Follows F V c (π ++ π₁) ({{m}, {m.neg}} : DNFLine n) :=
      em_follows (hV m (mem_insert_self _ _)) (by omega)
    have hp2 := Proof.snoc hp1 hem
    have hf : Follows F V c (π ++ π₁ ++ [{{m}, {m.neg}}])
        (insert (negc (insert m D)) (units (insert m D))) := by
      refine ⟨wf _ hD hV, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨insert (negc D) (units D), List.mem_append_left _ hq1, {{m}, {m.neg}},
          List.mem_append_right _ (List.mem_singleton_self _), negc D, {m.neg}, ?_, ?_, ?_⟩))))⟩
      · rw [negc_insert']
        exact mem_insert_self _ _
      · intro Y hY
        rcases mem_insert.mp hY with rfl | h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem
            (image_subset_image (subset_insert _ _) h))
      · intro Y hY
        rcases mem_insert.mp hY with rfl | h
        · exact mem_insert_of_mem (mem_insert_of_mem
            (mem_image_of_mem _ (mem_insert_self _ _)))
        · rw [mem_singleton.mp h]
          exact mem_insert_self _ _
    refine ⟨π₁ ++ ([{{m}, {m.neg}}] ++ [insert (negc (insert m D)) (units (insert m D))]),
      ?_, ?_, ?_⟩
    · rw [← List.append_assoc, ← List.append_assoc]
      exact Proof.snoc hp2 hf
    · rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton,
        card_insert_of_notMem hm]
      omega
    · rw [← List.append_assoc, ← List.append_assoc]
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem taut_lines (hc : 2 * n + 1 ≤ c) {Q : CNF n} (hQ : TautFree Q) (hQV : VarsIn V Q) :
    ∀ π, Proof F V c π →
    Ext F V c π ((4 * n + 1) * Q.card)
      (fun π' => ∀ D ∈ Q, Sub π' (insert (negc D) (units D))) := by
  intro π hp
  refine for_each (fun D π' => Sub π' (insert (negc D) (units D))) (fun _ => True)
    (fun _ _ π' h => h.app π') (fun _ _ _ => trivial) (4 * n + 1) Q (fun D hD π₁ hp1 _ => ?_)
    π hp trivial
  refine ext_mono ?_ (fun _ h => sub_of_mem h) (taut_line hc D (hQ D hD) (hQV D hD) π₁ hp1)
  have := card_lits_le D
  omega

/-- The length of one use of `rup_line`. -/
def bU (n p f : ℕ) : ℕ := f + (4 * n + 1) * p + 4 * n + (2 * n + 1) * (2 * n + 1)

/-- **A RUP inference as a derivation.** `F ∪ Q ∪ S ⊢₁ R` gives a line inside
`⋁_{D ∈ Q} ¬D ∨ ¬S ∨ R`, in at most `bU n p |F|` lines. -/
theorem rup_line {Q : CNF n} {S R : Finset (Lit n)} {p : ℕ} (hFV : VarsIn V F)
    (hQ : TautFree Q) (hQV : VarsIn V Q) (hQp : Q.card ≤ p) (hS : ∀ l ∈ S, V l.1)
    (hR : ∀ l ∈ R, V l.1) (hc : 2 * p + 6 * n + 2 ≤ c) (hrup : RUP (F ∪ Q ∪ units S) R) :
    ∀ π, Proof F V c π →
    Ext F V c π (bU n p F.card) (fun π' => Sub π' (Q.image negc ∪ nunits S ∪ units R)) := by
  intro π hp
  have hΛ : WF0 V (Q.image negc ∪ nunits S ∪ units R) :=
    wf0_union (wf0_union (wf0_negs hQ hQV) (wf0_nunits hS)) (wf0_units hR)
  have hcard : (Q.image negc ∪ nunits S ∪ units R).card + 2 * n + 1 ≤ c := by
    have h1 := card_union_le (Q.image negc ∪ nunits S) (units R)
    have h2 := card_union_le (Q.image negc) (nunits S)
    have h3 : (Q.image negc).card ≤ Q.card := card_image_le
    have h4 : (nunits S).card ≤ S.card := card_image_le
    have h5 : (units R).card ≤ R.card := card_image_le
    have h6 := card_lits_le S
    have h7 := card_lits_le R
    omega
  have hΓV : VarsIn V (F ∪ Q ∪ units S ∪ nunits R) := by
    intro D hD l hl
    rcases mem_union.mp hD with hD | hD
    · rcases mem_union.mp hD with hD | hD
      · rcases mem_union.mp hD with hD | hD
        · exact hFV D hD l hl
        · exact hQV D hD l hl
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hD
        rw [mem_singleton.mp hl]
        exact hS m hm
    · obtain ⟨m, hm, rfl⟩ := mem_image.mp hD
      rw [mem_singleton.mp hl]
      exact hR m hm
  have hno : ¬ ∃ b, (∅ : Finset (Lit n)) ⊆ b ∧ Model (F ∪ Q ∪ units S ∪ nunits R) b := by
    rintro ⟨b, -, hb⟩
    obtain ⟨l, hl, hn⟩ := rup_iff.mp hrup b (hb.mono subset_union_left)
    exact hn (hb.unit (mem_union_right _ (mem_image_of_mem _ hl))
      fun l' h1 h2 => absurd (mem_singleton.mp h1) h2)
  have hk : (univ \ (∅ : Finset (Lit n))).card ≤ 2 * n := card_lits_le _
  have hSR : (S ∪ R).card ≤ 4 * n := by
    have h1 := card_union_le S R
    have h6 := card_lits_le S
    have h7 := card_lits_le R
    omega
  have hmul : (4 * n + 1) * Q.card ≤ (4 * n + 1) * p := Nat.mul_le_mul_left _ hQp
  have hmul2 : ((univ \ (∅ : Finset (Lit n))).card + 1) * (2 * n + 1)
      ≤ (2 * n + 1) * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  refine ext_mono ?_ (fun _ h => h)
    (ext_bind (ax_lines hFV (by omega) π hp) fun π₁ hp1 h1 =>
      ext_bind (taut_lines (by omega) hQ hQV _ hp1) fun π₂ hp2 h2 =>
        ext_bind (em_lines (by omega) (S ∪ R)
          (fun l hl => (mem_union.mp hl).elim (hS l) (hR l)) _ hp2) fun π₃ hp3 h3 =>
          up_derive hΓV hΛ hcard _ ∅ rfl (fun l hl => absurd hl (notMem_empty l)) hno _ hp3
            (fun D hD => ?_) (fun l hl => absurd hl (notMem_empty l)))
  · unfold bU
    omega
  · rcases mem_union.mp hD with hD | hD
    · rcases mem_union.mp hD with hD | hD
      · rcases mem_union.mp hD with hD | hD
        · exact (((h1 D hD).app π₂).app π₃).mono subset_union_right
        · refine ((h2 D hD).app π₃).mono fun Y hY => ?_
          rcases mem_insert.mp hY with rfl | h
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hD)))
          · exact mem_union_right _ h
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hD
        refine (h3 m (mem_union_left _ hm)).mono fun Y hY => ?_
        rcases mem_insert.mp hY with rfl | h
        · exact mem_union_right _ (mem_image.mpr ⟨m, mem_singleton_self _, rfl⟩)
        · rw [mem_singleton.mp h]
          exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hm)))
    · obtain ⟨m, hm, rfl⟩ := mem_image.mp hD
      refine (h3 m (mem_union_right _ hm)).mono fun Y hY => ?_
      rcases mem_insert.mp hY with rfl | h
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hm))
      · rw [mem_singleton.mp h]
        exact mem_union_right _ (mem_image.mpr ⟨m.neg, mem_singleton_self _, rfl⟩)

/-! ### From a derivation to a `DNFRefutes` -/

theorem Follows.mono {π π' : List (DNFLine n)} {Λ : DNFLine n} (h : Follows F V c π Λ)
    (hπ : ∀ X ∈ π, X ∈ π') : Follows F V c π' Λ := by
  obtain ⟨hw, h | h | h | ⟨Λ', h1, h2⟩ | ⟨Λ₁, h1, Λ₂, h2, h3⟩ | ⟨Λ₁, h1, Λ₂, h2, h3⟩⟩ := h
  · exact ⟨hw, Or.inl h⟩
  · exact ⟨hw, Or.inr (Or.inl h)⟩
  · exact ⟨hw, Or.inr (Or.inr (Or.inl h))⟩
  · exact ⟨hw, Or.inr (Or.inr (Or.inr (Or.inl ⟨Λ', hπ _ h1, h2⟩)))⟩
  · exact ⟨hw, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Λ₁, hπ _ h1, Λ₂, hπ _ h2, h3⟩))))⟩
  · exact ⟨hw, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Λ₁, hπ _ h1, Λ₂, hπ _ h2, h3⟩))))⟩

theorem Proof.follows {π : List (DNFLine n)} (h : Proof F V c π) :
    ∀ k (hk : k < π.length), Follows F V c (π.take k) π[k] := by
  induction h with
  | nil =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | @snoc π Λ _ hf ih =>
    intro k hk
    by_cases h : k < π.length
    · have h1 := ih k h
      rw [List.take_append_of_le_length (Nat.le_of_lt h), List.getElem_append_left h]
      exact h1
    · have hk' := hk
      rw [List.length_append, List.length_singleton] at hk'
      have e : k = π.length := by omega
      subst e
      simpa using hf

theorem mem_take_getD {π : List (DNFLine n)} {k : ℕ} {X : DNFLine n} (h : X ∈ π.take k) :
    ∃ i, i < k ∧ π.getD i ∅ = X := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  have hi' := hi
  rw [List.length_take] at hi'
  have h1 : i < k := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
  have h2 : i < π.length := lt_of_lt_of_le hi' (Nat.min_le_right _ _)
  refine ⟨i, h1, ?_⟩
  rw [List.getD_eq_getElem _ _ h2, ← e, List.getElem_take]

/-- A derivation that contains the empty line is a `DNFRefutes`. -/
theorem refutation_of_proof {π : List (DNFLine n)} (h : Proof F V c π) (hbot : (∅ : DNFLine n) ∈ π) :
    ∃ N L J, DNFRefutes F V N (2 * n) c L J ∧ N ≤ π.length := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hbot
  have gd : ∀ k (hk : k < π.length), π.getD k ∅ = π[k] := fun k hk => List.getD_eq_getElem _ _ hk
  have key : ∀ k, k < π.length → ∃ inf, DNFOk F V (2 * n) (fun j => π.getD j ∅) k inf := by
    intro k hk
    have hf := h.follows k hk
    rw [← gd k hk] at hf
    obtain ⟨-, h | ⟨l, h⟩ | h | ⟨Λ', h1, h2⟩ | ⟨Λ₁, h1, Λ₂, h2, T, h3, h4, h5, h6⟩ |
      ⟨Λ₁, h1, Λ₂, h2, T₁, T₂, h3, h4, h5⟩⟩ := hf
    · obtain ⟨C, hC, e⟩ := h
      exact ⟨.ax C, hC, e⟩
    · exact ⟨.em l, h⟩
    · exact ⟨.top, h⟩
    · obtain ⟨i, hi, rfl⟩ := mem_take_getD h1
      exact ⟨.sub i, hi, h2⟩
    · obtain ⟨i, hi, rfl⟩ := mem_take_getD h1
      obtain ⟨j, hj, rfl⟩ := mem_take_getD h2
      exact ⟨.cut i j T, hi, hj, h3, h4, card_lits_le T, h5, h6⟩
    · obtain ⟨i, hi, rfl⟩ := mem_take_getD h1
      obtain ⟨j, hj, rfl⟩ := mem_take_getD h2
      exact ⟨.andI i j T₁ T₂, hi, hj, h3, h4, h5⟩
  have wf : ∀ k, k < π.length → WF0 V (π.getD k ∅) ∧ (π.getD k ∅).card ≤ c := by
    intro k hk
    have hf := h.follows k hk
    rw [← gd k hk] at hf
    exact hf.1
  classical
  refine ⟨i + 1, fun j => π.getD j ∅,
    fun k => if hk : k < π.length then Classical.choose (key k hk) else DNFInference.top, ?_, by omega⟩
  refine ⟨Nat.succ_pos i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show π.getD (i + 1 - 1) ∅ = ∅
    rw [Nat.add_sub_cancel, gd i hi, e]
  · intro k hk
    have hk' : k < π.length := by omega
    rw [dif_pos hk']
    exact Classical.choose_spec (key k hk')
  · exact fun k hk => (wf k (by omega)).1.1
  · exact fun k hk => (wf k (by omega)).1.2
  · exact fun k _ T _ => card_lits_le T
  · exact fun k hk => (wf k (by omega)).2

end Derivations

/-! ### The decision DAG -/

/-- The line of node `j`: some piece of `j` is false. -/
def Lam (P : ℕ → CNF n) (j : ℕ) : DNFLine n := (P j).image negc

section DAG

variable {F : CNF n} {V : Fin n → Prop} {c K g p : ℕ} {P : ℕ → CNF n}
  {br : ℕ → Finset (Finset (Lit n) × Option ℕ)}

/-- The length of the derivation of one branch. -/
def bBr (n p f : ℕ) : ℕ := (p + 1) * bU n p f + p

/-- One branch `(G, a)` of node `t`: the line `Lam t ∨ ¬G`. -/
theorem branch_line (hFV : VarsIn V F) (hD : IsDAG F V K g p P br)
    (hc : 2 * p + 6 * n + 2 ≤ c) {t : ℕ} (ht : t < 2 ^ K) {q : Finset (Lit n) × Option ℕ}
    (hq : q ∈ br t) : ∀ π, Proof F V c π → (∀ j, t < j → j < 2 ^ K → Sub π (Lam P j)) →
    Ext F V c π (bBr n p F.card) (fun π' => Sub π' (Lam P t ∪ nunits q.1)) := by
  intro π hp hinv
  have hsm : (p + 1) * bU n p F.card = p * bU n p F.card + bU n p F.card := Nat.succ_mul _ _
  obtain ⟨G, o⟩ := q
  have hGV : ∀ l ∈ G, V l.1 := hD.Gvars t ht _ hq
  cases o with
  | none =>
    refine ext_mono ?_ (fun _ h => h.mono ?_) (rup_line (R := ∅) hFV (hD.Ptaut t ht)
      (hD.Pvars t ht) (hD.Pcard t ht) hGV (fun l hl => absurd hl (notMem_empty l)) hc
      (hD.leaf t ht G hq) π hp)
    · unfold bBr
      omega
    · refine union_subset (Subset.refl _) fun Y hY => ?_
      obtain ⟨l, hl, -⟩ := mem_image.mp hY
      exact absurd hl (notMem_empty l)
  | some a =>
    obtain ⟨hta, ha, hR⟩ := hD.step t ht G a hq
    have h1 := for_each (F := F) (V := V) (c := c)
      (fun R π' => Sub π' (Lam P t ∪ nunits G ∪ units R)) (fun _ => True)
      (fun _ _ π' h => h.app π') (fun _ _ _ => trivial) (bU n p F.card) (P a)
      (fun R hRa π₁ hp1 _ => rup_line hFV (hD.Ptaut t ht) (hD.Pvars t ht) (hD.Pcard t ht) hGV
        (hD.Pvars a ha R hRa) hc (hR R hRa) π₁ hp1) π hp trivial
    have hw : WF0 V (Lam P t ∪ nunits G) :=
      wf0_union (wf0_negs (hD.Ptaut t ht) (hD.Pvars t ht)) (wf0_nunits hGV)
    have hcard : (Lam P t ∪ nunits G ∪ Lam P a).card ≤ c := by
      have e1 := card_union_le (Lam P t ∪ nunits G) (Lam P a)
      have e2 := card_union_le (Lam P t) (nunits G)
      have e3 : (Lam P t).card ≤ (P t).card := card_image_le
      have e4 : (Lam P a).card ≤ (P a).card := card_image_le
      have e5 : (nunits G).card ≤ G.card := card_image_le
      have e6 := card_lits_le G
      have e7 := hD.Pcard t ht
      have e8 := hD.Pcard a ha
      omega
    refine ext_mono ?_ (fun _ h => h) (ext_bind h1 fun π₁ hp1 h2 =>
      cut_all hw (Lam P a) (wf0_negs (hD.Ptaut a ha) (hD.Pvars a ha)) hcard _ hp1
        (((hinv a hta ha).app π₁).mono subset_union_right) (fun T hT => by
          obtain ⟨R, hRa, rfl⟩ := mem_image.mp hT
          rw [nunits_negc]
          exact h2 R hRa))
    have e4 : (Lam P a).card ≤ (P a).card := card_image_le
    have e8 := hD.Pcard a ha
    have e9 : bU n p F.card * (P a).card ≤ bU n p F.card * p := Nat.mul_le_mul_left _ e8
    have e10 : p * bU n p F.card = bU n p F.card * p := Nat.mul_comm _ _
    unfold bBr
    omega

/-- The length of the derivation of one node. -/
def bNode (n g p f : ℕ) : ℕ := g * bBr n p f + bU n p f

/-- One node: the line `Lam t` from the lines of the later nodes. -/
theorem node_line (hFV : VarsIn V F) (hD : IsDAG F V K g p P br)
    (hc : 2 * p + 6 * n + 2 ≤ c) {t : ℕ} (ht : t < 2 ^ K) : ∀ π, Proof F V c π →
    (∀ j, t < j → j < 2 ^ K → Sub π (Lam P j)) →
    Ext F V c π (bNode n g p F.card) (fun π' => Sub π' (Lam P t)) := by
  intro π hp hinv
  have h1 := for_each (F := F) (V := V) (c := c)
    (fun (q : Finset (Lit n) × Option ℕ) π' => Sub π' (Lam P t ∪ nunits q.1))
    (fun π' => ∀ j, t < j → j < 2 ^ K → Sub π' (Lam P j))
    (fun _ _ π' h => h.app π') (fun _ π' h j h1 h2 => (h j h1 h2).app π') (bBr n p F.card) (br t)
    (fun q hq π₁ hp1 hi => branch_line hFV hD hc ht hq π₁ hp1 hi) π hp hinv
  have hΛ : WF0 V (Lam P t) := wf0_negs (hD.Ptaut t ht) (hD.Pvars t ht)
  have hcard : (Lam P t).card + 2 * n + 1 ≤ c := by
    have e3 : (Lam P t).card ≤ (P t).card := card_image_le
    have e7 := hD.Pcard t ht
    omega
  have hΓV : VarsIn V (F ∪ P t ∪ (br t).image fun q => negc q.1) := by
    intro D hD' l hl
    rcases mem_union.mp hD' with hD' | hD'
    · rcases mem_union.mp hD' with hD' | hD'
      · exact hFV D hD' l hl
      · exact hD.Pvars t ht D hD' l hl
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hD'
      exact hD.Gvars t ht q hq l.neg (mem_negc.mp hl)
  have hno : ¬ ∃ b, (∅ : Finset (Lit n)) ⊆ b ∧
      Model (F ∪ P t ∪ (br t).image fun q => negc q.1) b := by
    rintro ⟨b, -, hb⟩
    obtain ⟨l, hl, -⟩ := rup_iff.mp (hD.exh t ht) b hb
    exact absurd hl (notMem_empty l)
  have hk : (univ \ (∅ : Finset (Lit n))).card ≤ 2 * n := card_lits_le _
  have hmul : (4 * n + 1) * (P t).card ≤ (4 * n + 1) * p :=
    Nat.mul_le_mul_left _ (hD.Pcard t ht)
  have hmul2 : ((univ \ (∅ : Finset (Lit n))).card + 1) * (2 * n + 1)
      ≤ (2 * n + 1) * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hmul3 : bBr n p F.card * (br t).card ≤ bBr n p F.card * g :=
    Nat.mul_le_mul_left _ (hD.brcard t ht)
  refine ext_mono ?_ (fun _ h => h)
    (ext_bind h1 fun π₁ hp1 h2 =>
      ext_bind (ax_lines hFV (by omega) _ hp1) fun π₂ hp2 h3 =>
        ext_bind (taut_lines (by omega) (hD.Ptaut t ht) (hD.Pvars t ht) _ hp2) fun π₃ hp3 h4 =>
          up_derive hΓV hΛ hcard _ ∅ rfl (fun l hl => absurd hl (notMem_empty l)) hno _ hp3
            (fun D hD' => ?_) (fun l hl => absurd hl (notMem_empty l)))
  · unfold bNode bU
    rw [Nat.mul_comm g]
    omega
  · rcases mem_union.mp hD' with hD' | hD'
    · rcases mem_union.mp hD' with hD' | hD'
      · exact (((h3 D hD').app π₃)).mono subset_union_right
      · refine (h4 D hD').mono fun Y hY => ?_
        rcases mem_insert.mp hY with rfl | h
        · exact mem_union_left _ (mem_image_of_mem _ hD')
        · exact mem_union_right _ h
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hD'
      rw [units_negc]
      exact ((h2 q hq).app π₂).app π₃

theorem dag_lines (hFV : VarsIn V F) (hD : IsDAG F V K g p P br)
    (hc : 2 * p + 6 * n + 2 ≤ c) : ∀ d, d ≤ 2 ^ K →
    Ext F V c [] (d * bNode n g p F.card)
      (fun π => ∀ j, 2 ^ K - d ≤ j → j < 2 ^ K → Sub π (Lam P j)) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ext_mono (Nat.zero_le _) (fun _ h => h) (ext_nil Proof.nil fun j h1 h2 => ?_)
    omega
  | succ d ih =>
    intro hd
    obtain ⟨π₁, hp1, hl1, hq1⟩ := ih (by omega)
    obtain ⟨π₂, hp2, hl2, hq2⟩ := node_line hFV hD hc (t := 2 ^ K - (d + 1)) (by omega) _ hp1
      (fun j h1 h2 => hq1 j (by omega) h2)
    refine ⟨π₁ ++ π₂, by rwa [← List.append_assoc], ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · intro j h1 h2
      rw [← List.append_assoc]
      by_cases e : j = 2 ^ K - (d + 1)
      · rw [e]
        exact hq2
      · exact (hq1 j (by omega) h2).app _

/-- **A decision DAG is a DNF-resolution refutation.** `IsDAG F V K g p P br` gives a
DNF-resolution refutation of `F` with at most `2 ^ K * bNode n g p |F|` lines
(`bNode n g p f = g * ((p + 1) * B + p) + B`, `B = f + (4n+1) p + 4n + (2n+1)²`), at most
`2p + 6n + 2` terms per line.  The terms are negated pieces and single literals: their width is
only bounded by `2n`. -/
theorem dag_dnf_resolution (hFV : VarsIn V F) (hD : IsDAG F V K g p P br) :
    ∃ N L J, DNFRefutes F V N (2 * n) (2 * p + 6 * n + 2) L J ∧
      N ≤ 2 ^ K * bNode n g p F.card := by
  obtain ⟨π, hp, hl, hq⟩ := dag_lines hFV hD (Nat.le_refl _) (2 ^ K) (Nat.le_refl _)
  have h0 : Sub ([] ++ π) (Lam P 0) := hq 0 (by omega) (Nat.pos_of_ne_zero (by positivity))
  obtain ⟨M, hM, hMs⟩ := h0
  have hM0 : M = ∅ := by
    unfold Lam at hMs
    rw [hD.P0, image_empty] at hMs
    exact subset_empty.mp hMs
  rw [hM0] at hM
  obtain ⟨N, L, J, hr, hN⟩ := refutation_of_proof hp hM
  refine ⟨N, L, J, hr, hN.trans ?_⟩
  rw [List.nil_append]
  exact hl

end DAG

end Redundancy.PointerWalk

