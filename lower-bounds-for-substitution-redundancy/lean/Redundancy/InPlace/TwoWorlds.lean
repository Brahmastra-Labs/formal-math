import Redundancy.InPlace.SpareElimination

/-!
# Two worlds on one set of names: guarded branching

`s` is a name that occurs nowhere.  The clauses `s ∨ A` ("world 0") and `s̄ ∨ C` ("world 1")
do not interact in RAT checks, so world 1 can run an arbitrary DRAT derivation on all the other
names while world 0 keeps the old database unchanged.

* `run_guard`: a DRAT run `Δ ⟶ Δ'` that does not use `s` gives a DRAT run
  `Γ₀ ∪ (s̄ ∨ Δ) ⟶ Γ₀ ∪ (s̄ ∨ Δ')` of the same length, for every `Γ₀` all of whose clauses
  contain `s`.
* `branch`: if `Γ ∪ {units of a cube T}` is refuted by a DRAT run on names other than `s`, then
  `Γ ⟶ Γ ∪ {¬T}` by a DRAT run that also uses `s`, and `s` is free again at the end.
* `cover`: branch refutations for a list of cubes, and a refutation from the negated cubes,
  give a refutation of `Γ`.
-/

namespace Redundancy.TwoWorlds

open Finset SpareElimination

variable {n : ℕ}

/-- No literal of `C` is on the name `s`. -/
def CF (s : Fin n) (C : Clause n) : Prop := ∀ l ∈ C, l.1 ≠ s

/-- No clause of `Δ` mentions `s`. -/
def SFree (s : Fin n) (Δ : CNF n) : Prop := ∀ D ∈ Δ, CF s D

/-- `s̄ ∨ C`. -/
def g1 (s : Fin n) (C : Clause n) : Clause n := insert (s, false) C

/-- `s ∨ C`. -/
def g0 (s : Fin n) (C : Clause n) : Clause n := insert (s, true) C

/-- The guarded step. -/
def gstep (s : Fin n) : DStep n → DStep n
  | .add C => .add (g1 s C)
  | .del C => .del (g1 s C)

section Guard

variable {s : Fin n}

theorem neg_sf : Lit.neg ((s, false) : Lit n) = (s, true) := rfl
theorem neg_st : Lit.neg ((s, true) : Lit n) = (s, false) := rfl

theorem CF.not_mem {C : Clause n} (h : CF s C) (b : Bool) : ((s, b) : Lit n) ∉ C :=
  fun hm => h _ hm rfl

theorem SFree.insert {Δ : CNF n} {C : Clause n} (h : SFree s Δ) (hC : CF s C) :
    SFree s (insert C Δ) := by
  intro D hD
  rcases mem_insert.mp hD with rfl | hD
  · exact hC
  · exact h D hD

theorem SFree.erase {Δ : CNF n} (h : SFree s Δ) (C : Clause n) : SFree s (Δ.erase C) :=
  fun D hD => h D (mem_of_mem_erase hD)

theorem g1_erase {C : Clause n} (h : CF s C) : (g1 s C).erase (s, false) = C :=
  erase_insert (h.not_mem false)

theorem g1_inj {C D : Clause n} (hC : CF s C) (hD : CF s D) (h : g1 s C = g1 s D) : C = D := by
  rw [← g1_erase hC, ← g1_erase hD, h]

theorem not_taut_g1 {C : Clause n} (hC : ¬ Taut C) (h : CF s C) : ¬ Taut (g1 s C) :=
  not_taut_insert hC (by rw [neg_sf]; exact h.not_mem true)

theorem not_taut_g0 {C : Clause n} (hC : ¬ Taut C) (h : CF s C) : ¬ Taut (g0 s C) :=
  not_taut_insert hC (by rw [neg_st]; exact h.not_mem false)

/-- A fixpoint of the guarded database in which `s` is true is a fixpoint of world 1. -/
theorem model_strip {Γ₀ Δ : CNF n} {b : Finset (Lit n)}
    (hm : Model (Γ₀ ∪ Δ.image (g1 s)) b) (hs : ((s, true) : Lit n) ∈ b) : Model Δ b := by
  refine ⟨hm.1, fun D hD => ?_⟩
  have hsf : ((s, false) : Lit n) ∉ b := fun h => hm.1 _ hs (by rw [neg_st]; exact h)
  have hl := hm.2 (g1 s D) (mem_union_right _ (mem_image_of_mem _ hD))
  rcases hl with ⟨l, hl, hlb⟩ | ⟨l, hl, l', hl', hne, h1, h2⟩
  · rcases mem_insert.mp hl with rfl | hl
    · exact absurd hlb hsf
    · exact Or.inl ⟨l, hl, hlb⟩
  · rcases mem_insert.mp hl with rfl | hl
    · exact absurd hs (by rw [neg_sf] at h1; exact h1)
    rcases mem_insert.mp hl' with rfl | hl'
    · exact absurd hs (by rw [neg_sf] at h2; exact h2)
    exact Or.inr ⟨l, hl, l', hl', hne, h1, h2⟩

/-- Unit propagation in world 1 survives the guard, whatever world 0 holds. -/
theorem rup_guard {Γ₀ Δ : CNF n} {C : Clause n} (h : RUP Δ C) :
    RUP (Γ₀ ∪ Δ.image (g1 s)) (g1 s C) := by
  refine rup_iff.mpr fun b hb => ?_
  by_contra hc
  push Not at hc
  have hs : ((s, true) : Lit n) ∈ b := by
    have := hc (s, false) (mem_insert_self _ _)
    rwa [neg_sf] at this
  obtain ⟨l, hl, hn⟩ := rup_iff.mp h b (model_strip hb hs)
  exact hn (hc l (mem_insert_of_mem hl))

/-- A RAT line of world 1 is a RAT line of the guarded database: resolvents with world 0 are
tautologies on `s`. -/
theorem rat_guard {Γ₀ Δ : CNF n} {C : Clause n} {p : Lit n}
    (h₀ : ∀ D ∈ Γ₀, ((s, true) : Lit n) ∈ D) (hC : CF s C)
    (h : RATon Δ C p) : RATon (Γ₀ ∪ Δ.image (g1 s)) (g1 s C) p := by
  obtain ⟨hp, hr⟩ := h
  have hps : p.1 ≠ s := hC p hp
  have hp1 : p ≠ (s, false) := fun e => hps (by rw [e])
  have hp2 : p.neg ≠ (s, true) := fun e => hps (by rw [← neg_fst p, e])
  have hp3 : p.neg ≠ (s, false) := fun e => hps (by rw [← neg_fst p, e])
  refine ⟨mem_insert_of_mem hp, fun D hD hpD => ?_⟩
  rcases mem_union.mp hD with hD | hD
  · left
    refine taut_iff.mpr ⟨(s, false), mem_union_left _ (mem_erase.mpr ⟨hp1.symm, mem_insert_self _ _⟩),
      mem_union_right _ (mem_erase.mpr ⟨?_, ?_⟩)⟩
    · rw [neg_sf]; exact hp2.symm
    · rw [neg_sf]; exact h₀ D hD
  · obtain ⟨D₀, hD₀, rfl⟩ := mem_image.mp hD
    have hpD₀ : p.neg ∈ D₀ := by
      rcases mem_insert.mp hpD with e | e
      · exact absurd e hp3
      · exact e
    rcases hr D₀ hD₀ hpD₀ with ht | hrup
    · left
      refine taut_mono (union_subset_union (erase_subset_erase _ (subset_insert _ _))
        (erase_subset_erase _ (subset_insert _ _))) ht
    · right
      have e : g1 s C ∪ (g1 s D₀).erase p.neg = g1 s (C ∪ D₀.erase p.neg) := by
        ext l
        simp only [g1, mem_union, mem_insert, mem_erase]
        constructor
        · rintro ((h | h) | ⟨hne, (h | h)⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hne, h⟩)
        · rintro (h | h | ⟨h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨h1, Or.inr h2⟩
      rw [e]
      exact rup_guard hrup

theorem step_guard {Γ₀ Δ : CNF n} {C : Clause n}
    (h₀ : ∀ D ∈ Γ₀, ((s, true) : Lit n) ∈ D) (hC : CF s C)
    (h : Step .RAT Δ C) : Step .RAT (Γ₀ ∪ Δ.image (g1 s)) (g1 s C) := by
  rcases h with h | ⟨p, h⟩
  · exact Or.inl (rup_guard h)
  · exact Or.inr ⟨p, rat_guard h₀ hC h⟩

/-- **The guarded run.** World 1 runs any DRAT derivation that avoids `s`; world 0 (`Γ₀`, every
clause containing `s`) is untouched and never blocks a RAT line. -/
theorem run_guard {V : Fin n → Prop} {Γ₀ : CNF n}
    (h₀ : ∀ D ∈ Γ₀, ((s, true) : Lit n) ∈ D) (hV : ∀ x, V x → x ≠ s) :
    ∀ {E : List (DStep n)} {Δ Δ' : CNF n}, SFree s Δ → Run (Step .RAT) V Δ E Δ' →
      Run (Step .RAT) (fun x => V x ∨ x = s) (Γ₀ ∪ Δ.image (g1 s)) (E.map (gstep s))
        (Γ₀ ∪ Δ'.image (g1 s)) := by
  intro E
  induction E with
  | nil =>
    intro Δ Δ' _ h
    have e : Δ = Δ' := h
    subst e
    exact rfl
  | cons st E ih =>
    intro Δ Δ' hΔ h
    cases st with
    | add C =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hC : CF s C := fun l hl => hV _ (h2 l hl)
      refine ⟨not_taut_g1 h1 hC, ?_, step_guard h₀ hC h3, ?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · exact Or.inr rfl
        · exact Or.inl (h2 l hl)
      · have e : insert (g1 s C) (Γ₀ ∪ Δ.image (g1 s)) = Γ₀ ∪ (insert C Δ).image (g1 s) := by
          rw [image_insert, union_insert]
        rw [e]
        exact ih (hΔ.insert hC) h4
    | del C =>
      obtain ⟨h1, h2⟩ := h
      refine ⟨mem_union_right _ (mem_image_of_mem _ h1), ?_⟩
      have e : (Γ₀ ∪ Δ.image (g1 s)).erase (g1 s C) = Γ₀ ∪ (Δ.erase C).image (g1 s) := by
        ext D
        simp only [mem_erase, mem_union, mem_image]
        constructor
        · rintro ⟨hne, (h | ⟨D₀, hD₀, rfl⟩)⟩
          · exact Or.inl h
          · exact Or.inr ⟨D₀, ⟨fun e => hne (by rw [e]), hD₀⟩, rfl⟩
        · rintro (h | ⟨D₀, ⟨hne, hD₀⟩, rfl⟩)
          · refine ⟨?_, Or.inl h⟩
            rintro rfl
            rcases mem_insert.mp (h₀ _ h) with e | e
            · exact absurd (congrArg Prod.snd e) (by simp)
            · exact (hΔ C h1).not_mem true e
          · exact ⟨fun e => hne (g1_inj (hΔ D₀ hD₀) (hΔ C h1) e), Or.inr ⟨D₀, hD₀, rfl⟩⟩
      rw [e]
      exact ih (hΔ.erase C) h2

theorem run_card {I : CNF n → Clause n → Prop} {V : Fin n → Prop} :
    ∀ {E : List (DStep n)} {Γ Γ' : CNF n}, Run I V Γ E Γ' → Γ'.card ≤ Γ.card + E.length := by
  intro E
  induction E with
  | nil =>
    intro Γ Γ' h
    have e : Γ = Γ' := h
    subst e
    simp
  | cons st E ih =>
    intro Γ Γ' h
    cases st with
    | add C =>
      have := ih h.2.2.2
      have := card_insert_le C Γ
      simp only [List.length_cons]
      omega
    | del C =>
      have := ih h.2
      have := card_erase_le (s := Γ) (a := C)
      simp only [List.length_cons]
      omega

/-- With the unit `s̄` present, `s ∨ A` gives `A`. -/
theorem rup_unit {Γ : CNF n} {A : Clause n} (hu : ({(s, false)} : Clause n) ∈ Γ)
    (hA : g0 s A ∈ Γ) : RUP Γ A := by
  refine rup_iff.mpr fun b hb => ?_
  by_contra hc
  push Not at hc
  have hs : ((s, false) : Lit n) ∈ b :=
    hb.unit hu (l := (s, false)) fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
  refine hb.not_all_false hA fun l hl => ?_
  rcases mem_insert.mp hl with rfl | hl
  · rw [neg_st]; exact hs
  · exact hc l hl

/-- The unit clauses of a cube. -/
def units (T : Finset (Lit n)) : CNF n := T.image fun l => ({l} : Clause n)

/-- The clause excluding a cube. -/
def negc (T : Finset (Lit n)) : Clause n := T.image Lit.neg

theorem not_taut_single (t : Lit n) : ¬ Taut ({t} : Clause n) := by
  intro h
  obtain ⟨l, h1, h2⟩ := taut_iff.mp h
  rw [mem_singleton] at h1 h2
  exact neg_ne l (h2.trans h1.symm)

/-- **One branch.** If `Γ` together with the units of the cube `T` is refuted by a DRAT run on
names other than `s`, then `Γ ⟶ Γ ∪ {¬T}` by a DRAT run that uses `s` as well and leaves it
free.  The branch run may use every name, also those of `T` and those it frees itself. -/
theorem branch {V : Fin n → Prop} {Γ : CNF n} {T : Finset (Lit n)} {E : List (DStep n)}
    {Δ' : CNF n} (hV : ∀ x, V x → x ≠ s) (hΓ : TautFree Γ) (hΓV : VarsIn V Γ)
    (hTV : ∀ l ∈ T, V l.1) (hT : ¬ Taut (negc T))
    (hrun : Run (Step .RAT) V (Γ ∪ units T) E Δ') (hbot : (∅ : Clause n) ∈ Δ') :
    ∃ E', Run (Step .RAT) (fun x => V x ∨ x = s) Γ E' (insert (negc T) Γ) ∧
      E'.length ≤ 2 * E.length + 7 * Γ.card + 2 * T.card + 4 := by
  classical
  have hΓs : SFree s Γ := fun D hD l hl => hV _ (hΓV D hD l hl)
  have hTs : ∀ l ∈ T, l.1 ≠ s := fun l hl => hV _ (hTV l hl)
  have hUs : SFree s (units T) := by
    intro D hD l hl
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hD
    rw [mem_singleton] at hl
    subst hl
    exact hTs _ ht
  have hNs : CF s (negc T) := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
    exact hTs t ht
  have hNV : ∀ l ∈ negc T, V l.1 := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
    exact hTV t ht
  set U' : CNF n := (units T).image (g1 s) with hU'
  set W : Clause n := g0 s (negc T) with hW
  set Γ₀ : CNF n := insert W (Γ.image (g0 s)) with hΓ₀
  have hU'st : ∀ D ∈ U', ((s, true) : Lit n) ∉ D := by
    intro D hD h
    obtain ⟨D₀, hD₀, rfl⟩ := mem_image.mp hD
    rcases mem_insert.mp h with e | e
    · exact absurd (congrArg Prod.snd e) (by simp)
    · exact (hUs D₀ hD₀).not_mem true e
  -- 1. the clauses `s̄ ∨ t`
  obtain ⟨E1, r1, l1⟩ := run_adds_finset (I := Step .RAT) (V := fun x => V x ∨ x = s) U' Γ
    (by
      intro C hC Γ' _ h2
      obtain ⟨D₀, hD₀, rfl⟩ := mem_image.mp hC
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hD₀
      refine ⟨not_taut_g1 (not_taut_single t) (hUs _ hD₀), ?_, ?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · exact Or.inr rfl
        · rw [mem_singleton] at hl
          subst hl
          exact Or.inl (hTV _ ht)
      · refine Or.inr ⟨(s, false), mem_insert_self _ _, fun D' hD' hsD' => ?_⟩
        have hsD : ((s, true) : Lit n) ∈ D' := hsD'
        rcases mem_union.mp (h2 hD') with h | h
        · exact absurd hsD ((hΓs D' h).not_mem true)
        · exact absurd hsD (hU'st D' h))
  -- 2. the clause `s ∨ ¬T`
  have r2 : Run (Step .RAT) (fun x => V x ∨ x = s) (Γ ∪ U') [.add W] (insert W (Γ ∪ U')) := by
    refine ⟨not_taut_g0 hT hNs, ?_, ?_, rfl⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact Or.inr rfl
      · exact Or.inl (hNV l hl)
    · refine Or.inr ⟨(s, true), mem_insert_self _ _, fun D' hD' hsD' => ?_⟩
      have hsD : ((s, false) : Lit n) ∈ D' := hsD'
      rcases mem_union.mp hD' with h | h
      · exact absurd hsD ((hΓs D' h).not_mem false)
      · obtain ⟨D₀, hD₀, rfl⟩ := mem_image.mp h
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hD₀
        left
        refine taut_iff.mpr ⟨t.neg, mem_union_left _ (mem_erase.mpr ⟨?_, ?_⟩),
          mem_union_right _ (mem_erase.mpr ⟨?_, ?_⟩)⟩
        · exact fun e => hTs t ht (by rw [← neg_fst t, e])
        · exact mem_insert_of_mem (mem_image_of_mem _ ht)
        · rw [neg_neg]
          exact fun e => hTs t ht (by rw [e, neg_st])
        · rw [neg_neg]
          exact mem_insert_of_mem (mem_singleton_self _)
  -- 3. both guarded copies of `Γ`
  obtain ⟨E3, r3, l3⟩ := run_adds_finset (I := Step .RAT) (V := fun x => V x ∨ x = s)
    (Γ.image (g0 s) ∪ Γ.image (g1 s)) (insert W (Γ ∪ U'))
    (by
      intro C hC Γ' h1 _
      have key : ∀ A ∈ Γ, ∀ b : Bool, ¬ Taut (insert (s, b) A) ∧
          (∀ l ∈ insert (s, b) A, V l.1 ∨ l.1 = s) ∧ Step .RAT Γ' (insert (s, b) A) := by
        intro A hA b
        refine ⟨?_, ?_, Or.inl (rup_of_subset
          (h1 (mem_insert_of_mem (mem_union_left _ hA))) (subset_insert _ _))⟩
        · cases b
          · exact not_taut_g1 (hΓ A hA) (hΓs A hA)
          · exact not_taut_g0 (hΓ A hA) (hΓs A hA)
        · intro l hl
          rcases mem_insert.mp hl with rfl | hl
          · exact Or.inr rfl
          · exact Or.inl (hΓV A hA l hl)
      rcases mem_union.mp hC with h | h
      · obtain ⟨A, hA, rfl⟩ := mem_image.mp h
        exact key A hA true
      · obtain ⟨A, hA, rfl⟩ := mem_image.mp h
        exact key A hA false)
  -- 4. delete the unguarded `Γ`
  obtain ⟨E4, r4, l4⟩ := run_dels_finset (I := Step .RAT) (V := fun x => V x ∨ x = s) Γ
    (insert W (Γ ∪ U') ∪ (Γ.image (g0 s) ∪ Γ.image (g1 s)))
    (fun A hA => mem_union_left _ (mem_insert_of_mem (mem_union_left _ hA)))
  have e4 : (insert W (Γ ∪ U') ∪ (Γ.image (g0 s) ∪ Γ.image (g1 s))) \ Γ
      = Γ₀ ∪ (Γ ∪ units T).image (g1 s) := by
    have notΓ : ∀ (b : Bool) (A : Clause n), insert (s, b) A ∉ Γ :=
      fun b A h => (hΓs _ h).not_mem b (mem_insert_self _ _)
    ext D
    rw [mem_sdiff]
    constructor
    · rintro ⟨hmem, hnot⟩
      rcases mem_union.mp hmem with h | h
      · rcases mem_insert.mp h with rfl | h
        · exact mem_union_left _ (mem_insert_self _ _)
        · rcases mem_union.mp h with h | h
          · exact absurd h hnot
          · obtain ⟨D₀, hD₀, rfl⟩ := mem_image.mp h
            exact mem_union_right _ (mem_image_of_mem _ (mem_union_right _ hD₀))
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (mem_insert_of_mem h)
        · obtain ⟨A, hA, rfl⟩ := mem_image.mp h
          exact mem_union_right _ (mem_image_of_mem _ (mem_union_left _ hA))
    · intro h
      rcases mem_union.mp h with h | h
      · rcases mem_insert.mp h with rfl | h
        · exact ⟨mem_union_left _ (mem_insert_self _ _), notΓ true _⟩
        · obtain ⟨A, hA, rfl⟩ := mem_image.mp h
          exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hA)), notΓ true _⟩
      · obtain ⟨X, hX, rfl⟩ := mem_image.mp h
        refine ⟨?_, notΓ false _⟩
        rcases mem_union.mp hX with hX | hX
        · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hX))
        · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hX)))
  rw [e4] at r4
  -- 5. the branch, guarded
  have h₀ : ∀ D ∈ Γ₀, ((s, true) : Lit n) ∈ D := by
    intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact mem_insert_self _ _
    · obtain ⟨A, _, rfl⟩ := mem_image.mp hD
      exact mem_insert_self _ _
  have hΔs : SFree s (Γ ∪ units T) := by
    intro D hD
    rcases mem_union.mp hD with h | h
    · exact hΓs D h
    · exact hUs D h
  have r5 := run_guard (Γ₀ := Γ₀) h₀ hV hΔs hrun
  have hunit : ({(s, false)} : Clause n) ∈ Γ₀ ∪ Δ'.image (g1 s) := by
    refine mem_union_right _ (mem_image.mpr ⟨∅, hbot, ?_⟩)
    ext l
    simp [g1]
  -- 6. unguard world 0
  obtain ⟨E6, r6, l6⟩ := run_adds_finset (I := Step .RAT) (V := fun x => V x ∨ x = s)
    (insert (negc T) Γ) (Γ₀ ∪ Δ'.image (g1 s))
    (by
      intro C hC Γ' h1 _
      rcases mem_insert.mp hC with rfl | hC
      · exact ⟨hT, fun l hl => Or.inl (hNV l hl), Or.inl (rup_unit (h1 hunit)
          (h1 (mem_union_left _ (mem_insert_self _ _))))⟩
      · exact ⟨hΓ C hC, fun l hl => Or.inl (hΓV C hC l hl), Or.inl (rup_unit (h1 hunit)
          (h1 (mem_union_left _ (mem_insert_of_mem (mem_image_of_mem _ hC)))))⟩)
  -- 7. delete everything else
  obtain ⟨E7, r7, l7⟩ := run_dels_finset (I := Step .RAT) (V := fun x => V x ∨ x = s)
    ((Γ₀ ∪ Δ'.image (g1 s) ∪ insert (negc T) Γ) \ insert (negc T) Γ)
    (Γ₀ ∪ Δ'.image (g1 s) ∪ insert (negc T) Γ) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self subset_union_right] at r7
  refine ⟨E1 ++ ([.add W] ++ (E3 ++ (E4 ++ (E.map (gstep s) ++ (E6 ++ E7))))),
    run_append r1 (run_append r2 (run_append r3 (run_append r4 (run_append r5
      (run_append r6 r7))))), ?_⟩
  have c1 : U'.card ≤ T.card := card_image_le.trans card_image_le
  have c3 : (Γ.image (g0 s) ∪ Γ.image (g1 s)).card ≤ 2 * Γ.card := by
    have := card_union_le (Γ.image (g0 s)) (Γ.image (g1 s))
    have := card_image_le (s := Γ) (f := g0 s)
    have := card_image_le (s := Γ) (f := g1 s)
    omega
  have c6 : (insert (negc T) Γ).card ≤ Γ.card + 1 := card_insert_le _ _
  have cΔ : Δ'.card ≤ Γ.card + T.card + E.length := by
    have := run_card hrun
    have := card_union_le Γ (units T)
    have : (units T).card ≤ T.card := card_image_le
    omega
  have c7 : ((Γ₀ ∪ Δ'.image (g1 s) ∪ insert (negc T) Γ) \ insert (negc T) Γ).card
      ≤ 3 * Γ.card + T.card + E.length + 2 := by
    have := card_le_card (sdiff_subset (s := Γ₀ ∪ Δ'.image (g1 s) ∪ insert (negc T) Γ)
      (t := insert (negc T) Γ))
    have := card_union_le (Γ₀ ∪ Δ'.image (g1 s)) (insert (negc T) Γ)
    have := card_union_le Γ₀ (Δ'.image (g1 s))
    have : Γ₀.card ≤ Γ.card + 1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right card_image_le 1)
    have := card_image_le (s := Δ') (f := g1 s)
    omega
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/-- A run from `Γ ∪ U` is also a run from any larger set, after deleting the surplus. -/
theorem run_from_superset {I : CNF n → Clause n → Prop} {V : Fin n → Prop} {Y X Δ' : CNF n}
    {E : List (DStep n)} (h : Y ⊆ X) (hr : Run I V Y E Δ') :
    ∃ E', Run I V X E' Δ' ∧ E'.length = (X \ Y).card + E.length := by
  obtain ⟨E0, r0, l0⟩ := run_dels_finset (I := I) (V := V) (X \ Y) X sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self h] at r0
  exact ⟨E0 ++ E, run_append r0 hr, by rw [List.length_append, l0]⟩

/-- **Cube cover.** `Γ` on names other than `s`.  For each cube `T` of the list (at most `K`
literals), `Γ` with the units of `T` has a DRAT refutation of at most `S` steps on names other
than `s`.  Then a DRAT run that uses `s` as well leads from `Γ ∪ Λ` to `Γ ∪ Λ` together with
the clauses excluding the cubes. -/
theorem cover_aux {V : Fin n → Prop} (hV : ∀ x, V x → x ≠ s) (S K : ℕ) {Γ : CNF n}
    (hΓ : TautFree Γ) (hΓV : VarsIn V Γ) :
    ∀ (Ts : List (Finset (Lit n))) (Λ : CNF n), TautFree Λ → VarsIn V Λ →
      (∀ T ∈ Ts, (∀ l ∈ T, V l.1) ∧ ¬ Taut (negc T) ∧ T.card ≤ K ∧
        ∃ E Δ', Run (Step .RAT) V (Γ ∪ units T) E Δ' ∧ (∅ : Clause n) ∈ Δ' ∧ E.length ≤ S) →
      ∃ E', Run (Step .RAT) (fun x => V x ∨ x = s) (Γ ∪ Λ) E'
          (Γ ∪ Λ ∪ (Ts.map negc).toFinset) ∧
        E'.length ≤ Ts.length * (2 * S + 7 * Γ.card + 9 * (Λ.card + Ts.length) + 2 * K + 4) := by
  classical
  intro Ts
  induction Ts with
  | nil =>
    intro Λ _ _ _
    exact ⟨[], by show _ = _; simp, by simp⟩
  | cons T Ts ih =>
    intro Λ hΛ hΛV h
    obtain ⟨hTV, hT, hK, E, Δ', hrun, hbot, hS⟩ := h T List.mem_cons_self
    have hsub : Γ ∪ units T ⊆ (Γ ∪ Λ) ∪ units T :=
      union_subset_union subset_union_left subset_rfl
    obtain ⟨E0, r0, l0⟩ := run_from_superset hsub hrun
    have hΓΛ : TautFree (Γ ∪ Λ) := fun D hD => by
      rcases mem_union.mp hD with h | h
      · exact hΓ D h
      · exact hΛ D h
    have hΓΛV : VarsIn V (Γ ∪ Λ) := fun D hD => by
      rcases mem_union.mp hD with h | h
      · exact hΓV D h
      · exact hΛV D h
    obtain ⟨E1, r1, l1⟩ := branch hV hΓΛ hΓΛV hTV hT r0 hbot
    have hΛ' : TautFree (insert (negc T) Λ) := hΛ.insert hT
    have hΛV' : VarsIn V (insert (negc T) Λ) := hΛV.insert (by
      intro l hl
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
      exact hTV t ht)
    obtain ⟨E2, r2, l2⟩ := ih (insert (negc T) Λ) hΛ' hΛV'
      fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    have e1 : insert (negc T) (Γ ∪ Λ) = Γ ∪ insert (negc T) Λ := by
      rw [union_insert]
    have e2 : Γ ∪ insert (negc T) Λ ∪ (Ts.map negc).toFinset
        = Γ ∪ Λ ∪ ((T :: Ts).map negc).toFinset := by
      ext D
      simp only [List.map_cons, List.toFinset_cons, mem_union, mem_insert]
      tauto
    rw [e1] at r1
    rw [e2] at r2
    refine ⟨E1 ++ E2, run_append r1 r2, ?_⟩
    have cd : ((Γ ∪ Λ ∪ units T) \ (Γ ∪ units T)).card ≤ Λ.card := by
      refine card_le_card fun D hD => ?_
      rcases mem_sdiff.mp hD with ⟨h1, h2⟩
      rcases mem_union.mp h1 with h1 | h1
      · rcases mem_union.mp h1 with h1 | h1
        · exact absurd (mem_union_left _ h1) h2
        · exact h1
      · exact absurd (mem_union_right _ h1) h2
    have cu := card_union_le Γ Λ
    have ci : (insert (negc T) Λ).card ≤ Λ.card + 1 := card_insert_le _ _
    have hmono : Ts.length * (2 * S + 7 * Γ.card + 9 * ((insert (negc T) Λ).card + Ts.length)
        + 2 * K + 4) ≤ Ts.length * (2 * S + 7 * Γ.card + 9 * (Λ.card + (Ts.length + 1))
        + 2 * K + 4) := Nat.mul_le_mul_left _ (by omega)
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- **Cube cover, refutation form.** If moreover `Γ` with the clauses excluding the cubes is
refuted in `R` steps, then `Γ` is refuted with the one extra name `s`. -/
theorem cover {V : Fin n → Prop} (hV : ∀ x, V x → x ≠ s) (S K : ℕ) {Γ : CNF n}
    (hΓ : TautFree Γ) (hΓV : VarsIn V Γ) (Ts : List (Finset (Lit n)))
    (h : ∀ T ∈ Ts, (∀ l ∈ T, V l.1) ∧ ¬ Taut (negc T) ∧ T.card ≤ K ∧
      ∃ E Δ', Run (Step .RAT) V (Γ ∪ units T) E Δ' ∧ (∅ : Clause n) ∈ Δ' ∧ E.length ≤ S)
    {Efin : List (DStep n)} {Δ : CNF n}
    (hfin : Run (Step .RAT) (fun x => V x ∨ x = s) (Γ ∪ (Ts.map negc).toFinset) Efin Δ)
    (hbot : (∅ : Clause n) ∈ Δ) :
    ∃ E' Δ', Run (Step .RAT) (fun x => V x ∨ x = s) Γ E' Δ' ∧ (∅ : Clause n) ∈ Δ' ∧
      E'.length ≤ Ts.length * (2 * S + 7 * Γ.card + 9 * Ts.length + 2 * K + 4)
        + Efin.length := by
  obtain ⟨E1, r1, l1⟩ := cover_aux hV S K hΓ hΓV Ts ∅ (fun D hD => absurd hD (notMem_empty D))
    (fun D hD => absurd hD (notMem_empty D)) h
  simp only [union_empty, card_empty, Nat.zero_add] at r1 l1
  exact ⟨E1 ++ Efin, Δ, run_append r1 hfin, hbot, by rw [List.length_append]; omega⟩


end Guard

end Redundancy.TwoWorlds

