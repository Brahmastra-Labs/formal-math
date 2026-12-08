import Redundancy.InPlace.ConstantSpare
import Redundancy.Bridge.Spare

/-!
# DRAT⁻ polynomially simulates DSR⁻ (Theorem 7(d))

One substitution-redundancy step `Γ ⊢ C` with an arbitrary witness `τ` (constants, negations,
permutations, identifications of variables) is simulated by DRAT with two spare names `x`, `w`
(`sr_step_run`), every line being RUP or a blocked clause.  `x` is a switch (`x ↔ ¬C` at the start);
the database is kept in the form `{x ∨ D : D ∈ Γ ∪ {C}} ∪ {x̄ ∨ ρ(D) : D ∈ Γ ∪ {C}}` while `ρ` runs
from `τ` to the identity through single-variable updates `y := literal/constant`
(`elem_run`, `branch_run`); cycles of `τ` are broken through the temporary name `w`.  The two spare
names are then removed by the Davis–Putnam elimination of the library (`ConstantSpare.eliminate_spares`).
-/

namespace Redundancy.DsrVsDrat

open Finset Clausal Systems SpareElimination

variable {N : ℕ}

/-! ### Substitutions -/

/-- The identity substitution. -/
def idS : Subst N := fun v => .inr (v, true)

/-- Apply `σ`, then `s` to the result. -/
def compS (s σ : Subst N) : Subst N := fun v =>
  match σ v with
  | .inl c => .inl c
  | .inr l => substLit s l

/-- The single update `y := t`. -/
def upd (y : Fin N) (t : Bool ⊕ Lit N) : Subst N := fun v => if v = y then t else .inr (v, true)

theorem substLit_compS (s σ : Subst N) (l : Lit N) :
    substLit (compS s σ) l = match substLit σ l with
      | .inl c => .inl c
      | .inr m => substLit s m := by
  obtain ⟨v, b⟩ := l
  simp only [substLit, compS]
  cases hσ : σ v with
  | inl c => simp
  | inr p =>
    obtain ⟨u, e⟩ := p
    cases hs : s u with
    | inl c => cases c <;> cases b <;> cases e <;> simp [hs]
    | inr q =>
      obtain ⟨z, g⟩ := q
      cases g <;> cases b <;> cases e <;> simp [hs]

theorem substLit_upd_ne {y : Fin N} {t : Bool ⊕ Lit N} {m : Lit N} (h : m.1 ≠ y) :
    substLit (upd y t) m = .inr m := by
  obtain ⟨v, b⟩ := m
  simp only [substLit, upd, if_neg h]
  simp

theorem substLit_upd_self (y : Fin N) (t : Bool ⊕ Lit N) (e : Bool) :
    substLit (upd y t) (y, e) = match t with
      | .inl c => .inl (c == e)
      | .inr p => .inr (p.1, p.2 == e) := by
  simp only [substLit, upd, if_true]
  cases t <;> rfl

theorem substLit_idS (l : Lit N) : substLit idS l = .inr l := by
  obtain ⟨v, b⟩ := l
  simp [substLit, idS]

theorem substClause_idS (C : Clause N) : substClause idS C = C := by
  ext p
  rw [mem_substClause]
  constructor
  · rintro ⟨l, hl, h⟩
    rw [substLit_idS] at h
    exact Sum.inr.inj h ▸ hl
  · exact fun h => ⟨p, h, substLit_idS p⟩

theorem substSat_idS {C : Clause N} : SubstSat idS C ↔ Taut C := by
  unfold SubstSat
  rw [substClause_idS]
  constructor
  · rintro (⟨l, -, h⟩ | h)
    · rw [substLit_idS] at h
      cases h
    · exact h
  · exact Or.inr

/-- `τ(C)` and `τ ⊨ C` depend only on `τ` on the variables of `C`. -/
theorem substLit_congr {τ τ' : Subst N} {l : Lit N} (h : τ l.1 = τ' l.1) :
    substLit τ l = substLit τ' l := by
  simp only [substLit, h]

theorem substClause_congr {τ τ' : Subst N} {C : Clause N} (h : ∀ l ∈ C, τ l.1 = τ' l.1) :
    substClause τ C = substClause τ' C := by
  ext p
  rw [mem_substClause, mem_substClause]
  constructor
  · rintro ⟨l, hl, e⟩
    exact ⟨l, hl, by rw [← substLit_congr (h l hl)]; exact e⟩
  · rintro ⟨l, hl, e⟩
    exact ⟨l, hl, by rw [substLit_congr (h l hl)]; exact e⟩

theorem substSat_congr {τ τ' : Subst N} {C : Clause N} (h : ∀ l ∈ C, τ l.1 = τ' l.1) :
    SubstSat τ C ↔ SubstSat τ' C := by
  unfold SubstSat
  rw [substClause_congr h]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨l, hl, e⟩
    exact ⟨l, hl, by rw [← substLit_congr (h l hl)]; exact e⟩
  · rintro ⟨l, hl, e⟩
    exact ⟨l, hl, by rw [substLit_congr (h l hl)]; exact e⟩

/-! ### The guarded image of a clause set -/

open Classical in
/-- `{x̄ ∨ σ(F) : F ∈ Δ, σ ⊭ F}`. -/
noncomputable def guard (x : Fin N) (σ : Subst N) (Δ : CNF N) : CNF N :=
  (Δ.filter fun F => ¬ SubstSat σ F).image fun F => insert (x, false) (substClause σ F)

theorem mem_guard {x : Fin N} {σ : Subst N} {Δ : CNF N} {K : Clause N} :
    K ∈ guard x σ Δ ↔ ∃ F ∈ Δ, ¬ SubstSat σ F ∧ K = insert (x, false) (substClause σ F) := by
  classical
  simp only [guard, mem_image, mem_filter]
  constructor
  · rintro ⟨F, ⟨h1, h2⟩, rfl⟩
    exact ⟨F, h1, h2, rfl⟩
  · rintro ⟨F, h1, h2, rfl⟩
    exact ⟨F, ⟨h1, h2⟩, rfl⟩

theorem card_guard_le (x : Fin N) (σ : Subst N) (Δ : CNF N) : (guard x σ Δ).card ≤ Δ.card := by
  classical
  exact card_image_le.trans (card_filter_le _ _)

theorem guard_congr {x : Fin N} {σ σ' : Subst N} {Δ : CNF N}
    (h : ∀ F ∈ Δ, ∀ l ∈ F, σ l.1 = σ' l.1) : guard x σ Δ = guard x σ' Δ := by
  ext K
  rw [mem_guard, mem_guard]
  constructor
  · rintro ⟨F, hF, hs, rfl⟩
    exact ⟨F, hF, fun h' => hs ((substSat_congr (h F hF)).mpr h'), by rw [substClause_congr (h F hF)]⟩
  · rintro ⟨F, hF, hs, rfl⟩
    exact ⟨F, hF, fun h' => hs ((substSat_congr (h F hF)).mp h'), by rw [substClause_congr (h F hF)]⟩

/-- `b` evaluates `s(l)` to false whenever it evaluates `l` to false. -/
def Sem (s : Subst N) (b : Finset (Lit N)) : Prop :=
  ∀ l, l.neg ∈ b → substLit s l ≠ .inl true ∧ ∀ m, substLit s l = .inr m → m.neg ∈ b

/-- The guarded clause `x̄ ∨ σ(F)` follows by unit propagation from `x̄ ∨ s(σ(F))` (if present)
and clauses that make `s` sound under `x`. -/
theorem guard_rup {x : Fin N} {s σ : Subst N} {Δ Γ' : CNF N}
    (hg : guard x (compS s σ) Δ ⊆ Γ')
    (hsem : ∀ b, Model Γ' b → (x, true) ∈ b → Sem s b) {F : Clause N} (hF : F ∈ Δ)
    (hns : ¬ SubstSat σ F) :
    RUP Γ' (insert (x, false) (substClause σ F)) := by
  refine rup_iff.mpr fun b hb => ?_
  by_contra hc
  push Not at hc
  have hx : (x, true) ∈ b := hc (x, false) (mem_insert_self _ _)
  have hall : ∀ l ∈ substClause σ F, l.neg ∈ b := fun l hl => hc l (mem_insert_of_mem hl)
  have hs := hsem b hb hx
  have claim : ∀ m' ∈ substClause (compS s σ) F, m'.neg ∈ b := by
    intro m' hm'
    obtain ⟨l, hl, e⟩ := mem_substClause.mp hm'
    rw [substLit_compS] at e
    cases hσ : substLit σ l with
    | inl c => rw [hσ] at e; cases e
    | inr m =>
      rw [hσ] at e
      exact (hs m (hall m (mem_substClause.mpr ⟨l, hl, hσ⟩))).2 m' e
  by_cases hsat : SubstSat (compS s σ) F
  · rcases hsat with ⟨l, hl, e⟩ | ht
    · rw [substLit_compS] at e
      cases hσ : substLit σ l with
      | inl c =>
        rw [hσ] at e
        exact hns (Or.inl ⟨l, hl, by rw [hσ]; exact e⟩)
      | inr m =>
        rw [hσ] at e
        exact (hs m (hall m (mem_substClause.mpr ⟨l, hl, hσ⟩))).1 e
    · obtain ⟨v, h1, h2⟩ := ht
      exact hb.1 _ (claim _ h1) (claim _ h2)
  · exact hb.not_all_false (hg (mem_guard.mpr ⟨F, hF, hsat, rfl⟩)) fun l hl => by
      rcases mem_insert.mp hl with rfl | hl
      · exact hx
      · exact claim l hl

/-! ### One update `y := t` under the switch `x` -/

theorem not_taut_singleton (p : Lit N) : ¬ Taut ({p} : Clause N) := by
  rw [taut_iff]
  rintro ⟨l, h1, h2⟩
  rw [mem_singleton] at h1 h2
  exact neg_ne l (h2.trans h1.symm)

theorem taut_of_switch {x : Fin N} {A B : Clause N} (hA : (x, false) ∈ A) (hB : (x, true) ∈ B) :
    Taut (A ∪ B) := ⟨x, mem_union_right _ hB, mem_union_left _ hA⟩

/-- The clauses `x → (y ↔ t)` are blocked on `y` when every clause mentioning `y` contains `x`. -/
theorem defs_run {x y : Fin N} (hyx : y ≠ x) {t : Bool ⊕ Lit N}
    (ht : ∀ p, t = .inr p → p.1 ≠ x ∧ p.1 ≠ y) {Γ0 : CNF N}
    (hy : ∀ D ∈ Γ0, ∀ e, (y, e) ∈ D → (x, true) ∈ D) :
    ∃ (Defs : CNF N) (E : List (DStep N)),
      Run (Step .RAT) (fun _ => True) Γ0 E (Γ0 ∪ Defs) ∧ E.length ≤ 2 ∧ Defs.card ≤ 2 ∧
        ∀ b, Model Defs b → (x, true) ∈ b → Sem (upd y t) b := by
  have hxy : x ≠ y := fun h => hyx h.symm
  have hblock : ∀ (C : Clause N) (c : Bool), (x, false) ∈ C.erase (y, c) → ∀ D ∈ Γ0,
      Lit.neg (y, c) ∈ D → Taut (C.erase (y, c) ∪ D.erase (Lit.neg (y, c))) ∨
        RUP Γ0 (C ∪ D.erase (Lit.neg (y, c))) := fun C c hC D hD hm =>
    Or.inl (taut_of_switch hC (mem_erase.mpr ⟨fun h => hxy (congrArg Prod.fst h), hy D hD _ hm⟩))
  cases t with
  | inl c =>
    refine ⟨{{(x, false), (y, c)}}, [.add {(x, false), (y, c)}], ?_, by simp, by simp, ?_⟩
    · refine ⟨not_taut_insert (not_taut_singleton _) ?_, fun _ _ => trivial,
        Or.inr ⟨(y, c), by simp, hblock _ c ?_⟩, ?_⟩
      · simp [Lit.neg, hxy]
      · simp [hxy]
      · show insert _ Γ0 = _
        rw [union_singleton]
    · intro b hb hx l hl
      have hyc : (y, c) ∈ b := hb.unit (C := {(x, false), (y, c)}) (mem_singleton_self _)
        fun l' h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1
          · exact hx
          · exact absurd (mem_singleton.mp h1) h2
      by_cases hly : l.1 = y
      · obtain ⟨v, e⟩ := l
        obtain rfl : v = y := hly
        rw [substLit_upd_self]
        refine ⟨fun h => ?_, fun m h => nomatch h⟩
        have hce : c = e := by simpa using h
        subst hce
        exact hb.1 _ hyc hl
      · rw [substLit_upd_ne hly]
        exact ⟨fun h => (by cases h), fun m h => by cases h; exact hl⟩
  | inr p =>
    obtain ⟨hpx, hpy⟩ := ht p rfl
    have hnpx : p.neg.1 ≠ x := hpx
    have hnpy : p.neg.1 ≠ y := hpy
    set D1 : Clause N := {(x, false), (y, false), p} with hD1
    set D2 : Clause N := {(x, false), (y, true), p.neg} with hD2
    have hp1 : ∀ c, p ≠ (y, c) := fun c h => hpy (congrArg Prod.fst h)
    have hp2 : ∀ c, p ≠ (x, c) := fun c h => hpx (congrArg Prod.fst h)
    have hn1 : ∀ c, p.neg ≠ (y, c) := fun c h => hnpy (congrArg Prod.fst h)
    have hn2 : ∀ c, p.neg ≠ (x, c) := fun c h => hnpx (congrArg Prod.fst h)
    have hxy' : ∀ c c' : Bool, ((x, c) : Lit N) ≠ (y, c') := fun c c' h => hxy (congrArg Prod.fst h)
    have hyx' : ∀ c c' : Bool, ((y, c) : Lit N) ≠ (x, c') := fun c c' h => hyx (congrArg Prod.fst h)
    have t1 : ¬ Taut D1 := by
      refine not_taut_insert (not_taut_insert (not_taut_singleton _) ?_) ?_
      · rw [mem_singleton]
        exact fun h => hp1 _ h.symm
      · rw [mem_insert, mem_singleton]
        rintro (h | h)
        · exact hxy' _ _ h
        · exact hp2 _ h.symm
    have t2 : ¬ Taut D2 := by
      refine not_taut_insert (not_taut_insert (not_taut_singleton _) ?_) ?_
      · rw [mem_singleton]
        exact fun h => hn1 _ h.symm
      · rw [mem_insert, mem_singleton]
        rintro (h | h)
        · exact hxy' _ _ h
        · exact hn2 _ h.symm
    have m1 : (x, false) ∈ D1.erase (y, false) :=
      mem_erase.mpr ⟨hxy' _ _, mem_insert_self _ _⟩
    have m2 : (x, false) ∈ D2.erase (y, true) :=
      mem_erase.mpr ⟨hxy' _ _, mem_insert_self _ _⟩
    refine ⟨{D1, D2}, [.add D1, .add D2], ?_, by simp, card_le_two, ?_⟩
    · refine ⟨t1, fun _ _ => trivial, Or.inr ⟨(y, false), by simp [hD1], hblock D1 false m1⟩,
        t2, fun _ _ => trivial, Or.inr ⟨(y, true), by simp [hD2], fun D hD hm => ?_⟩, ?_⟩
      · rcases mem_insert.mp hD with rfl | hD
        · refine Or.inl (taut_iff.mpr ⟨p, mem_union_right _ (mem_erase.mpr ⟨hp1 _, by simp [hD1]⟩),
            mem_union_left _ (mem_erase.mpr ⟨hn1 _, by simp [hD2]⟩)⟩)
        · exact Or.inl (taut_of_switch m2
            (mem_erase.mpr ⟨fun h => hxy (congrArg Prod.fst h), hy D hD _ hm⟩))
      · show insert D2 (insert D1 Γ0) = _
        ext K
        simp only [mem_insert, mem_union, mem_singleton]
        tauto
    · intro b hb hx l hl
      by_cases hly : l.1 = y
      · obtain ⟨v, e⟩ := l
        obtain rfl : v = y := hly
        rw [substLit_upd_self]
        refine ⟨fun h => (by cases h), fun m h => ?_⟩
        obtain rfl := Sum.inr.inj h
        cases e
        · -- `ȳ` is false, so `y ∈ b`; `D1` gives `p`
          have hp : p ∈ b := hb.unit (C := D1) (by simp) fun l' h1 h2 => by
            rcases mem_insert.mp h1 with rfl | h1
            · exact hx
            · rcases mem_insert.mp h1 with rfl | h1
              · exact hl
              · exact absurd (mem_singleton.mp h1) h2
          have e1 : Lit.neg ((p.1, p.2 == false) : Lit N) = p := by
            obtain ⟨u, g⟩ := p
            cases g <;> simp [Lit.neg]
          rw [e1]
          exact hp
        · have hp : p.neg ∈ b := hb.unit (C := D2) (by simp) fun l' h1 h2 => by
            rcases mem_insert.mp h1 with rfl | h1
            · exact hx
            · rcases mem_insert.mp h1 with rfl | h1
              · exact hl
              · exact absurd (mem_singleton.mp h1) h2
          have e1 : ((p.1, p.2 == true) : Lit N) = p := by
            obtain ⟨u, g⟩ := p
            cases g <;> simp
          rw [e1]
          exact hp
      · rw [substLit_upd_ne hly]
        exact ⟨fun h => (by cases h), fun m h => by cases h; exact hl⟩

/-- **One update.** From `𝒜 ∪ {x̄ ∨ s(σ(F))}` to `𝒜 ∪ {x̄ ∨ σ(F)}`, for `s = [y := t]`, when every
clause of `𝒜` contains `x`: the definition `x → (y ↔ t)` is blocked, the new guarded clauses are
RUP, and everything else is deleted. -/
theorem elem_run {x y : Fin N} (hyx : y ≠ x) {t : Bool ⊕ Lit N}
    (ht : ∀ p, t = .inr p → p.1 ≠ x ∧ p.1 ≠ y) (σ : Subst N) (Δ 𝒜 : CNF N)
    (hA : ∀ D ∈ 𝒜, (x, true) ∈ D) (hσx : ∀ F ∈ Δ, ∀ l ∈ substClause σ F, l.1 ≠ x) :
    ∃ E, Run (Step .RAT) (fun _ => True) (𝒜 ∪ guard x (compS (upd y t) σ) Δ) E
      (𝒜 ∪ guard x σ Δ) ∧ E.length ≤ 2 * Δ.card + 4 := by
  classical
  set Γ0 := 𝒜 ∪ guard x (compS (upd y t) σ) Δ with hΓ0
  have hy : ∀ D ∈ Γ0, ∀ e, (y, e) ∈ D → (x, true) ∈ D := by
    intro D hD e he
    rcases mem_union.mp hD with hD | hD
    · exact hA D hD
    · exfalso
      obtain ⟨F, -, -, rfl⟩ := mem_guard.mp hD
      rcases mem_insert.mp he with h | h
      · exact hyx (congrArg Prod.fst h)
      · obtain ⟨l, -, e'⟩ := mem_substClause.mp h
        rw [substLit_compS] at e'
        cases hσ : substLit σ l with
        | inl c => rw [hσ] at e'; cases e'
        | inr m =>
          rw [hσ] at e'
          dsimp only at e'
          by_cases hm : m.1 = y
          · obtain ⟨v, g⟩ := m
            obtain rfl : v = y := hm
            rw [substLit_upd_self] at e'
            cases t with
            | inl c => cases e'
            | inr p => exact (ht p rfl).2 (congrArg Prod.fst (Sum.inr.inj e'))
          · rw [substLit_upd_ne hm] at e'
            exact hm (congrArg Prod.fst (Sum.inr.inj e'))
  obtain ⟨Defs, E1, hE1, hl1, hcard, hsem⟩ := defs_run hyx ht hy
  obtain ⟨E2, hE2, hl2⟩ := run_adds_finset (I := Step .RAT) (V := fun _ => True)
    (guard x σ Δ) (Γ0 ∪ Defs) (by
      intro K hK Γ' h1 _
      obtain ⟨F, hF, hs, rfl⟩ := mem_guard.mp hK
      refine ⟨not_taut_insert (fun h => hs (Or.inr h)) fun h => hσx F hF _ h rfl,
        fun _ _ => trivial, Or.inl (guard_rup (s := upd y t)
          ((subset_union_right.trans subset_union_left).trans h1)
          (fun b hb hx => hsem b (hb.mono (subset_union_right.trans h1)) hx) hF hs)⟩)
  have hsub : 𝒜 ∪ guard x σ Δ ⊆ Γ0 ∪ Defs ∪ guard x σ Δ :=
    union_subset_union_left (subset_union_left.trans subset_union_left)
  obtain ⟨E3, hE3, hl3⟩ := run_dels_finset (I := Step .RAT) (V := fun _ => True)
    ((Γ0 ∪ Defs ∪ guard x σ Δ) \ (𝒜 ∪ guard x σ Δ)) (Γ0 ∪ Defs ∪ guard x σ Δ) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hsub] at hE3
  refine ⟨E1 ++ (E2 ++ E3), run_append hE1 (run_append hE2 hE3), ?_⟩
  have h3 : ((Γ0 ∪ Defs ∪ guard x σ Δ) \ (𝒜 ∪ guard x σ Δ)).card ≤ Δ.card + 2 := by
    refine (card_le_card (?_ : _ ⊆ guard x (compS (upd y t) σ) Δ ∪ Defs)).trans
      ((card_union_le _ _).trans (Nat.add_le_add (card_guard_le _ _ _) hcard))
    intro K hK
    simp only [mem_sdiff, mem_union, hΓ0] at hK ⊢
    tauto
  have h2 := card_guard_le x σ Δ
  simp only [List.length_append]
  omega

/-! ### Sequentialising the substitution -/

theorem mem_dom {τ : Subst N} {v : Fin N} : v ∈ dom τ ↔ τ v ≠ .inr (v, true) := by
  simp [dom]

/-- If every moved variable is read by a moved variable, then every moved variable reads a moved
variable (the moved variables form cycles). -/
theorem reads_moved {τ : Subst N}
    (h : ∀ y ∈ dom τ, ∃ v ∈ dom τ, ∃ l, τ v = .inr l ∧ l.1 = y) :
    ∀ v ∈ dom τ, ∃ l, τ v = .inr l ∧ l.1 ∈ dom τ := by
  classical
  let r : Fin N → Option (Fin N) := fun v => match τ v with
    | .inr l => some l.1
    | .inl _ => none
  have hsub : (dom τ).image some ⊆ (dom τ).image r := by
    intro o ho
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ho
    obtain ⟨v, hv, l, hl, rfl⟩ := h y hy
    exact mem_image.mpr ⟨v, hv, by simp only [r, hl]⟩
  have hcard : ((dom τ).image r).card ≤ ((dom τ).image some).card := by
    rw [card_image_of_injective _ (Option.some_injective _)]
    exact card_image_le
  have heq := eq_of_subset_of_card_le hsub hcard
  intro v hv
  have hmem : r v ∈ (dom τ).image some := heq ▸ mem_image_of_mem r hv
  obtain ⟨u, hu, e⟩ := mem_image.mp hmem
  cases hτ : τ v with
  | inl c =>
    simp only [r, hτ] at e
    cases e
  | inr l =>
    simp only [r, hτ] at e
    exact ⟨l, rfl, Option.some.inj e ▸ hu⟩

theorem noX {x : Fin N} {σ : Subst N} (hσ : ∀ v l, v ≠ x → σ v = .inr l → l.1 ≠ x)
    {F : Clause N} (hF : ∀ l ∈ F, l.1 ≠ x) : ∀ l ∈ substClause σ F, l.1 ≠ x := by
  intro p hp
  obtain ⟨l, hl, e⟩ := mem_substClause.mp hp
  obtain ⟨v, b⟩ := l
  simp only [substLit] at e
  cases hv : σ v with
  | inl c => rw [hv] at e; cases e
  | inr q =>
    rw [hv] at e
    have := hσ v q (hF _ hl) hv
    obtain rfl := Sum.inr.inj e
    exact this

/-- A variable that nobody reads is updated first. -/
theorem ready_step {x y : Fin N} (hyx : y ≠ x) (τ : Subst N)
    (hτ : ∀ v l, v ≠ x → τ v = .inr l → l.1 ≠ x) (hur : ∀ v l, τ v = .inr l → l.1 ≠ y)
    (Δ 𝒜 : CNF N) (hA : ∀ D ∈ 𝒜, (x, true) ∈ D) (hΔx : ∀ F ∈ Δ, ∀ l ∈ F, l.1 ≠ x) :
    ∃ E, Run (Step .RAT) (fun _ => True) (𝒜 ∪ guard x τ Δ) E
      (𝒜 ∪ guard x (Function.update τ y (.inr (y, true))) Δ) ∧ E.length ≤ 2 * Δ.card + 4 := by
  set τ' : Subst N := Function.update τ y (.inr (y, true)) with hτ'
  have e : compS (upd y (τ y)) τ' = τ := by
    funext v
    by_cases hv : v = y
    · subst hv
      have h1 : τ' v = .inr (v, true) := by rw [hτ']; exact Function.update_self ..
      simp only [compS, h1]
      rw [substLit_upd_self]
      cases τ v with
      | inl c => simp
      | inr p => simp
    · have h1 : τ' v = τ v := by rw [hτ']; exact Function.update_of_ne hv ..
      simp only [compS, h1]
      cases hτv : τ v with
      | inl c => rfl
      | inr l => exact substLit_upd_ne (hur v l hτv)
  have hτ'x : ∀ v l, v ≠ x → τ' v = .inr l → l.1 ≠ x := by
    intro v l hv h
    by_cases hvy : v = y
    · subst hvy
      rw [hτ', Function.update_self] at h
      obtain rfl := Sum.inr.inj h
      exact hyx
    · rw [hτ', Function.update_of_ne hvy] at h
      exact hτ v l hv h
  have := elem_run hyx (t := τ y) (fun p hp => ⟨hτ y p hyx hp, hur y p hp⟩) τ' Δ 𝒜 hA
    (fun F hF => noX hτ'x (hΔx F hF))
  rwa [e] at this

/-- Readers of `y` read `w` instead. -/
def redirect (τ : Subst N) (y w : Fin N) : Subst N := fun v =>
  match τ v with
  | .inl c => .inl c
  | .inr l => if l.1 = y then .inr (w, l.2) else .inr l

theorem redirect_inl {τ : Subst N} {y w v : Fin N} {c : Bool} (h : τ v = .inl c) :
    redirect τ y w v = .inl c := by
  simp only [redirect, h]

theorem redirect_eq {τ : Subst N} {y w v : Fin N} {l : Lit N} (h : τ v = .inr l) (hl : l.1 = y) :
    redirect τ y w v = .inr (w, l.2) := by
  simp only [redirect, h, if_pos hl]

theorem redirect_ne {τ : Subst N} {y w v : Fin N} {l : Lit N} (h : τ v = .inr l) (hl : l.1 ≠ y) :
    redirect τ y w v = .inr l := by
  simp only [redirect, h, if_neg hl]

/-- **The branch `x = 1` is carried from `τ(Δ)` to `Δ`.** With `w` a second spare name: at most
`2 |dom τ|` single updates, each of at most `2|Δ| + 4` steps. -/
theorem branch_run {x w : Fin N} (hxw : x ≠ w) (Δ 𝒜 : CNF N) (hA : ∀ D ∈ 𝒜, (x, true) ∈ D)
    (hΔx : ∀ F ∈ Δ, ∀ l ∈ F, l.1 ≠ x) (hΔw : ∀ F ∈ Δ, ∀ l ∈ F, l.1 ≠ w) :
    ∀ (k : ℕ) (τ : Subst N), (dom τ).card ≤ k → τ x = .inr (x, true) → τ w = .inr (w, true) →
      (∀ v l, v ≠ x → τ v = .inr l → l.1 ≠ x) →
      ∃ E, Run (Step .RAT) (fun _ => True) (𝒜 ∪ guard x τ Δ) E (𝒜 ∪ guard x idS Δ) ∧
        E.length ≤ k * (2 * (2 * Δ.card + 4)) := by
  classical
  have base : ∀ τ : Subst N, dom τ = ∅ →
      ∃ E, Run (Step .RAT) (fun _ => True) (𝒜 ∪ guard x τ Δ) E (𝒜 ∪ guard x idS Δ) ∧
        E.length ≤ 0 := by
    intro τ h
    have : τ = idS := by
      funext v
      by_contra hv
      have : v ∈ dom τ := mem_dom.mpr hv
      rw [h] at this
      exact absurd this (notMem_empty _)
    subst this
    exact ⟨[], rfl, le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro τ hk _ _ _
    obtain ⟨E, hE, hl⟩ := base τ (card_eq_zero.mp (Nat.le_zero.mp hk))
    exact ⟨E, hE, by omega⟩
  | succ k ih =>
    intro τ hk hτx hτw hτ
    by_cases hdom : dom τ = ∅
    · obtain ⟨E, hE, hl⟩ := base τ hdom
      exact ⟨E, hE, by omega⟩
    have hxd : x ∉ dom τ := fun h => mem_dom.mp h hτx
    have hwd : w ∉ dom τ := fun h => mem_dom.mp h hτw
    have hc : (k + 1) * (2 * (2 * Δ.card + 4)) = k * (2 * (2 * Δ.card + 4)) +
        2 * (2 * Δ.card + 4) := Nat.succ_mul _ _
    -- finishing with a variable `y` that nobody reads
    have finish : ∀ (σ : Subst N) (y : Fin N), y ≠ x → y ≠ w → σ x = .inr (x, true) →
        σ w = .inr (w, true) → (∀ v l, v ≠ x → σ v = .inr l → l.1 ≠ x) →
        (∀ v l, σ v = .inr l → l.1 ≠ y) →
        (∀ v, v ≠ y → v ∉ dom τ → σ v = .inr (v, true)) → y ∈ dom τ →
        ∃ E, Run (Step .RAT) (fun _ => True) (𝒜 ∪ guard x σ Δ) E (𝒜 ∪ guard x idS Δ) ∧
          E.length ≤ k * (2 * (2 * Δ.card + 4)) + (2 * Δ.card + 4) := by
      intro σ y hyx hyw hσx hσw hσ hur hfix hy
      obtain ⟨E1, hE1, hl1⟩ := ready_step hyx σ hσ hur Δ 𝒜 hA hΔx
      set σ' : Subst N := Function.update σ y (.inr (y, true)) with hσ'
      have hd : dom σ' ⊆ (dom τ).erase y := by
        intro v hv
        have hv' := mem_dom.mp hv
        have hvy : v ≠ y := by
          rintro rfl
          exact hv' (by rw [hσ']; exact Function.update_self ..)
        refine mem_erase.mpr ⟨hvy, ?_⟩
        by_contra hvd
        exact hv' (by rw [hσ', Function.update_of_ne hvy]; exact hfix v hvy hvd)
      have hcard : (dom σ').card ≤ k := by
        have := card_le_card hd
        rw [card_erase_of_mem hy] at this
        omega
      obtain ⟨E2, hE2, hl2⟩ := ih σ' hcard
        (by rw [hσ', Function.update_of_ne (Ne.symm hyx)]; exact hσx)
        (by rw [hσ', Function.update_of_ne (Ne.symm hyw)]; exact hσw)
        (by
          intro v l hv h
          by_cases hvy : v = y
          · subst hvy
            rw [hσ', Function.update_self] at h
            obtain rfl := Sum.inr.inj h
            exact hyx
          · rw [hσ', Function.update_of_ne hvy] at h
            exact hσ v l hv h)
      exact ⟨E1 ++ E2, run_append hE1 hE2, by rw [List.length_append]; omega⟩
    by_cases hready : ∃ y ∈ dom τ, ∀ v ∈ dom τ, ∀ l, τ v = .inr l → l.1 ≠ y
    · obtain ⟨y, hy, hur⟩ := hready
      have hyx : y ≠ x := fun h => hxd (h ▸ hy)
      have hyw : y ≠ w := fun h => hwd (h ▸ hy)
      obtain ⟨E, hE, hl⟩ := finish τ y hyx hyw hτx hτw hτ (by
          intro v l h
          by_cases hv : v ∈ dom τ
          · exact hur v hv l h
          · have h' : τ v = .inr (v, true) := not_not.mp fun h'' => hv (mem_dom.mpr h'')
            rw [h'] at h
            obtain rfl := Sum.inr.inj h
            rintro rfl
            exact hv hy)
        (fun v _ hv => not_not.mp fun h'' => hv (mem_dom.mpr h'')) hy
      exact ⟨E, hE, by omega⟩
    · push Not at hready
      have hnr : ∀ y ∈ dom τ, ∃ v ∈ dom τ, ∃ l, τ v = .inr l ∧ l.1 = y := hready
      have hrm := reads_moved hnr
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hdom
      have hyx : y ≠ x := fun h => hxd (h ▸ hy)
      have hyw : y ≠ w := fun h => hwd (h ▸ hy)
      have hfixed : ∀ v, v ∉ dom τ → τ v = .inr (v, true) :=
        fun v hv => not_not.mp fun h'' => hv (mem_dom.mpr h'')
      -- no variable other than `w` reads `w`
      have hwur : ∀ v l, v ≠ w → τ v = .inr l → l.1 ≠ w := by
        intro v l hvw h
        by_cases hv : v ∈ dom τ
        · obtain ⟨l', h1, h2⟩ := hrm v hv
          rw [h] at h1
          obtain rfl := Sum.inr.inj h1
          exact fun e => hwd (e ▸ h2)
        · rw [hfixed v hv] at h
          obtain rfl := Sum.inr.inj h
          exact hvw
      set τ1 : Subst N := redirect τ y w with hτ1
      have e1 : ∀ v, v ≠ w → τ v = compS (upd w (.inr (y, true))) τ1 v := by
        intro v hvw
        cases hτv : τ v with
        | inl c => simp only [compS, hτ1, redirect_inl hτv]
        | inr l =>
          by_cases hl : l.1 = y
          · simp only [compS, hτ1, redirect_eq hτv hl]
            rw [substLit_upd_self]
            obtain ⟨u, g⟩ := l
            obtain rfl : u = y := hl
            simp
          · simp only [compS, hτ1, redirect_ne hτv hl]
            exact (substLit_upd_ne (hwur v l hvw hτv)).symm
      have hg : guard x τ Δ = guard x (compS (upd w (.inr (y, true))) τ1) Δ :=
        guard_congr fun F hF l hl => e1 l.1 (hΔw F hF l hl)
      have hτ1x : ∀ v l, v ≠ x → τ1 v = .inr l → l.1 ≠ x := by
        intro v l hv h
        cases hτv : τ v with
        | inl c => rw [hτ1, redirect_inl hτv] at h; cases h
        | inr l0 =>
          by_cases hl : l0.1 = y
          · rw [hτ1, redirect_eq hτv hl] at h
            obtain rfl := Sum.inr.inj h
            exact fun e => hxw e.symm
          · rw [hτ1, redirect_ne hτv hl] at h
            obtain rfl := Sum.inr.inj h
            exact hτ v _ hv hτv
      obtain ⟨E1, hE1, hl1⟩ := elem_run (x := x) (y := w) (fun h => hxw h.symm)
        (t := .inr (y, true)) (fun p hp => by
          obtain rfl := Sum.inr.inj hp
          exact ⟨hyx, hyw⟩) τ1 Δ 𝒜 hA (fun F hF => noX hτ1x (hΔx F hF))
      rw [← hg] at hE1
      obtain ⟨E2, hE2, hl2⟩ := finish τ1 y hyx hyw
        (by rw [hτ1, redirect_ne hτx (fun e : x = y => hyx e.symm)])
        (by rw [hτ1, redirect_ne hτw (fun e : w = y => hyw e.symm)])
        hτ1x (by
          intro v l h
          cases hτv : τ v with
          | inl c => rw [hτ1, redirect_inl hτv] at h; cases h
          | inr l0 =>
            by_cases hl : l0.1 = y
            · rw [hτ1, redirect_eq hτv hl] at h
              obtain rfl := Sum.inr.inj h
              exact fun e => hyw e.symm
            · rw [hτ1, redirect_ne hτv hl] at h
              obtain rfl := Sum.inr.inj h
              exact hl)
        (by
          intro v hvy hv
          rw [hτ1, redirect_ne (hfixed v hv) hvy]) hy
      exact ⟨E1 ++ E2, run_append hE1 hE2, by rw [List.length_append]; omega⟩

/-! ### One substitution-redundancy step with two spare names -/

/-- The cost of one step: `N` variables, `M` clauses. -/
def stepCost (N M : ℕ) : ℕ := N * (4 * M + 16) + 6 * M + 7

/-- **One SR step in DRAT with two spare names.** If `C` has a permissive SR witness `τ` with
respect to `Γ` (in particular a witness in the sense of Buss and Thapen), and the names `x ≠ w`
occur neither in `Γ`, `C` nor in the image of `τ`, then DRAT derives `Γ ∪ {C}` from `Γ` in at
most `stepCost N |Γ|` steps, every added clause being RUP or blocked. -/
theorem sr_step_run {x w : Fin N} (hxw : x ≠ w) {Γ : CNF N} {C : Clause N} {τ : Subst N}
    (hΓ : TautFree Γ) (hC : ¬ Taut C)
    (hx : ∀ F ∈ insert C Γ, ∀ l ∈ F, l.1 ≠ x) (hw : ∀ F ∈ insert C Γ, ∀ l ∈ F, l.1 ≠ w)
    (hτx : τ x = .inr (x, true)) (hτw : τ w = .inr (w, true))
    (hτ : ∀ v l, v ≠ x → τ v = .inr l → l.1 ≠ x) (hwit : WeakWitness Γ C τ) :
    ∃ E, Run (Step .RAT) (fun _ => True) Γ E (insert C Γ) ∧ E.length ≤ stepCost N Γ.card := by
  classical
  set Δ : CNF N := insert C Γ with hΔ
  set 𝒜 : CNF N := Δ.image (insert (x, true)) with h𝒜
  set U : CNF N := C.image (fun c => {(x, false), c.neg}) with hU
  set X : Clause N := insert (x, true) C with hX
  have hΔt : TautFree Δ := hΓ.insert hC
  have hCx : ∀ l ∈ C, l.1 ≠ x := hx C (mem_insert_self _ _)
  have hΓx : ∀ D ∈ Γ, ∀ l ∈ D, l.1 ≠ x := fun D hD => hx D (mem_insert_of_mem hD)
  have hA : ∀ D ∈ 𝒜, (x, true) ∈ D := by
    intro D hD
    obtain ⟨D0, -, rfl⟩ := mem_image.mp hD
    exact mem_insert_self _ _
  have hXA : X ∈ 𝒜 := mem_image.mpr ⟨C, mem_insert_self _ _, rfl⟩
  have noxU : ∀ D ∈ Γ ∪ U, (x, true) ∉ D := by
    intro D hD h
    rcases mem_union.mp hD with hD | hD
    · exact hΓx D hD _ h rfl
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hD
      rcases mem_insert.mp h with h | h
      · cases h
      · exact hCx c hc (congrArg Prod.fst (mem_singleton.mp h)).symm
  -- phase 0a: the clauses `x̄ ∨ c̄`
  obtain ⟨E0, hE0, hl0⟩ := run_adds_finset (I := Step .RAT) (V := fun _ => True) U Γ (by
    intro K hK Γ' _ h2
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hK
    refine ⟨not_taut_insert (not_taut_singleton _) ?_, fun _ _ => trivial,
      Or.inr ⟨(x, false), mem_insert_self _ _, fun D hD hm => absurd hm (noxU D (h2 hD))⟩⟩
    rw [mem_singleton]
    exact fun h => hCx c hc (congrArg Prod.fst h).symm)
  -- phase 0b: `x ∨ C`
  have hXt : ¬ Taut X := not_taut_insert hC fun h => hCx _ h rfl
  have hE0b : Run (Step .RAT) (fun _ => True) (Γ ∪ U) [.add X] (insert X (Γ ∪ U)) := by
    refine ⟨hXt, fun _ _ => trivial, Or.inr ⟨(x, true), mem_insert_self _ _, fun D hD hm => ?_⟩,
      rfl⟩
    rcases mem_union.mp hD with hD | hD
    · exact absurd rfl (hΓx D hD _ hm)
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hD
      refine Or.inl (taut_iff.mpr ⟨c, mem_union_left _ (mem_erase.mpr
        ⟨fun h => hCx c hc (congrArg Prod.fst h), mem_insert_of_mem hc⟩),
        mem_union_right _ (mem_erase.mpr ⟨fun h => hCx c hc (congrArg Prod.fst h), ?_⟩)⟩)
      exact mem_insert_of_mem (mem_singleton_self _)
  -- phase 0c: both branches
  obtain ⟨E1, hE1, hl1⟩ := run_adds_finset (I := Step .RAT) (V := fun _ => True)
    (𝒜 ∪ guard x τ Δ) (insert X (Γ ∪ U)) (by
    intro K hK Γ' h1 _
    rcases mem_union.mp hK with hK | hK
    · obtain ⟨D, hD, rfl⟩ := mem_image.mp hK
      refine ⟨not_taut_insert (hΔt D hD) fun h => hx D hD _ h rfl, fun _ _ => trivial, Or.inl ?_⟩
      rcases mem_insert.mp hD with rfl | hD
      · exact rup_of_subset (h1 (mem_insert_self _ _)) subset_rfl
      · exact rup_of_subset (h1 (mem_insert_of_mem (mem_union_left _ hD))) (subset_insert _ _)
    · obtain ⟨F, hF, hs, rfl⟩ := mem_guard.mp hK
      refine ⟨not_taut_insert (fun h => hs (Or.inr h))
        fun h => noX hτ (hx F hF) _ h rfl, fun _ _ => trivial, Or.inl ?_⟩
      have hr := (hwit F hF).resolve_left hs
      refine rup_iff.mpr fun b hb => ?_
      by_contra hc
      push Not at hc
      have hxb : (x, true) ∈ b := hc (x, false) (mem_insert_self _ _)
      have hm : Model (Γ ∪ C.image fun l => {l.neg}) b := by
        refine ⟨hb.1, fun D hD => ?_⟩
        rcases mem_union.mp hD with hD | hD
        · exact hb.2 D (h1 (mem_insert_of_mem (mem_union_left _ hD)))
        · obtain ⟨c, hc', rfl⟩ := mem_image.mp hD
          refine Or.inl ⟨c.neg, mem_singleton_self _, ?_⟩
          refine hb.unit (C := {(x, false), c.neg})
            (h1 (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hc'))))
            fun l' h1' h2' => ?_
          rcases mem_insert.mp h1' with rfl | h1'
          · exact hxb
          · exact absurd (mem_singleton.mp h1') h2'
      obtain ⟨l, hl, hn⟩ := rup_iff.mp hr b hm
      exact hn (hc l (mem_insert_of_mem hl)))
  -- phase 0d: delete the rest
  obtain ⟨E2, hE2, hl2⟩ := run_dels_finset (I := Step .RAT) (V := fun _ => True)
    ((insert X (Γ ∪ U) ∪ (𝒜 ∪ guard x τ Δ)) \ (𝒜 ∪ guard x τ Δ))
    (insert X (Γ ∪ U) ∪ (𝒜 ∪ guard x τ Δ)) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self subset_union_right] at hE2
  -- phase 1: the updates
  obtain ⟨E3, hE3, hl3⟩ := branch_run hxw Δ 𝒜 hA hx hw (dom τ).card τ le_rfl hτx hτw hτ
  -- phase 2: merge the branches
  obtain ⟨E4, hE4, hl4⟩ := run_adds_finset (I := Step .RAT) (V := fun _ => True)
    Δ (𝒜 ∪ guard x idS Δ) (by
    intro D hD Γ' h1 _
    refine ⟨hΔt D hD, fun _ _ => trivial, Or.inl (rup_iff.mpr fun b hb => ?_)⟩
    by_contra hc
    push Not at hc
    have hxb : (x, true) ∈ b := hb.unit (C := insert (x, true) D)
      (h1 (mem_union_left _ (mem_image_of_mem _ hD))) fun l' h1' h2' => by
        rcases mem_insert.mp h1' with rfl | h1'
        · exact absurd rfl h2'
        · exact hc l' h1'
    refine hb.not_all_false (C := insert (x, false) D) (h1 (mem_union_right _
      (mem_guard.mpr ⟨D, hD, fun h => hΔt D hD (substSat_idS.mp h), by rw [substClause_idS]⟩)))
      fun l hl => ?_
    rcases mem_insert.mp hl with rfl | hl
    · exact hxb
    · exact hc l hl)
  obtain ⟨E5, hE5, hl5⟩ := run_dels_finset (I := Step .RAT) (V := fun _ => True)
    ((𝒜 ∪ guard x idS Δ ∪ Δ) \ Δ) (𝒜 ∪ guard x idS Δ ∪ Δ) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self subset_union_right] at hE5
  refine ⟨E0 ++ ([.add X] ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))))),
    run_append hE0 (run_append hE0b (run_append hE1 (run_append hE2 (run_append hE3
      (run_append hE4 hE5))))), ?_⟩
  have cU : U.card ≤ 2 * N := card_image_le.trans (card_clause_le C)
  have cΔ : Δ.card ≤ Γ.card + 1 := card_insert_le _ _
  have cA : 𝒜.card ≤ Δ.card := card_image_le
  have cG := card_guard_le x τ Δ
  have cG' := card_guard_le x idS Δ
  have c1 : (𝒜 ∪ guard x τ Δ).card ≤ 2 * Δ.card := (card_union_le _ _).trans (by omega)
  have c2 : ((insert X (Γ ∪ U) ∪ (𝒜 ∪ guard x τ Δ)) \ (𝒜 ∪ guard x τ Δ)).card ≤
      1 + Γ.card + 2 * N := by
    refine (card_le_card (?_ : _ ⊆ insert X (Γ ∪ U))).trans ((card_insert_le _ _).trans ?_)
    · intro K hK
      simp only [mem_sdiff, mem_union] at hK
      tauto
    · have := card_union_le Γ U
      omega
  have c5 : ((𝒜 ∪ guard x idS Δ ∪ Δ) \ Δ).card ≤ 2 * Δ.card := by
    refine (card_le_card (?_ : _ ⊆ 𝒜 ∪ guard x idS Δ)).trans ((card_union_le _ _).trans (by omega))
    intro K hK
    simp only [mem_sdiff, mem_union] at hK ⊢
    tauto
  have cdom : (dom τ).card ≤ N := by
    have := card_le_univ (dom τ)
    simpa using this
  have c3 : (dom τ).card * (2 * (2 * Δ.card + 4)) ≤ N * (2 * (2 * (Γ.card + 1) + 4)) :=
    Nat.mul_le_mul cdom (by omega)
  have e3 : N * (2 * (2 * (Γ.card + 1) + 4)) = N * (4 * Γ.card + 12) := by ring
  simp only [List.length_append, List.length_cons, List.length_nil, stepCost]
  have e4 : N * (4 * Γ.card + 16) = N * (4 * Γ.card + 12) + 4 * N := by ring
  omega

/-! ### Transport to `n + 2` variables -/

variable {n : ℕ}

/-- The embedding of the `n` variables into `n + 2` names. -/
abbrev emb (n : ℕ) : Fin n → Fin (n + 2) := Fin.castLE (Nat.le_add_right n 2)

theorem emb_injective : Function.Injective (emb n) := Fin.castLE_injective _

theorem emb_ne (v : Fin n) {k : Fin (n + 2)} (hk : n ≤ k.val) : emb n v ≠ k := by
  intro h
  have := congrArg Fin.val h
  simp only [emb, Fin.val_castLE] at this
  have := v.isLt
  omega

/-- A substitution on `n` variables, read on `n + 2` names: the two new names are fixed and
never read. -/
def lift2 (τ : Subst n) : Subst (n + 2) := fun v =>
  if h : v.val < n then
    match τ ⟨v.val, h⟩ with
    | .inl c => .inl c
    | .inr l => .inr (mapL (emb n) l)
  else .inr (v, true)

theorem lift2_emb (τ : Subst n) (v : Fin n) :
    lift2 τ (emb n v) = match τ v with
      | .inl c => .inl c
      | .inr l => .inr (mapL (emb n) l) := by
  have h : (emb n v).val < n := v.isLt
  have e : (⟨(emb n v).val, h⟩ : Fin n) = v := Fin.ext rfl
  simp only [lift2, dif_pos h, e]

theorem lift2_new (τ : Subst n) {k : Fin (n + 2)} (hk : n ≤ k.val) :
    lift2 τ k = .inr (k, true) := by
  simp only [lift2, dif_neg (Nat.not_lt.mpr hk)]

theorem lift2_image (τ : Subst n) {v k : Fin (n + 2)} {l : Lit (n + 2)} (hk : n ≤ k.val)
    (hv : v ≠ k) (h : lift2 τ v = .inr l) : l.1 ≠ k := by
  by_cases hvn : v.val < n
  · simp only [lift2, dif_pos hvn] at h
    cases hτ : τ ⟨v.val, hvn⟩ with
    | inl c => rw [hτ] at h; cases h
    | inr l0 =>
      rw [hτ] at h
      obtain rfl := Sum.inr.inj h
      exact emb_ne _ hk
  · simp only [lift2, dif_neg hvn] at h
    obtain rfl := Sum.inr.inj h
    exact hv

theorem substLit_lift2 (τ : Subst n) (l : Lit n) :
    substLit (lift2 τ) (mapL (emb n) l) = match substLit τ l with
      | .inl c => .inl c
      | .inr m => .inr (mapL (emb n) m) := by
  obtain ⟨v, b⟩ := l
  simp only [substLit, mapL, lift2_emb]
  cases τ v <;> rfl

theorem substClause_lift2 (τ : Subst n) (D : Clause n) :
    substClause (lift2 τ) (mapC (emb n) D) = mapC (emb n) (substClause τ D) := by
  ext p
  rw [mem_substClause]
  constructor
  · rintro ⟨l', hl', e⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hl'
    rw [substLit_lift2] at e
    cases hσ : substLit τ l with
    | inl c => rw [hσ] at e; cases e
    | inr m =>
      rw [hσ] at e
      obtain rfl := Sum.inr.inj e
      exact mem_image_of_mem _ (mem_substClause.mpr ⟨l, hl, hσ⟩)
  · intro hp
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
    obtain ⟨l, hl, e⟩ := mem_substClause.mp hm
    exact ⟨mapL (emb n) l, mem_image_of_mem _ hl, by rw [substLit_lift2, e]⟩

theorem substSat_lift2 {τ : Subst n} {D : Clause n} (h : SubstSat τ D) :
    SubstSat (lift2 τ) (mapC (emb n) D) := by
  rcases h with ⟨l, hl, e⟩ | ht
  · exact Or.inl ⟨mapL (emb n) l, mem_image_of_mem _ hl, by rw [substLit_lift2, e]⟩
  · right
    rw [substClause_lift2]
    exact (taut_map emb_injective).mpr ht

theorem weakWitness_lift2 {Γ : CNF n} {C : Clause n} {τ : Subst n} (h : WeakWitness Γ C τ) :
    WeakWitness (mapF (emb n) Γ) (mapC (emb n) C) (lift2 τ) := by
  intro D' hD'
  rw [← mapF_insert] at hD'
  obtain ⟨D, hD, rfl⟩ := mem_image.mp hD'
  rcases h D hD with hs | hr
  · exact Or.inl (substSat_lift2 hs)
  · right
    rw [substClause_lift2]
    have e : mapF (emb n) (Γ ∪ C.image fun l => {l.neg}) =
        mapF (emb n) Γ ∪ (mapC (emb n) C).image fun l => {l.neg} := by
      unfold mapF mapC
      rw [image_union, image_image, image_image]
      congr 1
    rw [← e]
    exact (rup_map emb_injective).mpr hr

/-! ### The simulation -/

/-- **One step of DSR⁻, permissive form**: RUP, or a clause with a permissive substitution witness
(`WeakWitness`); it contains the steps of Buss and Thapen's DSR⁻. -/
def WeakStep (Γ : CNF n) (C : Clause n) : Prop := RUP Γ C ∨ ∃ τ, WeakWitness Γ C τ

theorem weakStep_of_sr {Γ : CNF n} {C : Clause n} (h : Step .SR Γ C) : WeakStep Γ C := by
  rcases h with h | ⟨τ, hτ⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ, (weakWitness_iff Γ C τ).mpr (Clausal.srLiteral_sr hτ)⟩

theorem stepCost_mono {N M M' : ℕ} (h : M ≤ M') : stepCost N M ≤ stepCost N M' := by
  unfold stepCost
  have := Nat.mul_le_mul_left N (show 4 * M + 16 ≤ 4 * M' + 16 by omega)
  omega

/-- **A run of DSR⁻ (permissive form, arbitrary deletion) is simulated by DRAT with two spare
names**, at most `stepCost (n + 2) (|Γ| + |E|)` steps for each step. -/
theorem weak_run_twoSpare {V : Fin n → Prop} {Γ Γ' : CNF n} {E : List (DStep n)}
    (hΓ : TautFree Γ) (h : Run WeakStep V Γ E Γ') :
    ∃ E', Run (Step .RAT) (fun _ => True) (mapF (emb n) Γ) E' (mapF (emb n) Γ') ∧
      E'.length ≤ E.length * stepCost (n + 2) (Γ.card + E.length) := by
  classical
  have hf := emb_injective (n := n)
  have key := sim (I := WeakStep) (V := V) (I' := Step .RAT) (V' := fun _ => True)
    (mapF (emb n)) TautFree (Γ.card + E.length) (stepCost (n + 2) (Γ.card + E.length))
    (by
      intro Δ C hP hM hC _ hI
      refine ⟨hP.insert hC, ?_⟩
      rw [mapF_insert]
      have hCt : ¬ Taut (mapC (emb n) C) := fun h => hC ((taut_map hf).mp h)
      rcases hI with hr | ⟨τ, hτ⟩
      · refine ⟨[.add (mapC (emb n) C)], ⟨hCt, fun _ _ => trivial,
          Or.inl ((rup_map hf).mpr hr), rfl⟩, ?_⟩
        simp only [List.length_cons, List.length_nil, stepCost]
        omega
      · have hΔt : TautFree (mapF (emb n) Δ) := by
          intro D hD
          obtain ⟨D0, hD0, rfl⟩ := mem_image.mp hD
          exact fun h => hP D0 hD0 ((taut_map hf).mp h)
        have hvars : ∀ (k : Fin (n + 2)), n ≤ k.val →
            ∀ F ∈ insert (mapC (emb n) C) (mapF (emb n) Δ), ∀ l ∈ F, l.1 ≠ k := by
          intro k hk F hF l hl
          rw [← mapF_insert] at hF
          obtain ⟨F0, -, rfl⟩ := mem_image.mp hF
          obtain ⟨l0, -, rfl⟩ := mem_image.mp hl
          exact emb_ne _ hk
        obtain ⟨E', hE', hl⟩ := sr_step_run (x := ⟨n, by omega⟩) (w := ⟨n + 1, by omega⟩)
          (fun h => by simpa using congrArg Fin.val h) hΔt hCt
          (hvars _ le_rfl) (hvars _ (Nat.le_succ n)) (lift2_new τ le_rfl)
          (lift2_new τ (Nat.le_succ n)) (fun v l hv h => lift2_image τ le_rfl hv h)
          (weakWitness_lift2 hτ)
        refine ⟨E', hE', hl.trans (stepCost_mono ?_)⟩
        have : (mapF (emb n) Δ).card ≤ Δ.card := card_image_le
        omega)
    (by
      intro Δ C hP _ hC
      refine ⟨fun D hD => hP D (mem_of_mem_erase hD),
        [.del (mapC (emb n) C)], ⟨(mem_mapF hf).mpr hC, (mapF_erase hf C Δ).symm⟩, ?_⟩
      simp only [List.length_cons, List.length_nil, stepCost]
      omega)
    E Γ Γ' hΓ le_rfl h
  exact key.2

/-- **Permissive DSR⁻ in DRAT with two new variables.** A refutation of `F` with `s` steps, each
RUP, a deletion, or a clause with a permissive substitution witness, gives a DRAT refutation of
`F` read over `n + 2` variables with at most `s · stepCost (n + 2) (|F| + s)` steps; every added
clause is RUP or blocked. -/
theorem weak_twoSpare (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) {E : List (DStep n)} {Γ' : CNF n}
    (hrun : Run WeakStep (Occurs F) F E Γ') (he : (∅ : Clause n) ∈ Γ') :
    ∃ D : List (DStep (n + 2)),
      DRefutesFrom .RAT (full (n + 2)) (embed (Nat.le_add_right n 2) F) D ∧
        D.length ≤ E.length * stepCost (n + 2) (F.card + E.length) := by
  obtain ⟨E', hE', hl⟩ := weak_run_twoSpare hF hrun
  refine ⟨E', ?_, hl⟩
  rw [embed_eq_mapF]
  exact (dRefutesFrom_iff .RAT _ _ _).mpr ((dRefutationOf_iff _ _).mpr ⟨_,
    run_mono (fun _ _ _ hI => hI) (fun x _ => Hosting.occurs_full _ x) hE',
    empty_mem_mapF.mpr he⟩)

/-- **DSR⁻ in DRAT with two new variables** (Buss and Thapen's rule). -/
theorem dsr_twoSpare (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) {E : List (DStep n)}
    (h : DRefutes .SR F E) :
    ∃ D : List (DStep (n + 2)),
      DRefutesFrom .RAT (full (n + 2)) (embed (Nat.le_add_right n 2) F) D ∧
        D.length ≤ E.length * stepCost (n + 2) (F.card + E.length) := by
  obtain ⟨Γ', hrun, he⟩ := (dRefutationOf_iff E F).mp ((dRefutesFrom_iff .SR F E F).mp h)
  exact weak_twoSpare F hF
    (run_mono (fun _ _ _ hI => weakStep_of_sr hI) (fun _ hx => hx) hrun) he

/-- The bound of the simulation, as a function of `n + |F| + s`. -/
noncomputable def dsrBound (x : ℕ) : ℕ := ConstantSpare.spareBound 2 (x + x * stepCost (x + 2) x)

theorem polyBound_stepCost : PolyBound fun x : ℕ => stepCost (x + 2) x := by
  refine ⟨39, 2, fun x => ?_⟩
  show (x + 2) * (4 * x + 16) + 6 * x + 7 ≤ 39 * (x + 1) ^ 2
  nlinarith [Nat.zero_le x, Nat.zero_le (x * x)]

theorem polyBound_dsrBound : PolyBound dsrBound :=
  InPlaceER.polyBound_comp (f := ConstantSpare.spareBound 2)
    (g := fun x => x + x * stepCost (x + 2) x) (ConstantSpare.polyBound_spareBound 2)
    (InPlaceER.polyBound_add InPlaceER.polyBound_id
      (InPlaceER.polyBound_mul InPlaceER.polyBound_id polyBound_stepCost))

theorem stepCost_diag_mono {a b : ℕ} (h : a ≤ b) : stepCost (a + 2) a ≤ stepCost (b + 2) b := by
  refine (stepCost_mono (N := a + 2) h).trans ?_
  unfold stepCost
  have := Nat.mul_le_mul_right (4 * b + 16) (show a + 2 ≤ b + 2 by omega)
  omega

theorem dsrBound_mono : Monotone dsrBound := fun _ _ h =>
  ConstantSpare.spareBound_mono 2 (Nat.add_le_add h (Nat.mul_le_mul h (stepCost_diag_mono h)))

/-- **DRAT⁻ polynomially simulates DSR⁻, permissive form.** Let `F` be a CNF without tautological
clauses in which every variable occurs. A refutation of `F` with `s` steps, each RUP, a deletion
or a clause with a permissive substitution witness (`Γ ∧ C̄ ⊢₁ (Γ ∧ C)|τ`), gives a DRAT⁻
refutation of `F` with at most `dsrBound (n + |F| + s)` steps. -/
theorem weak_to_drat (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    {E : List (DStep n)} {Γ' : CNF n} (hrun : Run WeakStep (Occurs F) F E Γ')
    (he : (∅ : Clause n) ∈ Γ') :
    ∃ D : List (DStep n), DRefutes .RAT F D ∧ D.length ≤ dsrBound (n + F.card + E.length) := by
  obtain ⟨D2, hD2, hl2⟩ := weak_twoSpare F hF hrun he
  obtain ⟨D, hD, hl⟩ := ConstantSpare.eliminate_spares F hF 2 D2 hD2
  refine ⟨D, ConstantSpare.dRefutes_of_full hocc hD, ?_⟩
  set x := n + F.card + E.length with hx
  have h2 : E.length * stepCost (n + 2) (F.card + E.length) ≤ x * stepCost (x + 2) x :=
    Nat.mul_le_mul (by omega) ((stepCost_mono (N := n + 2)
      (show F.card + E.length ≤ x by omega)).trans (by
        unfold stepCost
        have := Nat.mul_le_mul_right (4 * x + 16) (show n + 2 ≤ x + 2 by omega)
        omega))
  have h4 : F.card + D2.length ≤ x + x * stepCost (x + 2) x := by omega
  exact (Nat.le_add_left D.length F.card).trans (hl.trans (ConstantSpare.spareBound_mono 2 h4))

/-- **DRAT⁻ polynomially simulates DSR⁻.** Let `F` be a CNF without tautological clauses in which
every variable occurs. A DSR⁻ refutation of `F` with `s` steps gives a DRAT⁻ refutation of `F`
with at most `dsrBound (n + |F| + s)` steps, a polynomial (`polyBound_dsrBound`). -/
theorem dsr_to_drat (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    {E : List (DStep n)} (h : DRefutes .SR F E) :
    ∃ D : List (DStep n), DRefutes .RAT F D ∧ D.length ≤ dsrBound (n + F.card + E.length) := by
  obtain ⟨Γ', hrun, he⟩ := (dRefutationOf_iff E F).mp ((dRefutesFrom_iff .SR F E F).mp h)
  exact weak_to_drat F hF hocc
    (run_mono (fun _ _ _ hI => weakStep_of_sr hI) (fun _ hx => hx) hrun) he

/-- **The five systems with deletion coincide.** DRAT⁻ and DSR⁻ polynomially simulate each other
(DRAT⁻ steps are DSR⁻ steps). -/
theorem dsr_iff_drat (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x) :
    (∀ E, DRefutes .RAT F E → DRefutes .SR F E) ∧
    (∀ E, DRefutes .SR F E → ∃ D, DRefutes .RAT F D ∧
      D.length ≤ dsrBound (n + F.card + E.length)) :=
  ⟨fun E h => (dRefutes_iff .SR F E).mpr
      (dRefutation_mono (R := .RAT) (R' := .SR) (by decide) hF ((dRefutes_iff .RAT F E).mp h)),
    fun _ h => dsr_to_drat F hF hocc h⟩

/-- **The two open questions are one.** DSR⁻ polynomially simulates extended resolution if and
only if DRAT⁻ does. -/
theorem dsrSimulatesER_iff_drat :
    (∃ q, Poly q ∧ DsrSimulatesER q) ↔ ∃ q, Poly q ∧ DratSimulatesER q := by
  constructor
  · rintro ⟨q, ⟨C, k, hC⟩, hq⟩
    refine ⟨fun x => dsrBound (x + C * (x + 1) ^ k),
      InPlaceER.polyBound_comp polyBound_dsrBound
        (InPlaceER.polyBound_add InPlaceER.polyBound_id ⟨C, k, fun _ => le_rfl⟩), ?_⟩
    intro n N h F hF hocc E hE
    obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
    obtain ⟨D', hD', hl'⟩ := dsr_to_drat F hF hocc hD
    refine ⟨D', hD', hl'.trans (dsrBound_mono ?_)⟩
    have := hl.trans (hC _)
    omega
  · rintro ⟨q, hp, hq⟩
    refine ⟨q, hp, fun n N h F hF hocc E hE => ?_⟩
    obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
    exact ⟨D, (dsr_iff_drat F hF hocc).1 D hD, hl⟩

end Redundancy.DsrVsDrat

namespace Redundancy

/-- `DsrVsDrat.dsr_iff_drat` with the polynomial `DsrVsDrat.dsrBound`. -/
theorem Bridge.dratSimulatesDSR : DRATSimulatesDSR :=
  ⟨DsrVsDrat.dsrBound, DsrVsDrat.polyBound_dsrBound, fun _ F hF hocc =>
    DsrVsDrat.dsr_iff_drat F hF hocc⟩

/-- `DsrVsDrat.dsrSimulatesER_iff_drat`. -/
theorem Bridge.dsrSimulatesER_iff_drat : DsrSimulatesERIffDrat :=
  DsrVsDrat.dsrSimulatesER_iff_drat

end Redundancy
