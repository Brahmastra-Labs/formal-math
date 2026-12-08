import Redundancy.InPlace.UnitPropagation
import Redundancy.Clausal.Deletion

/-!
# The permissive rule inside the rule of Buss and Thapen

One step of the permissive form of substitution redundancy (`Clausal.PermissiveWitness`) is
replaced by at most `n + 1` steps of Buss and Thapen's rule or RUP, followed by deletions of
auxiliary clauses, reaching the same set (`sim`). Used for Theorem 9 and Proposition 17 with
the rule of Buss and Thapen.
-/

namespace Redundancy

namespace Clausal

open Redundancy XorRigidity XorExpansion DeletionLemmas

variable {n : ℕ}

theorem neg_not_mem_of_freeOf {C : Clause n} {l : Lit n} (h : FreeOf C l) : l.neg ∉ C :=
  h (!l.2)

end Clausal

end Redundancy

namespace Redundancy

namespace PermissiveSteps

open Clausal Systems Finset

variable {n : ℕ}

/-- Buss and Thapen's witness condition, clause by clause, with unit propagation. -/
theorem witness_iff_up {Γ : CNF n} {C : Clause n} {τ : Subst n} :
    Witness Γ C τ ↔ SubstSat τ C ∧ ∀ D ∈ Γ,
      SubstSat τ D ∨ UP (restrict (falsifier C) Γ ∪ units (negate (substClause τ D))) := by
  rw [witness_iff_propagate]
  simp only [up_iff_propagate]

theorem model_units {Γ : CNF n} {s b : Finset (Lit n)} :
    SpareElimination.Model (Γ ∪ units s) b ↔ SpareElimination.Model Γ b ∧ s ⊆ b := by
  constructor
  · intro hm
    refine ⟨hm.mono subset_union_left, fun l hl => ?_⟩
    exact hm.unit (mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩)) (l := l)
      fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
  · rintro ⟨hm, hs⟩
    refine ⟨hm.1, fun D hD => ?_⟩
    rcases mem_union.mp hD with hD | hD
    · exact hm.2 D hD
    · obtain ⟨l, hl, rfl⟩ := mem_units.mp hD
      exact Or.inl ⟨l, mem_singleton_self _, hs hl⟩

theorem upRefutes_units {Γ : CNF n} {s : Finset (Lit n)} :
    UP (Γ ∪ units s) ↔ ∀ b, SpareElimination.Model Γ b → s ⊆ b → False := by
  rw [SpareElimination.upRefutes_iff]
  constructor
  · intro h b hb hs
    exact h ⟨b, model_units.mpr ⟨hb, hs⟩⟩
  · rintro h ⟨b, hb⟩
    obtain ⟨hb, hs⟩ := model_units.mp hb
    exact h b hb hs

theorem card_le_of_not_taut {C : Clause n} (hC : ¬ Taut C) : C.card ≤ n := by
  have hinj : Set.InjOn Prod.fst (C : Set (Lit n)) := by
    intro l hl l' hl' e
    rcases SpareElimination.eq_or_eq_neg e with h | h
    · exact h
    · exfalso
      refine hC (SpareElimination.taut_iff.mpr ⟨l', hl', ?_⟩)
      rw [← h]
      exact hl
  rw [← card_image_of_injOn hinj]
  exact (card_le_univ _).trans (by simp)

theorem card_substClause_le (τ : Subst n) (C : Clause n) : (substClause τ C).card ≤ C.card := by
  unfold substClause
  refine (card_biUnion_le_card_mul _ _ 1 fun l _ => ?_).trans (by simp)
  cases substLit τ l <;> simp

/-- `comp a τ`: the substitution `x ↦ a(τ(x))`; constants are kept. -/
def comp (a τ : Subst n) : Subst n := fun x =>
  match τ x with
  | .inl c => .inl c
  | .inr q => substLit a q

theorem substLit_comp_inl {a τ : Subst n} {l : Lit n} {c : Bool} (h : substLit τ l = .inl c) :
    substLit (comp a τ) l = .inl c := by
  obtain ⟨x, s⟩ := l
  unfold substLit at h ⊢
  unfold comp
  rcases e : τ x with c' | q
  · rw [e] at h
    simpa using h
  · rw [e] at h
    cases h

theorem substLit_comp_inr {a τ : Subst n} {l q : Lit n} (h : substLit τ l = .inr q) :
    substLit (comp a τ) l = substLit a q := by
  obtain ⟨x, s⟩ := l
  unfold substLit at h ⊢
  unfold comp
  rcases e : τ x with c' | ⟨y, t⟩
  · rw [e] at h
    cases h
  · rw [e] at h
    simp only [Sum.inr.injEq] at h
    subst h
    rcases ea : a y with c | ⟨z, u⟩
    · cases c <;> cases t <;> cases s <;> simp [substLit, ea]
    · cases u <;> cases t <;> cases s <;> simp [substLit, ea]

/-- The values of `α ∘ τ` avoid the variables of `G`. -/
theorem freeOf_comp {G : Clause n} (hG : ¬ Taut G) {τ : Subst n} {l q : Lit n}
    (h : substLit (comp (falsifier G) τ) l = .inr q) : FreeOf G q := by
  rcases e : substLit τ l with c | q0
  · rw [substLit_comp_inl e] at h
    cases h
  · rw [substLit_comp_inr e] at h
    by_cases h1 : q0 ∈ G
    · rw [substLit_falsifier_mem hG h1] at h
      cases h
    by_cases h2 : q0.neg ∈ G
    · rw [substLit_falsifier_neg hG h2] at h
      cases h
    rw [substLit_falsifier_free (freeOf_of h1 h2)] at h
    cases h
    exact freeOf_of h1 h2

theorem freeOf_neg {G : Clause n} {q : Lit n} (h : FreeOf G q) : FreeOf G q.neg := h

theorem freeOf_substClause_comp {G : Clause n} (hG : ¬ Taut G) {τ : Subst n}
    {D : Clause n} {q : Lit n} (hq : q ∈ substClause (comp (falsifier G) τ) D) : FreeOf G q := by
  obtain ⟨l, -, h⟩ := mem_substClause.mp hq
  exact freeOf_comp hG h

/-- **`α ∘ τ` passes the permissive check of every clause that `τ` passes.** -/
theorem comp_ok {G : Clause n} (hG : ¬ Taut G) {Δ : CNF n} {τ : Subst n} {D : Clause n}
    (h : SubstSat τ D ∨ UP (Δ ∪ units (negate G) ∪ units (negate (substClause τ D)))) :
    SubstSat (comp (falsifier G) τ) D ∨
      UP (Δ ∪ units (negate G) ∪
        units (negate (substClause (comp (falsifier G) τ) D))) := by
  set τ' := comp (falsifier G) τ with hτ'
  by_cases hs : SubstSat τ' D
  · exact Or.inl hs
  right
  have key : ∀ l ∈ D, ∀ q, substLit τ l = .inr q →
      (FreeOf G q ∧ q ∈ substClause τ' D) ∨ q ∈ G := by
    intro l hl q hq
    by_cases h1 : q ∈ G
    · exact Or.inr h1
    by_cases h2 : q.neg ∈ G
    · exfalso
      refine hs (Or.inl ⟨l, hl, ?_⟩)
      rw [hτ', substLit_comp_inr hq, substLit_falsifier_neg hG h2]
    · refine Or.inl ⟨freeOf_of h1 h2, mem_substClause.mpr ⟨l, hl, ?_⟩⟩
      rw [hτ', substLit_comp_inr hq, substLit_falsifier_free (freeOf_of h1 h2)]
  rcases h with (⟨l, hl, he⟩ | ht) | hu
  · exact absurd (Or.inl ⟨l, hl, substLit_comp_inl he⟩) hs
  · exfalso
    obtain ⟨m, h1, h2⟩ := SpareElimination.taut_iff.mp ht
    obtain ⟨l, hl, e⟩ := mem_substClause.mp h1
    obtain ⟨l', hl', e'⟩ := mem_substClause.mp h2
    by_cases hm : m ∈ G
    · refine hs (Or.inl ⟨l', hl', ?_⟩)
      rw [hτ', substLit_comp_inr e', substLit_falsifier_neg hG (by rwa [SpareElimination.neg_neg])]
    by_cases hmn : m.neg ∈ G
    · refine hs (Or.inl ⟨l, hl, ?_⟩)
      rw [hτ', substLit_comp_inr e, substLit_falsifier_neg hG hmn]
    rcases key l hl m e with ⟨-, k1⟩ | k1
    · rcases key l' hl' m.neg e' with ⟨-, k2⟩ | k2
      · exact hs (Or.inr (SpareElimination.taut_iff.mpr ⟨m, k1, k2⟩))
      · exact hmn k2
    · exact hm k1
  · rw [upRefutes_units] at hu ⊢
    intro b hb hsub
    refine hu b hb fun x hx => ?_
    have hx' := mem_negate.mp hx
    obtain ⟨l, hl, e⟩ := mem_substClause.mp hx'
    rcases key l hl x.neg e with ⟨-, k⟩ | k
    · exact hsub (mem_negate.mpr k)
    · have hG' := (model_units.mp hb).2
      exact hG' (mem_negate.mpr k)

/-- **From the permissive check to Buss and Thapen's check** (Buss and Thapen, Fact 1.3), when the
values of the witness
avoid the variables of the clause. -/
theorem srLiteral_of {Γ : CNF n} (hΓ : ∀ K ∈ Γ, ¬ Taut K) {G : Clause n}
    (hG : ¬ Taut G) {σ : Subst n} (hsat : SubstSat σ G)
    (hfree : ∀ D ∈ Γ, ∀ q ∈ substClause σ D, FreeOf G q)
    (h : ∀ D ∈ Γ, SubstSat σ D ∨
      UP (Γ ∪ units (negate G) ∪ units (negate (substClause σ D)))) :
    Witness Γ G σ := by
  classical
  refine witness_iff_up.mpr ⟨hsat, fun D hD => (h D hD).imp id fun hu => ?_⟩
  set E := substClause σ D
  have hunit : ∀ x : Lit n, ¬ Taut ({x} : Clause n) := by
    rintro x ⟨y, h1, h2⟩
    have := (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm
    simp at this
  have hΔ : ∀ K ∈ Γ ∪ units (negate G) ∪ units (negate E), ¬ Taut K := by
    intro K hK
    rcases mem_union.mp hK with hK | hK
    · rcases mem_union.mp hK with hK | hK
      · exact hΓ K hK
      · obtain ⟨x, -, rfl⟩ := mem_units.mp hK
        exact hunit x
    · obtain ⟨x, -, rfl⟩ := mem_units.mp hK
      exact hunit x
  rcases propagate_restrict hG hΔ (up_iff_propagate.mp hu) with ⟨l, hl, -⟩ | hp
  · exact absurd hl (notMem_empty l)
  rw [empty_sdiff] at hp
  refine up_iff_propagate.mpr (hp.mono ?_ subset_rfl)
  intro K hK
  obtain ⟨K0, hK0, rfl⟩ := mem_image.mp hK
  obtain ⟨hK0Δ, hns⟩ := mem_filter.mp hK0
  rcases mem_union.mp hK0Δ with h1 | h3
  · rcases mem_union.mp h1 with h1 | h2
    · exact mem_union_left _ (del_mem_restrict h1 hns)
    · exfalso
      obtain ⟨x, hx, rfl⟩ := mem_units.mp h2
      exact hns (Or.inl ⟨x, mem_singleton_self _,
        substLit_falsifier_neg hG (mem_negate.mp hx)⟩)
  · obtain ⟨x, hx, rfl⟩ := mem_units.mp h3
    have hf : FreeOf G x := freeOf_neg (hfree D hD x.neg (mem_negate.mp hx))
    have e : substClause (falsifier G) {x} = {x} := by
      ext y
      rw [mem_substClause_falsifier hG, mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, hf⟩
    rw [e]
    exact mem_union_right _ (mem_units.mpr ⟨x, hx, rfl⟩)

/-- **A derivation that keeps the input.** From `F`, the current set `Γ` is reached with `k`
additions: a non-tautological clause `C` with `line C` and `I Γ C` is added, or a clause that
is not in `F` is deleted. -/
inductive Keep (line : Clause n → Prop) (I : CNF n → Clause n → Prop) (F : CNF n) :
    CNF n → ℕ → Prop where
  | start : Keep line I F F 0
  | add {Γ : CNF n} {k : ℕ} {C : Clause n} : Keep line I F Γ k → ¬ Taut C → line C →
      I Γ C → Keep line I F (insert C Γ) (k + 1)
  | del {Γ : CNF n} {k : ℕ} (C : Clause n) : Keep line I F Γ k → C ∉ F →
      Keep line I F (Γ.erase C) k

/-- The permissive rule with witnesses in `W`, or RUP. -/
def Perm (W : Subst n → Prop) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, W τ ∧ PermissiveWitness Γ C τ

/-- Buss and Thapen's rule SR (Definition 1.13) with witnesses in `W`, or RUP. -/
def BussThapen (W : Subst n → Prop) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, W τ ∧ Witness Γ C τ

theorem BussThapen.inference {W : Subst n → Prop} {Γ : CNF n} {C : Clause n} (h : BussThapen W Γ
    C) :
    Redundancy.Step .SR Γ C := h.imp id fun ⟨τ, _, hτ⟩ => ⟨τ, hτ⟩

theorem BussThapen.perm {W : Subst n → Prop} {Γ : CNF n} {C : Clause n} (h : BussThapen W Γ C) :
    Perm W Γ C := h.imp id fun ⟨τ, hw, hτ⟩ => ⟨τ, hw, srLiteral_sr hτ⟩

namespace Keep

variable {line : Clause n → Prop} {I : CNF n → Clause n → Prop} {F : CNF n}

theorem base_subset {Γ : CNF n} {k : ℕ} (h : Keep line I F Γ k) : F ⊆ Γ := by
  induction h with
  | start => exact subset_rfl
  | add _ _ _ _ ih => exact ih.trans (subset_insert _ _)
  | del C _ hC ih => exact fun D hD => mem_erase.mpr ⟨fun e => hC (e ▸ hD), ih hD⟩

theorem tautFree (hF : SpareElimination.TautFree F) {Γ : CNF n} {k : ℕ} (h : Keep line I F Γ k) :
    SpareElimination.TautFree Γ := by
  induction h with
  | start => exact hF
  | add _ ht _ _ ih => exact ih.insert ht
  | del C _ _ ih => exact fun D hD => ih D (mem_of_mem_erase hD)

theorem mono {line' : Clause n → Prop} {I' : CNF n → Clause n → Prop}
    (hl : ∀ C, line C → line' C) (hI : ∀ Γ C, I Γ C → I' Γ C) {Γ : CNF n} {k : ℕ}
    (h : Keep line I F Γ k) : Keep line' I' F Γ k := by
  induction h with
  | start => exact .start
  | add _ ht hc hi ih => exact .add ih ht (hl _ hc) (hI _ _ hi)
  | del C _ hC ih => exact .del C ih hC

/-- Deleting a set of clauses none of which is in `F`. -/
theorem dels {Γ : CNF n} {k : ℕ} (h : Keep line I F Γ k) (S : Finset (Clause n))
    (hS : ∀ D ∈ S, D ∉ F) : Keep line I F (Γ \ S) k := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert a s _ ih =>
    rw [sdiff_insert]
    exact .del a (ih fun D hD => hS D (mem_insert_of_mem hD)) (hS a (mem_insert_self _ _))

end Keep

/-- **One permissive step is at most `n + 1` steps of Buss and Thapen's rule or RUP**, with
deletions of
the auxiliary clauses, reaching exactly the same set. `hW`, `hline`: the witness class and the
line predicate are stable under the construction. -/
theorem sim_step {line : Clause n → Prop} {W : Subst n → Prop}
    (hW : ∀ τ G, W τ → line G → ¬ Taut G → W (comp (falsifier G) τ))
    (hline : ∀ τ C, W τ → line C → ¬ Taut C →
      ∀ m ∈ substClause (comp (falsifier C) τ) C, line (insert m.neg C))
    {F Γ : CNF n} {k : ℕ} {C : Clause n} {τ : Subst n} (hk : Keep line (BussThapen W) F Γ k)
    (hΓ : SpareElimination.TautFree Γ) (hFΓ : F ⊆ Γ) (hC : ¬ Taut C) (hlC : line C) (hτ : W τ)
    (hsr : PermissiveWitness Γ C τ) : ∃ j, j ≤ n + 1 ∧ Keep line (BussThapen W) F (insert C Γ) (k +
        j) := by
  classical
  set τ' := comp (falsifier C) τ with hτ'
  have hD : ∀ D ∈ Γ, SubstSat τ D ∨
      UP (Γ ∪ units (negate C) ∪ units (negate (substClause τ D))) :=
    fun D hD => hsr D (mem_insert_of_mem hD)
  by_cases hs : SubstSat τ' C
  · -- one step of Buss and Thapen's rule with witness `α ∘ τ`
    refine ⟨1, by omega, .add hk hC hlC (Or.inr ⟨τ', hW τ C hτ hlC hC, ?_⟩)⟩
    exact srLiteral_of hΓ hC hs (fun D _ q hq => freeOf_substClause_comp hC hq)
      fun D hD' => comp_ok hC (hD D hD')
  -- the clauses `G_m = C ∨ m̄`
  set M := substClause τ' C with hM
  have hMC : UP (Γ ∪ units (negate C) ∪ units (negate M)) :=
    (comp_ok hC (hsr C (mem_insert_self _ _))).resolve_left hs
  have hfreeM : ∀ m ∈ M, FreeOf C m := fun m hm => freeOf_substClause_comp hC hm
  let g : Lit n → Clause n := fun m => insert m.neg C
  have hgC : ∀ m, C ⊆ g m := fun m => subset_insert _ _
  have hgt : ∀ m ∈ M, ¬ Taut (g m) := fun m hm =>
    SpareElimination.not_taut_insert hC
      (by rw [SpareElimination.neg_neg]; exact not_mem_of_freeOf (hfreeM m hm))
  have hgne : ∀ m ∈ M, g m ≠ C := fun m hm e =>
    neg_not_mem_of_freeOf (hfreeM m hm) (e ▸ mem_insert_self _ _)
  -- for `m ∈ M`, a literal of `C` that `τ` sends to `m`
  have hsrc : ∀ m ∈ M, ∃ l ∈ C, substLit τ l = .inr m := by
    intro m hm
    obtain ⟨l, hl, e⟩ := mem_substClause.mp hm
    refine ⟨l, hl, ?_⟩
    rcases e' : substLit τ l with c | q
    · rw [hτ', substLit_comp_inl e'] at e
      cases e
    · rw [hτ', substLit_comp_inr e'] at e
      by_cases h1 : q ∈ C
      · rw [substLit_falsifier_mem hC h1] at e; cases e
      by_cases h2 : q.neg ∈ C
      · rw [substLit_falsifier_neg hC h2] at e; cases e
      rw [substLit_falsifier_free (freeOf_of h1 h2)] at e
      cases e
      rfl
  -- adding the `G_m`
  have hadd : ∀ L : List (Lit n), (∀ m ∈ L, m ∈ M) →
      Keep line (BussThapen W) F (Γ ∪ (L.map g).toFinset) (k + L.length) := by
    intro L
    induction L with
    | nil => intro _; simpa using hk
    | cons m L ih =>
      intro hL
      have hm : m ∈ M := hL m List.mem_cons_self
      have ih' := ih fun m' hm' => hL m' (List.mem_cons_of_mem _ hm')
      have e : Γ ∪ ((m :: L).map g).toFinset = insert (g m) (Γ ∪ (L.map g).toFinset) := by
        rw [List.map_cons, List.toFinset_cons, union_insert]
      rw [e, List.length_cons, ← add_assoc]
      set Γc := Γ ∪ (L.map g).toFinset with hΓc
      have hΓc' : SpareElimination.TautFree Γc := by
        intro D hD
        rcases mem_union.mp hD with hD | hD
        · exact hΓ D hD
        · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
          exact hgt m' (hL m' (List.mem_cons_of_mem _ hm'))
      have hGm := hgt m hm
      set ρ := comp (falsifier (g m)) τ with hρ
      obtain ⟨l, hl, el⟩ := hsrc m hm
      have hρl : substLit ρ l = .inl true := by
        rw [hρ, substLit_comp_inr el]
        exact substLit_falsifier_neg hGm (mem_insert_self _ _)
      refine .add ih' hGm (hline τ C hτ hlC hC m hm) (Or.inr ⟨ρ,
        hW τ (g m) hτ (hline τ C hτ hlC hC m hm) hGm, ?_⟩)
      refine srLiteral_of hΓc' hGm (Or.inl ⟨l, hgC m hl, hρl⟩)
        (fun D _ q hq => freeOf_substClause_comp hGm hq) fun D hD' => ?_
      rcases mem_union.mp hD' with hD' | hD'
      · refine comp_ok hGm ((hD D hD').imp id fun hu => ?_)
        refine hu.mono ?_
        refine union_subset_union (union_subset_union subset_union_left ?_) subset_rfl
        exact image_subset_image (image_subset_image (hgC m))
      · obtain ⟨m', -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD')
        exact Or.inl (Or.inl ⟨l, hgC m' hl, hρl⟩)
  have h1 := hadd M.toList fun m hm => mem_toList.mp hm
  set Gs := (M.toList.map g).toFinset with hGs
  -- `C` is RUP
  have hrup : RUP (Γ ∪ Gs) C := by
    rw [RUP, ← units_negate]
    rw [upRefutes_units]
    intro b hb hCb
    rw [upRefutes_units] at hMC
    refine hMC b (model_units.mpr ⟨hb.mono subset_union_left, hCb⟩) fun x hx => ?_
    have hxM : x.neg ∈ M := mem_negate.mp hx
    have hgm : g x.neg ∈ Γ ∪ Gs := mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x.neg, mem_toList.mpr hxM, rfl⟩))
    have := hb.unit hgm (l := x) fun l' h1 h2 => by
      rcases mem_insert.mp h1 with e | h1
      · exact absurd (by rw [e, SpareElimination.neg_neg]) h2
      · exact hCb (mem_negate.mpr (by rwa [SpareElimination.neg_neg]))
    exact this
  have h2 := Keep.add h1 hC hlC (Or.inl hrup)
  -- delete the auxiliary clauses
  have h3 := h2.dels (Gs \ Γ) fun D hD hDF => (mem_sdiff.mp hD).2 (hFΓ hDF)
  have e : insert C (Γ ∪ Gs) \ (Gs \ Γ) = insert C Γ := by
    ext D
    simp only [mem_sdiff, mem_insert, mem_union]
    constructor
    · rintro ⟨h | h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (by tauto)
    · rintro (rfl | h)
      · refine ⟨Or.inl rfl, fun ⟨hD, _⟩ => ?_⟩
        obtain ⟨m, hm, e⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
        exact hgne m (mem_toList.mp hm) e
      · exact ⟨Or.inr (Or.inl h), fun ⟨_, h'⟩ => h' h⟩
  rw [e] at h3
  refine ⟨M.toList.length + 1, ?_, by simpa [add_assoc] using h3⟩
  rw [length_toList]
  have := (card_substClause_le τ' C).trans (card_le_of_not_taut hC)
  rw [← hM] at this
  omega

/-- **The simulation.** A derivation that keeps the input by the permissive rule with `k`
additions gives one by Buss–Thapen's rule (and RUP) with at most `(n + 1) k` additions that
reaches the same set. -/
theorem sim {line : Clause n → Prop} {W : Subst n → Prop}
    (hW : ∀ τ G, W τ → line G → ¬ Taut G → W (comp (falsifier G) τ))
    (hline : ∀ τ C, W τ → line C → ¬ Taut C →
      ∀ m ∈ substClause (comp (falsifier C) τ) C, line (insert m.neg C))
    {F Γ : CNF n} {k : ℕ} (hF : SpareElimination.TautFree F) (h : Keep line (Perm W) F Γ k) :
    ∃ k', k' ≤ (n + 1) * k ∧ Keep line (BussThapen W) F Γ k' := by
  induction h with
  | start => exact ⟨0, by simp, .start⟩
  | @add Γ k C _ ht hl hi ih =>
    obtain ⟨k', hk', hd⟩ := ih
    rcases hi with hr | ⟨τ, hτ, hsr⟩
    · exact ⟨k' + 1, by rw [mul_add]; omega, .add hd ht hl (Or.inl hr)⟩
    · obtain ⟨j, hj, hd'⟩ := sim_step hW hline hd (hd.tautFree hF) hd.base_subset ht hl hτ hsr
      exact ⟨k' + j, by rw [mul_add]; omega, hd'⟩
  | del C _ hC ih =>
    obtain ⟨k', hk', hd⟩ := ih
    exact ⟨k', hk', .del C hd hC⟩

end PermissiveSteps

end Redundancy
