import Redundancy.InPlace.SpareElimination

/-!
# DRAT⁻₂ simulates DRAT⁻ (no new variables)

`NStep`: a DRAT⁻₂ line (RUP, or RAT of width at most two); it is `WidthTwoStep` of
`PaperDefinitions.lean`. Main result: `drat2_simulates_drat`. A DRAT⁻ refutation of a
tautology-free `F` is turned into a DRAT⁻₂ refutation of `F` using only variables of `F`:
evacuate one variable `v` of `F` (Davis–Putnam), replay the refutation on `DP_v(F)` (Lemma 15,
`SpareElimination.eliminate_spare_run`), and narrow each wide RAT line with `v` as a free name
(`narrow_rat`). Read as the statement `WidthTwoDRATSimulatesDRAT` in
`Redundancy/InPlace/OneSpareEquivalence.lean`.
-/

namespace Redundancy.Width2

open Finset SpareElimination

variable {n : ℕ}

/-- **A DRAT⁻₂ line**: RUP, or RAT (on some literal) of width at most two. -/
def NStep (Γ : CNF n) (C : Clause n) : Prop := RUP Γ C ∨ (C.card ≤ 2 ∧ ∃ p, RATon Γ C p)

/-- `x` occurs in no clause of `Γ`. -/
def Free (Γ : CNF n) (x : Fin n) : Prop := ∀ D ∈ Γ, ∀ l ∈ D, l.1 ≠ x

theorem nstep_rup {Γ : CNF n} {C : Clause n} (h : RUP Γ C) : NStep Γ C := Or.inl h

theorem nstep_sub {Γ : CNF n} {C D : Clause n} (hD : D ∈ Γ) (h : D ⊆ C) : NStep Γ C :=
  Or.inl (rup_of_subset hD h)

/-- A width-two clause that is RAT on `q` because every partner resolvent is a tautology. -/
theorem nstep_blocked {Γ : CNF n} {C : Clause n} {q : Lit n} (hw : C.card ≤ 2) (hq : q ∈ C)
    (h : ∀ D ∈ Γ, q.neg ∈ D → Taut (C.erase q ∪ D.erase q.neg)) : NStep Γ C :=
  Or.inr ⟨hw, q, hq, fun D hD hqD => Or.inl (h D hD hqD)⟩

theorem card_pair_le (a b : Lit n) : ({a, b} : Clause n).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem taut_of_mem {C : Clause n} {l : Lit n} (h1 : l ∈ C) (h2 : l.neg ∈ C) : Taut C :=
  taut_iff.mpr ⟨l, h1, h2⟩

/-! ### Phase 1: `s ↔ ⋀_{c ∈ A} c̄`, accumulated one literal at a time -/

section Phase1

variable (s : Fin n)

/-- `s̄ ∨ c̄`. -/
def nc (c : Lit n) : Clause n := {(s, false), c.neg}

/-- The definition clauses of `s ↔ ⋀_{c∈A} c̄`: `s ∨ A` and `s̄ ∨ c̄` for `c ∈ A`. -/
def defA (A : Clause n) : CNF n := insert (insert (s, true) A) (A.image (nc s))

theorem s_true_not_mem_nc {c : Lit n} (hc : c.1 ≠ s) : (s, true) ∉ nc s c := by
  simp only [nc, mem_insert, mem_singleton, not_or]
  refine ⟨by simp, fun h => hc ?_⟩
  have := congrArg Prod.fst h
  simp [Lit.neg] at this
  exact this.symm

theorem nc_not_taut {c : Lit n} (hc : c.1 ≠ s) : ¬ Taut (nc s c) := by
  intro h
  obtain ⟨l, h1, h2⟩ := taut_iff.mp h
  simp only [nc, mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact neg_ne _ h2
  · exact hc (by have := congrArg Prod.fst h2; simp [Lit.neg] at this; exact this.symm)
  · exact hc (by have := congrArg Prod.fst h2; simp [Lit.neg] at this; exact this)
  · exact neg_ne _ (by rw [neg_neg] at h2; exact h2.symm)


theorem neg_s_true : Lit.neg ((s, true) : Lit n) = (s, false) := rfl
theorem neg_s_false : Lit.neg ((s, false) : Lit n) = (s, true) := rfl

theorem not_mem_of_var {A : Clause n} (hA : ∀ l ∈ A, l.1 ≠ s) (b : Bool) : ((s, b) : Lit n) ∉ A :=
  fun h => hA _ h rfl

/-- One accumulation step: `s ∨ A ↦ s ∨ A ∨ c` (RUP), delete `s ∨ A`, then `s̄ ∨ c̄` (blocked on
`s̄`: the only clause with `s` is `s ∨ A ∨ c`, which contains `c`). -/
theorem chain_step {V : Fin n → Prop} {Γ₀ : CNF n} (hfree : Free Γ₀ s) {A : Clause n}
    {c : Lit n} (hA : ∀ l ∈ A, l.1 ≠ s) (hAt : ¬ Taut (insert c A)) (hc : c.1 ≠ s)
    (hcA : c ∉ A) (hVs : V s) (hVA : ∀ l ∈ insert c A, V l.1) :
    Run NStep V (Γ₀ ∪ defA s A)
      [.add (insert (s, true) (insert c A)), .del (insert (s, true) A), .add (nc s c)]
      (Γ₀ ∪ defA s (insert c A)) := by
  have hA' : ∀ l ∈ insert c A, l.1 ≠ s := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hc
    · exact hA l hl
  have hmemP : insert (s, true) A ∈ Γ₀ ∪ defA s A := mem_union_right _ (mem_insert_self _ _)
  refine ⟨not_taut_insert hAt (not_mem_of_var s hA' false), ?_, ?_, ?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hVs
    · exact hVA l hl
  · exact nstep_sub hmemP (insert_subset_insert _ (subset_insert _ _))
  refine ⟨mem_insert_of_mem hmemP, ?_⟩
  refine ⟨nc_not_taut s hc, ?_, ?_, ?_⟩
  · intro l hl
    simp only [nc, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hVs
    · exact hVA c (mem_insert_self _ _)
  · refine nstep_blocked (q := (s, false)) (card_pair_le _ _) (by simp [nc]) fun D hD hsD => ?_
    rw [neg_s_false] at hsD
    rcases mem_erase.mp hD with ⟨hne, hD⟩
    rcases mem_insert.mp hD with rfl | hD
    · -- the new positive clause: contains `c`, and `c̄` is in `nc s c`
      refine taut_of_mem (l := c) (mem_union_right _ ?_) (mem_union_left _ ?_)
      · exact mem_erase.mpr ⟨fun h => hc (by rw [h]; rfl), mem_insert_of_mem (mem_insert_self _ _)⟩
      · refine mem_erase.mpr ⟨fun h => hc ?_, by simp [nc]⟩
        have := congrArg Prod.fst h
        simpa [Lit.neg] using this
    · rcases mem_union.mp hD with hD | hD
      · exact absurd rfl (hfree D hD _ hsD)
      · simp only [defA, mem_insert, mem_image] at hD
        rcases hD with rfl | ⟨c', hc', rfl⟩
        · exact absurd rfl hne
        · exact absurd hsD (s_true_not_mem_nc s (hA c' hc'))
  · show _ = _
    ext D
    simp only [defA, mem_insert, mem_union, mem_erase, mem_image]
    constructor
    · rintro (rfl | ⟨hne, (rfl | hD)⟩)
      · exact Or.inr (Or.inr ⟨c, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases hD with hD | rfl | ⟨c', hc', rfl⟩
        · exact Or.inl hD
        · exact absurd rfl hne
        · exact Or.inr (Or.inr ⟨c', Or.inr hc', rfl⟩)
    · rintro (hD | rfl | ⟨c', hc', rfl⟩)
      · refine Or.inr ⟨?_, Or.inr (Or.inl hD)⟩
        rintro rfl
        exact hfree _ hD (s, true) (mem_insert_self _ _) rfl
      · refine Or.inr ⟨?_, Or.inl rfl⟩
        intro h
        have : c ∈ insert (s, true) A := h ▸ mem_insert_of_mem (mem_insert_self _ _)
        rcases mem_insert.mp this with h' | h'
        · exact hc (by rw [h'])
        · exact hcA h'
      · rcases hc' with rfl | hc'
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, Or.inr (Or.inr (Or.inr ⟨c', hc', rfl⟩))⟩
          intro h
          exact s_true_not_mem_nc s (hA c' hc') (h ▸ mem_insert_self _ _)

theorem chain_start {V : Fin n → Prop} {Γ₀ : CNF n} (hfree : Free Γ₀ s) {c : Lit n}
    (hc : c.1 ≠ s) (hVs : V s) (hVc : V c.1) :
    Run NStep V Γ₀ [.add (nc s c), .add {(s, true), c}] (Γ₀ ∪ defA s {c}) := by
  refine ⟨nc_not_taut s hc, ?_, ?_, ?_⟩
  · intro l hl
    simp only [nc, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hVs
    · exact hVc
  · refine nstep_blocked (q := (s, false)) (card_pair_le _ _) (by simp [nc]) fun D hD hsD => ?_
    exact absurd rfl (hfree D hD _ hsD)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨l, h1, h2⟩ := taut_iff.mp h
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact neg_ne _ h2
    · exact hc (by have := congrArg Prod.fst h2; simpa [Lit.neg] using this.symm)
    · exact hc (by have := congrArg Prod.fst h2; simpa [Lit.neg] using this)
    · exact neg_ne _ h2
  · intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hVs
    · exact hVc
  · refine nstep_blocked (q := (s, true)) (card_pair_le _ _) (by simp) fun D hD hsD => ?_
    rw [neg_s_true] at hsD
    rcases mem_insert.mp hD with rfl | hD
    · refine taut_of_mem (l := c) (mem_union_left _ ?_) (mem_union_right _ ?_)
      · exact mem_erase.mpr ⟨fun h => hc (by rw [h]), by simp⟩
      · refine mem_erase.mpr ⟨fun h => hc ?_, by simp [nc]⟩
        have := congrArg Prod.fst h
        simpa [Lit.neg] using this
    · exact absurd rfl (hfree D hD _ hsD)
  · show _ = _
    ext D
    simp only [defA, mem_insert, mem_union, image_singleton, mem_singleton]
    tauto

/-- **Phase 1**: `s ↔ ⋀_{c∈L} c̄` from a free `s`, with `3|L|` lines of width ≤ 2 (RAT) or RUP. -/
theorem chain_all {V : Fin n → Prop} {Γ₀ : CNF n} (hfree : Free Γ₀ s) (hVs : V s) :
    ∀ (L : List (Lit n)), L ≠ [] → L.Nodup → (∀ l ∈ L, l.1 ≠ s) → ¬ Taut L.toFinset →
      (∀ l ∈ L, V l.1) →
      ∃ E, Run NStep V Γ₀ E (Γ₀ ∪ defA s L.toFinset) ∧ E.length ≤ 3 * L.length
  | [], h, _, _, _, _ => absurd rfl h
  | [c], _, _, hs, _, hV => by
    refine ⟨_, chain_start s hfree (hs c (by simp)) hVs (hV c (by simp)), by simp⟩
  | c :: d :: L, _, hnd, hs, ht, hV => by
    obtain ⟨hcL, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨E, hE, hl⟩ := chain_all hfree hVs (d :: L) (by simp) hnd'
      (fun l hl => hs l (List.mem_cons_of_mem _ hl))
      (fun h => ht (taut_mono (by intro x hx; simp only [List.toFinset_cons, mem_insert,
        List.mem_toFinset] at hx ⊢; tauto) h))
      (fun l hl => hV l (List.mem_cons_of_mem _ hl))
    have e : (c :: d :: L).toFinset = insert c (d :: L).toFinset := List.toFinset_cons
    have h2 := chain_step (V := V) s hfree (A := (d :: L).toFinset) (c := c)
      (fun l hl => hs l (List.mem_cons_of_mem _ (List.mem_toFinset.mp hl)))
      (by rw [← e]; exact ht) (hs c (by simp)) (fun h => hcL (List.mem_toFinset.mp h)) hVs
      (by rw [← e]; intro l hl; exact hV l (List.mem_toFinset.mp hl))
    rw [← e] at h2
    refine ⟨E ++ _, run_append hE h2, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
    omega

end Phase1

/-! ### The RUP lines of the renaming phases -/

section Rup

variable (s : Fin n)

/-- `s̄ ∨ c̄ ∨ p`. -/
def nc' (p c : Lit n) : Clause n := {(s, false), c.neg, p}

/-- Positive pivot clauses move to `s` through `s ∨ p̄`. -/
theorem rup_pos {Δ : CNF n} {p : Lit n} {E : Clause n} (hE : E ∈ Δ)
    (hQ : ({(s, true), p.neg} : Clause n) ∈ Δ) : RUP Δ (insert (s, true) (E.erase p)) := by
  refine rup_iff.mpr fun b hm => ?_
  by_contra hall
  push Not at hall
  have hS0 : ((s, false) : Lit n) ∈ b := hall (s, true) (mem_insert_self _ _)
  have hpn : p.neg ∈ b := hm.unit hQ (l := p.neg) fun l' hl' hne => by
    simp only [mem_insert, mem_singleton] at hl'
    rcases hl' with rfl | rfl
    · exact hS0
    · exact absurd rfl hne
  exact hm.not_all_false hE fun l hl => by
    by_cases e : l = p
    · exact e ▸ hpn
    · exact hall l (mem_insert_of_mem (mem_erase.mpr ⟨e, hl⟩))

/-- **Negative pivot clauses move to `s` by the RAT condition**: with `s ↔ p ∨ ⋀ c̄`
(here through `s̄ ∨ c̄ ∨ p`), `p̄ ∨ D` gives `s̄ ∨ D`. -/
theorem rup_neg {Γ Δ : CNF n} (hΓΔ : Γ ⊆ Δ) {p : Lit n} {C E : Clause n}
    (hrat : RATon Γ C p) (hE : E ∈ Γ) (hpE : p.neg ∈ E)
    (hN : ∀ c ∈ C.erase p, nc' s p c ∈ Δ) : RUP Δ (insert (s, false) (E.erase p.neg)) := by
  refine rup_iff.mpr fun b hm => ?_
  by_contra hall
  push Not at hall
  have hS1 : ((s, true) : Lit n) ∈ b := hall (s, false) (mem_insert_self _ _)
  have hD : ∀ l ∈ E.erase p.neg, l.neg ∈ b := fun l hl => hall l (mem_insert_of_mem hl)
  have hpn : p.neg ∈ b := hm.unit (hΓΔ hE) (l := p.neg) fun l' hl' hne =>
    hD l' (mem_erase.mpr ⟨hne, hl'⟩)
  have hc : ∀ c ∈ C.erase p, c.neg ∈ b := by
    intro c hc
    refine hm.unit (hN c hc) (l := c.neg) fun l' hl' hne => ?_
    simp only [nc', mem_insert, mem_singleton] at hl'
    rcases hl' with rfl | rfl | rfl
    · exact hS1
    · exact absurd rfl hne
    · exact hpn
  have hall' : ∀ l ∈ C ∪ E.erase p.neg, l.neg ∈ b := by
    intro l hl
    rcases mem_union.mp hl with hl | hl
    · by_cases e : l = p
      · exact e ▸ hpn
      · exact hc l (mem_erase.mpr ⟨e, hl⟩)
    · exact hD l hl
  rcases hrat.2 E hE hpE with ht | hr
  · obtain ⟨l, h1, h2⟩ := taut_iff.mp ht
    have a1 : l.neg ∈ b := hall' l (union_subset_union_left (erase_subset _ _) h1)
    have a2 : l.neg.neg ∈ b := hall' _ (union_subset_union_left (erase_subset _ _) h2)
    rw [neg_neg] at a2
    exact hm.1 l a2 a1
  · obtain ⟨l, hl, hlb⟩ := rup_iff.mp hr b (hm.mono hΓΔ)
    exact hlb (hall' l hl)

/-- Back from `s` through the copy `p ∨ s̄`. -/
theorem rup_back_pos {Δ : CNF n} {p : Lit n} {E : Clause n} (hpE : p ∈ E)
    (hG : insert (s, true) (E.erase p) ∈ Δ) (hK : ({p, (s, false)} : Clause n) ∈ Δ) :
    RUP Δ E := by
  refine rup_iff.mpr fun b hm => ?_
  by_contra hall
  push Not at hall
  have hS0 : ((s, false) : Lit n) ∈ b := hm.unit hK (l := (s, false)) fun l' hl' hne => by
    simp only [mem_insert, mem_singleton] at hl'
    rcases hl' with rfl | rfl
    · exact hall _ hpE
    · exact absurd rfl hne
  refine hm.not_all_false hG fun l hl => ?_
  rcases mem_insert.mp hl with rfl | hl
  · exact hS0
  · exact hall l (mem_of_mem_erase hl)

theorem rup_back_neg {Δ : CNF n} {p : Lit n} {E : Clause n} (hpE : p.neg ∈ E)
    (hG : insert (s, false) (E.erase p.neg) ∈ Δ) (hK : ({p.neg, (s, true)} : Clause n) ∈ Δ) :
    RUP Δ E := by
  refine rup_iff.mpr fun b hm => ?_
  by_contra hall
  push Not at hall
  have hS1 : ((s, true) : Lit n) ∈ b := hm.unit hK (l := (s, true)) fun l' hl' hne => by
    simp only [mem_insert, mem_singleton] at hl'
    rcases hl' with rfl | rfl
    · exact hall _ hpE
    · exact absurd rfl hne
  refine hm.not_all_false hG fun l hl => ?_
  rcases mem_insert.mp hl with rfl | hl
  · exact hS1
  · exact hall l (mem_of_mem_erase hl)

end Rup

/-! ### Assembly: one wide RAT line with a free name -/

section Assembly

variable (s : Fin n)

theorem nc_mem_s_false {c : Lit n} : ((s, false) : Lit n) ∈ nc s c := by simp [nc]

theorem has_s_nc {c : Lit n} : ∃ l ∈ nc s c, l.1 = s := ⟨(s, false), by simp [nc], rfl⟩

theorem has_s_nc' {p c : Lit n} : ∃ l ∈ nc' s p c, l.1 = s := ⟨(s, false), by simp [nc'], rfl⟩

theorem not_taut_nc' {p c : Lit n} (hp : p.1 ≠ s) (hc : c.1 ≠ s) (hcp : c ≠ p) :
    ¬ Taut (nc' s p c) := by
  intro h
  obtain ⟨l, h1, h2⟩ := taut_iff.mp h
  simp only [nc', mem_insert, mem_singleton] at h1 h2
  have hfs : ∀ {a b : Lit n}, a = b → a.1 = b.1 := fun h => h ▸ rfl
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2
  · exact neg_ne _ h2
  · exact hc (by have := hfs h2; simpa [Lit.neg] using this.symm)
  · exact hp (by have := hfs h2; simpa [Lit.neg] using this.symm)
  · exact hc (by have := hfs h2; simpa [Lit.neg] using this)
  · exact neg_ne _ h2
  · rw [neg_neg] at h2; exact hcp h2
  · exact hp (by have := hfs h2; simpa [Lit.neg] using this)
  · exact hcp (SpareElimination.neg_inj h2.symm)
  · exact neg_ne _ h2

/-- **The one-free-name lemma.** If `C` is RAT on `p` with respect to `Γ` and the variable `s`
occurs neither in `Γ` nor in `C`, then DRAT⁻₂ (RUP lines and RAT lines of width ≤ 2) goes from
`Γ` to exactly `Γ ∪ {C}`, with no other variable than those of `Γ`, `C` and `s`, in at most
`6|C| + 6|Γ| + 10` lines. -/
theorem narrow_rat {V : Fin n → Prop} {Γ : CNF n} {C : Clause n} {p : Lit n}
    (hΓ : TautFree Γ) (hfree : Free Γ s) (hCs : ∀ l ∈ C, l.1 ≠ s) (hC : ¬ Taut C)
    (hrat : RATon Γ C p) (hVs : V s) (hVΓ : VarsIn V Γ) (hVC : ∀ l ∈ C, V l.1)
    (hw : (C.erase p).Nonempty) :
    ∃ E, Run NStep V Γ E (insert C Γ) ∧ E.length ≤ 6 * C.card + 6 * Γ.card + 10 := by
  classical
  have hpC : p ∈ C := hrat.1
  have hps : p.1 ≠ s := hCs p hpC
  have hpnC : p.neg ∉ C := fun h => hC (taut_of_mem hpC h)
  set C' := C.erase p with hC'def
  have hC's : ∀ l ∈ C', l.1 ≠ s := fun l hl => hCs l (mem_of_mem_erase hl)
  have hpC' : p ∉ C' := fun h => (mem_erase.mp h).1 rfl
  have hpnC' : p.neg ∉ C' := fun h => hpnC (mem_of_mem_erase h)
  have hfs : ∀ {a b : Lit n}, a = b → a.1 = b.1 := fun h => h ▸ rfl
  have hnoS : ∀ D ∈ Γ, ∀ b, ((s, b) : Lit n) ∉ D := fun D hD b h => hfree D hD _ h rfl
  -- Phase 1: s ↔ ⋀_{c ∈ C'} c̄
  obtain ⟨E1, hE1, hl1⟩ := chain_all s (V := V) hfree hVs C'.toList
    (by intro h; exact (Finset.toList_eq_nil.mp h ▸ hw).ne_empty rfl) (nodup_toList _)
    (fun l hl => hC's l (mem_toList.mp hl))
    (by rw [toList_toFinset]; exact fun h => hC (taut_mono (erase_subset _ _) h))
    (fun l hl => hVC l (mem_of_mem_erase (mem_toList.mp hl)))
  rw [toList_toFinset] at hE1
  rw [length_toList] at hl1
  set N' := C'.image (nc' s p) with hN'def
  set Nn := C'.image (nc s) with hNndef
  have hpnc : ∀ c ∈ C', p ∉ nc s c := by
    intro c hc h
    simp only [nc, mem_insert, mem_singleton] at h
    rcases h with h | h
    · exact hps (hfs h)
    · exact hpnC' (by rw [h, neg_neg]; exact hc)
  -- Phase 2a: s̄ ∨ c̄ ∨ p
  obtain ⟨E2, hE2, hl2⟩ := run_adds_finset (I := NStep) (V := V) N' (Γ ∪ defA s C') (by
    intro D hD Γ' h1 _
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hD
    refine ⟨not_taut_nc' s hps (hC's c hc) (fun h => hpC' (h ▸ hc)), ?_, ?_⟩
    · intro l hl
      simp only [nc', mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact hVs
      · exact hVC c (mem_of_mem_erase hc)
      · exact hVC _ hpC
    · refine nstep_sub (h1 (mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ hc)))) ?_
      intro x hx
      simp only [nc, nc', mem_insert, mem_singleton] at hx ⊢
      tauto)
  -- Phase 2b: delete s̄ ∨ c̄
  obtain ⟨E3, hE3, hl3⟩ := run_dels_finset (I := NStep) (V := V) Nn (Γ ∪ defA s C' ∪ N') (by
    intro D hD; exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem hD)))
  -- Phase 2c: s ∨ p̄ (blocked on s)
  set Q : Clause n := {(s, true), p.neg} with hQdef
  set Δ2 := (Γ ∪ defA s C' ∪ N') \ Nn with hΔ2
  have hQ : Run NStep V Δ2 [.add Q] (insert Q Δ2) := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · intro h
      obtain ⟨l, h1, h2⟩ := taut_iff.mp h
      simp only [hQdef, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact neg_ne _ h2
      · exact hps (by have := hfs h2; simp [Lit.neg] at this; exact this.symm)
      · exact hps (by have := hfs h2; simp [Lit.neg] at this; exact this)
      · exact neg_ne _ h2
    · intro l hl
      simp only [hQdef, mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hVs
      · exact hVC p hpC
    · refine nstep_blocked (q := (s, true)) (card_pair_le _ _) (by simp [hQdef]) fun D hD hsD => ?_
      rw [neg_s_true] at hsD
      obtain ⟨hD, hDn⟩ := mem_sdiff.mp hD
      rcases mem_union.mp hD with hD | hD
      · rcases mem_union.mp hD with hD | hD
        · exact absurd hsD (hnoS D hD false)
        · simp only [defA, mem_insert, mem_image] at hD
          rcases hD with rfl | ⟨c, hc, rfl⟩
          · rcases mem_insert.mp hsD with h | h
            · simp at h
            · exact absurd rfl (hC's _ h)
          · exact absurd (mem_image_of_mem _ hc) hDn
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hD
        refine taut_of_mem (l := p) (mem_union_right _ ?_) (mem_union_left _ ?_)
        · exact mem_erase.mpr ⟨fun h => hps (hfs h), by simp [nc']⟩
        · exact mem_erase.mpr ⟨fun h => hps (by have := hfs h; simpa [Lit.neg] using this),
            by simp [hQdef]⟩
  -- Phase 3: move the clauses of `p` onto `s`
  set Δ2' := insert Q Δ2 with hΔ2'
  set Tp := (Γ.filter fun E => p ∈ E).image fun E => insert (s, true) (E.erase p) with hTp
  set Tn := (Γ.filter fun E => p.neg ∈ E).image fun E => insert (s, false) (E.erase p.neg)
    with hTn
  have hΓΔ2 : Γ ⊆ Δ2' := by
    intro E hE
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ hE), ?_⟩)
    intro h
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    exact hnoS _ hE false (nc_mem_s_false s)
  have hN'Δ2 : ∀ c ∈ C', nc' s p c ∈ Δ2' := by
    intro c hc
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ hc), ?_⟩)
    intro h
    obtain ⟨c', hc', he⟩ := mem_image.mp h
    exact hpnc c' hc' (he ▸ by simp [nc'])
  have hQΔ2 : Q ∈ Δ2' := mem_insert_self _ _
  obtain ⟨E4, hE4, hl4⟩ := run_adds_finset (I := NStep) (V := V) (Tp ∪ Tn) Δ2' (by
    intro D hD Γ' h1 _
    rcases mem_union.mp hD with hD | hD
    · obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
      obtain ⟨hE, hpE⟩ := mem_filter.mp hE
      refine ⟨not_taut_insert (fun h => hΓ E hE (taut_mono (erase_subset _ _) h))
        (fun h => hnoS E hE false (mem_of_mem_erase h)), ?_, ?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · exact hVs
        · exact hVΓ E hE l (mem_of_mem_erase hl)
      · exact nstep_rup (rup_pos s (h1 (hΓΔ2 hE)) (h1 hQΔ2))
    · obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
      obtain ⟨hE, hpE⟩ := mem_filter.mp hE
      refine ⟨not_taut_insert (fun h => hΓ E hE (taut_mono (erase_subset _ _) h))
        (fun h => hnoS E hE true (mem_of_mem_erase h)), ?_, ?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · exact hVs
        · exact hVΓ E hE l (mem_of_mem_erase hl)
      · exact nstep_rup (rup_neg s (hΓΔ2.trans h1) hrat hE hpE fun c hc => h1 (hN'Δ2 c hc)))
  -- Phase 4: delete the old clauses of `p`, the clauses `s̄ ∨ c̄ ∨ p` and `s ∨ p̄`
  set Δ3 := Δ2' ∪ (Tp ∪ Tn) with hΔ3
  set Γp := Γ.filter fun E => p ∈ E ∨ p.neg ∈ E with hΓp
  set Sdel := Γp ∪ N' ∪ {Q} with hSdel
  obtain ⟨E5, hE5, hl5⟩ := run_dels_finset (I := NStep) (V := V) Sdel Δ3 (by
    intro D hD
    rcases mem_union.mp hD with hD | hD
    · rcases mem_union.mp hD with hD | hD
      · exact mem_union_left _ (hΓΔ2 (mem_filter.mp hD).1)
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hD
        exact mem_union_left _ (hN'Δ2 c hc)
    · rw [mem_singleton.mp hD]; exact mem_union_left _ hQΔ2)
  set Δ4 := Δ3 \ Sdel with hΔ4
  have hS1C' : insert (s, true) C' ∈ Δ4 := by
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_union_left _ (mem_union_right _ (mem_insert_self _ _)), ?_⟩)), ?_⟩
    · intro h
      obtain ⟨c, hc, he⟩ := mem_image.mp h
      have : ((s, false) : Lit n) ∈ insert (s, true) C' := he ▸ nc_mem_s_false s
      rcases mem_insert.mp this with h | h
      · simp at h
      · exact hC's _ h rfl
    · intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact hnoS _ (mem_filter.mp h).1 true (mem_insert_self _ _)
        · obtain ⟨c, hc, he⟩ := mem_image.mp h
          have : ((s, false) : Lit n) ∈ insert (s, true) C' := he ▸ (by simp [nc'])
          rcases mem_insert.mp this with h | h
          · simp at h
          · exact hC's _ h rfl
      · have : p.neg ∈ insert (s, true) C' := (mem_singleton.mp h) ▸ (by simp [hQdef])
        rcases mem_insert.mp this with h | h
        · exact hps (by have := hfs h; simpa [Lit.neg] using this)
        · exact hpnC' h
  have hTΔ4 : Tp ∪ Tn ⊆ Δ4 := by
    intro D hD
    refine mem_sdiff.mpr ⟨mem_union_right _ hD, ?_⟩
    intro h
    -- every clause of `Tp ∪ Tn` has `s` with exactly one sign and no other clause of `Sdel` does
    rcases mem_union.mp hD with hD | hD
    · obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
      obtain ⟨hE, hpE⟩ := mem_filter.mp hE
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact hnoS _ (mem_filter.mp h).1 true (mem_insert_self _ _)
        · obtain ⟨c, hc, he⟩ := mem_image.mp h
          have : ((s, false) : Lit n) ∈ insert (s, true) (E.erase p) := he ▸ (by simp [nc'])
          rcases mem_insert.mp this with h | h
          · simp at h
          · exact hnoS E hE false (mem_of_mem_erase h)
      · have : p.neg ∈ insert (s, true) (E.erase p) := (mem_singleton.mp h) ▸ (by simp [hQdef])
        rcases mem_insert.mp this with h | h
        · exact hps (by have := hfs h; simpa [Lit.neg] using this)
        · exact hΓ E hE (taut_of_mem hpE (mem_of_mem_erase h))
    · obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
      obtain ⟨hE, hpE⟩ := mem_filter.mp hE
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact hnoS _ (mem_filter.mp h).1 false (mem_insert_self _ _)
        · obtain ⟨c, hc, he⟩ := mem_image.mp h
          have : p ∈ insert (s, false) (E.erase p.neg) := he ▸ (by simp [nc'])
          rcases mem_insert.mp this with h | h
          · exact hps (hfs h)
          · exact hΓ E hE (taut_of_mem (mem_of_mem_erase h) hpE)
      · have : ((s, true) : Lit n) ∈ insert (s, false) (E.erase p.neg) :=
          (mem_singleton.mp h) ▸ (by simp [hQdef])
        rcases mem_insert.mp this with h | h
        · simp at h
        · exact hnoS E hE true (mem_of_mem_erase h)
  have hF1 : ∀ D ∈ Δ4, p ∉ D ∧ p.neg ∉ D := by
    intro D hD
    obtain ⟨hD, hDS⟩ := mem_sdiff.mp hD
    rcases mem_union.mp hD with hD | hD
    · rcases mem_insert.mp hD with rfl | hD
      · exact absurd (mem_union_right _ (mem_singleton_self _)) hDS
      obtain ⟨hD, hDn⟩ := mem_sdiff.mp hD
      rcases mem_union.mp hD with hD | hD
      · rcases mem_union.mp hD with hD | hD
        · by_contra hc
          refine hDS (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hD, ?_⟩)))
          by_contra h'
          push Not at h'
          exact hc ⟨h'.1, h'.2⟩
        · simp only [defA, mem_insert, mem_image] at hD
          rcases hD with rfl | ⟨c, hc, rfl⟩
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases mem_insert.mp h with h | h
              · exact hps (hfs h)
              · exact hpC' h
            · rcases mem_insert.mp h with h | h
              · exact hps (by have := hfs h; simpa [Lit.neg] using this)
              · exact hpnC' h
          · exact absurd (mem_image_of_mem _ hc) hDn
      · exact absurd (mem_union_left _ (mem_union_right _ hD)) hDS
    · rcases mem_union.mp hD with hD | hD
      · obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
        obtain ⟨hE, hpE⟩ := mem_filter.mp hE
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases mem_insert.mp h with h | h
          · exact hps (hfs h)
          · exact (mem_erase.mp h).1 rfl
        · rcases mem_insert.mp h with h | h
          · exact hps (by have := hfs h; simpa [Lit.neg] using this)
          · exact hΓ E hE (taut_of_mem hpE (mem_of_mem_erase h))
      · obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
        obtain ⟨hE, hpE⟩ := mem_filter.mp hE
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases mem_insert.mp h with h | h
          · exact hps (hfs h)
          · exact hΓ E hE (taut_of_mem (mem_of_mem_erase h) hpE)
        · rcases mem_insert.mp h with h | h
          · exact hps (by have := hfs h; simpa [Lit.neg] using this)
          · exact (mem_erase.mp h).1 rfl
  -- Phase 5: the copy `p ↔ s`, the old clauses back by RUP, delete everything on `s`
  set K1 : Clause n := {p.neg, (s, true)} with hK1def
  set K0 : Clause n := {p, (s, false)} with hK0def
  have hK1t : ¬ Taut K1 := by
    intro h
    obtain ⟨l, h1, h2⟩ := taut_iff.mp h
    simp only [hK1def, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact neg_ne _ h2
    · exact hps (by have := hfs h2; simp [Lit.neg] at this; exact this)
    · exact hps (by have := hfs h2; simp [Lit.neg] at this; exact this.symm)
    · exact neg_ne _ h2
  have hK0t : ¬ Taut K0 := by
    intro h
    obtain ⟨l, h1, h2⟩ := taut_iff.mp h
    simp only [hK0def, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact neg_ne _ h2
    · exact hps (by have := hfs h2; simp [Lit.neg] at this; exact this)
    · exact hps (by have := hfs h2; simp [Lit.neg] at this; exact this.symm)
    · exact neg_ne _ h2
  have hK : Run NStep V Δ4 [.add K1, .add K0] (insert K0 (insert K1 Δ4)) := by
    refine ⟨hK1t, ?_, ?_, hK0t, ?_, ?_, rfl⟩
    · intro l hl
      simp only [hK1def, mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hVC p hpC
      · exact hVs
    · refine nstep_blocked (q := p.neg) (card_pair_le _ _) (by simp [hK1def]) fun D hD hpD => ?_
      rw [neg_neg] at hpD
      exact absurd hpD (hF1 D hD).1
    · intro l hl
      simp only [hK0def, mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hVC _ hpC
      · exact hVs
    · refine nstep_blocked (q := p) (card_pair_le _ _) (by simp [hK0def]) fun D hD hpD => ?_
      rcases mem_insert.mp hD with rfl | hD
      · refine taut_of_mem (l := (s, true)) (mem_union_right _ ?_) (mem_union_left _ ?_)
        · have hne : ((s, true) : Lit n) ≠ p.neg := fun h => hps (by
            have := hfs h; simp [Lit.neg] at this; exact this.symm)
          exact mem_erase.mpr ⟨hne, by simp [hK1def]⟩
        · rw [neg_s_true]
          exact mem_erase.mpr ⟨fun h => hps (by have := hfs h; exact this.symm), by simp [hK0def]⟩
      · exact absurd hpD (hF1 D hD).2
  set Δ5 := insert K0 (insert K1 Δ4) with hΔ5
  have hTΔ5 : Tp ∪ Tn ⊆ Δ5 := fun D hD => mem_insert_of_mem (mem_insert_of_mem (hTΔ4 hD))
  obtain ⟨E6, hE6, hl6⟩ := run_adds_finset (I := NStep) (V := V) (insert C Γp) Δ5 (by
    intro D hD Γ' h1 _
    have hK0' : K0 ∈ Γ' := h1 (mem_insert_self _ _)
    have hK1' : K1 ∈ Γ' := h1 (mem_insert_of_mem (mem_insert_self _ _))
    rcases mem_insert.mp hD with rfl | hD
    · refine ⟨hC, hVC, nstep_rup (rup_back_pos s hpC ?_ hK0')⟩
      exact h1 (mem_insert_of_mem (mem_insert_of_mem hS1C'))
    · obtain ⟨hDΓ, hpD⟩ := mem_filter.mp hD
      refine ⟨hΓ D hDΓ, fun l hl => hVΓ D hDΓ l hl, ?_⟩
      rcases hpD with hpD | hpD
      · exact nstep_rup (rup_back_pos s hpD (h1 (hTΔ5 (mem_union_left _
          (mem_image_of_mem _ (mem_filter.mpr ⟨hDΓ, hpD⟩))))) hK0')
      · exact nstep_rup (rup_back_neg s hpD (h1 (hTΔ5 (mem_union_right _
          (mem_image_of_mem _ (mem_filter.mpr ⟨hDΓ, hpD⟩))))) hK1'))
  set R := Tp ∪ Tn ∪ {insert (s, true) C', K1, K0} with hRdef
  obtain ⟨E7, hE7, hl7⟩ := run_dels_finset (I := NStep) (V := V) R (Δ5 ∪ insert C Γp) (by
    intro D hD
    rcases mem_union.mp hD with hD | hD
    · exact mem_union_left _ (hTΔ5 hD)
    · simp only [mem_insert, mem_singleton] at hD
      rcases hD with rfl | rfl | rfl
      · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hS1C'))
      · exact mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
      · exact mem_union_left _ (mem_insert_self _ _))
  -- The final set
  have hnoC : ∀ b, ((s, b) : Lit n) ∉ C := fun b h => hCs _ h rfl
  have noR : ∀ D : Clause n, (∀ b, ((s, b) : Lit n) ∉ D) → D ∉ R := by
    intro D hD h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨E, _, rfl⟩ := mem_image.mp h
        exact hD true (mem_insert_self _ _)
      · obtain ⟨E, _, rfl⟩ := mem_image.mp h
        exact hD false (mem_insert_self _ _)
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hD true (mem_insert_self _ _)
      · exact hD true (by simp [hK1def])
      · exact hD false (by simp [hK0def])
  have hfinal : (Δ5 ∪ insert C Γp) \ R = insert C Γ := by
    ext D
    constructor
    · intro h
      obtain ⟨hD, hDR⟩ := mem_sdiff.mp h
      rcases mem_union.mp hD with hD | hD
      · rcases mem_insert.mp hD with rfl | hD
        · exact absurd (mem_union_right _ (by simp)) hDR
        rcases mem_insert.mp hD with rfl | hD
        · exact absurd (mem_union_right _ (by simp)) hDR
        obtain ⟨hD3, hDS⟩ := mem_sdiff.mp hD
        rcases mem_union.mp hD3 with hD | hD
        · rcases mem_insert.mp hD with rfl | hD
          · exact absurd (mem_union_right _ (mem_singleton_self _)) hDS
          obtain ⟨hD, hDn⟩ := mem_sdiff.mp hD
          rcases mem_union.mp hD with hD | hD
          · rcases mem_union.mp hD with hD | hD
            · exact mem_insert_of_mem hD
            · simp only [defA, mem_insert, mem_image] at hD
              rcases hD with rfl | ⟨c, hc, rfl⟩
              · exact absurd (mem_union_right _ (by simp)) hDR
              · exact absurd (mem_image_of_mem _ hc) hDn
          · exact absurd (mem_union_left _ (mem_union_right _ hD)) hDS
        · exact absurd (mem_union_left _ hD) hDR
      · rcases mem_insert.mp hD with rfl | hD
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mp hD).1
    · intro h
      rcases mem_insert.mp h with rfl | hDΓ
      · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_insert_self _ _), noR _ hnoC⟩
      · refine mem_sdiff.mpr ⟨?_, noR _ (hnoS D hDΓ)⟩
        by_cases hp : D ∈ Γp
        · exact mem_union_right _ (mem_insert_of_mem hp)
        · refine mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr
            ⟨mem_union_left _ (hΓΔ2 hDΓ), ?_⟩)))
          intro h'
          rcases mem_union.mp h' with h' | h'
          · rcases mem_union.mp h' with h' | h'
            · exact hp h'
            · obtain ⟨c, _, rfl⟩ := mem_image.mp h'
              exact hnoS _ hDΓ false (by simp [nc'])
          · rw [mem_singleton.mp h'] at hDΓ
            exact hnoS _ hDΓ true (by simp [hQdef])
  refine ⟨E1 ++ E2 ++ E3 ++ [.add Q] ++ E4 ++ E5 ++ [.add K1, .add K0] ++ E6 ++ E7, ?_, ?_⟩
  · rw [← hfinal]
    exact run_append (run_append (run_append (run_append (run_append (run_append
      (run_append (run_append hE1 hE2) hE3) hQ) hE4) hE5) hK) hE6) hE7
  · have c1 : N'.card ≤ C'.card := card_image_le
    have c2 : Nn.card ≤ C'.card := card_image_le
    have c3 : Tp.card ≤ Γ.card := card_image_le.trans (card_filter_le _ _)
    have c4 : Tn.card ≤ Γ.card := card_image_le.trans (card_filter_le _ _)
    have c5 : (Tp ∪ Tn).card ≤ Tp.card + Tn.card := card_union_le _ _
    have c6 : Γp.card ≤ Γ.card := card_filter_le _ _
    have c7 : Sdel.card ≤ Γp.card + N'.card + 1 := by
      refine (card_union_le _ _).trans ?_
      have := card_union_le Γp N'
      simp only [card_singleton]
      omega
    have c8 : (insert C Γp).card ≤ Γp.card + 1 := card_insert_le _ _
    have c9 : R.card ≤ Tp.card + Tn.card + 3 := by
      refine (card_union_le _ _).trans ?_
      have h3 : ({insert (s, true) C', K1, K0} : CNF n).card ≤ 3 :=
        (card_insert_le _ _).trans (by
          have := card_insert_le K1 ({K0} : CNF n)
          simp only [card_singleton] at this
          omega)
      omega
    have c10 : C'.card ≤ C.card := card_erase_le
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **A DRAT⁻ step with a free name, in DRAT⁻₂.** -/
theorem narrow_step {V : Fin n → Prop} {Γ : CNF n} {C : Clause n}
    (hΓ : TautFree Γ) (hfree : Free Γ s) (hCs : ∀ l ∈ C, l.1 ≠ s) (hC : ¬ Taut C)
    (hstep : Step .RAT Γ C) (hVs : V s) (hVΓ : VarsIn V Γ) (hVC : ∀ l ∈ C, V l.1) :
    ∃ E, Run NStep V Γ E (insert C Γ) ∧ E.length ≤ 6 * C.card + 6 * Γ.card + 10 := by
  classical
  rcases hstep with hr | ⟨p, hrat⟩
  · exact ⟨[.add C], ⟨hC, hVC, nstep_rup hr, rfl⟩, by simp⟩
  · by_cases hw : C.card ≤ 2
    · exact ⟨[.add C], ⟨hC, hVC, Or.inr ⟨hw, p, hrat⟩, rfl⟩, by simp⟩
    · have hne : (C.erase p).Nonempty := by
        rw [← card_pos, card_erase_of_mem hrat.1]
        omega
      exact narrow_rat s hΓ hfree hCs hC hrat hVs hVΓ hVC hne

/-- **A DRAT⁻ run in which `s` never occurs is a DRAT⁻₂ run** (using `s` as the free name). -/
theorem narrow_run {W : Fin n → Prop} (hWs : ∀ x, W x → x ≠ s) (M : ℕ) :
    ∀ (E : List (DStep n)) (Γ Γ' : CNF n), TautFree Γ → VarsIn W Γ → Γ.card + E.length ≤ M →
      Run (Step .RAT) W Γ E Γ' →
      ∃ E', Run NStep (fun x => W x ∨ x = s) Γ E' Γ' ∧
        E'.length ≤ E.length * (12 * n + 6 * M + 10) := by
  intro E Γ Γ' hΓ hW hM h
  have key := sim (I := Step .RAT) (V := W) (I' := NStep) (V' := fun x => W x ∨ x = s) id
    (fun Γ => TautFree Γ ∧ VarsIn W Γ) M (12 * n + 6 * M + 10)
    (by
      rintro Γ C ⟨h1, h2⟩ hM hC hCV hI
      refine ⟨⟨h1.insert hC, h2.insert hCV⟩, ?_⟩
      obtain ⟨E, hE, hl⟩ := narrow_step (V := fun x => W x ∨ x = s) s h1
        (fun D hD l hl => hWs _ (h2 D hD l hl)) (fun l hl => hWs _ (hCV l hl)) hC hI
        (Or.inr rfl) (fun D hD l hl => Or.inl (h2 D hD l hl)) (fun l hl => Or.inl (hCV l hl))
      refine ⟨E, hE, hl.trans ?_⟩
      have := card_clause_le C
      omega)
    (by
      rintro Γ C ⟨h1, h2⟩ _ hC
      refine ⟨⟨fun D hD => h1 D (mem_of_mem_erase hD), fun D hD => h2 D (mem_of_mem_erase hD)⟩,
        [.del C], ⟨hC, rfl⟩, by simp⟩)
    E Γ Γ' ⟨hΓ, hW⟩ hM h
  exact key.2

/-! ### Evacuation of one input variable, in DRAT⁻₂ -/

theorem run_evacuate {V : Fin n → Prop} {Γ : CNF n} (hΓ : TautFree Γ) (hV : VarsIn V Γ)
    (v : Fin n) :
    ∃ E, Run NStep V Γ E (DP v Γ) ∧
      E.length ≤ (dpRes (v, true) Γ ∪ dpRes (v, false) Γ).card + Γ.card := by
  classical
  set S := dpRes (v, true) Γ ∪ dpRes (v, false) Γ with hS
  have hres : ∀ C ∈ S, ∃ q A B, A ∈ Γ ∧ B ∈ Γ ∧ q ∈ A ∧ q.neg ∈ B ∧ ¬ Taut C ∧ q.1 = v ∧
      C = res q A B := by
    intro C hC
    rcases mem_union.mp hC with hC | hC
    · obtain ⟨A, hA, B, hB, hq, hqn, ht, rfl⟩ := mem_dpRes.mp hC
      exact ⟨_, A, B, hA, hB, hq, hqn, ht, rfl, rfl⟩
    · obtain ⟨A, hA, B, hB, hq, hqn, ht, rfl⟩ := mem_dpRes.mp hC
      exact ⟨_, A, B, hA, hB, hq, hqn, ht, rfl, rfl⟩
  obtain ⟨E1, hE1, hl1⟩ := run_adds_finset (I := NStep) (V := V) S Γ (by
    intro C hC Γ' h1 _
    obtain ⟨q, A, B, hA, hB, hq, hqn, ht, -, rfl⟩ := hres C hC
    refine ⟨ht, fun l hl => ?_, nstep_rup (rup_res q (h1 hA) (h1 hB))⟩
    rcases mem_union.mp hl with hl | hl
    · exact hV A hA l (mem_of_mem_erase hl)
    · exact hV B hB l (mem_of_mem_erase hl))
  set Gv := Γ.filter fun C => ∃ l ∈ C, l.1 = v with hGv
  obtain ⟨E2, hE2, hl2⟩ := run_dels_finset (I := NStep) (V := V) Gv (Γ ∪ S)
    (fun C hC => mem_union_left _ (mem_filter.mp hC).1)
  have hfin : (Γ ∪ S) \ Gv = DP v Γ := by
    ext C
    rw [mem_sdiff, mem_union, mem_DP]
    constructor
    · rintro ⟨hC | hC, hn⟩
      · exact Or.inl ⟨hC, fun l hl e => hn (mem_filter.mpr ⟨hC, l, hl, e⟩)⟩
      · obtain ⟨q, A, B, hA, hB, hq, hqn, ht, hqv, rfl⟩ := hres C hC
        exact Or.inr ⟨q, A, B, hqv, hA, hB, hq, hqn, ht, rfl⟩
    · rintro (⟨hC, hn⟩ | ⟨q, A, B, hqv, hA, hB, hq, hqn, ht, rfl⟩)
      · exact ⟨Or.inl hC, fun h => by obtain ⟨-, l, hl, e⟩ := mem_filter.mp h; exact hn l hl e⟩
      · refine ⟨Or.inr ?_, fun h => ?_⟩
        · obtain ⟨x, b⟩ := q
          obtain rfl : x = v := hqv
          cases b
          · exact mem_union_right _ (mem_dpRes.mpr ⟨A, hA, B, hB, hq, hqn, ht, rfl⟩)
          · exact mem_union_left _ (mem_dpRes.mpr ⟨A, hA, B, hB, hq, hqn, ht, rfl⟩)
        · obtain ⟨-, l, hl, e⟩ := mem_filter.mp h
          exact res_free (hΓ A hA) (hΓ B hB) hq hqn l hl (by rw [e, hqv])
  refine ⟨E1 ++ E2, hfin ▸ run_append hE1 hE2, ?_⟩
  rw [List.length_append, hl1, hl2]
  have : Gv.card ≤ Γ.card := card_filter_le _ _
  omega

/-! ### The theorem -/

/-- **DRAT⁻₂ polynomially simulates DRAT⁻, with no new variables.** Let `F` be a CNF whose clauses
are not tautologies and `v` a variable occurring in `F`. A DRAT⁻ refutation of `F` with `k` steps
gives a DRAT⁻₂ refutation of `F` (every RAT line of width at most two; only variables of `F`).
Construction: evacuate `v` (Davis–Putnam, RUP lines and deletions); replay the refutation on
`DP_v` (`SpareElimination.eliminate_spare_run`, Theorem 7(b) of the paper), in which `v` occurs
nowhere; replace each wide RAT line by the one-free-name segment with `v` as the free name
(`narrow_rat`). -/
theorem drat2_simulates_drat {F : CNF n} (hF : ∀ D ∈ F, ¬ Taut D) {E : List (DStep n)}
    (hE : Systems.DRefutation .RAT F E) (v : Fin n) (hv : Occurs F v) :
    ∃ E', Systems.DRefutationOf NStep F F E' ∧
      E'.length ≤ dpCard F.card + F.card + E.length * elimCost (F.card + E.length) *
        (12 * n + 6 * (dpCard F.card + E.length * elimCost (F.card + E.length)) + 10) := by
  classical
  obtain ⟨Γ', hrun, hemp⟩ := (dRefutationOf_iff E F).mp hE
  have hVF : VarsIn (Occurs F) F := fun D hD l hl => ⟨D, hD, l.2, hl⟩
  obtain ⟨E1, hE1, hl1⟩ := run_evacuate (V := Occurs F) hF hVF v
  obtain ⟨E2, hE2, hl2⟩ := eliminate_spare_run v hF hVF hrun
  set k := E.length * elimCost (F.card + E.length) with hk
  have hDPc : (DP v F).card ≤ dpCard F.card := card_DP_le v F
  obtain ⟨E3, hE3, hl3⟩ := narrow_run (W := fun x => Occurs F x ∧ x ≠ v) v
    (fun x hx => hx.2) (dpCard F.card + k) E2 (DP v F) (DP v Γ') (DP_tautFree hF)
    (DP_varsIn hF hVF) (by omega) hE2
  have hE3' : Run NStep (Occurs F) (DP v F) E3 (DP v Γ') :=
    run_mono (fun _ _ _ h => h) (fun x hx => hx.elim (fun h => h.1) (fun h => h ▸ hv)) hE3
  refine ⟨E1 ++ E3, (dRefutationOf_iff (E1 ++ E3) F).mpr
    ⟨DP v Γ', run_append hE1 hE3', empty_mem_DP hemp⟩, ?_⟩
  have hres : (dpRes (v, true) F ∪ dpRes (v, false) F).card ≤ dpCard F.card := by
    have hr : ∀ q : Lit n, (dpRes q F).card ≤ F.card * F.card := by
      intro q
      have hsub : dpRes q F ⊆ ((F.filter fun A => q ∈ A) ×ˢ (F.filter fun B => q.neg ∈ B)).image
          fun x => res q x.1 x.2 := by
        intro C hC
        obtain ⟨A, hA, B, hB, hq, hqn, -, rfl⟩ := mem_dpRes.mp hC
        exact mem_image.mpr ⟨(A, B), mem_product.mpr
          ⟨mem_filter.mpr ⟨hA, hq⟩, mem_filter.mpr ⟨hB, hqn⟩⟩, rfl⟩
      refine (card_le_card hsub).trans (card_image_le.trans ?_)
      rw [card_product]
      exact Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
    have := card_union_le (dpRes (v, true) F) (dpRes (v, false) F)
    have h1 := hr (v, true)
    have h2 := hr (v, false)
    unfold dpCard
    omega
  rw [List.length_append]
  have := Nat.mul_le_mul_right (12 * n + 6 * (dpCard F.card + k) + 10) hl2
  omega

end Assembly

end Redundancy.Width2

