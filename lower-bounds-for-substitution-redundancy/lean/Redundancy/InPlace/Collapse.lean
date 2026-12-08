import Redundancy.InPlace.Unpadding

/-!
# Collapsing the chain of a padded formula (Proposition 18)

Let `σ` send every chain name of `pad F u m` to `u` (`collapseLit`, `collapseClause`). Under `σ`
the chain clauses become tautologies and the padded clauses become the clauses of `F`
(`img_pad`). Unit propagation is closed under `σ` (`rup_mapLit`), so unit propagation lines and
deletions are transferred, whatever chain names they mention. A RAT line on `p` is transferred
when (A) some clause `p̄ ∨ E` of the current set has all literals of `E` sent to `σ(p)`, or (B)
every clause whose image is not a tautology and contains `σ(p̄)` contains `p̄` itself and no
other literal sent to `σ(p̄)` (`Collapsible`, `step_img`).

* **`collapse`**: a refutation of `pad F u m` all of whose lines are collapsible gives a DRAT⁻
  refutation of `F` with at most as many steps (`CollapsePadding`).
* **`unpad_frozen`**: a DRAT⁻ refutation of `pad F u m` in which no added and no deleted clause
  contains a chain name is of this kind (`UnpadFrozen`): RAT lines on `u` satisfy (A) with the
  chain clause `ū ∨ w₁`, all other RAT lines satisfy (B).
* `safe_sound`: a refutation all of whose lines are collapsible is a DRAT refutation.
-/

namespace Redundancy.Unpadding

open Finset Systems Clausal DeletionLemmas Cnf DRATvsER ConstantSpare

variable {n : ℕ}

section Collapse

variable {m : ℕ}

/-- **Unit propagation is closed under any negation-compatible literal map** (in particular
under identifying variables): a clause whose image is a tautology is simply dropped. -/
theorem rup_mapLit {N : ℕ} (f : Lit N → Lit N) (hfneg : ∀ l, f l.neg = (f l).neg)
    {Γ Γ' : CNF N} {C : Clause N} (hΓ : ∀ D ∈ Γ, Taut (D.image f) ∨ D.image f ∈ Γ')
    (h : RUP Γ C) : RUP Γ' (C.image f) := by
  rw [SpareElimination.rup_iff] at h ⊢
  intro b' hb'
  have hb : ∀ l, l ∈ univ.filter (fun l => f l ∈ b') ↔ f l ∈ b' := fun l => by simp
  have hmodel : SpareElimination.Model Γ (univ.filter fun l => f l ∈ b') := by
    refine ⟨fun l hl hn => ?_, fun D hD => ?_⟩
    · rw [hb] at hl hn; rw [hfneg] at hn; exact hb'.1 _ hl hn
    · rcases hΓ D hD with ht | hm
      · obtain ⟨y, h1, h2⟩ := ht
        obtain ⟨l1, hl1, e1⟩ := mem_image.mp h1
        obtain ⟨l2, hl2, e2⟩ := mem_image.mp h2
        have e : f l2 = (f l1).neg := by rw [e1, e2]; rfl
        by_cases c1 : f l1 ∈ b'
        · exact Or.inl ⟨l1, hl1, (hb l1).mpr c1⟩
        · by_cases c2 : f l2 ∈ b'
          · exact Or.inl ⟨l2, hl2, (hb l2).mpr c2⟩
          · refine Or.inr ⟨l1, hl1, l2, hl2, ?_, ?_, ?_⟩
            · intro h; subst h; exact SpareElimination.neg_ne _ e.symm
            · rw [hb, hfneg, ← e]; exact c2
            · rw [hb, hfneg, e, SpareElimination.neg_neg]; exact c1
      · rcases hb'.2 _ hm with ⟨l', hl', hlb⟩ | ⟨l1', h1, l2', h2, hne, hn1, hn2⟩
        · obtain ⟨l, hl, rfl⟩ := mem_image.mp hl'
          exact Or.inl ⟨l, hl, (hb l).mpr hlb⟩
        · obtain ⟨l1, hl1, rfl⟩ := mem_image.mp h1
          obtain ⟨l2, hl2, rfl⟩ := mem_image.mp h2
          refine Or.inr ⟨l1, hl1, l2, hl2, fun e => hne (by rw [e]), ?_, ?_⟩
          · rw [hb, hfneg]; exact hn1
          · rw [hb, hfneg]; exact hn2
  obtain ⟨l, hl, hn⟩ := h _ hmodel
  refine ⟨f l, mem_image_of_mem _ hl, ?_⟩
  rw [← hfneg]; rwa [hb] at hn

/-- The collapsed database: the non-tautological images. -/
def img (m : ℕ) (u : Fin n) (Γ : CNF (n + m)) : CNF (n + m) :=
  (Γ.image (collapseClause m u)).filter fun C => ¬ Taut C

/-- No chain name occurs. -/
def Wfree (C : Clause (n + m)) : Prop := ∀ l ∈ C, l.1.val < n

theorem sL_neg (u : Fin n) (l : Lit (n + m)) : collapseLit m u l.neg = (collapseLit m u l).neg := rfl

theorem sL_lo {u : Fin n} {l : Lit (n + m)} (h : l.1.val < n) : collapseLit m u l = l := by
  simp [collapseLit, collapseVar, show ¬ n ≤ l.1.val by omega]

theorem sL_hi {u : Fin n} {l : Lit (n + m)} (h : n ≤ l.1.val) : collapseLit m u l = (liftVar m u, l.2) := by
  simp [collapseLit, collapseVar, h]

theorem sC_wfree {u : Fin n} {C : Clause (n + m)} (h : Wfree C) : collapseClause m u C = C := by
  unfold collapseClause
  conv_rhs => rw [← Finset.image_id (s := C)]
  exact image_congr fun l hl => sL_lo (h l hl)

theorem taut_sC {u : Fin n} {C : Clause (n + m)} (h : Taut C) : Taut (collapseClause m u C) := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨collapseVar m u x, mem_image_of_mem (collapseLit m u) h1, mem_image_of_mem (collapseLit m u) h2⟩

theorem mem_img {u : Fin n} {Γ : CNF (n + m)} {X : Clause (n + m)} :
    X ∈ img m u Γ ↔ (∃ D ∈ Γ, collapseClause m u D = X) ∧ ¬ Taut X := by
  simp [img]

theorem img_cases {u : Fin n} {Γ : CNF (n + m)} (D : Clause (n + m)) (hD : D ∈ Γ) :
    Taut (collapseClause m u D) ∨ collapseClause m u D ∈ img m u Γ := by
  by_cases h : Taut (collapseClause m u D)
  · exact Or.inl h
  · exact Or.inr (mem_img.mpr ⟨⟨D, hD, rfl⟩, h⟩)

theorem sL_padL (hm : 0 < m) (u : Fin n) (l : Lit n) : collapseLit m u (padLit m u l) = liftLit m l := by
  by_cases e : l = (u, false)
  · subst e; rw [padL_u, sL_hi (top_ge hm u)]; rfl
  · rw [padL_of_ne e, sL_lo (by rw [eL_val]; exact l.1.isLt)]

theorem sC_padC (hm : 0 < m) (u : Fin n) (C : Clause n) : collapseClause m u (padClause m u C) = liftClause m C := by
  unfold collapseClause padClause liftClause
  rw [image_image]
  exact image_congr fun l _ => sL_padL hm u l

theorem mem_path_neg {N : ℕ} :
    ∀ {a : Fin N} {bs : List (Fin N)} {Y : Clause N}, Y ∈ implicationChain a bs →
      ∃ c, (c = a ∨ c ∈ bs) ∧ (c, false) ∈ Y
  | a, [], Y, h => by simp [implicationChain] at h
  | a, b :: bs, Y, h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨a, Or.inl rfl, by simp⟩
    · obtain ⟨c, hc, h'⟩ := mem_path_neg h
      refine ⟨c, Or.inr ?_, h'⟩
      rcases hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hc

theorem taut_sC_path (u : Fin n) {Y : Clause (n + m)} (hY : Y ∈ implicationChain (liftVar m u) (chainNames n m)) :
    Taut (collapseClause m u Y) := by
  obtain ⟨b, hb, h1⟩ := mem_path_pos hY
  obtain ⟨c, hc, h2⟩ := mem_path_neg hY
  refine ⟨liftVar m u, ?_, ?_⟩
  · have := mem_image_of_mem (collapseLit m u) h1
    rwa [sL_hi (le_of_mem_ws hb)] at this
  · have := mem_image_of_mem (collapseLit m u) h2
    rcases hc with rfl | hc
    · rwa [sL_lo (by rw [cu_val]; exact u.isLt)] at this
    · rwa [sL_hi (le_of_mem_ws hc)] at this

theorem img_pad (hm : 0 < m) {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (u : Fin n) :
    img m u (pad F u m) = F.image (liftClause m) := by
  ext X
  rw [mem_img]
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, hnt⟩
    rcases mem_union.mp hD with hD | hD
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
      rw [sC_padC hm]; exact mem_image_of_mem _ hC
    · exact absurd (taut_sC_path u hD) hnt
  · intro hX
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
    exact ⟨⟨padClause m u C, mem_union_left _ (mem_image_of_mem _ hC), sC_padC hm u C⟩,
      Hosting.embed_not_taut (Nat.le_add_right n m) hF _ hX⟩

/-- The transfer of one collapsible line. -/
theorem step_img {u : Fin n} {Γ : CNF (n + m)} {C : Clause (n + m)} (hC : ¬ Taut (collapseClause m u C))
    (hs : Collapsible m u Γ C) : Step .RAT (img m u Γ) (collapseClause m u C) := by
  have hmap : ∀ {X : Clause (n + m)}, RUP Γ X → RUP (img m u Γ) (collapseClause m u X) :=
    fun h => rup_mapLit (collapseLit m u) (sL_neg u) img_cases h
  rcases hs with h | ⟨p, hrat, hAB⟩
  · exact .inl (hmap h)
  have hpC : collapseLit m u p ∈ collapseClause m u C := mem_image_of_mem _ hrat.1
  rcases hAB with ⟨D, hD, hpD, hall⟩ | hB
  · left
    have hsub : collapseClause m u (C ∪ D.erase p.neg) ⊆ collapseClause m u C := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hy with hy | hy
      · exact mem_image_of_mem _ hy
      · rw [hall y hy]; exact hpC
    rcases hrat.2 D hD hpD with ht | hr
    · exfalso
      refine hC (SpareElimination.taut_mono ?_ (taut_sC (m := m) (u := u) ht))
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hy with hy | hy
      · exact mem_image_of_mem _ (mem_erase.mp hy).2
      · rw [hall y hy]; exact hpC
    · exact SpareElimination.rup_superset (hmap hr) hsub
  · right
    refine ⟨collapseLit m u p, hpC, fun D' hD' hpD' => ?_⟩
    obtain ⟨⟨D, hD, rfl⟩, hnt⟩ := mem_img.mp hD'
    rw [← sL_neg] at hpD' ⊢
    obtain ⟨hpD, hinj⟩ := hB D hD hnt hpD'
    have key : collapseClause m u (D.erase p.neg) = (collapseClause m u D).erase (collapseLit m u p.neg) := by
      ext x
      simp only [collapseClause, mem_image, mem_erase]
      constructor
      · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
        exact ⟨hinj y hy hne, y, hy, rfl⟩
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun e => hne (by rw [e]), hy⟩, rfl⟩
    have hnp : collapseLit m u p.neg ∉ collapseClause m u C := fun h => hC (by
      rw [sL_neg] at h
      exact SpareElimination.taut_iff.mpr ⟨_, hpC, h⟩)
    rcases hrat.2 D hD hpD with ht | hr
    · left
      have h1 : Taut (collapseClause m u C ∪ (collapseClause m u D).erase (collapseLit m u p.neg)) := by
        refine SpareElimination.taut_mono ?_ (taut_sC (m := m) (u := u) ht)
        rw [collapseClause, image_union, ← collapseClause, ← collapseClause, key]
        exact union_subset_union (image_subset_image (erase_subset _ _)) subset_rfl
      have h2 := SpareElimination.taut_erase (q := collapseLit m u p) h1 (by
        rw [← sL_neg]
        intro h
        rcases mem_union.mp h with h | h
        · exact hnp h
        · exact (mem_erase.mp h).1 rfl)
      refine SpareElimination.taut_mono ?_ h2
      intro x hx
      obtain ⟨hne, hx⟩ := mem_erase.mp hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ (mem_erase.mpr ⟨hne, hx⟩)
      · exact mem_union_right _ hx
    · right
      have := hmap hr
      rwa [collapseClause, image_union, ← collapseClause, ← collapseClause, key] at this

theorem img_insert (u : Fin n) (Γ : CNF (n + m)) (C : Clause (n + m)) :
    img m u (insert C Γ) = if Taut (collapseClause m u C) then img m u Γ else insert (collapseClause m u C) (img m u Γ) := by
  unfold img
  rw [image_insert, filter_insert]
  by_cases h : Taut (collapseClause m u C) <;> simp [h]

theorem img_erase (u : Fin n) {Γ : CNF (n + m)} {C : Clause (n + m)} (hC : C ∈ Γ) :
    img m u (Γ.erase C) = img m u Γ ∨
      (collapseClause m u C ∈ img m u Γ ∧ img m u (Γ.erase C) = (img m u Γ).erase (collapseClause m u C)) := by
  by_cases h : Taut (collapseClause m u C) ∨ ∃ D ∈ Γ, D ≠ C ∧ collapseClause m u D = collapseClause m u C
  · left
    ext X
    rw [mem_img, mem_img]
    constructor
    · rintro ⟨⟨D, hD, rfl⟩, hnt⟩; exact ⟨⟨D, (mem_erase.mp hD).2, rfl⟩, hnt⟩
    · rintro ⟨⟨D, hD, rfl⟩, hnt⟩
      by_cases e : D = C
      · subst e
        rcases h with h | ⟨D', hD', hne, e'⟩
        · exact absurd h hnt
        · exact ⟨⟨D', mem_erase.mpr ⟨hne, hD'⟩, e'⟩, hnt⟩
      · exact ⟨⟨D, mem_erase.mpr ⟨e, hD⟩, rfl⟩, hnt⟩
  · right
    push Not at h
    obtain ⟨hnt, h⟩ := h
    refine ⟨mem_img.mpr ⟨⟨C, hC, rfl⟩, hnt⟩, ?_⟩
    ext X
    rw [mem_erase, mem_img, mem_img]
    constructor
    · rintro ⟨⟨D, hD, rfl⟩, hnt'⟩
      obtain ⟨hne, hD⟩ := mem_erase.mp hD
      exact ⟨fun e => h D hD hne e, ⟨D, hD, rfl⟩, hnt'⟩
    · rintro ⟨hne, ⟨D, hD, rfl⟩, hnt'⟩
      refine ⟨⟨D, mem_erase.mpr ⟨fun e => hne (by rw [e]), hD⟩, rfl⟩, hnt'⟩

theorem sC_lo (u : Fin n) (C : Clause (n + m)) : ∀ l ∈ collapseClause m u C, l.1.val < n := by
  intro l hl
  obtain ⟨y, -, rfl⟩ := mem_image.mp hl
  unfold collapseLit collapseVar
  split_ifs with h
  · rw [cu_val]; exact u.isLt
  · dsimp only; omega

/-- **The collapse simulation.** -/
theorem collapse_run (u : Fin n) : ∀ (E : List (DStep (n + m))) (Γ : CNF (n + m)),
    CollapsibleRefutes m u Γ E → ∃ (E' : List (DStep (n + m))) (Γ'' : CNF (n + m)),
      SpareElimination.Run (Step .RAT) (fun x : Fin (n + m) => x.val < n) (img m u Γ) E' Γ'' ∧
      (∅ : Clause (n + m)) ∈ Γ'' ∧ E'.length ≤ E.length
  | [], Γ, h => ⟨[], _, rfl, mem_img.mpr ⟨⟨∅, h, by simp [collapseClause]⟩, fun ⟨_, h1, _⟩ => by simp at h1⟩,
      le_rfl⟩
  | .add C :: E, Γ, ⟨_, hs, h⟩ => by
    obtain ⟨E', Γ'', hr, he, hl⟩ := collapse_run u E _ h
    rw [img_insert] at hr
    by_cases ht : Taut (collapseClause m u C)
    · rw [if_pos ht] at hr
      exact ⟨E', Γ'', hr, he, by simp; omega⟩
    · rw [if_neg ht] at hr
      exact ⟨.add (collapseClause m u C) :: E', Γ'', ⟨ht, sC_lo u C, step_img ht hs, hr⟩, he,
        by simp; omega⟩
  | .del C :: E, Γ, ⟨hC, h⟩ => by
    obtain ⟨E', Γ'', hr, he, hl⟩ := collapse_run u E _ h
    rcases img_erase u hC with e | ⟨hmem, e⟩
    · rw [e] at hr
      exact ⟨E', Γ'', hr, he, by simp; omega⟩
    · rw [e] at hr
      exact ⟨.del (collapseClause m u C) :: E', Γ'', ⟨hmem, hr⟩, he, by simp; omega⟩

open SpareElimination in
/-- **Proposition 18.** A refutation of `Pad_m(F, u)` all of whose lines are collapsible
(`CollapsibleRefutes`) gives a DRAT⁻ refutation of `F` with at most as many steps. -/
theorem collapse (hm : 0 < m) {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    (u : Fin n) {D : List (DStep (n + m))} (hD : CollapsibleRefutes m u (pad F u m) D) :
    ∃ D' : List (DStep n), DRefutes .RAT F D' ∧ D'.length ≤ D.length := by
  obtain ⟨E', Γ'', hr, he, hl⟩ := collapse_run u D _ hD
  rw [img_pad hm hF, ← embed_eq, embed_eq_mapF] at hr
  obtain ⟨E, Γ', e, hE, hEl⟩ := run_unmap (Fin.castLE_injective (Nat.le_add_right n m))
    (V := Occurs (full n)) (fun y hy => ⟨⟨y.val, hy⟩, Fin.ext rfl, Hosting.occurs_full _ _⟩)
    E' F Γ'' hr
  have he' : (∅ : Clause n) ∈ Γ' := by rw [e] at he; exact empty_mem_mapF.mp he
  refine ⟨E, dRefutes_of_full hocc ((dRefutesFrom_iff .RAT _ E _).mpr
    ((dRefutationOf_iff E _).mpr ⟨Γ', hE, he'⟩)), by omega⟩

/-- A refutation all of whose lines are collapsible is a DRAT refutation. -/
theorem safe_sound (u : Fin n) : ∀ (E : List (DStep (n + m))) (Γ : CNF (n + m)),
    CollapsibleRefutes m u Γ E → DRefutesFrom .RAT (full (n + m)) Γ E
  | [], _, h => h
  | .add C :: E, Γ, ⟨h1, h2, h3⟩ => ⟨h1, fun l _ => Hosting.occurs_full _ l.1, by
      rcases h2 with h | ⟨p, hp, -⟩
      · exact .inl h
      · exact .inr ⟨p, hp⟩, safe_sound u E _ h3⟩
  | .del C :: E, Γ, ⟨h1, h2⟩ => ⟨h1, safe_sound u E _ h2⟩

/-! ### A chain that is never touched -/

/-- The clause of a step. -/
def stepClause {k : ℕ} : DStep k → Clause k
  | .add C => C
  | .del C => C

/-- The frozen part of the padded formula. -/
def frozen (F : CNF n) (u : Fin n) (m : ℕ) : CNF (n + m) :=
  (negF F u).image (padClause m u) ∪ implicationChain (liftVar m u) (chainNames n m)

theorem not_wfree_frozen (hm : 0 < m) {F : CNF n} {u : Fin n} {X : Clause (n + m)}
    (hX : X ∈ frozen F u m) : ¬ Wfree X := by
  intro hw
  rcases mem_union.mp hX with hX | hX
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
    have := hw _ (top_false_mem (m := m) (mem_filter.mp hC).2)
    have := top_ge hm u
    dsimp only at *; omega
  · obtain ⟨b, hb, h⟩ := mem_path_pos hX
    have := hw _ h; have := le_of_mem_ws hb; dsimp only at *; omega

theorem frozen_safe (hm : 0 < m) {F : CNF n} (u : Fin n) {O : CNF (n + m)} :
    ∀ (E : List (DStep (n + m))) (R : CNF (n + m)), (∀ X ∈ R, Wfree X) →
      (∀ s ∈ E, Wfree (stepClause s)) → DRefutesFrom .RAT O (R ∪ frozen F u m) E →
      CollapsibleRefutes m u (R ∪ frozen F u m) E
  | [], _, _, _, h => h
  | .add C :: E, R, hR, hE, ⟨h1, _, h3, h4⟩ => by
    have hC : Wfree C := hE _ List.mem_cons_self
    refine ⟨h1, ?_, ?_⟩
    · rcases h3 with h | ⟨p, hp⟩
      · exact .inl h
      refine .inr ⟨p, hp, ?_⟩
      have hplo : p.1.val < n := hC p hp.1
      have hspn : collapseLit m u p.neg = p.neg := sL_lo hplo
      by_cases hpu : p = (liftVar m u, true)
      · left
        obtain ⟨w, rest, ew⟩ := List.exists_cons_of_ne_nil (ws_ne_nil (n := n) hm)
        have hw : w ∈ chainNames n m := by rw [ew]; exact List.mem_cons_self
        refine ⟨{(liftVar m u, false), (w, true)}, mem_union_right _
          (mem_union_right _ (by rw [ew]; exact mem_insert_self _ _)), by rw [hpu]; simp [Lit.neg],
          fun l hl => ?_⟩
        rw [hpu] at hl ⊢
        simp only [Lit.neg, Bool.not_true, mem_erase, mem_insert, mem_singleton] at hl
        rcases hl with ⟨hne, rfl | rfl⟩
        · exact absurd rfl hne
        · rw [sL_hi (le_of_mem_ws hw), sL_lo (by rw [cu_val]; exact u.isLt)]
      · right
        intro D hD hnt hpD
        rw [hspn] at hpD ⊢
        rcases mem_union.mp hD with hD | hD
        · rw [sC_wfree (hR D hD)] at hpD
          refine ⟨hpD, fun l hl hne => ?_⟩
          rw [sL_lo (hR D hD l hl)]; exact hne
        rcases mem_union.mp hD with hD | hD
        · obtain ⟨C₁, -, rfl⟩ := mem_image.mp hD
          rw [sC_padC hm] at hpD
          obtain ⟨l₀, hl₀, e₀⟩ := mem_image.mp hpD
          have hl₀u : l₀ ≠ (u, false) := by
            rintro rfl
            apply hpu
            rw [← SpareElimination.neg_neg p, ← e₀]; rfl
          refine ⟨mem_image.mpr ⟨l₀, hl₀, by rw [padL_of_ne hl₀u]; exact e₀⟩, fun l hl hne e => ?_⟩
          obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hl
          rw [sL_padL hm, ← e₀] at e
          have := eL_injective e
          subst this
          exact hne (by rw [padL_of_ne hl₀u]; exact e₀)
        · exact absurd (taut_sC_path u hD) hnt
    · have e : insert C (R ∪ frozen F u m) = insert C R ∪ frozen F u m := by
        rw [insert_union]
      rw [e]
      rw [e] at h4
      refine frozen_safe hm u E (insert C R) (fun X hX => ?_)
        (fun s hs => hE s (List.mem_cons_of_mem _ hs)) h4
      rcases mem_insert.mp hX with rfl | hX
      · exact hC
      · exact hR X hX
  | .del C :: E, R, hR, hE, ⟨h1, h2⟩ => by
    have hC : Wfree C := hE _ List.mem_cons_self
    have hCR : C ∈ R := by
      rcases mem_union.mp h1 with h | h
      · exact h
      · exact absurd hC (not_wfree_frozen hm h)
    have e : (R ∪ frozen F u m).erase C = R.erase C ∪ frozen F u m := by
      rw [erase_union_distrib, erase_eq_of_notMem (fun h => not_wfree_frozen hm h hC)]
    refine ⟨h1, ?_⟩
    rw [e] at h2 ⊢
    exact frozen_safe hm u E (R.erase C) (fun X hX => hR X (mem_erase.mp hX).2)
      (fun s hs => hE s (List.mem_cons_of_mem _ hs)) h2

theorem pad_eq_frozen (F : CNF n) (u : Fin n) :
    pad F u m = (F.filter fun C => (u, false) ∉ C).image (liftClause m) ∪ frozen F u m := by
  ext X
  simp only [pad, frozen, negF, mem_union, mem_image, mem_filter]
  constructor
  · rintro (⟨C, hC, rfl⟩ | h)
    · by_cases hn : (u, false) ∈ C
      · exact Or.inr (Or.inl ⟨C, ⟨hC, hn⟩, rfl⟩)
      · exact Or.inl ⟨C, ⟨hC, hn⟩, (padC_of_not hn).symm⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨C, ⟨hC, hn⟩, rfl⟩ | ⟨C, ⟨hC, -⟩, rfl⟩ | h)
    · exact Or.inl ⟨C, hC, padC_of_not hn⟩
    · exact Or.inl ⟨C, hC, rfl⟩
    · exact Or.inr h

/-- **Frozen chain.** If no step of a DRAT⁻ refutation of `Pad_m(F, u)` mentions a chain name,
then `F` has a DRAT⁻ refutation of at most the same size. No transparency condition is needed:
RAT steps with pivot `u` are rescued by the chain clause `ū ∨ w₁`. -/
theorem unpad_frozen (hm : 0 < m) {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C)
    (hocc : ∀ x, Occurs F x) (u : Fin n) {D : List (DStep (n + m))}
    (hD : DRefutes .RAT (pad F u m) D) (hfz : ∀ s ∈ D, Wfree (stepClause s)) :
    ∃ D' : List (DStep n), DRefutes .RAT F D' ∧ D'.length ≤ D.length := by
  refine collapse hm hF hocc u ?_
  have h := hD
  unfold DRefutes at h
  rw [pad_eq_frozen] at h ⊢
  refine frozen_safe hm u D _ (fun X hX l hl => ?_) hfz h
  obtain ⟨C, -, rfl⟩ := mem_image.mp hX
  exact lt_of_mem_embC hl

end Collapse

end Redundancy.Unpadding

namespace Redundancy

/-- `Unpadding.collapse`. -/
theorem Bridge.collapsePadding : CollapsePadding := fun _ _ _ u hm hF hocc _ hD =>
  Unpadding.collapse hm hF hocc u hD

/-- `Unpadding.unpad_frozen`. -/
theorem Bridge.unpadFrozen : UnpadFrozen := fun _ _ _ u hm hF hocc D hD hfz =>
  Unpadding.unpad_frozen hm hF hocc u hD fun s hs => by
    cases s with
    | add C => exact hfz C (Or.inl hs)
    | del C => exact hfz C (Or.inr hs)

end Redundancy
