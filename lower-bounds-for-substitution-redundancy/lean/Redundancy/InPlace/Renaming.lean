import Redundancy.InPlace.UnitPropagation

/-!
# Renaming variables

Renaming the variables of a formula injectively preserves RUP and the redundancy rules in both
directions. Used for Theorem 7 and Corollary 8.
-/

namespace Redundancy.SpareElimination

open Clausal Systems Finset

variable {a b : ℕ}

/-- A literal renamed. -/
def mapL (f : Fin a → Fin b) (l : Lit a) : Lit b := (f l.1, l.2)
/-- A clause renamed. -/
def mapC (f : Fin a → Fin b) (C : Clause a) : Clause b := C.image (mapL f)
/-- A clause set renamed. -/
def mapF (f : Fin a → Fin b) (Γ : CNF a) : CNF b := Γ.image (mapC f)
/-- A step renamed. -/
def mapS (f : Fin a → Fin b) : DStep a → DStep b
  | .add C => .add (mapC f C)
  | .del C => .del (mapC f C)

theorem embed_eq_mapF {n N : ℕ} (h : n ≤ N) (F : CNF n) : embed h F = mapF (Fin.castLE h) F :=
  rfl

variable {f : Fin a → Fin b}

theorem mapL_injective (hf : Function.Injective f) : Function.Injective (mapL f) := by
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  simp only [mapL, Prod.mk.injEq] at h
  rw [hf h.1, h.2]

theorem mapC_injective (hf : Function.Injective f) : Function.Injective (mapC f) :=
  image_injective (mapL_injective hf)

theorem mapL_neg (l : Lit a) : mapL f l.neg = (mapL f l).neg := rfl

theorem mem_mapC (hf : Function.Injective f) {C : Clause a} {l : Lit a} :
    mapL f l ∈ mapC f C ↔ l ∈ C := (mapL_injective hf).mem_finset_image

theorem mem_mapF (hf : Function.Injective f) {Γ : CNF a} {C : Clause a} :
    mapC f C ∈ mapF f Γ ↔ C ∈ Γ := (mapC_injective hf).mem_finset_image

theorem taut_map (hf : Function.Injective f) {C : Clause a} :
    Taut (mapC f C) ↔ Taut C := by
  rw [taut_iff, taut_iff]
  constructor
  · rintro ⟨m, h1, h2⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h1
    rw [← mapL_neg] at h2
    exact ⟨l, hl, (mem_mapC hf).mp h2⟩
  · rintro ⟨l, h1, h2⟩
    exact ⟨mapL f l, (mem_mapC hf).mpr h1, (mem_mapC hf).mpr h2⟩

theorem model_map (hf : Function.Injective f) {Γ : CNF a} {m : Finset (Lit a)}
    (hm : Model Γ m) : Model (mapF f Γ) (m.image (mapL f)) := by
  have hmem : ∀ l : Lit a, mapL f l ∈ m.image (mapL f) ↔ l ∈ m :=
    fun l => (mapL_injective hf).mem_finset_image
  refine ⟨?_, ?_⟩
  · intro l hl hn
    obtain ⟨l₀, h0, rfl⟩ := mem_image.mp hl
    rw [← mapL_neg, hmem] at hn
    exact hm.1 l₀ h0 hn
  · intro C hC
    obtain ⟨C₀, h0, rfl⟩ := mem_image.mp hC
    rcases hm.2 C₀ h0 with ⟨l, hl, hlm⟩ | ⟨l₁, h1, l₂, h2, hne, hn1, hn2⟩
    · exact Or.inl ⟨mapL f l, (mem_mapC hf).mpr hl, (hmem l).mpr hlm⟩
    · refine Or.inr ⟨mapL f l₁, (mem_mapC hf).mpr h1, mapL f l₂, (mem_mapC hf).mpr h2,
        fun e => hne (mapL_injective hf e), ?_, ?_⟩
      · rw [← mapL_neg, hmem]
        exact hn1
      · rw [← mapL_neg, hmem]
        exact hn2

theorem model_unmap (hf : Function.Injective f) {Γ : CNF a} {m : Finset (Lit b)}
    (hm : Model (mapF f Γ) m) : Model Γ (univ.filter fun l => mapL f l ∈ m) := by
  have hmem : ∀ l : Lit a, l ∈ (univ.filter fun l => mapL f l ∈ m) ↔ mapL f l ∈ m :=
    fun l => by simp
  refine ⟨?_, ?_⟩
  · intro l hl hn
    rw [hmem] at hl hn
    exact hm.1 _ hl hn
  · intro C hC
    rcases hm.2 _ ((mem_mapF hf).mpr hC) with ⟨l, hl, hlm⟩ | ⟨l₁, h1, l₂, h2, hne, hn1, hn2⟩
    · obtain ⟨l₀, h0, rfl⟩ := mem_image.mp hl
      exact Or.inl ⟨l₀, h0, (hmem l₀).mpr hlm⟩
    · obtain ⟨k₁, g1, rfl⟩ := mem_image.mp h1
      obtain ⟨k₂, g2, rfl⟩ := mem_image.mp h2
      refine Or.inr ⟨k₁, g1, k₂, g2, fun e => hne (e ▸ rfl), ?_, ?_⟩
      · rw [hmem]
        exact hn1
      · rw [hmem]
        exact hn2

/-- **RUP is invariant under renaming.** -/
theorem rup_map (hf : Function.Injective f) {Γ : CNF a} {C : Clause a} :
    RUP (mapF f Γ) (mapC f C) ↔ RUP Γ C := by
  rw [rup_iff, rup_iff]
  constructor
  · intro h m hm
    obtain ⟨l, hl, hn⟩ := h _ (model_map hf hm)
    obtain ⟨l₀, h0, rfl⟩ := mem_image.mp hl
    refine ⟨l₀, h0, fun h' => hn ?_⟩
    rw [← mapL_neg]
    exact mem_image_of_mem _ h'
  · intro h m hm
    obtain ⟨l, hl, hn⟩ := h _ (model_unmap hf hm)
    refine ⟨mapL f l, (mem_mapC hf).mpr hl, fun h' => hn ?_⟩
    rw [← mapL_neg] at h'
    exact mem_filter.mpr ⟨mem_univ _, h'⟩

theorem ratAt_map (hf : Function.Injective f) {Γ : CNF a} {C : Clause a} {p : Lit a} :
    RATon (mapF f Γ) (mapC f C) (mapL f p) ↔ RATon Γ C p := by
  have hL := mapL_injective hf
  have e1 : ∀ D : Clause a, (mapC f C).erase (mapL f p) ∪ (mapC f D).erase (mapL f p).neg =
      mapC f (C.erase p ∪ D.erase p.neg) := by
    intro D
    rw [← mapL_neg]
    simp only [mapC, image_union, image_erase hL]
  have e2 : ∀ D : Clause a, mapC f C ∪ (mapC f D).erase (mapL f p).neg =
      mapC f (C ∪ D.erase p.neg) := by
    intro D
    rw [← mapL_neg]
    simp only [mapC, image_union, image_erase hL]
  unfold RATon
  rw [mem_mapC hf]
  refine and_congr Iff.rfl ⟨fun h D hD hpD => ?_, fun h D' hD' hpD' => ?_⟩
  · have := h (mapC f D) ((mem_mapF hf).mpr hD) (by rw [← mapL_neg]; exact (mem_mapC hf).mpr hpD)
    rwa [e1, e2, taut_map hf, rup_map hf] at this
  · obtain ⟨D, hD, rfl⟩ := mem_image.mp hD'
    rw [← mapL_neg, mem_mapC hf] at hpD'
    rw [e1, e2, taut_map hf, rup_map hf]
    exact h D hD hpD'

/-- **A DRAT step is invariant under renaming.** -/
theorem inference_map (hf : Function.Injective f) {Γ : CNF a} {C : Clause a} :
    Step .RAT (mapF f Γ) (mapC f C) ↔ Step .RAT Γ C := by
  refine or_congr (rup_map hf) ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨p, -, rfl⟩ := mem_image.mp hq.1
    exact ⟨p, (ratAt_map hf).mp hq⟩
  · rintro ⟨p, hp⟩
    exact ⟨mapL f p, (ratAt_map hf).mpr hp⟩

theorem mapF_insert (C : Clause a) (Γ : CNF a) :
    mapF f (insert C Γ) = insert (mapC f C) (mapF f Γ) := image_insert _ _ _

theorem mapF_erase (hf : Function.Injective f) (C : Clause a) (Γ : CNF a) :
    mapF f (Γ.erase C) = (mapF f Γ).erase (mapC f C) := image_erase (mapC_injective hf) _ _

/-- **A run on the small cube is a run on the large cube.** -/
theorem run_map (hf : Function.Injective f) {V : Fin a → Prop} {V' : Fin b → Prop}
    (hV : ∀ x, V x → V' (f x)) : ∀ (E : List (DStep a)) (Γ Γ' : CNF a),
    Run (Step .RAT) V Γ E Γ' →
      Run (Step .RAT) V' (mapF f Γ) (E.map (mapS f)) (mapF f Γ') := by
  intro E
  induction E with
  | nil =>
    rintro Γ Γ' rfl
    exact rfl
  | cons s E ih =>
    intro Γ Γ' h
    cases s with
    | add C =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨fun ht => h1 ((taut_map hf).mp ht), fun l hl => ?_, (inference_map hf).mpr h3, ?_⟩
      · obtain ⟨l₀, h0, rfl⟩ := mem_image.mp hl
        exact hV _ (h2 l₀ h0)
      · rw [← mapF_insert]
        exact ih _ _ h4
    | del C =>
      obtain ⟨h1, h4⟩ := h
      refine ⟨(mem_mapF hf).mpr h1, ?_⟩
      rw [← mapF_erase hf]
      exact ih _ _ h4

/-- A clause on renamed variables is a renamed clause. -/
theorem exists_mapC_eq {V : Fin a → Prop} {V' : Fin b → Prop}
    (hV : ∀ y, V' y → ∃ x, f x = y ∧ V x) {C' : Clause b} (h : ∀ l ∈ C', V' l.1) :
    ∃ C : Clause a, mapC f C = C' ∧ ∀ l ∈ C, V l.1 := by
  classical
  refine ⟨univ.filter fun l => mapL f l ∈ C' ∧ V l.1, ?_, fun l hl => (mem_filter.mp hl).2.2⟩
  ext m
  constructor
  · intro hm
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hl).2.1
  · intro hm
    obtain ⟨x, hx, hVx⟩ := hV _ (h m hm)
    have e : mapL f (x, m.2) = m := Prod.ext hx rfl
    exact mem_image.mpr ⟨(x, m.2), mem_filter.mpr ⟨mem_univ _, by rw [e]; exact hm, hVx⟩, e⟩

/-- **The transport lemma.** A run on the large cube that starts from a renamed set and adds
only clauses on renamed variables is the renaming of a run on the small cube. -/
theorem run_unmap (hf : Function.Injective f) {V : Fin a → Prop} {V' : Fin b → Prop}
    (hV : ∀ y, V' y → ∃ x, f x = y ∧ V x) : ∀ (E' : List (DStep b)) (Γ : CNF a) (Γ'' : CNF b),
    Run (Step .RAT) V' (mapF f Γ) E' Γ'' →
      ∃ E Γ', Γ'' = mapF f Γ' ∧ Run (Step .RAT) V Γ E Γ' ∧ E.length = E'.length := by
  intro E'
  induction E' with
  | nil =>
    rintro Γ Γ'' rfl
    exact ⟨[], Γ, rfl, rfl, rfl⟩
  | cons s E' ih =>
    intro Γ Γ'' h
    cases s with
    | add C' =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨C, rfl, hC⟩ := exists_mapC_eq hV h2
      rw [← mapF_insert] at h4
      obtain ⟨E, Γ', e, hE, hl⟩ := ih _ _ h4
      exact ⟨.add C :: E, Γ', e, ⟨fun ht => h1 ((taut_map hf).mpr ht), hC,
        (inference_map hf).mp h3, hE⟩, by simp [hl]⟩
    | del C' =>
      obtain ⟨h1, h4⟩ := h
      obtain ⟨C, hC, rfl⟩ := mem_image.mp h1
      rw [← mapF_erase hf] at h4
      obtain ⟨E, Γ', e, hE, hl⟩ := ih _ _ h4
      exact ⟨.del C :: E, Γ', e, ⟨hC, hE⟩, by simp [hl]⟩

theorem occurs_mapF (hf : Function.Injective f) {F : CNF a} {x : Fin a} :
    Occurs (mapF f F) (f x) ↔ Occurs F x := by
  constructor
  · rintro ⟨C', hC', c, hc⟩
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hC'
    exact ⟨C, hC, c, (mem_mapC hf (l := (x, c))).mp hc⟩
  · rintro ⟨C, hC, c, hc⟩
    exact ⟨mapC f C, mem_image_of_mem _ hC, c, (mem_mapC hf (l := (x, c))).mpr hc⟩

theorem occurs_mapF_range {F : CNF a} {y : Fin b} (h : Occurs (mapF f F) y) :
    ∃ x, f x = y ∧ Occurs F x := by
  obtain ⟨C', hC', c, hc⟩ := h
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hC'
  obtain ⟨l, hl, e⟩ := mem_image.mp hc
  exact ⟨l.1, congrArg Prod.fst e, C, hC, l.2, hl⟩

theorem empty_mem_mapF {Γ : CNF a} : (∅ : Clause b) ∈ mapF f Γ ↔ (∅ : Clause a) ∈ Γ := by
  constructor
  · intro h
    obtain ⟨C, hC, e⟩ := mem_image.mp h
    rw [mapC, image_eq_empty] at e
    exact e ▸ hC
  · intro h
    exact mem_image.mpr ⟨∅, h, by simp [mapC]⟩

/-- **A DRAT⁻ refutation of `F` is one of the renamed formula.** -/
theorem dRefutation_map (hf : Function.Injective f) {F : CNF a} {E : List (DStep a)}
    (h : DRefutation .RAT F E) : DRefutation .RAT (mapF f F) (E.map (mapS f)) := by
  obtain ⟨Γ', hrun, he⟩ := (dRefutationOf_iff E F).mp h
  exact (dRefutationOf_iff _ _).mpr ⟨mapF f Γ',
    run_map hf (fun x hx => (occurs_mapF hf).mpr hx) E F Γ' hrun, empty_mem_mapF.mpr he⟩

/-- **A DRAT⁻ refutation of the renamed formula is the renaming of one of `F`.** -/
theorem dRefutation_unmap (hf : Function.Injective f) {F : CNF a} {E' : List (DStep b)}
    (h : DRefutation .RAT (mapF f F) E') :
    ∃ E, DRefutation .RAT F E ∧ E.length = E'.length := by
  obtain ⟨Γ'', hrun, he⟩ := (dRefutationOf_iff E' _).mp h
  obtain ⟨E, Γ', rfl, hE, hl⟩ := run_unmap hf (V := Occurs F) (fun y hy => occurs_mapF_range hy)
    E' F Γ'' hrun
  exact ⟨E, (dRefutationOf_iff E F).mpr ⟨Γ', hE, empty_mem_mapF.mp he⟩, hl⟩

/-! ### Reindexing a 3-XOR system to its occurring variables -/

/-- **Every 3-XOR system is a renaming of one in which every variable occurs.** -/
theorem xor_reindex {n m : ℕ} (X : Xor3 n m) :
    ∃ (n' : ℕ) (f : Fin n' → Fin n) (X' : Xor3 n' m), Function.Injective f ∧
      mapF f X'.cnf = X.cnf ∧ (∀ y, Occurs X'.cnf y) ∧
      ((∀ v : Fin n → Bool, ∃ u, ¬ X.Holds v u) → ∀ v' : Fin n' → Bool, ∃ u, ¬ X'.Holds v' u) := by
  classical
  set Vs : Finset (Fin n) := univ.image X.i ∪ univ.image X.j ∪ univ.image X.k with hVs
  have hi : ∀ u, X.i u ∈ Vs := fun u =>
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ u)))
  have hj : ∀ u, X.j u ∈ Vs := fun u =>
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ u)))
  have hk : ∀ u, X.k u ∈ Vs := fun u => mem_union_right _ (mem_image_of_mem _ (mem_univ u))
  let e : Vs ≃ Fin Vs.card := Vs.equivFin
  let f : Fin Vs.card → Fin n := fun y => (e.symm y).1
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hne : ∀ {x y : Fin n} (hx : x ∈ Vs) (hy : y ∈ Vs), x ≠ y → e ⟨x, hx⟩ ≠ e ⟨y, hy⟩ :=
    fun hx hy h h' => h (congrArg Subtype.val (e.injective h'))
  let X' : Xor3 Vs.card m := ⟨fun u => e ⟨X.i u, hi u⟩, fun u => e ⟨X.j u, hj u⟩,
    fun u => e ⟨X.k u, hk u⟩, fun u => hne _ _ (X.hij u), fun u => hne _ _ (X.hik u),
    fun u => hne _ _ (X.hjk u), X.rhs⟩
  have fi : ∀ u, f (X'.i u) = X.i u := fun u => by simp [f, X']
  have fj : ∀ u, f (X'.j u) = X.j u := fun u => by simp [f, X']
  have fk : ∀ u, f (X'.k u) = X.k u := fun u => by simp [f, X']
  have hrhs : X'.rhs = X.rhs := rfl
  refine ⟨Vs.card, f, X', hf, ?_, ?_, ?_⟩
  · unfold mapF Xor3.cnf
    rw [image_image]
    refine image_congr fun t _ => ?_
    simp only [Function.comp, mapC, mapL, image_insert, image_singleton, fi, fj, fk]
  · intro y
    have hy : f y ∈ Vs := (e.symm y).2
    have hcl : ∀ u : Fin m, ({(X'.i u, !(!X'.rhs u)), (X'.j u, !false), (X'.k u, !false)} :
        Clause Vs.card) ∈ X'.cnf := by
      intro u
      refine mem_image.mpr ⟨(u, !X'.rhs u, false, false), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      cases X'.rhs u <;> simp
    rcases mem_union.mp hy with hy | hy
    · rcases mem_union.mp hy with hy | hy
      · obtain ⟨u, -, hu⟩ := mem_image.mp hy
        have : y = X'.i u := hf (by rw [fi, hu])
        exact ⟨_, hcl u, _, by rw [this]; exact mem_insert_self _ _⟩
      · obtain ⟨u, -, hu⟩ := mem_image.mp hy
        have : y = X'.j u := hf (by rw [fj, hu])
        exact ⟨_, hcl u, _, by
          rw [this]; exact mem_insert_of_mem (mem_insert_self _ _)⟩
    · obtain ⟨u, -, hu⟩ := mem_image.mp hy
      have : y = X'.k u := hf (by rw [fk, hu])
      exact ⟨_, hcl u, _, by
        rw [this]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  · intro hu v'
    obtain ⟨u, hu⟩ := hu fun x => if h : x ∈ Vs then v' (e ⟨x, h⟩) else false
    refine ⟨u, fun h => hu ?_⟩
    unfold Xor3.Holds at h ⊢
    simp only [dif_pos (hi u), dif_pos (hj u), dif_pos (hk u)]
    exact h

end Redundancy.SpareElimination
