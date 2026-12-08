import Redundancy.Cnf.MapBound.LightMapsClauses

/-!
# Maps that are not injective

The light and heavy parts of a signed map, the structure of a clause mapped onto a clause (renamed,
injective on its support, sign-matched) and the fold bound: the preimages of one image clause are
few. Used for the map bound of Theorem 2.
-/

/-! ## Folds: the heavy half of the hypergraph statement

Let `σ` be a signed map. Its **vertex map** `vmap σ` sends `x` to the
variable `σ x` reads (to `x` itself if `σ x` is a constant), and `vfib σ y` is the fibre of `y`.
For `n = N * 3` this is `RandomXor.fibre (vmap σ) y` (`vfib_eq_fibre`), the fibre of used
by the light count `Redundancy.Cnf.MapBound.MapBound`.

* **The split** (`HeavyAt σ g x`: `x` is moved, renamed to `y`, and `|vfib σ y| > g`). The
  **light part** `lightPart σ g` resets the heavy variables to the identity. It moves a subset
  of the variables (`nrMovedSet_lightPart_subset`), all its fibres have at most `g + 1`
  variables (`card_vfib_lightPart_le`), and every mapped clause of `σ` without a heavy
  variable is a mapped clause of the light part (`mapCl_subset_light_union_heavy`). The rest
  is `heavyMapCl F σ g`.
* **Combination** (`mapBound_of_inj_fold`). If maps with fibres `≤ g + 1` moving at least `T₀`
  variables have `μd |mapCl| ≤ a₁ |M|` (the light count of the sibling, injective is `g = 0`),
  if `μd |heavyMapCl F σ g| ≤ a₂ |M|` for `|M| ≥ T`, and `μd Δ T₀ ≤ a₃ T` (degree `≤ Δ`), then
  `MapBound F (a₁ + a₂ + a₃) μd T`. Maps whose light part is small pay `Δ` per light moved
  variable, which the third term absorbs. -/

namespace Redundancy

namespace Cnf

namespace Fold

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### The vertex map and its fibres -/

/-- **The vertex map** of a signed map: the variable read at `x` (`x` itself for a constant). -/
def vmap (σ : LitSubst n) (x : Fin n) : Fin n :=
  match σ x with
  | .inl _ => x
  | .inr p => p.1

theorem vmap_of_inr {σ : LitSubst n} {x y : Fin n} {f : Bool} (h : σ x = .inr (y, f)) :
    vmap σ x = y := by
  simp [vmap, h]

theorem vmap_of_inl {σ : LitSubst n} {x : Fin n} {c : Bool} (h : σ x = .inl c) :
    vmap σ x = x := by
  simp [vmap, h]

theorem vmap_of_not_moved {σ : LitSubst n} {x : Fin n} (h : x ∉ nrMovedSet σ) :
    vmap σ x = x := by
  have hσ : σ x = .inr (x, false) := by
    by_contra h'
    exact h (mem_nrMovedSet.mpr h')
  exact vmap_of_inr hσ

/-- The fibre of `y` under the vertex map. -/
def vfib (σ : LitSubst n) (y : Fin n) : Finset (Fin n) := univ.filter fun x => vmap σ x = y

theorem mem_vfib {σ : LitSubst n} {x y : Fin n} : x ∈ vfib σ y ↔ vmap σ x = y := by
  simp [vfib]

/-- For `n = N * 3` the vertex map is the sibling's `MapBound.vmap`. -/
theorem vmap_eq_hyperAsym {N : ℕ} (σ : LitSubst (N * 3)) : vmap σ = MapBound.vmap σ := by
  funext x
  unfold vmap MapBound.vmap
  cases σ x <;> rfl

/-- For `n = N * 3` the fibre is the fibre of of the sibling's vertex map. -/
theorem vfib_eq_fibre {N : ℕ} (σ : LitSubst (N * 3)) (y : Fin (N * 3)) :
    vfib σ y = RandomXor.fibre (MapBound.vmap σ) y := by
  rw [← vmap_eq_hyperAsym]
  ext x
  simp [vfib, RandomXor.fibre]

/-! ### The structure of a mapped clause -/

/-- The renaming of a literal setting: `(x, b) ↦ (y, b xor f)` when `σ x = (y, f)`. -/
def litMap (σ : LitSubst n) (ib : Fin n × Bool) : Fin n × Bool :=
  match σ ib.1 with
  | .inl _ => ib
  | .inr p => (p.1, ib.2 ^^ p.2)

/-- `σ` renames `x` (gives it a literal, not a constant). -/
abbrev Renames (σ : LitSubst n) (x : Fin n) : Prop := (σ x).isRight = true

theorem renames_iff {σ : LitSubst n} {x : Fin n} : Renames σ x ↔ ∃ p, σ x = .inr p :=
  Sum.isRight_iff

theorem pull_subset_image (σ : LitSubst n) (s : Finset (Fin n × Bool)) :
    σ.pull s ⊆ (s.filter fun ib : Fin n × Bool => Renames σ ib.1).image (litMap σ) := by
  classical
  intro jb hjb
  obtain ⟨ib, hib, hmem⟩ := mem_biUnion.mp hjb
  cases hσ : σ ib.1 with
  | inl c => simp [hσ, LitSubst.litPull] at hmem
  | inr p =>
    rw [hσ] at hmem
    simp only [LitSubst.litPull, mem_singleton] at hmem
    subst hmem
    exact mem_image.mpr ⟨ib, mem_filter.mpr ⟨hib, renames_iff.mpr ⟨p, hσ⟩⟩, by simp [litMap, hσ]⟩

/-- The image clause of a mapped clause. -/
theorem exists_img_of_mem_mapCl {F : Finset (Pattern n)} {σ : LitSubst n} {Q : Pattern n}
    (hQ : Q ∈ mapCl F σ) : ∃ Q' ∈ F, Q'.fixed ⊆ σ.pull Q.fixed :=
  (mem_mapCl.mp hQ).2.2.2.2

section Regular

variable {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
  {σ : LitSubst n} {Q Q' : Pattern n}
include h3

theorem card_pull_eq (hQ : Q ∈ F) (hQ' : Q' ∈ F) (hsub : Q'.fixed ⊆ σ.pull Q.fixed) :
    (Q.fixed.filter fun ib : Fin n × Bool => Renames σ ib.1) = Q.fixed ∧
      ((Q.fixed.filter fun ib : Fin n × Bool => Renames σ ib.1).image (litMap σ)).card = 3 ∧
      Q'.fixed = σ.pull Q.fixed := by
  classical
  have c3 : Q.fixed.card = 3 := fixed_card_eq (h3 Q hQ)
  have c3' : Q'.fixed.card = 3 := fixed_card_eq (h3 Q' hQ')
  have h1 := card_le_card hsub
  have h2 := card_le_card (pull_subset_image σ Q.fixed)
  have h4 := card_image_le (s := Q.fixed.filter fun ib : Fin n × Bool => Renames σ ib.1) (f :=
      litMap σ)
  have h5 := card_filter_le Q.fixed fun ib : Fin n × Bool => Renames σ ib.1
  refine ⟨eq_of_subset_of_card_le (filter_subset _ _) (by omega), by omega, ?_⟩
  exact eq_of_subset_of_card_le hsub (by omega)

/-- **Every variable of a mapped clause is renamed.** -/
theorem renamed_of_mem_mapCl (hQ : Q ∈ mapCl F σ) {x : Fin n} (hx : x ∈ Q.support) :
    Renames σ x := by
  classical
  obtain ⟨hQF, -, -, -, Q', hQ', hsub⟩ := mem_mapCl.mp hQ
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff Q x).mp hx
  have he := (card_pull_eq h3 hQF hQ' hsub).1
  have : (x, b) ∈ Q.fixed.filter fun ib : Fin n × Bool => Renames σ ib.1 := by rw [he]; exact hb
  exact (mem_filter.mp this).2

theorem renamed_of_mem_mapCl' (hQ : Q ∈ mapCl F σ) {x : Fin n} (hx : x ∈ Q.support) :
    ∃ p, σ x = .inr p :=
  renames_iff.mp (renamed_of_mem_mapCl h3 hQ hx)

/-- **The pull-back of a mapped clause is its image clause.** -/
theorem pull_eq_of_mem_mapCl (hQF : Q ∈ F) (hQ' : Q' ∈ F) (hsub : Q'.fixed ⊆ σ.pull Q.fixed) :
    Q'.fixed = σ.pull Q.fixed :=
  (card_pull_eq h3 hQF hQ' hsub).2.2

/-- **Sign match**: `(x, b) ∈ Q`, `σ x = (y, f)` give `(y, b xor f) ∈ Q'`. -/
theorem sign_of_mem_mapCl (hQF : Q ∈ F) (hQ' : Q' ∈ F) (hsub : Q'.fixed ⊆ σ.pull Q.fixed)
    {x y : Fin n} {b f : Bool} (hb : (x, b) ∈ Q.fixed) (hσ : σ x = .inr (y, f)) :
    (y, b ^^ f) ∈ Q'.fixed := by
  rw [pull_eq_of_mem_mapCl h3 hQF hQ' hsub]
  exact LitSubst.mem_pull hb hσ

end Regular

/-! ### The light/heavy split -/

/-- `x` is **heavy at `g`**: moved, renamed to `y`, and the fibre of `y` has more than `g`
variables. -/
def HeavyAt (σ : LitSubst n) (g : ℕ) (x : Fin n) : Prop :=
  ∃ y f, σ x = .inr (y, f) ∧ σ x ≠ .inr (x, false) ∧ g < (vfib σ y).card

open Classical in
/-- **The light part**: the heavy variables are reset to the identity. -/
noncomputable def lightPart (σ : LitSubst n) (g : ℕ) : LitSubst n := fun x =>
  if HeavyAt σ g x then .inr (x, false) else σ x

theorem lightPart_of_not_heavy {σ : LitSubst n} {g : ℕ} {x : Fin n} (h : ¬ HeavyAt σ g x) :
    lightPart σ g x = σ x := by
  classical
  simp [lightPart, h]

theorem lightPart_of_heavy {σ : LitSubst n} {g : ℕ} {x : Fin n} (h : HeavyAt σ g x) :
    lightPart σ g x = .inr (x, false) := by
  classical
  simp [lightPart, h]

open Classical in
/-- **The heavy mapped clauses**: mapped clauses reading a heavy variable. -/
noncomputable def heavyMapCl (F : Finset (Pattern n)) (σ : LitSubst n) (g : ℕ) :
    Finset (Pattern n) :=
  (mapCl F σ).filter fun Q => ∃ x ∈ Q.support, HeavyAt σ g x

theorem nrMovedSet_lightPart_subset (σ : LitSubst n) (g : ℕ) :
    nrMovedSet (lightPart σ g) ⊆ nrMovedSet σ := by
  intro x hx
  have hx' := mem_nrMovedSet.mp hx
  refine mem_nrMovedSet.mpr ?_
  by_cases h : HeavyAt σ g x
  · exact absurd (lightPart_of_heavy h) hx'
  · unfold NRMoved at hx' ⊢
    rwa [lightPart_of_not_heavy h] at hx'

/-- **The light part has fibres of at most `g + 1` variables.** -/
theorem card_vfib_lightPart_le (σ : LitSubst n) (g : ℕ) (y : Fin n) :
    (vfib (lightPart σ g) y).card ≤ g + 1 := by
  classical
  by_cases hg : (vfib σ y).card ≤ g
  · refine (card_le_card fun x hx => ?_).trans ((card_insert_le y (vfib σ y)).trans (by omega))
    have hx' := mem_vfib.mp hx
    by_cases h : HeavyAt σ g x
    · have : vmap (lightPart σ g) x = x := vmap_of_inr (lightPart_of_heavy h)
      rw [this] at hx'
      exact mem_insert.mpr (Or.inl hx')
    · have : vmap (lightPart σ g) x = vmap σ x := by
        simp only [vmap, lightPart_of_not_heavy h]
      rw [this] at hx'
      exact mem_insert_of_mem (mem_vfib.mpr hx')
  · push Not at hg
    refine (card_le_card (t := ({y} : Finset (Fin n))) fun x hx => ?_).trans
      (by rw [card_singleton]; omega)
    have hx' := mem_vfib.mp hx
    rw [mem_singleton]
    by_cases h : HeavyAt σ g x
    · have : vmap (lightPart σ g) x = x := vmap_of_inr (lightPart_of_heavy h)
      rw [this] at hx'
      exact hx'
    · have e : vmap (lightPart σ g) x = vmap σ x := by
        simp only [vmap, lightPart_of_not_heavy h]
      rw [e] at hx'
      by_contra hxy
      apply h
      cases hσ : σ x with
      | inl c => rw [vmap_of_inl hσ] at hx'; exact absurd hx' hxy
      | inr p =>
        obtain ⟨y', f⟩ := p
        rw [vmap_of_inr hσ] at hx'
        subst hx'
        refine ⟨y', f, hσ, ?_, hg⟩
        intro h'
        rw [hσ] at h'
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
        exact hxy h'.1.symm

theorem pull_congr {σ τ : LitSubst n} {Q : Pattern n} (h : ∀ x ∈ Q.support, τ x = σ x) :
    τ.pull Q.fixed = σ.pull Q.fixed := by
  unfold LitSubst.pull
  refine biUnion_congr rfl fun ib hib => ?_
  have : ib.1 ∈ Q.support := (Pattern.mem_support_iff Q ib.1).mpr ⟨ib.2, by simpa using hib⟩
  rw [h _ this]

/-- **The split**: every mapped clause is a mapped clause of the light part or a heavy mapped
clause. -/
theorem mapCl_subset_light_union_heavy (F : Finset (Pattern n)) (σ : LitSubst n) (g : ℕ) :
    mapCl F σ ⊆ mapCl F (lightPart σ g) ∪ heavyMapCl F σ g := by
  classical
  intro Q hQ
  by_cases hH : ∃ x ∈ Q.support, HeavyAt σ g x
  · exact mem_union_right _ (mem_filter.mpr ⟨hQ, hH⟩)
  · push Not at hH
    refine mem_union_left _ ?_
    have hagree : ∀ x ∈ Q.support, lightPart σ g x = σ x :=
      fun x hx => lightPart_of_not_heavy (hH x hx)
    obtain ⟨hQF, hd, hK, hC, hmap⟩ := mem_mapCl.mp hQ
    rw [← pull_congr hagree] at hC hmap
    refine mem_mapCl.mpr ⟨hQF, ?_, ?_, hC, hmap⟩
    · intro hdis
      apply hd
      refine disjoint_left.mpr fun x hxQ hxM => disjoint_left.mp hdis hxQ ?_
      refine mem_nrMovedSet.mpr ?_
      unfold NRMoved
      rw [hagree x hxQ]
      exact mem_nrMovedSet.mp hxM
    · rintro ⟨ib, hib, hk⟩
      apply hK
      have hs : ib.1 ∈ Q.support :=
        (Pattern.mem_support_iff Q ib.1).mpr ⟨ib.2, by simpa using hib⟩
      exact ⟨ib, hib, by rw [← hagree _ hs]; exact hk⟩

/-- Mapped clauses read a moved variable: at most `Δ` per moved variable. -/
theorem card_mapCl_le_deg {F : Finset (Pattern n)} {Δ : ℕ}
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ) (σ : LitSubst n) :
    (mapCl F σ).card ≤ Δ * (nrMovedSet σ).card := by
  classical
  have hsub : mapCl F σ ⊆ (nrMovedSet σ).biUnion fun x => F.filter fun Q => x ∈ Q.support := by
    intro Q hQ
    obtain ⟨hQF, hd, -⟩ := mem_mapCl.mp hQ
    obtain ⟨x, hxQ, hxM⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨x, hxM, mem_filter.mpr ⟨hQF, hxQ⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ x ∈ nrMovedSet σ, (F.filter fun Q => x ∈ Q.support).card
      ≤ ∑ _x ∈ nrMovedSet σ, Δ := sum_le_sum fun x _ => hdeg x
    _ = Δ * (nrMovedSet σ).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The combination lemma.** A light count (maps with fibres `≤ g + 1` moving at least `T₀`
variables) and a heavy count give `MapBound`, when `μd Δ T₀ ≤ a₃ T`. -/
theorem mapBound_of_inj_fold {F : Finset (Pattern n)} {Δ g μd a₁ a₂ a₃ T₀ T : ℕ}
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ)
    (hL : ∀ τ : LitSubst n, (∀ y, (vfib τ y).card ≤ g + 1) → T₀ ≤ (nrMovedSet τ).card →
      μd * (mapCl F τ).card ≤ a₁ * (nrMovedSet τ).card)
    (hH : ∀ σ : LitSubst n, T ≤ (nrMovedSet σ).card →
      μd * (heavyMapCl F σ g).card ≤ a₂ * (nrMovedSet σ).card)
    (hT : μd * Δ * T₀ ≤ a₃ * T) :
    MapBound F (a₁ + a₂ + a₃) μd T := by
  intro σ hσ
  set τ := lightPart σ g
  have hMτ := card_le_card (nrMovedSet_lightPart_subset σ g)
  have hsplit := (card_le_card (mapCl_subset_light_union_heavy F σ g)).trans
    (card_union_le _ _)
  have h2 := hH σ hσ
  have h1 : μd * (mapCl F τ).card ≤ a₁ * (nrMovedSet σ).card + a₃ * (nrMovedSet σ).card := by
    by_cases hT0 : T₀ ≤ (nrMovedSet τ).card
    · exact (hL τ (card_vfib_lightPart_le σ g) hT0).trans
        ((Nat.mul_le_mul_left a₁ hMτ).trans (Nat.le_add_right _ _))
    · push Not at hT0
      have hd := card_mapCl_le_deg hdeg τ
      have e1 : μd * (mapCl F τ).card ≤ μd * Δ * T₀ := by
        calc μd * (mapCl F τ).card ≤ μd * (Δ * (nrMovedSet τ).card) :=
              Nat.mul_le_mul_left _ hd
          _ ≤ μd * (Δ * T₀) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT0.le)
          _ = μd * Δ * T₀ := by ring
      have e2 := Nat.mul_le_mul_left a₃ hσ
      omega
  calc μd * (mapCl F σ).card ≤ μd * ((mapCl F τ).card + (heavyMapCl F σ g).card) :=
        Nat.mul_le_mul_left _ hsplit
    _ = μd * (mapCl F τ).card + μd * (heavyMapCl F σ g).card := by ring
    _ ≤ (a₁ + a₂ + a₃) * (nrMovedSet σ).card := by nlinarith

/-! ### The fold bound: sign-matched preimages of one clause -/

/-- At most `h` clauses forbid each literal. -/
def SignDeg (F : Finset (Pattern n)) (h : ℕ) : Prop :=
  ∀ (x : Fin n) (b : Bool), (F.filter fun Q => (x, b) ∈ Q.fixed).card ≤ h

open Classical in
/-- The preimages of `Q'`: mapped clauses whose pull-back contains `Q'`. -/
noncomputable def preim (F : Finset (Pattern n)) (σ : LitSubst n) (Q' : Pattern n) :
    Finset (Pattern n) :=
  (mapCl F σ).filter fun Q => Q'.fixed ⊆ σ.pull Q.fixed

/-- **The preimages of one clause through `x` forbid one value at `x`.** -/
theorem card_preim_reading_le {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {h : ℕ} (hS : SignDeg F h) (σ : LitSubst n) {Q' : Pattern n} (hQ' : Q' ∈ F) (x : Fin n) :
    ((preim F σ Q').filter fun Q => x ∈ Q.support).card ≤
      if vmap σ x ∈ Q'.support then h else 0 := by
  classical
  rcases ((preim F σ Q').filter fun Q => x ∈ Q.support).eq_empty_or_nonempty with he | ⟨Q₀, hQ₀⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  obtain ⟨hQ₀p, hx₀⟩ := mem_filter.mp hQ₀
  obtain ⟨hQ₀m, hsub₀⟩ := mem_filter.mp hQ₀p
  have hQ₀F := (mem_mapCl.mp hQ₀m).1
  obtain ⟨b₀, hb₀⟩ := (Pattern.mem_support_iff Q₀ x).mp hx₀
  obtain ⟨⟨y, f⟩, hp⟩ := renamed_of_mem_mapCl' h3 hQ₀m hx₀
  have hy₀ := sign_of_mem_mapCl h3 hQ₀F hQ' hsub₀ hb₀ hp
  have hyQ' : vmap σ x ∈ Q'.support := by
    rw [vmap_of_inr hp]; exact (Pattern.mem_support_iff Q' y).mpr ⟨_, hy₀⟩
  rw [if_pos hyQ']
  refine (card_le_card fun Q hQ => ?_).trans (hS x b₀)
  obtain ⟨hQp, hxQ⟩ := mem_filter.mp hQ
  obtain ⟨hQm, hsub⟩ := mem_filter.mp hQp
  have hQF := (mem_mapCl.mp hQm).1
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff Q x).mp hxQ
  have hy := sign_of_mem_mapCl h3 hQF hQ' hsub hb hp
  have hbb : b = b₀ := by
    have := eq_of_mem_fixed hy hy₀
    cases b <;> cases b₀ <;> cases f <;> simp_all
  subst hbb
  exact mem_filter.mpr ⟨hQF, hb⟩

/-! ### Two moved variables per mapped clause -/

/-! ### The layered model -/

end Fold

end Cnf

end Redundancy
