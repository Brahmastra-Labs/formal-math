import Redundancy.Separation.SRVersusPR

/-!
# Deterministic facts on walk systems

Runs of constraint sets on the cycle, local sparsity and boundary variables from local label
conditions, and the odd dependency of all constraints. Serves Proposition 10.
-/

/-! ## Deterministic walk-system facts

On a walk system (constraint `t` reads the cycle variables `v_t`, `v_{t+1}`
and the label variable `s_{lab t}`) a set `E` of constraints is a union of runs of consecutive
positions; its *ends* are the `t ∈ E` with `t + 1 ∉ E`.
* **Local conditions.** `Spread g`: labels at cyclic distance `1..g` differ.
  `PairInj`: an ordered pair of adjacent labels occurs at only one position, and never
  reversed. `locallySparse_of`: `Spread 3`, `PairInj` and `5 ≤ m` give `LocallySparse 4`.
  `bdry_of`: `Spread 26` and `28 ≤ m` give three boundary variables on every nonempty set of
  fewer than `28` constraints. -/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity SRversusPR

/-! ### Runs on the cycle -/

section Runs

open Fin.NatCast Fin.CommRing

variable {M : ℕ} [NeZero M]

/-- The ends of a set of cycle positions: `t ∈ E` with `t + 1 ∉ E`. -/
def ends (E : Finset (Fin M)) : Finset (Fin M) := E.filter fun t => t + 1 ∉ E

/-- The starts of a set of cycle positions: `t ∈ E` with `t - 1 ∉ E`. -/
def starts (E : Finset (Fin M)) : Finset (Fin M) := E.filter fun t => t - 1 ∉ E

theorem natCast_inj_of_lt {i j : ℕ} (hi : i < M) (hj : j < M) (h : (i : Fin M) = (j : Fin M)) :
    i = j := by
  have := congrArg Fin.val h
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem add_natCast_mem {E : Finset (Fin M)} (hE : ∀ t ∈ E, t + 1 ∈ E) {x : Fin M} (hx : x ∈ E)
    (i : ℕ) : x + (i : Fin M) ∈ E := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    have := hE _ ih
    rwa [Nat.cast_succ, ← add_assoc]

theorem ends_nonempty {E : Finset (Fin M)} (hne : E.Nonempty) (hu : E ≠ univ) :
    (ends E).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, ends, filter_eq_empty_iff] at h
  push Not at h
  obtain ⟨x, hx⟩ := hne
  apply hu
  ext y
  simp only [mem_univ, iff_true]
  have := add_natCast_mem h hx (y - x).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

theorem starts_nonempty {E : Finset (Fin M)} (hne : E.Nonempty) (hu : E ≠ univ) :
    (starts E).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, starts, filter_eq_empty_iff] at h
  push Not at h
  obtain ⟨x, hx⟩ := hne
  apply hu
  ext y
  simp only [mem_univ, iff_true]
  have h' : ∀ t ∈ E, t + (-1) ∈ E := fun t ht => by rw [← sub_eq_add_neg]; exact h ht
  have key : ∀ i : ℕ, x - (i : Fin M) ∈ E := by
    intro i
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      have := h' _ ih
      rwa [Nat.cast_succ, sub_add_eq_sub_sub, sub_eq_add_neg (x - (i : Fin M))]
  have := key (x - y).val
  rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this

/-- **One end means one run.** If `E ≠ univ` has the single end `u`, every element of `E` is
`u - j` for some `j < |E|`. -/
theorem eq_sub_of_ends_eq {E : Finset (Fin M)} (hu : E ≠ univ) {u : Fin M}
    (he : ends E = {u}) {x : Fin M} (hx : x ∈ E) :
    ∃ j : ℕ, j < E.card ∧ x = u - (j : Fin M) := by
  classical
  have hex : ∃ j : ℕ, x + ((j + 1 : ℕ) : Fin M) ∉ E := by
    obtain ⟨y, hy⟩ : ∃ y, y ∉ E := by
      by_contra h
      push Not at h
      exact hu (eq_univ_iff_forall.mpr h)
    have hyx : y ≠ x := fun h => hy (h ▸ hx)
    have hpos : 0 < (y - x).val := by
      rcases Nat.eq_zero_or_pos (y - x).val with h0 | h0
      · exact absurd (sub_eq_zero.mp (Fin.ext h0)) hyx
      · exact h0
    refine ⟨(y - x).val - 1, ?_⟩
    rw [Nat.sub_add_cancel hpos, Fin.cast_val_eq_self, add_sub_cancel]
    exact hy
  set j0 := Nat.find hex with hj0
  have hj0spec : x + ((j0 + 1 : ℕ) : Fin M) ∉ E := Nat.find_spec hex
  have hin : ∀ i ≤ j0, x + (i : Fin M) ∈ E := by
    intro i hi
    rcases i with _ | i
    · simpa using hx
    · have := Nat.find_min hex (show i < j0 by omega)
      push Not at this
      exact this
  have hj0lt : j0 + 1 < M + 1 := by
    obtain ⟨y, hy⟩ : ∃ y, y ∉ E := by
      by_contra h
      push Not at h
      exact hu (eq_univ_iff_forall.mpr h)
    have hyx : y ≠ x := fun h => hy (h ▸ hx)
    have hpos : 0 < (y - x).val := by
      rcases Nat.eq_zero_or_pos (y - x).val with h0 | h0
      · exact absurd (sub_eq_zero.mp (Fin.ext h0)) hyx
      · exact h0
    have hmin : j0 ≤ (y - x).val - 1 := Nat.find_min' hex (by
      rw [Nat.sub_add_cancel hpos, Fin.cast_val_eq_self, add_sub_cancel]
      exact hy)
    have := (y - x).isLt
    omega
  have hend : x + (j0 : Fin M) ∈ ends E := by
    rw [ends, mem_filter]
    refine ⟨hin j0 le_rfl, ?_⟩
    rw [add_assoc, ← Nat.cast_succ]
    exact hj0spec
  rw [he, mem_singleton] at hend
  refine ⟨j0, ?_, by rw [← hend, add_sub_cancel_right]⟩
  have hsub : (range (j0 + 1)).image (fun i : ℕ => x + (i : Fin M)) ⊆ E := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hin i (by simpa [Nat.lt_succ_iff] using hi)
  have hinj : Set.InjOn (fun i : ℕ => x + (i : Fin M)) (range (j0 + 1) : Set ℕ) := by
    intro i hi i' hi' h
    simp only [coe_range, Set.mem_Iio] at hi hi'
    exact natCast_inj_of_lt (by omega) (by omega) (add_left_cancel h)
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  omega

theorem image_succ_sdiff (E : Finset (Fin M)) :
    E.image (· + 1) \ E = (ends E).image (· + 1) := by
  ext x
  simp only [mem_sdiff, mem_image, ends, mem_filter]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hx⟩
    exact ⟨e, ⟨he, hx⟩, rfl⟩
  · rintro ⟨e, ⟨he, hx⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, hx⟩

/-- `|E ∪ (E + 1)| = |E| + |ends E|`. -/
theorem card_union_succ (E : Finset (Fin M)) :
    (E ∪ E.image (· + 1)).card = E.card + (ends E).card := by
  rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff, image_succ_sdiff,
    card_image_of_injective _ (add_left_injective 1)]

/-- If `E ≠ univ` has a single end, any two distinct elements are at cyclic distance
`1 .. |E| - 1`. -/
theorem dist_of_ends_eq {E : Finset (Fin M)} (hu : E ≠ univ) {u : Fin M}
    (he : ends E = {u}) {x y : Fin M} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    ∃ δ : ℕ, 1 ≤ δ ∧ δ < E.card ∧ (y = x + (δ : Fin M) ∨ x = y + (δ : Fin M)) := by
  obtain ⟨i, hi, rfl⟩ := eq_sub_of_ends_eq hu he hx
  obtain ⟨j, hj, rfl⟩ := eq_sub_of_ends_eq hu he hy
  rcases lt_trichotomy i j with h | h | h
  · refine ⟨j - i, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub h.le]
    ring
  · exact absurd (by rw [h]) hxy
  · refine ⟨i - j, by omega, by omega, Or.inl ?_⟩
    rw [Nat.cast_sub h.le]
    ring

end Runs

theorem three_le_card {α : Type*} [DecidableEq α] {S : Finset α} {x y z : α} (hx : x ∈ S)
    (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ S.card := by
  have h : ({x, y, z} : Finset α) ⊆ S := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Finset α).card = 3 := card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  exact h3 ▸ card_le_card h

/-! ### Local label conditions -/

section WalkBoard

open Fin.NatCast Fin.CommRing

variable {ℓ d : ℕ} (W : Walk ℓ d)

/-- **Spread `g`**: labels at cyclic distance `1 .. g` differ. -/
def Spread (g : ℕ) : Prop :=
  ∀ t : Fin (ℓ + 2), ∀ δ : ℕ, 1 ≤ δ → δ ≤ g → W.lab t ≠ W.lab (t + (δ : Fin (ℓ + 2)))

/-- **Adjacent label pairs are injective**: an ordered pair of adjacent labels occurs at one
position only, and never in reverse order. -/
def PairInj : Prop :=
  (∀ t t' : Fin (ℓ + 2), W.lab t = W.lab t' → W.lab (t + 1) = W.lab (t' + 1) → t = t') ∧
    ∀ t t' : Fin (ℓ + 2), W.lab t = W.lab (t' + 1) → W.lab (t + 1) = W.lab t' → False

theorem Spread.mono {g g' : ℕ} (h : Spread W g) (hg : g' ≤ g) : Spread W g' :=
  fun t δ h1 h2 => h t δ h1 (h2.trans hg)

theorem mem_vars_cyc (x u : Fin (ℓ + 2)) :
    W.cyc x ∈ vars W.toBoard u ↔ x = u ∨ x = u + 1 := by
  change W.cyc x ∈ ({W.cyc u, W.cyc (u + 1), W.lbl (W.lab u)} : Finset _) ↔ _
  simp only [mem_insert, mem_singleton, Walk.cyc_inj]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (W.cyc_ne_lbl _ _)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem mem_vars_lbl (s : Fin d) (u : Fin (ℓ + 2)) :
    W.lbl s ∈ vars W.toBoard u ↔ W.lab u = s := by
  change W.lbl s ∈ ({W.cyc u, W.cyc (u + 1), W.lbl (W.lab u)} : Finset _) ↔ _
  simp only [mem_insert, mem_singleton, Walk.lbl_inj]
  constructor
  · rintro (h | h | h)
    · exact absurd h.symm (W.cyc_ne_lbl _ _)
    · exact absurd h.symm (W.cyc_ne_lbl _ _)
    · exact h.symm
  · intro h
    exact Or.inr (Or.inr h.symm)

theorem biUnion_vars (E : Finset (Fin (ℓ + 2))) :
    E.biUnion (vars W.toBoard) =
      (E ∪ E.image (· + 1)).image W.cyc ∪ (E.image W.lab).image W.lbl := by
  ext x
  rcases W.cyc_or_lbl x with ⟨y, rfl⟩ | ⟨s, rfl⟩
  · simp only [mem_biUnion, mem_vars_cyc, mem_union, mem_image]
    constructor
    · rintro ⟨u, hu, h | h⟩
      · exact Or.inl ⟨y, Or.inl (h ▸ hu), rfl⟩
      · exact Or.inl ⟨y, Or.inr ⟨u, hu, h.symm⟩, rfl⟩
    · rintro (⟨z, hz | ⟨u, hu, rfl⟩, hzy⟩ | ⟨s, _, hs⟩)
      · exact ⟨z, hz, Or.inl (W.cyc_inj.mp hzy).symm⟩
      · exact ⟨u, hu, Or.inr (W.cyc_inj.mp hzy).symm⟩
      · exact absurd hs.symm (W.cyc_ne_lbl _ _)
  · simp only [mem_biUnion, mem_vars_lbl, mem_union, mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Or.inr ⟨W.lab u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro (⟨z, _, hz⟩ | ⟨s', ⟨u, hu, rfl⟩, hs⟩)
      · exact absurd hz (W.cyc_ne_lbl _ _)
      · exact ⟨u, hu, W.lbl_inj.mp hs⟩

/-- **The variables of a constraint set**: `|vars E| = |E| + |ends E| + |lab '' E|`. -/
theorem card_biUnion_vars (E : Finset (Fin (ℓ + 2))) :
    (E.biUnion (vars W.toBoard)).card = E.card + (ends E).card + (E.image W.lab).card := by
  rw [biUnion_vars, card_union_of_disjoint, card_image_of_injective _ (fun _ _ h => W.cyc_inj.mp h),
    card_image_of_injective _ (fun _ _ h => W.lbl_inj.mp h), card_union_succ]
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨y, -, rfl⟩ := mem_image.mp hx
  obtain ⟨s, -, hs⟩ := mem_image.mp hx'
  exact W.cyc_ne_lbl _ _ hs.symm

/-- On a single run the labels are injective, given enough spread. -/
theorem lab_injOn_of_ends_eq {g : ℕ} (hs : Spread W g) {E : Finset (Fin (ℓ + 2))}
    (hu : E ≠ univ) {u : Fin (ℓ + 2)} (he : ends E = {u}) (hg : E.card ≤ g + 1) :
    Set.InjOn W.lab E := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨δ, h1, h2, h | h⟩ := dist_of_ends_eq hu he hx hy hne
  · exact hs x δ h1 (by omega) (h ▸ hxy)
  · exact hs y δ h1 (by omega) (h ▸ hxy.symm)

theorem ne_univ_of_card_lt {E : Finset (Fin (ℓ + 2))} (h : E.card < ℓ + 2) : E ≠ univ := by
  rintro rfl
  rw [card_univ, Fintype.card_fin] at h
  omega

/-- **Local sparsity at four from local label conditions.** -/
theorem locallySparse_of (hs : Spread W 3) (hp : PairInj W) (hm : 5 ≤ ℓ + 2) :
    LocallySparse W.toBoard 4 := by
  classical
  intro E hne hcard
  rw [card_biUnion_vars]
  have hu : E ≠ univ := ne_univ_of_card_lt (by omega)
  have hJ := card_filter_add_card_filter_not (s := E) (fun t => t + 1 ∈ E)
  set J := E.filter fun t => t + 1 ∈ E with hJdef
  change J.card + (ends E).card = E.card at hJ
  have hend := (ends_nonempty hne hu).card_pos
  by_cases h1 : (ends E).card = 1
  · obtain ⟨u, hu1⟩ := card_eq_one.mp h1
    have := card_image_of_injOn (lab_injOn_of_ends_eq W hs hu hu1 (by omega))
    omega
  · have hJ2 : J.card ≤ 2 := by omega
    have himg := (hne.image W.lab).card_pos
    rcases Nat.lt_or_ge J.card 2 with hJ1 | hJ1
    · rcases Nat.lt_or_ge J.card 1 with hJ0 | hJ0
      · omega
      · obtain ⟨t, ht⟩ := card_pos.mp (show 0 < J.card by omega)
        rw [hJdef, mem_filter] at ht
        have hne1 : W.lab t ≠ W.lab (t + 1) := by
          have := hs t 1 le_rfl (by norm_num)
          rwa [Nat.cast_one] at this
        have h2 : 2 ≤ (E.image W.lab).card := by
          have hsub : ({W.lab t, W.lab (t + 1)} : Finset (Fin d)) ⊆ E.image W.lab := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_image_of_mem _ ht.1
            · exact mem_image_of_mem _ ht.2
          have := card_le_card hsub
          rwa [card_pair hne1] at this
        omega
    · obtain ⟨t, t', htt', hJt⟩ := card_eq_two.mp (show J.card = 2 by omega)
      have ht : t ∈ J := by rw [hJt]; simp
      have ht' : t' ∈ J := by rw [hJt]; simp
      rw [hJdef, mem_filter] at ht ht'
      have hd : ∀ x : Fin (ℓ + 2), W.lab x ≠ W.lab (x + 1) := by
        intro x
        have := hs x 1 le_rfl (by norm_num)
        rwa [Nat.cast_one] at this
      have h3 : 3 ≤ (E.image W.lab).card := by
        have ha := mem_image_of_mem W.lab ht.1
        have hb := mem_image_of_mem W.lab ht.2
        have hc := mem_image_of_mem W.lab ht'.1
        have he := mem_image_of_mem W.lab ht'.2
        by_cases hca : W.lab t' = W.lab t
        · have heb : W.lab (t' + 1) ≠ W.lab (t + 1) :=
            fun h => htt' (hp.1 t t' hca.symm h.symm)
          exact three_le_card ha hb he (hd t) (fun h => hd t' (hca.trans h)) heb.symm
        · by_cases hcb : W.lab t' = W.lab (t + 1)
          · have hea : W.lab (t' + 1) ≠ W.lab t := fun h => hp.2 t t' h.symm hcb.symm
            exact three_le_card ha hb he (hd t) (Ne.symm hea) (fun h => hd t' (hcb.trans h))
          · exact three_le_card ha hb hc (hd t) (Ne.symm hca) (Ne.symm hcb)
      omega

theorem readers_cyc_end {K : Finset (Fin (ℓ + 2))} {e : Fin (ℓ + 2)} (he : e ∈ ends K) :
    (K.filter fun u => W.cyc (e + 1) ∈ vars W.toBoard u) = {e} := by
  rw [ends, mem_filter] at he
  ext u
  simp only [mem_filter, mem_vars_cyc, mem_singleton]
  constructor
  · rintro ⟨hu, h | h⟩
    · exact absurd (h ▸ hu) he.2
    · exact (add_right_cancel h).symm
  · rintro rfl
    exact ⟨he.1, Or.inr rfl⟩

theorem readers_cyc_start {K : Finset (Fin (ℓ + 2))} {s : Fin (ℓ + 2)} (hs : s ∈ starts K) :
    (K.filter fun u => W.cyc s ∈ vars W.toBoard u) = {s} := by
  rw [starts, mem_filter] at hs
  ext u
  simp only [mem_filter, mem_vars_cyc, mem_singleton]
  constructor
  · rintro ⟨hu, h | h⟩
    · exact h.symm
    · exact absurd (show s - 1 = u by rw [h]; ring) (fun h' => hs.2 (h' ▸ hu))
  · rintro rfl
    exact ⟨hs.1, Or.inl rfl⟩

theorem readers_lbl_once {K : Finset (Fin (ℓ + 2))} {t : Fin (ℓ + 2)} (ht : t ∈ K)
    (h1 : ∀ t' ∈ K, W.lab t' = W.lab t → t' = t) :
    (K.filter fun u => W.lbl (W.lab t) ∈ vars W.toBoard u) = {t} := by
  ext u
  simp only [mem_filter, mem_vars_lbl, mem_singleton]
  constructor
  · rintro ⟨hu, h⟩
    exact h1 u hu h
  · rintro rfl
    exact ⟨ht, rfl⟩

theorem mem_bdry_of_readers {K : Finset (Fin (ℓ + 2))} {x : Fin (ℓ + 2 + d)} {u : Fin (ℓ + 2)}
    (h : (K.filter fun w => x ∈ vars W.toBoard w) = {u}) : x ∈ bdry W.toBoard K := by
  rw [bdry, mem_filter, h, card_singleton]
  exact ⟨mem_univ _, rfl⟩

/-- **Three boundary variables from spread 26**: every nonempty set of fewer than `28`
constraints has at least three variables read by exactly one of its constraints. -/
theorem bdry_of (hs : Spread W 26) (hm : 28 ≤ ℓ + 2) :
    ∀ K : Finset (Fin (ℓ + 2)), K.Nonempty → K.card < 28 → 3 ≤ (bdry W.toBoard K).card := by
  classical
  intro K hne hcard
  have hu : K ≠ univ := ne_univ_of_card_lt (by omega)
  obtain ⟨s, hs0⟩ := starts_nonempty hne hu
  have hsK : s ∈ K := (mem_filter.mp hs0).1
  have hS := mem_bdry_of_readers W (readers_cyc_start W hs0)
  have hend := (ends_nonempty hne hu).card_pos
  have hnotK : ∀ e ∈ ends K, e + 1 ∉ K := fun e he => (mem_filter.mp he).2
  by_cases h1 : (ends K).card = 1
  · obtain ⟨u, hu1⟩ := card_eq_one.mp h1
    have huE : u ∈ ends K := by rw [hu1]; exact mem_singleton_self u
    have hU := mem_bdry_of_readers W (readers_cyc_end W huE)
    have hinj := lab_injOn_of_ends_eq W hs hu hu1 (by omega)
    have hL := mem_bdry_of_readers W
      (readers_lbl_once W hsK (fun t' ht' h => hinj ht' hsK h))
    refine three_le_card hU hS hL ?_ (W.cyc_ne_lbl _ _) (W.cyc_ne_lbl _ _)
    intro h
    rw [W.cyc_inj] at h
    exact hnotK u huE (h ▸ hsK)
  · obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (show 1 < (ends K).card by omega)
    have hE1 := mem_bdry_of_readers W (readers_cyc_end W he1)
    have hE2 := mem_bdry_of_readers W (readers_cyc_end W he2)
    refine three_le_card hE1 hE2 hS ?_ ?_ ?_
    · intro h
      rw [W.cyc_inj] at h
      exact h12 (add_right_cancel h)
    · intro h
      rw [W.cyc_inj] at h
      exact hnotK e1 he1 (h ▸ hsK)
    · intro h
      rw [W.cyc_inj] at h
      exact hnotK e2 he2 (h ▸ hsK)

/-! ### Degree, the odd dependency, and deletion-free cuts -/

theorem readers_cyc_sub (x : Fin (ℓ + 2)) :
    (univ.filter fun u => W.cyc x ∈ vars W.toBoard u) = {x - 1, x} := by
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_vars_cyc, mem_insert, mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl (by rw [h]; ring)
  · rintro (h | h)
    · exact Or.inr (by rw [h]; ring)
    · exact Or.inl h.symm

/-- **Degree at most six** when every label is used at most six times. -/
theorem deg_le_six (hocc : ∀ s, (W.occ s).card ≤ 6) :
    ∀ p, (univ.filter fun u => p ∈ vars W.toBoard u).card ≤ 6 := by
  intro p
  rcases W.cyc_or_lbl p with ⟨x, rfl⟩ | ⟨s, rfl⟩
  · rw [readers_cyc_sub]
    exact (card_le_two).trans (by norm_num)
  · rw [W.readers_lbl]
    exact hocc s

/-- **The odd dependency of all constraints** on a walk system with even labels and odd
charge. -/
theorem oddDependency_univ (hev : W.EvenLabels) (hodd : W.OddCharge) :
    OddDependency W.toBoard univ := by
  refine ⟨fun p => ?_, hodd⟩
  rcases W.cyc_or_lbl p with ⟨x, rfl⟩ | ⟨s, rfl⟩
  · rw [readers_cyc_sub, card_pair]
    · exact even_two
    · intro h
      have := Walk.fin_ne_add_one (x - 1)
      rw [sub_add_cancel] at this
      exact this h
  · rw [W.readers_lbl]
    exact hev s

end WalkBoard

end WalkFacts

end Redundancy
