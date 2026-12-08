import Redundancy.Separation.WalkSeparationConditional

/-!
# Reducing the cut condition

The cut condition reduces to label unions with few runs. Serves Proposition 10.
-/

/-! ## From a bad cut to a label union with few runs

On a walk system where every label occurs exactly six times, let `X` be a
set of variables and `C` the constraints crossing it. Split the constraints into the inside ones
`I` (all three variables in `X`), the crossing ones `C`, and the outside ones. The labels `S` of
`I` give the *label union* `Q = {u : lab u ∈ S}`, a union of whole label classes, with
`I ⊆ Q ⊆ I ∪ C`.
* `ends_le_cross`: `|ends Q| ≤ |C|` (an end `u` of `Q` is in `C`, or `u + 1` is).
* `cross_bound`: `6 |X| ≤ 7 |Q| + 24 |C|` and `6 (n - |X|) ≤ 7 (m - |Q|) + 24 |C|` (the variables
  of `Q` number `|Q| + |ends Q| + |Q| / 6`).
* **Headline** `exists_lunion_of_not_cut0`: if `Cut0 W t` fails, some label union `Q` has
  `168 |ends Q| < min(|Q|, m - |Q|)` and `42 t < 50 min(|Q|, m - |Q|)`.
-/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

section Reduce

open Fin.NatCast Fin.CommRing

variable {ℓ d : ℕ} (W : Walk ℓ d)

/-- **The label union** of a label set: the constraints reading a label of `S`. -/
def lunion (S : Finset (Fin d)) : Finset (Fin (ℓ + 2)) := univ.filter fun u => W.lab u ∈ S

/-- The constraints crossing a variable set. -/
def cross (X : Finset (Fin (ℓ + 2 + d))) : Finset (Fin (ℓ + 2)) :=
  univ.filter fun u => (vars W.toBoard u ∩ X).Nonempty ∧ ¬ vars W.toBoard u ⊆ X

theorem card_lunion (hocc : ∀ s, (W.occ s).card = 6) (S : Finset (Fin d)) :
    (lunion W S).card = 6 * S.card := by
  have : lunion W S = S.biUnion fun s => W.occ s := by
    ext p
    simp only [lunion, mem_filter, mem_univ, true_and, mem_biUnion, Walk.occ]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨s, hs, h⟩ => h ▸ hs⟩
  rw [this, card_biUnion, sum_congr rfl fun s _ => hocc s, sum_const, smul_eq_mul, mul_comm]
  intro s _ s' _ hne
  rw [Function.onFun, disjoint_left]
  intro p hp hp'
  simp only [Walk.occ, mem_filter, mem_univ, true_and] at hp hp'
  exact hne (hp ▸ hp')

theorem image_lunion (hocc : ∀ s, (W.occ s).card = 6) (S : Finset (Fin d)) :
    (lunion W S).image W.lab = S := by
  ext s
  simp only [mem_image, lunion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hs
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (W.occ s).card by rw [hocc s]; norm_num)
    simp only [Walk.occ, mem_filter, mem_univ, true_and] at hu
    exact ⟨u, hu ▸ hs, hu⟩

theorem compl_lunion (S : Finset (Fin d)) : (lunion W S)ᶜ = lunion W Sᶜ := by
  ext u
  simp [lunion]

theorem card_ends_compl {M : ℕ} [NeZero M] (A : Finset (Fin M)) :
    (ends Aᶜ).card = (ends A).card := by
  have : ends Aᶜ = pre A := by
    ext u
    simp [ends, pre]
  rw [this, card_pre]

/-- `6 |vars Q| = 7 |Q| + 6 |ends Q|` for a label union. -/
theorem card_vars_lunion (hocc : ∀ s, (W.occ s).card = 6) (S : Finset (Fin d)) :
    6 * ((lunion W S).biUnion (vars W.toBoard)).card =
      7 * (lunion W S).card + 6 * (ends (lunion W S)).card := by
  rw [card_biUnion_vars, image_lunion W hocc, card_lunion W hocc]
  ring

theorem card_biUnion_vars_le (E : Finset (Fin (ℓ + 2))) :
    (E.biUnion (vars W.toBoard)).card ≤ 3 * E.card := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul _ _ 3 fun u _ => ?_).trans (by rw [smul_eq_mul, mul_comm])
  exact card_le_three

theorem exists_reader (hocc : ∀ s, (W.occ s).card = 6) (x : Fin (ℓ + 2 + d)) :
    ∃ u, x ∈ vars W.toBoard u := by
  rcases W.cyc_or_lbl x with ⟨y, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨y, (mem_vars_cyc W y y).mpr (Or.inl rfl)⟩
  · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (W.occ s).card by rw [hocc s]; norm_num)
    simp only [Walk.occ, mem_filter, mem_univ, true_and] at hu
    exact ⟨u, (mem_vars_lbl W s u).mpr hu⟩

variable (X : Finset (Fin (ℓ + 2 + d)))

/-- The inside constraints. -/
def inside : Finset (Fin (ℓ + 2)) := univ.filter fun u => vars W.toBoard u ⊆ X

/-- The label union of the inside constraints. -/
def insideQ : Finset (Fin (ℓ + 2)) := lunion W ((inside W X).image W.lab)

theorem inside_sub : inside W X ⊆ insideQ W X := by
  intro u hu
  simp only [insideQ, lunion, mem_filter, mem_univ, true_and, mem_image]
  exact ⟨u, hu, rfl⟩

theorem notMem_insideQ {u : Fin (ℓ + 2)} (hu : ¬ (vars W.toBoard u ∩ X).Nonempty) :
    u ∉ insideQ W X := by
  intro hQ
  simp only [insideQ, lunion, mem_filter, mem_univ, true_and, mem_image] at hQ
  obtain ⟨u', hu', hlab⟩ := hQ
  have h1 : W.lbl (W.lab u) ∈ vars W.toBoard u := (mem_vars_lbl W _ u).mpr rfl
  have h2 : W.lbl (W.lab u) ∈ X := by
    have := (mem_filter.mp hu').2
    exact this ((mem_vars_lbl W _ u').mpr hlab)
  exact hu ⟨_, mem_inter.mpr ⟨h1, h2⟩⟩

theorem cross_or {u : Fin (ℓ + 2)} (hu : u ∉ cross W X) :
    vars W.toBoard u ⊆ X ∨ ¬ (vars W.toBoard u ∩ X).Nonempty := by
  simp only [cross, mem_filter, mem_univ, true_and, not_and, not_not] at hu
  by_cases h : (vars W.toBoard u ∩ X).Nonempty
  · exact Or.inl (hu h)
  · exact Or.inr h

/-- **An end of the label union is crossing, or its successor is.** -/
theorem ends_le_cross : (ends (insideQ W X)).card ≤ (cross W X).card := by
  classical
  set Q := insideQ W X
  have hstep : ∀ u ∈ ends Q, u ∉ cross W X → u + 1 ∈ cross W X := by
    intro u hu hc
    obtain ⟨huQ, hu1⟩ := mem_filter.mp hu
    rcases cross_or W X hc with hin | hout
    · simp only [cross, mem_filter, mem_univ, true_and]
      refine ⟨⟨W.cyc (u + 1), mem_inter.mpr ⟨(mem_vars_cyc W _ _).mpr (Or.inl rfl),
        hin ((mem_vars_cyc W _ _).mpr (Or.inr rfl))⟩⟩, fun hsub => hu1 ?_⟩
      exact inside_sub W X (mem_filter.mpr ⟨mem_univ _, hsub⟩)
    · exact absurd huQ (notMem_insideQ W X hout)
  let f : Fin (ℓ + 2) → Fin (ℓ + 2) := fun u => if u ∈ cross W X then u else u + 1
  refine card_le_card_of_injOn f (fun u hu => ?_) (fun u hu u' hu' h => ?_)
  · simp only [f]
    split_ifs with hc
    · exact hc
    · exact hstep u hu hc
  · have huQ := (mem_filter.mp (mem_coe.mp hu)).1
    have hu1 := (mem_filter.mp (mem_coe.mp hu)).2
    have hu'Q := (mem_filter.mp (mem_coe.mp hu')).1
    have hu'1 := (mem_filter.mp (mem_coe.mp hu')).2
    simp only [f] at h
    split_ifs at h with hc hc'
    · exact h
    · exact absurd (h ▸ huQ) hu'1
    · exact absurd (h.symm ▸ hu'Q) hu1
    · exact add_right_cancel h

theorem sub_vars_union (hocc : ∀ s, (W.occ s).card = 6) :
    X ⊆ (insideQ W X).biUnion (vars W.toBoard) ∪ (cross W X).biUnion (vars W.toBoard) := by
  intro x hx
  obtain ⟨u, hu⟩ := exists_reader W hocc x
  rw [mem_union, mem_biUnion, mem_biUnion]
  by_cases hc : u ∈ cross W X
  · exact Or.inr ⟨u, hc, hu⟩
  · rcases cross_or W X hc with hin | hout
    · exact Or.inl ⟨u, inside_sub W X (mem_filter.mpr ⟨mem_univ _, hin⟩), hu⟩
    · exact absurd ⟨x, mem_inter.mpr ⟨hu, hx⟩⟩ hout

theorem compl_sub_vars_union (hocc : ∀ s, (W.occ s).card = 6) :
    Xᶜ ⊆ (insideQ W X)ᶜ.biUnion (vars W.toBoard) ∪ (cross W X).biUnion (vars W.toBoard) := by
  intro x hx
  rw [mem_compl] at hx
  obtain ⟨u, hu⟩ := exists_reader W hocc x
  rw [mem_union, mem_biUnion, mem_biUnion]
  by_cases hc : u ∈ cross W X
  · exact Or.inr ⟨u, hc, hu⟩
  · rcases cross_or W X hc with hin | hout
    · exact absurd (hin hu) hx
    · exact Or.inl ⟨u, mem_compl.mpr (notMem_insideQ W X hout), hu⟩

/-- **The two size bounds**: `6 |X| ≤ 7 |Q| + 24 |C|` and
`6 (n - |X|) ≤ 7 (m - |Q|) + 24 |C|`. -/
theorem cross_bound (hocc : ∀ s, (W.occ s).card = 6) :
    6 * X.card ≤ 7 * (insideQ W X).card + 24 * (cross W X).card ∧
      6 * (ℓ + 2 + d - X.card) ≤ 7 * (ℓ + 2 - (insideQ W X).card) + 24 * (cross W X).card := by
  have hE := ends_le_cross W X
  have hC := card_biUnion_vars_le W (cross W X)
  constructor
  · have h1 := (card_le_card (sub_vars_union W X hocc)).trans (card_union_le _ _)
    have h2 := card_vars_lunion W hocc ((inside W X).image W.lab)
    change 6 * ((insideQ W X).biUnion (vars W.toBoard)).card = 7 * (insideQ W X).card +
      6 * (ends (insideQ W X)).card at h2
    omega
  · have h1 := (card_le_card (compl_sub_vars_union W X hocc)).trans (card_union_le _ _)
    rw [card_compl, Fintype.card_fin] at h1
    have hc : (insideQ W X)ᶜ = lunion W ((inside W X).image W.lab)ᶜ := compl_lunion W _
    have h2 := card_vars_lunion W hocc ((inside W X).image W.lab)ᶜ
    rw [← hc, card_ends_compl, card_compl, Fintype.card_fin] at h2
    omega

end Reduce

end WalkFacts

end Redundancy
