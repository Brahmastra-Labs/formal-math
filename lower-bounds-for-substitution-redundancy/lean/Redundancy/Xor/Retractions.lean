import Redundancy.Xor.Fold

/-!
# Large retractions

A retraction moving many variables restricts to a light partial retraction with bounded fibres. Used
for Theorem 1.
-/

/-! ## Retractions: from heavy fibres to a light witness

Let `e` be an idempotent map of the variables sending every kept position
onto a kept position (`FoldKept ω e`), `D` its moved variables and `W` its fixed variables.

* **The image is large** (`lt_card_fixSet`). A set `S ⊆ W` pulls back to `e⁻¹ S`; a kept
  position reading `e⁻¹ S` oddly is sent onto a kept position inside `W` reading `S` oddly. So a
  trivial kernel of the kept system gives one inside `W`, hence at least `|W|` kept positions
  inside `W` (`card_fixSet_le_inner`, a rank count). By the `5/3` expansion up to `R` (and
  shortness below five positions) this forces `R < |W|`. Collapses onto few variables are
  excluded **deterministically**; no exact first moment is needed for them.
* **Many crossing positions** (`CutOK`): with `|D|, |W| ≥ t`, at least `t/100` positions read
  both a moved and a fixed variable.
* **Light variables** (`cross_subset`). Call a moved variable `x` *light at `g`* when the fibre of
  `e x` has at most `g` variables. A crossing kept position `(x, …, w)` is sent onto a position
  through `e x` and `w`. If `x` is not light, `e x` is one of at most `n/g` heavy targets and
  `w` is within one position of it: at most `108 n/g` positions. So most crossing positions
  hold a light variable: `|X_g| ≥ (t/100 − L − 108 n/g)/6`. -/

namespace Redundancy

namespace RandomXor

open Finset

variable {N : ℕ}

/-! ### Moved variables, fibres, and positions near a set -/

/-- The variables moved by `p`. -/
def movedSet (p : Fin (N * 3) → Fin (N * 3)) : Finset (Fin (N * 3)) :=
  univ.filter fun x => p x ≠ x

/-- The variables fixed by `p`. -/
def fixSet (p : Fin (N * 3) → Fin (N * 3)) : Finset (Fin (N * 3)) :=
  univ.filter fun x => p x = x

/-- The fibre of `p` over `a`. -/
def fibre (p : Fin (N * 3) → Fin (N * 3)) (a : Fin (N * 3)) : Finset (Fin (N * 3)) :=
  univ.filter fun x => p x = a

/-- The positions meeting `S`. -/
def meetSet (ω : Sample N) (S : Finset (Fin (N * 3))) : Finset (Pos N) :=
  univ.filter fun k => (rv ω k ∩ S).Nonempty

/-- The variables within one position of `H`. -/
def spanSet (ω : Sample N) (H : Finset (Fin (N * 3))) : Finset (Fin (N * 3)) :=
  (meetSet ω H).biUnion (rv ω)

/-- The targets with a fibre larger than `g`. -/
def heavySet (p : Fin (N * 3) → Fin (N * 3)) (g : ℕ) : Finset (Fin (N * 3)) :=
  univ.filter fun a => g < (fibre p a).card

/-- The variables sent into `T` with a fibre of at most `g` variables. -/
def lightIn (p : Fin (N * 3) → Fin (N * 3)) (T : Finset (Fin (N * 3))) (g : ℕ) :
    Finset (Fin (N * 3)) :=
  univ.filter fun x => p x ∈ T ∧ (fibre p (p x)).card ≤ g

/-- The moved variables that are light at `g`. -/
def lightMoved (p : Fin (N * 3) → Fin (N * 3)) (g : ℕ) : Finset (Fin (N * 3)) :=
  univ.filter fun x => p x ≠ x ∧ (fibre p (p x)).card ≤ g

/-- The restriction of `e` to `X`. -/
def restr (e : Fin (N * 3) → Fin (N * 3)) (X : Finset (Fin (N * 3))) :
    Fin (N * 3) → Fin (N * 3) := fun x => if x ∈ X then e x else x

open Classical in
/-- **The positions hit by `p`**: they meet the moved variables and `p` sends them onto a
position. -/
noncomputable def hitSet (ω : Sample N) (p : Fin (N * 3) → Fin (N * 3)) : Finset (Pos N) :=
  univ.filter fun r => (rv ω r ∩ movedSet p).Nonempty ∧ ∃ k', rv ω k' = (rv ω r).image p

open Classical in
/-- **The light event**: an idempotent map with fibres of at most `g` variables, moving at
least `k₀` variables `X`, with at least `3|X|/2` hit positions. -/
noncomputable def lightBad (N g k₀ : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ∃ p : Fin (N * 3) → Fin (N * 3), (∀ x, p (p x) = p x) ∧
    (∀ a, (fibre p a).card ≤ g) ∧ k₀ ≤ (movedSet p).card ∧
      3 * (movedSet p).card ≤ 2 * (hitSet ω p).card

theorem card_meetSet_le (ω : Sample N) (S : Finset (Fin (N * 3))) :
    (meetSet ω S).card ≤ 6 * S.card := by
  classical
  have hsub : meetSet ω S ⊆ S.biUnion fun x => univ.filter fun k : Pos N => x ∈ rv ω k := by
    intro k hk
    obtain ⟨x, hx⟩ := (mem_filter.mp hk).2
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2,
      mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).1⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun x _ => card_readers ω x, sum_const, smul_eq_mul, mul_comm]

theorem mem_meetSet {ω : Sample N} {S : Finset (Fin (N * 3))} {k : Pos N} :
    k ∈ meetSet ω S ↔ ∃ x ∈ rv ω k, x ∈ S := by
  simp only [meetSet, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩,
    fun ⟨x, h1, h2⟩ => ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩

theorem mem_spanSet {ω : Sample N} {H : Finset (Fin (N * 3))} {a : Fin (N * 3)} :
    a ∈ spanSet ω H ↔ ∃ q, a ∈ rv ω q ∧ ∃ h ∈ rv ω q, h ∈ H := by
  simp only [spanSet, mem_biUnion, mem_meetSet]
  exact ⟨fun ⟨q, hq, ha⟩ => ⟨q, ha, hq⟩, fun ⟨q, ha, hq⟩ => ⟨q, hq, ha⟩⟩

theorem card_spanSet_le (ω : Sample N) (H : Finset (Fin (N * 3))) :
    (spanSet ω H).card ≤ 18 * H.card := by
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl fun k _ => card_rv ω k, sum_const, smul_eq_mul]
  have := card_meetSet_le ω H
  omega

/-- **Few heavy targets.** -/
theorem card_heavySet_mul_le (p : Fin (N * 3) → Fin (N * 3)) (g : ℕ) :
    (heavySet p g).card * g ≤ N * 3 := by
  have h1 : (univ : Finset (Fin (N * 3))).card =
      ∑ a ∈ (univ : Finset (Fin (N * 3))), (fibre p a).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ (p x))
  have h2 : ∑ a ∈ heavySet p g, (fibre p a).card ≤
      ∑ a ∈ (univ : Finset (Fin (N * 3))), (fibre p a).card :=
    sum_le_sum_of_subset (subset_univ _)
  have h3 : (heavySet p g).card • g ≤ ∑ a ∈ heavySet p g, (fibre p a).card :=
    card_nsmul_le_sum _ _ _ fun a ha => (mem_filter.mp ha).2.le
  rw [card_univ, Fintype.card_fin] at h1
  rw [smul_eq_mul] at h3
  omega

theorem card_lightIn_le (p : Fin (N * 3) → Fin (N * 3)) (T : Finset (Fin (N * 3))) (g : ℕ) :
    (lightIn p T g).card ≤ T.card * g := by
  classical
  have hsub : lightIn p T g ⊆ (T.filter fun a => (fibre p a).card ≤ g).biUnion (fibre p) := by
    intro x hx
    obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨p x, mem_filter.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ g fun a ha => (mem_filter.mp ha).2).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem lightMoved_mono (p : Fin (N * 3) → Fin (N * 3)) {g g' : ℕ} (h : g ≤ g') :
    lightMoved p g ⊆ lightMoved p g' := by
  intro x hx
  obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, h1, h2.trans h⟩

/-! ### The restriction to the light variables -/

section Restr

variable {e : Fin (N * 3) → Fin (N * 3)} {g : ℕ}

theorem restr_idem (hidem : ∀ x, e (e x) = e x) (x : Fin (N * 3)) :
    restr e (lightMoved e g) (restr e (lightMoved e g) x) = restr e (lightMoved e g) x := by
  unfold restr
  by_cases hx : x ∈ lightMoved e g
  · have hex : e x ∉ lightMoved e g := fun h => (mem_filter.mp h).2.1 (hidem x)
    rw [if_pos hx, if_neg hex]
  · rw [if_neg hx, if_neg hx]

theorem movedSet_restr : movedSet (restr e (lightMoved e g)) = lightMoved e g := by
  ext x
  rw [movedSet, mem_filter]
  unfold restr
  by_cases hx : x ∈ lightMoved e g
  · rw [if_pos hx]
    exact ⟨fun _ => hx, fun _ => ⟨mem_univ _, (mem_filter.mp hx).2.1⟩⟩
  · rw [if_neg hx]
    exact ⟨fun h => absurd rfl h.2, fun h => absurd h hx⟩

theorem card_fibre_restr_le (hidem : ∀ x, e (e x) = e x) (hg : 1 ≤ g) (a : Fin (N * 3)) :
    (fibre (restr e (lightMoved e g)) a).card ≤ g := by
  classical
  by_cases h : ∃ x ∈ lightMoved e g, e x = a
  · obtain ⟨x, hx, rfl⟩ := h
    refine (card_le_card fun y hy => ?_).trans (mem_filter.mp hx).2.2
    have hy' := (mem_filter.mp hy).2
    unfold restr at hy'
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    split_ifs at hy' with h1
    · exact hy'
    · rw [hy']; exact hidem x
  · push Not at h
    refine (card_le_card (t := {a}) fun y hy => ?_).trans (by rw [card_singleton]; exact hg)
    have hy' := (mem_filter.mp hy).2
    unfold restr at hy'
    split_ifs at hy' with h1
    · exact absurd hy' (h y h1)
    · exact mem_singleton.mpr hy'

end Restr

/-! ### The image of a retraction is large -/

theorem FoldKept.injOn {ω : Sample N} {e : Fin (N * 3) → Fin (N * 3)} (h : FoldKept ω e)
    {k : Pos N} (hk : k ∉ deleted (rv ω)) : Set.InjOn e (rv ω k) := by
  obtain ⟨k', -, hk'⟩ := h k hk
  have h3 : ((rv ω k).image e).card = (rv ω k).card := by rw [← hk', card_rv, card_rv]
  exact card_image_iff.mp h3

theorem card_inter_symmDiff {α : Type*} [DecidableEq α] (A S S' : Finset α) :
    (A ∩ symmDiff S S').card + 2 * (A ∩ (S ∩ S')).card = (A ∩ S).card + (A ∩ S').card := by
  have h1 : A ∩ S = (A ∩ (S \ S')) ∪ (A ∩ (S ∩ S')) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have h2 : A ∩ S' = (A ∩ (S' \ S)) ∪ (A ∩ (S ∩ S')) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have h3 : A ∩ symmDiff S S' = (A ∩ (S \ S')) ∪ (A ∩ (S' \ S)) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff, mem_symmDiff]; tauto
  have d1 : Disjoint (A ∩ (S \ S')) (A ∩ (S ∩ S')) := by
    rw [disjoint_left]; intro x hx hx'
    simp only [mem_inter, mem_sdiff] at hx hx'; tauto
  have d2 : Disjoint (A ∩ (S' \ S)) (A ∩ (S ∩ S')) := by
    rw [disjoint_left]; intro x hx hx'
    simp only [mem_inter, mem_sdiff] at hx hx'; tauto
  have d3 : Disjoint (A ∩ (S \ S')) (A ∩ (S' \ S)) := by
    rw [disjoint_left]; intro x hx hx'
    simp only [mem_inter, mem_sdiff] at hx hx'; tauto
  rw [h1, h2, h3, card_union_of_disjoint d1, card_union_of_disjoint d2, card_union_of_disjoint d3]
  ring

/-- **A rank count**: with a trivial kernel, a retraction has at least as many kept positions
inside its image as the image has variables. -/
theorem card_fixSet_le_inner {ω : Sample N} {e : Fin (N * 3) → Fin (N * 3)}
    (hidem : ∀ x, e (e x) = e x) (hF : FoldKept ω e)
    (hTK : ∀ S : Finset (Fin (N * 3)), S.Nonempty →
      ∃ k, k ∉ deleted (rv ω) ∧ Odd (rv ω k ∩ S).card) :
    (fixSet e).card ≤
      (univ.filter fun k : Pos N => k ∉ deleted (rv ω) ∧ rv ω k ⊆ fixSet e).card := by
  classical
  set W := fixSet e with hW
  set I := univ.filter fun k : Pos N => k ∉ deleted (rv ω) ∧ rv ω k ⊆ W with hI
  let φ : Finset (Fin (N * 3)) → Finset (Pos N) :=
    fun S => I.filter fun k => Odd (rv ω k ∩ S).card
  have hmaps : ∀ S ∈ W.powerset, φ S ∈ I.powerset := fun S _ =>
    mem_powerset.mpr (filter_subset _ _)
  have hinj : Set.InjOn φ (W.powerset : Set (Finset (Fin (N * 3)))) := by
    intro S hS S' hS' hφ
    by_contra hne
    have hSW := mem_powerset.mp (mem_coe.mp hS)
    have hSW' := mem_powerset.mp (mem_coe.mp hS')
    obtain ⟨z, hz⟩ : (symmDiff S S').Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      exact hne (symmDiff_eq_bot.mp h0)
    have hzW : z ∈ W := by
      rcases mem_symmDiff.mp hz with h | h
      · exact hSW h.1
      · exact hSW' h.1
    set P := univ.filter fun x => e x ∈ symmDiff S S' with hP
    have hPne : P.Nonempty :=
      ⟨z, mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hzW).2]; exact hz⟩⟩
    obtain ⟨k, hk, hodd⟩ := hTK P hPne
    obtain ⟨k', hk', hrv⟩ := hF k hk
    have hk'I : k' ∈ I := by
      refine mem_filter.mpr ⟨mem_univ _, hk', fun y hy => ?_⟩
      rw [hrv] at hy
      obtain ⟨x, -, rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _, hidem x⟩
    have hcard : (rv ω k' ∩ symmDiff S S').card = (rv ω k ∩ P).card := by
      have e1 : rv ω k' ∩ symmDiff S S' = (rv ω k ∩ P).image e := by
        ext y
        rw [hrv]
        simp only [mem_inter, mem_image, hP, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
      rw [e1]
      exact card_image_of_injOn ((hF.injOn hk).mono (by
        intro x hx; exact (mem_inter.mp (mem_coe.mp hx)).1))
    have hmem : k' ∈ φ S ↔ k' ∈ φ S' := by rw [hφ]
    simp only [φ, mem_filter, hk'I, true_and] at hmem
    have hsum := card_inter_symmDiff (rv ω k') S S'
    rw [hcard] at hsum
    rw [Nat.odd_iff] at hodd hmem
    rw [Nat.odd_iff] at hmem
    omega
  have hle := card_le_card_of_injOn φ hmaps hinj
  rw [card_powerset, card_powerset] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

/-- **The image of a retraction is larger than the expansion radius.** -/
theorem lt_card_fixSet {ω : Sample N} {e : Fin (N * 3) → Fin (N * 3)} {R : ℕ} (hN : 0 < N)
    (hexp : ExpOK ω R) (hidem : ∀ x, e (e x) = e x) (hF : FoldKept ω e)
    (hTK : ∀ S : Finset (Fin (N * 3)), S.Nonempty →
      ∃ k, k ∉ deleted (rv ω) ∧ Odd (rv ω k ∩ S).card) :
    R < (fixSet e).card := by
  classical
  by_contra hle
  push Not at hle
  have hI := card_fixSet_le_inner hidem hF hTK
  obtain ⟨F, hFI, hFc⟩ := exists_subset_card_eq hI
  have hpos : 0 < (fixSet e).card :=
    card_pos.mpr ⟨e ⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, hidem _⟩⟩
  have hU : (F.biUnion (rv ω)).card ≤ (fixSet e).card :=
    card_le_card (biUnion_subset.mpr fun k hk => (mem_filter.mp (hFI hk)).2.2)
  by_cases h5 : 5 ≤ F.card
  · have := hexp F h5 (by omega)
    omega
  · refine not_short_of_disjoint (V := rv ω) (E := F)
      (fun k hk => (mem_filter.mp (hFI hk)).2.1) ⟨card_pos.mp (by omega), by omega, by omega⟩

/-! ### Scales, crossing positions and the light witness -/

/-- **A thin window**: along an increasing chain of `m` steps, some step adds at most a
`1/m` fraction of the points. -/
theorem exists_small_window {α : Type*} [DecidableEq α] [Fintype α] (X : ℕ → Finset α)
    (hmono : ∀ i, X i ⊆ X (i + 1)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ i, i < m ∧ m * (X (i + 1) \ X i).card ≤ Fintype.card α := by
  have tele : ∀ j, ∑ i ∈ range j, (X (i + 1) \ X i).card + (X 0).card = (X j).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have := card_sdiff_add_card_eq_card (hmono j)
      omega
  by_contra hcon
  push Not at hcon
  have h1 : ∑ _i ∈ range m, (Fintype.card α + 1) ≤
      ∑ i ∈ range m, m * (X (i + 1) \ X i).card :=
    sum_le_sum fun i hi => hcon i (mem_range.mp hi)
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at h1
  have h2 : (X m).card ≤ Fintype.card α := card_le_univ _
  have h3 := tele m
  have h4 : m * ∑ i ∈ range m, (X (i + 1) \ X i).card ≤ m * Fintype.card α :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 := h1.trans h4
  rw [Nat.mul_succ] at h5
  omega

/-- **A crossing position** holds a light variable, or is deleted, or is within one position of
a heavy target. -/
theorem cross_subset {ω : Sample N} {e : Fin (N * 3) → Fin (N * 3)} (hF : FoldKept ω e) (g : ℕ)
    {k : Pos N} {x w : Fin (N * 3)} (hx : x ∈ rv ω k) (hxm : e x ≠ x) (hw : w ∈ rv ω k)
    (hwf : e w = w) :
    k ∈ deleted (rv ω) ∪ meetSet ω (lightMoved e g) ∪
      meetSet ω (spanSet ω (heavySet e g)) := by
  by_cases hk : k ∈ deleted (rv ω)
  · exact mem_union_left _ (mem_union_left _ hk)
  by_cases hl : (fibre e (e x)).card ≤ g
  · exact mem_union_left _ (mem_union_right _
      (mem_meetSet.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hxm, hl⟩⟩))
  · obtain ⟨k', -, hrv⟩ := hF k hk
    refine mem_union_right _ (mem_meetSet.mpr ⟨w, hw, mem_spanSet.mpr ⟨k', ?_, e x, ?_, ?_⟩⟩)
    · rw [hrv]; exact mem_image.mpr ⟨w, hw, hwf⟩
    · rw [hrv]; exact mem_image_of_mem e hx
    · exact mem_filter.mpr ⟨mem_univ _, not_le.mp hl⟩

/-- **A position meeting the light variables** is hit by the restriction, or is deleted, or
meets the window, or holds a light variable sent within one position of a heavier target. -/
theorem meet_subset {ω : Sample N} {e : Fin (N * 3) → Fin (N * 3)} (hF : FoldKept ω e)
    (g g' : ℕ) {k : Pos N} (hk : k ∈ meetSet ω (lightMoved e g)) :
    k ∈ hitSet ω (restr e (lightMoved e g)) ∪ deleted (rv ω) ∪
        meetSet ω (lightMoved e g' \ lightMoved e g) ∪
      meetSet ω (lightIn e (spanSet ω (heavySet e g')) g) := by
  classical
  by_cases hd : k ∈ deleted (rv ω)
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hd))
  obtain ⟨k', -, hrv⟩ := hF k hd
  obtain ⟨x, hx, hxX⟩ := mem_meetSet.mp hk
  by_cases hall : ∀ y ∈ rv ω k, e y ≠ y → y ∈ lightMoved e g
  · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _, ⟨x, mem_inter.mpr ⟨hx, by rw [movedSet_restr]; exact hxX⟩⟩, k', ?_⟩)))
    rw [hrv]
    refine image_congr fun y hy => ?_
    unfold restr
    by_cases hyX : y ∈ lightMoved e g
    · rw [if_pos hyX]
    · rw [if_neg hyX]
      by_contra hne
      exact hyX (hall y hy hne)
  · push Not at hall
    obtain ⟨y, hy, hym, hyX⟩ := hall
    by_cases hy' : y ∈ lightMoved e g'
    · exact mem_union_left _ (mem_union_right _
        (mem_meetSet.mpr ⟨y, hy, mem_sdiff.mpr ⟨hy', hyX⟩⟩))
    · have hheavy : e y ∈ heavySet e g' := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hle
        exact hy' (mem_filter.mpr ⟨mem_univ _, hym, not_lt.mp hle⟩)
      refine mem_union_right _ (mem_meetSet.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _,
        mem_spanSet.mpr ⟨k', ?_, e y, ?_, hheavy⟩, (mem_filter.mp hxX).2.2⟩⟩)
      · rw [hrv]; exact mem_image_of_mem e hx
      · rw [hrv]; exact mem_image_of_mem e hy

theorem card_movedSet_add_card_fixSet (e : Fin (N * 3) → Fin (N * 3)) :
    (movedSet e).card + (fixSet e).card = N * 3 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (N * 3))))
    (fun x => e x = x)
  rw [card_univ, Fintype.card_fin] at h
  have h' : (fixSet e).card + (movedSet e).card = N * 3 := h
  omega

/-- **The light witness of a retraction.** -/
theorem exists_light_of_retr {ω : Sample N} {e : Fin (N * 3) → Fin (N * 3)} {L t g₀ K m : ℕ}
    (hg₀ : 1 ≤ g₀) (hK : 1 ≤ K) (hm : 1 ≤ m) (hidem : ∀ x, e (e x) = e x) (hF : FoldKept ω e)
    (hdel : (deleted (rv ω)).card ≤ L) (hcut : CutOK ω t) (hD : t ≤ (movedSet e).card)
    (hW : t ≤ (fixSet e).card) :
    ∃ p : Fin (N * 3) → Fin (N * 3), (∀ x, p (p x) = p x) ∧
      (∀ a, (fibre p a).card ≤ g₀ * K ^ m) ∧
      ∃ h mm y : ℕ, h * g₀ ≤ N * 3 ∧ m * mm ≤ N * 3 ∧ K * y ≤ 18 * (N * 3) ∧
        t ≤ 100 * (L + 6 * (movedSet p).card + 108 * h) ∧
        2 * (movedSet p).card ≤ (hitSet ω p).card + L + 6 * mm + 6 * y := by
  classical
  have hsum := card_movedSet_add_card_fixSet e
  have hcross : ∃ C : Finset (Pos N), t ≤ 100 * C.card ∧
      ∀ k ∈ C, ∃ x ∈ rv ω k, e x ≠ x ∧ ∃ w ∈ rv ω k, e w = w := by
    by_cases h2 : 2 * (movedSet e).card ≤ N * 3
    · refine ⟨crossRaw ω (movedSet e), hD.trans (hcut _ hD h2), fun k hk => ?_⟩
      obtain ⟨⟨x, hx⟩, hns⟩ := (mem_filter.mp hk).2
      obtain ⟨w, hw, hwn⟩ := not_subset.mp hns
      exact ⟨x, (mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).2, w, hw, by
        by_contra h; exact hwn (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    · refine ⟨crossRaw ω (fixSet e), hW.trans (hcut _ hW (by omega)), fun k hk => ?_⟩
      obtain ⟨⟨w, hw⟩, hns⟩ := (mem_filter.mp hk).2
      obtain ⟨x, hx, hxn⟩ := not_subset.mp hns
      exact ⟨x, hx, fun h => hxn (mem_filter.mpr ⟨mem_univ _, h⟩), w, (mem_inter.mp hw).1,
        (mem_filter.mp (mem_inter.mp hw).2).2⟩
  obtain ⟨C, hCt, hC⟩ := hcross
  have hK0 : 0 < K := by omega
  obtain ⟨i, him, hwin⟩ := exists_small_window (fun i => lightMoved e (g₀ * K ^ i))
    (fun i => lightMoved_mono e (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK0 (Nat.le_succ i))))
    hm
  rw [Fintype.card_fin] at hwin
  have hg1 : 1 ≤ g₀ * K ^ i := Nat.mul_pos (by omega) (pow_pos hK0 i)
  refine ⟨restr e (lightMoved e (g₀ * K ^ i)), restr_idem hidem, fun a =>
    (card_fibre_restr_le hidem hg1 a).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK0 him.le)),
    (heavySet e g₀).card,
    (lightMoved e (g₀ * K ^ (i + 1)) \ lightMoved e (g₀ * K ^ i)).card,
    (lightIn e (spanSet ω (heavySet e (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card,
    card_heavySet_mul_le e g₀, hwin, ?_, ?_, ?_⟩
  · have h1 := card_lightIn_le e (spanSet ω (heavySet e (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)
    have h2 := card_spanSet_le ω (heavySet e (g₀ * K ^ (i + 1)))
    have h3 := card_heavySet_mul_le e (g₀ * K ^ (i + 1))
    calc K * (lightIn e (spanSet ω (heavySet e (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card
        ≤ K * ((spanSet ω (heavySet e (g₀ * K ^ (i + 1)))).card * (g₀ * K ^ i)) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ K * (18 * (heavySet e (g₀ * K ^ (i + 1))).card * (g₀ * K ^ i)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = 18 * ((heavySet e (g₀ * K ^ (i + 1))).card * (g₀ * K ^ (i + 1))) := by
          rw [pow_succ]; ring
      _ ≤ 18 * (N * 3) := Nat.mul_le_mul_left _ h3
  · have hsub : C ⊆ deleted (rv ω) ∪ meetSet ω (lightMoved e g₀) ∪
        meetSet ω (spanSet ω (heavySet e g₀)) := by
      intro k hk
      obtain ⟨x, hx, hxm, w, hw, hwf⟩ := hC k hk
      exact cross_subset hF g₀ hx hxm hw hwf
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (deleted (rv ω)) (meetSet ω (lightMoved e g₀))
    have h3 := card_meetSet_le ω (lightMoved e g₀)
    have h4 := card_meetSet_le ω (spanSet ω (heavySet e g₀))
    have h5 := card_spanSet_le ω (heavySet e g₀)
    have h6 : (lightMoved e g₀).card ≤ (lightMoved e (g₀ * K ^ i)).card :=
      card_le_card (lightMoved_mono e (Nat.le_mul_of_pos_right _ (pow_pos hK0 i)))
    rw [movedSet_restr]
    omega
  · have hsub : meetSet ω (lightMoved e (g₀ * K ^ i)) ⊆
        hitSet ω (restr e (lightMoved e (g₀ * K ^ i))) ∪ deleted (rv ω) ∪
          meetSet ω (lightMoved e (g₀ * K ^ (i + 1)) \ lightMoved e (g₀ * K ^ i)) ∪
        meetSet ω (lightIn e (spanSet ω (heavySet e (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)) :=
      fun k hk => meet_subset hF _ _ hk
    have h0 : 2 * (lightMoved e (g₀ * K ^ i)).card ≤
        (meetSet ω (lightMoved e (g₀ * K ^ i))).card := two_mul_card_le_meeting ω _
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (hitSet ω (restr e (lightMoved e (g₀ * K ^ i))) ∪ deleted (rv ω))
      (meetSet ω (lightMoved e (g₀ * K ^ (i + 1)) \ lightMoved e (g₀ * K ^ i)))
    have h3 := card_union_le (hitSet ω (restr e (lightMoved e (g₀ * K ^ i)))) (deleted (rv ω))
    have h4 := card_meetSet_le ω (lightMoved e (g₀ * K ^ (i + 1)) \ lightMoved e (g₀ * K ^ i))
    have h5 := card_meetSet_le ω
      (lightIn e (spanSet ω (heavySet e (g₀ * K ^ (i + 1)))) (g₀ * K ^ i))
    rw [movedSet_restr]
    omega

/-- **A large retraction puts the sample in the light event**, on the samples with the
expansion, kernel and cut events. -/
theorem mem_lightBad_of_retr {ω : Sample N} {e : Fin (N * 3) → Fin (N * 3)}
    {R L s₀ t g₀ K m k₀ s₁ : ℕ} (hN : 0 < N) (hg₀ : 1 ≤ g₀) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hx : NoExcess ω) (hexp : ExpOK ω R) (hdel : DelOK ω L) (htk : TKOK ω L s₀)
    (hs₀ : ∀ s, s < s₀ → 6 * s ≤ R) (hcut : CutOK ω t) (htR : t ≤ R) (hts : t ≤ s₁)
    (hpar : ∀ h mm y x : ℕ, h * g₀ ≤ N * 3 → m * mm ≤ N * 3 → K * y ≤ 18 * (N * 3) →
      t ≤ 100 * (L + 6 * x + 108 * h) → k₀ ≤ x ∧ 2 * (L + 6 * mm + 6 * y) ≤ x)
    (hidem : ∀ x, e (e x) = e x) (hF : FoldKept ω e) (hbig : s₁ < (movedSet e).card) :
    ω ∈ lightBad N (g₀ * K ^ m) k₀ := by
  classical
  have hTK : ∀ S : Finset (Fin (N * 3)), S.Nonempty →
      ∃ k, k ∉ deleted (rv ω) ∧ Odd (rv ω k ∩ S).card := by
    intro S hS
    obtain ⟨u, hu⟩ := kept_trivialKernel hx hexp hdel htk hs₀ (fun _ => false) S hS
    exact ⟨u.1, u.2, hu⟩
  have hW := lt_card_fixSet hN hexp hidem hF hTK
  obtain ⟨p, hpi, hpf, h, mm, y, h1, h2, h3, h4, h5⟩ :=
    exists_light_of_retr hg₀ hK hm hidem hF hdel hcut (by omega) (by omega)
  obtain ⟨h6, h7⟩ := hpar h mm y _ h1 h2 h3 h4
  exact mem_filter.mpr ⟨mem_univ _, p, hpi, hpf, h6, by omega⟩

end RandomXor

end Redundancy
