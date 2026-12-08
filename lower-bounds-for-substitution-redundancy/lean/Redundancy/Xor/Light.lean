import Redundancy.Xor.LightDef

/-!
# Light partial maps

A partial fold of the kept triples with many light moved variables puts the sample in the light
event. Used for Theorem 1.
-/

/-! ## Partial folds: from light moved variables to the light partial event

A *partial fold* (`PartialFold ω p C B`) is the normal form of case (b2)
() read on the sample: a map `p` of the variables, a set `C` of variables fixed by `p` (the
constants) and a set `B` (the variables near the exempt set), such that

* a kept position without a variable of `C` is sent by `p` onto a position;
* in a kept position with a variable of `C`, either every other variable has a partner in the
  position with the same image, or every other variable is sent into `B`.

The *identity part* is `fixSet p ∖ C`. A moved variable is *light at `g`* when the fibre of its
image has at most `g` variables (`lightMoved`).

* `PartialFold.cross_subset`, `PartialFold.cut`: a kept position crossing the identity part
  holds a light moved variable, or is within one position of a heavy target, or reads `B`. With
  the cut event at `t` and `t ≤ |I| ≤ n − t`:
  `t ≤ 100 (L + 6 |X_g| + 108 · #heavy + 6 |B|)`.
* `card_image_nonconst_le`: the images of the variables outside `C` number at most
  `|I| + #heavy + |X_g|`.
* `PartialFold.mem_lightPartialBad`: at a closed scale (`exists_small_window`), the
  restriction of `p` to the light variables has fibres of at most `g₀ K^m + 1` variables and
  explains all but `L + 6 n/m + 108 n/K + 6 g |B|` of the at least `2 |X|` positions meeting
  `X`; so the sample is in `LightPartialBad`. -/

namespace Redundancy

namespace RandomXor

open Finset

variable {N : ℕ}

/-- **A partial fold** of the kept positions: `p` fixes `C`; kept positions missing `C` are
sent onto positions; in a kept position meeting `C`, the variables outside `C` are paired by
their images, or all sent into `B`. -/
structure PartialFold (ω : Sample N) (p : Fin (N * 3) → Fin (N * 3))
    (C B : Finset (Fin (N * 3))) : Prop where
  fixC : ∀ c ∈ C, p c = c
  onto : ∀ k, k ∉ deleted (rv ω) → Disjoint (rv ω k) C → ∃ k', rv ω k' = (rv ω k).image p
  fold : ∀ k, k ∉ deleted (rv ω) → ¬ Disjoint (rv ω k) C →
    (∀ x ∈ rv ω k, x ∉ C → ∃ x' ∈ rv ω k, x' ≠ x ∧ x' ∉ C ∧ p x' = p x) ∨
      ∀ x ∈ rv ω k, x ∉ C → p x ∈ B

/-- The fibres of the restriction to the light variables have at most `g + 1` variables. -/
theorem card_fibre_restr_le_succ (p : Fin (N * 3) → Fin (N * 3)) (g : ℕ) (a : Fin (N * 3)) :
    (fibre (restr p (lightMoved p g)) a).card ≤ g + 1 := by
  classical
  by_cases h : ∃ x ∈ lightMoved p g, p x = a
  · obtain ⟨x, hx, rfl⟩ := h
    have hsub : fibre (restr p (lightMoved p g)) (p x) ⊆ insert (p x) (fibre p (p x)) := by
      intro y hy
      have hy' := (mem_filter.mp hy).2
      unfold restr at hy'
      split_ifs at hy' with h1
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hy'⟩)
      · exact mem_insert.mpr (Or.inl hy')
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    have h2 := (mem_filter.mp hx).2.2
    omega
  · push Not at h
    refine (card_le_card (t := {a}) fun y hy => ?_).trans (by rw [card_singleton]; omega)
    have hy' := (mem_filter.mp hy).2
    unfold restr at hy'
    split_ifs at hy' with h1
    · exact absurd hy' (h y h1)
    · exact mem_singleton.mpr hy'

/-- The images of the variables outside `C`: identity part, heavy targets, images of light
variables. -/
theorem card_image_nonconst_le (p : Fin (N * 3) → Fin (N * 3)) (C : Finset (Fin (N * 3)))
    (g : ℕ) :
    ((univ \ C).image p).card ≤
      (fixSet p \ C).card + (heavySet p g).card + (lightMoved p g).card := by
  classical
  have hsub : (univ \ C).image p ⊆
      (fixSet p \ C) ∪ heavySet p g ∪ (lightMoved p g).image p := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxC := (mem_sdiff.mp hx).2
    by_cases hf : p x = x
    · rw [hf]
      exact mem_union_left _ (mem_union_left _
        (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf⟩, hxC⟩))
    · by_cases hl : (fibre p (p x)).card ≤ g
      · exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _, hf, hl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, not_le.mp hl⟩))
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le (fixSet p \ C) (heavySet p g)
  have h3 := card_image_le (s := lightMoved p g) (f := p)
  omega

section Fold

variable {ω : Sample N} {p : Fin (N * 3) → Fin (N * 3)} {C B : Finset (Fin (N * 3))}

/-- **A kept position crossing the identity part** holds a light moved variable, or is within
one position of a heavy target, or reads `B`. -/
theorem PartialFold.cross_subset (hP : PartialFold ω p C B) (g : ℕ) {k : Pos N}
    (hd : k ∉ deleted (rv ω)) {i z : Fin (N * 3)} (hi : i ∈ rv ω k) (hip : p i = i)
    (hiC : i ∉ C) (hz : z ∈ rv ω k) (hzI : z ∈ C ∨ p z ≠ z) :
    k ∈ meetSet ω (lightMoved p g) ∪ meetSet ω (spanSet ω (heavySet p g)) ∪ meetSet ω B := by
  classical
  by_cases hC : Disjoint (rv ω k) C
  · obtain ⟨k', hrv⟩ := hP.onto k hd hC
    have hzm : p z ≠ z := by
      rcases hzI with h | h
      · exact absurd h (disjoint_left.mp hC hz)
      · exact h
    by_cases hl : (fibre p (p z)).card ≤ g
    · exact mem_union_left _ (mem_union_left _
        (mem_meetSet.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, hzm, hl⟩⟩))
    · refine mem_union_left _ (mem_union_right _
        (mem_meetSet.mpr ⟨i, hi, mem_spanSet.mpr ⟨k', ?_, p z, ?_, ?_⟩⟩))
      · rw [hrv]; exact mem_image.mpr ⟨i, hi, hip⟩
      · rw [hrv]; exact mem_image_of_mem p hz
      · exact mem_filter.mpr ⟨mem_univ _, not_le.mp hl⟩
  · rcases hP.fold k hd hC with h1 | h2
    · obtain ⟨x', hx', hne, -, he⟩ := h1 i hi hiC
      rw [hip] at he
      have hxm : p x' ≠ x' := by rw [he]; exact hne.symm
      by_cases hl : (fibre p (p x')).card ≤ g
      · exact mem_union_left _ (mem_union_left _
          (mem_meetSet.mpr ⟨x', hx', mem_filter.mpr ⟨mem_univ _, hxm, hl⟩⟩))
      · refine mem_union_left _ (mem_union_right _ (mem_meetSet.mpr ⟨i, hi,
          mem_spanSet.mpr ⟨k, hi, i, hi, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩))
        rw [he] at hl
        exact not_le.mp hl
    · refine mem_union_right _ (mem_meetSet.mpr ⟨i, hi, ?_⟩)
      have h := h2 i hi hiC
      rwa [hip] at h

/-- **The cut bound.** With the cut event at `t`, an identity part of at least `t` variables
missing at least `t` variables forces light moved variables, heavy targets or a large `B`. -/
theorem PartialFold.cut (hP : PartialFold ω p C B) {L t : ℕ}
    (hdel : (deleted (rv ω)).card ≤ L) (hcut : CutOK ω t) (hI : t ≤ (fixSet p \ C).card)
    (hI' : t + (fixSet p \ C).card ≤ N * 3) (g : ℕ) :
    t ≤ 100 * (L + 6 * (lightMoved p g).card + 108 * (heavySet p g).card + 6 * B.card) := by
  classical
  have hcross : ∃ Cr : Finset (Pos N), t ≤ 100 * Cr.card ∧
      ∀ k ∈ Cr, ∃ i ∈ rv ω k, i ∈ fixSet p \ C ∧ ∃ z ∈ rv ω k, z ∉ fixSet p \ C := by
    by_cases h2 : 2 * (fixSet p \ C).card ≤ N * 3
    · refine ⟨crossRaw ω (fixSet p \ C), hI.trans (hcut _ hI h2), fun k hk => ?_⟩
      obtain ⟨⟨x, hx⟩, hns⟩ := (mem_filter.mp hk).2
      obtain ⟨w, hw, hwn⟩ := not_subset.mp hns
      exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2, w, hw, hwn⟩
    · have hc := card_sdiff_add_card_eq_card (subset_univ (fixSet p \ C))
      rw [card_univ, Fintype.card_fin] at hc
      refine ⟨crossRaw ω (univ \ (fixSet p \ C)), ?_, fun k hk => ?_⟩
      · have h := hcut (univ \ (fixSet p \ C)) (by omega) (by omega)
        omega
      · obtain ⟨⟨z, hz⟩, hns⟩ := (mem_filter.mp hk).2
        obtain ⟨i, hi, hin⟩ := not_subset.mp hns
        refine ⟨i, hi, ?_, z, (mem_inter.mp hz).1, (mem_sdiff.mp (mem_inter.mp hz).2).2⟩
        by_contra h
        exact hin (mem_sdiff.mpr ⟨mem_univ _, h⟩)
  obtain ⟨Cr, hCt, hCr⟩ := hcross
  have hsub : Cr ⊆ deleted (rv ω) ∪ (meetSet ω (lightMoved p g) ∪
      meetSet ω (spanSet ω (heavySet p g)) ∪ meetSet ω B) := by
    intro k hk
    by_cases hd : k ∈ deleted (rv ω)
    · exact mem_union_left _ hd
    obtain ⟨i, hi, hiI, z, hz, hzI⟩ := hCr k hk
    obtain ⟨hif, hiC⟩ := mem_sdiff.mp hiI
    refine mem_union_right _ (hP.cross_subset g hd hi (mem_filter.mp hif).2 hiC hz ?_)
    by_contra hcon
    push Not at hcon
    exact hzI (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcon.2⟩, hcon.1⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le (meetSet ω (lightMoved p g) ∪ meetSet ω (spanSet ω (heavySet p g)))
    (meetSet ω B)
  have h3 := card_union_le (meetSet ω (lightMoved p g)) (meetSet ω (spanSet ω (heavySet p g)))
  have h4 := card_meetSet_le ω (lightMoved p g)
  have h5 := card_meetSet_le ω (spanSet ω (heavySet p g))
  have h6 := card_spanSet_le ω (heavySet p g)
  have h7 := card_meetSet_le ω B
  omega

/-- **A position meeting the light variables** is explained by the restriction, or is deleted,
or meets the window, or holds a light variable sent within one position of a heavier target, or
holds a light variable sent into `B`. -/
theorem PartialFold.meet_subset (hP : PartialFold ω p C B) (g g' : ℕ) {k : Pos N}
    (hk : k ∈ meetSet ω (lightMoved p g)) :
    k ∈ explSet ω (restr p (lightMoved p g)) ∪ deleted (rv ω) ∪
          meetSet ω (lightMoved p g' \ lightMoved p g) ∪
        meetSet ω (lightIn p (spanSet ω (heavySet p g')) g) ∪
      meetSet ω (lightIn p B g) := by
  classical
  by_cases hd : k ∈ deleted (rv ω)
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hd)))
  obtain ⟨x, hx, hxX⟩ := mem_meetSet.mp hk
  have hmeet : (rv ω k ∩ movedSet (restr p (lightMoved p g))).Nonempty :=
    ⟨x, mem_inter.mpr ⟨hx, by rw [movedSet_restr]; exact hxX⟩⟩
  have hxm : p x ≠ x := (mem_filter.mp hxX).2.1
  have hxl : (fibre p (p x)).card ≤ g := (mem_filter.mp hxX).2.2
  by_cases hC : Disjoint (rv ω k) C
  · obtain ⟨k', hrv⟩ := hP.onto k hd hC
    by_cases hall : ∀ y ∈ rv ω k, p y ≠ y → y ∈ lightMoved p g
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_explSet.mpr (Or.inl (mem_hitSet.mpr ⟨hmeet, k', ?_⟩))))))
      rw [hrv]
      refine image_congr fun y hy => ?_
      unfold restr
      by_cases hyX : y ∈ lightMoved p g
      · rw [if_pos hyX]
      · rw [if_neg hyX]
        by_contra hne
        exact hyX (hall y hy hne)
    · push Not at hall
      obtain ⟨y, hy, hym, hyX⟩ := hall
      by_cases hy' : y ∈ lightMoved p g'
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_meetSet.mpr ⟨y, hy, mem_sdiff.mpr ⟨hy', hyX⟩⟩)))
      · have hheavy : p y ∈ heavySet p g' := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hle
          exact hy' (mem_filter.mpr ⟨mem_univ _, hym, not_lt.mp hle⟩)
        refine mem_union_left _ (mem_union_right _ (mem_meetSet.mpr ⟨x, hx,
          mem_filter.mpr ⟨mem_univ _, mem_spanSet.mpr ⟨k', ?_, p y, ?_, hheavy⟩, hxl⟩⟩))
        · rw [hrv]; exact mem_image_of_mem p hx
        · rw [hrv]; exact mem_image_of_mem p hy
  · have hxC : x ∉ C := fun h => hxm (hP.fixC x h)
    rcases hP.fold k hd hC with h1 | h2
    · obtain ⟨x', hx', hne, -, he⟩ := h1 x hx hxC
      refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_explSet.mpr (Or.inr (mem_foldSet.mpr ⟨hmeet, x, hx, x', hx', hne.symm, ?_⟩))))))
      have e1 : restr p (lightMoved p g) x = p x := by
        unfold restr
        rw [if_pos hxX]
      have e2 : restr p (lightMoved p g) x' = p x := by
        unfold restr
        by_cases hx'X : x' ∈ lightMoved p g
        · rw [if_pos hx'X, he]
        · rw [if_neg hx'X]
          by_contra hne'
          refine hx'X (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
          · rw [he]
            exact fun h => hne' h.symm
          · rw [he]
            exact hxl
      rw [e1, e2]
    · exact mem_union_right _ (mem_meetSet.mpr ⟨x, hx,
        mem_filter.mpr ⟨mem_univ _, h2 x hx hxC, hxl⟩⟩)

/-- **Many light moved variables put the sample in the light partial event.** -/
theorem PartialFold.mem_lightPartialBad (hP : PartialFold ω p C B) {L g₀ K m k₀ x₀ bB : ℕ}
    (hK : 1 ≤ K) (hm : 1 ≤ m) (hdel : (deleted (rv ω)).card ≤ L)
    (hB : B.card * (g₀ * K ^ m) ≤ bB) (hx₀ : x₀ ≤ (lightMoved p g₀).card)
    (hpar : ∀ mm y x : ℕ, m * mm ≤ N * 3 → K * y ≤ 18 * (N * 3) → x₀ ≤ x →
      k₀ ≤ x ∧ 4 * (L + 6 * mm + 6 * y + 6 * bB) ≤ x) :
    ω ∈ LightPartialBad N (g₀ * K ^ m + 1) k₀ := by
  classical
  have hK0 : 0 < K := by omega
  obtain ⟨i, him, hwin⟩ := exists_small_window (fun i => lightMoved p (g₀ * K ^ i))
    (fun i => lightMoved_mono p (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK0 (Nat.le_succ i))))
    hm
  rw [Fintype.card_fin] at hwin
  have hgi : g₀ * K ^ i ≤ g₀ * K ^ m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK0 him.le)
  have hy : K * (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card ≤
      18 * (N * 3) := by
    have h1 := card_lightIn_le p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)
    have h2 := card_spanSet_le ω (heavySet p (g₀ * K ^ (i + 1)))
    have h3 := card_heavySet_mul_le p (g₀ * K ^ (i + 1))
    calc K * (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card
        ≤ K * ((spanSet ω (heavySet p (g₀ * K ^ (i + 1)))).card * (g₀ * K ^ i)) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ K * (18 * (heavySet p (g₀ * K ^ (i + 1))).card * (g₀ * K ^ i)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = 18 * ((heavySet p (g₀ * K ^ (i + 1))).card * (g₀ * K ^ (i + 1))) := by
          rw [pow_succ]; ring
      _ ≤ 18 * (N * 3) := Nat.mul_le_mul_left _ h3
  have hX0 : x₀ ≤ (lightMoved p (g₀ * K ^ i)).card :=
    hx₀.trans (card_le_card (lightMoved_mono p (Nat.le_mul_of_pos_right _ (pow_pos hK0 i))))
  obtain ⟨hk0, hbig⟩ := hpar
    (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)).card
    (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card
    (lightMoved p (g₀ * K ^ i)).card hwin hy hX0
  have hsub : meetSet ω (lightMoved p (g₀ * K ^ i)) ⊆
      explSet ω (restr p (lightMoved p (g₀ * K ^ i))) ∪ deleted (rv ω) ∪
            meetSet ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)) ∪
          meetSet ω (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)) ∪
        meetSet ω (lightIn p B (g₀ * K ^ i)) :=
    fun k hk => hP.meet_subset _ _ hk
  have h0 : 2 * (lightMoved p (g₀ * K ^ i)).card ≤
      (meetSet ω (lightMoved p (g₀ * K ^ i))).card := two_mul_card_le_meeting ω _
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le (explSet ω (restr p (lightMoved p (g₀ * K ^ i))) ∪ deleted (rv ω) ∪
      meetSet ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)))
    (meetSet ω (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)))
  have h3 := card_union_le (explSet ω (restr p (lightMoved p (g₀ * K ^ i))) ∪ deleted (rv ω))
    (meetSet ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)))
  have h4 := card_union_le (explSet ω (restr p (lightMoved p (g₀ * K ^ i)))) (deleted (rv ω))
  have h5 := card_meetSet_le ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i))
  have h6 := card_meetSet_le ω
    (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i))
  have h7 := card_meetSet_le ω (lightIn p B (g₀ * K ^ i))
  have h8 := card_lightIn_le p B (g₀ * K ^ i)
  have h9 : B.card * (g₀ * K ^ i) ≤ bB := (Nat.mul_le_mul_left _ hgi).trans hB
  refine RandomXor.mem_lightPartialBad.mpr ⟨restr p (lightMoved p (g₀ * K ^ i)), fun a =>
    (card_fibre_restr_le_succ p _ a).trans (by omega), ?_, ?_⟩
  · rw [movedSet_restr]
    exact hk0
  · rw [movedSet_restr]
    omega

end Fold

end RandomXor

end Redundancy
