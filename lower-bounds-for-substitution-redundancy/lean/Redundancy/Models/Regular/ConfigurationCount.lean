import Redundancy.Models.Regular.UniformConfiguration

/-!
# The configuration model: first moments

First moments in the configuration model: a fixed set of slots lands in a fixed set of copies, dense
configurations and small sets. Used for Theorem 2.
-/

/-! ## Counting dense configurations in the configuration model

All counting is over the `(6PN)!` samples (`card_csample`).

* `card_equivInto_mul`: among the bijections `α ≃ β` (`m` points each), those mapping a set `A`
  into a set `T` number at most `m! (|T|/m)^{|A|}` (transported from `Expanders.intoSet`). -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

variable {P N : ℕ}

/-! ### The pin lemma -/

theorem card_cslot (P N : ℕ) : Fintype.card (CSlot P N) = 6 * P * N := by
  simp [Fintype.card_prod]; ring

theorem card_cpoint (P N : ℕ) : Fintype.card (CPoint P N) = 6 * P * N := by
  simp [Fintype.card_prod]; ring

theorem card_csample (P N : ℕ) : Fintype.card (CSample P N) = (6 * P * N).factorial := by
  rw [Fintype.card_equiv (Fintype.equivOfCardEq ((card_cslot P N).trans (card_cpoint P N).symm)),
    card_cslot]

instance (P N : ℕ) : Nonempty (CSample P N) :=
  ⟨Fintype.equivOfCardEq ((card_cslot P N).trans (card_cpoint P N).symm)⟩

/-- **The pin lemma, in whole numbers**: bijections mapping `A` into `T`. -/
theorem card_equivInto_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {m : ℕ} (hα : Fintype.card α = m) (hβ : Fintype.card β = m)
    (A : Finset α) (T : Finset β) :
    (univ.filter fun e : α ≃ β => ∀ a ∈ A, e a ∈ T).card * m ^ A.card ≤
      T.card ^ A.card * m.factorial := by
  classical
  let ea : α ≃ Fin m := Fintype.equivFinOfCardEq hα
  let eb : β ≃ Fin m := Fintype.equivFinOfCardEq hβ
  have hinj : Function.Injective fun e : α ≃ β => (ea.symm.trans (e.trans eb) : Equiv.Perm (Fin m))
      := by
    intro e e' h
    ext a
    have := congrArg (fun p : Equiv.Perm (Fin m) => eb.symm (p (ea a))) h
    simpa using this
  have hsub : (univ.filter fun e : α ≃ β => ∀ a ∈ A, e a ∈ T).image
      (fun e : α ≃ β => (ea.symm.trans (e.trans eb) : Equiv.Perm (Fin m))) ⊆
      Expanders.intoSet (A.map ea.toEmbedding) (T.map eb.toEmbedding) := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    have he' := (mem_filter.mp he).2
    refine Expanders.mem_intoSet.mpr fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨e a, he' a ha, by simp⟩
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ hinj] at h1
  have h2 := Expanders.intoSet_card_mul (A.map ea.toEmbedding) (T.map eb.toEmbedding)
  rw [card_map, card_map] at h2
  exact (Nat.mul_le_mul_right _ h1).trans h2

/-- **One configuration into one set.** -/
theorem ccard_into_le (hP : 0 < P) (hN : 0 < N) (E : Finset (Fin (2 * P * N)))
    (W : Finset (Fin (N * 3))) :
    ((univ.filter fun ω : CSample P N => ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) ≤
      ((6 * P * N).factorial : ℝ) * ((W.card : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
  classical
  have hsub : (univ.filter fun ω : CSample P N => ∀ k ∈ E, crv ω k ⊆ W) ⊆
      univ.filter fun ω : CSample P N => ∀ a ∈ E ×ˢ (univ : Finset (Fin 3)),
        ω a ∈ W ×ˢ (univ : Finset (Bool × Fin P)) := by
    intro ω hω
    have h := (mem_filter.mp hω).2
    refine mem_filter.mpr ⟨mem_univ _, fun a ha => ?_⟩
    obtain ⟨hk, -⟩ := mem_product.mp ha
    exact mem_product.mpr ⟨h a.1 hk (mem_image.mpr ⟨a.2, mem_univ _, rfl⟩), mem_univ _⟩
  have h1 := card_le_card hsub
  have h2 := card_equivInto_mul (card_cslot P N) (card_cpoint P N)
    (E ×ˢ (univ : Finset (Fin 3))) (W ×ˢ (univ : Finset (Bool × Fin P)))
  have hA : (E ×ˢ (univ : Finset (Fin 3))).card = 3 * E.card := by
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  have hT : (W ×ˢ (univ : Finset (Bool × Fin P))).card = W.card * (2 * P) := by
    rw [card_product, card_univ]; simp [Fintype.card_prod]
  rw [hA, hT] at h2
  set c := (univ.filter fun ω : CSample P N => ∀ a ∈ E ×ˢ (univ : Finset (Fin 3)),
        ω a ∈ W ×ˢ (univ : Finset (Bool × Fin P))).card
  have h3 : ((c * (6 * P * N) ^ (3 * E.card) : ℕ) : ℝ) ≤
      (((W.card * (2 * P)) ^ (3 * E.card) * (6 * P * N).factorial : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h3
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (0 : ℝ) < (6 * (P : ℝ) * N) ^ (3 * E.card) := by positivity
  have hfrac : (W.card : ℝ) / (N * 3 : ℕ) = (W.card * (2 * P)) / (6 * P * N) := by
    push_cast; field_simp; ring
  calc ((univ.filter fun ω : CSample P N => ∀ k ∈ E, crv ω k ⊆ W).card : ℝ)
      ≤ (c : ℝ) := by exact_mod_cast h1
    _ ≤ ((6 * P * N).factorial : ℝ) * ((W.card : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
        rw [hfrac, div_pow, mul_div_assoc', le_div_iff₀ hpow]
        linarith

/-- **One configuration on few variables.** -/
theorem ccard_dense_le (hP : 0 < P) (hN : 0 < N) (E : Finset (Fin (2 * P * N))) {w : ℕ}
    (hw : w ≤ N * 3) :
    ((univ.filter fun ω : CSample P N => (E.biUnion (crv ω)).card ≤ w).card : ℝ) ≤
      ((N * 3).choose w : ℝ) * ((6 * P * N).factorial : ℝ) *
        ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
  classical
  have hsub : (univ.filter fun ω : CSample P N => (E.biUnion (crv ω)).card ≤ w) ⊆
      ((univ : Finset (Fin (N * 3))).powersetCard w).biUnion fun W =>
        univ.filter fun ω : CSample P N => ∀ k ∈ E, crv ω k ⊆ W := by
    intro ω hω
    have hd := (Finset.mem_filter.mp hω).2
    obtain ⟨W, hW, hWc⟩ := Finset.exists_superset_card_eq hd (by simpa using hw)
    refine Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hWc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk p hp => hW ?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc ((univ.filter fun ω : CSample P N => (E.biUnion (crv ω)).card ≤ w).card : ℝ)
      ≤ ∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
          ((univ.filter fun ω : CSample P N => ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
          ((6 * P * N).factorial : ℝ) * ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
        refine Finset.sum_le_sum fun W hW => ?_
        have := ccard_into_le hP hN E W
        rwa [(Finset.mem_powersetCard.mp hW).2] at this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-! ### All `j`-sets at once, and no excess -/

open Classical in
/-- The samples with `j` clauses reading at most `w` variables. -/
noncomputable def cdenseBad (P N j w : ℕ) : Finset (CSample P N) :=
  univ.filter fun π => ∃ E : Finset (Fin (2 * P * N)), E.card = j ∧ (E.biUnion (crv π)).card ≤ w

theorem ccard_denseBad_le (hP : 0 < P) (hN : 0 < N) {j w e : ℕ} (hj : 1 ≤ j) (hwe : w + e = 2 * j)
    (hw : w ≤ N * 3) :
    ((cdenseBad P N j w).card : ℝ) ≤ (54 * P) ^ j * ((j : ℝ) / (N * 3 : ℕ)) ^ e *
      ((6 * P * N).factorial : ℝ) := by
  classical
  have hsub : cdenseBad P N j w ⊆ ((univ : Finset (Fin (2 * P *
      N))).powersetCard j).biUnion fun E =>
      univ.filter fun π : CSample P N => (E.biUnion (crv π)).card ≤ w := by
    intro π hπ
    obtain ⟨E, hE, hd⟩ := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hnum := lchoose_mul_choose_le (P := P) hN hj hwe
  calc ((cdenseBad P N j w).card : ℝ)
      ≤ ∑ E ∈ (univ : Finset (Fin (2 * P * N))).powersetCard j,
          ((univ.filter fun π : CSample P N => (E.biUnion (crv π)).card ≤ w).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ E ∈ (univ : Finset (Fin (2 * P * N))).powersetCard j,
          ((N * 3).choose w : ℝ) * ((6 * P * N).factorial : ℝ) *
            ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * j) := by
        refine Finset.sum_le_sum fun E hE => ?_
        have := ccard_dense_le (P := P) hP hN E hw
        rwa [(Finset.mem_powersetCard.mp hE).2] at this
    _ = ((2 * P * N).choose j : ℝ) * ((N * 3).choose w : ℝ) *
          ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * j) * ((6 * P * N).factorial : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ _ := by gcongr

/-- No configuration of at most eight clauses has excess. -/
def CNoExcess (π : CSample P N) : Prop :=
  ∀ F : Finset (Fin (2 * P * N)), 1 ≤ F.card → F.card ≤ 8 → 2 * F.card ≤ (F.biUnion (crv π)).card

/-! ### Expansion up to a small linear radius -/

/-! ### Few deletions -/

open Classical in
/-- The number of short configurations of a tuple. -/
noncomputable def cshortCount (π : CSample P N) : ℕ :=
  ((univ : Finset (Fin (2 * P * N))).powerset.filter (Short (crv π))).card

open Classical in
theorem cshortCount_le (π : CSample P N) :
    cshortCount π ≤ ∑ j ∈ Finset.Icc 1 4,
      (((univ : Finset (Fin (2 * P * N))).powersetCard j).filter fun E =>
        (E.biUnion (crv π)).card ≤ 2 * j).card := by
  unfold cshortCount
  have hsub : ((univ : Finset (Fin (2 * P * N))).powerset.filter (Short (crv π))) ⊆
      (Finset.Icc 1 4).biUnion fun j => ((univ : Finset (Fin (2 * P * N))).powersetCard j).filter
        fun E => (E.biUnion (crv π)).card ≤ 2 * j := by
    intro E hE
    obtain ⟨-, hne, h4, hs⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_Icc.mpr ⟨hne.card_pos, h4⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hs⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

open Classical in
/-- **The first moment of short configurations**: at most `4 (54P)^4 (6PN)!`. -/
theorem sum_cshortCount_le (hN : 0 < N) (h8 : 8 ≤ N * 3) (hP : 1 ≤ P) :
    (∑ π : CSample P N, (cshortCount π : ℝ)) ≤
      4 * (54 * P) ^ 4 * ((6 * P * N).factorial : ℝ) := by
  have hF : (0 : ℝ) ≤ ((6 * P * N).factorial : ℝ) := by positivity
  have hP1 : (1 : ℝ) ≤ 54 * P := by
    have : (1 : ℝ) ≤ P := by exact_mod_cast hP
    linarith
  calc (∑ π : CSample P N, (cshortCount π : ℝ))
      ≤ ∑ π : CSample P N, ∑ j ∈ Finset.Icc 1 4,
          ((((univ : Finset (Fin (2 * P * N))).powersetCard j).filter
            fun E => (E.biUnion (crv π)).card ≤ 2 * j).card : ℝ) := by
        refine Finset.sum_le_sum fun π _ => ?_
        exact_mod_cast cshortCount_le π
    _ = ∑ j ∈ Finset.Icc 1 4, ∑ E ∈ (univ : Finset (Fin (2 * P * N))).powersetCard j,
          ((univ.filter fun π : CSample P N => (E.biUnion (crv π)).card ≤ 2 * j).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.card_filter]
        push_cast
        exact Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.Icc 1 4, ∑ _E ∈ (univ : Finset (Fin (2 * P * N))).powersetCard j,
          ((N * 3).choose (2 * j) : ℝ) * ((6 * P * N).factorial : ℝ) *
            (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun E hE => ?_
        have hj4 := (Finset.mem_Icc.mp hj).2
        have := ccard_dense_le (P := P) hP hN E (w := 2 * j) (by omega)
        rwa [(Finset.mem_powersetCard.mp hE).2] at this
    _ = ∑ j ∈ Finset.Icc 1 4, ((2 * P * N).choose j : ℝ) * ((N * 3).choose (2 * j) : ℝ) *
          (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) * ((6 * P * N).factorial : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        ring
    _ ≤ ∑ _j ∈ Finset.Icc 1 4, (54 * (P : ℝ)) ^ 4 * ((6 * P * N).factorial : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hj1, hj4⟩ := Finset.mem_Icc.mp hj
        have := lchoose_mul_choose_le (P := P) (w := 2 * j) (e := 0) hN hj1 (by ring)
        rw [pow_zero, mul_one] at this
        have h54 : (54 * (P : ℝ)) ^ j ≤ (54 * P) ^ 4 := pow_le_pow_right₀ hP1 hj4
        calc ((2 * P * N).choose j : ℝ) * ((N * 3).choose (2 * j) : ℝ) *
              (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) * ((6 * P * N).factorial : ℝ)
            ≤ (54 * P) ^ j * ((6 * P * N).factorial : ℝ) := by gcongr
          _ ≤ _ := by gcongr
    _ = _ := by simp; ring

open Classical in
/-- The samples with more than `D` deletions. -/
noncomputable def cdelBad (P N D : ℕ) : Finset (CSample P N) :=
  univ.filter fun π => D < (cdeleted π).card

/-- **Few deletions** (Markov): at most `4 (54P)^4 (6PN)! / (D + 1)` samples have more than
`D` deletions. -/
theorem ccard_delBad_le (hN : 0 < N) (h8 : 8 ≤ N * 3) (hP : 1 ≤ P) (D : ℕ) :
    ((cdelBad P N D).card : ℝ) * (D + 1) ≤ 4 * (54 * P) ^ 4 * ((6 * P * N).factorial : ℝ) := by
  classical
  have hM : ((cdelBad P N D).card : ℝ) * (D + 1) ≤ ∑ π : CSample P N, (cshortCount π : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    calc ∑ π ∈ cdelBad P N D, ((1 : ℕ) : ℝ) * (D + 1)
        ≤ ∑ π ∈ cdelBad P N D, (cshortCount π : ℝ) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have h := (Finset.mem_filter.mp hπ).2
          have h2 := card_deleted_le_short (V := crv π)
          have : D + 1 ≤ cshortCount π := by
            unfold cshortCount
            exact lt_of_lt_of_le h h2
          have : ((D + 1 : ℕ) : ℝ) ≤ (cshortCount π : ℝ) := by exact_mod_cast this
          push_cast at this ⊢
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  exact hM.trans (sum_cshortCount_le hN h8 hP)

end Regular

end Redundancy
