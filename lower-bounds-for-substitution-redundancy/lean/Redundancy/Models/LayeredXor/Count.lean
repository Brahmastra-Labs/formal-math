import Redundancy.Models.LayeredXor.Deterministic

/-!
# Random 3-XOR systems: first moments

First moments in the random 3-XOR model: dense configurations, no excess, `5/3` expansion up to a
small linear radius, and few deleted triples. Used for Theorem 1.
-/

/-! ## Counting dense configurations

All counting is over the `(n!)^6` samples (`card_sample`); "probability"
is a count divided by `(n!)^6`.

* **One configuration** (`card_into_le`, `card_dense_le`). The samples in which a fixed set `E`
  of `j` positions reads only variables of a fixed `W` number at most `(n!)^6 (|W|/n)^{3j}`: in
  each layer the `3 j_ℓ` slots of `E` must go into `W` (swap injection,
  `Expanders.intoSet_card_le`), and the layers are independent. Summing over `W` of size `w`:
  `E` reads at most `w` variables in at most `C(n, w) (n!)^6 (w/n)^{3j}` samples.
* **The numeric bound** (`choose_mul_choose_le`): for `w + e = 2j`, `j ≥ 1`,
  `C(2n, j) C(n, w) (w/n)^{3j} ≤ 108^j (j/n)^e`. (Factorials via `k^k ≤ 3^k k!`.) -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

variable {N : ℕ}

theorem card_sample (N : ℕ) : Fintype.card (Sample N) = (N * 3).factorial ^ 6 := by
  simp [Fintype.card_perm]

/-! ### One configuration -/

/-- The slots of the positions of `E` in layer `ℓ`. -/
def layerSlots (E : Finset (Pos N)) (ℓ : Fin 6) : Finset (Fin (N * 3)) :=
  ((E.filter fun k => k.1 = ℓ) ×ˢ (univ : Finset (Fin 3))).image fun q => slot q.1.2 q.2

theorem card_layerSlots (E : Finset (Pos N)) (ℓ : Fin 6) :
    (layerSlots E ℓ).card = 3 * (E.filter fun k => k.1 = ℓ).card := by
  rw [layerSlots, Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, mul_comm]
  rintro ⟨⟨ℓ₁, t₁⟩, c₁⟩ h₁ ⟨⟨ℓ₂, t₂⟩, c₂⟩ h₂ h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
  obtain ⟨ht, hc⟩ := slot_inj.mp h
  simp only at ht hc h₁ h₂
  rw [h₁.1.2, h₂.1.2, ht, hc]

theorem sum_card_layerSlots (E : Finset (Pos N)) :
    ∑ ℓ, (layerSlots E ℓ).card = 3 * E.card := by
  simp only [card_layerSlots, ← Finset.mul_sum]
  congr 1
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
    (fun _ _ => Finset.mem_univ _)).symm

/-- **One configuration into one set.** -/
theorem card_into_le (hN : 0 < N) (E : Finset (Pos N)) (W : Finset (Fin (N * 3))) :
    ((univ.filter fun ω : Sample N => ∀ k ∈ E, rv ω k ⊆ W).card : ℝ) ≤
      ((N * 3).factorial : ℝ) ^ 6 * ((W.card : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
  classical
  have hsub : (univ.filter fun ω : Sample N => ∀ k ∈ E, rv ω k ⊆ W) ⊆
      Fintype.piFinset fun ℓ => Expanders.intoSet (layerSlots E ℓ) W := by
    intro ω hω
    have h := (Finset.mem_filter.mp hω).2
    refine Fintype.mem_piFinset.mpr fun ℓ => Expanders.mem_intoSet.mpr fun a ha => ?_
    obtain ⟨⟨k, c⟩, hkc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hk, -⟩ := Finset.mem_product.mp hkc
    obtain ⟨hkE, rfl⟩ := Finset.mem_filter.mp hk
    exact h k hkE (mem_rv.mpr ⟨c, rfl⟩)
  have h1 := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at h1
  have hpos : 0 < N * 3 := by omega
  calc ((univ.filter fun ω : Sample N => ∀ k ∈ E, rv ω k ⊆ W).card : ℝ)
      ≤ ((∏ ℓ, (Expanders.intoSet (layerSlots E ℓ) W).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∏ ℓ, ((Expanders.intoSet (layerSlots E ℓ) W).card : ℝ) := by push_cast; rfl
    _ ≤ ∏ ℓ : Fin 6, ((N * 3).factorial * ((W.card : ℝ) / (N * 3 : ℕ)) ^ (layerSlots E ℓ).card) :=
        Finset.prod_le_prod (fun _ _ => by positivity)
          (fun ℓ _ => Expanders.intoSet_card_le hpos _ _)
    _ = ((N * 3).factorial : ℝ) ^ 6 * ((W.card : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, sum_card_layerSlots]

/-- **One configuration on few variables.** The samples in which `E` reads at most `w ≤ n`
variables number at most `C(n, w) (n!)^6 (w/n)^{3|E|}`. -/
theorem card_dense_le (hN : 0 < N) (E : Finset (Pos N)) {w : ℕ} (hw : w ≤ N * 3) :
    ((univ.filter fun ω : Sample N => (E.biUnion (rv ω)).card ≤ w).card : ℝ) ≤
      ((N * 3).choose w : ℝ) * ((N * 3).factorial : ℝ) ^ 6 *
        ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
  classical
  have hsub : (univ.filter fun ω : Sample N => (E.biUnion (rv ω)).card ≤ w) ⊆
      ((univ : Finset (Fin (N * 3))).powersetCard w).biUnion fun W =>
        univ.filter fun ω : Sample N => ∀ k ∈ E, rv ω k ⊆ W := by
    intro ω hω
    have hd := (Finset.mem_filter.mp hω).2
    obtain ⟨W, hW, hWc⟩ := Finset.exists_superset_card_eq hd (by simpa using hw)
    refine Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hWc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk p hp => hW ?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc ((univ.filter fun ω : Sample N => (E.biUnion (rv ω)).card ≤ w).card : ℝ)
      ≤ ∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
          ((univ.filter fun ω : Sample N => ∀ k ∈ E, rv ω k ⊆ W).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
          ((N * 3).factorial : ℝ) ^ 6 * ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * E.card) := by
        refine Finset.sum_le_sum fun W hW => ?_
        have := card_into_le hN E W
        rwa [(Finset.mem_powersetCard.mp hW).2] at this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-! ### The numeric bound -/

theorem pow_le_three_pow_mul_factorial (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : Real.exp (k : ℝ) ≤ 3 ^ k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) k
  rw [div_le_iff₀ hf] at h1
  have : ((k ^ k : ℕ) : ℝ) ≤ ((3 ^ k * k.factorial : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

/-- **The numeric bound, in `ℕ`.** For `w + e = 2j`:
`C(2n, j) C(n, w) w^{3j} n^e ≤ 108^j j^e n^{3j}`. -/
theorem choose_mul_choose_le_nat {n j w e : ℕ} (hj : 1 ≤ j) (hwe : w + e = 2 * j) :
    (2 * n).choose j * n.choose w * w ^ (3 * j) * n ^ e ≤ 108 ^ j * j ^ e * n ^ (3 * j) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [zero_pow (by omega)]; simp
  set a := (2 * n).choose j
  set b := n.choose w
  have ha : j.factorial * a ≤ (2 * n) ^ j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hb : w.factorial * b ≤ n ^ w := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hjj := pow_le_three_pow_mul_factorial j
  have hww := pow_le_three_pow_mul_factorial w
  have hwj : w ^ (j + e) ≤ (2 * j) ^ (j + e) := Nat.pow_le_pow_left (by omega) _
  have h23 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) _
  have e3 : 3 * j = w + (j + e) := by omega
  have hpos : 0 < j ^ j * w ^ w := by positivity
  -- multiply the goal by `j^j w^w`
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc a * b * w ^ (3 * j) * n ^ e * (j ^ j * w ^ w)
      ≤ a * b * w ^ (3 * j) * n ^ e * (3 ^ j * j.factorial * (3 ^ w * w.factorial)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hjj hww)
    _ = 3 ^ j * 3 ^ w * (j.factorial * a) * (w.factorial * b) * w ^ (3 * j) * n ^ e := by ring
    _ ≤ 3 ^ j * 3 ^ w * (2 * n) ^ j * n ^ w * w ^ (3 * j) * n ^ e := by
        gcongr
    _ = 3 ^ j * 3 ^ w * 2 ^ j * w ^ w * w ^ (j + e) * n ^ (j + w + e) := by
        rw [e3, mul_pow, pow_add w, pow_add n, pow_add n]; ring
    _ ≤ 3 ^ j * 3 ^ w * 2 ^ j * w ^ w * (2 * j) ^ (j + e) * n ^ (j + w + e) := by gcongr
    _ = (3 ^ (j + w) * 2 ^ (2 * j) * 2 ^ e) * (j ^ (j + e) * w ^ w * n ^ (j + w + e)) := by
        rw [mul_pow, pow_add 2 j e, pow_add 3 j w]; ring
    _ ≤ (3 ^ (j + w) * 2 ^ (2 * j) * 3 ^ e) * (j ^ (j + e) * w ^ w * n ^ (j + w + e)) := by
        gcongr
    _ = 108 ^ j * j ^ e * n ^ (3 * j) * (j ^ j * w ^ w) := by
        have h108 : (108 : ℕ) ^ j = 2 ^ (2 * j) * 3 ^ (3 * j) := by
          rw [pow_mul, pow_mul, ← mul_pow]; norm_num
        have e3' : 3 * j = (j + w) + e := by omega
        rw [h108, e3', pow_add 3 (j + w) e, show j + w + e = 3 * j by omega, pow_add j j e]
        ring

/-- **The numeric bound, in `ℝ`.** -/
theorem choose_mul_choose_le {n j w e : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (hwe : w + e = 2 * j) :
    ((2 * n).choose j : ℝ) * (n.choose w : ℝ) * ((w : ℝ) / n) ^ (3 * j) ≤
      108 ^ j * ((j : ℝ) / n) ^ e := by
  have h := choose_mul_choose_le_nat (n := n) hj hwe
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (((2 * n).choose j * n.choose w * w ^ (3 * j) * n ^ e : ℕ) : ℝ) ≤
      ((108 ^ j * j ^ e * n ^ (3 * j) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr
  rw [div_pow, div_pow]
  have h1 : (0 : ℝ) < (n : ℝ) ^ (3 * j) := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) ^ e := by positivity
  rw [mul_div_assoc', div_le_iff₀ h1, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith [hr]

/-! ### No excess -/

open Classical in
/-- The samples with `j` positions reading at most `w` variables. -/
noncomputable def denseBad (N j w : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ∃ E : Finset (Pos N), E.card = j ∧ (E.biUnion (rv ω)).card ≤ w

/-- **All `j`-sets at once.** -/
theorem card_denseBad_le (hN : 0 < N) {j w e : ℕ} (hj : 1 ≤ j) (hwe : w + e = 2 * j)
    (hw : w ≤ N * 3) :
    ((denseBad N j w).card : ℝ) ≤ 108 ^ j * ((j : ℝ) / (N * 3 : ℕ)) ^ e *
      ((N * 3).factorial : ℝ) ^ 6 := by
  classical
  have hsub : denseBad N j w ⊆ ((univ : Finset (Pos N)).powersetCard j).biUnion fun E =>
      univ.filter fun ω : Sample N => (E.biUnion (rv ω)).card ≤ w := by
    intro ω hω
    obtain ⟨E, hE, hd⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hnum := choose_mul_choose_le (n := N * 3) (by omega) hj hwe
  have h6 : (2 * (N * 3)) = Fintype.card (Pos N) := by
    simp [Fintype.card_prod]; ring
  calc ((denseBad N j w).card : ℝ)
      ≤ ∑ E ∈ (univ : Finset (Pos N)).powersetCard j,
          ((univ.filter fun ω : Sample N => (E.biUnion (rv ω)).card ≤ w).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ E ∈ (univ : Finset (Pos N)).powersetCard j,
          ((N * 3).choose w : ℝ) * ((N * 3).factorial : ℝ) ^ 6 *
            ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * j) := by
        refine Finset.sum_le_sum fun E hE => ?_
        have := card_dense_le hN E hw
        rwa [(Finset.mem_powersetCard.mp hE).2] at this
    _ = ((2 * (N * 3)).choose j : ℝ) * ((N * 3).choose w : ℝ) *
          ((w : ℝ) / (N * 3 : ℕ)) ^ (3 * j) * ((N * 3).factorial : ℝ) ^ 6 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, ← h6, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        gcongr

/-! ### Expansion up to a small linear radius -/

/-- The largest number of variables that violates `5/3` expansion at `j` positions. -/
def expW (j : ℕ) : ℕ := (5 * j - 1) / 3

/-- The samples failing `5/3` expansion at some `5 ≤ j ≤ R`. -/
noncomputable def expBad (N R : ℕ) : Finset (Sample N) :=
  (Finset.Icc 5 R).biUnion fun j => denseBad N j (expW j)

theorem expOK_of_not_mem {ω : Sample N} {R : ℕ} (h : ω ∉ expBad N R) : ExpOK ω R := by
  classical
  intro F h5 hR
  by_contra hlt
  push Not at hlt
  refine h (Finset.mem_biUnion.mpr ⟨F.card, Finset.mem_Icc.mpr ⟨h5, hR⟩, ?_⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, F, rfl, ?_⟩
  unfold expW
  omega

theorem geom_sum_le (R : ℕ) : ∑ j ∈ Finset.Icc 5 R, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  calc ∑ j ∈ Finset.Icc 5 R, ((1 : ℝ) / 2) ^ j ≤ ∑ j ∈ Finset.range (R + 1), ((1 : ℝ) / 2) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (R + 1) := by positivity
        have e : ((1 : ℝ) / 2 - 1) = -(1 / 2) := by norm_num
        rw [e, div_neg, ← neg_div, neg_sub]
        linarith

/-- **`5/3` expansion up to `R`, except on `(n!)^6 / 108` samples**, once `216^3 R ≤ n`. -/
theorem card_expBad_le (hN : 0 < N) {R : ℕ} (hR : 216 ^ 3 * R ≤ N * 3) :
    ((expBad N R).card : ℝ) * 216 ≤ 2 * ((N * 3).factorial : ℝ) ^ 6 := by
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast (show 0 < N * 3 by omega)
  have hF : (0 : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 := by positivity
  have h1 := Finset.card_biUnion_le (s := Finset.Icc 5 R) (t := fun j => denseBad N j (expW j))
  have hterm : ∀ j ∈ Finset.Icc 5 R, ((denseBad N j (expW j)).card : ℝ) * 216 ≤
      ((1 : ℝ) / 2) ^ j * ((N * 3).factorial : ℝ) ^ 6 := by
    intro j hj
    obtain ⟨hj5, hjR⟩ := Finset.mem_Icc.mp hj
    have hw : expW j ≤ 2 * j := by unfold expW; omega
    have h3e : j + 1 ≤ 3 * (2 * j - expW j) := by unfold expW; omega
    have := card_denseBad_le hN (j := j) (w := expW j) (e := 2 * j - expW j) (by omega) (by omega)
      (by unfold expW; omega)
    set e := 2 * j - expW j
    have hjn : (j : ℝ) / (N * 3 : ℕ) ≤ (1 / 216) ^ 3 := by
      rw [div_le_iff₀ hn]
      have : ((216 ^ 3 * j : ℕ) : ℝ) ≤ ((N * 3 : ℕ) : ℝ) := by exact_mod_cast (by
        calc 216 ^ 3 * j ≤ 216 ^ 3 * R := Nat.mul_le_mul_left _ hjR
          _ ≤ N * 3 := hR)
      push_cast at this ⊢
      linarith
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / (N * 3 : ℕ) := by positivity
    have hpow : ((j : ℝ) / (N * 3 : ℕ)) ^ e ≤ (1 / 216) ^ (j + 1) := by
      calc ((j : ℝ) / (N * 3 : ℕ)) ^ e ≤ ((1 / 216) ^ 3) ^ e := pow_le_pow_left₀ hj0 hjn _
        _ = (1 / 216 : ℝ) ^ (3 * e) := by rw [← pow_mul]
        _ ≤ (1 / 216) ^ (j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3e
    calc ((denseBad N j (expW j)).card : ℝ) * 216
        ≤ 108 ^ j * ((j : ℝ) / (N * 3 : ℕ)) ^ e * ((N * 3).factorial : ℝ) ^ 6 * 216 := by
          gcongr
      _ ≤ 108 ^ j * (1 / 216) ^ (j + 1) * ((N * 3).factorial : ℝ) ^ 6 * 216 := by gcongr
      _ = ((1 : ℝ) / 2) ^ j * ((N * 3).factorial : ℝ) ^ 6 := by
          rw [pow_succ, show (108 : ℝ) ^ j * ((1 / 216) ^ j * (1 / 216)) =
            (108 * (1 / 216)) ^ j * (1 / 216) by rw [mul_pow]; ring]
          norm_num
          ring
  calc ((expBad N R).card : ℝ) * 216
      ≤ (∑ j ∈ Finset.Icc 5 R, ((denseBad N j (expW j)).card : ℝ)) * 216 := by
        gcongr
        exact_mod_cast h1
    _ = ∑ j ∈ Finset.Icc 5 R, ((denseBad N j (expW j)).card : ℝ) * 216 := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.Icc 5 R, ((1 : ℝ) / 2) ^ j * ((N * 3).factorial : ℝ) ^ 6 :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.Icc 5 R, ((1 : ℝ) / 2) ^ j) * ((N * 3).factorial : ℝ) ^ 6 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ((N * 3).factorial : ℝ) ^ 6 := by gcongr; exact geom_sum_le R

/-! ### Few deletions -/

/-- The deletion bound `L = 32 · 108^4` (kept irreducible). -/
irreducible_def delL : ℕ := 32 * 108 ^ 4

open Classical in
/-- The number of short configurations of a sample. -/
noncomputable def shortCount (ω : Sample N) : ℕ :=
  ((univ : Finset (Pos N)).powerset.filter (Short (rv ω))).card

open Classical in
theorem shortCount_le (ω : Sample N) :
    shortCount ω ≤ ∑ j ∈ Finset.Icc 1 4,
      (((univ : Finset (Pos N)).powersetCard j).filter fun E =>
        (E.biUnion (rv ω)).card ≤ 2 * j).card := by
  unfold shortCount
  have hsub : ((univ : Finset (Pos N)).powerset.filter (Short (rv ω))) ⊆
      (Finset.Icc 1 4).biUnion fun j => ((univ : Finset (Pos N)).powersetCard j).filter
        fun E => (E.biUnion (rv ω)).card ≤ 2 * j := by
    intro E hE
    obtain ⟨-, hne, h4, hs⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_Icc.mpr ⟨hne.card_pos, h4⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hs⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

open Classical in
/-- **The first moment of short configurations**: at most `4 · 108^4 (n!)^6`. -/
theorem sum_shortCount_le (hN : 0 < N) (h8 : 8 ≤ N * 3) :
    (∑ ω : Sample N, (shortCount ω : ℝ)) ≤ 4 * 108 ^ 4 * ((N * 3).factorial : ℝ) ^ 6 := by
  have hF : (0 : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 := by positivity
  have h6 : (2 * (N * 3)) = Fintype.card (Pos N) := by
    simp [Fintype.card_prod]; ring
  calc (∑ ω : Sample N, (shortCount ω : ℝ))
      ≤ ∑ ω : Sample N, ∑ j ∈ Finset.Icc 1 4, ((((univ : Finset (Pos N)).powersetCard j).filter
          fun E => (E.biUnion (rv ω)).card ≤ 2 * j).card : ℝ) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        exact_mod_cast shortCount_le ω
    _ = ∑ j ∈ Finset.Icc 1 4, ∑ E ∈ (univ : Finset (Pos N)).powersetCard j,
          ((univ.filter fun ω : Sample N => (E.biUnion (rv ω)).card ≤ 2 * j).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.card_filter]
        push_cast
        exact Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.Icc 1 4, ∑ _E ∈ (univ : Finset (Pos N)).powersetCard j,
          ((N * 3).choose (2 * j) : ℝ) * ((N * 3).factorial : ℝ) ^ 6 *
            (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun E hE => ?_
        have hj4 := (Finset.mem_Icc.mp hj).2
        have := card_dense_le hN E (w := 2 * j) (by omega)
        rwa [(Finset.mem_powersetCard.mp hE).2] at this
    _ = ∑ j ∈ Finset.Icc 1 4, ((2 * (N * 3)).choose j : ℝ) * ((N * 3).choose (2 * j) : ℝ) *
          (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) * ((N * 3).factorial : ℝ) ^ 6 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, ← h6, nsmul_eq_mul]
        ring
    _ ≤ ∑ _j ∈ Finset.Icc 1 4, (108 : ℝ) ^ 4 * ((N * 3).factorial : ℝ) ^ 6 := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hj1, hj4⟩ := Finset.mem_Icc.mp hj
        have := choose_mul_choose_le (n := N * 3) (w := 2 * j) (e := 0) (by omega) hj1 (by ring)
        rw [pow_zero, mul_one] at this
        have h108 : (108 : ℝ) ^ j ≤ 108 ^ 4 := pow_le_pow_right₀ (by norm_num) hj4
        calc ((2 * (N * 3)).choose j : ℝ) * ((N * 3).choose (2 * j) : ℝ) *
              (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) * ((N * 3).factorial : ℝ) ^ 6
            ≤ 108 ^ j * ((N * 3).factorial : ℝ) ^ 6 := by gcongr
          _ ≤ _ := by gcongr
    _ = _ := by simp; ring

open Classical in
/-- The samples with more than `delL` deletions. -/
noncomputable def delBad (N : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ¬ DelOK ω delL

/-- **Few deletions, except on an eighth of the samples** (Markov). -/
theorem card_delBad_le (hN : 0 < N) (h8 : 8 ≤ N * 3) :
    ((delBad N).card : ℝ) * 8 ≤ ((N * 3).factorial : ℝ) ^ 6 := by
  classical
  have hM : ((delBad N).card : ℝ) * (delL + 1 : ℕ) ≤ ∑ ω : Sample N, (shortCount ω : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    calc ∑ ω ∈ delBad N, ((1 : ℕ) : ℝ) * (delL + 1 : ℕ)
        ≤ ∑ ω ∈ delBad N, (shortCount ω : ℝ) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have h := (Finset.mem_filter.mp hω).2
          unfold DelOK at h
          have h2 := card_deleted_le_short (V := rv ω)
          have : delL + 1 ≤ shortCount ω := by
            unfold shortCount
            exact lt_of_lt_of_le (not_le.mp h) h2
          push_cast
          have : ((delL + 1 : ℕ) : ℝ) ≤ (shortCount ω : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  have h2 := sum_shortCount_le hN h8
  have hL : ((delL + 1 : ℕ) : ℝ) = 32 * 108 ^ 4 + 1 := by rw [delL_def]; push_cast; ring
  rw [hL] at hM
  have hF : (0 : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 := by positivity
  have hc : (0 : ℝ) ≤ ((delBad N).card : ℝ) := by positivity
  nlinarith

end RandomXor

end Redundancy
