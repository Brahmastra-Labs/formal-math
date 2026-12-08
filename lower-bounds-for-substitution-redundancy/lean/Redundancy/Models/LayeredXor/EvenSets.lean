import Redundancy.Models.LayeredXor.Count
import Redundancy.Models.LayeredXor.Ratio

/-!
# Random 3-XOR systems: large even sets

The first moment of large even sets with exceptions, summed over all variable sets of a given size
and all small sets of exceptional triples. Used for Theorem 1.
-/

/-! ## Large even sets are rare

`tkBad N L s₀` is the set of samples with a variable set `S`, `|S| ≥ s₀`, and
a set `O` of at most `L` positions such that every position outside `O` reads `S` evenly
(`TKOK` fails). For fixed `S`, `O` the six layers are independent and each is bounded ; there are at
most `(L + 1)(6N)^L` sets `O`; for each size `s` there are `C(n, s)` sets
`S`, and `C(n, s) G(s/n)^{3s} ≤ (6/7)^s` (`choose_mul_Gf_pow_le`, the polynomial inequality
`θ²(1 − θ)³ ≤ 1/28` on `[0, 1/2]`, and `C(n, s) ≤ 2^{2s}` above `n/2`). So (`card_tkBad_le`)

  `|tkBad N L s₀| ≤ (n!)^6 · 7 (L + 1)(6N)^L (layerConst L · (N + 1))^6 / G(θ₀)^{9L + 3} ·
    (6/7)^{s₀}`

whenever `θ₀ n ≤ s₀`, `0 < θ₀`, `3L + 1 ≤ s₀` and `12 L + 8 ≤ N`. For `s₀` linear in `N` the
right side is `(n!)^6` times a polynomial in `N` times `(6/7)^{s₀}`, which tends to zero. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

variable {N : ℕ}

/-! ### The binomial against `G` -/

theorem poly_le (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : θ ^ 2 * (1 - θ) ^ 3 ≤ 1 / 28 := by
  have hq : 0 ≤ θ ^ 3 - 11 / 5 * θ ^ 2 + 27 / 25 * θ + 27 / 125 := by
    have : 0 ≤ θ ^ 2 - 11 / 5 * θ + 27 / 25 := by nlinarith
    nlinarith [mul_nonneg h0 this]
  have key : 108 / 3125 - θ ^ 2 * (1 - θ) ^ 3 =
      (θ - 2 / 5) ^ 2 * (θ ^ 3 - 11 / 5 * θ ^ 2 + 27 / 25 * θ + 27 / 125) := by ring
  nlinarith [mul_nonneg (sq_nonneg (θ - 2 / 5)) hq]

theorem choose_le_three_div_pow {n s : ℕ} (hs : 1 ≤ s) :
    (n.choose s : ℝ) ≤ (3 * n / s : ℝ) ^ s := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) s n
  have h2 := pow_le_three_pow_mul_factorial s
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have h2' : (s : ℝ) ^ s ≤ 3 ^ s * s.factorial := by exact_mod_cast h2
  refine h1.trans ?_
  rw [div_pow, mul_pow, div_le_div_iff₀ hf (by positivity)]
  have : (0 : ℝ) ≤ (n : ℝ) ^ s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2' this]

/-- **`C(n, s) G(s/n)^{3s} ≤ (6/7)^s`.** -/
theorem choose_mul_Gf_pow_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (n.choose s : ℝ) * Gf ((s : ℝ) / n) ^ (3 * s) ≤ (6 / 7) ^ s := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set θ := (s : ℝ) / n
  have hθ0 : 0 ≤ θ := by positivity
  by_cases hθ : θ ≤ 1 / 2
  · have hG : Gf θ = 2 * θ * (1 - θ) := by unfold Gf; rw [min_eq_left hθ]
    rw [hG]
    have h1 := choose_le_three_div_pow (n := n) hs
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs
    have e : (3 * n / s : ℝ) = 3 / θ := by
      simp only [θ]; field_simp
    rw [e] at h1
    have hθp : 0 < θ := by positivity
    calc (n.choose s : ℝ) * (2 * θ * (1 - θ)) ^ (3 * s)
        ≤ (3 / θ) ^ s * (2 * θ * (1 - θ)) ^ (3 * s) := by
          gcongr
          have : 0 ≤ 1 - θ := by linarith
          positivity
      _ = (24 * θ ^ 2 * (1 - θ) ^ 3) ^ s := by
          rw [pow_mul, ← mul_pow]
          congr 1
          field_simp
          ring
      _ ≤ (6 / 7) ^ s := by
          gcongr
          · have : 0 ≤ 1 - θ := by linarith
            positivity
          · nlinarith [poly_le θ hθ0 hθ]
  · push Not at hθ
    have hG : Gf θ = 1 / 2 := by
      unfold Gf; rw [min_eq_right hθ.le]; norm_num
    rw [hG]
    have h2s : n < 2 * s := by
      have : (n : ℝ) < 2 * s := by
        have := hθ
        simp only [θ] at this
        rw [lt_div_iff₀ hn] at this
        linarith
      exact_mod_cast this
    have hc : (n.choose s : ℝ) ≤ 4 ^ s := by
      have h1 : n.choose s ≤ 2 ^ n := Nat.choose_le_two_pow n s
      have h2 : 2 ^ n ≤ 4 ^ s := by
        rw [show (4 : ℕ) ^ s = 2 ^ (2 * s) by rw [pow_mul]; norm_num]
        exact Nat.pow_le_pow_right (by norm_num) h2s.le
      exact_mod_cast h1.trans h2
    calc (n.choose s : ℝ) * (1 / 2) ^ (3 * s) ≤ 4 ^ s * (1 / 2) ^ (3 * s) := by gcongr
      _ = (1 / 2) ^ s := by
          rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ (6 / 7) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s

/-! ### The bad samples -/

open Classical in
/-- The samples failing `TKOK`. -/
noncomputable def tkBad (N L s₀ : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ¬ TKOK ω L s₀

/-- The triples of layer `ℓ` in `O`. -/
def layerPart (O : Finset (Pos N)) (ℓ : Fin 6) : Finset (Fin N) := univ.filter fun t => (ℓ, t) ∈ O

theorem card_layerPart_le (O : Finset (Pos N)) (ℓ : Fin 6) : (layerPart O ℓ).card ≤ O.card := by
  have : (layerPart O ℓ).card = ((layerPart O ℓ).map ⟨fun t => (ℓ, t), fun a b h =>
      (Prod.mk.inj h).2⟩).card := (Finset.card_map _).symm
  rw [this]
  refine Finset.card_le_card fun k hk => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hk
  exact (Finset.mem_filter.mp ht).2

open Classical in
/-- The samples in which every position outside `O` reads `S` evenly. -/
noncomputable def evenOff (S : Finset (Fin (N * 3))) (O : Finset (Pos N)) : Finset (Sample N) :=
  univ.filter fun ω => ∀ k, k ∉ O → Even (rv ω k ∩ S).card

theorem evenOff_subset (S : Finset (Fin (N * 3))) (O : Finset (Pos N)) :
    evenOff S O ⊆ Fintype.piFinset fun ℓ =>
      univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatEven (layerPart O ℓ) (pre π S) := by
  intro ω hω
  have h := (Finset.mem_filter.mp hω).2
  refine Fintype.mem_piFinset.mpr fun ℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro t ht
  have hk : (ℓ, t) ∉ O := fun h' => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have := h (ℓ, t) hk
  rw [card_rv_inter] at this
  convert this using 2
  ext c
  simp only [corners, pre, sw, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩

/-- **Fixed `S` and `O`.** -/
theorem card_evenOff_le (S : Finset (Fin (N * 3))) (O : Finset (Pos N)) {L : ℕ}
    (hO : O.card ≤ L) (hN : 12 * L + 8 ≤ N) :
    ((evenOff S O).card : ℝ) ≤ (((N * 3).factorial : ℝ) * (layerConst L : ℝ) * ((N : ℝ) + 1)) ^ 6 *
      Gf ((S.card : ℝ) / (N * 3 : ℕ)) ^ (6 * ((S.card - 3 * L) / 2)) := by
  classical
  set x := (S.card : ℝ) / (N * 3 : ℕ)
  have hx : 0 ≤ x := by positivity
  have hG0 : 0 ≤ Gf x := Gf_nonneg hx
  have hG1 : Gf x ≤ 1 := Gf_le_one x
  have h1 := Finset.card_le_card (evenOff_subset S O)
  rw [Fintype.card_piFinset] at h1
  have hlayer : ∀ ℓ : Fin 6, ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
      PatEven (layerPart O ℓ) (pre π S)).card : ℝ) ≤
      ((N * 3).factorial : ℝ) * (layerConst L : ℝ) * ((N : ℝ) + 1) *
        Gf x ^ ((S.card - 3 * L) / 2) := by
    intro ℓ
    have ho := (card_layerPart_le O ℓ).trans hO
    have h := card_layerEven_le S (layerPart O ℓ) (by omega)
    refine h.trans ?_
    have hc : (layerConst (layerPart O ℓ).card : ℝ) ≤ layerConst L := by
      exact_mod_cast layerConst_mono ho
    have hp : Gf x ^ ((S.card - 3 * (layerPart O ℓ).card) / 2) ≤
        Gf x ^ ((S.card - 3 * L) / 2) :=
      pow_le_pow_of_le_one hG0 hG1 (Nat.div_le_div_right (by omega))
    gcongr
  calc ((evenOff S O).card : ℝ)
      ≤ ((∏ ℓ : Fin 6, (univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
          PatEven (layerPart O ℓ) (pre π S)).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∏ ℓ : Fin 6, ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
          PatEven (layerPart O ℓ) (pre π S)).card : ℝ) := by push_cast; rfl
    _ ≤ ∏ _ℓ : Fin 6, ((N * 3).factorial : ℝ) * (layerConst L : ℝ) * ((N : ℝ) + 1) *
          Gf x ^ ((S.card - 3 * L) / 2) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun ℓ _ => hlayer ℓ)
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_mul]
        ring

/-- The exceptional sets. -/
noncomputable def smallSets (N L : ℕ) : Finset (Finset (Pos N)) :=
  (Finset.range (L + 1)).biUnion fun o => (univ : Finset (Pos N)).powersetCard o

theorem card_smallSets_le (hN : 0 < N) (L : ℕ) :
    ((smallSets N L).card : ℝ) ≤ (L + 1) * (6 * N : ℝ) ^ L := by
  have h1 := Finset.card_biUnion_le (s := Finset.range (L + 1))
    (t := fun o => (univ : Finset (Pos N)).powersetCard o)
  have hm : Fintype.card (Pos N) = 6 * N := by simp [Fintype.card_prod]
  have h2 : ∀ o ∈ Finset.range (L + 1),
      ((univ : Finset (Pos N)).powersetCard o).card ≤ (6 * N) ^ L := by
    intro o ho
    rw [Finset.card_powersetCard, Finset.card_univ, hm]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega)
      (by have := Finset.mem_range.mp ho; omega))
  have h3 : (smallSets N L).card ≤ (L + 1) * (6 * N) ^ L := by
    refine h1.trans ?_
    calc ∑ o ∈ Finset.range (L + 1), ((univ : Finset (Pos N)).powersetCard o).card
        ≤ ∑ _o ∈ Finset.range (L + 1), (6 * N) ^ L := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact_mod_cast h3

theorem tkBad_subset (N L s₀ : ℕ) :
    tkBad N L s₀ ⊆ (Finset.Icc s₀ (N * 3)).biUnion fun s =>
      ((univ : Finset (Fin (N * 3))).powersetCard s).biUnion fun S =>
        (smallSets N L).biUnion fun O => evenOff S O := by
  classical
  intro ω hω
  have h := (Finset.mem_filter.mp hω).2
  unfold TKOK at h
  push Not at h
  obtain ⟨S, hS, O, hO, hall⟩ := h
  have hSn : S.card ≤ N * 3 := (Finset.card_le_univ S).trans (by simp)
  refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS, hSn⟩,
    Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Finset.mem_biUnion.mpr ⟨O, ?_, ?_⟩⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨O.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
    have := hall k hk
    exact Nat.not_odd_iff_even.mp this

theorem geom_tail_le (a b : ℕ) : ∑ s ∈ Finset.Icc a b, ((6 : ℝ) / 7) ^ s ≤ 7 * (6 / 7) ^ a := by
  have e : Finset.Icc a b = (Finset.range (b + 1 - a)).map (addLeftEmbedding a) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨s - a, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [e, Finset.sum_map]
  simp only [addLeftEmbedding_apply, pow_add]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have hp : (0 : ℝ) ≤ (6 / 7) ^ (b + 1 - a) := by positivity
  have ha : (0 : ℝ) ≤ (6 / 7) ^ a := by positivity
  have h7 : (((6 : ℝ) / 7) ^ (b + 1 - a) - 1) / (6 / 7 - 1) ≤ 7 := by
    rw [show ((6 : ℝ) / 7 - 1) = -(1 / 7) by norm_num, div_neg, ← neg_div,
      div_le_iff₀ (by norm_num)]
    linarith
  nlinarith

/-- **The large-even-set first moment.** -/
theorem card_tkBad_le (hN0 : 0 < N) {L s₀ : ℕ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hs₀ : θ₀ * (N * 3 : ℕ) ≤ s₀) (hL : 3 * L + 1 ≤ s₀) (hN : 12 * L + 8 ≤ N) :
    ((tkBad N L s₀).card : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 *
      (7 * ((L + 1) * (6 * N : ℝ) ^ L) * ((layerConst L : ℝ) * ((N : ℝ) + 1)) ^ 6 /
        Gf θ₀ ^ (9 * L + 3)) * (6 / 7) ^ s₀ := by
  classical
  set n := N * 3 with hn_def
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast (show 0 < n by omega)
  have hθG : 0 < Gf θ₀ := by
    unfold Gf
    have h1 : 0 < min θ₀ (1 / 2) := lt_min hθ₀ (by norm_num)
    have h2 : min θ₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith
  set F := ((N * 3).factorial : ℝ)
  set W := (layerConst L : ℝ) * ((N : ℝ) + 1)
  set Om := (L + 1) * (6 * N : ℝ) ^ L
  have hOm : ((smallSets N L).card : ℝ) ≤ Om := card_smallSets_le hN0 L
  -- one term
  have hterm : ∀ s ∈ Finset.Icc s₀ n, ∀ S ∈ (univ : Finset (Fin n)).powersetCard s,
      ∑ O ∈ smallSets N L, ((evenOff S O).card : ℝ) ≤
        Om * ((F * W) ^ 6 / Gf θ₀ ^ (9 * L + 3)) * Gf ((s : ℝ) / n) ^ (3 * s) := by
    intro s hs S hS
    obtain ⟨hs0, hsn⟩ := Finset.mem_Icc.mp hs
    have hSc := (Finset.mem_powersetCard.mp hS).2
    set x := (s : ℝ) / n
    have hx0 : θ₀ ≤ x := by
      rw [le_div_iff₀ hn]
      have : (s₀ : ℝ) ≤ s := by exact_mod_cast hs0
      linarith
    have hGx : Gf θ₀ ≤ Gf x := Gf_mono hθ₀.le hx0
    have hGx0 : 0 < Gf x := lt_of_lt_of_le hθG hGx
    have hG1 : Gf x ≤ 1 := Gf_le_one x
    -- the exponent
    have hexp : 3 * s - (9 * L + 3) ≤ 6 * ((s - 3 * L) / 2) := by omega
    have hsplit : Gf x ^ (6 * ((s - 3 * L) / 2)) ≤ Gf x ^ (3 * s) / Gf θ₀ ^ (9 * L + 3) := by
      have h1 : Gf x ^ (6 * ((s - 3 * L) / 2)) ≤ Gf x ^ (3 * s - (9 * L + 3)) :=
        pow_le_pow_of_le_one hGx0.le hG1 hexp
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity)]
      calc Gf x ^ (3 * s - (9 * L + 3)) * Gf θ₀ ^ (9 * L + 3)
          ≤ Gf x ^ (3 * s - (9 * L + 3)) * Gf x ^ (9 * L + 3) := by gcongr
        _ = Gf x ^ (3 * s) := by rw [← pow_add]; congr 1; omega
    calc ∑ O ∈ smallSets N L, ((evenOff S O).card : ℝ)
        ≤ ∑ _O ∈ smallSets N L, (F * W) ^ 6 * Gf x ^ (6 * ((s - 3 * L) / 2)) := by
          refine Finset.sum_le_sum fun O hO => ?_
          have hOL : O.card ≤ L := by
            obtain ⟨o, ho, hOo⟩ := Finset.mem_biUnion.mp hO
            rw [(Finset.mem_powersetCard.mp hOo).2]
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)
          have := card_evenOff_le S O hOL hN
          rw [hSc] at this
          calc ((evenOff S O).card : ℝ) ≤ _ := this
            _ = (F * W) ^ 6 * Gf x ^ (6 * ((s - 3 * L) / 2)) := by
              simp only [F, W, x]; ring
      _ = ((smallSets N L).card : ℝ) * ((F * W) ^ 6 * Gf x ^ (6 * ((s - 3 * L) / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Om * ((F * W) ^ 6 * (Gf x ^ (3 * s) / Gf θ₀ ^ (9 * L + 3))) := by
          gcongr
      _ = _ := by ring
  have hsum := Finset.card_le_card (tkBad_subset N L s₀)
  have hb1 := Finset.card_biUnion_le (s := Finset.Icc s₀ n) (t := fun s =>
      ((univ : Finset (Fin n)).powersetCard s).biUnion fun S =>
        (smallSets N L).biUnion fun O => evenOff S O)
  have hK : 0 ≤ Om * ((F * W) ^ 6 / Gf θ₀ ^ (9 * L + 3)) := by positivity
  calc ((tkBad N L s₀).card : ℝ)
      ≤ ∑ s ∈ Finset.Icc s₀ n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard s,
          ∑ O ∈ smallSets N L, ((evenOff S O).card : ℝ) := by
        have : (tkBad N L s₀).card ≤ ∑ s ∈ Finset.Icc s₀ n,
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard s,
              ∑ O ∈ smallSets N L, (evenOff S O).card := by
          refine hsum.trans (hb1.trans (Finset.sum_le_sum fun s _ => ?_))
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ => ?_)
          exact Finset.card_biUnion_le
        exact_mod_cast this
    _ ≤ ∑ s ∈ Finset.Icc s₀ n, ∑ _S ∈ (univ : Finset (Fin n)).powersetCard s,
          Om * ((F * W) ^ 6 / Gf θ₀ ^ (9 * L + 3)) * Gf ((s : ℝ) / n) ^ (3 * s) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun S hS => hterm s hs S hS
    _ = ∑ s ∈ Finset.Icc s₀ n, Om * ((F * W) ^ 6 / Gf θ₀ ^ (9 * L + 3)) *
          ((n.choose s : ℝ) * Gf ((s : ℝ) / n) ^ (3 * s)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ ∑ s ∈ Finset.Icc s₀ n, Om * ((F * W) ^ 6 / Gf θ₀ ^ (9 * L + 3)) * (6 / 7) ^ s := by
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨hs0, hsn⟩ := Finset.mem_Icc.mp hs
        gcongr
        exact choose_mul_Gf_pow_le (by omega) hsn
    _ = Om * ((F * W) ^ 6 / Gf θ₀ ^ (9 * L + 3)) * ∑ s ∈ Finset.Icc s₀ n, ((6 : ℝ) / 7) ^ s := by
        rw [Finset.mul_sum]
    _ ≤ Om * ((F * W) ^ 6 / Gf θ₀ ^ (9 * L + 3)) * (7 * (6 / 7) ^ s₀) := by
        gcongr; exact geom_tail_le _ _
    _ = _ := by rw [mul_pow]; ring

end RandomXor

end Redundancy
