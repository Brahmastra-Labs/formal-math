import Redundancy.Models.LayeredXor.Basic

/-!
# The kernel with exemptions: first moment

The kernel event with a linear number of exemptions, by a first moment with binomial counts. Used
for Theorem 1.
-/

/-! ## Large even sets with linearly many exemptions

`tkBad N L s₀` is the set of samples with a variable set `S`,
`|S| ≥ s₀`, and a set `O` of at most `L` positions such that every position outside `O` reads
`S` evenly. counts the sets `O` by `(L + 1)(6N)^L`, which is useless when `L` is linear
in `N`. Here:

* `choose_mul_pow_le`: `C(n, o) x^o ≤ (1 + x)^n`.
* `card_smallSets_le_lin`: at most `(L + 1)(1 + 1/y)^{6N} y^L` sets `O`, for every `y ≥ 1`.
* `card_tkBad_le_of_smallSets`: the bound of `card_tkBad_le` with any bound `Om` on the number
  of exceptional sets.
* `kerExL M = M / 256 + delL`, `kerExBad M = tkBad (tkA · M) (kerExL M) (18 M)`.
* `kerEx_bound`: with `y = 2^38`, `128 L ≤ M` and `θ₀ = 6 / tkA` the factor of `(n!)^6` is at
  most `kerExConst · M^13 · 2^{-M}`. The ledger: `(1 + 2^{-38})^{6N} ≤ (256/255)^{6M}`; the cost
  of one exemption is `2^38 · 216^6 · (2^28)^9 ≤ 2^339 ≤ (7/6)^{1582}`, so `L` exemptions cost at
  most `(7/6)^{13M}`; against `(6/7)^{18M}` this leaves `((256/255)^6 (6/7)^5)^M ≤ 2^{-M}`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism Filter

variable {N : ℕ}

/-! ### Binomials -/

/-- **One term of the binomial theorem**: `C(n, o) x^o ≤ (1 + x)^n`. -/
theorem choose_mul_pow_le {n o : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (n.choose o : ℝ) * x ^ o ≤ (1 + x) ^ n := by
  by_cases ho : o ≤ n
  · rw [add_comm, add_pow]
    have h := Finset.single_le_sum (f := fun m => x ^ m * 1 ^ (n - m) * (n.choose m : ℝ))
      (s := Finset.range (n + 1)) (fun m _ => by positivity)
      (Finset.mem_range.mpr (by omega : o < n + 1))
    refine le_trans (le_of_eq ?_) h
    simp only [one_pow, mul_one]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

/-- **Bernoulli, upside down**: `(1 + x)^k ≤ 1 / (1 − k x)` when `k x < 1`. -/
theorem one_add_pow_le_div {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : (k : ℝ) * x < 1) :
    (1 + x) ^ k ≤ 1 / (1 - k * x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hx1 : x < 1 := by nlinarith
  have h1 : 1 + (k : ℝ) * (-x) ≤ (1 + -x) ^ k := one_add_mul_le_pow (by linarith) k
  have h2 : (1 + x) ^ k * (1 + -x) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [le_div_iff₀ (by linarith)]
  have h0 : (0 : ℝ) ≤ (1 + x) ^ k := by positivity
  calc (1 + x) ^ k * (1 - k * x) ≤ (1 + x) ^ k * (1 + -x) ^ k :=
        mul_le_mul_of_nonneg_left (by linarith) h0
    _ ≤ 1 := h2

/-- **The exceptional sets, counted by binomials.** -/
theorem card_smallSets_le_lin (N L : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ((smallSets N L).card : ℝ) ≤ (L + 1) * ((1 + 1 / y) ^ (6 * N) * y ^ L) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hm : Fintype.card (Pos N) = 6 * N := by simp [Fintype.card_prod]
  have h1 : (smallSets N L).card ≤
      ∑ o ∈ Finset.range (L + 1), ((univ : Finset (Pos N)).powersetCard o).card :=
    Finset.card_biUnion_le
  have h2 : ∀ o ∈ Finset.range (L + 1),
      (((univ : Finset (Pos N)).powersetCard o).card : ℝ) ≤ (1 + 1 / y) ^ (6 * N) * y ^ L := by
    intro o ho
    have ho' : o ≤ L := by have := Finset.mem_range.mp ho; omega
    rw [Finset.card_powersetCard, Finset.card_univ, hm]
    have hc := choose_mul_pow_le (n := 6 * N) (o := o) (x := 1 / y) (by positivity)
    have hyo : (1 / y) ^ o * y ^ o = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hy0.ne', one_pow]
    have hyL : y ^ o ≤ y ^ L := pow_le_pow_right₀ hy ho'
    calc ((6 * N).choose o : ℝ) = ((6 * N).choose o : ℝ) * (1 / y) ^ o * y ^ o := by
          rw [mul_assoc, hyo, mul_one]
      _ ≤ (1 + 1 / y) ^ (6 * N) * y ^ o := by gcongr
      _ ≤ (1 + 1 / y) ^ (6 * N) * y ^ L := by gcongr
  calc ((smallSets N L).card : ℝ)
      ≤ ((∑ o ∈ Finset.range (L + 1), ((univ : Finset (Pos N)).powersetCard o).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = ∑ o ∈ Finset.range (L + 1), (((univ : Finset (Pos N)).powersetCard o).card : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ _o ∈ Finset.range (L + 1), (1 + 1 / y) ^ (6 * N) * y ^ L := Finset.sum_le_sum h2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### The first moment with any count of exceptional sets -/

/-- **The large-even-set first moment**, with the number of exceptional sets bounded by `Om`
(the proof of `card_tkBad_le`). -/
theorem card_tkBad_le_of_smallSets (hN0 : 0 < N) {L s₀ : ℕ} {θ₀ Om : ℝ} (hθ₀ : 0 < θ₀)
    (hOm : ((smallSets N L).card : ℝ) ≤ Om)
    (hs₀ : θ₀ * (N * 3 : ℕ) ≤ s₀) (hL : 3 * L + 1 ≤ s₀) (hN : 12 * L + 8 ≤ N) :
    ((tkBad N L s₀).card : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 *
      (7 * Om * ((layerConst L : ℝ) * ((N : ℝ) + 1)) ^ 6 /
        Gf θ₀ ^ (9 * L + 3)) * (6 / 7) ^ s₀ := by
  classical
  set n := N * 3 with hn_def
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast (show 0 < n by omega)
  have hOm0 : 0 ≤ Om := le_trans (by positivity) hOm
  have hθG : 0 < Gf θ₀ := by
    unfold Gf
    have h1 : 0 < min θ₀ (1 / 2) := lt_min hθ₀ (by norm_num)
    have h2 : min θ₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith
  set F := ((N * 3).factorial : ℝ)
  set W := (layerConst L : ℝ) * ((N : ℝ) + 1)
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

/-! ### The ledger -/

/-- The number of exemptions: `M / 256` beyond the `delL` deleted positions. -/
noncomputable def kerExL (M : ℕ) : ℕ := M / 256 + delL

/-- **The kernel event with exemptions fails**: some set of at least `18 M` variables is read
evenly outside some `kerExL M` positions. -/
noncomputable def kerExBad (M : ℕ) : Finset (Sample (tkA * M)) :=
  tkBad (tkA * M) (kerExL M) (18 * M)

/-- The constant of `kerEx_bound`. -/
noncomputable def kerExConst : ℝ := 7 * (18 * (tkA : ℝ)) ^ 6 * ((2 : ℝ) ^ 28) ^ 3

theorem layerConst_le {L M : ℕ} (h : 3 * L + 1 ≤ M) : layerConst L ≤ 216 ^ L * (9 * M) := by
  unfold layerConst
  calc 8 ^ L * (3 * L + 1) * 3 ^ (3 * L + 2) = 216 ^ L * (9 * (3 * L + 1)) := by
        rw [show (216 : ℕ) = 8 * 3 ^ 3 by norm_num, mul_pow, ← pow_mul, pow_add]
        ring
    _ ≤ 216 ^ L * (9 * M) := by gcongr

theorem Gf_six_div_tkA : (1 : ℝ) / 2 ^ 28 ≤ Gf (6 / tkA) := by
  have e : ((tkA : ℕ) : ℝ) = 2 ^ 30 := by unfold tkA; norm_num
  unfold Gf
  rw [e, min_eq_left (by norm_num)]
  norm_num

/-- The algebra of `kerEx_bound`. -/
theorem kerEx_alg (m a b c d e t : ℝ) (L M : ℕ) :
    7 * (m * (a ^ (6 * M) * b ^ L)) * ((c ^ L * (9 * m)) * (2 * t * m)) ^ 6 * e ^ (18 * M) *
        d ^ (9 * L + 3) =
      (7 * (18 * t) ^ 6 * d ^ 3) * m ^ 13 * (b * c ^ 6 * d ^ 9) ^ L *
        (a ^ (6 * M) * e ^ (18 * M)) := by
  ring

/-- **The ledger.** For `128 L ≤ M`, with `2^38` as the binomial parameter and `θ₀ = 6 / tkA`,
the factor of `(n!)^6` in `card_tkBad_le_of_smallSets` is at most `kerExConst · M^13 · 2^{-M}`. -/
theorem kerEx_bound {M L : ℕ} (hM : 1 ≤ M) (hL : 128 * L ≤ M) :
    7 * (((L : ℝ) + 1) * ((1 + 1 / (2 : ℝ) ^ 38) ^ (6 * (tkA * M)) * ((2 : ℝ) ^ 38) ^ L)) *
        ((layerConst L : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 /
          Gf (6 / tkA) ^ (9 * L + 3) * (6 / 7) ^ (18 * M) ≤
      kerExConst * (M : ℝ) ^ 13 * (1 / 2) ^ M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : (1 : ℝ) ≤ tkA := by unfold tkA; norm_num
  have hG := Gf_six_div_tkA
  have hG0 : (0 : ℝ) < Gf (6 / tkA) := lt_of_lt_of_le (by positivity) hG
  -- the five factors
  have hL1 : (L : ℝ) + 1 ≤ M := by exact_mod_cast (by omega : L + 1 ≤ M)
  have hA1 : (1 + 1 / (2 : ℝ) ^ 38) ^ (6 * (tkA * M)) ≤ (256 / 255 : ℝ) ^ (6 * M) := by
    rw [show 6 * (tkA * M) = tkA * (6 * M) by ring, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h := one_add_pow_le_div (x := 1 / (2 : ℝ) ^ 38) (by positivity) tkA (by
      unfold tkA; norm_num)
    refine h.trans (le_of_eq ?_)
    unfold tkA
    norm_num
  have hlc : (layerConst L : ℝ) ≤ (216 : ℝ) ^ L * (9 * M) := by
    exact_mod_cast layerConst_le (L := L) (M := M) (by omega)
  have hN1 : ((tkA * M : ℕ) : ℝ) + 1 ≤ 2 * tkA * M := by
    push_cast
    nlinarith
  have hGp : ((1 : ℝ) / 2 ^ 28) ^ (9 * L + 3) ≤ Gf (6 / tkA) ^ (9 * L + 3) :=
    pow_le_pow_left₀ (by positivity) hG _
  -- one exemption
  have h8 : (8 : ℝ) ≤ (7 / 6) ^ 14 := by norm_num
  have hone : (2 : ℝ) ^ 38 * (216 : ℝ) ^ 6 * ((2 : ℝ) ^ 28) ^ 9 ≤ ((7 : ℝ) / 6) ^ 1582 := by
    calc (2 : ℝ) ^ 38 * (216 : ℝ) ^ 6 * ((2 : ℝ) ^ 28) ^ 9 ≤ (8 : ℝ) ^ 113 := by norm_num
      _ ≤ (((7 : ℝ) / 6) ^ 14) ^ 113 := pow_le_pow_left₀ (by norm_num) h8 _
      _ = ((7 : ℝ) / 6) ^ 1582 := by rw [← pow_mul]
  have hLs : ((2 : ℝ) ^ 38 * (216 : ℝ) ^ 6 * ((2 : ℝ) ^ 28) ^ 9) ^ L ≤ ((7 : ℝ) / 6) ^ (13 * M) :=
      by
    calc ((2 : ℝ) ^ 38 * (216 : ℝ) ^ 6 * ((2 : ℝ) ^ 28) ^ 9) ^ L
        ≤ (((7 : ℝ) / 6) ^ 1582) ^ L := pow_le_pow_left₀ (by positivity) hone _
      _ = ((7 : ℝ) / 6) ^ (1582 * L) := by rw [← pow_mul]
      _ ≤ ((7 : ℝ) / 6) ^ (13 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hrest : ((7 : ℝ) / 6) ^ (13 * M) * ((256 / 255 : ℝ) ^ (6 * M) * (6 / 7 : ℝ) ^ (18 * M)) ≤
      (1 / 2) ^ M := by
    have e : ((7 : ℝ) / 6) ^ (13 * M) * ((256 / 255 : ℝ) ^ (6 * M) * (6 / 7 : ℝ) ^ (18 * M)) =
        ((7 / 6 : ℝ) * (6 / 7)) ^ (13 * M) * ((256 / 255 : ℝ) ^ 6 * (6 / 7) ^ 5) ^ M := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show 18 * M = 13 * M + 5 * M by ring, pow_add]
      ring
    rw [e, show ((7 : ℝ) / 6) * (6 / 7) = 1 by norm_num, one_pow, one_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  -- assemble
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hG0 _)]
  have hC0 : (0 : ℝ) ≤ kerExConst * (M : ℝ) ^ 13 * (1 / 2) ^ M := by
    unfold kerExConst; positivity
  have hstep : 7 * (((L : ℝ) + 1) * ((1 + 1 / (2 : ℝ) ^ 38) ^ (6 * (tkA * M)) *
      ((2 : ℝ) ^ 38) ^ L)) *
      ((layerConst L : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 * (6 / 7) ^ (18 * M) *
        ((2 : ℝ) ^ 28) ^ (9 * L + 3) ≤ kerExConst * (M : ℝ) ^ 13 * (1 / 2) ^ M := by
    calc 7 * (((L : ℝ) + 1) * ((1 + 1 / (2 : ℝ) ^ 38) ^ (6 * (tkA * M)) * ((2 : ℝ) ^ 38) ^ L)) *
          ((layerConst L : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 * (6 / 7) ^ (18 * M) *
            ((2 : ℝ) ^ 28) ^ (9 * L + 3)
        ≤ 7 * ((M : ℝ) * ((256 / 255 : ℝ) ^ (6 * M) * ((2 : ℝ) ^ 38) ^ L)) *
          (((216 : ℝ) ^ L * (9 * M)) * (2 * tkA * M)) ^ 6 * (6 / 7) ^ (18 * M) *
            ((2 : ℝ) ^ 28) ^ (9 * L + 3) := by
          gcongr
      _ = kerExConst * (M : ℝ) ^ 13 * ((2 : ℝ) ^ 38 * (216 : ℝ) ^ 6 * ((2 : ℝ) ^ 28) ^ 9) ^ L *
            ((256 / 255 : ℝ) ^ (6 * M) * (6 / 7 : ℝ) ^ (18 * M)) := by
          unfold kerExConst
          exact kerEx_alg _ _ _ _ _ _ _ _ _
      _ ≤ kerExConst * (M : ℝ) ^ 13 * ((7 : ℝ) / 6) ^ (13 * M) *
            ((256 / 255 : ℝ) ^ (6 * M) * (6 / 7 : ℝ) ^ (18 * M)) := by
          have : (0 : ℝ) ≤ kerExConst := by unfold kerExConst; positivity
          gcongr
      _ = kerExConst * (M : ℝ) ^ 13 * (((7 : ℝ) / 6) ^ (13 * M) *
            ((256 / 255 : ℝ) ^ (6 * M) * (6 / 7 : ℝ) ^ (18 * M))) := by ring
      _ ≤ kerExConst * (M : ℝ) ^ 13 * (1 / 2) ^ M := by
          have : (0 : ℝ) ≤ kerExConst := by unfold kerExConst; positivity
          gcongr
  calc 7 * (((L : ℝ) + 1) * ((1 + 1 / (2 : ℝ) ^ 38) ^ (6 * (tkA * M)) * ((2 : ℝ) ^ 38) ^ L)) *
        ((layerConst L : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 * (6 / 7) ^ (18 * M)
      = (7 * (((L : ℝ) + 1) * ((1 + 1 / (2 : ℝ) ^ 38) ^ (6 * (tkA * M)) * ((2 : ℝ) ^ 38) ^ L)) *
        ((layerConst L : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 * (6 / 7) ^ (18 * M) *
          ((2 : ℝ) ^ 28) ^ (9 * L + 3)) * ((1 : ℝ) / 2 ^ 28) ^ (9 * L + 3) := by
        rw [mul_assoc _ (((2 : ℝ) ^ 28) ^ (9 * L + 3)), ← mul_pow,
          show (2 : ℝ) ^ 28 * (1 / 2 ^ 28) = 1 by norm_num, one_pow, mul_one]
    _ ≤ (kerExConst * (M : ℝ) ^ 13 * (1 / 2) ^ M) * Gf (6 / tkA) ^ (9 * L + 3) :=
        mul_le_mul hstep hGp (by positivity) hC0

/-! ### The event -/

/-- Outside the event, the kernel statement holds at the sample level. -/
theorem tkOK_of_not_mem_kerExBad {M : ℕ} {ω : Sample (tkA * M)} (hω : ω ∉ kerExBad M) :
    TKOK ω (kerExL M) (18 * M) := by
  classical
  by_contra h
  exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

end RandomXor

end Redundancy
