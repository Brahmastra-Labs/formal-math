import Redundancy.Xor.LightCount
import Redundancy.Models.LayeredXor.BadEvents
import Redundancy.Models.LayeredXor.GoodSamples

/-!
# Random 3-XOR systems: probabilities of the bad events

The probabilities of the bad events of the SR⁻ lower bound, all of them arbitrarily small for large
`N`. Used for Theorem 1.
-/

/-! ## Every bad event has vanishing mass

`srMinus_floor_prob_eps` loses `1/8 + 1/108 + 1/50`. The four
losses and what replaces them:

* **Deletions (`1/8`)**: Markov at the fixed threshold `delL`. With threshold `L` the same
  first moment gives mass at most `4 · 108^4 / (L + 1)` (`card_delBadL_le`). This is the only
  bound that does not tend to `0` in `M`: it is made small by the choice of `L`.
* **Expansion (`1/108`)**: the geometric series was summed with ratio `1/2` and no gain. One
  factor `j / n` is kept: the event has mass at most `8 · 216² / n` (`card_expBad_mul_le`).
* **The two light events (`1/100` each)**: the counts are exponentially small; the constant
  `100` was arbitrary. `card_lightBad_mul_K`, `card_lightPartialBad_mul_K`: mass at most `1/K`
  for every `K`, once `M` is large.
* The unique-neighbour and automorphism events are re-counted at level `L`
  (`unBoundL_le`; the automorphism bound does not depend on `L`).

`whpBad L M` is the union of the nine bad events at level `L`;
`eventually_card_whpBad`: for every `L` and `ε > 0` and all large `M`,
`|whpBad L M| ≤ (4 · 108^4 / (L + 1) + 8 ε) (n!)^6`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-! ### Two elementary steps -/

/-- From `a · K ≤ F` and `1/ε ≤ K` to `a ≤ ε F`. -/
theorem le_eps_of_mul_natCast_le {a F ε : ℝ} {K : ℕ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hK : 1 / ε ≤ K) (h : a * K ≤ F) : a ≤ ε * F := by
  have h1 : 1 ≤ ε * K := by
    have := mul_le_mul_of_nonneg_left hK hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * (ε * K) := mul_le_mul_of_nonneg_left h1 ha
    _ = ε * (a * K) := by ring
    _ ≤ ε * F := mul_le_mul_of_nonneg_left h hε.le

/-- From `a · n ≤ C F` and `C/ε ≤ n` to `a ≤ ε F`. -/
theorem le_eps_of_mul_le {a F ε C n : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hC : 0 < C)
    (hn : C / ε ≤ n) (h : a * n ≤ C * F) : a ≤ ε * F := by
  have hC' : C ≤ n * ε := (div_le_iff₀ hε).mp hn
  have h9 : C * a ≤ C * (ε * F) := by
    calc C * a ≤ (n * ε) * a := mul_le_mul_of_nonneg_right hC' ha
      _ = (a * n) * ε := by ring
      _ ≤ (C * F) * ε := mul_le_mul_of_nonneg_right h hε.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left h9 hC

/-! ### Deletions at level `L` -/

open Classical in
/-- The samples with more than `L` deletions. -/
noncomputable def delBadL (N L : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ¬ DelOK ω L

/-- **Few deletions** (Markov at threshold `L`): mass at most `4 · 108^4 / (L + 1)`. -/
theorem card_delBadL_le {N : ℕ} (hN : 0 < N) (h8 : 8 ≤ N * 3) (L : ℕ) :
    ((delBadL N L).card : ℝ) * ((L : ℝ) + 1) ≤ 4 * 108 ^ 4 * ((N * 3).factorial : ℝ) ^ 6 := by
  classical
  have hM : ((delBadL N L).card : ℝ) * ((L : ℝ) + 1) ≤ ∑ ω : Sample N, (shortCount ω : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    calc ∑ ω ∈ delBadL N L, ((1 : ℕ) : ℝ) * ((L : ℝ) + 1)
        ≤ ∑ ω ∈ delBadL N L, (shortCount ω : ℝ) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have h := (Finset.mem_filter.mp hω).2
          unfold DelOK at h
          have h2 := card_deleted_le_short (V := rv ω)
          have h3 : L + 1 ≤ shortCount ω := by
            unfold shortCount
            exact lt_of_lt_of_le (not_le.mp h) h2
          have h4 : ((L + 1 : ℕ) : ℝ) ≤ (shortCount ω : ℝ) := by exact_mod_cast h3
          push_cast at h4 ⊢
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  exact hM.trans (sum_shortCount_le hN h8)

/-! ### Expansion, with one factor `j / n` kept -/

theorem sum_three_quarters (n : ℕ) :
    ∑ j ∈ Finset.range n, ((3 : ℝ) / 4) ^ j = 4 - 4 * (3 / 4) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- **`5/3` expansion up to `R`, except on `8 · 216² (n!)^6 / n` samples**, once
`216^3 R ≤ n`. -/
theorem card_expBad_mul_le {N : ℕ} (hN : 0 < N) {R : ℕ} (hR : 216 ^ 3 * R ≤ N * 3) :
    ((expBad N R).card : ℝ) * (N * 3 : ℕ) ≤ 8 * 216 ^ 2 * ((N * 3).factorial : ℝ) ^ 6 := by
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast (show 0 < N * 3 by omega)
  have hF : (0 : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 := by positivity
  have h1 := Finset.card_biUnion_le (s := Finset.Icc 5 R) (t := fun j => denseBad N j (expW j))
  have hterm : ∀ j ∈ Finset.Icc 5 R, ((denseBad N j (expW j)).card : ℝ) * (N * 3 : ℕ) ≤
      2 * 216 ^ 2 * ((3 : ℝ) / 4) ^ j * ((N * 3).factorial : ℝ) ^ 6 := by
    intro j hj
    obtain ⟨hj5, hjR⟩ := Finset.mem_Icc.mp hj
    obtain ⟨e', he'⟩ : ∃ e', 2 * j - expW j = e' + 1 :=
      ⟨2 * j - expW j - 1, by unfold expW; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have h3e : k ≤ 3 * e' := by unfold expW at he'; omega
    have hd := card_denseBad_le hN (j := k + 2) (w := expW (k + 2)) (e := e' + 1) (by omega)
      (by unfold expW at he' ⊢; omega) (by unfold expW; omega)
    have hjn : ((k + 2 : ℕ) : ℝ) / (N * 3 : ℕ) ≤ (1 / 216) ^ 3 := by
      rw [div_le_iff₀ hn]
      have : ((216 ^ 3 * (k + 2) : ℕ) : ℝ) ≤ ((N * 3 : ℕ) : ℝ) := by exact_mod_cast (by
        calc 216 ^ 3 * (k + 2) ≤ 216 ^ 3 * R := Nat.mul_le_mul_left _ hjR
          _ ≤ N * 3 := hR)
      push_cast at this ⊢
      linarith
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((k + 2 : ℕ) : ℝ) / (N * 3 : ℕ) := ⟨_, rfl⟩
    rw [← hx] at hd hjn
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxn : x * ((N * 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
      rw [hx]; exact div_mul_cancel₀ _ hn.ne'
    have hpow : x ^ e' ≤ (1 / 216) ^ k := by
      calc x ^ e' ≤ ((1 / 216) ^ 3) ^ e' := pow_le_pow_left₀ hx0 hjn _
        _ = (1 / 216 : ℝ) ^ (3 * e') := by rw [← pow_mul]
        _ ≤ (1 / 216) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3e
    have hbern : ((k + 2 : ℕ) : ℝ) ≤ 2 * (3 / 2) ^ (k + 2) := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) (k + 2)
      have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [e] at h
      linarith
    have ea : (108 : ℝ) ^ (k + 2) * (1 / 216) ^ k = 108 ^ 2 * (1 / 2) ^ k := by
      rw [pow_add, show ((1 : ℝ) / 2) = 108 * (1 / 216) by norm_num, mul_pow]; ring
    have eb : ((3 : ℝ) / 4) ^ (k + 2) = (1 / 2) ^ k * (1 / 4) * (3 / 2) ^ (k + 2) := by
      rw [show ((3 : ℝ) / 4) = 1 / 2 * (3 / 2) by norm_num, mul_pow, pow_add (1 / 2 : ℝ) k 2]
      ring
    have hk0 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    calc ((denseBad N (k + 2) (expW (k + 2))).card : ℝ) * (N * 3 : ℕ)
        ≤ 108 ^ (k + 2) * x ^ (e' + 1) * ((N * 3).factorial : ℝ) ^ 6 * (N * 3 : ℕ) :=
          mul_le_mul_of_nonneg_right hd hn.le
      _ = 108 ^ (k + 2) * x ^ e' * (x * ((N * 3 : ℕ) : ℝ)) * ((N * 3).factorial : ℝ) ^ 6 := by
          rw [pow_succ]; ring
      _ = 108 ^ (k + 2) * x ^ e' * ((k + 2 : ℕ) : ℝ) * ((N * 3).factorial : ℝ) ^ 6 := by
          rw [hxn]
      _ ≤ 108 ^ (k + 2) * (1 / 216) ^ k * (2 * (3 / 2) ^ (k + 2)) *
            ((N * 3).factorial : ℝ) ^ 6 := by gcongr
      _ = 2 * 216 ^ 2 * ((3 : ℝ) / 4) ^ (k + 2) * ((N * 3).factorial : ℝ) ^ 6 := by
          rw [eb]
          linear_combination (2 * ((3 : ℝ) / 2) ^ (k + 2) * ((N * 3).factorial : ℝ) ^ 6) * ea
  have hgeo : ∑ j ∈ Finset.Icc 5 R, ((3 : ℝ) / 4) ^ j ≤ 4 := by
    calc ∑ j ∈ Finset.Icc 5 R, ((3 : ℝ) / 4) ^ j
        ≤ ∑ j ∈ Finset.range (R + 1), ((3 : ℝ) / 4) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
            (fun _ _ _ => by positivity)
      _ ≤ 4 := by
          rw [sum_three_quarters]
          have : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ (R + 1) := by positivity
          linarith
  calc ((expBad N R).card : ℝ) * (N * 3 : ℕ)
      ≤ (∑ j ∈ Finset.Icc 5 R, ((denseBad N j (expW j)).card : ℝ)) * (N * 3 : ℕ) := by
        gcongr
        exact_mod_cast h1
    _ = ∑ j ∈ Finset.Icc 5 R, ((denseBad N j (expW j)).card : ℝ) * (N * 3 : ℕ) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.Icc 5 R, 2 * 216 ^ 2 * ((3 : ℝ) / 4) ^ j * ((N * 3).factorial : ℝ) ^ 6 :=
        Finset.sum_le_sum hterm
    _ = 2 * 216 ^ 2 * ((N * 3).factorial : ℝ) ^ 6 * ∑ j ∈ Finset.Icc 5 R, ((3 : ℝ) / 4) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 2 * 216 ^ 2 * ((N * 3).factorial : ℝ) ^ 6 * 4 := by gcongr
    _ = _ := by ring

/-! ### Unique neighbours at level `L` -/

/-- The constant in front of `M^{L + 12} (3^{-3})^M`, at level `L`. -/
noncomputable def unConstL (L : ℕ) : ℝ :=
  ((L : ℝ) + 1) * (6 * tkA : ℝ) ^ L *
    (8 ^ L * (3 * L + 1) * (24 * (tkA : ℝ) ^ 2)) ^ 6 /
      (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * L + 4) * (3 / 2)

theorem no1ConstL_le (L : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    no1Const (tkA * M) L ≤ 8 ^ L * (3 * L + 1) * (24 * (tkA : ℝ) ^ 2) * (M : ℝ) ^ 2 := by
  unfold no1Const
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : (1 : ℝ) ≤ tkA := by unfold tkA; norm_num
  have e1 : (((tkA * M * 3 : ℕ) : ℝ) + 1) ≤ 4 * tkA * M := by push_cast; nlinarith
  have e2 : 3 * (((tkA * M : ℕ) : ℝ) + 1) ≤ 6 * tkA * M := by push_cast; nlinarith
  have h0 : (0 : ℝ) ≤ 8 ^ L * (3 * L + 1) := by positivity
  calc (8 : ℝ) ^ L * (3 * L + 1) * (((tkA * M * 3 : ℕ) : ℝ) + 1) *
        (3 * (((tkA * M : ℕ) : ℝ) + 1))
      ≤ 8 ^ L * (3 * L + 1) * (4 * tkA * M) * (6 * tkA * M) := by gcongr
    _ = _ := by ring

theorem unBoundL_le (L : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ((L : ℝ) + 1) * (6 * ((tkA * M : ℕ) : ℝ)) ^ L * no1Const (tkA * M) L ^ 6 /
        (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * L + 4) * (3 / 2) * (1 / 3) ^ (3 * M + 1) ≤
      unConstL L * (M : ℝ) ^ (L + 12) * ((1 / 3) ^ 3) ^ M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc0 : 0 ≤ no1Const (tkA * M) L := by unfold no1Const; positivity
  have h1 := no1ConstL_le L hM
  have hq : (0 : ℝ) < (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * L + 4) := by
    unfold tkA; positivity
  have e1 : (6 * ((tkA * M : ℕ) : ℝ)) ^ L = (6 * tkA : ℝ) ^ L * (M : ℝ) ^ L := by
    push_cast; rw [← mul_pow]; ring
  have h6 : no1Const (tkA * M) L ^ 6 ≤
      (8 ^ L * (3 * L + 1) * (24 * (tkA : ℝ) ^ 2)) ^ 6 * (M : ℝ) ^ 12 := by
    calc no1Const (tkA * M) L ^ 6 ≤
          (8 ^ L * (3 * L + 1) * (24 * (tkA : ℝ) ^ 2) * (M : ℝ) ^ 2) ^ 6 :=
          pow_le_pow_left₀ hc0 h1 6
      _ = _ := by ring
  have e3 : ((1 : ℝ) / 3) ^ (3 * M + 1) ≤ ((1 / 3) ^ 3) ^ M := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold unConstL
  rw [e1]
  have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 3) ^ (3 * M + 1) := by positivity
  calc ((L : ℝ) + 1) * ((6 * tkA : ℝ) ^ L * (M : ℝ) ^ L) *
        no1Const (tkA * M) L ^ 6 / (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * L + 4) * (3 / 2) *
          (1 / 3) ^ (3 * M + 1)
      ≤ ((L : ℝ) + 1) * ((6 * tkA : ℝ) ^ L * (M : ℝ) ^ L) *
        ((8 ^ L * (3 * L + 1) * (24 * (tkA : ℝ) ^ 2)) ^ 6 * (M : ℝ) ^ 12) /
          (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * L + 4) * (3 / 2) * ((1 / 3) ^ 3) ^ M := by
        gcongr
    _ = _ := by rw [pow_add]; ring

theorem eventually_unL_small (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, unConstL L * (M : ℝ) ^ (L + 12) * ((1 / 3) ^ 3) ^ M < ε := by
  have hr : |((1 : ℝ) / 3) ^ 3| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (L + 12) hr).const_mul (unConstL L)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with M hM
  rw [mul_assoc]; exact hM

/-! ### The light events, with mass `1/K` -/

/-- **The light event has mass at most `1/K`**, in whole numbers. -/
theorem card_lightBad_mul_K {K M : ℕ} (hK : 1 ≤ K) (hM : 1600 ≤ M)
    (hMB : ((lightC retrG * K) ^ retrE) ^ 2 ≤ M) :
    (lightBad (tkA * M) retrG (M / 800)).card * K ≤ ((tkA * M) * 3).factorial ^ 6 := by
  have hN : 0 < tkA * M := Nat.mul_pos (by unfold tkA; norm_num) (by omega)
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  have h := card_lightBad_mul_le hN one_le_retrG (M / 800)
  have hC1 := one_le_lightC one_le_retrG
  have ha := light_arith (C := lightC retrG * K) (E := retrE) (n := tkA * M * 3)
    (k := M / 800) (Nat.mul_pos hC1 hK) (by omega) (by rw [retrE_eq]; unfold tkA; omega)
    (hMB.trans hMn) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = (tkA * M * 3 + 1) * lightC retrG ^ (tkA * M * 3) := ⟨_, rfl⟩
  have hpos : 0 < c := by
    rw [hc]
    exact Nat.mul_pos (by omega) (pow_pos hC1 _)
  have hKn : K ≤ K ^ (tkA * M * 3) := Nat.le_self_pow (by omega) K
  have hKc : K * c ≤ (tkA * M * 3) ^ (2 * (M / 800)) := by
    refine le_trans ?_ ha
    rw [hc, mul_pow]
    calc K * ((tkA * M * 3 + 1) * lightC retrG ^ (tkA * M * 3))
        = (tkA * M * 3 + 1) * lightC retrG ^ (tkA * M * 3) * K := by ring
      _ ≤ (tkA * M * 3 + 1) * lightC retrG ^ (tkA * M * 3) * K ^ (tkA * M * 3) :=
          Nat.mul_le_mul_left _ hKn
      _ = 1 * ((tkA * M * 3 + 1) * (lightC retrG ^ (tkA * M * 3) * K ^ (tkA * M * 3))) := by
          ring
      _ ≤ 100 * ((tkA * M * 3 + 1) * (lightC retrG ^ (tkA * M * 3) * K ^ (tkA * M * 3))) :=
          Nat.mul_le_mul_right _ (by norm_num)
  have hfin : (lightBad (tkA * M) retrG (M / 800)).card * K * c ≤
      ((tkA * M) * 3).factorial ^ 6 * c := by
    calc (lightBad (tkA * M) retrG (M / 800)).card * K * c
        = (lightBad (tkA * M) retrG (M / 800)).card * (K * c) := by ring
      _ ≤ (lightBad (tkA * M) retrG (M / 800)).card * (tkA * M * 3) ^ (2 * (M / 800)) :=
          Nat.mul_le_mul_left _ hKc
      _ ≤ (tkA * M * 3 + 1) * (lightC retrG ^ (tkA * M * 3) *
            ((tkA * M) * 3).factorial ^ 6) := h
      _ = ((tkA * M) * 3).factorial ^ 6 * c := by rw [hc]; ring
  exact Nat.le_of_mul_le_mul_right hfin hpos

/-- **The light event has mass at most `ε`**, for all large `M`. -/
theorem eventually_card_lightBad_eps {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    ((lightBad (tkA * M) retrG (M / 800)).card : ℝ) ≤
      ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈1 / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hKε : 1 / ε ≤ (K : ℝ) := by
    rw [hK]; push_cast; linarith [Nat.le_ceil (1 / ε)]
  filter_upwards [eventually_ge_atTop (max 1600 (((lightC retrG * K) ^ retrE) ^ 2))] with M hM
  have h := card_lightBad_mul_K (K := K) (by omega) (le_of_max_le_left hM)
    (le_of_max_le_right hM)
  exact le_eps_of_mul_natCast_le (by positivity) hε hKε (by exact_mod_cast h)

/-- **The light partial event has mass at most `1/K`**, in whole numbers. -/
theorem card_lightPartialBad_mul_K {g d K M : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hM : 24 * d ≤ M)
    (hMB : ((lpC g * K) ^ (36 * tkA * d)) ^ 2 ≤ M) :
    (LightPartialBad (tkA * M) g (M / d)).card * K ≤ ((tkA * M) * 3).factorial ^ 6 := by
  have hM24 : 24 ≤ M := le_trans (by omega) hM
  have hN : 0 < tkA * M := Nat.mul_pos (by unfold tkA; norm_num) (by omega)
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  have hn101 : 101 ≤ tkA * M * 3 := by unfold tkA; omega
  have h := card_lightPartialBad_mul_le hN g (M / d)
  obtain ⟨k, hk⟩ : ∃ k, k = M / d / 12 := ⟨_, rfl⟩
  have hd24 : 24 ≤ M / d := (Nat.le_div_iff_mul_le (by omega)).mpr hM
  have hk2 : 2 ≤ k := by omega
  have hk6 : 2 * k ≤ M / d / 6 := by omega
  have hMk : M ≤ 12 * d * (k + 1) := by
    have h1 : M < d * (M / d + 1) := Nat.lt_mul_div_succ M (by omega)
    have h2 : M / d + 1 ≤ 12 * (k + 1) := by omega
    calc M ≤ d * (M / d + 1) := h1.le
      _ ≤ d * (12 * (k + 1)) := Nat.mul_le_mul_left _ h2
      _ = 12 * d * (k + 1) := by ring
  have hnE : tkA * M * 3 ≤ 36 * tkA * d * (k + 1) := by
    calc tkA * M * 3 ≤ tkA * (12 * d * (k + 1)) * 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMk)
      _ = 36 * tkA * d * (k + 1) := by ring
  have ha := light_arith (C := lpC g * K) (E := 36 * tkA * d) (n := tkA * M * 3) (k := k)
    (Nat.mul_pos (one_le_lpC g) hK) hk2 hnE (hMB.trans hMn) hn101
  obtain ⟨c, hc⟩ : ∃ c, c = (tkA * M * 3 + 1) * lpC g ^ (tkA * M * 3) := ⟨_, rfl⟩
  have hpos : 0 < c := by
    rw [hc]
    exact Nat.mul_pos (by omega) (pow_pos (one_le_lpC g) _)
  have hKn : K ≤ K ^ (tkA * M * 3) := Nat.le_self_pow (by omega) K
  have hKc : K * c ≤ (tkA * M * 3) ^ (2 * k) := by
    refine le_trans ?_ ha
    rw [hc, mul_pow]
    calc K * ((tkA * M * 3 + 1) * lpC g ^ (tkA * M * 3))
        = (tkA * M * 3 + 1) * lpC g ^ (tkA * M * 3) * K := by ring
      _ ≤ (tkA * M * 3 + 1) * lpC g ^ (tkA * M * 3) * K ^ (tkA * M * 3) :=
          Nat.mul_le_mul_left _ hKn
      _ = 1 * ((tkA * M * 3 + 1) * (lpC g ^ (tkA * M * 3) * K ^ (tkA * M * 3))) := by ring
      _ ≤ 100 * ((tkA * M * 3 + 1) * (lpC g ^ (tkA * M * 3) * K ^ (tkA * M * 3))) :=
          Nat.mul_le_mul_right _ (by norm_num)
  have hfin : (LightPartialBad (tkA * M) g (M / d)).card * K * c ≤
      ((tkA * M) * 3).factorial ^ 6 * c := by
    calc (LightPartialBad (tkA * M) g (M / d)).card * K * c
        = (LightPartialBad (tkA * M) g (M / d)).card * (K * c) := by ring
      _ ≤ (LightPartialBad (tkA * M) g (M / d)).card * (tkA * M * 3) ^ (2 * k) :=
          Nat.mul_le_mul_left _ hKc
      _ ≤ (LightPartialBad (tkA * M) g (M / d)).card * (tkA * M * 3) ^ (M / d / 6) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk6)
      _ ≤ (tkA * M * 3 + 1) * (lpC g ^ (tkA * M * 3) *
            ((tkA * M) * 3).factorial ^ 6) := h
      _ = ((tkA * M) * 3).factorial ^ 6 * c := by rw [hc]; ring
  exact Nat.le_of_mul_le_mul_right hfin hpos

/-- **The light partial event has mass at most `ε`**, for all large `M`. -/
theorem eventually_card_lightPartialBad_eps (g : ℕ) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    ((LightPartialBad (tkA * M) g (M / d)).card : ℝ) ≤
      ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈1 / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hKε : 1 / ε ≤ (K : ℝ) := by
    rw [hK]; push_cast; linarith [Nat.le_ceil (1 / ε)]
  filter_upwards [eventually_ge_atTop
    (max (24 * d) (((lpC g * K) ^ (36 * tkA * d)) ^ 2))] with M hM
  have h := card_lightPartialBad_mul_K (g := g) hd (K := K) (by omega) (le_of_max_le_left hM)
    (le_of_max_le_right hM)
  exact le_eps_of_mul_natCast_le (by positivity) hε hKε (by exact_mod_cast h)

/-! ### The union of the bad events at level `L` -/

open Classical in
/-- **The bad events at level `L`**: excess, expansion, more than `L` deletions, cuts, unique
neighbours and automorphisms at level `L`, the kernel event with exemptions, and the two light
events. -/
noncomputable def whpBad (L M : ℕ) : Finset (Sample (tkA * M)) :=
  ((((((((excessBadUpTo (tkA * M) 9 ∪ expBad (tkA * M) (radiusOf M)) ∪ delBadL (tkA * M) L) ∪
    cutBad (tkA * M) (3 * M)) ∪ unBad (tkA * M) L (3 * M + 1) (tkA * M * 3 / 128)) ∪
      autBad (tkA * M) L (tkA * M * 3 / 128)) ∪ kerExBad M) ∪
        lightBad (tkA * M) retrG (M / 800)) ∪ LightPartialBad (tkA * M) lpG (M / 250))

/-- **Outside `whpBad L M` the sample has the SR⁻ lower bound.** -/
theorem srLowerBoundSample_of_not_mem_whpBad {L M : ℕ} (hM1 : 1 ≤ M) (hMd : 1000000 * L ≤ M)
    (hMp : prBs lpK ≤ M) {ω : Sample (tkA * M)} (hω : ω ∉ whpBad L M) : SRLowerBoundSample M ω := by
  classical
  simp only [whpBad, Finset.mem_union, not_or] at hω
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hω
  have hdel : DelOK ω L := by
    by_contra h
    exact h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine srLowerBoundSample_of_events hM1 hMd hMp (noExcessUpTo_of_not_mem h1) (expOK_of_not_mem h2)
    hdel ?_ ?_ ?_ h7 h8 h9
  · by_contra h
    exact h4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · by_contra h
    exact h5 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · intro π hπ
    by_contra h
    exact h6 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel, π, by omega, hπ⟩)

/-- **The mass of the bad events at level `L`**: at most `4 · 108^4 / (L + 1) + 8 ε`, for all
large `M`; and the side conditions on `M`. -/
theorem eventually_card_whpBad (L : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 ≤ M ∧ 1000000 * L ≤ M ∧ prBs lpK ≤ M) ∧
    ((whpBad L M).card : ℝ) ≤
      (4 * 108 ^ 4 / ((L : ℝ) + 1) + 8 * ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
  classical
  filter_upwards [eventually_chain_bounds_eps hε, eventually_small_eps hε,
    eventually_unL_small L hε, eventually_aut_small, eventually_card_kerExBad_eps hε,
    eventually_card_lightBad_eps hε, eventually_card_lightPartialBad_eps lpG (d := 250)
      (by norm_num) hε,
    eventually_ge_atTop (max (1000000 * L + 1600)
      (max (prBs lpK) ⌈(8 * 216 ^ 2 : ℝ) / ε⌉₊))] with M hch hsm hunsm hB hker hlight hlp hMge
  obtain ⟨-, hex, -, -, -, hcut, -, -⟩ := hch
  have hautsm := hsm.2.2.2.1
  have hML : 1000000 * L + 1600 ≤ M := le_trans (le_max_left _ _) hMge
  have hMp : prBs lpK ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMge
  have hMC : (8 * 216 ^ 2 : ℝ) / ε ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMge)
  clear hMge
  refine ⟨⟨by omega, by omega, hMp⟩, ?_⟩
  have ha1 : 1 ≤ tkA := by unfold tkA; norm_num
  have hM1' : 1 ≤ M := by omega
  have hNM : M ≤ tkA * M := Nat.le_mul_of_pos_left M (by unfold tkA; norm_num)
  set N := tkA * M with hN
  have hN0 : 0 < N := by omega
  have hF : (0 : ℝ) < ((N * 3).factorial : ℝ) ^ 6 := by positivity
  set F := ((N * 3).factorial : ℝ) ^ 6
  -- expansion
  have h2 := card_expBad_mul_le (N := N) hN0 (R := radiusOf M) (by
    show 216 ^ 3 * radiusOf M ≤ tkA * M * 3
    unfold radiusOf tkA
    norm_num
    omega)
  have hn : (8 * 216 ^ 2 : ℝ) / ε ≤ ((N * 3 : ℕ) : ℝ) :=
    hMC.trans (by exact_mod_cast (by omega : M ≤ N * 3))
  have hexp : ((expBad N (radiusOf M)).card : ℝ) ≤ ε * F :=
    le_eps_of_mul_le (by positivity) hε (by norm_num) hn h2
  -- deletions
  have h3 := card_delBadL_le hN0 (by omega) L
  have hdel : ((delBadL N L).card : ℝ) ≤ 4 * 108 ^ 4 / ((L : ℝ) + 1) * F := by
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hL1]
    exact h3
  -- unique neighbours
  have h6 := card_unBad_le (N := N) (L := L) (s₀ := 3 * M + 1) (s₁ := tkA * M * 3 / 128)
    (θ₀ := 1 / tkA) hN0 (by positivity) (by
      have : (1 / (tkA : ℝ)) * ((N * 3 : ℕ) : ℝ) = 3 * M := by
        simp only [N]; push_cast; field_simp
      rw [this]; exact_mod_cast (by omega : 3 * M ≤ 3 * M + 1)) (by omega) (by
      show 128 * (tkA * M * 3 / 128) ≤ N * 3
      simp only [N]
      exact Nat.mul_div_le _ _)
  have h6' := unBoundL_le L hM1'
  have hun : ((unBad N L (3 * M + 1) (tkA * M * 3 / 128)).card : ℝ) ≤ ε * F := by
    have h7 : ((unBad N L (3 * M + 1) (tkA * M * 3 / 128)).card : ℝ) ≤
        F * (unConstL L * (M : ℝ) ^ (L + 12) * ((1 / 3) ^ 3) ^ M) := by
      refine h6.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6' hF.le
    have := mul_le_mul_of_nonneg_left hunsm.le hF.le
    linarith
  -- automorphisms
  have hs8 : 8 * L ≤ tkA * M * 3 / 128 := by unfold tkA; omega
  have hn8 : Real.exp (8 * asymC) ≤ ((N * 3 : ℕ) : ℝ) := by
    refine hB.2.trans ?_
    exact_mod_cast (by omega : M ≤ N * 3)
  have h7 := card_autBad_le (N := N) hN0 (L := L) hs8 hn8
  have h7' := autBound_le hM1'
  have haut : ((autBad N L (tkA * M * 3 / 128)).card : ℝ) ≤ ε * F := by
    have h8 : ((autBad N L (tkA * M * 3 / 128)).card : ℝ) ≤
        F * (autConst * (M : ℝ) ^ 3 * (Real.exp (-1)) ^ M) := by
      refine h7.trans ?_
      exact mul_le_mul_of_nonneg_left (by simpa [N] using h7') hF.le
    have := mul_le_mul_of_nonneg_left hautsm.le hF.le
    linarith
  have hgoal : (((((((((excessBadUpTo N 9 ∪ expBad N (radiusOf M)) ∪ delBadL N L) ∪
    cutBad N (3 * M)) ∪ unBad N L (3 * M + 1) (tkA * M * 3 / 128)) ∪
      autBad N L (tkA * M * 3 / 128)) ∪ kerExBad M) ∪
        lightBad N retrG (M / 800)) ∪ LightPartialBad N lpG (M / 250)).card : ℝ) ≤
      (4 * 108 ^ 4 / ((L : ℝ) + 1) + 8 * ε) * F := by
    generalize excessBadUpTo N 9 = A1 at *
    generalize expBad N (radiusOf M) = A2 at *
    generalize delBadL N L = A3 at *
    generalize cutBad N (3 * M) = A4 at *
    generalize unBad N L (3 * M + 1) (tkA * M * 3 / 128) = A5 at *
    generalize autBad N L (tkA * M * 3 / 128) = A6 at *
    generalize kerExBad M = A7 at *
    generalize lightBad N retrG (M / 800) = A8 at *
    generalize LightPartialBad N lpG (M / 250) = A9 at *
    have u8 := Finset.card_union_le (((((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5) ∪ A6) ∪ A7) ∪ A8) A9
    have u7 := Finset.card_union_le ((((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5) ∪ A6) ∪ A7) A8
    have u6 := Finset.card_union_le (((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5) ∪ A6) A7
    have u5 := Finset.card_union_le ((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5) A6
    have u4 := Finset.card_union_le (((A1 ∪ A2) ∪ A3) ∪ A4) A5
    have u3 := Finset.card_union_le ((A1 ∪ A2) ∪ A3) A4
    have u2 := Finset.card_union_le (A1 ∪ A2) A3
    have u1 := Finset.card_union_le A1 A2
    have r1 : (((((((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5) ∪ A6) ∪ A7) ∪ A8) ∪ A9).card : ℝ) ≤
        A1.card + A2.card + A3.card + A4.card + A5.card + A6.card + A7.card + A8.card +
          A9.card := by
      exact_mod_cast (by omega : ((((((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5) ∪ A6) ∪ A7) ∪ A8) ∪ A9).card ≤
        A1.card + A2.card + A3.card + A4.card + A5.card + A6.card + A7.card + A8.card + A9.card)
    linarith
  exact hgoal

end RandomXor

end Redundancy
