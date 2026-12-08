import Redundancy.Xor.AssembleGood
import Redundancy.Xor.UniqueNeighboursGood
import Redundancy.Xor.KernelExemptionsCount

/-!
# Random 3-XOR systems: the bad events

The probabilities of the bad events, the vanishing ones made arbitrarily small. Used for Theorem 1.
-/

/-! ## Sharper masses of the bad events

`eventually_chain_bounds` bounds each of the seven bad events of the
good-sample chain by mass `1/8` (the expansion event by `1/108`). Five of the seven bounds, and
the bound of the kernel event with exemptions, tend to `0` as `M → ∞`; the `1/8` was
only a convenient threshold. Here the same counts are run with an arbitrary threshold `ε > 0`.

* `eventually_chain_bounds_eps`: for every `ε > 0` and all large `M`, the excess, kernel, cut,
  unique-neighbour and automorphism events each have mass at most `ε`; the expansion event has
  mass at most `1/108` and the deletion event at most `1/8` (these two bounds do not tend to
  `0`: the first is a geometric series, the second is Markov's inequality at the fixed
  threshold `delL`).
* `eventually_card_kerExBad_eps`: `|kerExBad M| ≤ ε (n!)^6`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-- The five vanishing estimates are eventually below any `ε > 0`. -/
theorem eventually_small_eps {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    tkConst * (M : ℝ) ^ (delL + 6) * ((6 / 7) ^ 21) ^ M < ε ∧
    (9 ^ 5 * 64 * 8 : ℝ) * ((3 / 4) ^ 3) ^ M < ε ∧
    unConst * (M : ℝ) ^ (delL + 12) * ((1 / 3) ^ 3) ^ M < ε ∧
    autConst * (M : ℝ) ^ 3 * (Real.exp (-1)) ^ M < ε ∧
    kerExConst * (M : ℝ) ^ 13 * (1 / 2) ^ M < ε := by
  have hr1 : |((6 : ℝ) / 7) ^ 21| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (delL + 6) hr1).const_mul tkConst
  rw [mul_zero] at h1
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (3 / 4) ^ 3)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num))).const_mul (9 ^ 5 * 64 * 8 : ℝ)
  rw [mul_zero] at h2
  have hr3 : |((1 : ℝ) / 3) ^ 3| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
  have h3 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (delL + 12) hr3).const_mul unConst
  rw [mul_zero] at h3
  have hr4 : |Real.exp (-1)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have h4 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hr4).const_mul autConst
  rw [mul_zero] at h4
  have hr5 : |((1 : ℝ) / 2)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    norm_num
  have h5 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 13 hr5).const_mul kerExConst
  rw [mul_zero] at h5
  filter_upwards [h1.eventually (gt_mem_nhds hε), h2.eventually (gt_mem_nhds hε),
    h3.eventually (gt_mem_nhds hε), h4.eventually (gt_mem_nhds hε),
    h5.eventually (gt_mem_nhds hε)] with M a1 a2 a3 a4 a5
  refine ⟨?_, a2, ?_, ?_, ?_⟩
  · rw [mul_assoc]; exact a1
  · rw [mul_assoc]; exact a3
  · rw [mul_assoc]; exact a4
  · rw [mul_assoc]; exact a5

/-- **The masses of the seven bad events, with threshold `ε`**, for all large `M`. -/
theorem eventually_chain_bounds_eps {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ChainNum M ∧
    ((excessBadUpTo (tkA * M) 9).card : ℝ) ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 ∧
    ((expBad (tkA * M) (radiusOf M)).card : ℝ) * 216 ≤
      2 * (((tkA * M) * 3).factorial : ℝ) ^ 6 ∧
    ((delBad (tkA * M)).card : ℝ) * 8 ≤ (((tkA * M) * 3).factorial : ℝ) ^ 6 ∧
    ((tkBad (tkA * M) delL (21 * M + 1)).card : ℝ) ≤
      ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 ∧
    ((cutBad (tkA * M) (3 * M)).card : ℝ) ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 ∧
    ((unBad (tkA * M) delL (3 * M + 1) (tkA * M * 3 / 128)).card : ℝ) ≤
      ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 ∧
    ((autBad (tkA * M) delL (tkA * M * 3 / 128)).card : ℝ) ≤
      ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
  filter_upwards [eventually_small_eps hε, eventually_aut_small,
    eventually_ge_atTop (max (200 * delL + 8) ⌈(81 * 108 ^ 9 : ℝ) / ε⌉₊)] with M hA hB hMge
  obtain ⟨h4'', h5'', h6'', h7'', -⟩ := hA
  have hMdel : 200 * delL + 8 ≤ M := le_trans (le_max_left _ _) hMge
  have hMC : (81 * 108 ^ 9 : ℝ) / ε ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hMge)
  clear hMge
  have ha1 : 1 ≤ tkA := by unfold tkA; norm_num
  have hM1' : 1 ≤ M := by omega
  have hNM : M ≤ tkA * M := Nat.le_mul_of_pos_left M (by omega)
  set N := tkA * M with hN
  have hN0 : 0 < N := by omega
  have hF : (0 : ℝ) < ((N * 3).factorial : ℝ) ^ 6 := by positivity
  set F := ((N * 3).factorial : ℝ) ^ 6
  have h1 := card_excessBadUpTo_le hN0 (J := 9) (by omega)
  have h2 := card_expBad_le (N := N) hN0 (R := radiusOf M) (by
    show 216 ^ 3 * radiusOf M ≤ tkA * M * 3
    unfold radiusOf tkA
    norm_num
    omega)
  have h3 := card_delBad_le hN0 (by omega)
  have h4 := card_tkBad_le (N := N) (L := delL) (s₀ := 21 * M + 1) (θ₀ := 7 / tkA) hN0
    (by positivity) (by
      have : (7 / (tkA : ℝ)) * ((N * 3 : ℕ) : ℝ) = 21 * M := by
        simp only [N]; push_cast; field_simp; ring
      rw [this]; push_cast; linarith) (by omega) (by omega)
  have h4' := tkBound_le hM1'
  rw [← hN] at h4'
  have h5 := card_cutBad_le (N := N) hN0 (t := 3 * M) (by omega)
  have h6 := card_unBad_le (N := N) (L := delL) (s₀ := 3 * M + 1) (s₁ := tkA * M * 3 / 128)
    (θ₀ := 1 / tkA) hN0 (by positivity) (by
      have : (1 / (tkA : ℝ)) * ((N * 3 : ℕ) : ℝ) = 3 * M := by
        simp only [N]; push_cast; field_simp
      rw [this]; exact_mod_cast (by omega : 3 * M ≤ 3 * M + 1)) (by omega) (by
      show 128 * (tkA * M * 3 / 128) ≤ N * 3
      simp only [N]
      exact Nat.mul_div_le _ _)
  have h6' := unBound_le hM1'
  have hn : (81 * 108 ^ 9 : ℝ) / ε ≤ ((N * 3 : ℕ) : ℝ) :=
    hMC.trans (by exact_mod_cast (by omega : M ≤ N * 3))
  have hex : ((excessBadUpTo N 9).card : ℝ) ≤ ε * F := by
    have h1' : ((excessBadUpTo N 9).card : ℝ) * ((N * 3 : ℕ) : ℝ) ≤ (81 * 108 ^ 9) * F := by
      have e : ((9 : ℕ) : ℝ) * ((9 : ℕ) : ℝ) * 108 ^ 9 = 81 * 108 ^ 9 := by norm_num
      rw [e] at h1
      exact h1
    have hc0 : (0 : ℝ) ≤ (excessBadUpTo N 9).card := by positivity
    have hC : (81 * 108 ^ 9 : ℝ) ≤ ((N * 3 : ℕ) : ℝ) * ε := (div_le_iff₀ hε).mp hn
    have h9 : (81 * 108 ^ 9 : ℝ) * ((excessBadUpTo N 9).card : ℝ) ≤
        (81 * 108 ^ 9 : ℝ) * (ε * F) := by
      calc (81 * 108 ^ 9 : ℝ) * ((excessBadUpTo N 9).card : ℝ)
          ≤ (((N * 3 : ℕ) : ℝ) * ε) * ((excessBadUpTo N 9).card : ℝ) :=
            mul_le_mul_of_nonneg_right hC hc0
        _ = (((excessBadUpTo N 9).card : ℝ) * ((N * 3 : ℕ) : ℝ)) * ε := by ring
        _ ≤ ((81 * 108 ^ 9) * F) * ε := mul_le_mul_of_nonneg_right h1' hε.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h9 (by positivity)
  have htk : ((tkBad N delL (21 * M + 1)).card : ℝ) ≤ ε * F := by
    have h5 : ((tkBad N delL (21 * M + 1)).card : ℝ) ≤
        F * (tkConst * (M : ℝ) ^ (delL + 6) * ((6 / 7) ^ 21) ^ M) := by
      refine h4.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4' hF.le
    have := mul_le_mul_of_nonneg_left h4''.le hF.le
    linarith
  have hcut : ((cutBad N (3 * M)).card : ℝ) ≤ ε * F := by
    rw [pow_mul, mul_assoc] at h5
    have := mul_le_mul_of_nonneg_left h5''.le hF.le
    linarith
  have hun : ((unBad N delL (3 * M + 1) (tkA * M * 3 / 128)).card : ℝ) ≤ ε * F := by
    have h7 : ((unBad N delL (3 * M + 1) (tkA * M * 3 / 128)).card : ℝ) ≤
        F * (unConst * (M : ℝ) ^ (delL + 12) * ((1 / 3) ^ 3) ^ M) := by
      refine h6.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6' hF.le
    have := mul_le_mul_of_nonneg_left h6''.le hF.le
    linarith
  have hs8 : 8 * delL ≤ tkA * M * 3 / 128 := by unfold tkA; omega
  have hn8 : Real.exp (8 * asymC) ≤ ((N * 3 : ℕ) : ℝ) := by
    refine hB.2.trans ?_
    exact_mod_cast (by omega : M ≤ N * 3)
  have h7 := card_autBad_le (N := N) hN0 (L := delL) hs8 hn8
  have h7' := autBound_le hM1'
  have haut : ((autBad N delL (tkA * M * 3 / 128)).card : ℝ) ≤ ε * F := by
    have h8 : ((autBad N delL (tkA * M * 3 / 128)).card : ℝ) ≤
        F * (autConst * (M : ℝ) ^ 3 * (Real.exp (-1)) ^ M) := by
      refine h7.trans ?_
      exact mul_le_mul_of_nonneg_left (by simpa [N] using h7') hF.le
    have := mul_le_mul_of_nonneg_left h7''.le hF.le
    linarith
  exact ⟨⟨hM1', by omega, by omega, by omega, by omega⟩, hex, h2, h3, htk, hcut, hun, haut⟩

/-- **The kernel event with exemptions has mass at most `ε`**, for all large `M`. -/
theorem eventually_card_kerExBad_eps {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    ((kerExBad M).card : ℝ) ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
  filter_upwards [eventually_small_eps hε, eventually_ge_atTop (256 * delL + 256)] with M hA hMge
  have hsm := hA.2.2.2.2
  have ha1 : 1 ≤ tkA := by unfold tkA; norm_num
  have hM1 : 1 ≤ M := by omega
  have hNM : M ≤ tkA * M := Nat.le_mul_of_pos_left M (by omega)
  have hLM : 128 * kerExL M ≤ M := by unfold kerExL; omega
  set N := tkA * M with hN
  have hN0 : 0 < N := by omega
  set F := ((N * 3).factorial : ℝ) ^ 6
  have hF : 0 < F := by positivity
  have h1 := card_tkBad_le_of_smallSets (N := N) (L := kerExL M) (s₀ := 18 * M)
    (θ₀ := 6 / tkA) hN0 (by positivity)
    (card_smallSets_le_lin N (kerExL M) (y := (2 : ℝ) ^ 38) (by norm_num))
    (by
      have : (6 / (tkA : ℝ)) * ((N * 3 : ℕ) : ℝ) = 18 * M := by
        have hne : (tkA : ℝ) ≠ 0 := by exact_mod_cast (by omega : tkA ≠ 0)
        rw [hN]; push_cast; field_simp; ring
      rw [this]; push_cast; exact le_refl _)
    (by omega) (by omega)
  have h2 := kerEx_bound hM1 hLM
  have h3 : ((kerExBad M).card : ℝ) ≤ F * (kerExConst * (M : ℝ) ^ 13 * (1 / 2) ^ M) := by
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hF.le
    rw [hN]
    exact h2
  have := mul_le_mul_of_nonneg_left hsm.le hF.le
  linarith

end RandomXor

end Redundancy
