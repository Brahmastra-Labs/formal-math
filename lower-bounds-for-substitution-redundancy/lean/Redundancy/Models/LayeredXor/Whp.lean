import Redundancy.Models.LayeredXor.GoodSampleMasses

/-!
# Random 3-XOR systems: the SR⁻ lower bound with high probability

The SR⁻ lower bound on random 3-XOR systems with probability tending to one
(`random3Xor_sr_lowerBound_whp`). Serves Theorem 1.
-/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-! ### Probability tending to one -/

open Classical in
/-- **The size lower bound of full SR⁻ holds with high probability.** For every `ε > 0` and all
large `M`, at least a `1 − ε` fraction of the `(n!)^6` samples of the layered distribution on
`n = 3 · tkA · M` variables has `SRLowerBoundSample M ω`. -/
theorem random3Xor_sr_lowerBound_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) => SRLowerBoundSample M ω).card : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈(8 * 108 ^ 4 : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  have hLε : (8 * 108 ^ 4 : ℝ) / ε ≤ L := by rw [hL]; exact Nat.le_ceil _
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdel : 4 * 108 ^ 4 / ((L : ℝ) + 1) ≤ ε / 2 := by
    have h1 : (8 * 108 ^ 4 : ℝ) ≤ L * ε := (div_le_iff₀ hε).mp hLε
    rw [div_le_iff₀ hL1]
    nlinarith
  filter_upwards [eventually_card_whpBad L (ε := ε / 16) (by positivity)] with M hM
  obtain ⟨⟨hM1, hMd, hMp⟩, hc⟩ := hM
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ SRLowerBoundSample M ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2 (srLowerBoundSample_of_not_mem_whpBad hM1 hMd hMp hcon)
  have h1 : ((univ.filter fun ω : Sample (tkA * M) => ¬ SRLowerBoundSample M ω).card : ℝ) ≤
      ((whpBad L M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Sample (tkA * M)))) (fun ω => SRLowerBoundSample M ω)
  rw [Finset.card_univ, card_sample] at htot
  have htot' : ((univ.filter fun ω : Sample (tkA * M) => SRLowerBoundSample M ω).card : ℝ) +
      ((univ.filter fun ω : Sample (tkA * M) => ¬ SRLowerBoundSample M ω).card : ℝ) =
      (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
    exact_mod_cast htot
  have hF : (0 : ℝ) ≤ (((tkA * M) * 3).factorial : ℝ) ^ 6 := by positivity
  have h2 : (4 * 108 ^ 4 / ((L : ℝ) + 1) + 8 * (ε / 16)) *
      (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith) hF
  linarith

/-! ### The statement with an explicit constant -/

/-! ### Unsatisfiable means an odd dependency -/

/-! ### Random charges -/

end RandomXor

end Redundancy
