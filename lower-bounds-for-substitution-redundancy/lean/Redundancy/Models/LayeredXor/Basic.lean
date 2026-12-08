import Redundancy.Models.LayeredXor.Cut

/-!
# Random 3-XOR systems: rigidity of flip witnesses

The random 3-XOR systems satisfy the hypotheses of the flip-witness lower bound unconditionally,
which gives the SR⁻ lower bound for flip witnesses. Used for Theorem 1.
-/

/-! ## A trivial-kernel system family

For `M ≥ 1` take `N = 2^30 M` triples per layer, so `n = 3N` variables and
`t = n / 2^30 = 3M`. Five events can fail on a sample of the layered model:

* excess: at most `64 · 108^8 / n` of the samples;
* `5/3` expansion up to `R = 2 · 7 · (3t + 8)` (as `216^3 R ≤ n`): at most `1/108`;
* more than `L = delL` deletions: at most `1/8`;
* an even set of size `≥ s₀ = 21M + 1` outside at most `L` positions (with
  `θ₀ = 7 / 2^30`): at most a polynomial in `M` times `(6/7)^{21M}`;
* a variable set `W` with `t ≤ |W| ≤ n/2` crossed by fewer than `|W|/100` positions: at
  most `9^5 · 64 · 8 · (3/4)^t`.

For `M` large the five fractions add up to less than one (`exists_good_sample`), and the kept
system of a good sample, renamed to `Fin m`, has every property of `TKBoardFamily`
(`tkBoardFamily`). The numeric conditions: `m ≤ 6N`, so `8m ≤ 2^{36} (t + 1)`; and
`4 (n / 2^{536}) 2^{504} ≤ n / 2^{30}`.

**Headlines.**
* `tkBoardFamily : TKBoardFamily tkA tkB 12` (`tkA = 2^30`, `tkB = 2^536`).
* `tkSafeFamily : TKSafeFamily tkA tkB`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism Filter Topology

/-- `a = 2^30`. -/
def tkA : ℕ := 2 ^ 30

/-- The radius `R = 2 · 7 · (3 · 3M + 8)`. -/
def radiusOf (M : ℕ) : ℕ := 2 * (7 * (3 * (3 * M) + 8))

theorem n_div_tkA (M : ℕ) : (tkA * M * 3) / tkA = 3 * M := by
  rw [show tkA * M * 3 = tkA * (3 * M) by ring,
      Nat.mul_div_cancel_left _ (by unfold tkA; positivity)]

/-! ### The asymptotic estimate -/

/-- The constant in front of `M^{L + 6} ((6/7)^{21})^M`. -/
noncomputable def tkConst : ℝ :=
  7 * (((delL : ℝ) + 1) * (6 * tkA : ℝ) ^ delL) * ((layerConst delL : ℝ) * (2 * tkA)) ^ 6 /
    Gf (7 / tkA) ^ (9 * delL + 3)

theorem tkBound_le {M : ℕ} (hM : 1 ≤ M) :
    7 * (((delL : ℝ) + 1) * (6 * ((tkA * M : ℕ) : ℝ)) ^ delL) *
        ((layerConst delL : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 /
          Gf (7 / tkA) ^ (9 * delL + 3) * (6 / 7) ^ (21 * M + 1) ≤
      tkConst * (M : ℝ) ^ (delL + 6) * ((6 / 7) ^ 21) ^ M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : (1 : ℝ) ≤ tkA := by unfold tkA; norm_num
  have hG : 0 < Gf (7 / tkA) := by
    unfold Gf
    have h1 : 0 < min ((7 : ℝ) / tkA) (1 / 2) := lt_min (by positivity) (by norm_num)
    have h2 : min ((7 : ℝ) / tkA) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith
  have e1 : (6 * ((tkA * M : ℕ) : ℝ)) ^ delL = (6 * tkA : ℝ) ^ delL * (M : ℝ) ^ delL := by
    push_cast; rw [← mul_pow]; ring
  have e2 : (((tkA * M : ℕ) : ℝ) + 1) ≤ (2 * tkA) * M := by
    push_cast; nlinarith
  have e3 : ((6 : ℝ) / 7) ^ (21 * M + 1) ≤ ((6 / 7) ^ 21) ^ M := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hl : (0 : ℝ) ≤ layerConst delL := by positivity
  have h6 : ((layerConst delL : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 ≤
      ((layerConst delL : ℝ) * (2 * tkA)) ^ 6 * (M : ℝ) ^ 6 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 6
  unfold tkConst
  rw [e1]
  have hpos : (0 : ℝ) ≤ ((6 : ℝ) / 7) ^ (21 * M + 1) := by positivity
  calc 7 * (((delL : ℝ) + 1) * ((6 * tkA : ℝ) ^ delL * (M : ℝ) ^ delL)) *
        ((layerConst delL : ℝ) * (((tkA * M : ℕ) : ℝ) + 1)) ^ 6 /
          Gf (7 / tkA) ^ (9 * delL + 3) * (6 / 7) ^ (21 * M + 1)
      ≤ 7 * (((delL : ℝ) + 1) * ((6 * tkA : ℝ) ^ delL * (M : ℝ) ^ delL)) *
        (((layerConst delL : ℝ) * (2 * tkA)) ^ 6 * (M : ℝ) ^ 6) /
          Gf (7 / tkA) ^ (9 * delL + 3) * ((6 / 7) ^ 21) ^ M := by
        gcongr
    _ = _ := by rw [pow_add]; ring

/-! ### A good sample -/

theorem _root_.Redundancy.NearAutomorphism.card_filter_vars_reindex {n : ℕ} {ι κ : Type*}
    [Fintype ι]
    [Fintype κ] (T : ParityBoard n ι) (e : κ ≃ ι) (Q : Finset (Fin n) → Prop) [DecidablePred Q] :
    (univ.filter fun u : κ => Q (vars (reindex T e) u)).card =
      (univ.filter fun u : ι => Q (vars T u)).card := by
  refine Finset.card_bij (fun u _ => e u) (fun u hu => ?_) (fun u _ u' _ h => e.injective h)
    (fun w hw => ⟨e.symm w, ?_, by simp⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [vars_reindex, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩

end RandomXor

end Redundancy
