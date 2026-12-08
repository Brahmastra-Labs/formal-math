import Redundancy.Xor.UniqueNeighboursCount
import Redundancy.Models.LayeredXor.Basic

/-!
# Unique neighbours at linear scale

The random 3-XOR systems with unique neighbours at linear scale, and the consequences for inert
substitutions. Used for Theorem 1.
-/

/-! ## Linear unique neighbours on the layered systems

A sixth bad event joins the five : a variable set `S` with
`t < |S| ≤ n / 128` that no position outside the deletions meets in exactly one variable. By
it has probability at most a polynomial in `M` times `3^{-3M}`, so a good sample still
exists (`exists_good_sample_un`). Its kept system has **unique neighbours up to `n / 128`**
(`kept_hasUniqueNbr_linear`; the small sets by the expansion ).

The system-level consequences (on the PR-safe systems ) are in
`Redundancy.Xor.InertSubstitutionsSystems`
(). -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism Filter Topology

/-! ### The asymptotic estimate -/

/-- The constant in front of `M^{L + 12} (3^{-3})^M`. -/
noncomputable def unConst : ℝ :=
  ((delL : ℝ) + 1) * (6 * tkA : ℝ) ^ delL *
    (8 ^ delL * (3 * delL + 1) * (24 * (tkA : ℝ) ^ 2)) ^ 6 /
      (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * delL + 4) * (3 / 2)

theorem no1Const_le {M : ℕ} (hM : 1 ≤ M) :
    no1Const (tkA * M) delL ≤ 8 ^ delL * (3 * delL + 1) * (24 * (tkA : ℝ) ^ 2) * (M : ℝ) ^ 2 := by
  unfold no1Const
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : (1 : ℝ) ≤ tkA := by unfold tkA; norm_num
  have e1 : (((tkA * M * 3 : ℕ) : ℝ) + 1) ≤ 4 * tkA * M := by push_cast; nlinarith
  have e2 : 3 * (((tkA * M : ℕ) : ℝ) + 1) ≤ 6 * tkA * M := by push_cast; nlinarith
  have h0 : (0 : ℝ) ≤ 8 ^ delL * (3 * delL + 1) := by positivity
  calc (8 : ℝ) ^ delL * (3 * delL + 1) * (((tkA * M * 3 : ℕ) : ℝ) + 1) *
        (3 * (((tkA * M : ℕ) : ℝ) + 1))
      ≤ 8 ^ delL * (3 * delL + 1) * (4 * tkA * M) * (6 * tkA * M) := by gcongr
    _ = _ := by ring

theorem unBound_le {M : ℕ} (hM : 1 ≤ M) :
    ((delL : ℝ) + 1) * (6 * ((tkA * M : ℕ) : ℝ)) ^ delL * no1Const (tkA * M) delL ^ 6 /
        (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * delL + 4) * (3 / 2) * (1 / 3) ^ (3 * M + 1) ≤
      unConst * (M : ℝ) ^ (delL + 12) * ((1 / 3) ^ 3) ^ M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc0 : 0 ≤ no1Const (tkA * M) delL := by unfold no1Const; positivity
  have h1 := no1Const_le hM
  have hq : (0 : ℝ) < (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * delL + 4) := by
    unfold tkA; positivity
  have e1 : (6 * ((tkA * M : ℕ) : ℝ)) ^ delL = (6 * tkA : ℝ) ^ delL * (M : ℝ) ^ delL := by
    push_cast; rw [← mul_pow]; ring
  have h6 : no1Const (tkA * M) delL ^ 6 ≤
      (8 ^ delL * (3 * delL + 1) * (24 * (tkA : ℝ) ^ 2)) ^ 6 * (M : ℝ) ^ 12 := by
    calc no1Const (tkA * M) delL ^ 6 ≤
          (8 ^ delL * (3 * delL + 1) * (24 * (tkA : ℝ) ^ 2) * (M : ℝ) ^ 2) ^ 6 :=
          pow_le_pow_left₀ hc0 h1 6
      _ = _ := by ring
  have e3 : ((1 : ℝ) / 3) ^ (3 * M + 1) ≤ ((1 / 3) ^ 3) ^ M := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold unConst
  rw [e1]
  have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 3) ^ (3 * M + 1) := by positivity
  calc ((delL : ℝ) + 1) * ((6 * tkA : ℝ) ^ delL * (M : ℝ) ^ delL) *
        no1Const (tkA * M) delL ^ 6 / (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * delL + 4) * (3 / 2) *
          (1 / 3) ^ (3 * M + 1)
      ≤ ((delL : ℝ) + 1) * ((6 * tkA : ℝ) ^ delL * (M : ℝ) ^ delL) *
        ((8 ^ delL * (3 * delL + 1) * (24 * (tkA : ℝ) ^ 2)) ^ 6 * (M : ℝ) ^ 12) /
          (8 * (1 / (tkA : ℝ)) / 3) ^ (6 * delL + 4) * (3 / 2) * ((1 / 3) ^ 3) ^ M := by
        gcongr
    _ = _ := by rw [pow_add]; ring

/-! ### A good sample with linear unique neighbours -/

end RandomXor

end Redundancy
