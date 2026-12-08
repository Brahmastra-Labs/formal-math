import Redundancy.OtherSystems.PCDegreeRandomCnf

/-!
# Consequences of Pang's degree–size relation

Dag-like Res(⊕) needs `exp(Ω(n))` lines on random 3-CNF formulas, from the polynomial calculus
degree over `𝔽₂` and Pang's degree–size relation. Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Dag-like Res(⊕) on random 3-CNF; the field of the degree

**Not claimed.** The separation of Res(⊕) from resolution over linear equations modulo an odd
prime (Pang, Corollary 7.3) needs the relation at odd `p` and a proof system over `𝔽_p`;
neither is in this development. The constant `xorLineRate P` is far from optimal. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset Filter ARLowerBound DRATNonlin PolyCalc Counting

variable {P N : ℕ}

/-- **The rate** of the exponential lower bound: `1 / (200 (28 (108P)^{4P+1})²)`. -/
noncomputable def xorLineRate (P : ℕ) : ℝ :=
  1 / (200 * ((28 * (108 * P) ^ (4 * P + 1) : ℕ) : ℝ) ^ 2)

/-- The exponent of `sparse_xor_size` is linear in `N`. -/
theorem xorLineRate_mul_le (hP : 1 ≤ P) (hN : 28 * (108 * P) ^ (4 * P + 1) ≤ N) :
    xorLineRate P * N ≤
      (pcDegree P N : ℝ) ^ 2 / (50 * (((N * 3 : ℕ) : ℝ) + 1)) := by
  set B := 28 * (108 * P) ^ (4 * P + 1) with hB
  have hBpos : 0 < B := by positivity
  have hlin := pcDegree_linear hP N
  rw [← hB] at hlin
  have hNd : N ≤ pcDegree P N * B := by
    have : (pcDegree P N + 1) * B = pcDegree P N * B + B := by ring
    omega
  have hN1 : 1 ≤ N := hBpos.trans_le hN
  have h1 : (N : ℝ) ≤ (pcDegree P N : ℝ) * (B : ℝ) := by exact_mod_cast hNd
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h2 : (N : ℝ) ^ 2 ≤ ((pcDegree P N : ℝ) * (B : ℝ)) ^ 2 := pow_le_pow_left₀ hN0 h1 2
  unfold xorLineRate
  rw [← hB, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [h2, mul_le_mul_of_nonneg_left hN1R hN0]

end Sparse

end Cnf

end Redundancy
