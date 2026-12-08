import Redundancy.Cnf.Sparse.Signs
import Redundancy.Cnf.LocalDeficit.NearRigidLonely

/-!
# Elementary inequalities for occurrence sparsity

Sums over images, powers, binomial bounds and fourth roots used in the occurrence-sparsity
estimates, and the occurrence constants. Used for Theorem 2.
-/

/-! ## Occurrence sparsity -/

namespace Redundancy

namespace Cnf

open Finset RandomXor Counting Filter

namespace Sparse

variable {P N : ℕ}

theorem sum_image_le_nat {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (g : β → ℕ) :
    ∑ b ∈ S.image f, g b ≤ ∑ a ∈ S, g (f a) := by
  classical
  calc ∑ b ∈ S.image f, g b ≤ ∑ b ∈ S.image f, ∑ a ∈ S.filter (fun a => f a = b), g (f a) := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
        exact single_le_sum (f := fun a' => g (f a')) (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨ha, rfl⟩)
    _ = ∑ a ∈ S, g (f a) := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha) _

/-! ### Slots into a set -/

/-! ### One set `M` -/

theorem pow_card_le_of {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : ℕ} (h : a ≤ b) :
    x ^ b ≤ x ^ a := pow_le_pow_of_le_one hx0 hx1 h

/-! ### All sets of one size -/

/-- `C(n, t) ≤ (3n/t)^t`. -/
theorem choose_le_three_div_pow' (n t : ℕ) (ht : 1 ≤ t) :
    (n.choose t : ℝ) ≤ (3 * n / t) ^ t := by
  have h1 : t.factorial * n.choose t ≤ n ^ t := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have h2 := pow_le_three_pow_mul_factorial t
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have h1' : (t.factorial : ℝ) * n.choose t ≤ (n : ℝ) ^ t := by exact_mod_cast h1
  have h2' : (t : ℝ) ^ t ≤ 3 ^ t * t.factorial := by exact_mod_cast h2
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
  have hc0 : (0 : ℝ) ≤ n.choose t := by positivity
  calc (n.choose t : ℝ) * (t : ℝ) ^ t ≤ (n.choose t : ℝ) * (3 ^ t * t.factorial) :=
        mul_le_mul_of_nonneg_left h2' hc0
    _ = 3 ^ t * ((t.factorial : ℝ) * n.choose t) := by ring
    _ ≤ 3 ^ t * (n : ℝ) ^ t := mul_le_mul_of_nonneg_left h1' (by positivity)

/-! ### All sizes up to `n / occurrenceRadius P` -/

/-! ### With high probability -/

/-! ### Polynomial radius: `t_max = n / (4374 P²)` at `C ≥ 8`

The loss in is the factor `(1 + 8x)^{2PN} = e^{Θ(P t)}` from summing
over all position sets. Splitting the slot exponent as `4|Z| ≥ 6|K| + (Ct + 1)` instead (with
`u = x^{1/4}`) gives `u^{Ct+1} (1 + 8u^6)^{2PN} ≤ u^{Ct+1} e^{16 P u² t / 3}`, and
`P u² = P √x ≤ 1` once `x ≤ 1/P²`. So for `C ≥ 8` one size `t` costs at most `(2187 t/n)^t`
(`card_badT_le_poly`), and `t_max = n / occurrenceExponent P` with `occurrenceExponent P = 4374 P²`
suffices
(`occSparse_whp_poly`). Here `ln(1/c) = ln 4374 + 2 ln P ≈ 8.4 + 2 ln P`. -/

/-- The quartic root of `x`. -/
noncomputable def qrt (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

theorem qrt_nonneg (x : ℝ) : 0 ≤ qrt x := Real.sqrt_nonneg _

theorem qrt_pow_four {x : ℝ} (hx : 0 ≤ x) : qrt x ^ 4 = x := by
  unfold qrt
  rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

theorem qrt_le_one {x : ℝ} (hx1 : x ≤ 1) : qrt x ≤ 1 := by
  unfold qrt
  rw [Real.sqrt_le_one, Real.sqrt_le_one]
  · exact hx1

/-! ### Absolute radius: `t_max = n / 2^16` at `C ≥ P/4`

With the quartic split, one size `t` costs at most
`(3x)^t · e^{16 P t u²/3} u^{(C−8)t}` (`u = x^{1/4}`). For `x ≤ 2^{-16}`, `u ≤ 1/16` and
`16 P u² / 3 ≤ P/48 ≤ C − 8` as soon as `4C ≥ P ≥ 40`, so the last two factors are at most
`(e/16)^{(C−8)t} ≤ 1`, and one size costs at most `(3t/n)^t` (`card_badT_le_const`). Hence
`occSparse_whp_const`: `t_max = n / 2^16`, an absolute constant `c = 2^{-16}`
(`ln(1/c) ≈ 11.1`), for every `C ≥ P/4` and `P ≥ 40`. -/

/-- The absolute size denominator `2^16`. -/
def occurrenceConstant : ℕ := 2 ^ 16

/-- `(1 + 8 u^6)^{2PN} ≤ e^{16 P t u² / 3}` for `u = (t/3N)^{1/4}`. -/
theorem one_add_pow_le_exp (t : ℕ) (hN : 0 < N) :
    (1 + 8 * qrt ((t : ℝ) / (N * 3 : ℕ)) ^ 6) ^ (2 * P * N) ≤
      Real.exp (16 / 3 * P * t * qrt ((t : ℝ) / (N * 3 : ℕ)) ^ 2) := by
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast (show 0 < N * 3 by omega)
  set x : ℝ := (t : ℝ) / (N * 3 : ℕ) with hx
  have hx0 : 0 ≤ x := by positivity
  set u := qrt x
  have hu4 : u ^ 4 = x := qrt_pow_four hx0
  have hu6 : u ^ 6 = x * u ^ 2 := by rw [← hu4]; ring
  calc (1 + 8 * u ^ 6) ^ (2 * P * N) ≤ Real.exp (8 * u ^ 6) ^ (2 * P * N) := by
        gcongr
        have := Real.add_one_le_exp (8 * u ^ 6)
        linarith
    _ = Real.exp ((2 * P * N : ℕ) * (8 * u ^ 6)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (16 / 3 * P * t * u ^ 2) := by
        congr 1
        push_cast
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        rw [hu6, hx]
        push_cast
        field_simp
        ring

end Sparse

end Cnf

end Redundancy
