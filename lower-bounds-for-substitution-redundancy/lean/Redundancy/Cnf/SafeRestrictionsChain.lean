import Redundancy.Xor.LightSystems
import Redundancy.Separation.SRVersusPR

/-!
# The PR⁻ chain with safe restrictions

The PR⁻ chain rebuilt on the sharper restriction lemma: the parameter relations, the `√m` threshold
and the linear constants. Used for Proposition 10.
-/

/-! ## The scaled PR⁻ chain with quadratic conditioning loss -/

namespace Redundancy

namespace SafeRestrictions

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR

/-! ### The parameters and the lower bound -/

/-- **The numeric conditions of the sharpened chain.** -/
def ScaledParams2 (m n t w b a K : ℕ) : Prop :=
  78 ≤ a ∧ 2 ^ 146 * m ≤ (w + 1) * 2 ^ a ∧ 4 * (b + 1) * 2 ^ a ≤ w + 1 ∧
    2 * (n * 2 ^ a + 2 ^ 144 * m) ≤ K * 2 ^ (2 * a) ∧ 1200 * (19 ^ 28 * (K + 43 * w)) ≤ t

theorem ScaledParams2.w_le {m n t w b a K : ℕ} (hp : ScaledParams2 m n t w b a K) : w ≤ t := by
  have h := hp.2.2.2.2
  have h1 : K + 43 * w ≤ 19 ^ 28 * (K + 43 * w) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-! ### The new parameter relations -/

/-! ### The relations are attained: PR⁻ ≥ 2^{Ω(t²/m)} -/

/-- The rigidity denominator `1200 · 19^{28} · 44`. -/
def rigG : ℕ := 1200 * 19 ^ 28 * 44

/-- **The sharpened parameters exist at every scale above `√m`.** With `x = w + 1`,
`w = t / rigG ≥ 1`, `n ≤ 2 m`, `2^{149} m ≤ x²` and `x ≤ 2^{68} m`, some `a` and `b` satisfy
`ScaledParams2 m n t w b a w` with `x² ≤ 2^{149} m (b + 2)`. -/
theorem scaledParams2_of {m n t : ℕ} (hn : n ≤ 2 * m) (hw : 1 ≤ t / rigG)
    (hlo : 2 ^ 149 * m ≤ (t / rigG + 1) ^ 2) (hhi : t / rigG + 1 ≤ 2 ^ 68 * m) :
    ∃ a b, ScaledParams2 m n t (t / rigG) b a (t / rigG) ∧
      (t / rigG + 1) ^ 2 ≤ 2 ^ 149 * m * (b + 2) := by
  classical
  set w := t / rigG with hwdef
  set x := w + 1 with hx
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hhi; omega
    · exact h
  have hex : ∃ a, 2 ^ 146 * m ≤ x * 2 ^ a := ⟨146 + m, by
    rw [pow_add]
    have : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    calc 2 ^ 146 * m ≤ 1 * (2 ^ 146 * 2 ^ m) := by rw [one_mul]; exact Nat.mul_le_mul_left _ this
      _ ≤ x * (2 ^ 146 * 2 ^ m) := Nat.mul_le_mul_right _ (by omega)⟩
  set a := Nat.find hex with hadef
  have ha1 : 2 ^ 146 * m ≤ x * 2 ^ a := Nat.find_spec hex
  have ha78 : 78 ≤ a := by
    by_contra hlt
    push Not at hlt
    have h1 : x * 2 ^ a ≤ x * 2 ^ 77 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
      (by omega))
    have h2 : 2 ^ 146 * m ≤ x * 2 ^ 77 := ha1.trans h1
    have h3 : x * 2 ^ 77 ≤ 2 ^ 68 * m * 2 ^ 77 := Nat.mul_le_mul_right _ hhi
    have h4 : 2 ^ 68 * m * 2 ^ 77 < 2 ^ 146 * m := by
      have : 2 ^ 68 * m * 2 ^ 77 = 2 ^ 145 * m := by ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by omega)
    omega
  have ha2 : x * 2 ^ a < 2 ^ 147 * m := by
    have hmin := Nat.find_min hex (show a - 1 < a by omega)
    push Not at hmin
    have e : 2 ^ a = 2 * 2 ^ (a - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    calc x * (2 * 2 ^ (a - 1)) = 2 * (x * 2 ^ (a - 1)) := by ring
      _ < 2 * (2 ^ 146 * m) := by omega
      _ = 2 ^ 147 * m := by ring
  set d := 4 * 2 ^ a with hd
  have hdpos : 0 < d := by positivity
  have hxd : d < x := by
    have h1 : x * d < 2 ^ 149 * m := by
      calc x * d = 4 * (x * 2 ^ a) := by rw [hd]; ring
        _ < 4 * (2 ^ 147 * m) := by omega
        _ = 2 ^ 149 * m := by ring
    have h2 : x * d < x * x := by rw [← sq]; omega
    exact Nat.lt_of_mul_lt_mul_left h2
  set b := x / d - 1 with hb
  have hq1 : 1 ≤ x / d := (Nat.le_div_iff_mul_le hdpos).mpr (by omega)
  have hb1 : b + 1 = x / d := by omega
  refine ⟨a, b, ⟨ha78, ha1, ?_, ?_, ?_⟩, ?_⟩
  · rw [hb1]
    have := Nat.div_mul_le_self x d
    calc 4 * (x / d) * 2 ^ a = x / d * d := by rw [hd]; ring
      _ ≤ x := this
  · -- the support condition
    have hxw : x ≤ 2 * w := by omega
    have h1 : 2 ^ 146 * m ≤ 2 * w * 2 ^ a := ha1.trans (Nat.mul_le_mul_right _ hxw)
    have h2a : 2 ^ 78 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha78
    have e : w * 2 ^ (2 * a) = w * 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]; ring
    rw [e]
    have h3 : 2 ^ 145 * m ≤ w * 2 ^ a := by
      have : 2 * (2 ^ 145 * m) ≤ 2 * (w * 2 ^ a) := by
        calc 2 * (2 ^ 145 * m) = 2 ^ 146 * m := by ring
          _ ≤ 2 * w * 2 ^ a := h1
          _ = 2 * (w * 2 ^ a) := by ring
      omega
    have h4 : 4 * m * 2 ^ a * 2 ^ 143 ≤ w * 2 ^ a * 2 ^ a := by
      calc 4 * m * 2 ^ a * 2 ^ 143 = (2 ^ 145 * m) * 2 ^ a := by ring
        _ ≤ (w * 2 ^ a) * 2 ^ a := Nat.mul_le_mul_right _ h3
    have h5 : 2 ^ 145 * m * 2 ^ 78 ≤ w * 2 ^ a * 2 ^ a :=
      (Nat.mul_le_mul_left _ h2a).trans (Nat.mul_le_mul_right _ h3)
    have h6 : 2 * n * 2 ^ a ≤ 4 * m * 2 ^ a := by
      have : 2 * n ≤ 4 * m := by omega
      exact Nat.mul_le_mul_right _ this
    generalize w * 2 ^ a * 2 ^ a = Z at h4 h5 ⊢
    generalize 2 ^ a = P at h4 h6 ⊢
    have : 2 * (n * P + 2 ^ 144 * m) = 2 * n * P + 2 ^ 145 * m := by ring
    rw [this]
    omega
  · have : 1200 * (19 ^ 28 * (w + 43 * w)) = w * rigG := by unfold rigG; ring
    rw [this, hwdef]
    exact Nat.div_mul_le_self t rigG
  · -- `x < (x / d + 1) d`, so `x² < (b + 2) · 4 · 2^a · x < (b + 2) 2^{149} m`
    have h1 : x < (b + 2) * d := by
      have := Nat.lt_mul_div_succ x hdpos
      rw [show b + 2 = x / d + 1 by omega]
      linarith
    have h2 : x * d < 2 ^ 149 * m := by
      calc x * d = 4 * (x * 2 ^ a) := by rw [hd]; ring
        _ < 4 * (2 ^ 147 * m) := by omega
        _ = 2 ^ 149 * m := by ring
    calc x ^ 2 = x * x := sq x
      _ ≤ (b + 2) * d * x := Nat.mul_le_mul_right _ h1.le
      _ = (b + 2) * (x * d) := by ring
      _ ≤ (b + 2) * (2 ^ 149 * m) := Nat.mul_le_mul_left _ h2.le
      _ = 2 ^ 149 * m * (b + 2) := by ring

/-! ### The linear constants -/

/-! ### Walk systems -/

end SafeRestrictions

end Redundancy
