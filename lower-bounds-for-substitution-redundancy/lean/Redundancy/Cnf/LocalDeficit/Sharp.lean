import Redundancy.Cnf.Final
import Redundancy.Cnf.Sparse.Inequalities

/-!
# Local deficit with a better slope

The deficit constant `γ ≈ P/16.5`, and its consequences for the exponent. Used for Theorem 2.
-/

/-! ## local deficit with `γ ≈ P/16.5`, `P/20` and `P/16`

has `γ = gammaOf P ≈ P/111`. Its two ingredients are replaced:

* moderate sets (`|M| ≤ n/2^16`, deterministic): the second-moment lonely bound,
  which allows any `γ ≤ 0.2266 (P − ⌈P/4⌉) − 1`;
* large sets (sign first moment): with the Chernoff rate, a Markov ratio `m` and union
  ratio `ρ`. The side condition is `e · 2^17 · ((7 + y)/8)^{⌊2P/3⌋} ≤ ρ y^κ`, with
  `γ = κ (m − 1)/m`.

**Constants.** `gammaSharp P`: `0` up to `P = 332`, `1` at `333`, `5` at `400`, `19` at `632`,
`41` at `1000`, `102` at `2000`; `gammaOf P`: `1`, `1`, `2`, `4`, `7`, `16`. The window for the
map bound `P/54 ≤ μ < 8 γ` is a factor `17` at `P = 1000`, `21.6` for `γ = P/20` and `27` for
`γ = P/16`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset RandomXor Counting NearAutomorphism Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### One permutation tuple -/

/-- The sign condition in the form used by `localDeficit_layered_sharp`. -/
theorem hq_sharp {q κ : ℕ} {y ρ : ℝ} (hy0 : 0 < y) (hρ0 : 0 ≤ ρ)
    (hs : Real.exp 1 * 2 ^ 17 * ((7 + y) / 8) ^ q ≤ ρ * y ^ κ) (N : ℕ) :
    Real.exp 1 * (N * 3 : ℕ) * (2 * ((7 + y) / 8) ^ q / y ^ κ) ≤
      ρ * (((N * 3) / occurrenceConstant + 1 : ℕ) : ℝ) := by
  have hyk : (0 : ℝ) < y ^ κ := by positivity
  have h1 : Real.exp 1 * (2 * ((7 + y) / 8) ^ q / y ^ κ) ≤ ρ / 2 ^ 16 := by
    rw [mul_div_assoc', div_le_iff₀ hyk, show ρ / 2 ^ 16 * y ^ κ = ρ * y ^ κ / 2 ^ 16 by ring,
      le_div_iff₀ (by positivity)]
    calc Real.exp 1 * (2 * ((7 + y) / 8) ^ q) * 2 ^ 16
        = Real.exp 1 * 2 ^ 17 * ((7 + y) / 8) ^ q := by ring
      _ ≤ ρ * y ^ κ := hs
  have hfl : ((N * 3 : ℕ) : ℝ) / 2 ^ 16 ≤ (((N * 3) / occurrenceConstant + 1 : ℕ) : ℝ) := by
    unfold occurrenceConstant
    rw [div_le_iff₀ (by positivity)]
    have h2 : N * 3 < ((N * 3) / 2 ^ 16 + 1) * 2 ^ 16 := by
      have := Nat.lt_div_mul_add (a := N * 3) (b := 2 ^ 16) (by positivity)
      linarith
    exact_mod_cast h2.le
  have hN : (0 : ℝ) ≤ ((N * 3 : ℕ) : ℝ) := by positivity
  calc Real.exp 1 * ((N * 3 : ℕ) : ℝ) * (2 * ((7 + y) / 8) ^ q / y ^ κ)
      = ((N * 3 : ℕ) : ℝ) * (Real.exp 1 * (2 * ((7 + y) / 8) ^ q / y ^ κ)) := by ring
    _ ≤ ((N * 3 : ℕ) : ℝ) * (ρ / 2 ^ 16) := mul_le_mul_of_nonneg_left h1 hN
    _ = ρ * (((N * 3 : ℕ) : ℝ) / 2 ^ 16) := by ring
    _ ≤ ρ * (((N * 3) / occurrenceConstant + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hfl hρ0

/-! ### local deficit with high probability, general form -/

/-! ### `y = 1/2`: slope `2/33` -/

/-! ### `y = 3/4`: slope `20/273` -/

/-! ### The gap of and the lower bound from the heavy count -/

end Sparse

end Cnf

end Redundancy
