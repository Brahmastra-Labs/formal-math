import Mathlib

/-!
# Local deficit above the heavy count

The deficit constant `gammaClose P ≈ 0.0796 P − 122`, which exceeds the heavy count `3P/40 + 9/16`
for `P ≥ 28116`. Used for Theorem 2.
-/

/-! ## local deficit with `γ > 3P/40 + 9/16`

proves the heavy count at ratio `3P/5`, so
the gap of is `γd (6P + 45) < 80 γn` (`gap_of_gamma`): local deficit is needed with
`γ > 3P/40 + 9/16`, slope `1/13.3`. The general form `h1_sharp_whp_of` of reaches that
slope only with a Chernoff parameter `y ≥ 0.8`:

* `gammaClose P = 21 j + 5 i − 1` with `r = ⌊2P/3⌋ − 1018`, `j = ⌊r/176⌋`,
  `i = ⌊(r mod 176)/42⌋`: about `0.1193 (⌊2P/3⌋ − 1018) ≈ 0.0796 P − 122`. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset Filter

variable {P N : ℕ}

/-- **The deficit of **: about `0.1193 (⌊2P/3⌋ − 1018) ≈ 0.0796 P − 122`. -/
def gammaClose (P : ℕ) : ℕ :=
  21 * (((2 * P) / 3 - 1018) / 176) + 5 * ((((2 * P) / 3 - 1018) % 176) / 42) - 1

end Sparse

end Cnf

end Redundancy
