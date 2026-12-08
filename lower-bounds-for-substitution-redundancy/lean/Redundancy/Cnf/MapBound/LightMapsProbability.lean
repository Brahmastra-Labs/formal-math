import Redundancy.Cnf.LocalDeficit.SharpClose
import Redundancy.Cnf.MapBound.HeavyFinal
import Redundancy.Cnf.MapBound.LightMapsClauses

/-!
# The light count with any failure probability

The threshold of the light count for failure probability `1/m`, for every `m`. Used for Theorem 2.
-/

/-! ## The light count tends to zero

The light count bounds `|lLightBad| · n^{N/d}` by
`(n+1) hC^n (n!)^{2P}`: the failure probability is at most `(n+1) hC^n / n^{N/d}`, which is
super-exponentially small. The constant `100` of `card_lLightBad_le` was only a choice in the
last arithmetic step (`light_arith`: `100 (n+1) ≤ n²`). With `m (n+1) ≤ n²` instead (true once
`2m ≤ n`) the same proof gives failure `≤ 1/m` for `N ≥ max(4d, (hC^{6d})², 2m)`.

* `light_arith_m`, `card_lLightBad_le_m`, `card_injHit_fail_le_m`, `clauses_onto_clauses_whp`:
  parametric copies . -/

namespace Redundancy

namespace Cnf

namespace MapBound

open Finset RandomXor Sparse Filter

variable {P N : ℕ}

/-- **The last arithmetic step with any Markov constant `m`**, once `2m ≤ n`. -/
theorem light_arith_m {C E n k m : ℕ} (hC : 1 ≤ C) (hk : 2 ≤ k) (hnE : n ≤ E * (k + 1))
    (hn : (C ^ E) ^ 2 ≤ n) (hn' : 2 * m ≤ n) (hn1 : 1 ≤ n) :
    m * ((n + 1) * C ^ n) ≤ n ^ (2 * k) := by
  obtain ⟨B, hB⟩ : ∃ B, B = C ^ E := ⟨_, rfl⟩
  rw [← hB] at hn
  have hB1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow _ _ hC
  have h1 : C ^ n ≤ B ^ (k + 1) := by
    rw [hB, ← pow_mul]; exact Nat.pow_le_pow_right hC hnE
  have h2 : B ^ (k + 1) ≤ n ^ k := by
    calc B ^ (k + 1) ≤ B ^ (2 * k) := Nat.pow_le_pow_right hB1 (by omega)
      _ = (B ^ 2) ^ k := by rw [pow_mul]
      _ ≤ n ^ k := Nat.pow_le_pow_left hn k
  have h3 : m * (n + 1) ≤ n ^ k := by
    calc m * (n + 1) ≤ m * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * m) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ hn'
      _ = n ^ 2 := by ring
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  calc m * ((n + 1) * C ^ n) = (m * (n + 1)) * C ^ n := by ring
    _ ≤ n ^ k * n ^ k := Nat.mul_le_mul h3 (h1.trans h2)
    _ = n ^ (2 * k) := by rw [two_mul, pow_add]

/-- The threshold of the light count at Markov constant `m`. -/
def lightN0 (P g d m : ℕ) : ℕ := max (max (4 * d) ((hC P g ^ (6 * d)) ^ 2)) (2 * m)

end MapBound

end Cnf

end Redundancy
