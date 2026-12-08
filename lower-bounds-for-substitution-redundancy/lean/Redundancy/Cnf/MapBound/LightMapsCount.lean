import Redundancy.Cnf.MapBound.LightMaps
import Redundancy.Xor.LightCount

/-!
# Counting light vertex maps

A counting bound for light vertex maps on 3-uniform hypergraphs with bounded fibres. Used for
Theorem 2.
-/

/-! ## Light maps are rare at `2P` layers

Fix `p` with fibres of at most `g` vertices and `π` on which `p` explains
`E` positions (`lexplSet`).

* An explained position is **self-explained** (two corners with the same image, or one corner
  the image of another: `selfSet`) or sent onto **another** position
  (`lself_or_other`).
* A third `R` of the positions sent elsewhere is disjoint from its image
  (`exists_disjoint_image_of_ne`). The code (`hCodeEv`) records the self-explained
  positions `W` (`9 (g+1) n²` triples each), the other images `Q` (`n³` each), the image map
  `ψ` on `R` (`2PN ≤ (P+1) n` choices each), the corner maps (`27`) and the vertices of `R`
  (in the fibres of the corners of `ψ r`: `g³`). Pinning costs `(3/n)^3` per position
  (`card_lpinEx_mul_le`), so `|code event| · n^{2|R| + |W|} ≤ hB^{2PN} (n!)^{2P}` with
  `hB = 729 (P+1) (g+1)³` (`card_hCodeEv_mul_le`).
* **One map** (`card_lexplBad_mul_le`): `3 (2|R| + |W|) ≥ 2E`, so the tuples with `E`
  explained positions number at most `8^{2PN} hB^{2PN} (n!)^{2P} / n^e` when `3e ≤ 2E`.
* **All maps** (`card_lLightBad_mul_le`): at most `2^n n^k` maps move `k` vertices; with
  `2E ≥ 3(k + m)` the exponent is `e = k + m`:
  `|lLightBad P N g m| · n^m ≤ (n+1) 2^n 8^{2PN} hB^{2PN} (n!)^{2P}`. -/

namespace Redundancy

namespace Cnf

namespace MapBound

open Finset RandomXor Sparse Filter

variable {P N : ℕ}

/-! ### Code sets on the positions -/

/-! ### Codes -/

theorem h_arith {c n g ρ w q F A : ℕ} (hn : 0 < n)
    (h : c * n ^ (3 * (ρ + w + q)) ≤ (A * n) ^ ρ * (27 ^ ρ *
      ((9 * (n * n * (g + 1))) ^ w * (n ^ 3) ^ q *
        ((g ^ 3) ^ ρ * (3 ^ (3 * (ρ + w + q)) * F))))) :
    c * n ^ (2 * ρ + w) ≤ (729 * A * g ^ 3) ^ ρ * (243 * (g + 1)) ^ w * 27 ^ q * F := by
  have e3 : 3 ^ (3 * (ρ + w + q)) = 27 ^ ρ * 27 ^ w * 27 ^ q := by
    rw [pow_mul, pow_add, pow_add]; norm_num
  have e1 : (729 * A * g ^ 3) ^ ρ = A ^ ρ * 27 ^ ρ * 27 ^ ρ * (g ^ 3) ^ ρ := by
    rw [show (729 : ℕ) = 27 * 27 from rfl, mul_pow, mul_pow, mul_pow]; ring
  have e2 : (243 * (g + 1)) ^ w = 9 ^ w * 27 ^ w * (g + 1) ^ w := by
    rw [show (243 : ℕ) = 9 * 27 from rfl, mul_pow, mul_pow]
  have e4 : (9 * (n * n * (g + 1))) ^ w = 9 ^ w * n ^ (2 * w) * (g + 1) ^ w := by
    rw [mul_pow, mul_pow, ← pow_two, ← pow_mul, mul_assoc]
  have h2 : c * n ^ (2 * ρ + w) * n ^ (ρ + 2 * w + 3 * q) ≤
      ((729 * A * g ^ 3) ^ ρ * (243 * (g + 1)) ^ w * 27 ^ q * F) *
        n ^ (ρ + 2 * w + 3 * q) := by
    calc c * n ^ (2 * ρ + w) * n ^ (ρ + 2 * w + 3 * q)
        = c * n ^ (3 * (ρ + w + q)) := by ring
      _ ≤ _ := h
      _ = _ := by rw [e3, e1, e2, e4, mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right h2 (pow_pos hn _)

/-- The constant of one position at `2P` layers: `729 (P+1) (g+1)³`. -/
def hB (P g : ℕ) : ℕ := 729 * (P + 1) * (g + 1) ^ 3

theorem one_le_hB (P g : ℕ) : 1 ≤ hB P g := by
  unfold hB
  have : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ P + 1 := by omega
  nlinarith

/-! ### One map -/

/-! ### All maps -/

/-! ### The mass -/

/-- The constant per vertex triple of the light count. -/
def hC (P g : ℕ) : ℕ := 2 * 2 ^ (2 * P) * hB P g ^ P

theorem one_le_hC (P g : ℕ) : 1 ≤ hC P g := by
  unfold hC
  have := Nat.one_le_pow P _ (one_le_hB P g)
  have := Nat.one_le_two_pow (n := 2 * P)
  nlinarith

end MapBound

end Cnf

end Redundancy
