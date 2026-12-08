import Redundancy.Xor.UniqueNeighboursCount
import Redundancy.Xor.PRMiddleWidth

/-!
# Inert substitutions on the random systems

The structure of inert substitutions on the random 3-XOR systems with unique neighbours at linear
scale. Used for Theorem 1.
-/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

/-- **Unique neighbours of the kept system up to `s₁`**: small sets by expansion, the others by
`UNOK` with the deletions as the exceptions. -/
theorem kept_hasUniqueNbr_linear {N : ℕ} {ω : Sample N} {R L s₀ s₁ : ℕ} (hx : NoExcess ω)
    (h : ExpOK ω R) (hd : DelOK ω L) (hun : UNOK ω L s₀ s₁) (hs₀ : ∀ s, s < s₀ → 6 * s ≤ R)
    (χ : Kept ω → Bool) : HasUniqueNbr (keptBoard ω χ) s₁ := by
  intro S hS hc
  by_cases hsm : S.card < s₀
  · exact kept_exists_unique hx h χ hS (hs₀ _ hsm)
  · obtain ⟨k, hk, h1⟩ := hun S (not_lt.mp hsm) hc (deleted (rv ω)) hd
    exact ⟨⟨k, hk⟩, h1⟩

end RandomXor

end Redundancy
