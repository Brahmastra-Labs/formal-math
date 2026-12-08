import Redundancy.Counting.MetaTheorem
import Redundancy.Xor.LightSystems

/-!
# The meta-theorem on random 3-XOR systems

The counting meta-theorem instantiated on the random 3-XOR systems. Used for Theorem 1.
-/

/-! ## The layered 3-XOR systems are an `HardFamily` -/

namespace Redundancy

namespace Counting

open NearAutomorphism XorExpansion XorRigidity RandomXor Finset Filter

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expansion family is adapted to its restriction. -/
theorem adaptedTo_relFamily (T : ParityBoard n ι) (ρ : Pattern n) {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) :
    AdaptedTo (board T) ρ (relFamily T ρ hR hk hck) :=
  ⟨(adapted_relFamily T ρ hR hk hck).1, (adapted_relFamily T ρ hR hk hck).2⟩

end Counting

end Redundancy
