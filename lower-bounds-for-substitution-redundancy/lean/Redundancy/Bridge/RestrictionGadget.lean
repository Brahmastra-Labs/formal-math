import Redundancy.Systems.Rules
import Redundancy.Clausal.ExtendedResolution

/-!
# Restrictions and Buss and Thapen's Lemma 2.2

Buss and Thapen's Lemma 2.2 and its consequence that SPR⁻, PR⁻ and SR⁻ are not closed under
restrictions, and the embedding of a formula into a larger set of variables. Used in the
translations of Theorem 9.
-/

namespace Redundancy.Systems

open Clausal
open Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf
open Finset

/-! ### A lower bound read over more variables -/

section Lift

variable {n N : ℕ}

/-- The CNF of faces placed in a larger cube is the CNF read over more variables. -/
theorem embed_cnfOf (h : n ≤ N) (G : Finset (Pattern n)) :
    embed h (cnfOf G) = cnfOf (G.image (Pattern.lift (cubeEmb h))) := by
  rw [embed, cnfOf, cnfOf, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun P _ => (clauseOf_lift h P).symm

end Lift

/-! ### The gadget `X^m` -/

variable {N : ℕ}

/-! ### The restriction `y := 1` -/

/-! ### Lemma 2.2: from extended resolution to BC⁻ -/

/-! ### The corollary: not closed under restrictions -/

end Redundancy.Systems
