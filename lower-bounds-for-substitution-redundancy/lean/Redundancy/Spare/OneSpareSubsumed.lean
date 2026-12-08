import Redundancy.Bridge.Systems
import Redundancy.Spare.OneSpareLowerBound
import Redundancy.Cnf.LargeWitness.CountLayered

/-!
# Spare variables with the input subsumed

The lower bound with reusable spare variables for derivations that keep every input clause subsumed,
in Buss and Thapen's systems (`lowerBound_with_spare_variables`). Serves Theorem 9.
-/

/-! ## Subsumed input, and the universal compiler

**Why the subsumed regime costs nothing.** `delKeep_of_subsumesInput` turns a refutation
that keeps the input subsumed into a `DelKeep` derivation in which the input faces are put back
(a step checked against `Γ` is checked against `Γ ∪ F` when every face of `F` contains a face of
`Γ`, `srCheck_union_of_subsumed`). That reduction is made in the `(n + t)`-cube, *before* the
spare variable is eliminated, and it does not care which names the subsuming clause reads. So the
product family never has to preserve "subsumed", and erasures still map to erasures. (A clause
reading a spare variable cannot subsume a clause of `F`, since the faces of `F` do not read it; this
is true but not needed.) -/

namespace Redundancy.Systems

open Clausal Redundancy.XorRigidity Redundancy.Cnf Redundancy.KeepInput
open Redundancy.Counting Redundancy.SpareVariable
open Finset Filter

variable {n t : ℕ}

/-! ### Subsumed input with spare variables -/

/-- **Spare variables with subsumed input, for any kind of checked step.** -/
theorem registers_lowerBound_subsumedOf {I : CNF (n + t) → Clause (n + t) → Prop}
    (hI : ∀ (Γ : CNF (n + t)) (A : Pattern (n + t)), I Γ (clauseOf A) →
      ∃ σ, SRCheck (pats Γ) A σ)
    {F : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound F b)
    (E : List (DStep (n + t)))
    (hE : DRefutationOf I (cnfOf (withRegisters F t)) (cnfOf (withRegisters F t)) E)
    (hk : SubsumesInput (cnfOf (withRegisters F t)) (cnfOf (withRegisters F t)) E) :
    2 ^ (b + 1) ≤ (4 * addCount E) ^ 2 ^ t := by
  have hstart : DelKeep (fun _ _ => True) (withRegisters F t)
      (pats (cnfOf (withRegisters F t)) ∪ withRegisters F t) [] := by
    rw [pats_cnfOf, Finset.union_self]
    exact .start
  obtain ⟨G', L', h1, h2, h3⟩ := delKeep_of_subsumesInput (S := fun _ _ => True)
    (fun Γ A hA => (hI Γ A hA).imp fun _ hσ => ⟨trivial, hσ⟩) E _ [] hstart
    (fun P hP => ⟨P, by rwa [pats_cnfOf], subset_rfl⟩) hE hk
  have h4 := registers_lowerBound_mem h t h1 h2
  simp only [List.length_nil, zero_add] at h3
  exact h4.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h3) _)

/-- **Reusable spare variables with subsumed input, Buss and Thapen's systems.** If `F` has the
lower bound of at
exponent `b`, every refutation with deletion over `n + t` names, in any of DBC, DRAT, DSPR,
DPR, DSR, that keeps every clause of `F` subsumed by a present clause has
`2^(b+1) ≤ (4 · additions)^(2^t)`. -/
theorem lowerBound_with_spare_variables {F : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound F b)
    (t : ℕ)
    (R : Rule) (E : List (DStep (n + t))) (hE : DRefutation R (cnfOf (withRegisters F t)) E)
    (hk : SubsumesInput (cnfOf (withRegisters F t)) (cnfOf (withRegisters F t)) E) :
    2 ^ (b + 1) ≤ (4 * addCount E) ^ 2 ^ t :=
  registers_lowerBound_subsumedOf
    (fun _ _ hA => (inference_wcls (R := R) hA).imp fun _ hσ => hσ.2) h E hE hk

end Redundancy.Systems

/-! ### Every 3-CNF with `UniformStructure` -/

/-! ### The whp forms -/

