import Redundancy.Bridge.Systems
import Redundancy.Deletion.KeepInputXor
import Redundancy.Clausal.RandomXor

/-!
# Lower bounds for random 3-XOR systems on clauses

The predicates for the lower bounds of Theorem 1 and Theorem 3(a) on clauses, and their derivation
from the lower bounds for the faces of a parity system.
-/

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.KeepInput
open Finset Filter

variable {n : ℕ}

/-! ### The lower bounds of a CNF -/

/-- **The lower bound without deletion**, for BC⁻, RAT⁻, SPR⁻, PR⁻, SR⁻ and SBC⁻. -/
def NoDelLowerBound (F : CNF n) (b : ℕ) : Prop :=
  (∀ (R : Rule) (L : List (Clause n)), Refutation R F L → 2 ^ b ≤ 2 * L.length) ∧
  ∀ L : List (Clause n), RefutationOf SBCInference F L → 2 ^ b ≤ 2 * L.length

/-- **The lower bound with deletion that keeps the input subsumed**, for DBC⁻, DRAT⁻, DSPR⁻, DPR⁻,
DSR⁻ and SBC steps with deletion: the number of additions is at least `2^b / 2`. -/
def DerivedDelLowerBound (F : CNF n) (b : ℕ) : Prop :=
  (∀ (R : Rule) (E : List (DStep n)), DRefutation R F E → SubsumesInput F F E →
    2 ^ b ≤ 2 * addCount E) ∧
  ∀ E : List (DStep n), DRefutationOf SBCInference F F E → SubsumesInput F F E →
    2 ^ b ≤ 2 * addCount E

theorem noDelLowerBound_any {I : CNF n → Clause n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, SRCheck (pats Γ) A σ)
    {G : Finset (Pattern n)} {b : ℕ}
    (h : ∀ L' : List (Pattern n), LineCheckedBy (fun _ _ => True) G L' →
      RedundancyRefutes G L' → 2 ^ b ≤ 2 * L'.length)
    (L : List (Clause n)) (hL : RefutationOf I (cnfOf G) L) : 2 ^ b ≤ 2 * L.length :=
  lowerBound_transferOf (S := fun _ _ => True)
    (fun Γ A hA => (hI Γ A hA).imp fun _ hσ => ⟨trivial, hσ⟩) h L hL

theorem noDelLowerBound_of_lineChecked {G : Finset (Pattern n)} {b : ℕ}
    (h : ∀ L' : List (Pattern n), LineCheckedBy (fun _ _ => True) G L' →
      RedundancyRefutes G L' → 2 ^ b ≤ 2 * L'.length) : NoDelLowerBound (cnfOf G) b :=
  ⟨fun R L hL => lowerBound_transfer_all R h L hL,
    noDelLowerBound_any (fun _ _ hA => (sbcInference_check hA).imp fun _ hσ => hσ.2) h⟩

theorem derivedDelLowerBound_of_keepLowerBound {G : Finset (Pattern n)} {b : ℕ}
    (h : KeepLowerBound G b) :
    DerivedDelLowerBound (cnfOf G) b :=
  ⟨fun R E => keepLowerBound_transfer_subsumed h R E, keepLowerBound_transfer_subsumed_sbc h⟩

/-! ### Random layered 3-XOR -/

/-- **A sample of the layered 3-XOR distribution with all the lower bounds at exponent `b`.** Some
right-hand sides make the system unsatisfiable; and for all right-hand sides and numberings,
`m ≤ 2n`, and if the system is unsatisfiable then every variable occurs in its CNF, which has
the lower bound without deletion and the lower bound with deletion that keeps the input subsumed. -/
def XorSampleLowerBounds (N b : ℕ) (ω : XorSample N) : Prop :=
  (∃ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      ∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) ∧
    ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), m ≤ 2 * (N * 3) ∧
      ((∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
        (∀ x, Occurs (layeredXor ω rhs e).cnf x) ∧
        NoDelLowerBound (layeredXor ω rhs e).cnf b ∧ DerivedDelLowerBound
          (layeredXor ω rhs e).cnf b)

theorem xorSampleLowerBounds_of_keep {M : ℕ} {ω : Sample (tkA * M)}
    (h : SRKeepLowerBoundSample M ω) :
    XorSampleLowerBounds (tkA * M) (tkA * M * 3 / prBs lpK) ω := by
  classical
  refine ⟨?_, fun rhs m e => ?_⟩
  · obtain ⟨D, hne, hall⟩ := h.srLowerBoundSample.boards
    obtain ⟨χ, hχ⟩ := exists_odd_charge hne
    refine ⟨fun u => !χ u, _, (Fintype.equivFin (Kept ω)).symm, ?_⟩
    obtain ⟨hD, -⟩ := hall χ hχ _ (Fintype.equivFin (Kept ω)).symm
    have key := xor_unsat hD
    rwa [← layeredXor_eq'] at key
  · obtain ⟨hK, hm, hfl⟩ := h.2 (fun u => !rhs u) m e
    refine ⟨hm, fun hunsat => ?_⟩
    rw [layeredXor_eq] at hunsat ⊢
    obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
    have hkf : KeepLowerBound (board (reindex (keptBoard ω fun u => !rhs u) e))
        (tkA * M * 3 / prBs lpK) := fun G L hL href => hfl D hD G L hL href
    rw [← cnfOf_board]
    exact ⟨occurs_board_of_trivialKernel hK, noDelLowerBound_of_lineChecked hkf.lineChecked,
      derivedDelLowerBound_of_keepLowerBound hkf⟩

/-! ### Random layered 3-CNF -/

/-! ### The generator form -/

end Redundancy.Systems
