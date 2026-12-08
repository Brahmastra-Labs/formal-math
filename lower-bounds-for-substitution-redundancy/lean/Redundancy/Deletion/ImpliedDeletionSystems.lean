import Redundancy.Bridge.XorDichotomy
import Redundancy.Systems.DeletionLowerBound
import Redundancy.Deletion.Implied

/-!
# Implied deletion against arbitrary deletion on 3-XOR

On 3-XOR systems, deletion of implied clauses keeps the exponential lower bound while arbitrary
deletion allows polynomial refutations (`xor3_impliedDeletion_vs_deletion`). Serves Theorems 3(b)
and 6.
-/

/-! ## The lower bounds, by discipline

* **`xor3_impliedDeletion_vs_deletion`**: a 3-XOR system with an odd dependency and the lower bound
  of at
  exponent
  `b`: every `D1` refutation has `2^b ≤ 2 a (2 (|F| + a) + 1)`, and there is a `D3` refutation
  with RAT lines only of at most `|F| + 2^23 (|F| + 1)²` steps. So `D1` and `D3` are
  exponentially apart on these systems, and the gap is made by deletions that are not sound
  in the sense of `D1`. -/

namespace Redundancy.Systems

open Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.KeepInput Redundancy.ImpliedDeletion
open Finset Filter

variable {n m : ℕ}

/-- **`D1` against `D3` on 3-XOR.** -/
theorem xor3_impliedDeletion_vs_deletion {T : ParityBoard n (Fin m)} {D : Finset (Fin m)} {b : ℕ}
    (hD : OddDependency T D) (h : KeepLowerBound (board T) b) :
    (∀ (G : Finset (Pattern n)) (a d : ℕ), SDel D1 (fun _ _ => True) (board T) G a d →
      Pattern.empty n ∈ G → 2 ^ b ≤ 2 * (a * (2 * ((board T).card + a) + 1))) ∧
    ∃ (G : Finset (Pattern n)) (a d : ℕ), SDel D3 OneLitOrId (board T) G a d ∧
      Pattern.empty n ∈ G ∧ a + d ≤ (board T).card + 2 ^ 23 * ((board T).card + 1) ^ 2 := by
  refine ⟨fun G a d hd he => d1_lowerBound_adds h hd he, ?_⟩
  have h0 : patternHoles (board T) = ∅ := DSRLowerBound.patternHoles_board_eq_empty hD
  have hb := XorDichotomy.board_eq_boardFaces T
  rw [hb] at h0 ⊢
  obtain ⟨G, k, hG, hemp, hk⟩ := XorDichotomy.xor3_dratMinus_poly_faces T h0
  obtain ⟨a, d, had, h'⟩ := SDel.of_delChecked hG
  exact ⟨G, a, d, h', hemp, had.trans hk⟩

end Redundancy.Systems
