import Redundancy.Xor.AutomorphismsGood
import Redundancy.Xor.Charge
import Redundancy.Xor.InertSubstitutionsSystems
import Redundancy.Xor.PRMiddleWidthSystems
import Redundancy.Xor.VirtualSystems

/-!
# Good samples, extensibly

The good events of the 3-XOR model bundled, so that any extra bad event of small probability can be
added. Used for Theorem 1.
-/

/-! ## An extensible good-sample chain

`exists_good_sample_aut` picks a sample outside seven bad events.
Their masses add up to less than `7/8 + 1/108`, so there is room for more. Here:

* `GoodSample M ω`: the seven good events .
* `GoodSample.exists_board`: the kept system of a good sample has `SRBoardProps`, under every
  reindexing of its constraints by `Fin m`.
* `SRBoardProps.withCharge`: the facts survive replacing the charges by any vector with an odd
  number of false charges on `D`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-! ### Good samples -/

/-- The numeric side conditions on `M`. -/
def ChainNum (M : ℕ) : Prop :=
  1 ≤ M ∧ 12 * delL + 8 ≤ tkA * M ∧ 3 * delL + 1 ≤ 21 * M + 1 ∧
    delL < 3 * (tkA * M) ∧ 200 * delL ≤ 3 * M

/-! ### The system facts -/

/-- **The system facts of **: the thirteen properties exported by `prBoardFamily_aut`. -/
def SRBoardProps {n m : ℕ} (T : ParityBoard n (Fin m)) (D : Finset (Fin m)) : Prop :=
  OddDependency T D ∧ TrivialKernel T ∧ 3 ≤ n / tkA ∧ XorExpansion.HasUniqueNbr T (n / tkA) ∧
    (∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) ∧
    (∀ E : Finset (Fin m), E.Nonempty → E.card ≤ 2 * (7 * (3 * (n / tkA) + 8)) →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card) ∧
    LocallySparse T 4 ∧ m ≤ 2 * n ∧
    (∀ K : Finset (Fin m), K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card) ∧
    (∀ W X : Finset (Fin n), n / tkA ≤ W.card → n / tkA ≤ n - W.card →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
          Disjoint (vars T u) X).card + 1200 * X.card) ∧
    XorExpansion.HasUniqueNbr T (n / 128) ∧
    (∀ E : Finset (Fin m), E.Nonempty → E.card ≤ 9 → 2 * E.card ≤ (E.biUnion (vars T)).card) ∧
    NoLargeAut T (n / 128)

theorem SRBoardProps.nonempty {n m : ℕ} {T : ParityBoard n (Fin m)} {D : Finset (Fin m)}
    (h : SRBoardProps T D) : D.Nonempty := by
  obtain ⟨w, hw⟩ := card_pos.mp h.1.2.pos
  exact ⟨w, (mem_filter.mp hw).1⟩

/-! ### The systems, with an extra bad event and an extra property -/

end RandomXor

end Redundancy
