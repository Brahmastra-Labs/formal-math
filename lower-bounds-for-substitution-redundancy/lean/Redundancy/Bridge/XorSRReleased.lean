import Redundancy.Deletion.XorSRReleased
import Redundancy.Bridge.XorEveryRhs

/-!
# Theorem 5 for DSR⁻ with arbitrary substitution witnesses, every right-hand side (bridge)

The statement `Random3XorSRDeletionEveryRhs` of `Statement.lean`, translated from
`Deletion/XorSRReleased.lean` (`Systems.XorSRSampleAll`, `Systems.xorSRAll_whp`).

The exponent and the range of `t` use the constant of **Theorem 1** (`IsXorConstant d`,
astronomically large), **not** Theorem 5's `2⁵⁴⁵` / `2¹⁹⁷`. Table 1 displays only `2^Ω(n)`, so
this covers the last `*` of the two 3-XOR rows; the stronger constants of Theorem 5 for arbitrary
witnesses remain open.
-/

namespace Redundancy

open Finset

/-- `DRefutesFrom R` of `Statement.lean` and `Systems.DRefutationOf (Step R)` of the library agree. -/
theorem dRefutesFrom_iff_of {n : ℕ} (R : Rule) (F : CNF n) :
    ∀ (E : List (DStep n)) (Γ : CNF n),
    DRefutesFrom R F Γ E ↔ Systems.DRefutationOf (Step R) F Γ E
  | [], _ => Iff.rfl
  | .add _ :: E, _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (dRefutesFrom_iff_of R F E _)))
  | .del _ :: E, _ => and_congr Iff.rfl (dRefutesFrom_iff_of R F E _)

open Classical in
theorem Bridge.random3Xor_srDeletionEveryRhs : Random3XorSRDeletionEveryRhs := by
  intro d hd ε hε
  rw [isXorConstant_eq hd]
  filter_upwards [Systems.xorSRAll_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorSRSampleAll M ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu E hE => ?_⟩
  have hS : Systems.XorSRSampleAll M ω := (mem_filter.mp hω).2
  have hdel : ∀ C ∈ Systems.delInput (layeredXor ω rhs e).cnf E,
      C ∈ deletedInput (layeredXor ω rhs e).cnf E := by
    intro C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hS rhs m e hu E ((dRefutesFrom_iff_of .SR _ E _).mp hE)
  refine ⟨fun Z hZ hX => ?_, fun hd' => ?_⟩
  · rw [adds_eq, elimBlow_eq]
    exact h1 Z hZ fun C hC => hX C (hdel C hC)
  · rw [adds_eq, elimBlow_eq]
    exact h2 _ (card_delInput_le _ E) hd'

end Redundancy
