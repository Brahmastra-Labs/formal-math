import Redundancy.Bridge.XorSmallDomain
import Redundancy.Deletion.XorEveryRhsReads

/-!
# Theorem 5 for every right-hand side

The statements `Random3XorMixedDeletionEveryRhs`, `Random3XorPRDeletionEveryRhs` and
`Random3XorMixedReadsDeletionEveryRhs` of `Statement.lean`, translated from
`Deletion/XorEveryRhs.lean` and `Deletion/XorEveryRhsReads.lean`. As a cross-check,
`Random3XorSPRDeletion` is re-derived from `Random3XorMixedDeletionEveryRhs`.
-/

namespace Redundancy

open Finset

open Classical in
theorem Bridge.random3Xor_mixedDeletionEveryRhs : Random3XorMixedDeletionEveryRhs := by
  intro ε hε
  filter_upwards [Systems.xorMixAll_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorMixSampleAll (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu => ?_⟩
  have hS : Systems.XorMixSampleAll (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω :=
    (mem_filter.mp hω).2
  intro r hr E hE
  have hdel : ∀ C ∈ Systems.delInput (layeredXor ω rhs e).cnf E,
      C ∈ deletedInput (layeredXor ω rhs e).cnf E := by
    intro C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hS rhs m e hu r hr E ((mixedDRefutesFrom_iff r _ E _).mp hE)
  refine ⟨fun Z hZ hX => ?_, fun hd => ?_⟩
  · rw [adds_eq, elimBlow_eq]
    exact h1 Z hZ fun C hC => hX C (hdel C hC)
  · rw [adds_eq, elimBlow_eq]
    exact h2 _ (card_delInput_le _ E) hd

/-- Every SPR step is a mixed step with `e = 0`. -/
theorem mixedStep_of_spr {n : ℕ} {Γ : CNF n} {C : Clause n} (h : Step .SPR Γ C) :
    MixedStep 0 Γ C := by
  rcases h with h | ⟨τ, ha, -, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ, Or.inl ha, hw⟩

theorem mixedFrom_of_spr {n : ℕ} (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    DRefutesFrom .SPR F Γ E → MixedDRefutesFrom 0 F Γ E
  | [], _, h => h
  | .add _ :: E, _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, mixedStep_of_spr h3, mixedFrom_of_spr F E _ h4⟩
  | .del _ :: E, _, ⟨h1, h2⟩ => ⟨h1, mixedFrom_of_spr F E _ h2⟩

theorem mixedFrom_of_pr {n : ℕ} (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    DRefutesFrom .PR F Γ E → MixedDRefutesFrom 0 F Γ E
  | [], _, h => h
  | .add _ :: E, _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, by
      rcases h3 with h | ⟨τ, ha, hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨τ, Or.inl ha, hw⟩, mixedFrom_of_pr F E _ h4⟩
  | .del _ :: E, _, ⟨h1, h2⟩ => ⟨h1, mixedFrom_of_pr F E _ h2⟩

open Classical in
theorem Bridge.random3Xor_prDeletionEveryRhs : Random3XorPRDeletionEveryRhs := by
  intro ε hε
  filter_upwards [Bridge.random3Xor_mixedDeletionEveryRhs ε hε] with M hM
  refine hM.trans (Nat.cast_le.mpr (card_le_card fun ω hω => ?_))
  refine mem_filter.mpr ⟨mem_univ _, fun rhs m e hu E hE => ?_⟩
  exact (mem_filter.mp hω).2 rhs m e hu 0 (Nat.zero_le _) E (mixedFrom_of_pr _ E _ hE)

open Classical in
/-- Cross-check: `Random3XorSPRDeletion` follows from `Random3XorMixedDeletionEveryRhs`. -/
theorem Bridge.random3Xor_sprDeletion_of_everyRhs : Random3XorSPRDeletion := by
  intro ε hε
  filter_upwards [Bridge.random3Xor_mixedDeletionEveryRhs ε hε] with M hM
  refine hM.trans (Nat.cast_le.mpr (card_le_card fun ω hω => ?_))
  refine mem_filter.mpr ⟨mem_univ _, fun rhs m e hu E hE => ?_⟩
  exact (mem_filter.mp hω).2 rhs m e hu 0 (Nat.zero_le _) E (mixedFrom_of_spr _ E _ hE)

theorem mixedReadsDRefutesFrom_iff {n : ℕ} (e d : ℕ) (F : CNF n) :
    ∀ (E : List (DStep n)) (Γ : CNF n),
    MixedReadsDRefutesFrom e d F Γ E ↔ Systems.DRefutationOf (MixedReadsStep e d) F Γ E
  | [], _ => Iff.rfl
  | .add _ :: E, _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (mixedReadsDRefutesFrom_iff e d F E _)))
  | .del _ :: E, _ => and_congr Iff.rfl (mixedReadsDRefutesFrom_iff e d F E _)


open Classical in
theorem Bridge.random3Xor_mixedReadsDeletionEveryRhs : Random3XorMixedReadsDeletionEveryRhs := by
  intro ε hε
  filter_upwards [Systems.xorMix3All_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorMix3SampleAll (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu => ?_⟩
  have hS : Systems.XorMix3SampleAll (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω :=
    (mem_filter.mp hω).2
  intro r d hr hd E hE
  have hdel : ∀ C ∈ Systems.delInput (layeredXor ω rhs e).cnf E,
      C ∈ deletedInput (layeredXor ω rhs e).cnf E := by
    intro C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hS rhs m e hu r d hr hd E ((mixedReadsDRefutesFrom_iff r d _ E _).mp hE)
  refine ⟨fun Z hZ hX => ?_, fun hd => ?_⟩
  · rw [adds_eq, elimBlow_eq]
    exact h1 Z hZ fun C hC => hX C (hdel C hC)
  · rw [adds_eq, elimBlow_eq]
    exact h2 _ (card_delInput_le _ E) hd

end Redundancy
