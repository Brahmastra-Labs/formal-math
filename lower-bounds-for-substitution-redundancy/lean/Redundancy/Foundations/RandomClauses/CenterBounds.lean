import Redundancy.Foundations.RandomClauses.FiniteMean

/-!
# Union bounds and a matching criterion

Finite union bounds, a matching criterion for satisfiability, and bounds for normalised centres.
Used for the random models.
-/

namespace Redundancy.RandomClauses

namespace FixedClauseThreshold

open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

theorem uniformProbability_exists_le {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) :
    uniformProbability (fun a => ∃ b, p a b) ≤ ∑ b, uniformProbability (fun a => p a b) := by
  simp only [uniformProbability_eq_mean]
  rw [← uniformMean_sum]
  apply uniformMean_mono
  intro a
  by_cases h : ∃ b, p a b
  · obtain ⟨b, hb⟩ := h
    rw [if_pos ⟨b, hb⟩]
    calc
      1 = (if p a b then (1 : ℝ) else 0) := (if_pos hb).symm
      _ ≤ ∑ b, if p a b then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun b => if p a b then (1 : ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun b _ => by split_ifs <;> norm_num)

end

end FixedClauseThreshold

end Redundancy.RandomClauses
