import Redundancy.Foundations.Circuits
import Redundancy.Foundations.RandomClauses.CenterBounds
import Redundancy.Foundations.RandomClauses.Replacement

/-!
# Expansion of random clause sets

For 3-clauses, a set of `s` clauses spanning at most `(2 − δ)s` variables has boundary at least `(1
− 2δ)s`. Used for the random models.
-/

namespace Redundancy

namespace RandomCNF

open RandomClauses.FixedClauseThreshold

/-! ### Adapter: proper clauses as blankets -/

/-! ### Boundaries of blanket families -/

/-! ### Sparse systems are hard for the sieve -/

/-! ### The Chvátal–Szemerédi union bound -/

/-! ### Random 3-CNF above the threshold -/

section Headline

open Filter Topology

variable {n : ℕ}

theorem uniformProbability_and_ge {α : Type*} [Fintype α] [Nonempty α] (p q : α → Prop) :
    1 - uniformProbability (fun a => ¬ p a) - uniformProbability (fun a => ¬ q a) ≤
      uniformProbability (fun a => p a ∧ q a) := by
  classical
  have h1 : uniformProbability (fun a => ¬ (p a ∧ q a)) ≤
      uniformProbability (fun a => ∃ b : Bool, (b = true ∧ ¬ p a) ∨ (b = false ∧ ¬ q a)) :=
    uniformProbability_mono fun a ha => by
      by_cases hp : p a
      · exact ⟨false, Or.inr ⟨rfl, fun hq => ha ⟨hp, hq⟩⟩⟩
      · exact ⟨true, Or.inl ⟨rfl, hp⟩⟩
  have h2 := uniformProbability_exists_le
    (fun a (b : Bool) => (b = true ∧ ¬ p a) ∨ (b = false ∧ ¬ q a))
  rw [Fintype.sum_bool] at h2
  have e1 : uniformProbability (fun a => (true = true ∧ ¬ p a) ∨ (true = false ∧ ¬ q a)) =
      uniformProbability (fun a => ¬ p a) := uniformProbability_congr fun a => by simp
  have e2 : uniformProbability (fun a => (false = true ∧ ¬ p a) ∨ (false = false ∧ ¬ q a)) =
      uniformProbability (fun a => ¬ q a) := uniformProbability_congr fun a => by simp
  have h3 := uniformProbability_not (fun a => p a ∧ q a)
  linarith

end Headline

end RandomCNF

end Redundancy
