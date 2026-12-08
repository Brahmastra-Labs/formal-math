import Redundancy.Foundations.Resolution

/-!
# The pigeonhole principle

Cook's extended resolution refutation of the pigeonhole principle and its simulation by substitution
redundancy with definitions. Background for Section 2.
-/

namespace Redundancy

section CookPigeonhole

variable {N : ℕ}

/-! ### Tools: chains and batches of sieve work -/

/-- **A batch of faces.** If each face `Q t`, `t ∈ S`, can be written down in `c` lines from any
family containing `G`, then all of them are written down in `|S| · c` lines. -/
theorem ERReach.cookBatch {ι : Type*} [DecidableEq ι] (G : Finset (Pattern N))
    (Q : ι → Pattern N) (c : ℕ) (S : Finset ι)
    (hs : ∀ t ∈ S, ∀ G' : Finset (Pattern N), G ⊆ G' → ∃ G'', ERReach G' 0 c G'' ∧ Q t ∈ G'') :
    ∃ G', ERReach G 0 (S.card * c) G' ∧ ∀ t ∈ S, Q t ∈ G' := by
  induction S using Finset.induction_on with
  | empty => exact ⟨G, by simpa using ERReach.refl G, by simp⟩
  | insert a S haS ih =>
    obtain ⟨G₁, hr₁, hS⟩ := ih fun t ht => hs t (Finset.mem_insert_of_mem ht)
    obtain ⟨G₂, hr₂, ha⟩ := hs a (Finset.mem_insert_self _ _) G₁ hr₁.subset
    refine ⟨G₂, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem haS, Nat.succ_mul]
      exact hr₁.trans hr₂
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ha
      · exact hr₂.subset (hS t ht)

/-! ### The pigeonhole system on a block of variables -/

end CookPigeonhole

end Redundancy
