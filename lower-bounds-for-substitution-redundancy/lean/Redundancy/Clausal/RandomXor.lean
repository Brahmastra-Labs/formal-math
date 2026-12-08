import Redundancy.OtherSystems.ParityER
import Redundancy.Clausal.Deletion

/-!
# Random 3-XOR systems on clauses

The 3-XOR system of a sample of the random model (`layeredXor`) is the system of the library's kept
parity system, and an unsatisfiable system has an odd dependency. Used for Theorem 1 and Proposition
11(a).
-/

namespace Redundancy.Clausal

open Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.RandomXor

/-- **The system of a sample is the system of its kept system**, with the charges `!rhs`. -/
theorem layeredXor_eq {N m : ℕ} (ω : XorSample N) (rhs : XorKept ω → Bool)
    (e : Fin m ≃ XorKept ω) :
    layeredXor ω rhs e = xorOf (reindex (keptBoard ω fun u => !rhs u) e) := by
  simp only [layeredXor, xorOf, reindex, keptBoard, Bool.not_not]
  rfl

/-- The same, with the charges given. -/
theorem layeredXor_eq' {N m : ℕ} (ω : XorSample N) (χ : Kept ω → Bool)
    (e : Fin m ≃ Kept ω) :
    layeredXor ω (fun u => !χ u) e = xorOf (reindex (keptBoard ω χ) e) := by
  simp only [layeredXor, xorOf, reindex, keptBoard]
  rfl

/-! ### Unsatisfiable systems have an odd dependency -/

variable {n m : ℕ}

/-- **An unsatisfiable 3-XOR system of a system has an odd dependency.** -/
theorem oddDependency_of_unsat {T : ParityBoard n (Fin m)}
    (h : ∀ v : Fin n → Bool, ∃ u, ¬ (xorOf T).Holds v u) : ∃ D, OddDependency T D := by
  classical
  have hcov : FullCoverBlockers T.blockers := by
    intro v
    obtain ⟨u, hu⟩ := h v
    have hv : u ∈ T.violated v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ¬ ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = !T.charge u at hu
      revert hu
      cases ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) <;> cases T.charge u <;> simp
    obtain ⟨B, hB, hBv⟩ := (T.mem_violated_iff v u).mp hv
    exact ⟨B, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hB⟩, hBv⟩
  obtain ⟨y, hev, hodd⟩ := T.exists_contradictory_subsystem hcov
  refine ⟨Finset.univ.filter fun u => y u = 1, fun p => ?_, ?_⟩
  · have e : ((T.sub fun u => y u = 1).readers p).map (Function.Embedding.subtype _) =
        (Finset.univ.filter fun u => y u = 1).filter fun w => p ∈ vars T w := by
      ext w
      simp only [ParityBoard.readers, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coe_subtype, mem_vars]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.2, hu⟩
      · rintro ⟨hw, hr⟩
        exact ⟨⟨w, hw⟩, hr, rfl⟩
    rw [← e, Finset.card_map]
    exact hev p
  · have e : (T.sub fun u => y u = 1).oddVertices.map (Function.Embedding.subtype _) =
        (Finset.univ.filter fun u => y u = 1).filter fun w => T.charge w = false := by
      ext w
      simp only [ParityBoard.oddVertices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.2, hu⟩
      · rintro ⟨hw, hr⟩
        exact ⟨⟨w, hw⟩, hr, rfl⟩
    rw [← e, Finset.card_map]
    exact hodd

/-! ### A sample with the lower bound is SR⁻-hard -/

end Redundancy.Clausal
