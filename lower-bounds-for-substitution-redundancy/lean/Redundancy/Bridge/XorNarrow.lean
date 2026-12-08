import Redundancy.Bridge.Main
import Redundancy.Deletion.XorNarrowSystems
import Redundancy.Xor.FarRightHandSides

/-!
# Narrow witnesses on 3-XOR systems

The supporting form of Theorem 5 for DPR⁻ refutations with narrow witnesses and deleted input
clauses, and two supporting statements that are not in the paper (a kernel-closed set of released
variables; random right-hand sides are far from satisfiable), translated from the library to the
statements of `Statement.lean`.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

theorem narrowStep_iff (r : ℕ) (Γ : CNF n) (C : Clause n) :
    NarrowStep r Γ C ↔ Systems.InferencePRDom r Γ C :=
  Iff.rfl

theorem narrowDRefutesFrom_iff (r : ℕ) (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    NarrowDRefutesFrom r F Γ E ↔
      Systems.DRefutationOf (Systems.InferencePRDom r) F Γ E
  | [], _ => Iff.rfl
  | .add C :: E, Γ =>
    and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (narrowStep_iff r Γ C) (narrowDRefutesFrom_iff r F E _)))
  | .del _ :: E, _ => and_congr Iff.rfl (narrowDRefutesFrom_iff r F E _)

/-- An SPR step adding a clause of width `≤ r` is a narrow step. -/
theorem narrowStep_of_spr {r : ℕ} {Γ : CNF n} {C : Clause n} (hC : C.card ≤ r)
    (h : Step .SPR Γ C) : NarrowStep r Γ C := by
  rcases h with h | ⟨τ, ha, hd, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ, ha, by rw [hd]; exact card_image_le.trans hC, hw⟩

theorem kernelClosed_lib {m : ℕ} {X : Xor3 n m} {Y : Finset (Fin n)} {r : ℕ}
    (h : X.KernelClosed Y r) : XorKernel.KernelClosed (fun u => X.eqVars u) Y r := by
  intro K hK ⟨hKY, hodd⟩
  obtain ⟨u, hu, hdis⟩ := h K hK hKY
  exact hodd u hu hdis

open Classical in
/-- **.** From `Systems.xorReleaseAsg_whp` (`Systems.bussThapen_xorReleaseAsg_lowerBound`,
`Redundancy.XorNarrow.xorReleaseAsg_lowerBound_of_facts`,
`Redundancy.XorNarrow.rigidAt_asg_release`). -/
theorem Bridge.random3Xor_narrowReleasedLowerBounds : Random3XorNarrowReleasedLowerBounds := by
  intro ε hε
  filter_upwards [Systems.xorReleaseAsg_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorReleaseAsgSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu => ?_⟩
  have hS : Systems.XorReleaseAsgSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω :=
    (mem_filter.mp hω).2
  intro r hr E hE Y hY hX
  have hdel : ∀ C ∈ Systems.delInput (layeredXor ω rhs e).cnf E,
      C ∈ deletedInput (layeredXor ω rhs e).cnf E := by
    intro C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  have h := hS rhs m e hu r hr E
    ((narrowDRefutesFrom_iff r _ E _).mp hE) Y (kernelClosed_lib hY)
    (fun C hC => hX C (hdel C hC))
  rw [adds_eq, elimBlow_eq]
  exact h

theorem card_xorKept {N : ℕ} (ω : XorSample N) :
    Fintype.card (XorKept ω) = 6 * N - (deleted (tripleVars ω)).card := by
  classical
  rw [Fintype.card_subtype, filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset
    (subset_univ _), card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

open Classical in
/-- **.** From `Systems.fewDeleted_whp` and `XorKernel.card_close_mul_pow_le`. -/
theorem Bridge.random3Xor_farRightHandSides : Random3XorFarRightHandSides := by
  intro ε hε
  filter_upwards [Systems.fewDeleted_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        (Redundancy.RandomXor.deleted (Redundancy.RandomXor.rv ω)).card ≤ 2 ^ 30 * M).card :
        ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun m e d hd => ?_⟩
  have hdl : (deleted (tripleVars ω)).card ≤ 2 ^ 30 * M := (mem_filter.mp hω).2
  set a := 2 ^ 30 * M / 4 with ha
  have hcard : Fintype.card (XorKept ω) = m := by
    rw [← Fintype.card_fin m]; exact (Fintype.card_congr e).symm
  have hkept := card_xorKept ω
  set P : (Fin (2 ^ 30 * M * 3) → Bool) → XorKept ω → Bool := fun v k =>
    (v (tripleVar ω k.1 0) ^^ v (tripleVar ω k.1 1)) ^^ v (tripleVar ω k.1 2) with hP
  have h4 : 2 ^ 30 * M = 4 * a := by rw [ha]; omega
  have hnv : 2 ^ 30 * M * 3 ≤ 12 * a := by omega
  have hm : 20 * a ≤ Fintype.card (XorKept ω) := by omega
  have hda : d ≤ a := by omega
  have key := XorKernel.card_close_mul_pow_le P hnv hm hda
  rw [hcard] at key
  refine le_of_eq_of_le ?_ key
  congr 2
  ext rhs
  simp only [mem_filter, mem_univ, true_and, XorKernel.Close]
  refine exists_congr fun v => ?_
  have hc : (univ.filter fun u => ¬ (layeredXor ω rhs e).Holds v u).card =
      (univ.filter fun k => P v k ≠ rhs k).card := by
    refine card_equiv e fun u => ?_
    simp [Xor3.Holds, layeredXor, hP]
  rw [hc]

open Finset

theorem narrowFrom_of_spr {n r : ℕ} (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    DRefutesFrom .SPR F Γ E → (∀ C, DStep.add C ∈ E → C.card ≤ r) → NarrowDRefutesFrom r F Γ E
  | [], _, h, _ => h
  | .add C :: E, _, ⟨h1, h2, h3, h4⟩, hw =>
    ⟨h1, h2, narrowStep_of_spr (hw C List.mem_cons_self) h3,
      narrowFrom_of_spr F E _ h4 fun C' hC' => hw C' (List.mem_cons_of_mem _ hC')⟩
  | .del _ :: E, _, ⟨h1, h2⟩, hw =>
    ⟨h1, narrowFrom_of_spr F E _ h2 fun C' hC' => hw C' (List.mem_cons_of_mem _ hC')⟩

theorem Bridge.narrowSPR_isNarrow : NarrowSPRIsNarrow := fun _ _ F E h hw =>
  narrowFrom_of_spr F E F h hw

open Classical in
/-- **.** From `Systems.xorNarrowDel_whp` (`Systems.bussThapen_xorNarrowRelease_lowerBound`,
`Systems.bussThapen_xorNarrowDel_lowerBound`, `XorKernel.exists_small_kernelClosure`). -/
theorem Bridge.random3Xor_narrowDeletionLowerBounds : Random3XorNarrowDeletionLowerBounds := by
  intro ε hε
  filter_upwards [Systems.xorNarrowDel_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorNarrowDelSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu => ?_⟩
  have hS : Systems.XorNarrowDelSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω :=
    (mem_filter.mp hω).2
  intro r hr E hE
  have hdel : ∀ C ∈ Systems.delInput (layeredXor ω rhs e).cnf E,
      C ∈ deletedInput (layeredXor ω rhs e).cnf E := by
    intro C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hS rhs m e hu r hr E
    ((narrowDRefutesFrom_iff r _ E _).mp hE)
  refine ⟨fun Z hZ hX => ?_, fun hd => ?_⟩
  · rw [adds_eq, elimBlow_eq]
    exact h1 Z hZ fun C hC => hX C (hdel C hC)
  · rw [adds_eq, elimBlow_eq]
    exact h2 _ (card_delInput_le _ E) hd

end Redundancy
