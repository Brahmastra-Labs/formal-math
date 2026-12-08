import Redundancy.Deletion.XorEveryRhsReads
import Redundancy.Deletion.XorNarrow
import Redundancy.Xor.Light
import Redundancy.Xor.LightSystems
import Redundancy.Xor.DefectCore
import Redundancy.Models.LayeredXor.GoodSamples
import Redundancy.Xor.KernelClosure

/-!
# Theorem 5 for DSR⁻ with arbitrary substitution witnesses, every right-hand side

Random 3-XOR systems (layered model, `n = 3·2³⁰·M`), every right-hand side that makes the system
unsatisfiable: a DSR⁻ refutation whose deleted input clauses contain one of `t ≤ n/d` variables
(or which deletes `t ≤ n/d` input clauses), with witnesses that are arbitrary substitutions
(renaming, identifying, negating or fixing any number of variables), adds `2^Ω(n/d)` clauses,
where `d` is the constant of **Theorem 1** (`IsXorConstant d`, i.e. `d = prBs lpK`, astronomically
large) — **not** Theorem 5's `2⁵⁴⁵`, and `t ≤ n/d` rather than `n/2¹⁹⁷`. Table 1 only displays
`2^Ω(n)`, so this suffices to cover the last `*` of the two 3-XOR rows.

The sample-level statement is `Systems.XorSRSampleAll` and the whp event `Systems.xorSRAll_whp`;
`Redundancy.Bridge.XorSRReleased` translates them into the vocabulary of `Statement.lean`
(`Random3XorSRDeletionEveryRhs`).

Structure (each part is a reduction to the previous, all deterministic except the last step,
which reuses the release's events of Theorem 1 unchanged):

* **Part B** (`DefectFreeEx`, `defectFreeEx_of_not_lightPartialBadL`): case (b2) of Theorem 1 with
  the fold rule exempted on the constraints through a small set `E`; the exempt positions (at most
  `6|E|`) are counted with the deleted positions of the sample, so the release's `LightPartialBad`
  excludes it unchanged (no union bound over `Y`).
* **Part A** (`relRigidOff_of_not_nearInert`, `inertModVEx_fake_of_not_off`, …): failure of
  rigidity relative to `F' = F ∖ star(Y)`, for a witness fixing `Y`.
* **Part C** (`moves_of_not_relRigidOff`, `xorReleaseSR_lowerBound_of_facts`, `Systems.…`): the
  release simulation makes every witness fix `Y`; the assembly to the sample level.

Copied code is marked with its origin in the docstrings; lemmas copied from `table1` carry a `_c`
suffix. The development introduces no new axioms and uses no placeholder proofs, evaluation-based
decision shortcuts, or option overrides (as `check.sh` verifies).
-/

/-! ## Part B: `DefectFree` with exempt constraints, outside the light partial event -/

/-!
# Part B: `DefectFree` with exempt constraints, outside the light partial event

Copied from the release (`Redundancy/Xor/Light.lean`, `Redundancy/Xor/LightSystems.lean`,
`Redundancy/Xor/DefectCore.lean`, `Redundancy/Models/LayeredXor/GoodSamples.lean`) and changed in
one point: the fold rule is only required of the constraints that avoid a set `E` of exempt
variables. The exempt positions (those meeting `E`, at most `6 |E|`) join the deleted positions in
the counting, so nothing probabilistic changes: the event is the release's `LightPartialBad`.
-/

namespace Redundancy

namespace RandomXor

open Finset

variable {N : ℕ}

/-- **A partial fold with exempt variables `E`**: as `PartialFold`, but the fold rule is only
required of kept positions avoiding `E`. -/
structure PartialFoldEx (ω : Sample N) (p : Fin (N * 3) → Fin (N * 3))
    (C B E : Finset (Fin (N * 3))) : Prop where
  fixC : ∀ c ∈ C, p c = c
  onto : ∀ k, k ∉ deleted (rv ω) → Disjoint (rv ω k) C → ∃ k', rv ω k' = (rv ω k).image p
  fold : ∀ k, k ∉ deleted (rv ω) → k ∉ meetSet ω E → ¬ Disjoint (rv ω k) C →
    (∀ x ∈ rv ω k, x ∉ C → ∃ x' ∈ rv ω k, x' ≠ x ∧ x' ∉ C ∧ p x' = p x) ∨
      ∀ x ∈ rv ω k, x ∉ C → p x ∈ B

section Fold

variable {ω : Sample N} {p : Fin (N * 3) → Fin (N * 3)} {C B E : Finset (Fin (N * 3))}

/-- `PartialFold.cross_subset` with exempt positions. -/
theorem PartialFoldEx.cross_subset (hP : PartialFoldEx ω p C B E) (g : ℕ) {k : Pos N}
    (hd : k ∉ deleted (rv ω)) (hdE : k ∉ meetSet ω E) {i z : Fin (N * 3)} (hi : i ∈ rv ω k)
    (hip : p i = i) (hiC : i ∉ C) (hz : z ∈ rv ω k) (hzI : z ∈ C ∨ p z ≠ z) :
    k ∈ meetSet ω (lightMoved p g) ∪ meetSet ω (spanSet ω (heavySet p g)) ∪ meetSet ω B := by
  classical
  by_cases hC : Disjoint (rv ω k) C
  · obtain ⟨k', hrv⟩ := hP.onto k hd hC
    have hzm : p z ≠ z := by
      rcases hzI with h | h
      · exact absurd h (disjoint_left.mp hC hz)
      · exact h
    by_cases hl : (fibre p (p z)).card ≤ g
    · exact mem_union_left _ (mem_union_left _
        (mem_meetSet.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, hzm, hl⟩⟩))
    · refine mem_union_left _ (mem_union_right _
        (mem_meetSet.mpr ⟨i, hi, mem_spanSet.mpr ⟨k', ?_, p z, ?_, ?_⟩⟩))
      · rw [hrv]; exact mem_image.mpr ⟨i, hi, hip⟩
      · rw [hrv]; exact mem_image_of_mem p hz
      · exact mem_filter.mpr ⟨mem_univ _, not_le.mp hl⟩
  · rcases hP.fold k hd hdE hC with h1 | h2
    · obtain ⟨x', hx', hne, -, he⟩ := h1 i hi hiC
      rw [hip] at he
      have hxm : p x' ≠ x' := by rw [he]; exact hne.symm
      by_cases hl : (fibre p (p x')).card ≤ g
      · exact mem_union_left _ (mem_union_left _
          (mem_meetSet.mpr ⟨x', hx', mem_filter.mpr ⟨mem_univ _, hxm, hl⟩⟩))
      · refine mem_union_left _ (mem_union_right _ (mem_meetSet.mpr ⟨i, hi,
          mem_spanSet.mpr ⟨k, hi, i, hi, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩))
        rw [he] at hl
        exact not_le.mp hl
    · refine mem_union_right _ (mem_meetSet.mpr ⟨i, hi, ?_⟩)
      have h := h2 i hi hiC
      rwa [hip] at h

/-- `PartialFold.cut` with exempt positions: the bound counts the deleted and the exempt
positions together. -/
theorem PartialFoldEx.cut (hP : PartialFoldEx ω p C B E) {L t : ℕ}
    (hdel : (deleted (rv ω) ∪ meetSet ω E).card ≤ L) (hcut : CutOK ω t)
    (hI : t ≤ (fixSet p \ C).card)
    (hI' : t + (fixSet p \ C).card ≤ N * 3) (g : ℕ) :
    t ≤ 100 * (L + 6 * (lightMoved p g).card + 108 * (heavySet p g).card + 6 * B.card) := by
  classical
  have hcross : ∃ Cr : Finset (Pos N), t ≤ 100 * Cr.card ∧
      ∀ k ∈ Cr, ∃ i ∈ rv ω k, i ∈ fixSet p \ C ∧ ∃ z ∈ rv ω k, z ∉ fixSet p \ C := by
    by_cases h2 : 2 * (fixSet p \ C).card ≤ N * 3
    · refine ⟨crossRaw ω (fixSet p \ C), hI.trans (hcut _ hI h2), fun k hk => ?_⟩
      obtain ⟨⟨x, hx⟩, hns⟩ := (mem_filter.mp hk).2
      obtain ⟨w, hw, hwn⟩ := not_subset.mp hns
      exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2, w, hw, hwn⟩
    · have hc := card_sdiff_add_card_eq_card (subset_univ (fixSet p \ C))
      rw [card_univ, Fintype.card_fin] at hc
      refine ⟨crossRaw ω (univ \ (fixSet p \ C)), ?_, fun k hk => ?_⟩
      · have h := hcut (univ \ (fixSet p \ C)) (by omega) (by omega)
        omega
      · obtain ⟨⟨z, hz⟩, hns⟩ := (mem_filter.mp hk).2
        obtain ⟨i, hi, hin⟩ := not_subset.mp hns
        refine ⟨i, hi, ?_, z, (mem_inter.mp hz).1, (mem_sdiff.mp (mem_inter.mp hz).2).2⟩
        by_contra h
        exact hin (mem_sdiff.mpr ⟨mem_univ _, h⟩)
  obtain ⟨Cr, hCt, hCr⟩ := hcross
  have hsub : Cr ⊆ (deleted (rv ω) ∪ meetSet ω E) ∪ (meetSet ω (lightMoved p g) ∪
      meetSet ω (spanSet ω (heavySet p g)) ∪ meetSet ω B) := by
    intro k hk
    by_cases hd : k ∈ deleted (rv ω) ∪ meetSet ω E
    · exact mem_union_left _ hd
    rw [mem_union, not_or] at hd
    obtain ⟨i, hi, hiI, z, hz, hzI⟩ := hCr k hk
    obtain ⟨hif, hiC⟩ := mem_sdiff.mp hiI
    refine mem_union_right _ (hP.cross_subset g hd.1 hd.2 hi (mem_filter.mp hif).2 hiC hz ?_)
    by_contra hcon
    push Not at hcon
    exact hzI (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcon.2⟩, hcon.1⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le (meetSet ω (lightMoved p g) ∪ meetSet ω (spanSet ω (heavySet p g)))
    (meetSet ω B)
  have h3 := card_union_le (meetSet ω (lightMoved p g)) (meetSet ω (spanSet ω (heavySet p g)))
  have h4 := card_meetSet_le ω (lightMoved p g)
  have h5 := card_meetSet_le ω (spanSet ω (heavySet p g))
  have h6 := card_spanSet_le ω (heavySet p g)
  have h7 := card_meetSet_le ω B
  omega

/-- `PartialFold.meet_subset` with exempt positions. -/
theorem PartialFoldEx.meet_subset (hP : PartialFoldEx ω p C B E) (g g' : ℕ) {k : Pos N}
    (hk : k ∈ meetSet ω (lightMoved p g)) :
    k ∈ explSet ω (restr p (lightMoved p g)) ∪ (deleted (rv ω) ∪ meetSet ω E) ∪
          meetSet ω (lightMoved p g' \ lightMoved p g) ∪
        meetSet ω (lightIn p (spanSet ω (heavySet p g')) g) ∪
      meetSet ω (lightIn p B g) := by
  classical
  by_cases hd : k ∈ deleted (rv ω) ∪ meetSet ω E
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hd)))
  rw [mem_union, not_or] at hd
  obtain ⟨hd, hdE⟩ := hd
  obtain ⟨x, hx, hxX⟩ := mem_meetSet.mp hk
  have hmeet : (rv ω k ∩ movedSet (restr p (lightMoved p g))).Nonempty :=
    ⟨x, mem_inter.mpr ⟨hx, by rw [movedSet_restr]; exact hxX⟩⟩
  have hxm : p x ≠ x := (mem_filter.mp hxX).2.1
  have hxl : (fibre p (p x)).card ≤ g := (mem_filter.mp hxX).2.2
  by_cases hC : Disjoint (rv ω k) C
  · obtain ⟨k', hrv⟩ := hP.onto k hd hC
    by_cases hall : ∀ y ∈ rv ω k, p y ≠ y → y ∈ lightMoved p g
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_explSet.mpr (Or.inl (mem_hitSet.mpr ⟨hmeet, k', ?_⟩))))))
      rw [hrv]
      refine image_congr fun y hy => ?_
      unfold restr
      by_cases hyX : y ∈ lightMoved p g
      · rw [if_pos hyX]
      · rw [if_neg hyX]
        by_contra hne
        exact hyX (hall y hy hne)
    · push Not at hall
      obtain ⟨y, hy, hym, hyX⟩ := hall
      by_cases hy' : y ∈ lightMoved p g'
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_meetSet.mpr ⟨y, hy, mem_sdiff.mpr ⟨hy', hyX⟩⟩)))
      · have hheavy : p y ∈ heavySet p g' := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hle
          exact hy' (mem_filter.mpr ⟨mem_univ _, hym, not_lt.mp hle⟩)
        refine mem_union_left _ (mem_union_right _ (mem_meetSet.mpr ⟨x, hx,
          mem_filter.mpr ⟨mem_univ _, mem_spanSet.mpr ⟨k', ?_, p y, ?_, hheavy⟩, hxl⟩⟩))
        · rw [hrv]; exact mem_image_of_mem p hx
        · rw [hrv]; exact mem_image_of_mem p hy
  · have hxC : x ∉ C := fun h => hxm (hP.fixC x h)
    rcases hP.fold k hd hdE hC with h1 | h2
    · obtain ⟨x', hx', hne, -, he⟩ := h1 x hx hxC
      refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_explSet.mpr (Or.inr (mem_foldSet.mpr ⟨hmeet, x, hx, x', hx', hne.symm, ?_⟩))))))
      have e1 : restr p (lightMoved p g) x = p x := by
        unfold restr
        rw [if_pos hxX]
      have e2 : restr p (lightMoved p g) x' = p x := by
        unfold restr
        by_cases hx'X : x' ∈ lightMoved p g
        · rw [if_pos hx'X, he]
        · rw [if_neg hx'X]
          by_contra hne'
          refine hx'X (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
          · rw [he]
            exact fun h => hne' h.symm
          · rw [he]
            exact hxl
      rw [e1, e2]
    · exact mem_union_right _ (mem_meetSet.mpr ⟨x, hx,
        mem_filter.mpr ⟨mem_univ _, h2 x hx hxC, hxl⟩⟩)

/-- `PartialFold.mem_lightPartialBad` with exempt positions. -/
theorem PartialFoldEx.mem_lightPartialBad (hP : PartialFoldEx ω p C B E)
    {L g₀ K m k₀ x₀ bB : ℕ}
    (hK : 1 ≤ K) (hm : 1 ≤ m) (hdel : (deleted (rv ω) ∪ meetSet ω E).card ≤ L)
    (hB : B.card * (g₀ * K ^ m) ≤ bB) (hx₀ : x₀ ≤ (lightMoved p g₀).card)
    (hpar : ∀ mm y x : ℕ, m * mm ≤ N * 3 → K * y ≤ 18 * (N * 3) → x₀ ≤ x →
      k₀ ≤ x ∧ 4 * (L + 6 * mm + 6 * y + 6 * bB) ≤ x) :
    ω ∈ LightPartialBad N (g₀ * K ^ m + 1) k₀ := by
  classical
  have hK0 : 0 < K := by omega
  obtain ⟨i, him, hwin⟩ := exists_small_window (fun i => lightMoved p (g₀ * K ^ i))
    (fun i => lightMoved_mono p (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK0 (Nat.le_succ i))))
    hm
  rw [Fintype.card_fin] at hwin
  have hgi : g₀ * K ^ i ≤ g₀ * K ^ m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK0 him.le)
  have hy : K * (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card ≤
      18 * (N * 3) := by
    have h1 := card_lightIn_le p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)
    have h2 := card_spanSet_le ω (heavySet p (g₀ * K ^ (i + 1)))
    have h3 := card_heavySet_mul_le p (g₀ * K ^ (i + 1))
    calc K * (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card
        ≤ K * ((spanSet ω (heavySet p (g₀ * K ^ (i + 1)))).card * (g₀ * K ^ i)) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ K * (18 * (heavySet p (g₀ * K ^ (i + 1))).card * (g₀ * K ^ i)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = 18 * ((heavySet p (g₀ * K ^ (i + 1))).card * (g₀ * K ^ (i + 1))) := by
          rw [pow_succ]; ring
      _ ≤ 18 * (N * 3) := Nat.mul_le_mul_left _ h3
  have hX0 : x₀ ≤ (lightMoved p (g₀ * K ^ i)).card :=
    hx₀.trans (card_le_card (lightMoved_mono p (Nat.le_mul_of_pos_right _ (pow_pos hK0 i))))
  obtain ⟨hk0, hbig⟩ := hpar
    (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)).card
    (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)).card
    (lightMoved p (g₀ * K ^ i)).card hwin hy hX0
  have hsub : meetSet ω (lightMoved p (g₀ * K ^ i)) ⊆
      explSet ω (restr p (lightMoved p (g₀ * K ^ i))) ∪ (deleted (rv ω) ∪ meetSet ω E) ∪
            meetSet ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)) ∪
          meetSet ω (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)) ∪
        meetSet ω (lightIn p B (g₀ * K ^ i)) :=
    fun k hk => hP.meet_subset _ _ hk
  have h0 : 2 * (lightMoved p (g₀ * K ^ i)).card ≤
      (meetSet ω (lightMoved p (g₀ * K ^ i))).card := two_mul_card_le_meeting ω _
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le (explSet ω (restr p (lightMoved p (g₀ * K ^ i))) ∪
      (deleted (rv ω) ∪ meetSet ω E) ∪
      meetSet ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)))
    (meetSet ω (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i)))
  have h3 := card_union_le (explSet ω (restr p (lightMoved p (g₀ * K ^ i))) ∪
      (deleted (rv ω) ∪ meetSet ω E))
    (meetSet ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i)))
  have h4 := card_union_le (explSet ω (restr p (lightMoved p (g₀ * K ^ i))))
    (deleted (rv ω) ∪ meetSet ω E)
  have h5 := card_meetSet_le ω (lightMoved p (g₀ * K ^ (i + 1)) \ lightMoved p (g₀ * K ^ i))
  have h6 := card_meetSet_le ω
    (lightIn p (spanSet ω (heavySet p (g₀ * K ^ (i + 1)))) (g₀ * K ^ i))
  have h7 := card_meetSet_le ω (lightIn p B (g₀ * K ^ i))
  have h8 := card_lightIn_le p B (g₀ * K ^ i)
  have h9 : B.card * (g₀ * K ^ i) ≤ bB := (Nat.mul_le_mul_left _ hgi).trans hB
  refine RandomXor.mem_lightPartialBad.mpr ⟨restr p (lightMoved p (g₀ * K ^ i)), fun a =>
    (card_fibre_restr_le_succ p _ a).trans (by omega), ?_, ?_⟩
  · rw [movedSet_restr]
    exact hk0
  · rw [movedSet_restr]
    omega

end Fold

end RandomXor

namespace XorRigidity

open NearAutomorphism XorExpansion Finset RandomXor

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The fold rule with exempt variables**: hypothesis 2 of `DefectFree`, required only of the
constraints avoiding `E`. -/
def FoldRuleEx (T : ParityBoard n ι) (r : ℕ) (A E : Finset (Fin n)) (σ : LitSubst n) : Prop :=
  ∀ u, Disjoint (vars T u) E → (∃ x ∈ vars T u, ∃ c, σ x = .inl c) →
    (∀ y, Even ((vars T u).filter fun p => y ∈ srcVar (σ p)).card) ∨
      sources σ (vars T u) ⊆ nearVars T r A

omit [DecidableEq ι] in
/-- An exempt constraint (meeting `E ⊆ A`) lies inside `nearVars T r A`. -/
theorem vars_subset_nearVars_of_meet {T : ParityBoard n ι} {r : ℕ} {A E : Finset (Fin n)}
    (hEA : E ⊆ A) {u : ι} (hu : ¬ Disjoint (vars T u) E) : vars T u ⊆ nearVars T r A := by
  classical
  intro p hp
  refine mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, fun hd => ?_⟩, hp⟩
  obtain ⟨y, hyu, hyE⟩ := not_disjoint_iff.mp hu
  exact disjoint_left.mp hd hyu (subset_ball T A r (hEA hyE))

/-- `near_of_uniqueNbr_core` with exempt variables `E ⊆ A`. -/
theorem near_of_uniqueNbr_coreEx {T : ParityBoard n ι} (hLS : LocallySparse T 2) {r : ℕ}
    {A E : Finset (Fin n)} (hEA : E ⊆ A) {σ : LitSubst n} (h1 : OntoRule T σ)
    (h2 : FoldRuleEx T r A E σ) {u : ι}
    (hu : (vars T u ∩ coreMoved σ).card = 1) : ¬ Disjoint (vars T u) (nearVars T r A) := by
  classical
  by_cases hE : Disjoint (vars T u) E
  swap
  · intro hd
    obtain ⟨y, hyu, -⟩ := not_disjoint_iff.mp hE
    exact disjoint_left.mp hd hyu (vars_subset_nearVars_of_meet hEA hE hyu)
  obtain ⟨j, hj⟩ := card_eq_one.mp hu
  have hjm : j ∈ vars T u ∩ coreMoved σ := by rw [hj]; exact mem_singleton_self j
  obtain ⟨hju, hjJ⟩ := mem_inter.mp hjm
  have hoth : ∀ i ∈ vars T u, i ≠ j → ∃ f, σ i = .inr (i, f) := by
    intro i hi hij
    refine not_mem_coreMoved.mp fun hiJ => hij ?_
    have hm : i ∈ vars T u ∩ coreMoved σ := mem_inter.mpr ⟨hi, hiJ⟩
    rw [hj] at hm
    exact mem_singleton.mp hm
  obtain ⟨i, hi, hij⟩ : ∃ i ∈ vars T u, i ≠ j := by
    have h3 : 1 < (vars T u).card := by rw [card_vars]; norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h3
    by_cases haj : a = j
    · exact ⟨b, hb, fun hbj => hab (haj.trans hbj.symm)⟩
    · exact ⟨a, ha, haj⟩
  obtain ⟨f, hf⟩ := hoth i hi hij
  have hisrc : ∀ i' ∈ vars T u, i' ≠ j → i' ∈ sources σ (vars T u) := by
    intro i' hi' hi'j
    obtain ⟨f', hf'⟩ := hoth i' hi' hi'j
    exact mem_biUnion.mpr ⟨i', hi', by rw [hf']; simp [srcVar]⟩
  by_cases hc : ∃ c, σ j = .inl c
  · obtain ⟨c, hc⟩ := hc
    rcases h2 u hE ⟨j, hju, c, hc⟩ with he | hn
    · exfalso
      have hfil : ((vars T u).filter fun p => i ∈ srcVar (σ p)) = {i} := by
        ext p
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hp, hip⟩
          by_cases hpj : p = j
          · rw [hpj, hc] at hip
            simp [srcVar] at hip
          · obtain ⟨fp, hfp⟩ := hoth p hp hpj
            rw [hfp] at hip
            have hip' : i = p := by simpa [srcVar] using hip
            exact hip'.symm
        · intro hpi
          rw [hpi]
          exact ⟨hi, by rw [hf]; simp [srcVar]⟩
      have he' := he i
      rw [hfil, card_singleton] at he'
      exact absurd he' (by decide)
    · exact not_disjoint_iff.mpr ⟨i, hi, hn (hisrc i hi hij)⟩
  · exfalso
    have hall : ∀ x ∈ vars T u, ∃ q, σ x = .inr q := by
      intro x hx
      by_cases hxj : x = j
      · rw [hxj]
        cases hσ : σ j with
        | inl c => exact absurd ⟨c, hσ⟩ hc
        | inr q => exact ⟨q, rfl⟩
      · obtain ⟨f', hf'⟩ := hoth x hx hxj
        exact ⟨_, hf'⟩
    obtain ⟨u', hu', -⟩ := h1 u hall
    have hsub : (vars T u).erase j ⊆ vars T u ∩ vars T u' := by
      intro x hx
      obtain ⟨hxj, hxu⟩ := mem_erase.mp hx
      refine mem_inter.mpr ⟨hxu, ?_⟩
      rw [hu']
      exact hisrc x hxu hxj
    have h2c := card_le_card hsub
    rw [card_erase_of_mem hju, card_vars] at h2c
    have huu : u = u' := eq_of_two_common hLS h2c
    rw [← huu] at hu'
    have hjs : j ∈ sources σ (vars T u) := by rw [← hu']; exact hju
    obtain ⟨z, hz, hjz⟩ := mem_biUnion.mp hjs
    by_cases hzj : z = j
    · rw [hzj] at hjz
      obtain ⟨q, hq⟩ := hall j hju
      rw [hq] at hjz
      have hjq : j = q.1 := by simpa [srcVar] using hjz
      refine mem_coreMoved.mp hjJ q.2 ?_
      rw [hq]
      exact congrArg Sum.inr (Prod.ext hjq.symm rfl)
    · obtain ⟨fz, hfz⟩ := hoth z hz hzj
      rw [hfz] at hjz
      have hjz' : j = z := by simpa [srcVar] using hjz
      exact hzj hjz'.symm

/-- `moved_card_le_of_core_small` with exempt variables `E ⊆ A`. -/
theorem moved_card_le_of_core_smallEx {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) {r s₀ s₁ L : ℕ}
    {A E : Finset (Fin n)} (hEA : E ⊆ A) {σ : LitSubst n} (h1 : OntoRule T σ)
    (h2 : FoldRuleEx T r A E σ)
    (hUN : ∀ M : Finset (Fin n), M.card ≤ s₁ → M.card ≤ 2 * (uniqueNbrs T M).card)
    (hTK : ∀ S : Finset (Fin n), s₀ ≤ S.card → ∀ O : Finset ι, O.card ≤ L →
      ∃ u, u ∉ O ∧ Odd (vars T u ∩ S).card)
    (hcore : (coreMoved σ).card ≤ s₁) (hL : 1296 * (19 ^ r * A.card) ≤ L)
    (hs : 216 * (19 ^ r * A.card) + s₀ ≤ s₁) :
    (moved σ).card ≤ 216 * (19 ^ r * A.card) := by
  classical
  have hB := card_nearVars_le hdeg r A
  have hUJ : uniqueNbrs T (coreMoved σ) ⊆ touch T (nearVars T r A) := fun u hu =>
    mem_filter.mpr ⟨mem_univ _, near_of_uniqueNbr_coreEx hLS hEA h1 h2 (mem_filter.mp hu).2⟩
  have hJ : (coreMoved σ).card ≤ 216 * (19 ^ r * A.card) := by
    have a := hUN _ hcore
    have b := card_le_card hUJ
    have c := card_touch_le hdeg (nearVars T r A)
    omega
  have hJm := coreMoved_subset_moved σ
  have hFl : (moved σ \ coreMoved σ).card < s₀ := by
    by_contra hge
    obtain ⟨u, huO, hodd⟩ := hTK _ (not_lt.mp hge) (touch T (coreMoved σ)) (by
      have := card_touch_le hdeg (coreMoved σ)
      omega)
    have hdis : Disjoint (vars T u) (coreMoved σ) := by
      by_contra hd
      exact huO (mem_filter.mpr ⟨mem_univ _, hd⟩)
    have he := even_moved_of_disjoint_core hLS h1 hdis
    have heq : vars T u ∩ (moved σ \ coreMoved σ) = vars T u ∩ moved σ := by
      ext p
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hp, hm, -⟩
        exact ⟨hp, hm⟩
      · rintro ⟨hp, hm⟩
        exact ⟨hp, hm, fun hJ' => disjoint_left.mp hdis hp hJ'⟩
    rw [heq] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) he
  have hmc : (moved σ).card ≤ s₁ := by
    have := card_sdiff_add_card_eq_card hJm
    omega
  have hUM : uniqueNbrs T (moved σ) ⊆ touch T (nearVars T r A) := by
    intro u hu
    have hu1 := (mem_filter.mp hu).2
    by_cases hdis : Disjoint (vars T u) (coreMoved σ)
    · have he := even_moved_of_disjoint_core hLS h1 hdis
      rw [hu1] at he
      exact absurd he (by decide)
    · obtain ⟨j, hju, hjJ⟩ := not_disjoint_iff.mp hdis
      have hsub : vars T u ∩ coreMoved σ ⊆ vars T u ∩ moved σ :=
        inter_subset_inter (Subset.refl _) hJm
      have hc1 : (vars T u ∩ coreMoved σ).card = 1 := by
        have a := card_le_card hsub
        have b : 0 < (vars T u ∩ coreMoved σ).card :=
          card_pos.mpr ⟨j, mem_inter.mpr ⟨hju, hjJ⟩⟩
        omega
      exact mem_filter.mpr ⟨mem_univ _, near_of_uniqueNbr_coreEx hLS hEA h1 h2 hc1⟩
  have a := hUN _ hmc
  have b := card_le_card hUM
  have c := card_touch_le hdeg (nearVars T r A)
  omega

/-- `movesAtMost_of_core_small_board` with exempt variables `E ⊆ A`. -/
theorem movesAtMost_of_core_small_boardEx {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (hB : SRBoardProps T D) (hK : SRKerExProps T) {r : ℕ}
    {A E : Finset (Fin n)} (hEA : E ⊆ A) {σ : LitSubst n} (h1 : OntoRule T σ)
    (h2 : FoldRuleEx T r A E σ)
    (hcore : (coreMoved σ).card ≤ 7 * (n / tkA) + 18)
    (hL : 1296 * (19 ^ r * A.card) ≤ n / 2 ^ 40) :
    MovesAtMost (216 * (19 ^ r * A.card)) σ := by
  obtain ⟨-, -, -, -, hdeg, hexp, hLS, -⟩ := hB
  have hle : n / 2 ^ 40 ≤ n / tkA :=
    Nat.div_le_div_left (by unfold tkA; norm_num) (by unfold tkA; norm_num)
  exact moved_card_le_of_core_smallEx (hLS.mono (by norm_num)) hdeg hEA h1 h2
    (fun M hM => uniqueNbrs_quant hdeg hK.1 hexp M (by omega)) hK.2
    (s₁ := 7 * (n / tkA) + 18) hcore hL (by omega)

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

variable {N : ℕ}

/-- `partialFold_of_rules` with exempt variables. -/
theorem partialFoldEx_of_rules {ι : Type*} [Fintype ι] [DecidableEq ι] {ω : Sample N}
    {T : ParityBoard (N * 3) ι} (hT : KeptLike ω T)
    {r : ℕ} {A E : Finset (Fin (N * 3))} {σ : LitSubst (N * 3)} (h1 : OntoRule T σ)
    (h2 : FoldRuleEx T r A E σ) :
    PartialFoldEx ω (srcMap σ) (constSet σ) (nearVars T r A) E where
  fixC := fun c hc => by
    obtain ⟨b, hb⟩ := mem_constSet.mp hc
    simp [srcMap, hb]
  onto := by
    intro k hk hC
    obtain ⟨u, hu⟩ := hT.2 k hk
    have hall : ∀ x ∈ vars T u, ∃ q, σ x = .inr q := by
      intro x hx
      rw [hu] at hx
      exact exists_inr_of_not_mem_constSet (disjoint_left.mp hC hx)
    obtain ⟨u', hu', -⟩ := h1 u hall
    obtain ⟨k', -, hk'⟩ := hT.1 u'
    exact ⟨k', by rw [← hk', hu', sources_eq_image_of_nonconst hall, hu]⟩
  fold := by
    classical
    intro k hk hkE hC
    obtain ⟨u, hu⟩ := hT.2 k hk
    have hdE : Disjoint (vars T u) E := by
      rw [disjoint_left]
      intro x hx hxE
      exact hkE (mem_meetSet.mpr ⟨x, by rw [← hu]; exact hx, hxE⟩)
    obtain ⟨x₀, hx₀, hx₀C⟩ := not_disjoint_iff.mp hC
    obtain ⟨c, hc⟩ := mem_constSet.mp hx₀C
    rcases h2 u hdE ⟨x₀, by rw [hu]; exact hx₀, c, hc⟩ with he | hn
    · left
      intro x hx hxC
      obtain ⟨q, hq⟩ := exists_inr_of_not_mem_constSet hxC
      have hxin : x ∈ (vars T u).filter fun p' => q.1 ∈ srcVar (σ p') :=
        mem_filter.mpr ⟨by rw [hu]; exact hx, by rw [hq]; simp [srcVar]⟩
      have h2c : 1 < ((vars T u).filter fun p' => q.1 ∈ srcVar (σ p')).card := by
        have hpos := card_pos.mpr ⟨x, hxin⟩
        obtain ⟨j, hj⟩ := he q.1
        omega
      obtain ⟨x', hx', hne⟩ := exists_mem_ne h2c x
      obtain ⟨hx'u, hx's⟩ := mem_filter.mp hx'
      cases hσ : σ x' with
      | inl c' =>
        rw [hσ] at hx's
        simp [srcVar] at hx's
      | inr q' =>
        rw [hσ] at hx's
        have hqq : q.1 = q'.1 := by simpa [srcVar] using hx's
        refine ⟨x', by rw [← hu]; exact hx'u, hne, fun hcon => ?_, ?_⟩
        · obtain ⟨c', hc'⟩ := mem_constSet.mp hcon
          rw [hσ] at hc'
          exact absurd hc' (by simp)
        · rw [srcMap_of_eq hσ, srcMap_of_eq hq, hqq]
    · right
      intro x hx hxC
      obtain ⟨q, hq⟩ := exists_inr_of_not_mem_constSet hxC
      rw [srcMap_of_eq hq]
      exact hn (mem_biUnion.mpr ⟨x, by rw [hu]; exact hx, by rw [hq]; simp [srcVar]⟩)

/-- **Outside the light partial event the core is small**, with exempt variables `E`:
`core_lt_of_not_lightPartialBadL` with the `6 |E|` exempt positions counted as deletions, and the
source bound `4M ≤ #sources` in place of the bound from unsatisfiability. -/
theorem core_lt_of_not_lightPartialBadEx {ι : Type*} [Fintype ι] [DecidableEq ι] {L M : ℕ}
    {ω : Sample (tkA * M)} {T : ParityBoard (tkA * M * 3) ι} (hT : KeptLike ω T)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    {E : Finset (Fin (tkA * M * 3))}
    (hM : 1000000 * (L + 6 * E.card) ≤ M) (hdel : DelOK ω L) (hcut : CutOK ω (3 * M))
    (hω : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) {K : ℕ} (hK : lpG + 200 ≤ K)
    {A : Finset (Fin (tkA * M * 3))} {σ : LitSubst (tkA * M * 3)}
    (hA : A.card ≤ tkA * M * 3 / 2 ^ K) (h1 : OntoRule T σ) (h2 : FoldRuleEx T 28 A E σ)
    (hsrc : 4 * M ≤ (sources σ univ).card) :
    (coreMoved σ).card < 3 * M := by
  classical
  by_contra hge
  push Not at hge
  have hP := partialFoldEx_of_rules hT h1 h2
  have hBc := card_nearVars_le hdeg 28 A
  have hsmall := lp_small hK hA
  have hI := card_idPart σ
  have hN : tkA * M * 3 = 2 ^ 30 * M * 3 := rfl
  have eK : retrK = 1000000 * 2 ^ 30 := retrK_eq
  have hdelE : (deleted (rv ω) ∪ meetSet ω E).card ≤ L + 6 * E.card :=
    (card_union_le _ _).trans (Nat.add_le_add hdel (card_meetSet_le ω E))
  obtain ⟨hv, hhv⟩ : ∃ hv, hv = (heavySet (srcMap σ) retrK).card := ⟨_, rfl⟩
  have hh : hv * (1000000 * 2 ^ 30) ≤ tkA * M * 3 := by
    calc hv * (1000000 * 2 ^ 30) = (heavySet (srcMap σ) retrK).card * retrK := by rw [hhv, eK]
      _ ≤ tkA * M * 3 := card_heavySet_mul_le (srcMap σ) retrK
  have hGpos : 0 < retrK * retrK ^ retrK := Nat.mul_pos retrK_pos (pow_pos retrK_pos _)
  have haG : 19 ^ 28 * A.card ≤ 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hGpos)
  have hB : (nearVars T 28 A).card * (retrK * retrK ^ retrK) ≤
      18 * (19 ^ 28 * (A.card * (retrK * retrK ^ retrK))) := by
    calc (nearVars T 28 A).card * (retrK * retrK ^ retrK)
        ≤ 18 * (19 ^ 28 * A.card) * (retrK * retrK ^ retrK) := Nat.mul_le_mul_right _ hBc
      _ = _ := by ring
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) := ⟨_, rfl⟩
  rw [← hbb] at hsmall haG hB
  obtain ⟨ba, hba⟩ : ∃ ba, ba = 19 ^ 28 * A.card := ⟨_, rfl⟩
  rw [← hba] at haG hBc
  obtain ⟨LE, hLE⟩ : ∃ LE, LE = L + 6 * E.card := ⟨_, rfl⟩
  rw [← hLE] at hdelE hM
  have hx₀ : M / 250 ≤ (lightMoved (srcMap σ) retrK).card := by
    by_cases hIt : 3 * M ≤ (fixSet (srcMap σ) \ constSet σ).card
    · have hc := hP.cut hdelE hcut hIt (by omega) retrK
      rw [← hhv] at hc
      omega
    · have h3 := card_image_nonconst_le (srcMap σ) (constSet σ) retrK
      have h4 := card_le_card (sources_univ_subset σ)
      rw [← hhv] at h3
      omega
  refine hω (hP.mem_lightPartialBad (L := LE) (g₀ := retrK) (K := retrK) (m := retrK)
    (k₀ := M / 250) (x₀ := M / 250) (bB := 18 * bb) retrK_pos retrK_pos hdelE hB hx₀ ?_)
  intro mm y x e1 e2 e3
  rw [retrK_eq] at e1 e2
  unfold tkA at e1 e2
  constructor <;> omega

/-- **`DefectFree` with exempt variables**, the remaining statement of case (b2) for released
variables: as `DefectFree`, with the fold rule required only of the constraints avoiding a set
`E ⊆ A` of at most `e` variables, and a lower bound `k₀` on the number of sources in place of the
bound from unsatisfiability. -/
def DefectFreeEx {n : ℕ} {ι : Type*} [Fintype ι] (T : ParityBoard n ι) (r s e k₀ t : ℕ) :
    Prop :=
  ∀ (A E : Finset (Fin n)) (σ : LitSubst n), A.card ≤ s → E ⊆ A → E.card ≤ e →
    ¬ (∀ x, ∃ q, σ x = .inr q) → Disjoint (sources σ univ) A →
    OntoRule T σ → FoldRuleEx T r A E σ → k₀ ≤ (sources σ univ).card → MovesAtMost t σ

/-- **`DefectFreeEx` outside the light partial event**, with at most `L` deletions and at most
`e` exempt variables, `10⁶ (L + 6e) ≤ M`. The event is the release's `LightPartialBad`: no new
probabilistic statement. -/
theorem defectFreeEx_of_not_lightPartialBadL {L M m e : ℕ} {ω : Sample (tkA * M)}
    {T : ParityBoard (tkA * M * 3) (Fin m)} {D : Finset (Fin m)} (hT : KeptLike ω T)
    (hB : SRBoardProps T D) (hKx : SRKerExProps T) (hM : 1000000 * (L + 6 * e) ≤ M)
    (hdel : DelOK ω L) (hcut : CutOK ω (3 * M))
    (hω : ω ∉ LightPartialBad (tkA * M) lpG (M / 250)) {K : ℕ} (hK : lpG + 200 ≤ K) :
    DefectFreeEx T 28 (tkA * M * 3 / 2 ^ K) e (4 * M) (tkA * M * 3 / tkA) := by
  intro A E σ hA hEA hEe _ _ h1 h2 hsrc
  rw [n_div_tkA]
  have hM' : 1000000 * (L + 6 * E.card) ≤ M := by
    have : 6 * E.card ≤ 6 * e := Nat.mul_le_mul_left _ hEe
    omega
  have hcore := core_lt_of_not_lightPartialBadEx hT hB.2.2.2.2.1 hM' hdel hcut hω hK hA h1 h2 hsrc
  have hsmall := lp_small hK hA
  have hGpos : 0 < retrK * retrK ^ retrK := Nat.mul_pos retrK_pos (pow_pos retrK_pos _)
  have haG : 19 ^ 28 * A.card ≤ 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hGpos)
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = 19 ^ 28 * (A.card * (retrK * retrK ^ retrK)) := ⟨_, rfl⟩
  rw [← hbb] at hsmall haG
  have hmv : MovesAtMost (216 * (19 ^ 28 * A.card)) σ :=
    movesAtMost_of_core_small_boardEx hB hKx hEA h1 h2 (by rw [n_div_tkA]; omega) (by
      have hN : tkA * M * 3 = 2 ^ 30 * M * 3 := rfl
      omega)
  unfold MovesAtMost at hmv ⊢
  omega

end RandomXor

end Redundancy


/-!
# Part A: rigidity relative to `F ∖ star(Y)` for arbitrary substitution witnesses

Every substitution witness `σ` that fixes the released set `Y` (as the release simulation makes it)
and fails rigidity relative to `F' = board T ∖ star(Y)` at an index `i` of the expansion families
gives, after the release's fake constants on a closed member `β ⊇ nearSet ∪ Y`, a substitution
that is inert modulo `β` except on the constraints through `Y` (`InertModVEx`). Such a
substitution satisfies the onto rule and the fold rule off `Y` (`FoldRuleEx`), so `DefectFreeEx`
(Part B) bounds its moves.

Copied from the release, with changes marked: `onto_or_localCore` (`Xor/NearAutomorphisms.lean`),
`relRigidConclusion_of_not_nearInert` (same file), `inertModV_fake_of_not_conclusion`
(`Xor/FixedValuesStep.lean`), `relRigidConclusion_of_fake`/`of_superset`
(`Xor/InertRemainder.lean`), `cases_of_violated_at`, `onto_of_nonConst` (`Xor/ValueSensitive.lean`),
`cases_at_defect`, `sources_near`, `onto_viol` (`Xor/Defect.lean`), and
`inertOutsideRemainder_of_noNormInertRuinV'` (`Xor/ValueSensitive.lean`).
-/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset FreshProduct RandomXor

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### `F' = board T ∖ star(Y)` -/

theorem mem_off {T : ParityBoard n ι} {Y : Finset (Fin n)} {Q : Pattern n} (hQ : Q ∈ board T)
    (hY : ∀ y ∈ Y, y ∉ Q.support) : Q ∈ board T \ StarFree.starOf T Y := by
  classical
  refine mem_sdiff.mpr ⟨hQ, fun h => ?_⟩
  unfold StarFree.starOf at h
  obtain ⟨-, y, hy, hyQ⟩ := mem_filter.mp h
  exact hY y hy hyQ

/-- A blanket through a variable that `σ` fixes pulls back onto that variable. -/
theorem not_disjoint_pull_of_fix {σ : LitSubst n} {Y : Finset (Fin n)}
    (hfix : ∀ y ∈ Y, FixP y σ) {Q : Pattern n} {y : Fin n} (hy : y ∈ Y) (hyQ : y ∈ Q.support) :
    ¬ Disjoint (litVars (σ.pull Q.fixed)) Y := by
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff _ _).mp hyQ
  have h := LitSubst.mem_pull hb (hfix y hy)
  exact not_disjoint_iff.mpr ⟨y, mem_image.mpr ⟨_, h, rfl⟩, hy⟩

/-- **Rigidity relative to `F' = board T ∖ star(Y)`** (the release's `RelRigidConclusion` with
the obstruction taken in `F'`). For `fam = weaken (relFamily T ρ …)` this is `RigidAt F' fam`. -/
def RelRigidOff (T : ParityBoard n ι) (Y : Finset (Fin n)) (ρ : Pattern n) (c k : ℕ)
    (A : Pattern n) (σ : LitSubst n) : Prop :=
  ∃ Q ∈ insert A (board T \ StarFree.starOf T Y), ¬ σ.Kills Q.fixed ∧
    ∃ β, RelMem T ρ c k β ∧ A.fixed ∪ σ.pull Q.fixed ⊆ β.fixed

omit [DecidableEq ι] in
/-- `onto_or_localCore`, remembering the constraint of the local core. -/
theorem onto_or_localCoreAt {T : ParityBoard n ι} {σ : LitSubst n} {Q : Pattern n}
    (hQ : Q ∈ board T) {u' : ι} (hsub : vars T u' ⊆ litVars (σ.pull Q.fixed)) :
    (∃ Q' ∈ board T, Q'.fixed ⊆ σ.pull Q.fixed) ∨
      ∃ u, (∀ p ∈ vars T u, p ∈ Q.support) ∧
        (∀ v : Vertex n, u' ∉ T.violated v → u ∈ T.violated (σ.apply v)) ∧
        ∀ p ∈ vars T u, srcVar (σ p) ⊆ vars T u' := by
  classical
  obtain ⟨u, B, hB, rfl⟩ := mem_board.mp hQ
  obtain ⟨hBi, hBj, hBk, hBc⟩ := mem_group.mp hB
  have hlv : litVars B.toPattern.fixed = {B.i, B.j, B.k} := by
    simp [litVars, Blocker.toPattern, image_insert]
  have hsrc : vars T u' ⊆ srcVar (σ B.i) ∪ (srcVar (σ B.j) ∪ srcVar (σ B.k)) := by
    refine hsub.trans ((litVars_pull_subset σ _).trans ?_)
    rw [hlv]
    simp [sources, biUnion_insert]
  have h3 : 3 ≤ (srcVar (σ B.i) ∪ (srcVar (σ B.j) ∪ srcVar (σ B.k))).card := by
    have := card_le_card hsrc
    rwa [card_vars] at this
  have hle1 : ∀ e : Bool ⊕ (Fin n × Bool), (srcVar e).card ≤ 1 := by
    intro e; cases e <;> simp [srcVar]
  have hcu := card_union_le (srcVar (σ B.i)) (srcVar (σ B.j) ∪ srcVar (σ B.k))
  have hcu' := card_union_le (srcVar (σ B.j)) (srcVar (σ B.k))
  have hi1 := hle1 (σ B.i)
  have hj1 := hle1 (σ B.j)
  have hk1 := hle1 (σ B.k)
  have hall1 : (srcVar (σ B.i)).card = 1 ∧ (srcVar (σ B.j)).card = 1 ∧
      (srcVar (σ B.k)).card = 1 := by omega
  have hinr : ∀ e : Bool ⊕ (Fin n × Bool), (srcVar e).card = 1 → ∃ p, e = .inr p := by
    intro e; cases e <;> simp [srcVar]
  obtain ⟨⟨a, f₁⟩, h1⟩ := hinr _ hall1.1
  obtain ⟨⟨b, f₂⟩, h2⟩ := hinr _ hall1.2.1
  obtain ⟨⟨c, f₃⟩, h3'⟩ := hinr _ hall1.2.2
  rw [h1, h2, h3'] at hsrc h3
  simp only [srcVar] at hsrc h3
  have hab : a ≠ b := by
    rintro rfl
    have h4 := card_le_card (show ({a} ∪ ({a} ∪ {c}) : Finset (Fin n)) ⊆ {a, c} by
      intro x; simp only [mem_union, mem_singleton, mem_insert]; tauto)
    have := card_le_two (a := a) (b := c)
    omega
  have hac : a ≠ c := by
    rintro rfl
    have h4 := card_le_card (show ({a} ∪ ({b} ∪ {a}) : Finset (Fin n)) ⊆ {a, b} by
      intro x; simp only [mem_union, mem_singleton, mem_insert]; tauto)
    have := card_le_two (a := a) (b := b)
    omega
  have hbc : b ≠ c := by
    rintro rfl
    have h4 := card_le_card (show ({a} ∪ ({b} ∪ {b}) : Finset (Fin n)) ⊆ {a, b} by
      intro x; simp only [mem_union, mem_singleton, mem_insert]; tauto)
    have := card_le_two (a := a) (b := b)
    omega
  have habc : vars T u' ⊆ {a, b, c} := by
    intro q hq
    have := hsrc hq
    simp only [mem_union, mem_singleton] at this
    simp only [mem_insert, mem_singleton]
    tauto
  have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have heq : vars T u' = {a, b, c} :=
    eq_of_subset_of_card_le habc (by rw [hcard3, card_vars])
  have hiu : T.i u' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ i_mem_vars T u'
  have hju : T.j u' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ j_mem_vars T u'
  have hku : T.k u' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ k_mem_vars T u'
  set val : Fin n → Bool := fun x =>
    if x = a then (B.bi ^^ f₁) else if x = b then (B.bj ^^ f₂) else (B.bk ^^ f₃) with hval
  have hpa : (a, val a) ∈ σ.pull B.toPattern.fixed := by
    rw [hval]; simp only
    exact LitSubst.mem_pull (by simp [Blocker.toPattern]) h1
  have hpb : (b, val b) ∈ σ.pull B.toPattern.fixed := by
    rw [hval]; simp only [if_neg (Ne.symm hab)]
    exact LitSubst.mem_pull (by simp [Blocker.toPattern]) h2
  have hpc : (c, val c) ∈ σ.pull B.toPattern.fixed := by
    rw [hval]; simp only [if_neg (Ne.symm hac), if_neg (Ne.symm hbc)]
    exact LitSubst.mem_pull (by simp [Blocker.toPattern]) h3'
  have hpall : ∀ x ∈ ({a, b, c} : Finset (Fin n)), (x, val x) ∈ σ.pull B.toPattern.fixed := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hpa
    · exact hpb
    · exact hpc
  have hva : val a = (B.bi ^^ f₁) := by simp [hval]
  have hvb : val b = (B.bj ^^ f₂) := by simp [hval, Ne.symm hab]
  have hvc : val c = (B.bk ^^ f₃) := by simp [hval, Ne.symm hac, Ne.symm hbc]
  have hperm : ∀ g : Fin n → Bool,
      ((g (T.i u') ^^ g (T.j u')) ^^ g (T.k u')) = ((g a ^^ g b) ^^ g c) := fun g =>
    xor3_perm g hab hac hbc hiu hju hku (T.hij u') (T.hik u') (T.hjk u')
  by_cases hπ : ((val (T.i u') ^^ val (T.j u')) ^^ val (T.k u')) = T.charge u'
  · left
    let B' : Blocker n := ⟨T.i u', T.j u', T.k u', T.hij u', T.hik u', T.hjk u',
      val (T.i u'), val (T.j u'), val (T.k u')⟩
    have hB' : B' ∈ T.group u' := mem_group.mpr ⟨rfl, rfl, rfl, hπ⟩
    refine ⟨B'.toPattern, mem_board.mpr ⟨u', B', hB', rfl⟩, fun ib hib => ?_⟩
    simp only [Blocker.toPattern, B', mem_insert, mem_singleton] at hib
    rcases hib with rfl | rfl | rfl
    · exact hpall _ hiu
    · exact hpall _ hju
    · exact hpall _ hku
  · right
    refine ⟨u, fun p hp => ?_, fun v hv => ?_, fun p hp => ?_⟩
    · rcases vars_cases hp with rfl | rfl | rfl
      · exact (Pattern.mem_support_iff _ _).mpr ⟨B.bi, by rw [← hBi]; simp [Blocker.toPattern]⟩
      · exact (Pattern.mem_support_iff _ _).mpr ⟨B.bj, by rw [← hBj]; simp [Blocker.toPattern]⟩
      · exact (Pattern.mem_support_iff _ _).mpr ⟨B.bk, by rw [← hBk]; simp [Blocker.toPattern]⟩
    · have hv' := hv
      rw [mem_violated] at hv'
      rw [mem_violated, ← hBi, ← hBj, ← hBk]
      simp only [LitSubst.apply, h1, h2, h3', LitSubst.eval]
      rw [hperm v] at hv'
      rw [hperm val, hva, hvb, hvc] at hπ
      rw [← hBc]
      revert hv' hπ
      cases v a <;> cases v b <;> cases v c <;> cases f₁ <;> cases f₂ <;> cases f₃ <;>
        cases B.bi <;> cases B.bj <;> cases B.bk <;> cases T.charge u' <;> decide
    · rw [heq]
      rcases vars_cases hp with rfl | rfl | rfl
      · rw [← hBi, h1]; simp [srcVar]
      · rw [← hBj, h2]; simp [srcVar]
      · rw [← hBk, h3']; simp [srcVar]

/-- **The deterministic route relative to `F'`.** As `relRigidConclusion_of_not_nearInert`,
for a witness fixing `Y`, with `Y` added to the exempt near set, without the hypothesis on local
cores (a local core at the constraint of the obstruction gives the conclusion directly). -/
theorem relRigidOff_of_not_nearInert {T : ParityBoard n ι} {ρ A : Pattern n} {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hk2 : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k)
    (hA : RelMem T ρ c k A)
    (hkx : 3 * A.width + 3 ≤ k) (hRw : 2 * c * A.width + c * (A.width + 3) ≤ R)
    {σ : LitSubst n} {Y : Finset (Fin n)} (hfix : ∀ y ∈ Y, FixP y σ)
    (hN : ¬ NearInert T (2 * c * 3) (nearSet T ρ A c R ∪ Y) σ) :
    RelRigidOff T Y ρ c k A σ := by
  classical
  obtain ⟨hG, hmax⟩ := closureOf_spec T ρ (ρ.support ∪ A.support) c R
  set G := closureOf T ρ (ρ.support ∪ A.support) c R with hGdef
  have hGc : G.card ≤ 2 * c * A.support.card := hG.card_le hR le_rfl
  have hAs := A.support_card_le_width
  have hGw : G.card ≤ 2 * c * A.width := hGc.trans (Nat.mul_le_mul_left _ hAs)
  have hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + 3) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card :=
    fun K hKs hKG hKne hKc => closure_max_lt hG hmax hKs hKG hKne (by linarith)
  have hGk : G.card + c * (A.width + 3) ≤ c * k := by
    have : c * (3 * A.width + 3) ≤ c * k := Nat.mul_le_mul_left _ hkx
    nlinarith
  unfold NearInert at hN
  push Not at hN
  obtain ⟨Q, hQ, hfarY, hK, hC, hQ', hvirt⟩ := hN
  have hfar : Disjoint (litVars (σ.pull Q.fixed)) (nearSet T ρ A c R) :=
    disjoint_of_subset_right subset_union_left hfarY
  have hQY : ∀ y ∈ Y, y ∉ Q.support := fun y hy hyQ =>
    not_disjoint_pull_of_fix hfix hy hyQ (disjoint_of_subset_right subset_union_right hfarY)
  have hQoff : Q ∈ board T \ StarFree.starOf T Y := mem_off hQ hQY
  by_cases hs : ∃ u', vars T u' ⊆ litVars (σ.pull Q.fixed)
  · obtain ⟨u', hsub⟩ := hs
    rcases onto_or_localCoreAt hQ hsub with ⟨Q', hQ'b, hQ's⟩ | ⟨u, huQ, hviol, hsrc⟩
    · exact absurd hQ's (hQ' Q' hQ'b)
    -- a local core at the constraint `u` of the obstruction: rigid at a blanket of `u`
    set H := relFamily T ρ hR hk2 hck with hH
    obtain ⟨β, hβ, hle, -, hXβ⟩ := H.extend_to (vars T u') hA (by
      rw [card_vars]; have := hA.1; omega)
    have hu' : u' ∉ T.violated (vtx β) := not_violated_vtx H hβ hXβ
    obtain ⟨B, hB, hBy⟩ := (T.mem_violated_iff _ u).mp (hviol _ hu')
    have hsrcB : ∀ ib ∈ B.toPattern.fixed, srcVar (σ ib.1) ⊆ β.support :=
      fun ib hib => (hsrc _ (mem_vars_of_blocker hB hib)).trans hXβ
    obtain ⟨hkill, hpull⟩ := pull_subset β σ B.toPattern
      ((Blocker.toPattern_covers_iff B _).mpr hBy) hsrcB
    have hBoff : B.toPattern ∈ board T \ StarFree.starOf T Y := by
      refine mem_off (mem_board.mpr ⟨u, B, hB, rfl⟩) fun y hy hyB => ?_
      obtain ⟨b, hb⟩ := (Pattern.mem_support_iff _ _).mp hyB
      exact hQY y hy (huQ y (mem_vars_of_blocker hB hb))
    exact ⟨B.toPattern, mem_insert_of_mem hBoff, hkill, β, hβ,
      union_subset (fun _ h => hle h) hpull⟩
  push Not at hs
  have hY : ∀ K : Finset ι, K.Nonempty → K.card < 2 * c * 3 →
      ¬ bdry T K ⊆ litVars (σ.pull Q.fixed) := by
    intro K hKne hKc hsub
    by_cases h2 : 2 ≤ K.card
    · exact hvirt K h2 hKc hsub
    · obtain ⟨u', rfl⟩ : ∃ u', K = {u'} :=
        card_eq_one.mp (by have := hKne.card_pos; omega)
      rw [bdry_singleton] at hsub
      exact hs u' hsub
  obtain ⟨v₀, hv₀⟩ := exists_vertex_of_not_contra hC
  obtain ⟨β, hβ, hsub⟩ := relMem_extend_far_gen hR hk hA hGmax hGk (card_litVars_pull_le hQ σ)
    hfar hY hv₀ (by omega)
  exact ⟨Q, mem_insert_of_mem hQoff, hK, β, hβ, hsub⟩

/-- `relRigidConclusion_of_fake` relative to `F'`. -/
theorem relRigidOff_of_fake {T : ParityBoard n ι} {Y : Finset (Fin n)} {ρ A : Pattern n}
    {c k : ℕ} {σ : LitSubst n} {F : Finset (Fin n × Bool)} (hF : F ⊆ A.fixed)
    (h : RelRigidOff T Y ρ c k A (fakeSubst σ F)) : RelRigidOff T Y ρ c k A σ := by
  obtain ⟨Q, hQ, hK, β, hβ, hsub⟩ := h
  refine ⟨Q, hQ, fun hk => hK (kills_fake_of_kills hk), β, hβ, union_subset
    (subset_union_left.trans hsub) ?_⟩
  refine (pull_subset_fake_union hK).trans (union_subset (subset_union_right.trans hsub) ?_)
  exact hF.trans (subset_union_left.trans hsub)

/-- `RelRigidConclusion.of_superset` relative to `F'`. -/
theorem RelRigidOff.of_superset {T : ParityBoard n ι} {Y : Finset (Fin n)} {ρ A B : Pattern n}
    {c k : ℕ} {σ : LitSubst n} (hAB : A.fixed ⊆ B.fixed) (h : RelRigidOff T Y ρ c k B σ) :
    RelRigidOff T Y ρ c k A σ := by
  obtain ⟨Q, hQ, hK, β, hβ, hsub⟩ := h
  rcases mem_insert.mp hQ with rfl | hQ
  · refine ⟨A, mem_insert_self _ _, fun ⟨ib, hib, hk⟩ => hK ⟨ib, hAB hib, hk⟩, β, hβ, ?_⟩
    exact (union_subset_union hAB (pull_mono σ hAB)).trans hsub
  · exact ⟨Q, mem_insert_of_mem hQ, hK, β, hβ,
      (union_subset_union hAB subset_rfl).trans hsub⟩

/-- **Inert modulo `β`, except on the constraints through `E`.** -/
def InertModVEx (T : ParityBoard n ι) (r : ℕ) (β : Pattern n) (σ : LitSubst n)
    (E : Finset (Fin n)) : Prop :=
  ∀ Q ∈ board T, (∃ y ∈ E, y ∈ Q.support) ∨ σ.Kills Q.fixed ∨ Contra (σ.pull Q.fixed) ∨
    (∃ Q' ∈ board T, Q'.fixed ⊆ σ.pull Q.fixed) ∨ BoundV T r β σ Q

/-- **The fake step relative to `F'`.** As `inertModV_fake_of_not_conclusion`: failure of
rigidity relative to `F'` gives `InertModVEx` with the constraints through `Y` exempt. -/
theorem inertModVEx_fake_of_not_off {T : ParityBoard n ι} {ρ A β : Pattern n} {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hβ : RelMem T ρ c k β)
    (hAβ : A.fixed ⊆ β.fixed) (hρβ : ρ.fixed ⊆ β.fixed) {G : Finset ι}
    (hGv : G.biUnion (vars T) ⊆ β.support)
    (hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (β.width + 2) → K.card < 2 * c * (bdry T K \ β.support).card)
    (hGk : G.card + c * (β.width + 2) ≤ c * k) (hkx : β.width + 2 ≤ k)
    {X : Finset (Fin n)} (hX : X ⊆ β.support) {σ : LitSubst n} (hI : InertOutside T X σ)
    {Y : Finset (Fin n)} (hnc : ¬ RelRigidOff T Y ρ c k A σ) :
    InertModVEx T (2 * c * 2) β (fakeSubst σ β.fixed) Y := by
  classical
  have hnc' : ¬ RelRigidOff T Y ρ c k β (fakeSubst σ β.fixed) := fun h' =>
    hnc ((relRigidOff_of_fake subset_rfl h').of_superset hAβ)
  set σ' := fakeSubst σ β.fixed
  intro Q hQ
  by_cases hQY : ∃ y ∈ Y, y ∈ Q.support
  · exact Or.inl hQY
  refine Or.inr ?_
  have hQoff : Q ∈ board T \ StarFree.starOf T Y :=
    mem_off hQ fun y hy hyQ => hQY ⟨y, hy, hyQ⟩
  by_cases hd : Disjoint (litVars (σ.pull Q.fixed)) β.support
  · obtain ⟨hp, hkk⟩ := pull_kills_congr (fake_agree hd)
    rcases hI Q hQ (disjoint_of_subset_right hX hd) with h | h | h
    · exact Or.inl (hkk.mpr h)
    · exact Or.inr (Or.inl (hp ▸ h))
    · exact Or.inr (Or.inr (Or.inl (hp ▸ h)))
  have h2 := card_litVars_pull_fake_le_two (σ := σ) (P := β) hQ hd
  by_cases hK : σ'.Kills Q.fixed
  · exact Or.inl hK
  by_cases hC : Contra (σ'.pull Q.fixed)
  · exact Or.inr (Or.inl hC)
  by_cases hO : ∃ Q' ∈ board T, Q'.fixed ⊆ σ'.pull Q.fixed
  · exact Or.inr (Or.inr (Or.inl hO))
  refine Or.inr (Or.inr (Or.inr ⟨exists_const_fake hd, h2,
    litVars_pull_fake_disjoint σ β Q.fixed, ?_⟩))
  by_contra hB
  push Not at hB
  obtain ⟨v₀, hv₀⟩ := exists_vertex_of_not_contra hC
  obtain ⟨β', hβ', hsub⟩ := relMem_extend_near_val hR hk hβ hρβ hGv hGmax hGk h2
    (litVars_pull_fake_disjoint σ β Q.fixed)
    (fun K hKne hKc hKs hKm hall => by
      obtain ⟨v, hvβ, hvx, hv0⟩ := hB K hKne hKc hKs hKm
      exact hall v hvβ hvx hv0) hv₀ hkx
  exact hnc' ⟨Q, mem_insert_of_mem hQoff, hK, β', hβ', hsub⟩

omit [Fintype ι] [DecidableEq ι] in
theorem not_exempt {T : ParityBoard n ι} {E : Finset (Fin n)} {u : ι}
    (hu : Disjoint (vars T u) E) {B : Blocker n} (hB : B ∈ T.group u) :
    ¬ ∃ y ∈ E, y ∈ B.toPattern.support := by
  rintro ⟨y, hyE, hy⟩
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff _ _).mp hy
  exact disjoint_left.mp hu (mem_vars_of_blocker hB hb) hyE

theorem InertModVEx.cases_of_violated_at {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} {E : Finset (Fin n)} (h : InertModVEx T r β σ E) {v : Vertex n} {u : ι}
    (huE : Disjoint (vars T u) E) (hu : u ∈ T.violated (σ.apply v)) :
    (∃ u', vars T u' ⊆ sources σ (vars T u) ∧ u' ∈ T.violated v) ∨
      ((∃ x ∈ vars T u, ∃ c, σ x = .inl c) ∧ ∃ K : Finset ι, K.Nonempty ∧ K.card < r ∧
        (oddBdry T K \ β.support).card ≤ 2 ∧
        ¬ Disjoint (oddBdry T K) (sources σ (vars T u))) := by
  classical
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hu
  have hQ : B.toPattern ∈ board T := mem_board.mpr ⟨u, B, hB, rfl⟩
  have hcv : ∀ ib ∈ B.toPattern.fixed, σ.apply v ib.1 = ib.2 :=
    (Blocker.toPattern_covers_iff B _).mpr hBc
  obtain ⟨hK, hpull⟩ := LitSubst.holds_pull hcv
  rcases h _ hQ with hE | hk | ⟨i, h1, h2⟩ | ⟨Q', hQ', hsub⟩ |
    ⟨⟨ib, hib, c, hc⟩, h2, -, K, hKne, hKr, hKs, hKm, -⟩
  · exact absurd hE (not_exempt huE hB)
  · exact absurd hk hK
  · have e1 := hpull _ h1
    have e2 := hpull _ h2
    simp only at e1 e2
    rw [e1] at e2
    exact absurd e2 (by decide)
  · left
    obtain ⟨u', B', hB', rfl⟩ := mem_board.mp hQ'
    exact ⟨u', (vars_subset_litVars_of_group hB' hsub).trans
        (litVars_pull_subset_sources_vars σ hB),
      (T.mem_violated_iff _ u').mpr ⟨B', hB',
        (Blocker.toPattern_covers_iff B' v).mp fun ib hib => hpull ib (hsub hib)⟩⟩
  · right
    refine ⟨⟨ib.1, mem_vars_of_blocker hB hib, c, hc⟩, K, hKne, hKr, ?_, fun hd =>
      hKm (disjoint_of_subset_right (litVars_pull_subset_sources_vars σ hB) hd)⟩
    refine (card_le_card fun p hp => ?_).trans h2
    rcases mem_union.mp (hKs (mem_sdiff.mp hp).1) with h' | h'
    · exact absurd h' (mem_sdiff.mp hp).2
    · exact h'

theorem InertModVEx.onto_of_nonConst {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} {E : Finset (Fin n)} (h : InertModVEx T r β σ E) {u : ι}
    (huE : Disjoint (vars T u) E) (hu : ∀ x ∈ vars T u, ∃ q, σ x = .inr q) : ∃ u', vars T u' = sources σ (vars T u) := by
  classical
  obtain ⟨v, hv⟩ := exists_violated_of_noConst (T := T) (σ := σ) (u := u) hu
  rcases h.cases_of_violated_at huE hv with ⟨u', hsub, -⟩ | ⟨⟨x, hx, c, hc⟩, -⟩
  · have hcard := card_sources_le σ (vars T u)
    rw [card_vars] at hcard
    exact ⟨u', eq_of_subset_of_card_le hsub (by rw [card_vars]; exact hcard)⟩
  · obtain ⟨q, hq⟩ := hu x hx
    rw [hq] at hc
    exact absurd hc (by simp)

theorem InertModVEx.cases_at_defect {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} {E : Finset (Fin n)} (h : InertModVEx T r β σ E) {v : Vertex n} {u : ι}
    (huE : Disjoint (vars T u) E) (hu : u ∈ T.violated (σ.apply v)) :
    (∃ u', vars T u' ⊆ sources σ (vars T u) ∧ u' ∈ T.violated v) ∨
      ((∃ x ∈ vars T u, ∃ c, σ x = .inl c) ∧ ∃ K : Finset ι, K.Nonempty ∧ K.card < r ∧
        oddBdry T K ⊆ β.support ∪ sources σ (vars T u) ∧
        (oddBdry T K \ β.support).card ≤ 2 ∧
        ¬ Disjoint (oddBdry T K) (sources σ (vars T u)) ∧
        (β.Covers v → defect T K v ≠ 0)) := by
  classical
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hu
  have hQ : B.toPattern ∈ board T := mem_board.mpr ⟨u, B, hB, rfl⟩
  have hcv : ∀ ib ∈ B.toPattern.fixed, σ.apply v ib.1 = ib.2 :=
    (Blocker.toPattern_covers_iff B _).mpr hBc
  obtain ⟨hK, hpull⟩ := LitSubst.holds_pull hcv
  have hsrc := litVars_pull_subset_sources_vars σ hB
  rcases h _ hQ with hE | hk | ⟨i, h1, h2⟩ | ⟨Q', hQ', hsub⟩ |
    ⟨⟨ib, hib, c, hc⟩, h2, -, K, hKne, hKr, hKs, hKm, hKd⟩
  · exact absurd hE (not_exempt huE hB)
  · exact absurd hk hK
  · have e1 := hpull _ h1
    have e2 := hpull _ h2
    simp only at e1 e2
    rw [e1] at e2
    exact absurd e2 (by decide)
  · left
    obtain ⟨u', B', hB', rfl⟩ := mem_board.mp hQ'
    exact ⟨u', (vars_subset_litVars_of_group hB' hsub).trans hsrc,
      (T.mem_violated_iff _ u').mpr ⟨B', hB',
        (Blocker.toPattern_covers_iff B' v).mp fun ib hib => hpull ib (hsub hib)⟩⟩
  · right
    refine ⟨⟨ib.1, mem_vars_of_blocker hB hib, c, hc⟩, K, hKne, hKr,
      hKs.trans (union_subset_union (Subset.refl _) hsrc), ?_,
      fun hd => hKm (disjoint_of_subset_right hsrc hd), fun hv => hKd v hv hpull⟩
    refine (card_le_card fun p hp => ?_).trans h2
    rcases mem_union.mp (hKs (mem_sdiff.mp hp).1) with h' | h'
    · exact absurd h' (mem_sdiff.mp hp).2
    · exact h'

theorem InertModVEx.sources_near {T : ParityBoard n ι} {r : ℕ} {β : Pattern n} {σ : LitSubst n}
    {E : Finset (Fin n)} (h : InertModVEx T r β σ E) (hloc : LocConsistent T (2 * r) β)
    (hx0 : xShadow σ β.support = ∅)
    (hLB : ∀ J : Finset ι, J.Nonempty → J.card < r → 3 ≤ (bdry T J).card) {u : ι} {x : Fin n}
    (hx : x ∈ vars T u) {c : Bool} (hc : σ x = .inl c) (hS : ¬ SatBy T σ u)
    (huE : Disjoint (vars T u) E) :
    sources σ (vars T u) ⊆ nearVars T r β.support := by
  classical
  intro y hy
  by_contra hyn
  set S := sources σ (vars T u) with hSdef
  have hSβ : ∀ p ∈ S, p ∉ β.support := by
    intro p hp hpβ
    obtain ⟨z, -, hz⟩ := mem_biUnion.mp hp
    have hz' : z ∈ xShadow σ β.support := mem_xShadow.mpr (not_disjoint_iff.mpr ⟨p, hz, hpβ⟩)
    rw [hx0] at hz'
    exact absurd hz' (notMem_empty _)
  have hS2 : S.card ≤ 2 := by
    have hs : S ⊆ sources σ ((vars T u).erase x) := by
      intro p hp
      obtain ⟨z, hz, hpz⟩ := mem_biUnion.mp hp
      refine mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨fun he => ?_, hz⟩, hpz⟩
      rw [he, hc] at hpz
      simp [srcVar] at hpz
    have h2 := card_sources_le σ ((vars T u).erase x)
    rw [card_erase_of_mem hx, card_vars] at h2
    exact (card_le_card hs).trans h2
  have hthree : ∀ a b d : Fin n, a ∈ S → b ∈ S → d ∈ S → a ≠ b → a ≠ d → b ≠ d → False := by
    intro a b d ha hb hd hab had hbd
    have h3 : ({a, b, d} : Finset (Fin n)) ⊆ S := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, d} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, had]), card_insert_of_notMem (by simp [hbd]),
        card_singleton]
    have := card_le_card h3
    omega
  have key : ∀ v : Vertex n, β.Covers v → u ∈ T.violated (σ.apply v) →
      ∃ K : Finset ι, K.card < r ∧ ∃ y' ∈ S, y' ≠ y ∧ y' ∈ oddBdry T K ∧
        oddBdry T K ⊆ β.support ∪ {y'} ∧ defect T K v ≠ 0 := by
    intro v hv hviol
    rcases h.cases_at_defect huE hviol with ⟨u', hsub, -⟩ | ⟨-, K, -, hKr, hKs, hK2, hKm, hKd⟩
    · exfalso
      have h3 : 3 ≤ S.card := by
        have := card_le_card hsub
        rwa [card_vars] at this
      omega
    · have hKnear : oddBdry T K ⊆ nearVars T r β.support := by
        intro p hp
        rw [mem_oddBdry] at hp
        obtain ⟨w, hw⟩ := card_pos.mp hp.pos
        obtain ⟨hwK, hpw⟩ := mem_filter.mp hw
        exact mem_biUnion.mpr ⟨w, subset_touch_ball hLB hKr hK2 hwK, hpw⟩
      obtain ⟨y', hy'K, hy'S⟩ := not_disjoint_iff.mp hKm
      have hne : y' ≠ y := fun he => hyn (he ▸ hKnear hy'K)
      refine ⟨K, hKr, y', hy'S, hne, hy'K, fun p hp => ?_, hKd hv⟩
      rcases mem_union.mp (hKs hp) with hpβ | hpS
      · exact mem_union_left _ hpβ
      · refine mem_union_right _ (mem_singleton.mpr ?_)
        by_contra hpy'
        have hpy : p ≠ y := fun he => hyn (he ▸ hKnear hp)
        exact hthree y y' p hy hy'S hpS (Ne.symm hne) (Ne.symm hpy) (Ne.symm hpy')
  unfold SatBy at hS
  push Not at hS
  obtain ⟨v₀, hv₀⟩ := hS
  set v : Vertex n := fun i => if i ∈ β.support then vtx β i else v₀ i with hvdef
  have hvβ : β.Covers v := by
    intro ib hib
    have hs : ib.1 ∈ β.support := (Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩
    simp only [hvdef, hs, if_true]
    exact covers_vtx β ib hib
  have hvv : σ.apply v = σ.apply v₀ :=
    apply_eq_of_xShadow hx0 fun i hi => by simp [hvdef, hi]
  have hviol : u ∈ T.violated (σ.apply v) := by rw [hvv]; exact hv₀
  obtain ⟨K, hKr, y', hy'S, hne, hy'K, hKs, hKd⟩ := key v hvβ hviol
  have hv₂β : β.Covers (flipOn v S) := by
    intro ib hib
    have hs : ib.1 ∈ β.support := (Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩
    have hnS : ib.1 ∉ S := fun hS' => hSβ _ hS' hs
    simp only [flipOn, hnS, if_false]
    exact hvβ ib hib
  have hcount : (((vars T u).filter fun p => ¬ Disjoint (srcVar (σ p)) S).card : ZMod 2) = 0 := by
    set F := (vars T u).filter fun p => ¬ Disjoint (srcVar (σ p)) S with hF
    have hF1 : F ⊆ (vars T u).erase x := by
      intro p hp
      obtain ⟨hpu, hpd⟩ := mem_filter.mp hp
      refine mem_erase.mpr ⟨fun he => hpd ?_, hpu⟩
      rw [he, hc]
      simp [srcVar]
    have hF2 : S ⊆ sources σ F := by
      intro p hp
      obtain ⟨z, hz, hpz⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz, not_disjoint_iff.mpr ⟨p, hpz, hp⟩⟩, hpz⟩
    have h1 := card_le_card hF1
    rw [card_erase_of_mem hx, card_vars] at h1
    have h2 := (card_le_card hF2).trans (card_sources_le σ F)
    have h3 : 2 ≤ S.card := by
      have hsub : ({y, y'} : Finset (Fin n)) ⊆ S := by
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have := card_le_card hsub
      rwa [card_pair (Ne.symm hne)] at this
    have h4 : F.card = 2 := by omega
    rw [h4]
    decide
  have hviol₂ : u ∈ T.violated (σ.apply (flipOn v S)) := by
    have e := viol_apply_flipOn T σ v S u
    rw [hcount, add_zero, viol_of_mem hviol] at e
    exact mem_of_viol_eq_one e
  obtain ⟨K₂, hK₂r, y'', hy''S, hne'', hy''K, hK₂s, hK₂d⟩ := key _ hv₂β hviol₂
  have hyy : y'' = y' := by
    by_contra hd
    exact hthree y y' y'' hy hy'S hy''S (Ne.symm hne) (Ne.symm hne'') (Ne.symm hd)
  subst hyy
  have hcard : (symmDiff K K₂).card < 2 * r := by
    have h1 := card_le_card (symmDiff_le_sup (a := K) (b := K₂))
    have h2 := card_union_le K K₂
    rw [sup_eq_union] at h1
    omega
  have hbd : oddBdry T (symmDiff K K₂) ⊆ β.support := by
    intro p hp
    have hp' := mem_oddBdry_symmDiff.mp hp
    rcases mem_union.mp (oddBdry_symmDiff_subset T K K₂ hp) with h1 | h1
    · rcases mem_union.mp (hKs h1) with h2 | h2
      · exact h2
      · rw [mem_singleton] at h2
        subst h2
        exact absurd hy''K (hp'.mp hy'K)
    · rcases mem_union.mp (hK₂s h1) with h2 | h2
      · exact h2
      · rw [mem_singleton] at h2
        subst h2
        exact absurd hy''K (hp'.mp hy'K)
  have h0 := hloc _ hcard hbd v hvβ
  rw [defect_symmDiff] at h0
  have d1 := zmod2_eq_one_of_ne_zero hKd
  have d2 := zmod2_eq_one_of_ne_zero hK₂d
  have hflip : defect T K₂ (flipOn v S) = defect T K₂ v + 1 := by
    have e1 := defect_flip T K₂ (v := v) (v' := Function.update v y'' (!v y'')) hy''K (by simp)
      (fun p hp => by rw [Function.update_of_ne hp])
    have e2 : defect T K₂ (flipOn v S) = defect T K₂ (Function.update v y'' (!v y'')) :=
      defect_congr T K₂ fun p hp => by
        rcases mem_union.mp (hK₂s hp) with h2 | h2
        · have hpS : p ∉ S := fun hS' => hSβ _ hS' h2
          have hpy : p ≠ y'' := fun he => hpS (he ▸ hy''S)
          simp [flipOn, hpS, Function.update_of_ne hpy]
        · rw [mem_singleton] at h2
          subst h2
          simp [flipOn, hy''S]
    rw [e2, e1]
  rw [hflip] at d2
  have d3 : defect T K₂ v = 0 := by linear_combination d2
  rw [d1, d3] at h0
  exact absurd h0 (by decide)

theorem InertModVEx.onto_viol {T : ParityBoard n ι} {r : ℕ} {β : Pattern n} {σ : LitSubst n}
    {E : Finset (Fin n)} (h : InertModVEx T r β σ E) (hLS : LocallySparse T 2) {u : ι}
    (huE : Disjoint (vars T u) E) (hu : ∀ x ∈ vars T u, ∃ q, σ x = .inr q) :
    ∃ u', vars T u' = sources σ (vars T u) ∧
      ∀ v : Vertex n, u ∈ T.violated (σ.apply v) → u' ∈ T.violated v := by
  classical
  obtain ⟨u', hu'⟩ := h.onto_of_nonConst huE hu
  refine ⟨u', hu', fun v hv => ?_⟩
  rcases h.cases_of_violated_at huE hv with ⟨u'', hsub, hviol⟩ | ⟨⟨x, hx, c, hc⟩, -⟩
  · have hcard := card_sources_le σ (vars T u)
    rw [card_vars] at hcard
    have hv'' : vars T u'' = vars T u' := by
      rw [hu']
      exact eq_of_subset_of_card_le hsub (by rw [card_vars]; exact hcard)
    rw [← eq_of_vars_eq hLS hv'']
    exact hviol
  · obtain ⟨q, hq⟩ := hu x hx
    rw [hq] at hc
    exact absurd hc (by simp)

/-! ### From `InertModVEx` to the rules of `DefectFreeEx` -/

/-- The onto rule, when every variable of `E` is sent to a constant. -/
theorem InertModVEx.ontoRule {T : ParityBoard n ι} {r : ℕ} {β : Pattern n} {σ : LitSubst n}
    {E : Finset (Fin n)} (h : InertModVEx T r β σ E) (hLS : LocallySparse T 2)
    (hEc : ∀ y ∈ E, ∃ c, σ y = .inl c) : OntoRule T σ := by
  intro u hu
  have huE : Disjoint (vars T u) E := by
    rw [disjoint_left]
    intro y hyu hyE
    obtain ⟨c, hc⟩ := hEc y hyE
    obtain ⟨q, hq⟩ := hu y hyu
    rw [hc] at hq
    exact absurd hq (by simp)
  exact h.onto_viol hLS huE hu

/-- The fold rule off `E`. -/
theorem InertModVEx.foldRuleEx {T : ParityBoard n ι} {r : ℕ} {β : Pattern n} {σ : LitSubst n}
    {E : Finset (Fin n)} (h : InertModVEx T r β σ E) (hloc : LocConsistent T (2 * r) β)
    (hx0 : xShadow σ β.support = ∅)
    (hLB : ∀ J : Finset ι, J.Nonempty → J.card < r → 3 ≤ (bdry T J).card) :
    FoldRuleEx T r β.support E σ := by
  intro u huE hu
  obtain ⟨x, hx', c, hc⟩ := hu
  by_cases hS : SatBy T σ u
  · exact Or.inl hS.even_readers
  · exact Or.inr (h.sources_near hloc hx0 hLB hx' hc hS huE)

end XorRigidity

end Redundancy


/-! ## Part C: assembly -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity
open RandomXor Finset Filter DeletionLemmas Sparse

/-! Copied verbatim from `table1/XorMixedEveryRhs.lean` (now also in the release as
`Deletion/XorEveryRhs.lean`), renamed with suffix `_c` so this file does not depend on the merge. -/


variable {n : ℕ}

theorem patternHoles_erase_superset_c (G : Finset (Pattern n)) (P : Pattern n) :
    patternHoles G ⊆ patternHoles (G.erase P) := by
  intro v hv
  rw [mem_patternHoles] at hv ⊢
  exact fun Q hQ => hv Q (mem_of_mem_erase hQ)

theorem patternHoles_empty_of_mem_empty_c {G : Finset (Pattern n)} (h : Pattern.empty n ∈ G) :
    ¬ (patternHoles G).Nonempty := by
  rintro ⟨v, hv⟩
  rw [mem_patternHoles] at hv
  exact hv _ h (fun ib hib => by simp [Pattern.empty] at hib)

/-- **The invariant, with few-source witnesses handled by soundness.** As
`DelBud.not_mem_of_rigidAt_resid`, but a witness need only be rigid for `F'` *or* read few
variables. The conclusion: the current family has a hole, or none of its faces is a member. -/
theorem DelBud.holes_or_not_mem_c {F F' : Finset (Pattern n)} {q k w : ℕ} {ρ : Pattern n}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    (H : ConsistencyFamily F' k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hsat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P)
    (hout : ∀ Q ∈ F, Q ∉ F' → ¬ H.mem Q)
    (hk2 : w + 2 * max w q + 1 < k) {S : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → H.mem A →
      RigidAt F' H A σ ∨ w + (sources σ univ).card + max w q + 1 < k)
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (hLw : ∀ A ∈ L, Compat ρ A → A.width ≤ w) :
    (patternHoles G).Nonempty ∨ ∀ P ∈ G, ¬ H.mem P := by
  induction hL with
  | start =>
    refine Or.inr fun P hP => ?_
    by_cases h : P ∈ F'
    · exact H.avoids P h
    · exact hout P hP h
  | @sieve G L D A _ hstep ih =>
    rcases ih hD fun B hB => hLw B (List.mem_cons_of_mem _ hB) with hh | ih'
    · left
      rw [hstep.patternHoles_insert]
      exact hh
    refine Or.inr ?_
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hA
      have hAw := hLw P List.mem_cons_self (hclash P hA)
      rcases hstep with ⟨Q, hQ, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
      · exact ih' Q hQ (H.down hA hle)
      · obtain ⟨β, hβ, hle, -, hi⟩ := H.exists_fixing hA (by omega) i
        obtain ⟨c, hc'⟩ := (Pattern.mem_support_iff β i).mp hi
        have hcov : ∀ v, β.Covers v → P.Covers v ∧ v i = c := fun v hv =>
          ⟨Pattern.covers_of_le hle v hv, hv _ hc'⟩
        cases c
        · exact ih' P0 hP0 (H.down hβ (le_of_covers fun v hv => h0 v (hcov v hv)))
        · exact ih' P1 hP1 (H.down hβ (le_of_covers fun v hv => h1 v (hcov v hv)))
    · exact ih' P hP
  | @subst G L D A σ hσ h' hcheck _ ih =>
    have hLw' : ∀ B ∈ L, Compat ρ B → B.width ≤ w := fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    rcases ih hD hLw' with hh | ih'
    · exact Or.inl ((hcheck.nonempty_iff).mpr hh)
    have hbase := h'.base_subset
    have hsubG := h'.subset
    have hGw : ∀ B ∈ G, Compat ρ B → B.width ≤ max w q := by
      intro B hB hc
      rcases mem_union.mp (hsubG hB) with h | h
      · exact (hFw B h).trans (le_max_right _ _)
      · exact (hLw' B (List.mem_toFinset.mp h) hc).trans (le_max_left _ _)
    have hMk : max w q ≤ k := by omega
    by_cases hhG : (patternHoles G).Nonempty
    · exact Or.inl ((hcheck.nonempty_iff).mpr hhG)
    refine Or.inr ?_
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hmem
      have hA : P.width ≤ w := hLw P List.mem_cons_self (hclash P hmem)
      rcases hrig P σ hσ hA hmem with hR | hfew
      · obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hR
        have hQG : Q ∈ insert P G := by
          rcases mem_insert.mp hQ with rfl | hQF
          · exact mem_insert_self _ _
          · rcases mem_union.mp (hbase (hF' hQF)) with h | h
            · exact mem_insert_of_mem h
            · exact absurd hQF (hD Q h)
        have hQw : Q.width ≤ max w q := by
          rcases mem_insert.mp hQ with rfl | hQ
          · exact hA.trans (le_max_left _ _)
          · exact (hFw Q (hF' hQ)).trans (le_max_right _ _)
        have hsk : (P.fixed ∪ σ.pull Q.fixed).card + max w q + 1 < k := by
          have h1 := card_union_le P.fixed (σ.pull Q.fixed)
          have h2 := card_pull_le σ Q.fixed
          have h3 : P.fixed.card ≤ w := hA
          have h4 : Q.fixed.card ≤ max w q := hQw
          omega
        rcases hcheck Q hQG with hk' | hup
        · exact hkill hk'
        · exact upContra hq H hclash hsat (fun B hB => ih' B hB) (le_max_right _ _) hMk hGw hβ
            hsub hsk hup
      · -- few sources: the obstruction is a current line, found by soundness
        obtain ⟨β, hβ, hle, hβw, hXβ⟩ := H.extend_to (sources σ univ) hmem (by omega)
        have hv : σ.apply (vtx β) ∉ patternHoles G := fun hv => hhG ⟨_, hv⟩
        rw [mem_patternHoles] at hv
        push Not at hv
        obtain ⟨Q, hQ, hcov⟩ := hv
        have hsrc : ∀ ib ∈ Q.fixed, srcVar (σ ib.1) ⊆ β.support := fun ib _ =>
          (subset_biUnion_of_mem (fun i => srcVar (σ i)) (mem_univ ib.1)).trans hXβ
        obtain ⟨hkill, hpull⟩ := pull_subset β σ Q hcov hsrc
        have hsub : P.fixed ∪ σ.pull Q.fixed ⊆ β.fixed := union_subset (fun _ h => hle h) hpull
        have hsk : (P.fixed ∪ σ.pull Q.fixed).card + max w q + 1 < k := by
          have h1 := card_le_card hsub
          have h2 : β.fixed.card = β.width := rfl
          omega
        rcases hcheck Q (mem_insert_of_mem hQ) with hk' | hup
        · exact hkill hk'
        · exact upContra hq H hclash hsat (fun B hB => ih' B hB) (le_max_right _ _) hMk hGw hβ
            hsub hsk hup
    · exact ih' P hP
  | @delDerived G L D P _ _ ih =>
    rcases ih hD hLw with hh | ih'
    · exact Or.inl (hh.mono (patternHoles_erase_superset_c G P))
    · exact Or.inr fun Q hQ => ih' Q (mem_of_mem_erase hQ)
  | @delInit G L D P _ _ ih =>
    rcases ih (fun Q hQ => hD Q (mem_insert_of_mem hQ)) hLw with hh | ih'
    · exact Or.inl (hh.mono (patternHoles_erase_superset_c G P))
    · exact Or.inr fun Q hQ => ih' Q (mem_of_mem_erase hQ)

open Classical in
/-- **The counting, with few-source witnesses exempt from rigidity.** As
`budget_tradeoff_core`; averaged rigidity is required only of witnesses reading many variables. -/
theorem budget_tradeoff_core_few_c {ι : Type} [Fintype ι] {F F' : Finset (Pattern n)}
    {q k w b N : ℕ} (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    {ρ : ι → Pattern n} {fam : ι → ConsistencyFamily F' k}
    (had : ∀ i, AdaptedTo F' (ρ i) (fam i))
    (hout : ∀ i, ∀ Q ∈ F, Q ∉ F' → ¬ (fam i).mem Q)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w →
      ¬ (w + (sources σ univ).card + max w q + 1 < k) →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (href : Pattern.empty n ∈ G) :
    2 ^ b * Fintype.card ι ≤ 2 * L.length * N := by
  classical
  obtain ⟨W, hWc, hWS, hLW⟩ := hL.exists_witnesses
  by_contra hlt
  push Not at hlt
  set Few : LitSubst n → Prop := fun σ => w + (sources σ univ).card + max w q + 1 < k with hFew
  set Wide := L.toFinset.filter fun A => w < A.width with hWide
  set Nar := W.filter fun p => p.1.width ≤ w with hNar
  set Bad1 := Wide.biUnion fun A => (univ : Finset ι).filter fun i => Compat (ρ i) A
  set Bad2 := Nar.biUnion fun p => (univ : Finset ι).filter fun i =>
    (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)
  have hWidec : Wide.card ≤ L.length := (card_filter_le _ _).trans (List.toFinset_card_le L)
  have hNarc : Nar.card ≤ L.length := (card_filter_le _ _).trans hWc
  have h1 : 2 ^ b * Bad1.card ≤ Wide.card * N := by
    calc 2 ^ b * Bad1.card ≤ 2 ^ b * ∑ A ∈ Wide,
          ((univ : Finset ι).filter fun i => Compat (ρ i) A).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ A ∈ Wide, 2 ^ b * ((univ : Finset ι).filter fun i => Compat (ρ i) A).card := by
          rw [mul_sum]
      _ ≤ ∑ _A ∈ Wide, N := sum_le_sum fun A hA => hspread A (mem_filter.mp hA).2
      _ = Wide.card * N := by rw [sum_const, smul_eq_mul]
  have h2 : 2 ^ b * Bad2.card ≤ Nar.card * N := by
    calc 2 ^ b * Bad2.card ≤ 2 ^ b * ∑ p ∈ Nar, ((univ : Finset ι).filter fun i =>
          (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Nar, 2 ^ b * ((univ : Finset ι).filter fun i =>
          (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)).card := by
          rw [mul_sum]
      _ ≤ ∑ _p ∈ Nar, N := sum_le_sum fun p hp => by
          obtain ⟨hpW, hpw⟩ := mem_filter.mp hp
          by_cases hf : Few p.2
          · have he : ((univ : Finset ι).filter fun i =>
                (fam i).mem p.1 ∧ ¬ (RigidAt F' (fam i) p.1 p.2 ∨ Few p.2)) = ∅ :=
              filter_eq_empty_iff.mpr fun i _ h => h.2 (Or.inr hf)
            rw [he, card_empty, mul_zero]
            exact Nat.zero_le _
          · refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_))
              (hrig p.1 p.2 (hWS p hpW) hpw hf)
            obtain ⟨-, hm, hn⟩ := mem_filter.mp hi
            exact mem_filter.mpr ⟨mem_univ _, hm, fun h => hn (Or.inl h)⟩
      _ = Nar.card * N := by rw [sum_const, smul_eq_mul]
  have hlt2 : (Bad1 ∪ Bad2).card < Fintype.card ι := by
    by_contra hge
    push Not at hge
    have hu := card_union_le Bad1 Bad2
    have : 2 ^ b * Fintype.card ι ≤ 2 * L.length * N := by
      calc 2 ^ b * Fintype.card ι ≤ 2 ^ b * (Bad1 ∪ Bad2).card := Nat.mul_le_mul_left _ hge
        _ ≤ 2 ^ b * (Bad1.card + Bad2.card) := Nat.mul_le_mul_left _ hu
        _ = 2 ^ b * Bad1.card + 2 ^ b * Bad2.card := by ring
        _ ≤ Wide.card * N + Nar.card * N := Nat.add_le_add h1 h2
        _ = (Wide.card + Nar.card) * N := by ring
        _ ≤ (2 * L.length) * N := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨i, hiBad⟩ : ∃ i, i ∉ Bad1 ∪ Bad2 := by
    by_contra hno
    push Not at hno
    have : Fintype.card ι ≤ (Bad1 ∪ Bad2).card := by
      rw [← card_univ]
      exact card_le_card fun i _ => hno i
    omega
  have hLw : ∀ A ∈ L, Compat (ρ i) A → A.width ≤ w := by
    intro A hA hc
    by_contra hw
    push Not at hw
    exact hiBad (mem_union_left _ (mem_biUnion.mpr ⟨A, mem_filter.mpr
      ⟨List.mem_toFinset.mpr hA, hw⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩))
  have hr : ∀ (A : Pattern n) (σ : LitSubst n), (A, σ) ∈ W → A.width ≤ w → (fam i).mem A →
      RigidAt F' (fam i) A σ ∨ Few σ := by
    intro A σ hp hA hmem
    by_contra hno
    exact hiBad (mem_union_right _ (mem_biUnion.mpr ⟨(A, σ), mem_filter.mpr ⟨hp, hA⟩,
      mem_filter.mpr ⟨mem_univ _, hmem, hno⟩⟩))
  rcases DelBud.holes_or_not_mem_c hq hFw hF' (fam i) (had i).clash (had i).sat (hout i)
    hk2 hr hLW hD hLw with hh | hno
  · exact patternHoles_empty_of_mem_empty_c href hh
  · exact hno _ href (fam i).empty_mem

open Classical in
/-- **The residual-family lower bound, few-source witnesses exempt.** -/
theorem budget_lowerBound_few_c {F F' : Finset (Pattern n)} {q k w b N : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    {ρ : Fin N → Pattern n} {fam : Fin N → ConsistencyFamily F' k} (hN : 0 < N)
    (had : ∀ i, AdaptedTo F' (ρ i) (fam i))
    (hout : ∀ i, ∀ Q ∈ F, Q ∉ F' → ¬ (fam i).mem Q)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w →
      ¬ (w + (sources σ univ).card + max w q + 1 < k) →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (href : Pattern.empty n ∈ G) : 2 ^ b ≤ 2 * L.length := by
  have h := budget_tradeoff_core_few_c hq hFw hF' had hout hspread hk2
    (fun A σ hS hA hf => by convert hrig A σ hS hA hf using 3) hL hD href
  rw [Fintype.card_fin] at h
  exact Nat.le_of_mul_le_mul_right h hN


end Cnf

namespace XorRigidity

open NearAutomorphism XorExpansion Finset FreshProduct RandomXor

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A fixed variable of the support of `β` becomes a constant under fake constants. -/
theorem fake_const_of_fix {σ : LitSubst n} {β : Pattern n} {y : Fin n} (hy : y ∈ β.support)
    (hσ : FixP y σ) : ∃ c, fakeSubst σ β.fixed y = .inl c := by
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff _ _).mp hy
  unfold FixP at hσ
  show ∃ c, fakeVal β.fixed (σ y) = .inl c
  rw [hσ]
  simp only [fakeVal]
  split_ifs with h1 h2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exfalso
    cases b <;> simp_all

/-- Fake constants on `β` keep every source outside `supp β`. -/
theorem sources_sdiff_subset_fake (σ : LitSubst n) (β : Pattern n) :
    sources σ univ \ β.support ⊆ sources (fakeSubst σ β.fixed) univ := by
  intro j hj
  obtain ⟨hj, hjβ⟩ := mem_sdiff.mp hj
  obtain ⟨x, -, hjx⟩ := mem_biUnion.mp hj
  refine mem_biUnion.mpr ⟨x, mem_univ _, ?_⟩
  cases hσ : σ x with
  | inl c => rw [hσ] at hjx; simp [srcVar] at hjx
  | inr p =>
    rw [hσ] at hjx
    have hjp : j = p.1 := by simpa [srcVar] using hjx
    rw [hjp] at hjβ
    have h1 : (p.1, true) ∉ β.fixed := fun h => hjβ ((Pattern.mem_support_iff _ _).mpr ⟨true, h⟩)
    have h2 : (p.1, false) ∉ β.fixed :=
      fun h => hjβ ((Pattern.mem_support_iff _ _).mpr ⟨false, h⟩)
    show j ∈ srcVar (fakeVal β.fixed (σ x))
    rw [hσ]
    simp only [fakeVal, if_neg h1, if_neg h2, srcVar]
    simp [hjp]

/-- **One index of the expansion families.** A witness `σ` that fixes `Y`, reads at least
`k₀ + s` variables and fails rigidity relative to `F' = board T ∖ star(Y)` at a member `A`
moves at most `t` variables, given `DefectFreeEx` with at least `|Y|` exempt variables (and the
case without constants, which can only occur for `Y = ∅`, from the release's case (b1)). As
`inertOutsideRemainder_of_noNormInertRuinV'` of the release, with `nearSet ∪ Y` in place of
`nearSet`. -/
theorem moves_of_not_relRigidOff {T : ParityBoard n ι} {ρ A : Pattern n}
    {c k R s₀ w₀ s e k₀ t : ℕ} (hc0 : 0 < c)
    (hR : RelExpander T ρ R c) (hk2 : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k)
    (hsupp : ρ.support.card ≤ w₀)
    (hA : RelMem T ρ c k A) (hkx : 3 * A.width + 3 ≤ k)
    (hRw : 2 * c * A.width + c * (A.width + 3) ≤ R)
    {Y : Finset (Fin n)} (hXc : (nearSet T ρ A c R).card + Y.card ≤ s₀) (hYe : Y.card ≤ e)
    (hsize : 2 * c * s₀ + c * (w₀ + (6 * c + 1) * s₀ + 2) ≤ c * k)
    (hs : w₀ + (6 * c + 1) * s₀ ≤ s) (hρ' : 2 * (2 * c * 2) ≤ c * k + 1)
    (hNI : ∀ (X : Finset (Fin n)) (σ : LitSubst n),
      NearInert T (2 * c * 3) X σ ↔ InertOutside T X σ)
    (hLS : LocallySparse T 2)
    (hLB : ∀ J : Finset ι, J.Nonempty → J.card < 2 * c * 2 → 3 ≤ (bdry T J).card)
    (hB1 : ∀ σ' : LitSubst n, (∀ x, ∃ q, σ' x = .inr q) → Inert T σ' → MovesAtMost t σ')
    (hD : DefectFreeEx T (2 * c * 2) s e k₀ t)
    {σ : LitSubst n} (hfix : ∀ y ∈ Y, FixP y σ)
    (hsrc : k₀ + s ≤ (sources σ univ).card)
    (hnc : ¬ RelRigidOff T Y ρ c k A σ) : MovesAtMost t σ := by
  classical
  have hIO : InertOutside T (nearSet T ρ A c R ∪ Y) σ := by
    refine (hNI _ σ).mp ?_
    by_contra hN
    exact hnc (relRigidOff_of_not_nearInert hR (by omega) hk2 hck hA hkx hRw hfix hN)
  set X := nearSet T ρ A c R ∪ Y with hXdef
  have hXs : X.card ≤ s₀ := (card_union_le _ _).trans hXc
  set Z := ρ.support ∪ X with hZdef
  obtain ⟨hG, hmax⟩ := closureOf_spec T ρ Z c R
  set G := closureOf T ρ Z c R
  have hGc : G.card ≤ 2 * c * X.card := hG.card_le hR le_rfl
  have hGs : G.card ≤ 2 * c * s₀ := hGc.trans (Nat.mul_le_mul_left _ hXs)
  have hFc : (Z ∪ G.biUnion (vars T)).card ≤ w₀ + (6 * c + 1) * s₀ := by
    have h1 := card_union_le Z (G.biUnion (vars T))
    have h2 := card_union_le ρ.support X
    have h3 : (G.biUnion (vars T)).card ≤ 3 * G.card := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun u _ => card_vars T u, sum_const, smul_eq_mul, mul_comm]
    nlinarith
  have hBk : w₀ + (6 * c + 1) * s₀ + 2 ≤ k := by
    have : c * (w₀ + (6 * c + 1) * s₀ + 2) ≤ c * k := by omega
    exact Nat.le_of_mul_le_mul_left this hc0
  have hGck : G.card ≤ c * k := by
    have : c * (w₀ + (6 * c + 1) * s₀ + 2) ≤ c * k := by omega
    omega
  have hAX : A.support ⊆ X := fun x hx =>
    mem_union_left _ (subset_ball T _ _ (mem_union_left _ (mem_union_right _ hx)))
  have hZ : ρ.support ∪ A.support ⊆ Z := union_subset_union subset_rfl hAX
  obtain ⟨β, hβ, hAβ, hρβ, hβs⟩ := exists_closed_member hA hZ hG hmax hGck (by omega)
    (by omega)
  have hβw : β.width ≤ w₀ + (6 * c + 1) * s₀ := by
    rw [width_eq_card_support, hβs]
    exact hFc
  have hGk : G.card + c * (β.width + 2) ≤ c * k := by
    have : c * (β.width + 2) ≤ c * (w₀ + (6 * c + 1) * s₀ + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hGv : G.biUnion (vars T) ⊆ β.support := hβs ▸ subset_union_right
  have hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G →
      K.Nonempty → K.card ≤ c * (β.width + 2) →
        K.card < 2 * c * (bdry T K \ β.support).card := by
    intro K hKs hKG hKne hKc
    rw [hβs]
    exact closure_max_lt hG hmax hKs hKG hKne (by omega)
  have hXβ : X ⊆ β.support := hβs ▸ (subset_union_right.trans subset_union_left)
  have hmod := inertModVEx_fake_of_not_off hR (by omega) hβ hAβ hρβ hGv hGmax hGk
    (by omega) hXβ hIO hnc
  have hloc : LocConsistent T (2 * (2 * c * 2)) β := locConsistent_of_relMem hβ hρ'
  have hx0 := xShadow_fake_eq_empty σ β
  have hYβ : Y ⊆ β.support := fun y hy => hXβ (mem_union_right _ hy)
  have hEc : ∀ y ∈ Y, ∃ c', fakeSubst σ β.fixed y = .inl c' :=
    fun y hy => fake_const_of_fix (hYβ hy) (hfix y hy)
  have hβc : β.support.card ≤ s := by rw [← width_eq_card_support]; omega
  have hmv : MovesAtMost t (fakeSubst σ β.fixed) := by
    by_cases hσ : ∀ x, ∃ q, fakeSubst σ β.fixed x = .inr q
    · refine hB1 _ hσ ?_
      have hI : InertModV T (2 * c * 2) β (fakeSubst σ β.fixed) := by
        intro Q hQ
        rcases hmod Q hQ with ⟨y, hy, -⟩ | h
        · obtain ⟨c', hc'⟩ := hEc y hy
          obtain ⟨q, hq⟩ := hσ y
          rw [hc'] at hq
          exact absurd hq (by simp)
        · exact h
      exact hI.inert_of_noConst hσ
    · refine hD β.support Y _ hβc hYβ hYe hσ ?_ (hmod.ontoRule hLS hEc)
        (hmod.foldRuleEx hloc hx0 hLB) ?_
      · rw [disjoint_left]
        intro p hp hpβ
        obtain ⟨z, -, hz⟩ := mem_biUnion.mp hp
        have hz' : z ∈ xShadow (fakeSubst σ β.fixed) β.support :=
          mem_xShadow.mpr (not_disjoint_iff.mpr ⟨p, hz, hpβ⟩)
        rw [hx0] at hz'
        exact absurd hz' (notMem_empty _)
      · have h1 := card_le_card (sources_sdiff_subset_fake σ β)
        have h2 := le_card_sdiff β.support (sources σ univ)
        omega
  exact (card_le_card (moved_subset_moved_fake σ β.fixed)).trans hmv

end XorRigidity

end Redundancy

namespace Redundancy

namespace XorSRRelease

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow XorSmallDomain

variable {n : ℕ}

open SRversusPR SafeRestrictions RandomXor Cnf.Critical in
/-- **Released variables, arbitrary substitution witnesses (DSR⁻).** On a system with the facts
of Theorem 1 (`SRBoardProps`, no large retraction) and `DefectFreeEx` with `e` exempt variables:
every derivation of the empty clause, with **any** substitution witnesses, erasing derived lines
freely and system clauses meeting a `⌊n/2³⁰⌋`-kernel-closed set `Y` of at most `e` variables,
makes `s` additions with `2^{⌊n / prBs K⌋} ≤ 2 · blowR 24 |Y| s`. No condition on the
right-hand side beyond the odd dependency inside `SRBoardProps`. -/
theorem xorReleaseSR_lowerBound_of_facts {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T Dd)
    (hRt : NoLargeRetr T (n / 128))
    {e k₀ : ℕ} (he : 64 * e ≤ n / 2 ^ (K + 6))
    (hk₀ : k₀ + n / 2 ^ K + 2 * (n / prWs K) + 4 ≤ 3 * (n / tkA))
    (hDF : DefectFreeEx T 28 (n / 2 ^ K) e k₀ (n / tkA))
    (Y : Finset (Fin n)) (hY : XorKernel.KernelClosed (vars T) Y (n / tkA)) (hYe : Y.card ≤ e)
    {S₀ : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S₀ ok (board T) G L D)
    (hD : ∀ Q ∈ D, ∃ x ∈ Y, x ∈ Q.support) (href : Pattern.empty n ∈ G) :
    2 ^ (n / prBs K) ≤ 2 * blowR 24 Y.card L.length := by
  classical
  obtain ⟨-, hK', -, -, hdeg, hG, hLS, hm, hLB, -, hUl, hX9, hA⟩ := hP
  obtain ⟨K', L', D', hK'', hlen, hemp, hD'⟩ := release_many (r := 24) Y.toList
    (nodup_toList Y) (fun q _ => card_readers_system_le T hdeg q) hL href
  rw [length_toList] at hlen
  set F' := board T \ StarFree.starOf T Y with hF'
  obtain ⟨hp1, hp2, hp3⟩ := prParams_small K hm hn
  obtain ⟨N, ρ, hN, hexp, hsupp, hspread⟩ := smallSafeRestrictions T hdeg hG hLS
    (theta_four_le (by unfold prTs; omega)) hp1 hp2 hp3
  set t := n / tkA with htdef
  set R := 2 * (7 * (3 * t + 8)) with hRdef
  set w := n / prWs K with hw
  set b := n / prBs K with hb'
  obtain ⟨hb1, hb2, hb3⟩ := divK_bounds n hK
  have hspread' : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N := by
    intro A hA
    have h := hspread A hA
    rw [pow_succ] at h
    generalize 2 ^ b = P at h ⊢
    have e : P * 2 * (univ.filter fun i => Compat (ρ i) A).card =
        2 * (P * (univ.filter fun i => Compat (ρ i) A).card) := by ring
    omega
  have hk : 2 * (7 * (3 * t + 8)) ≤ R := le_rfl
  have hck : 1 ≤ 7 * (3 * t + 8) := by omega
  set H : Fin N → ConsistencyFamily (board T) (3 * t + 8) := fun i =>
    relFamily T (ρ i) (hexp i) hk hck with hH
  set fam : Fin N → ConsistencyFamily F' (3 * t + 8) := fun i =>
    weaken (H i) (sdiff_subset (t := StarFree.starOf T Y)) with hfam
  have hkeep : ∀ u, Disjoint (vars T u) Y → ∀ B ∈ T.group u, B.toPattern ∈ F' :=
    StarFree.keep_of_disjoint T Y
  have hnear : ∀ i (A : Pattern n), A.width ≤ w →
      (nearSet T (ρ i) A 7 R).card ≤ n / 2 ^ (K + 6) := by
    intro i A hA
    refine (card_nearSet_le13 (hexp i) hdeg).trans (le_trans ?_ (nearSet_smallK n K))
    refine Nat.mul_le_mul_left _ ?_
    have := hsupp i
    have : 43 * A.width ≤ 43 * (n / prWs K) := Nat.mul_le_mul_left _ hA
    omega
  have hG41 : ∀ E : Finset (Fin m), E.Nonempty → E.card ≤ 41 →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card := fun E hE hc => hG E hE (by omega)
  have hNI : ∀ (X : Finset (Fin n)) (σ : LitSubst n),
      NearInert T (2 * 7 * 3) X σ ↔ InertOutside T X σ :=
    nearInert_iff_inertOutside hLS hLB hG41 hX9 (by norm_num)
  have hB1 : ∀ σ' : LitSubst n, (∀ x, ∃ q, σ' x = .inr q) → Inert T σ' → MovesAtMost t σ' :=
    fun σ' hσ hI => caseB1_of_noLargeRetr (hLS.mono (by norm_num)) hK' hUl hA hRt t σ' hσ hI
  have hwt : w ≤ t := by omega
  have hrig : ∀ (A : Pattern n) (σ : LitSubst n), (∀ q ∈ Y.toList, FixP q σ) → A.width ≤ w →
      ¬ (w + (sources σ univ).card + max w 3 + 1 < 3 * t + 8) →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N := by
    intro A σ hS hAw hnf
    have hfix : ∀ q ∈ Y, FixP q σ := fun q hq => hS q (mem_toList.mpr hq)
    have hmx : max w 3 ≤ w + 3 := max_le (by omega) (by omega)
    have hzero : (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ ⟨hmem, hnr⟩ => hnr ?_
      by_cases hmv : (moved σ).card ≤ t
      · exact rigidAt_moves_release (fam i) hmem (r := t) (by omega) hmv hY hfix hkeep
      · exfalso
        have hni := hnear i A hAw
        refine hmv (moves_of_not_relRigidOff (c := 7) (k := 3 * t + 8) (R := R)
          (s₀ := n / 2 ^ (K + 6) + e) (w₀ := w) (s := n / 2 ^ K) (e := e) (k₀ := k₀) (t := t)
          (Y := Y) (by norm_num) (hexp i) hk hck (hsupp i) hmem (by omega) (by omega)
          (by omega) hYe (by omega) (by omega) (by omega) hNI (hLS.mono (by norm_num))
          (fun J hJ hJc => hLB J hJ (by omega)) hB1 hDF hfix (by omega) (fun h => hnr h))
    rw [hzero, card_empty, mul_zero]
    exact Nat.zero_le _
  have hfl := budget_lowerBound_few_c (F := board T) (F' := F') (q := 3) (k := 3 * t + 8)
    (w := w) (b := b) (ρ := ρ) (fam := fam) (by norm_num) (board_width_le T) sdiff_subset hN
    (fun i => adaptedTo_weaken (adaptedTo_relFamily T (ρ i) (hexp i) hk hck) sdiff_subset)
    (fun i Q hQ _ => (H i).avoids Q hQ) hspread' (by
      rcases le_total w 3 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega) hrig hK'' (fun Q hQ hQF' => ?_) hemp
  · calc 2 ^ b ≤ 2 * L'.length := hfl
      _ ≤ 2 * blowR 24 Y.card L.length := Nat.mul_le_mul_left _ hlen
  · have hQb : Q ∈ board T := hK''.erased_subset hQ
    refine (mem_sdiff.mp hQF').2 (mem_filter.mpr ⟨hQb, ?_⟩)
    rcases hD' Q hQ with h | ⟨q, hq, h⟩
    · exact hD Q h
    · obtain ⟨-, a, ha⟩ := mem_readers.mp h
      exact ⟨q, mem_toList.mp hq, Cnf.mem_support_of_fixed ha⟩

end XorSRRelease

end Redundancy

namespace Redundancy

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR XorNarrow XorSRRelease

open Finset Filter

variable {n : ℕ}

/-- Every SR step is a checked step (any witness). -/
theorem srStep_check {Γ : CNF n} {A : Pattern n} (h : Step .SR Γ (clauseOf A)) :
    ∃ σ, True ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | ⟨τ, hsr⟩
  · exact ⟨LitSubst.id n, trivial, srCheck_id_of_rup h⟩
  · exact ⟨toLit τ, trivial, sr_bridge (srLiteral_sr hsr)⟩

/-- **DSR⁻, deleted input clauses meeting `X`, any substitution witnesses.** -/
theorem bussThapen_xorReleaseSR_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T Dd)
    (hRt : NoLargeRetr T (n / 128))
    {e k₀ : ℕ} (he : 64 * e ≤ n / 2 ^ (K + 6))
    (hk₀ : k₀ + n / 2 ^ K + 2 * (n / prWs K) + 4 ≤ 3 * (n / tkA))
    (hDF : DefectFreeEx T 28 (n / 2 ^ K) e k₀ (n / tkA))
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card)
    (E : List (DStep n))
    (hE : DRefutationOf (Step .SR) (cnfOf (board T)) (cnfOf (board T)) E)
    (X : Finset (Fin n)) (hXc : 3 * X.card ≤ e)
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ X, x ∈ cvars C) :
    2 ^ (n / prBs K) ≤ 2 * blowR 24 (3 * X.card) (addCount E) := by
  classical
  have hP' := hP
  obtain ⟨-, -, -, -, hdeg, hG, -⟩ := hP'
  obtain ⟨hb1, hb2, hb3⟩ := divK_bounds n hK
  obtain ⟨Y, hXY, hY, hYc⟩ := XorKernel.exists_small_kernelClosure (vars T)
    (R := 2 * (7 * (3 * (n / tkA) + 8))) (fun u => (card_vars T u).le) hlo hdeg hG X
    (n / tkA) (by omega)
  have hstart : DelBud (fun _ _ => True) AnyOk (board T) (pats (cnfOf (board T))) [] ∅ := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_track
    (fun _ _ h => srStep_check h) E _ [] ∅ hstart hE
  have h3' : L'.length ≤ addCount E := by simpa using h3
  have hD : ∀ Q ∈ D', ∃ x ∈ Y, x ∈ Q.support := by
    intro Q hQ
    have hQ' : Q ∈ inputDeleted (board T) E := by simpa using h4 hQ
    unfold inputDeleted at hQ'
    obtain ⟨hQb, hdel⟩ := mem_filter.mp hQ'
    have hC : clauseOf Q ∈ delInput (cnfOf (board T)) E := by
      unfold delInput
      exact mem_filter.mpr ⟨mem_image.mpr ⟨Q, hQb, rfl⟩, hdel⟩
    obtain ⟨x, hx, hxC⟩ := hX _ hC
    rw [cvars_clauseOf_support] at hxC
    exact ⟨x, hXY hx, hxC⟩
  have hfl := xorReleaseSR_lowerBound_of_facts K hK hn hP hRt he hk₀ hDF Y hY (by omega) h1 hD h2
  calc 2 ^ (n / prBs K) ≤ 2 * blowR 24 Y.card (addCount E) :=
        hfl.trans (Nat.mul_le_mul_left _ (blowR_mono_right 24 _ h3'))
    _ ≤ 2 * blowR 24 (3 * X.card) (addCount E) :=
        Nat.mul_le_mul_left _ (blowR_mono_left 24 _ hYc)

/-- **DSR⁻, at most `d` deleted input clauses, any substitution witnesses.** -/
theorem bussThapen_xorDelSR_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)}
    {Dd : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T Dd)
    (hRt : NoLargeRetr T (n / 128))
    {e k₀ : ℕ} (he : 64 * e ≤ n / 2 ^ (K + 6))
    (hk₀ : k₀ + n / 2 ^ K + 2 * (n / prWs K) + 4 ≤ 3 * (n / tkA))
    (hDF : DefectFreeEx T 28 (n / 2 ^ K) e k₀ (n / tkA))
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card)
    (E : List (DStep n))
    (hE : DRefutationOf (Step .SR) (cnfOf (board T)) (cnfOf (board T)) E)
    {d : ℕ} (hd : (delInput (cnfOf (board T)) E).card ≤ d) (hde : 3 * d ≤ e) :
    2 ^ (n / prBs K) ≤ 2 * blowR 24 (3 * d) (addCount E) := by
  classical
  have hne : ∀ C ∈ delInput (cnfOf (board T)) E, (cvars C).Nonempty := by
    intro C hC
    unfold delInput at hC
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    rw [cvars_clauseOf_support]
    obtain ⟨u, B, -, rfl⟩ := mem_board.mp hQ
    exact ⟨B.i, by rw [Blocker.toPattern_support]; simp⟩
  set X := (delInput (cnfOf (board T)) E).attach.image fun C => (hne C.1 C.2).choose with hXd
  have hXc : X.card ≤ d := card_image_le.trans (card_attach.le.trans hd)
  have h := bussThapen_xorReleaseSR_lowerBound K hK hn hP hRt he hk₀ hDF hlo E hE X
    (by omega) fun C hC =>
      ⟨(hne C hC).choose, mem_image.mpr ⟨⟨C, hC⟩, mem_attach _ _, rfl⟩, (hne C hC).choose_spec⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ (Nat.mul_le_mul_left _ hXc)))

/-! ### Arithmetic of the parameters on the layered model -/

theorem two_pow_mul_div_shift (n K j : ℕ) : 2 ^ j * (n / 2 ^ (K + j)) ≤ n / 2 ^ K := by
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem lpK_ge : 200 ≤ lpK := by unfold lpK; omega

theorem div_prBs_le (n : ℕ) : n / prBs lpK ≤ n / 2 ^ (lpK + 14) := by
  refine Nat.div_le_div_left ?_ (by positivity)
  unfold prBs
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem div_lpK_le (M : ℕ) : tkA * M * 3 / 2 ^ lpK ≤ M := by
  refine Nat.div_le_of_le_mul ?_
  have h : 2 ^ 32 ≤ 2 ^ lpK := Nat.pow_le_pow_right (by norm_num) (by have := lpK_ge; omega)
  have e : tkA * M * 3 = M * (2 ^ 30 * 3) := by unfold tkA; ring
  rw [e, mul_comm (2 ^ lpK)]
  exact Nat.mul_le_mul_left _ (le_trans (by norm_num) h)

theorem div_prWs_le (M : ℕ) : tkA * M * 3 / prWs lpK ≤ M := by
  refine le_trans (Nat.div_le_div_left ?_ (by positivity)) (div_lpK_le M)
  unfold prWs
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem exempt_small (M : ℕ) : 12000000 * (tkA * M * 3 / 2 ^ (lpK + 6 + 6)) ≤ M := by
  set x := tkA * M * 3 / 2 ^ (lpK + 6 + 6) with hx
  have h1 : x * 2 ^ (lpK + 6 + 6) ≤ tkA * M * 3 := Nat.div_mul_le_self _ _
  have h2 : 2 ^ 60 ≤ 2 ^ (lpK + 6 + 6) :=
    Nat.pow_le_pow_right (by norm_num) (by have := lpK_ge; omega)
  have h3 : x * 2 ^ 60 ≤ tkA * M * 3 := (Nat.mul_le_mul_left _ h2).trans h1
  unfold tkA at h3
  norm_num at h3
  omega

/-! ### The sample level -/

/-- **DSR⁻ with released variables for every unsatisfiable right-hand side**, at the exponent
`⌊n / prBs lpK⌋` of Theorem 1 and for `t ≤ n / prBs lpK` released variables. -/
def XorSRSampleAll (M : ℕ) (ω : XorSample (tkA * M)) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω), (layeredXor ω rhs e).Unsat →
    ∀ E : List (DStep (tkA * M * 3)),
      DRefutationOf (Step .SR) (layeredXor ω rhs e).cnf (layeredXor ω rhs e).cnf E →
      (∀ X : Finset (Fin (tkA * M * 3)), X.card ≤ tkA * M * 3 / prBs lpK →
        (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ X, x ∈ cvars C) →
          2 ^ (tkA * M * 3 / prBs lpK) ≤ 2 * blowR 24 (3 * X.card) (addCount E)) ∧
      ∀ d : ℕ, (delInput (layeredXor ω rhs e).cnf E).card ≤ d → d ≤ tkA * M * 3 / prBs lpK →
          2 ^ (tkA * M * 3 / prBs lpK) ≤ 2 * blowR 24 (3 * d) (addCount E)

theorem xorSRSampleAll_of_good {L M : ℕ} {ω : Sample (tkA * M)} (hg : GoodSampleL L M ω)
    (hker : ω ∉ kerExBad M) (hlight : ω ∉ lightBad (tkA * M) retrG (M / 800))
    (hlp : ω ∉ LightPartialBad (tkA * M) lpG (M / 250))
    (hML : 2000000 * L ≤ M) (hMp : prBs lpK ≤ M) : XorSRSampleAll M ω := by
  classical
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  intro rhs m e hu E hE
  rw [layeredXor_eq] at hE hu ⊢
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hu
  have hP := hg.systemProps (fun u => !rhs u) e hD
  obtain ⟨hM1, -, -, -, -, hx9, hexp, hdel, htk, hcut, -, -⟩ := hg
  have hKx := kerExPropsL hx9 hdel (by omega) hker (fun u => !rhs u) e
  have hRt : NoLargeRetr (reindex (keptBoard ω fun u => !rhs u) e) (tkA * M * 3 / 128) :=
    noLargeRetr_reindex e (kept_noLargeRetr (fun _ hidem he =>
      card_movedSet_le_of_eventsL hM1 (by omega) hx9 hexp hdel htk hcut hlight hidem he) _)
  have hex := exempt_small M
  have hDF := defectFreeEx_of_not_lightPartialBadL (e := tkA * M * 3 / 2 ^ (lpK + 6 + 6))
    (keptLike_reindex ω (fun u => !rhs u) e) hP hKx (by omega) hdel hcut hlp (K := lpK) le_rfl
  have he : 64 * (tkA * M * 3 / 2 ^ (lpK + 6 + 6)) ≤ tkA * M * 3 / 2 ^ (lpK + 6) :=
    two_pow_mul_div_shift (tkA * M * 3) (lpK + 6) 6
  have hX4 : 4 * (tkA * M * 3 / 2 ^ (lpK + 6 + 6 + 2)) ≤ tkA * M * 3 / 2 ^ (lpK + 6 + 6) :=
    two_pow_mul_div_shift (tkA * M * 3) (lpK + 6 + 6) 2
  have hpr : tkA * M * 3 / prBs lpK ≤ tkA * M * 3 / 2 ^ (lpK + 6 + 6 + 2) :=
    div_prBs_le (tkA * M * 3)
  have hk₀ : 4 * M + tkA * M * 3 / 2 ^ lpK + 2 * (tkA * M * 3 / prWs lpK) + 4 ≤
      3 * (tkA * M * 3 / tkA) := by
    rw [n_div_tkA]
    have := div_lpK_le M
    have := div_prWs_le M
    have h4 : 4 ≤ prBs lpK := by
      unfold prBs
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (42 * prTs lpK + 4 + (lpK + 167)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [← cnfOf_board] at hE ⊢
  refine ⟨fun X hXc hX => ?_, fun d hd hdn => ?_⟩
  · exact bussThapen_xorReleaseSR_lowerBound lpK (by have := lpK_ge; omega) (hMp.trans hMn) hP
      hRt he hk₀ hDF hKx.1 E hE X (by omega) hX
  · exact bussThapen_xorDelSR_lowerBound lpK (by have := lpK_ge; omega) (hMp.trans hMn) hP
      hRt he hk₀ hDF hKx.1 E hE hd (by omega)

open Classical in
/-- **With high probability** the layered sample has `XorSRSampleAll`. -/
theorem xorSRAll_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) => XorSRSampleAll M ω).card : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈(8 * 108 ^ 4 : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  have hLε : (8 * 108 ^ 4 : ℝ) / ε ≤ L := by rw [hL]; exact Nat.le_ceil _
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdel : 4 * 108 ^ 4 / ((L : ℝ) + 1) ≤ ε / 2 := by
    have h1 : (8 * 108 ^ 4 : ℝ) ≤ L * ε := (div_le_iff₀ hε).mp hLε
    rw [div_le_iff₀ hL1]
    nlinarith
  filter_upwards [eventually_card_whpBad L (ε := ε / 16) (by positivity),
    eventually_ge_atTop (2000000 * L)] with M hM hMs
  obtain ⟨⟨hM1, hMd, hMp⟩, hc⟩ := hM
  set P : Sample (tkA * M) → Prop := fun ω => XorSRSampleAll M ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    obtain ⟨hg, hker, hlight, hlp⟩ := goodSampleL_of_not_mem_whpBad hM1 hMd hcon
    exact (mem_filter.mp hω).2 (xorSRSampleAll_of_good hg hker hlight hlp hMs hMp)
  have h1 : ((univ.filter fun ω : Sample (tkA * M) => ¬ P ω).card : ℝ) ≤
      ((whpBad L M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Sample (tkA * M)))) P
  rw [Finset.card_univ, card_sample] at htot
  have htot' : ((univ.filter fun ω : Sample (tkA * M) => P ω).card : ℝ) +
      ((univ.filter fun ω : Sample (tkA * M) => ¬ P ω).card : ℝ) =
      (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
    exact_mod_cast htot
  have hF : (0 : ℝ) ≤ (((tkA * M) * 3).factorial : ℝ) ^ 6 := by positivity
  have h2 : (4 * 108 ^ 4 / ((L : ℝ) + 1) + 8 * (ε / 16)) *
      (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith) hF
  linarith

end Systems

end Redundancy
