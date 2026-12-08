import Redundancy.Deletion.BoundedErasureMany
import Redundancy.Cnf.Range
import Redundancy.Deletion.KeepInput

/-!
# The structure theorem with a free deficit constant

The SR⁻ lower bounds with deletion of derived lines and with boundedly many deleted input clauses,
from the structure of a near-regular 3-CNF (`inputSubsumed_lowerBound_of_structure`,
`boundedInputDeletion_lowerBound_of_structure`). Serves Theorems 2 and 3.
-/

/-! ## A free local deficit constant

In the local deficit constant `γ` has to satisfy `γ ≤ gammaClose P`, because the
number of shells of the constants is `shellJs P = 128 · gammaClose P + 8` and the candidate
inequality was stated with `128 γ + 8` shells. The candidate inequality holds with any number
`J ≥ 1` of shells such that

  `(J + 8) μn + 16 ≤ 16 γ J`     (`cand_ofJ`),

so a larger `γ` (a stronger local deficit) is admissible with the constants unchanged: only
`(shellJs P + 8) μn + 16 ≤ 16 γ · shellJs P` is needed. For `γ = gammaClose P` this is `gap_arith`
(`gapJ_of_gap`).

* `cand_ofJ`, `NearRegularStructure.closedWitnessUJ`, `closedWitness_avoidJ`.
* **`inputSubsumed_lowerBound_of_structure`**: unsatisfiable and `KeepLowerBound F (restrBK P N K)`.
* **`boundedInputDeletion_lowerBound_of_structure`**, `lateErasure_many_of_structure3J`: late
  erasure of
  `dd` clauses of the formula for every `F` with `NearRegularStructure P h N γ μn`, `h ≥ 7`. The
  per-literal count `h` enters twice: the Duplicator and the local lemma need `h ≥ 7`, and
  Hall's condition (`dblHitLocal_of_sparse`) needs every literal in at least `2 dd + 5`
  clauses, **`2 dd + 5 ≤ h`**. At deficit one (`h = P − 1`) this is the `2 dd + 6 ≤ P` ;
  at deficit two (`h = P − 2`) it is `2 dd + 7 ≤ P`; for an exactly regular formula (`h = P`)
  it is `2 dd + 5 ≤ P`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-- The gap with `J` shells implies the plain gap. -/
theorem lt_of_gapJ {γ μn J : ℕ} (h : (J + 8) * μn + 16 ≤ 16 * γ * J) :
    μn < 16 * γ := by
  by_contra hc
  push Not at hc
  have h1 : 16 * γ * J ≤ μn * J := Nat.mul_le_mul_right _ hc
  nlinarith

/-- **The candidate inequality with a free number of shells `J`** (`cand_of3` with
`128 γ + 8` replaced by any `J ≥ 1` such that `(J + 8) μn + 16 ≤ 16 γ J`). -/
theorem cand_ofJ {F : Finset (Pattern (N * 3))} {δ : Fin (N * 3) → ℕ} {h : ℕ} (hh : 5 ≤ h)
    (H : NRHyp F (sparseR (2 * P) (N * 3)) (2 * P) (h + 1) δ) (hδ : ∀ x, δ x ≤ 1)
    (hν : ∀ x, (nbhd F x).card ≤ restrM P)
    {γ μn : ℕ} (h1 : LocalDeficit F γ 1 (deficitRadius P N)) (h2 : MapBound F μn 2 (deficitRadius
      P N))
    {J : ℕ} (hJ : 0 < J)
    (hgap : (J + 8) * μn + 16 ≤ 16 * γ * J) (σ : LitSubst (N * 3)) {B₀ : Finset (Fin (N * 3))}
    {s₀ : Finset (Fin (N * 3) × Bool)} (hs₀ : B₀ ⊆ litVars s₀) {k' : ℕ}
    (hsat : ∀ E : Finset (Fin (N * 3)), E.card ≤ k' → BSat F E s₀)
    (hz : restrM P ^ J * B₀.card ≤ k') :
    (nrMovedSet σ).card ≤ J * (candSet F σ B₀ s₀).card +
      J * (2 * P * (restrM P ^ J * B₀.card)) := by
  have hX1 : 1 ≤ restrM P ^ J := Nat.one_le_pow _ _ (by unfold restrM; omega)
  by_cases hsm : 2 * P * (nrMovedSet σ).card ≤ sparseR (2 * P) (N * 3)
  · have hs := cand_small H hδ σ hsm hs₀
    have a1 : (nrMovedSet σ).card ≤ (h + 1 - 5) * (nrMovedSet σ).card :=
      Nat.le_mul_of_pos_left _ (by omega)
    have a2 : (candSet F σ B₀ s₀).card ≤
        J * (candSet F σ B₀ s₀).card := Nat.le_mul_of_pos_left _ (by omega)
    have a3 : 2 * P * B₀.card ≤ J * (2 * P * (restrM P ^ J * B₀.card)) :=
      calc 2 * P * B₀.card ≤ 2 * P * (restrM P ^ J * B₀.card) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hX1)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hT : deficitRadius P N ≤ (nrMovedSet σ).card := by
      unfold deficitRadius
      exact (Nat.div_lt_of_lt_mul (not_le.mp hsm)).le
    have cl := cand_large (H.supp3) (H.deg) (hν) h1 σ hT hs₀
      (J := J) (by omega)
      (hsat _ ((card_zone_le (hν) _ _).trans hz))
    have mb := h2 σ hT
    have hc := hgap
    have hc' := Nat.mul_le_mul_right (nrMovedSet σ).card hc
    have mb' := Nat.mul_le_mul_left (J + 8) mb
    have e1 : J * (8 * γ * (nrMovedSet σ).card) * 2 =
        16 * γ * J * (nrMovedSet σ).card := by ring
    have e2' : ((J + 8) * μn + 16) * (nrMovedSet σ).card =
        (J + 8) * (μn * (nrMovedSet σ).card) + 16 * (nrMovedSet σ).card := by ring
    have e3 : (J + 8) * (2 * (mapCl F σ).card) =
        2 * ((J + 8) * (mapCl F σ).card) := by ring
    have e4 : 2 * P * (J * (restrM P ^ J * B₀.card)) =
        J * (2 * P * (restrM P ^ J * B₀.card)) := by ring
    rw [one_mul] at cl
    rw [e2'] at hc'
    rw [e3] at mb'
    rw [e4] at cl
    generalize J * (8 * γ * (nrMovedSet σ).card) = lhs at cl e1
    generalize 16 * γ * J * (nrMovedSet σ).card = l2 at e1 hc'
    generalize (J + 8) * (μn * (nrMovedSet σ).card) = r at hc' mb'
    generalize (J + 8) * (mapCl F σ).card = q at cl mb'
    generalize J * (candSet F σ B₀ s₀).card = a at cl ⊢
    generalize J * (2 * P * (restrM P ^ J * B₀.card)) = z at cl ⊢
    omega

/-- **The union-closed witness with a free local deficit constant**: `γ` is tied to the number of
shells
`shellJs P` only through `(shellJs P + 8) μn + 16 ≤ 16 γ · shellJs P`. -/
theorem NearRegularStructure.closedWitnessUJ {h γ μn : ℕ} {F : Finset (Pattern (N * 3))}
    (S : NearRegularStructure P h N γ μn F) {K : ℕ} (hP : 8 ≤ P) (hh : 7 ≤ h)
    (hK : shellK P ≤ K)
    (hgap : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P) (hw1 : 1 ≤ restrWdK P N K)
    {ρ A : Pattern (N * 3)} {σ : LitSubst (N * 3)}
    (hpeel : PeelRel F ρ (bcDupR P N) (2 * bcDupC P)) (hρ : ρ.support.card ≤ restrWdK P N K + 1)
    (hAw : A.width ≤ restrWdK P N K) (hg : mgG3 P h N ≤ (excSet F σ).card)
    (hmem : ∀ E : Finset (Fin (N * 3)), E.card ≤ 2 * bcDupC P * restrK P N →
      BSat F E (A.fixed ∪ ρ.fixed)) :
    ClosedWitnessU F ρ (2 * bcDupC P * restrK P N) A σ := by
  have hMD : mgG3 P h N ≤ 2 * P * (nrMovedSet σ).card :=
    hg.trans (card_excSet_le_deg S.deg σ)
  obtain ⟨n1, n2, n3, n4⟩ := l3_numerics3 hP (by omega) hK hw1 hMD
  have hc1 : 1 ≤ bcDupC P := by unfold bcDupC; exact Nat.mul_pos (by omega) (by omega)
  have hne : ∀ Q ∈ F, Q.support.Nonempty := fun Q hQ => by
    rw [← card_pos, S.supp3 Q hQ]; norm_num
  have hck : 1 ≤ 2 * bcDupC P * restrK P N :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hc1) (by omega)
  have hX1 : 1 ≤ shellX P := (shellX_ge P (by omega)).trans' (by norm_num)
  have hZ1 := shellZc_pos P
  have hJ1 := shellJs_pos P
  have hRR : 2 * P * (4 * (bcDupC P * restrK P N)) ≤ Critical.Sparse.bcDupRexp P N := by
    have ha := restrK_hck2 P N
    have hb : 2 * P * bcDupR P N ≤ Critical.Sparse.bcDupRexp P N := by
      unfold bcDupR; exact Nat.mul_div_le _ _
    have hc : 2 * P * (4 * (bcDupC P * restrK P N)) = 2 * P * (2 * (2 * bcDupC P * restrK P N)) :=
        by
      ring
    rw [hc]
    exact (Nat.mul_le_mul_left _ ha).trans hb
  exact closedWitnessU_of_cand (D := 2 * P) (d := 4 * P + 1) (R := Critical.Sparse.bcDupRexp P N)
    (ν := restrM P) (Rp := bcDupR P N) (k := restrK P N) (w := restrWdK P N K) (Js := shellJs P)
    (L := shellL P) (θ₁ := shellTh P) (s := shellS P)
    (S.twoMeet) hne (S.supp3) (S.deg) (S.lit5 (by omega)) S.expD
    (by omega) (S.nbhd_le) (by omega) hpeel (restrK_hck2 P N) hck hAw hρ hmem hJ1
    (by unfold shellTh; exact Nat.mul_pos (by omega) (by unfold restrCw bcDupC; positivity))
    (S.blockSat3 hh) le_rfl
    (by
      show 4 * bcDupC P ≤ 2 * bcDupC P * restrK P N
      calc 4 * bcDupC P = 2 * bcDupC P * 2 := by ring
        _ ≤ 2 * bcDupC P * restrK P N := Nat.mul_le_mul_left _ (by omega))
    hRR
    (fun B₀ s₀ hs₀ hsat hz =>
      cand_ofJ (by omega) S.nrHyp (fun _ => le_rfl) S.nbhd_le S.h1 S.h2 hJ1 hgap σ hs₀ hsat hz)
    (by
      show 16 * shellJs P * (2 * P) * shellX P ≤ shellL P
      unfold shellL
      calc 16 * shellJs P * (2 * P) * shellX P = 16 * shellJs P * (2 * P) * 1 * shellX P := by ring
        _ ≤ 64 * shellJs P * (2 * P) * shellZc P * shellX P :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hZ1))
    (by
      show 64 * shellJs P * (2 * P) * shellZc P ≤ shellL P
      unfold shellL
      exact Nat.le_mul_of_pos_right _ hX1)
    (shellX_ge P (by omega)) n1 n2 n3

/-! ### The lower bound with deletion of derived lines -/

open Classical in
/-- **The SR⁻ lower bound with deletion of derived lines, with a free local deficit constant.** For
`P ≥ 8`,
`h ≥ 7`, `K ≥ shellK P`, `(shellJs P + 8) μn + 16 ≤ 16 γ · shellJs P` and `N` large, a 3-CNF with
`NearRegularStructure P h N γ μn` is unsatisfiable and has `KeepLowerBound F (restrBK P N K)`. -/
theorem inputSubsumed_lowerBound_of_structure {h γ μn K : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : K * (4 * 2 ^ restrAK P K) + 4 * (6 * P + 15) ≤ restrWd P N)
    (S : NearRegularStructure P h N γ μn F) : ¬ SatF F ∅ ∧ KeepLowerBound F (restrBK P N K) := by
  have hgap : μn < 16 * γ := lt_of_gapJ hgapJ
  have hK1 : 1 ≤ K := by
    have := shellX_ge P (by omega)
    have : shellX P ≤ shellK P := Nat.le_add_left _ _
    omega
  have hk : 4 * (6 * P + 15) ≤ restrK P N := by unfold restrWd at hN; omega
  have hw' : 4 * 2 ^ restrAK P K ≤ restrWdK P N K := by
    unfold restrWdK
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 4 * 2 ^ restrAK P K * K = K * (4 * 2 ^ restrAK P K) := by ring
      _ ≤ restrWd P N := by omega
  have hw1 : 1 ≤ restrWdK P N K :=
    le_trans (Nat.mul_pos (by norm_num) (by positivity)) hw'
  obtain ⟨hk2, M, ρ, hM, hpeel, hsupp, hspread⟩ :=
    S.exists_crit2Families_suppK (by omega) (by omega) hK1 hk hw'
  have hne : ∀ Q ∈ F, Q.support.Nonempty := fun Q hQ => by
    rw [← card_pos, S.supp3 Q hQ]; norm_num
  have hc0 : 0 < bcDupC P := by unfold bcDupC; positivity
  have hk1 : 1 ≤ restrK P N := by omega
  have hck : 1 ≤ 2 * bcDupC P * restrK P N := Nat.mul_pos (Nat.mul_pos (by norm_num) hc0) hk1
  have h3 : 3 ≤ max (restrWdK P N K) 3 := le_max_right _ _
  have hwk : restrWdK P N K ≤ restrK P N := by omega
  have hroom : restrWdK P N K + mgT P N * (restrM P + 1) ≤ restrK P N := by
    have := mgT_room P N
    have := restrWdK_le P N K
    omega
  have hT : deficitRadius P N ≤ sparseR (2 * P) (N * 3) / (2 * P) + 1 := by
    unfold deficitRadius; omega
  have hg1 : mgG3 P h N ≤ (h + 1 - 4) * (mgT P N + 1) := min_le_left _ _
  have hg2 : 8 * 1 * 2 * mgG3 P h N ≤
      (8 * γ * 2 - 1 * μn) * (sparseR (2 * P) (N * 3) / (2 * P) + 1) := by
    have h1 : 8 * 1 * 2 * mgG3 P h N ≤ sparseR (2 * P) (N * 3) / (2 * P) + 1 :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨S.unsat, fun G L hL href => ?_⟩
  refine srKeep_lowerBound_of_mcrit (t := mgT P N) (by norm_num) S.width_le S.supp3
    (fam := fun i => dupFamily F S.twoMeet hne (ρ i) (hpeel i) (restrK_hck2 P N) hck)
    hM (fun i => adaptedTo_dupFamily F S.twoMeet hne (ρ i) (hpeel i) _ hck) hspread hk2
    (by norm_num) (S.mSparse2 (by omega)) S.nbhd_le
    (fun i => mCritRespecting_dupFamily F S.twoMeet hne (ρ i) (hpeel i) _ hck)
    (two_mgT_le P N) hroom ?_ hL href
  intro A σ hS hAw
  have hexc : mgG3 P h N ≤ (excSet F σ).card :=
    le_excSet_of_moved S.nrHyp (fun _ => le_rfl) (by norm_num) (by norm_num) S.h1 S.h2 hT
      hg1 hg2 hS.2
  rw [filter_false_of_mem fun i _ hi => hi.2 (by
    by_cases hc : SmallCore F (restrK P N - restrWdK P N K) σ
    · exact rigidAt_of_smallCore _ hi.1 hAw hwk hc
    · exact rigid_of_closedWitnessU S.twoMeet hne S.supp3 (hpeel i) (restrK_hck2 P N) hck le_rfl
        (by omega)
        (S.closedWitnessUJ hP hh hK hgapJ hw1 (hpeel i) (hsupp i) hAw hexc hi.1.2))]
  simp

/-! ### Late erasure -/

/-- **The union-closed witness outside `Er`, with a free local deficit constant and a lower bound
`h` on
the literal degrees** (`closedWitness_avoid` ). -/
theorem closedWitness_avoidJ {h γ μn : ℕ} {F : Finset (Pattern (N * 3))}
    (S : NearRegularStructure P h N γ μn F) {K : ℕ} (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgap : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P) (hw1 : 1 ≤ restrWdK P N K)
    {ρ A : Pattern (N * 3)} {σ : LitSubst (N * 3)}
    (hpeel : PeelRel F ρ (bcDupR P N) (2 * bcDupC P)) (hρ : ρ.support.card ≤ restrWdK P N K + 1)
    {Er : Finset (Pattern (N * 3))} {dd : ℕ} (hEr : Er.card ≤ dd)
    (hAw : A.width + dd ≤ restrWdK P N K) (hg : mgG3 P h N ≤ (excSet F σ).card)
    (hmem : ∀ E : Finset (Fin (N * 3)), E.card ≤ 2 * bcDupC P * restrK P N →
      BSat F E (A.fixed ∪ ρ.fixed)) :
    ∃ (B E : Finset (Fin (N * 3))) (v : Vertex (N * 3)) (Q : Pattern (N * 3)),
      ClosedU F (2 * bcDupC P * restrK P N) B E ∧
      (∀ ib ∈ ρ.fixed, v ib.1 = ib.2) ∧ (∀ y ∈ E, Blk F y v) ∧
      (∀ ib ∈ A.fixed, v ib.1 = ib.2) ∧ (Q ∈ F ∧ Q ∉ Er) ∧ Q.Covers (σ.apply v) ∧
      A.support ∪ litVars (σ.pull Q.fixed) ∪ ρ.support ⊆ B := by
  have hMD : mgG3 P h N ≤ 2 * P * (nrMovedSet σ).card :=
    hg.trans (card_excSet_le_deg S.deg σ)
  obtain ⟨n1, n2, n3, n4⟩ := l3_numerics3 hP (by omega) hK hw1 hMD
  have hc1 : 1 ≤ bcDupC P := by unfold bcDupC; exact Nat.mul_pos (by omega) (by omega)
  have hne : ∀ Q ∈ F, Q.support.Nonempty := fun Q hQ => by
    rw [← card_pos, S.supp3 Q hQ]; norm_num
  have hck : 1 ≤ 2 * bcDupC P * restrK P N :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hc1) (by omega)
  have hX1 : 1 ≤ shellX P := (shellX_ge P (by omega)).trans' (by norm_num)
  have hZ1 := shellZc_pos P
  have hJ1 := shellJs_pos P
  have hRR : 2 * P * (4 * (bcDupC P * restrK P N)) ≤ Critical.Sparse.bcDupRexp P N := by
    have ha := restrK_hck2 P N
    have hb : 2 * P * bcDupR P N ≤ Critical.Sparse.bcDupRexp P N := by
      unfold bcDupR; exact Nat.mul_div_le _ _
    have hc : 2 * P * (4 * (bcDupC P * restrK P N)) = 2 * P * (2 * (2 * bcDupC P * restrK P N)) :=
        by
      ring
    rw [hc]
    exact (Nat.mul_le_mul_left _ ha).trans hb
  exact closedWitnessU_avoid (D := 2 * P) (d := 4 * P + 1) (R := Critical.Sparse.bcDupRexp P N)
    (ν := restrM P) (Rp := bcDupR P N) (k := restrK P N) (w := restrWdK P N K) (Js := shellJs P)
    (L := shellL P) (θ₁ := shellTh P) (s := shellS P)
    (S.twoMeet) hne (S.supp3) (S.deg) (S.lit5 (by omega)) S.expD
    (by omega) (S.nbhd_le) (by omega) hpeel (restrK_hck2 P N) hck hEr hAw hρ hmem hJ1
    (by unfold shellTh; exact Nat.mul_pos (by omega) (by unfold restrCw bcDupC; positivity))
    (S.blockSat3 hh) le_rfl
    (by
      show 4 * bcDupC P ≤ 2 * bcDupC P * restrK P N
      calc 4 * bcDupC P = 2 * bcDupC P * 2 := by ring
        _ ≤ 2 * bcDupC P * restrK P N := Nat.mul_le_mul_left _ (by omega))
    hRR
    (fun B₀ s₀ hs₀ hsat hz =>
      cand_ofJ (by omega) S.nrHyp (fun _ => le_rfl) S.nbhd_le S.h1 S.h2 hJ1 hgap σ hs₀ hsat hz)
    (by
      show 16 * shellJs P * (2 * P) * shellX P ≤ shellL P
      unfold shellL
      calc 16 * shellJs P * (2 * P) * shellX P = 16 * shellJs P * (2 * P) * 1 * shellX P := by ring
        _ ≤ 64 * shellJs P * (2 * P) * shellZc P * shellX P :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hZ1))
    (by
      show 64 * shellJs P * (2 * P) * shellZc P ≤ shellL P
      unfold shellL
      exact Nat.le_mul_of_pos_right _ hX1)
    (shellX_ge P (by omega)) n1 n2 n3

open Classical in
/-- **The full SR⁻ lower bound with erasure at any time, with a free local deficit constant and a
lower bound
`h ≥ 7` on the literal degrees.** `F` has `NearRegularStructure P h N γ μn`; `Er` has at most `dd`
clauses; `τ` (at most `T` settings) hits every clause
of `Er` twice and is block-satisfiable on every set of at most `2 · bcDupC P · T` centres. Every
derivation of the empty clause from `F` in SR⁻ with any witness class, erasure of derived lines
and erasure — at any time — of clauses of `Er` only, has `2 ^ restrBK P N (2K) ≤ 2 |L|`. -/
theorem boundedInputDeletion_lowerBound_of_structure {h γ μn K T dd : ℕ} {F : Finset (Pattern (N *
    3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : leZone P T + T + dd + restrM P + 4 ≤ restrWdK P N (2 * K))
    (S : NearRegularStructure P h N γ μn F) {Er : Finset (Pattern (N * 3))} (hEr : Er.card ≤ dd)
    {τ : Pattern (N * 3)} (hτT : τ.width ≤ T) (hdbl : ∀ Q ∈ Er, DblHit τ Q)
    (hloc : ∀ E : Finset (Fin (N * 3)), E.card ≤ 2 * bcDupC P * T → BSat F E τ.fixed)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D) (hD : D ⊆ Er) (href : Pattern.empty (N * 3) ∈ G) :
    2 ^ restrBK P N (2 * K) ≤ 2 * L.length := by
  have hgap : μn < 16 * γ := lt_of_gapJ hgapJ
  have hK1 : 1 ≤ K := by
    have := shellX_ge P (by omega)
    have : shellX P ≤ shellK P := Nat.le_add_left _ _
    omega
  have hk : 4 * (6 * P + 15) ≤ restrK P N := by unfold restrWd at hN; omega
  have h4k : 4 * restrWd P N ≤ restrK P N := by
    unfold restrWd
    have := Nat.div_mul_le_self (restrK P N) 4
    omega
  have hw' : 4 * 2 ^ restrAK P (2 * K) ≤ restrWdK P N (2 * K) := by
    unfold restrWdK
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 4 * 2 ^ restrAK P (2 * K) * (2 * K) = 2 * K * (4 * 2 ^ restrAK P (2 * K)) := by ring
      _ ≤ restrWd P N := by omega
  have h2K := two_bcrWdK_le P N K (by omega)
  have hKle := restrWdK_le P N K
  obtain ⟨-, M, ρ, hM, hpeel, hsupp, hspread⟩ :=
    S.exists_crit2Families_suppK (K := 2 * K) (by omega) (by omega) (by omega) hk hw'
  have hne : ∀ Q ∈ F, Q.support.Nonempty := fun Q hQ => by
    rw [← card_pos, S.supp3 Q hQ]; norm_num
  have hc0 : 0 < bcDupC P := by unfold bcDupC; positivity
  have hk1 : 1 ≤ restrK P N := by omega
  have hck : 1 ≤ 2 * bcDupC P * restrK P N := Nat.mul_pos (Nat.mul_pos (by norm_num) hc0) hk1
  -- the zone of `τ` and the pruned restrictions
  set Z := zone F (2 * (2 * bcDupC P * T) + 3) τ.support with hZ
  have hZc : Z.card ≤ leZone P T := by
    unfold leZone
    refine (card_zone_le S.nbhd_le _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (card_image_le).trans hτT
  set ρ' : Fin M → Pattern (N * 3) := fun i => prune (ρ i) Z with hρ'
  have hpeel' : ∀ i, PeelRel F (ρ' i) (bcDupR P N) (2 * bcDupC P) := fun i =>
    peelRel_prune (hpeel i) (prune_support_subset _ _)
  set H : ∀ i, ConsistencyFamily F (restrK P N) := fun i =>
    dupFamily F S.twoMeet hne (ρ' i) (hpeel' i) (restrK_hck2 P N) hck with hH
  have hτm : ∀ i, (H i).mem τ := fun i =>
    mem_dupFamily_of_far S.twoMeet hne (hpeel' i) (restrK_hck2 P N) hck hτT (by omega) hloc
      fun u hu => prune_support_notMem hu
  have hτw : τ.width ≤ T + restrM P := hτT.trans (Nat.le_add_right _ _)
  set fam : Fin M → ConsistencyFamily (F \ Er) (restrK P N - (T + restrM P)) := fun i =>
    pinCap (H i) Er τ (hτm i) (T + restrM P) hτw with hfam
  set w := restrWdK P N (2 * K) + leZone P T with hw
  have hmT : mgT P N * (restrM P + 1) ≤ restrWd P N := by
    unfold mgT
    exact Nat.div_mul_le_self _ _
  have hT : deficitRadius P N ≤ sparseR (2 * P) (N * 3) / (2 * P) + 1 := by
    unfold deficitRadius; omega
  have hg1 : mgG3 P h N ≤ (h + 1 - 4) * (mgT P N + 1) := min_le_left _ _
  have hg2 : 8 * 1 * 2 * mgG3 P h N ≤
      (8 * γ * 2 - 1 * μn) * (sparseR (2 * P) (N * 3) / (2 * P) + 1) := by
    have h1 : 8 * 1 * 2 * mgG3 P h N ≤ sparseR (2 * P) (N * 3) / (2 * P) + 1 :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h3' : ∀ Q ∈ F \ Er, Q.support.card = 3 := fun Q hQ => S.supp3 Q (mem_sdiff.mp hQ).1
  have hsp' : MSparse (F \ Er) 2 (Critical.Sparse.bcDupRexp P N) := fun C hC hCne hJ =>
    S.mSparse2 (by omega) C (hC.trans sdiff_subset) hCne hJ
  have hν' : ∀ x, (nbhd (F \ Er) x).card ≤ restrM P := fun x =>
    (card_le_card (nbhd_mono sdiff_subset x)).trans (S.nbhd_le x)
  have hcr : ∀ i, MCritRespecting (F \ Er) (fam i) 2 := fun i =>
    mCritRespecting_pinCap (H i)
      (mCritRespecting_dupFamily F S.twoMeet hne (ρ' i) (hpeel' i) _ hck) S.nbhd_le Er (hτm i)
      hτT hdbl (by omega)
  -- pointwise rigidity for `F \ Er`
  have hrigid : ∀ i (A : Pattern (N * 3)) (σ : LitSubst (N * 3)), A.width ≤ w →
      (fam i).mem A → RigidAt (F \ Er) (fam i) A σ := by
    intro i A σ hAw hmem
    by_cases ht : (nrMovedSet σ).card ≤ mgT P N
    · exact rigid_of_twoCritical h3' (by norm_num) hsp' hν' (fam i) (hcr i) hmem ht
        (two_mgT_le P N) (by omega)
    by_cases hc : SmallCore (F \ Er) (restrK P N - (T + restrM P) - w) σ
    · exact rigidAt_of_smallCore (fam i) hmem hAw (by omega) hc
    have hexc : mgG3 P h N ≤ (excSet F σ).card :=
      le_excSet_of_moved S.nrHyp (fun _ => le_rfl) (by norm_num) (by norm_num) S.h1 S.h2 hT
        hg1 hg2 (not_le.mp ht)
    obtain ⟨⟨γ, hγ, hAγ, hτγ⟩, -⟩ := hmem
    set A' := subPat γ (A.fixed ∪ τ.fixed) (union_subset hAγ hτγ) with hA'
    have hA'w : A'.width ≤ A.width + T := by
      have h1 : A'.width ≤ A.fixed.card + τ.fixed.card := card_union_le _ _
      have h2 : τ.fixed.card ≤ T := hτT
      have h3 : A.fixed.card = A.width := rfl
      omega
    obtain ⟨-, hA'sat⟩ : (H i).mem A' := (H i).down hγ (subPat_le _ _ _)
    have hρc : (ρ' i).support.card ≤ restrWdK P N K + 1 :=
      (card_le_card (prune_support_subset _ _)).trans ((hsupp i).trans (by omega))
    obtain ⟨B, E, v, Q, hcl, hvρ, hvE, hvA, ⟨hQF, hQEr⟩, hcov, hsup⟩ :=
      closedWitness_avoidJ S hP hh hK hgapJ (by omega) (hpeel' i) hρc hEr
        (show A'.width + dd ≤ restrWdK P N K by omega) hexc hA'sat
    obtain ⟨hKl, hpull⟩ := LitSubst.holds_pull (σ := σ) (s := Q.fixed) (v := v)
      (fun ib hib => hcov ib hib)
    have hvβ : ∀ ib ∈ A'.fixed ∪ σ.pull Q.fixed, v ib.1 = ib.2 := by
      intro ib hib
      rcases mem_union.mp hib with h | h
      · exact hvA ib h
      · exact hpull ib h
    let β : Pattern (N * 3) := ⟨A'.fixed ∪ σ.pull Q.fixed, fun j h =>
      Bool.noConfusion ((hvβ (j, true) h.1).symm.trans (hvβ (j, false) h.2))⟩
    have hβw : β.width ≤ A.width + T + 3 := by
      have h1 : β.width ≤ A'.fixed.card + (σ.pull Q.fixed).card := card_union_le _ _
      have h2 := card_pull_le σ Q.fixed
      have h3 := (fixed_card_eq (S.supp3 Q hQF)).le
      have h4 : A'.fixed.card = A'.width := rfl
      omega
    have hβ : (H i).mem β := by
      refine mem_dupFamily_of_closedU S.twoMeet hne (hpeel' i) (restrK_hck2 P N) hck hcl le_rfl
        hvρ hvE (by omega) hvβ fun j hj => ?_
      rcases mem_union.mp hj with h | h
      · obtain ⟨c', hc'⟩ := (Pattern.mem_support_iff β j).mp h
        rcases mem_union.mp hc' with h' | h'
        · exact hsup (mem_union_left _ (mem_union_left _ (Critical.mem_support_of_fixed h')))
        · exact hsup (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j, c'), h', rfl⟩)))
      · exact hsup (mem_union_right _ h)
    refine ⟨Q, mem_insert_of_mem (mem_sdiff.mpr ⟨hQF, hQEr⟩), hKl, β,
      ⟨⟨β, hβ, subset_rfl, fun ib hib => mem_union_left _ (mem_union_right _ hib)⟩, by omega⟩,
      union_subset (fun ib hib => mem_union_left _ (mem_union_left _ hib)) subset_union_right⟩
  -- the invariant and the counting
  refine budget_lowerBound_of_avgRigidAt (F := F) (F' := F \ Er) (q := 3)
    (k := restrK P N - (T + restrM P)) (w := w) (ρ := ρ') (fam := fam) (by norm_num) S.width_le
    sdiff_subset hM
    (fun i => adaptedTo_pinCap
      (adaptedTo_dupFamily F S.twoMeet hne (ρ' i) (hpeel' i) _ hck) Er τ (hτm i) _ hτw (by omega))
    (fun i Q hQ _ => pinCap_not_mem (H i) Er τ (hτm i) _ hτw hQ) ?_ ?_ ?_ hL
    (fun Q hQ h => (mem_sdiff.mp h).2 (hD hQ)) href
  · intro A hA
    have hA0 : restrWdK P N (2 * K) < (prune A Z).width := by
      have := width_prune_ge A Z
      omega
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_)) (hspread _ hA0)
    exact mem_filter.mpr ⟨mem_univ _, compat_prune (mem_filter.mp hi).2⟩
  · rcases le_total w 3 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · intro A σ _ hAw
    rw [filter_false_of_mem fun i _ hi => hi.2 (hrigid i A σ hAw hi.1)]
    simp

/-- **The local statement from the structure and local sparsity**: Hall's condition needs
every literal in at least `2 dd + 5` clauses. -/
theorem NearRegularStructure.dblHitLocal {h γ μn dd : ℕ} {F : Finset (Pattern (N * 3))}
    (S : NearRegularStructure P h N γ μn F) (hh : 2 * dd + 5 ≤ h)
    (hsp : ∀ C ⊆ F, C.card ≤ leSp P dd → 2 * C.card ≤ (C.biUnion Pattern.support).card) :
    DblHitLocal F (2 * bcDupC P) dd :=
  dblHitLocal_of_sparse S.twoMeet S.supp3 S.deg S.nbhd_le
    (fun x b => hh.trans (S.bal x b)) hsp

open Classical in
/-- **At most `dd` clauses of the formula erased at any time, from the structure with a free
local deficit constant**, `2 dd + 5 ≤ h`. -/
theorem lateErasure_many_of_structure3J {h γ μn K dd : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hdd : 2 * dd + 5 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : leZone P (2 * dd) + 2 * dd + dd + restrM P + 4 ≤ restrWdK P N (2 * K))
    (S : NearRegularStructure P h N γ μn F)
    (hsp : ∀ C ⊆ F, C.card ≤ leSp P dd → 2 * C.card ≤ (C.biUnion Pattern.support).card)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D) (hD : D.card ≤ dd) (href : Pattern.empty (N * 3) ∈ G) :
    2 ^ restrBK P N (2 * K) ≤ 2 * L.length := by
  obtain ⟨τ, hτ, hdbl, hl⟩ := S.dblHitLocal hdd hsp D hL.erased_subset hD
  exact boundedInputDeletion_lowerBound_of_structure (T := 2 * dd) (dd :=
      dd) hP hh hK hgapJ hN hN2 S hD hτ
    hdbl hl hL subset_rfl href

end Regular

end Redundancy
