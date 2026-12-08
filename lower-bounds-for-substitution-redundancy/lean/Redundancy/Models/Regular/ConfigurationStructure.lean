import Redundancy.Models.Regular.Uniform

/-!
# The structure theorem with balance deficit two

The model-independent SR⁻ lower bound for 3-CNF formulas in which every literal is forbidden by at
least `P − 2` clauses (`sr_lowerBound_of_regularStructure`). Serves Theorem 2.
-/

/-! ## The lower bound at deficit two

In the regular configuration model a clause can hold two copies of one
literal; it is deleted by the cleanup and that literal keeps `P − 2` clauses. This happens
with probability bounded away from zero, so the field `bal` of `UniformStructure` (deficit one)
is not a high-probability event there. `ConfigurationStructure` asks for deficit two.

The proof is the proof of with the near-rigidity hypothesis `NRHyp` run at `h = P − 1`,
`δ = 1` (it is parametric in `h`): `P − 5` replaces `P − 4` in the threshold of exceptional
clauses (`mgG2`), `P − 6` replaces `P − 5` in the candidate inequality, and `P ≥ 9` is needed
for `lit ≥ 7`. `h1`, `h2`, the gap and the exponent `restrBK` are unchanged. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

variable {P N : ℕ}

/-! ### The structure -/

/-- **The structural properties behind the SR⁻ lower bound of **, for a 3-CNF on `3N`
variables. -/
structure ConfigurationStructure (P N μn : ℕ) (F : Finset (Pattern (N * 3))) : Prop where
  unsat : ¬ SatF F ∅
  supp3 : ∀ Q ∈ F, Q.support.card = 3
  deg : ∀ x : Fin (N * 3), (F.filter fun Q => x ∈ Q.support).card ≤ 2 * P
  bal : ∀ (x : Fin (N * 3)) (b : Bool), P ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card + 2
  ls : ∀ E ⊆ F, E.Nonempty → E.card ≤ 4 → 2 * E.card + 1 ≤ (E.biUnion Pattern.support).card
  sparse : ∀ C ⊆ F, C.card ≤ 2 * P * shellS P → 2 * C.card ≤ (C.biUnion Pattern.support).card
  exp53 : ∀ E ⊆ F, E.Nonempty → E.card ≤ sparseR (2 * P) (N * 3) →
    5 * E.card ≤ 3 * (E.biUnion Pattern.support).card
  expD : ∀ C ⊆ F, C.card ≤ bcDupRexp P N →
    (2 * (4 * P + 1) - 1) * C.card ≤ (4 * P + 1) * (C.biUnion Pattern.support).card
  h1 : LocalDeficit F (gammaClose P) 1 (deficitRadius P N)
  h2 : MapBound F μn 2 (deficitRadius P N)

namespace ConfigurationStructure

variable {μn : ℕ} {F : Finset (Pattern (N * 3))}

theorem inter_le_one (S : ConfigurationStructure P N μn F) : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' →
    (Q.support ∩ Q'.support).card ≤ 1 := by
  classical
  intro Q hQ Q' hQ' hne
  have h := S.ls {Q, Q'} (by
    intro R hR
    rcases mem_insert.mp hR with rfl | hR
    · exact hQ
    · rw [mem_singleton.mp hR]; exact hQ') (insert_nonempty _ _)
    (by rw [card_pair hne]; norm_num)
  rw [card_pair hne, biUnion_insert, singleton_biUnion] at h
  have hu3 := card_union_add_card_inter Q.support Q'.support
  rw [S.supp3 Q hQ, S.supp3 Q' hQ'] at hu3
  omega

theorem twoMeet (S : ConfigurationStructure P N μn F) : Critical.TwoMeet F := by
  classical
  intro Q hQ Q' hQ' hne u w hu hu' hw hw'
  exact card_le_one.mp (S.inter_le_one Q hQ Q' hQ' hne) u (mem_inter.mpr ⟨hu, hu'⟩) w
    (mem_inter.mpr ⟨hw, hw'⟩)

theorem lit5 (S : ConfigurationStructure P N μn F) (hP : 7 ≤ P) (x : Fin (N * 3)) (b : Bool) :
    5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card := by
  have := S.bal x b
  omega

theorem lit7 (S : ConfigurationStructure P N μn F) (hP : 9 ≤ P) (x : Fin (N * 3)) (b : Bool) :
    7 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card := by
  have := S.bal x b
  omega

theorem sparseD (S : ConfigurationStructure P N μn F) :
    CNF3SparseD F (2 * P) (sparseR (2 * P) (N * 3)) where
  supp3 := S.supp3
  deg := S.deg
  exp := S.exp53
  ls := S.ls

theorem nrHyp (S : ConfigurationStructure P N μn F) :
    NRHyp F (sparseR (2 * P) (N * 3)) (2 * P) (P - 1) (fun _ => 1) where
  supp3 := S.supp3
  pair := S.inter_le_one
  exp := S.exp53
  deg := S.deg
  bal := fun x b => by have := S.bal x b; omega

theorem nbhd_le (S : ConfigurationStructure P N μn F) (x : Fin (N * 3)) :
    (nbhd F x).card ≤ restrM P :=
  _root_.Redundancy.Cnf.card_nbhd_le S.supp3 x (S.deg x)

theorem width_le (S : ConfigurationStructure P N μn F) : ∀ Q ∈ F, Q.width ≤ 3 := S.sparseD.width_le

theorem card_le (S : ConfigurationStructure P N μn F) : F.card ≤ 2 * P * (N * 3) := by
  classical
  have hsub : F ⊆ (univ : Finset (Fin (N * 3))).biUnion
      fun x => F.filter fun Q => x ∈ Q.support := by
    intro Q hQ
    have hne : Q.support.Nonempty := by rw [← card_pos, S.supp3 Q hQ]; norm_num
    obtain ⟨x, hx⟩ := hne
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨hQ, hx⟩⟩
  calc F.card ≤ _ := card_le_card hsub
    _ ≤ ∑ x : Fin (N * 3), (F.filter fun Q => x ∈ Q.support).card := card_biUnion_le
    _ ≤ ∑ _x : Fin (N * 3), 2 * P := sum_le_sum fun x _ => S.deg x
    _ = 2 * P * (N * 3) := by simp [mul_comm]

/-- **`(2 − 1/d)` expansion is `MSparse` at ratio `3/2`.** -/
theorem mSparse2 (S : ConfigurationStructure P N μn F) (hP : 1 ≤ P) :
    MSparse F 2 (bcDupRexp P N) := by
  intro C hC hne hR
  have h := S.expD C hC hR
  have hpos := hne.card_pos
  have e : 2 * (4 * P + 1) - 1 = 8 * P + 1 := by omega
  rw [e] at h
  by_contra hlt
  push Not at hlt
  generalize C.card = c at h hpos hlt
  generalize (C.biUnion Pattern.support).card = V at h hlt
  have h1 : (4 * P + 1) * (2 * V) ≤ (4 * P + 1) * ((2 + 1) * c) := Nat.mul_le_mul_left _ hlt
  have h2 : 1 * c ≤ P * c := Nat.mul_le_mul_right c hP
  nlinarith

/-- **`SmallRobust` from the structure.** -/
theorem smallRobust (S : ConfigurationStructure P N μn F) (hP : 7 ≤ P) :
    SmallRobust F 2 (2 * bcDupC P) :=
  smallRobust_of_sparse S.supp3 S.deg (S.lit5 hP) fun C hC hc =>
    S.sparse C hC (hc.trans (Nat.mul_le_mul_left _ (by unfold shellS; omega)))

/-- **The local lemma (L3) from the structure.** -/
theorem blockSat3 (S : ConfigurationStructure P N μn F) (hP : 9 ≤ P) : BlockSat3 F (shellS P) :=
  threeValues_of_sparse S.twoMeet S.supp3 S.deg (S.lit7 hP) S.sparse

end ConfigurationStructure

/-! ### The exceptional-clause threshold at deficit two -/

/-- **The threshold of exceptional clauses at deficit two**: `mgG` with `P − 5` in place of
`P − 4`. -/
def mgG2 (P N : ℕ) : ℕ :=
  min ((P - 1 - 4) * (mgT P N + 1)) ((sparseR (2 * P) (N * 3) / (2 * P) + 1) / (8 * 1 * 2))

/-- `restrWd ≤ (restrM + 1) · mgG2`. -/
theorem restrWd_le_mgG2 (hP : 9 ≤ P) (N : ℕ) : restrWd P N ≤ (restrM P + 1) * mgG2 P N := by
  have hM0 : 0 < restrM P + 1 := by omega
  have h1 : restrWd P N ≤ (restrM P + 1) * ((P - 1 - 4) * (mgT P N + 1)) := by
    have ha : restrWd P N < (restrM P + 1) * (mgT P N + 1) := by
      unfold mgT
      exact Nat.lt_mul_div_succ _ hM0
    have hb : mgT P N + 1 ≤ (P - 1 - 4) * (mgT P N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    exact ha.le.trans (Nat.mul_le_mul_left _ hb)
  have h2 : restrWd P N ≤ (restrM P + 1) * ((sparseR (2 * P) (N * 3) / (2 * P) + 1) / (8 * 1 *
      2)) :=
    (restrWd_le_mgG (by omega) N).trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  unfold mgG2
  rcases le_total ((P - 1 - 4) * (mgT P N + 1))
    ((sparseR (2 * P) (N * 3) / (2 * P) + 1) / (8 * 1 * 2)) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

/-- The numerical facts for `closedWitnessU_of_cand`, at deficit two. -/
theorem l3_numerics2 (hP : 9 ≤ P) {K M : ℕ} (hK : shellK P ≤ K) (hw1 : 1 ≤ restrWdK P N K)
    (hM : mgG2 P N ≤ 2 * P * M) :
    shellX P * (2 * restrWdK P N K + 1) ≤ restrK P N ∧
    16 * (N * 3) * shellX P ≤ shellL P * shellTh P * restrK P N ∧
    shellC0 P * (2 * restrWdK P N K + 1) < 4 * M ∧ 4 ≤ restrK P N := by
  obtain ⟨n1, n2, -, n4⟩ := l3_numerics (N := N) (P := P) (by omega) hK hw1
    (M := mgG P N 1 2) (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨n1, n2, ?_, n4⟩
  have hCK : shellC0 P * (restrM P + 1) * (2 * P) ≤ K := le_trans (Nat.le_add_right _ _) hK
  have hKw : K * restrWdK P N K ≤ restrWd P N := by
    unfold restrWdK; exact Nat.mul_div_le _ _
  have hX7 := shellX_ge P (by omega)
  have hXK : shellX P ≤ K := le_trans (Nat.le_add_left _ _) hK
  have hXw : shellX P * restrWdK P N K ≤ restrWd P N :=
    (Nat.mul_le_mul_right _ hXK).trans hKw
  have hwd1 : 1 ≤ restrWd P N := by
    have : 1 * 1 ≤ shellX P * restrWdK P N K := Nat.mul_le_mul (by omega) hw1
    omega
  have hg := restrWd_le_mgG2 hP N
  have hpos : 0 < (restrM P + 1) * (2 * P) := Nat.mul_pos (by omega) (by omega)
  refine Nat.lt_of_mul_lt_mul_left (a := (restrM P + 1) * (2 * P)) ?_
  have h1 : (restrM P + 1) * (2 * P) * (shellC0 P * (2 * restrWdK P N K + 1)) ≤
      3 * (K * restrWdK P N K) := by
    calc (restrM P + 1) * (2 * P) * (shellC0 P * (2 * restrWdK P N K + 1))
        ≤ (restrM P + 1) * (2 * P) * (shellC0 P * (3 * restrWdK P N K)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 3 * (shellC0 P * (restrM P + 1) * (2 * P) * restrWdK P N K) := by ring
      _ ≤ 3 * (K * restrWdK P N K) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCK)
  have h2 : 4 * restrWd P N ≤ (restrM P + 1) * (2 * P) * (4 * M) := by
    calc 4 * restrWd P N ≤ 4 * ((restrM P + 1) * mgG2 P N) := Nat.mul_le_mul_left _ hg
      _ ≤ 4 * ((restrM P + 1) * (2 * P * M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
      _ = _ := by ring
  omega

/-- **The package at width `restrWd / K` with supports at most `restrWdK + 1`.** -/
theorem ConfigurationStructure.exists_crit2Families_suppK {μn : ℕ} {F : Finset (Pattern (N * 3))}
    (S : ConfigurationStructure P N μn F) {K : ℕ} (hP : 7 ≤ P) (hK : 1 ≤ K)
    (hk : 4 * (6 * P + 15) ≤ restrK P N) (hw : 4 * 2 ^ restrAK P K ≤ restrWdK P N K) :
    restrWdK P N K + 2 * max (restrWdK P N K) 3 + 1 < restrK P N ∧
    ∃ (M : ℕ) (ρ : Fin M → Pattern (N * 3)), 0 < M ∧
      (∀ i, PeelRel F (ρ i) (bcDupR P N) (2 * bcDupC P)) ∧
      (∀ i, (ρ i).support.card ≤ restrWdK P N K + 1) ∧
      ∀ A' : Pattern (N * 3), restrWdK P N K < A'.width →
        2 ^ restrBK P N K * (univ.filter fun i => Compat (ρ i) A').card ≤ M :=
  exists_crit2Families_supp_of (by omega) (S.sparseD.mono (subset_refl _) (Nat.zero_le _))
      (S.lit5 hP)
    S.expD S.card_le (restrWdK_eq P N K)
    (Nat.mul_pos (by unfold restrCw bcDupC; positivity) hK)
    (restrAK_large P K) rfl (by unfold restrW restrM bcDupC; rfl) (by unfold restrAK bcDupC; omega)
    (bcr_hs P) (restrWdK_le P N K) rfl hk hw (S.smallRobust hP)

/-! ### The candidate inequality and the union-closed witness -/

/-- **The candidate inequality for a general formula** (`sparse_cand`). -/
theorem cand_of2 {F : Finset (Pattern (N * 3))} {δ : Fin (N * 3) → ℕ} (hP : 9 ≤ P)
    (H : NRHyp F (sparseR (2 * P) (N * 3)) (2 * P) (P - 1) δ) (hδ : ∀ x, δ x ≤ 1)
    (hν : ∀ x, (nbhd F x).card ≤ restrM P)
    {γ μn : ℕ} (h1 : LocalDeficit F γ 1 (deficitRadius P N)) (h2 : MapBound F μn 2 (deficitRadius
      P N))
    (hgap : μn < 16 * γ) (σ : LitSubst (N * 3)) {B₀ : Finset (Fin (N * 3))}
    {s₀ : Finset (Fin (N * 3) × Bool)} (hs₀ : B₀ ⊆ litVars s₀) {k' : ℕ}
    (hsat : ∀ E : Finset (Fin (N * 3)), E.card ≤ k' → BSat F E s₀)
    (hz : restrM P ^ (128 * γ + 8) * B₀.card ≤ k') :
    (nrMovedSet σ).card ≤ (128 * γ + 8) * (candSet F σ B₀ s₀).card +
      (128 * γ + 8) * (2 * P * (restrM P ^ (128 * γ + 8) * B₀.card)) := by
  have hX1 : 1 ≤ restrM P ^ (128 * γ + 8) := Nat.one_le_pow _ _ (by unfold restrM; omega)
  by_cases hsm : 2 * P * (nrMovedSet σ).card ≤ sparseR (2 * P) (N * 3)
  · have hs := cand_small H hδ σ hsm hs₀
    have a1 : (nrMovedSet σ).card ≤ (P - 1 - 5) * (nrMovedSet σ).card :=
      Nat.le_mul_of_pos_left _ (by omega)
    have a2 : (candSet F σ B₀ s₀).card ≤
        (128 * γ + 8) * (candSet F σ B₀ s₀).card := Nat.le_mul_of_pos_left _ (by omega)
    have a3 : 2 * P * B₀.card ≤ (128 * γ + 8) * (2 * P * (restrM P ^ (128 * γ + 8) * B₀.card)) :=
      calc 2 * P * B₀.card ≤ 2 * P * (restrM P ^ (128 * γ + 8) * B₀.card) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hX1)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hT : deficitRadius P N ≤ (nrMovedSet σ).card := by
      unfold deficitRadius
      exact (Nat.div_lt_of_lt_mul (not_le.mp hsm)).le
    have cl := cand_large (H.supp3) (H.deg) (hν) h1 σ hT hs₀
      (J := 128 * γ + 8) (by omega)
      (hsat _ ((card_zone_le (hν) _ _).trans hz))
    have mb := h2 σ hT
    have hc := gap_arith hgap
    have hc' := Nat.mul_le_mul_right (nrMovedSet σ).card hc
    have mb' := Nat.mul_le_mul_left (128 * γ + 8 + 8) mb
    have e1 : (128 * γ + 8) * (8 * γ * (nrMovedSet σ).card) * 2 =
        16 * γ * (128 * γ + 8) * (nrMovedSet σ).card := by ring
    have e2' : ((128 * γ + 8 + 8) * μn + 16) * (nrMovedSet σ).card =
        (128 * γ + 8 + 8) * (μn * (nrMovedSet σ).card) + 16 * (nrMovedSet σ).card := by ring
    have e3 : (128 * γ + 8 + 8) * (2 * (mapCl F σ).card) =
        2 * ((128 * γ + 8 + 8) * (mapCl F σ).card) := by ring
    have e4 : 2 * P * ((128 * γ + 8) * (restrM P ^ (128 * γ + 8) * B₀.card)) =
        (128 * γ + 8) * (2 * P * (restrM P ^ (128 * γ + 8) * B₀.card)) := by ring
    rw [one_mul] at cl
    rw [e2'] at hc'
    rw [e3] at mb'
    rw [e4] at cl
    generalize (128 * γ + 8) * (8 * γ * (nrMovedSet σ).card) = lhs at cl e1
    generalize 16 * γ * (128 * γ + 8) * (nrMovedSet σ).card = l2 at e1 hc'
    generalize (128 * γ + 8 + 8) * (μn * (nrMovedSet σ).card) = r at hc' mb'
    generalize (128 * γ + 8 + 8) * (mapCl F σ).card = q at cl mb'
    generalize (128 * γ + 8) * (candSet F σ B₀ s₀).card = a at cl ⊢
    generalize (128 * γ + 8) * (2 * P * (restrM P ^ (128 * γ + 8) * B₀.card)) = z at cl ⊢
    omega

/-- **The union-closed witness for a general formula** (`largeWitness_of_threeValues`). -/
theorem ConfigurationStructure.closedWitnessU {μn : ℕ} {F : Finset (Pattern (N * 3))}
    (S : ConfigurationStructure P N μn F) {K : ℕ} (hP : 9 ≤ P) (hK : shellK P ≤ K)
    (hgap : μn < 16 * gammaClose P) (hw1 : 1 ≤ restrWdK P N K)
    {ρ A : Pattern (N * 3)} {σ : LitSubst (N * 3)}
    (hpeel : PeelRel F ρ (bcDupR P N) (2 * bcDupC P)) (hρ : ρ.support.card ≤ restrWdK P N K + 1)
    (hAw : A.width ≤ restrWdK P N K) (hg : mgG2 P N ≤ (excSet F σ).card)
    (hmem : ∀ E : Finset (Fin (N * 3)), E.card ≤ 2 * bcDupC P * restrK P N →
      BSat F E (A.fixed ∪ ρ.fixed)) :
    ClosedWitnessU F ρ (2 * bcDupC P * restrK P N) A σ := by
  have hMD : mgG2 P N ≤ 2 * P * (nrMovedSet σ).card :=
    hg.trans (card_excSet_le_deg S.deg σ)
  obtain ⟨n1, n2, n3, n4⟩ := l3_numerics2 hP hK hw1 hMD
  have hc1 : 1 ≤ bcDupC P := by unfold bcDupC; exact Nat.mul_pos (by omega) (by omega)
  have hne : ∀ Q ∈ F, Q.support.Nonempty := fun Q hQ => by
    rw [← card_pos, S.supp3 Q hQ]; norm_num
  have hck : 1 ≤ 2 * bcDupC P * restrK P N :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hc1) (by omega)
  have hX1 : 1 ≤ shellX P := (shellX_ge P (by omega)).trans' (by norm_num)
  have hZ1 := shellZc_pos P
  have hJ1 := shellJs_pos P
  have hRR : 2 * P * (4 * (bcDupC P * restrK P N)) ≤ bcDupRexp P N := by
    have ha := restrK_hck2 P N
    have hb : 2 * P * bcDupR P N ≤ bcDupRexp P N := by
      unfold bcDupR; exact Nat.mul_div_le _ _
    have hc : 2 * P * (4 * (bcDupC P * restrK P N)) = 2 * P * (2 * (2 * bcDupC P * restrK P N)) :=
        by
      ring
    rw [hc]
    exact (Nat.mul_le_mul_left _ ha).trans hb
  exact closedWitnessU_of_cand (D := 2 * P) (d := 4 * P + 1) (R := bcDupRexp P N)
    (ν := restrM P) (Rp := bcDupR P N) (k := restrK P N) (w := restrWdK P N K) (Js := shellJs P)
    (L := shellL P) (θ₁ := shellTh P) (s := shellS P)
    (S.twoMeet) hne (S.supp3) (S.deg) (S.lit5 (by omega)) S.expD
    (by omega) (S.nbhd_le) (by omega) hpeel (restrK_hck2 P N) hck hAw hρ hmem hJ1
    (by unfold shellTh; exact Nat.mul_pos (by omega) (by unfold restrCw bcDupC; positivity))
    (S.blockSat3 hP) le_rfl
    (by
      show 4 * bcDupC P ≤ 2 * bcDupC P * restrK P N
      calc 4 * bcDupC P = 2 * bcDupC P * 2 := by ring
        _ ≤ 2 * bcDupC P * restrK P N := Nat.mul_le_mul_left _ (by omega))
    hRR
    (fun B₀ s₀ hs₀ hsat hz =>
      cand_of2 hP S.nrHyp (fun _ => le_rfl) S.nbhd_le S.h1 S.h2 hgap σ hs₀ hsat hz)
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

/-! ### The lower bound -/

open Classical in
/-- **The model-independent SR⁻ lower bound.** For `P ≥ 8`, `K ≥ shellK P`, the gap
`μn < 16 · gammaClose P` and `N` large, a 3-CNF `F` on `3N` variables with
`ConfigurationStructure P N μn F` is unsatisfiable and every line-checked SR⁻ refutation `L` of `F`
has `2 ^ restrBK P N K ≤ 2 |L|`. -/
theorem sr_lowerBound_of_regularStructure {μn K : ℕ} {F : Finset (Pattern (N * 3))} (hP : 9 ≤ P)
    (hK : shellK P ≤ K) (hgap : μn < 16 * gammaClose P)
    (hN : K * (4 * 2 ^ restrAK P K) + 4 * (6 * P + 15) ≤ restrWd P N)
    (S : ConfigurationStructure P N μn F) :
    ¬ SatF F ∅ ∧ ∀ L : List (Pattern (N * 3)), LineCheckedBy (fun _ _ => True) F L →
      RedundancyRefutes F L → 2 ^ restrBK P N K ≤ 2 * L.length := by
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
    S.exists_crit2Families_suppK (by omega) hK1 hk hw'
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
  have hg1 : mgG2 P N ≤ (P - 1 - 4) * (mgT P N + 1) := min_le_left _ _
  have hg2 : 8 * 1 * 2 * mgG2 P N ≤
      (8 * gammaClose P * 2 - 1 * μn) * (sparseR (2 * P) (N * 3) / (2 * P) + 1) := by
    have h1 : 8 * 1 * 2 * mgG2 P N ≤ sparseR (2 * P) (N * 3) / (2 * P) + 1 :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨S.unsat, fun L hL href => ?_⟩
  refine sr_lowerBound_of_twoCritical (t := mgT P N) (by norm_num) S.width_le S.supp3
    (fam := fun i => dupFamily F S.twoMeet hne (ρ i) (hpeel i) (restrK_hck2 P N) hck)
    hM (fun i => adaptedTo_dupFamily F S.twoMeet hne (ρ i) (hpeel i) _ hck) hspread hk2
    (by norm_num) (S.mSparse2 (by omega)) S.nbhd_le
    (fun i => mCritRespecting_dupFamily F S.twoMeet hne (ρ i) (hpeel i) _ hck)
    (two_mgT_le P N) hroom ?_ hL href
  intro A σ hS hAw
  have hexc : mgG2 P N ≤ (excSet F σ).card :=
    le_excSet_of_moved S.nrHyp (fun _ => le_rfl) (by norm_num) (by norm_num) S.h1 S.h2 hT
      hg1 hg2 hS.2
  rw [filter_false_of_mem fun i _ hi => hi.2 (by
    by_cases hc : SmallCore F (restrK P N - restrWdK P N K) σ
    · exact rigidAt_of_smallCore _ hi.1 hAw hwk hc
    · exact rigid_of_closedWitnessU S.twoMeet hne S.supp3 (hpeel i) (restrK_hck2 P N) hck le_rfl
        (by omega)
        (S.closedWitnessU hP hK hgap hw1 (hpeel i) (hsupp i) hAw hexc hi.1.2))]
  simp

end Regular

end Redundancy
