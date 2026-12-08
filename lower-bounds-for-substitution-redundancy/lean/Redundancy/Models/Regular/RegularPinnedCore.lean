import Redundancy.Models.Regular.RegularFreedVariables
import Redundancy.Cnf.Critical.PinnedCore
import Redundancy.Cnf.Final
import Redundancy.Cnf.Sparse.Constants

/-!
# A core of deleted clauses and released variables

The lower bound for refutations that delete a bounded core of arbitrary input clauses together with
the clauses of far-apart released variables, from the structure of a regular formula
(`hybridRelease_lowerBound_of_structure3J`). Serves Theorem 4(a).
-/

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput

open Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold Cnf.TableRel

variable {P N : ℕ}

open Classical in
theorem hybridReleaseFix_lowerBound_of_structure3J
    {h γ μn K T dd₀ t dd₁ : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : leZone P T + T + (dd₀ + (2 * P * t + dd₁)) + restrM P + 4 ≤
      restrWdK P N (2 * K))
    (S : NearRegularStructure P h N γ μn F)
    {Er₀ : Finset (Pattern (N * 3))} (hEr₀ : Er₀.card ≤ dd₀)
    {τ : Pattern (N * 3)} (hτT : τ.width ≤ T) (hdbl : ∀ Q ∈ Er₀, DblHit τ Q)
    (hloc : ∀ E : Finset (Fin (N * 3)), E.card ≤ 2 * bcDupC P * T → BSat F E τ.fixed)
    {X : Finset (Fin (N * 3))} (hXt : X.card ≤ t)
    {Es : Finset (Pattern (N * 3))} (hEs : Es.card ≤ dd₁)
    (hfar : ClustersFar F X Es)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D)
    (hSc : ∀ A σ, Sc A σ → ∀ x ∈ X, FreshProduct.FixP x σ)
    (hD : ∀ Q ∈ D, Q ∈ Er₀ ∨ ((∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es))
    (href : Pattern.empty (N * 3) ∈ G) :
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
    rw [← card_pos, S.supp3 Q hQ]
    norm_num
  have hc0 : 0 < bcDupC P := by unfold bcDupC; positivity
  have hk1 : 1 ≤ restrK P N := by omega
  have hck : 1 ≤ 2 * bcDupC P * restrK P N := Nat.mul_pos (Nat.mul_pos (by norm_num) hc0) hk1
  set Er₁ := relEr F X Es \ Er₀ with hEr₁
  set Er := Er₀ ∪ Er₁ with hEr
  have hEr₁c : Er₁.card ≤ 2 * P * t + dd₁ := by
    rw [hEr₁]
    exact (card_le_card sdiff_subset).trans (S.card_relEr_le hXt hEs)
  have hErc : Er.card ≤ dd₀ + (2 * P * t + dd₁) := by
    rw [hEr]
    exact (card_union_le _ _).trans (Nat.add_le_add hEr₀ hEr₁c)
  have hEr₁mem : ∀ Q ∈ Er₁, Q ∈ F \ Er₀ ∧ ((∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es) := by
    intro Q hQ
    have h := mem_sdiff.mp (hEr₁ ▸ hQ)
    obtain ⟨hQF, hkind⟩ := mem_relEr.mp h.1
    exact ⟨mem_sdiff.mpr ⟨hQF, h.2⟩, hkind⟩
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
  set H₀ : Fin M → ConsistencyFamily (F \ Er₀) (restrK P N - (T + restrM P)) := fun i =>
    pinCap (H i) Er₀ τ (hτm i) (T + restrM P) hτw with hH₀
  set F' := (F \ Er₀) \ Er₁ with hF'
  set fam : Fin M → ConsistencyFamily F' (restrK P N - (T + restrM P)) := fun i =>
    weaken (H₀ i) sdiff_subset with hfam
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
  have hcr : ∀ i, MCritRespecting (F \ Er₀) (H₀ i) 2 := fun i =>
    mCritRespecting_pinCap (H i)
      (mCritRespecting_dupFamily F S.twoMeet hne (ρ' i) (hpeel' i) _ hck) S.nbhd_le Er₀
      (hτm i) hτT hdbl (by omega)
  have hrigid : ∀ i (A : Pattern (N * 3)) (σ : LitSubst (N * 3)), Sc A σ → A.width ≤ w →
      (fam i).mem A → RigidAt F' (fam i) A σ := by
    intro i A σ hS hAw hmem
    have hmem₀ : (H₀ i).mem A := hmem
    by_cases ht : (nrMovedSet σ).card ≤ mgT P N
    · have hfix : ∀ x ∈ X, x ∉ nrMovedSet σ := fun x hx hmove =>
        (mem_nrMovedSet.mp hmove) (hSc A σ hS x hx)
      exact rigidAt_pin_then_release (S.supp3) S.inter_le_one (d := 4 * P + 1) (by omega)
        S.expD S.nbhd_le (H i)
        (mCritRespecting_dupFamily F S.twoMeet hne (ρ' i) (hpeel' i) _ hck)
        (hτm i) hτT hdbl (by omega) hfar hEr₁mem hmem₀ hfix ht (two_mgT_le P N) (by omega)
    by_cases hc : SmallCore F' (restrK P N - (T + restrM P) - w) σ
    · exact rigidAt_of_smallCore (fam i) hmem hAw (by omega) hc
    have hexc : mgG3 P h N ≤ (excSet F σ).card :=
      le_excSet_of_moved S.nrHyp (fun _ => le_rfl) (by norm_num) (by norm_num) S.h1 S.h2 hT
        hg1 hg2 (not_le.mp ht)
    obtain ⟨⟨γ, hγ, hAγ, hτγ⟩, -⟩ := hmem₀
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
      closedWitness_avoidJ S hP hh hK hgapJ (by omega) (hpeel' i) hρc hErc
        (show A'.width + (dd₀ + (2 * P * t + dd₁)) ≤ restrWdK P N K by omega) hexc hA'sat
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
        · exact hsup (mem_union_left _ (mem_union_left _ (Cnf.Critical.mem_support_of_fixed h')))
        · exact hsup (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j, c'), h', rfl⟩)))
      · exact hsup (mem_union_right _ h)
    have hQF' : Q ∈ F' := by
      rw [hF']
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hQF, ?_⟩, ?_⟩
      · intro hQE
        exact hQEr (mem_union_left _ hQE)
      · intro hQE
        exact hQEr (mem_union_right _ hQE)
    refine ⟨Q, mem_insert_of_mem hQF', hKl, β, ?_,
      union_subset (fun ib hib => mem_union_left _ (mem_union_left _ hib)) subset_union_right⟩
    exact ⟨⟨β, hβ, subset_rfl, fun ib hib => mem_union_left _ (mem_union_right _ hib)⟩, by omega⟩
  refine budget_lowerBound_of_avgRigidAt (F := F) (F' := F') (q := 3)
    (k := restrK P N - (T + restrM P)) (w := w) (ρ := ρ') (fam := fam) (by norm_num) S.width_le
    ?_ hM ?_ ?_ ?_ ?_ ?_ hL ?_ href
  · intro Q hQ
    rw [hF'] at hQ
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hQ).1).1
  · intro i
    exact adaptedTo_weaken
      (adaptedTo_pinCap
        (adaptedTo_dupFamily F S.twoMeet hne (ρ' i) (hpeel' i) _ hck) Er₀ τ (hτm i) _ hτw
        (by omega)) sdiff_subset
  · intro i Q hQ _
    exact pinCap_not_mem (H i) Er₀ τ (hτm i) _ hτw hQ
  · intro A hA
    have hA0 : restrWdK P N (2 * K) < (prune A Z).width := by
      have := width_prune_ge A Z
      omega
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_)) (hspread _ hA0)
    exact mem_filter.mpr ⟨mem_univ _, compat_prune (mem_filter.mp hi).2⟩
  · rcases le_total w 3 with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  · intro A σ hS hAw
    rw [filter_false_of_mem fun i _ hi => hi.2 (hrigid i A σ hS hAw hi.1)]
    simp
  · intro Q hQ hnot
    rcases hD Q hQ with hQ₀ | hQ₁
    · rw [hF'] at hnot
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hnot).1).2 hQ₀
    · rw [hF'] at hnot
      exact (Finset.mem_sdiff.mp hnot).2 (hEr₁ ▸ Finset.mem_sdiff.mpr
        ⟨mem_relEr.mpr ⟨hL.erased_subset hQ, hQ₁⟩,
          fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hnot).1).2 h⟩)

open Classical in
/-- **Hybrid lower bound with arbitrary witnesses.**  Davis--Putnam elimination turns the released
variables into fixed variables, after which `hybridReleaseFix_lowerBound_of_structure3J` applies.
The only cost is the already-accounted `blowR` product factor; the close pinned core is carried
unchanged through the simulation. -/
theorem hybridRelease_lowerBound_of_structure3J
    {h γ μn K T dd₀ t dd₁ : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : leZone P T + T + (dd₀ + (2 * P * t + dd₁)) + restrM P + 4 ≤
      restrWdK P N (2 * K))
    (S : NearRegularStructure P h N γ μn F)
    {Er₀ : Finset (Pattern (N * 3))} (hEr₀ : Er₀.card ≤ dd₀)
    {τ : Pattern (N * 3)} (hτT : τ.width ≤ T) (hdbl : ∀ Q ∈ Er₀, DblHit τ Q)
    (hloc : ∀ E : Finset (Fin (N * 3)), E.card ≤ 2 * bcDupC P * T → BSat F E τ.fixed)
    {qs : List (Fin (N * 3))} (hnd : qs.Nodup) (hqt : qs.length ≤ t)
    {Es : Finset (Pattern (N * 3))} (hEs : Es.card ≤ dd₁)
    (hfar : ClustersFar F qs.toFinset Es)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D)
    (hD : ∀ Q ∈ D, Q ∈ Er₀ ∨ ((∃ x ∈ qs, x ∈ Q.support) ∨ Q ∈ Es))
    (href : Pattern.empty (N * 3) ∈ G) :
    2 ^ restrBK P N (2 * K) ≤
      2 * Release.blowR (2 * P) qs.length L.length := by
  obtain ⟨G', L', D', h1, h2, h3, h4⟩ := Release.release_many qs hnd
    (fun q _ => S.card_readers_le q) hL href
  have hfix := hybridReleaseFix_lowerBound_of_structure3J hP hh hK hgapJ hN hN2 S hEr₀ hτT hdbl
    hloc ((List.toFinset_card_le qs).trans hqt) hEs hfar h1
    (fun _ σ h x hx => h x (List.mem_toFinset.mp hx)) (fun Q hQ => by
      rcases h4 Q hQ with h | ⟨q, hq, hread⟩
      · rcases hD Q h with hQ₀ | hQ₁
        · exact Or.inl hQ₀
        · rcases hQ₁ with ⟨x, hx, hxQ⟩ | hQEs
          · exact Or.inr (Or.inl ⟨x, List.mem_toFinset.mpr hx, hxQ⟩)
          · exact Or.inr (Or.inr hQEs)
      · obtain ⟨-, a, ha⟩ := Release.mem_readers.mp hread
        exact Or.inr (Or.inl ⟨q, List.mem_toFinset.mpr hq, Cnf.Critical.mem_support_of_fixed ha⟩))
            h3
  omega

end Regular

end Redundancy
