import Redundancy.Deletion.FreedVariableLowerBound
import Redundancy.Models.Regular.RegularStructure
import Redundancy.Deletion.FreedVariables

/-!
# Released variables for regular formulas

The families and rigidity for the formula minus the deletable clusters, and the lower bounds with
released variables (`releasedVariable_lowerBound_of_structure`,
`releasedVariables_lowerBound_of_structure`). Serves Theorem 4.
-/

/-! ## Freed variables for `NearRegularStructure`

`F` is a 3-CNF with `NearRegularStructure P h N γ μn` (`h ≥ 7`, the gap
`(shellJs P + 8) μn + 16 ≤ 16 γ · shellJs P`): the structure that a uniformly random simple regular
3-CNF has with high probability for `P ≥ 4304`. The erasable clauses are those of the clusters
: the stars of the released variables `X` and the single clauses of `Es`, pairwise far
apart (`ClustersFar F X Es`).

* **`release_rigid_structure3J`**: the families (the two-fold critical Duplicator for `F`,
  unchanged) with their restrictions, and pointwise rigidity for `F` minus the erasable clauses
  of every witness that fixes `X`, at members of width `≤ wr`.
* **`releasedVariables_lowerBound_of_structure`**: any number `t` of released variables with
  `2P t + |Es| + 4 ≤ restrWdK P N (2K)` — **linear in `N`** — when every line reads at most one
  released variable and no witness sends a variable to a literal of another released variable:
  `2 ^ restrBK P N (4K) ≤ |L|`. No loss in `t`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold Redundancy.Cnf.TableRel

variable {P N : ℕ}

open Classical in
/-- The erasable clauses: those containing a variable of `X`, and those of `Es`. -/
noncomputable def relEr {n : ℕ} (F : Finset (Pattern n)) (X : Finset (Fin n))
    (Es : Finset (Pattern n)) : Finset (Pattern n) :=
  F.filter fun Q => (∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es

theorem mem_relEr {n : ℕ} {F : Finset (Pattern n)} {X : Finset (Fin n)}
    {Es : Finset (Pattern n)} {Q : Pattern n} :
    Q ∈ relEr F X Es ↔ Q ∈ F ∧ ((∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es) := by
  classical
  unfold relEr
  exact mem_filter

theorem NearRegularStructure.card_relEr_le {h γ μn t dd : ℕ} {F : Finset (Pattern (N * 3))}
    (S : NearRegularStructure P h N γ μn F) {X : Finset (Fin (N * 3))} (hXt : X.card ≤ t)
    {Es : Finset (Pattern (N * 3))} (hEs : Es.card ≤ dd) :
    (relEr F X Es).card ≤ 2 * P * t + dd := by
  classical
  have hsub : relEr F X Es ⊆ (X.biUnion fun x => F.filter fun Q => x ∈ Q.support) ∪ Es := by
    intro Q hQ
    obtain ⟨hQF, h⟩ := mem_relEr.mp hQ
    rcases h with ⟨x, hx, hxQ⟩ | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hQF, hxQ⟩⟩)
    · exact mem_union_right _ h
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hEs))
  refine card_biUnion_le.trans ?_
  calc ∑ x ∈ X, (F.filter fun Q => x ∈ Q.support).card ≤ ∑ _x ∈ X, 2 * P :=
        sum_le_sum fun x _ => S.deg x
    _ = 2 * P * X.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * P * t := Nat.mul_le_mul_left _ hXt

/-! ### The rigidity package -/

open Classical in
/-- **The families and pointwise rigidity for `F` minus the erasable clusters.** For a 3-CNF
with `NearRegularStructure`, released variables `X` (`≤ t`) and clauses `Es` (`≤ dd`) with pairwise
far-apart clusters: restrictions `ρ i` and consistency families for `F` (the Duplicator, unchanged),
adapted, spread at width `restrWdK P N K₂` with exponent `restrBK P N K₂`, such
that every witness fixing `X` is rigid, for `F` minus the erasable clauses, at every member of
width `≤ wr`, where `wr + 2P t + dd + 4 ≤ restrWdK P N K`. -/
theorem release_rigid_structure3J {h γ μn K K₂ t dd wr : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K) (hK₂ : K ≤ K₂)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : K₂ * (4 * 2 ^ restrAK P K₂) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hwr : wr + (2 * P * t + dd) + 4 ≤ restrWdK P N K)
    (S : NearRegularStructure P h N γ μn F) {X : Finset (Fin (N * 3))} (hXt : X.card ≤ t)
    {Es : Finset (Pattern (N * 3))} (hEs : Es.card ≤ dd) (hfar : ClustersFar F X Es) :
    ∃ (M : ℕ) (ρ : Fin M → Pattern (N * 3)) (fam : Fin M → ConsistencyFamily F (restrK P N)),
      0 < M ∧ (∀ i, AdaptedTo F (ρ i) (fam i)) ∧
      (∀ A : Pattern (N * 3), restrWdK P N K₂ < A.width →
        2 ^ restrBK P N K₂ * (univ.filter fun i => Compat (ρ i) A).card ≤ M) ∧
      restrWdK P N K₂ + 2 * max (restrWdK P N K₂) 3 + 1 < restrK P N ∧
      ∀ (i : Fin M) (A : Pattern (N * 3)) (σ : LitSubst (N * 3)),
        (∀ x ∈ X, x ∉ nrMovedSet σ) → A.width ≤ wr → (fam i).mem A →
        RigidAt (F \ relEr F X Es) (weaken (fam i) (sdiff_subset (t := relEr F X Es))) A σ := by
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
  have hw' : 4 * 2 ^ restrAK P K₂ ≤ restrWdK P N K₂ := by
    unfold restrWdK
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 4 * 2 ^ restrAK P K₂ * K₂ = K₂ * (4 * 2 ^ restrAK P K₂) := by ring
      _ ≤ restrWd P N := by omega
  have hKle := restrWdK_le P N K
  have hK₂le : restrWdK P N K₂ ≤ restrWdK P N K := by
    unfold restrWdK
    exact Nat.div_le_div_left hK₂ (by omega)
  obtain ⟨hk2, M, ρ, hM, hpeel, hsupp, hspread⟩ :=
    S.exists_crit2Families_suppK (K := K₂) (by omega) (by omega) (by omega) hk hw'
  have hne : ∀ Q ∈ F, Q.support.Nonempty := fun Q hQ => by
    rw [← card_pos, S.supp3 Q hQ]; norm_num
  have hc0 : 0 < bcDupC P := by unfold bcDupC; positivity
  have hk1 : 1 ≤ restrK P N := by omega
  have hck : 1 ≤ 2 * bcDupC P * restrK P N := Nat.mul_pos (Nat.mul_pos (by norm_num) hc0) hk1
  set Er := relEr F X Es with hErdef
  have hErc : Er.card ≤ 2 * P * t + dd := S.card_relEr_le hXt hEs
  set H : ∀ i, ConsistencyFamily F (restrK P N) := fun i =>
    dupFamily F S.twoMeet hne (ρ i) (hpeel i) (restrK_hck2 P N) hck with hH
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
  refine ⟨M, ρ, H, hM, fun i => adaptedTo_dupFamily F S.twoMeet hne (ρ i) (hpeel i) _ hck,
    hspread, hk2, fun i A σ hx hAw hmem => ?_⟩
  by_cases ht : (nrMovedSet σ).card ≤ mgT P N
  · exact rigidAt_release S.supp3 S.inter_le_one (d := 4 * P + 1) (by omega) S.expD S.nbhd_le
      (H i) (mCritRespecting_dupFamily F S.twoMeet hne (ρ i) (hpeel i) _ hck) hfar
      (fun Q hQ => mem_relEr.mp hQ) hmem hx ht (two_mgT_le P N) (by omega)
  by_cases hc : SmallCore (F \ Er) (restrK P N - wr) σ
  · exact rigidAt_of_smallCore (weaken (H i) (sdiff_subset (t := Er))) hmem hAw (by omega) hc
  have hexc : mgG3 P h N ≤ (excSet F σ).card :=
    le_excSet_of_moved S.nrHyp (fun _ => le_rfl) (by norm_num) (by norm_num) S.h1 S.h2 hT
      hg1 hg2 (not_le.mp ht)
  obtain ⟨-, hAsat⟩ := hmem
  have hρc : (ρ i).support.card ≤ restrWdK P N K + 1 := (hsupp i).trans (by omega)
  obtain ⟨B, E, v, Q, hcl, hvρ, hvE, hvA, ⟨hQF, hQEr⟩, hcov, hsup⟩ :=
    closedWitness_avoidJ S hP hh hK hgapJ (by omega) (hpeel i) hρc hErc
      (show A.width + (2 * P * t + dd) ≤ restrWdK P N K by omega) hexc hAsat
  obtain ⟨hKl, hpull⟩ := LitSubst.holds_pull (σ := σ) (s := Q.fixed) (v := v)
    (fun ib hib => hcov ib hib)
  have hvβ : ∀ ib ∈ A.fixed ∪ σ.pull Q.fixed, v ib.1 = ib.2 := by
    intro ib hib
    rcases mem_union.mp hib with h | h
    · exact hvA ib h
    · exact hpull ib h
  let β : Pattern (N * 3) := ⟨A.fixed ∪ σ.pull Q.fixed, fun j h =>
    Bool.noConfusion ((hvβ (j, true) h.1).symm.trans (hvβ (j, false) h.2))⟩
  have hβw : β.width ≤ A.width + 3 := by
    have h1 : β.width ≤ A.fixed.card + (σ.pull Q.fixed).card := card_union_le _ _
    have h2 := card_pull_le σ Q.fixed
    have h3 := (fixed_card_eq (S.supp3 Q hQF)).le
    have h4 : A.fixed.card = A.width := rfl
    omega
  have hβ : (H i).mem β := by
    refine mem_dupFamily_of_closedU S.twoMeet hne (hpeel i) (restrK_hck2 P N) hck hcl le_rfl
      hvρ hvE (by omega) hvβ fun j hj => ?_
    rcases mem_union.mp hj with h | h
    · obtain ⟨c', hc'⟩ := (Pattern.mem_support_iff β j).mp h
      rcases mem_union.mp hc' with h' | h'
      · exact hsup (mem_union_left _ (mem_union_left _ (Critical.mem_support_of_fixed h')))
      · exact hsup (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j, c'), h', rfl⟩)))
    · exact hsup (mem_union_right _ h)
  exact ⟨Q, mem_insert_of_mem (mem_sdiff.mpr ⟨hQF, hQEr⟩), hKl, β, hβ, subset_rfl⟩

/-! ### The lower bounds of for this structure -/

open Classical in
/-- **Witnesses that fix the released variables** (`releaseFix_floor_of_structure` for
`NearRegularStructure` with a free local deficit constant). -/
theorem releaseFix_lowerBound_of_structure3J {h γ μn K t dd : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : 2 * P * t + dd + restrM P + 4 ≤ restrWdK P N (2 * K))
    (S : NearRegularStructure P h N γ μn F) {X : Finset (Fin (N * 3))} (hXt : X.card ≤ t)
    {Es : Finset (Pattern (N * 3))} (hEs : Es.card ≤ dd) (hfar : ClustersFar F X Es)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D) (hSc : ∀ A σ, Sc A σ → ∀ x ∈ X, FreshProduct.FixP x σ)
    (hD : ∀ Q ∈ D, (∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es) (href : Pattern.empty (N * 3) ∈ G) :
    2 ^ restrBK P N (2 * K) ≤ 2 * L.length := by
  have hK1 : 1 ≤ K := by
    have := shellX_ge P (by omega)
    have : shellX P ≤ shellK P := Nat.le_add_left _ _
    omega
  have h2K := two_bcrWdK_le P N K (by omega)
  obtain ⟨M, ρ, fam, hM, had, hspread, hk2, hrig⟩ := release_rigid_structure3J
    (K₂ := 2 * K) (wr := restrWdK P N (2 * K)) hP hh hK (by omega) hgapJ hN (by omega) S hXt hEs
    hfar
  refine budget_lowerBound_of_avgRigidAt (F := F) (F' := F \ relEr F X Es) (q := 3)
    (k := restrK P N) (w := restrWdK P N (2 * K)) (ρ := ρ)
    (fam := fun i => weaken (fam i) (sdiff_subset (t := relEr F X Es))) (by norm_num)
    S.width_le sdiff_subset hM (fun i => adaptedTo_weaken (had i) sdiff_subset)
    (fun i Q hQ _ => (fam i).avoids Q hQ) hspread hk2 ?_ hL
    (fun Q hQ h => (mem_sdiff.mp h).2 (mem_relEr.mpr ⟨hL.erased_subset hQ, hD Q hQ⟩)) href
  intro A σ hS hAw
  have hx : ∀ x ∈ X, x ∉ nrMovedSet σ := fun x hx h =>
    (mem_nrMovedSet.mp h) (hSc A σ hS x hx)
  rw [filter_false_of_mem fun i _ hi => hi.2 (hrig i A σ hx hAw hi.1)]
  simp

/-- The clauses of `F` reading `x₀` are at most `2P`. -/
theorem NearRegularStructure.card_readers_le {h γ μn : ℕ} {F : Finset (Pattern (N * 3))}
    (S : NearRegularStructure P h N γ μn F) (x₀ : Fin (N * 3)) :
    (Release.readers F x₀).card ≤ 2 * P := by
  classical
  refine (card_le_card fun Q hQ => ?_).trans (S.deg x₀)
  obtain ⟨hQF, a, ha⟩ := Release.mem_readers.mp hQ
  exact mem_filter.mpr ⟨hQF, Critical.mem_support_of_fixed ha⟩

/-- **Releasing variables, arbitrary witnesses** (`release_floor_of_structure` for
`NearRegularStructure`): `2 ^ restrBK P N (2K) ≤ 2 · blowR (2P) |qs| |L|`. -/
theorem releasedVariable_lowerBound_of_structure {h γ μn K : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (S : NearRegularStructure P h N γ μn F) {qs : List (Fin (N * 3))} (hnd : qs.Nodup)
    {Es : Finset (Pattern (N * 3))}
    (hN2 : 2 * P * qs.length + Es.card + restrM P + 4 ≤ restrWdK P N (2 * K))
    (hfar : ClustersFar F qs.toFinset Es)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D) (hD : ∀ Q ∈ D, (∃ x ∈ qs, x ∈ Q.support) ∨ Q ∈ Es)
    (href : Pattern.empty (N * 3) ∈ G) :
    2 ^ restrBK P N (2 * K) ≤ 2 * Release.blowR (2 * P) qs.length L.length := by
  obtain ⟨K', L', D', h1, h2, h3, h4⟩ := Release.release_many qs hnd
    (fun q _ => S.card_readers_le q) hL href
  have h5 := releaseFix_lowerBound_of_structure3J hP hh hK hgapJ hN hN2 S
    (List.toFinset_card_le qs) le_rfl hfar h1
    (fun _ σ h x hx => h x (List.mem_toFinset.mp hx))
    (fun Q hQ => by
      rcases h4 Q hQ with h | ⟨q, hq, h⟩
      · rcases hD Q h with ⟨x, hx, hxQ⟩ | h'
        · exact Or.inl ⟨x, List.mem_toFinset.mpr hx, hxQ⟩
        · exact Or.inr h'
      · obtain ⟨-, a, ha⟩ := Release.mem_readers.mp h
        exact Or.inl ⟨q, List.mem_toFinset.mpr hq, Critical.mem_support_of_fixed ha⟩) h3
  omega

/-! ### Linearly many released variables, read one at a time -/

/-- Far-apart released variables: no clause contains two of them. -/
theorem xw1_of_clustersFar {n : ℕ} {F : Finset (Pattern n)} {X : Finset (Fin n)}
    {Es : Finset (Pattern n)} (hfar : ClustersFar F X Es) : ∀ Q ∈ F, XW1 X Q := by
  classical
  intro Q hQ
  refine card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  obtain ⟨haQ, haX⟩ := mem_inter.mp ha
  obtain ⟨hbQ, hbX⟩ := mem_inter.mp hb
  exact hfar.xx a haX b hbX hab a (Critical.mem_nbhd_self F a) b (Critical.mem_nbhd_self F b) b
    (support_subset_nbhd hQ haQ hbQ) (Critical.mem_nbhd_self F b)

open Classical in
/-- **Linearly many released variables, each line reading at most one of them.** `F` has
`NearRegularStructure`; `X` is a set of at most `t` variables and `Es` a set of at most `dd`
clauses, the clusters pairwise far apart, `2P t + dd + 4 ≤ restrWdK P N (2K)` (linear in `N`).
Every derivation of the empty clause from `F` in SR⁻ with erasure of derived lines and
erasure — at any time — of clauses of `F` that contain a variable of `X` or belong to `Es`,
in which **every line reads at most one variable of `X`** and no witness sends a variable to a
literal of a variable of `X` other than itself, has `2 ^ restrBK P N (4K) ≤ |L|`. The released
variables may be redefined and reused without restriction otherwise. -/
theorem releasedVariables_lowerBound_of_structure {h γ μn K t dd : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 4 * K * (4 * 2 ^ restrAK P (4 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : 2 * P * t + dd + 4 ≤ restrWdK P N (2 * K))
    (S : NearRegularStructure P h N γ μn F) {X : Finset (Fin (N * 3))} (hXt : X.card ≤ t)
    {Es : Finset (Pattern (N * 3))} (hEs : Es.card ≤ dd) (hfar : ClustersFar F X Es)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D) (hSc : ∀ A σ, Sc A σ → NoXImg X σ)
    (hD : ∀ Q ∈ D, (∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es) (hLX : ∀ A ∈ L, XW1 X A)
    (href : Pattern.empty (N * 3) ∈ G) :
    2 ^ restrBK P N (4 * K) ≤ L.length := by
  have hK1 : 1 ≤ K := by
    have := shellX_ge P (by omega)
    have : shellX P ≤ shellK P := Nat.le_add_left _ _
    omega
  have h2K := two_bcrWdK_le P N K (by omega)
  have h4K : 2 * restrWdK P N (4 * K) ≤ restrWdK P N (2 * K) := by
    have := two_bcrWdK_le P N (2 * K) (by omega)
    rwa [show 2 * (2 * K) = 4 * K by ring] at this
  have hw4 : 4 ≤ restrWdK P N (4 * K) := by
    unfold restrWdK
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 1 ≤ 2 ^ restrAK P (4 * K) := Nat.one_le_two_pow
    calc 4 * (4 * K) ≤ 4 * K * (4 * 2 ^ restrAK P (4 * K)) := by nlinarith
      _ ≤ restrWd P N := by omega
  have hmax : max (restrWdK P N (4 * K)) 3 = restrWdK P N (4 * K) := max_eq_left (by omega)
  have hkk : 16 * restrWdK P N (4 * K) ≤ restrK P N := by
    have h1 : restrWdK P N (4 * K) * (4 * K) ≤ restrWd P N := Nat.div_mul_le_self _ _
    have h2 : 4 * restrWd P N ≤ restrK P N := by
      unfold restrWd
      have := Nat.div_mul_le_self (restrK P N) 4
      omega
    nlinarith
  obtain ⟨M, ρ, fam, hM, had, hspread, -, hrig⟩ := release_rigid_structure3J
    (K₂ := 4 * K) (wr := 2 * restrWdK P N (4 * K)) hP hh hK (by omega) hgapJ hN (by omega) S
    hXt hEs hfar
  refine release_local_core (F' := F \ relEr F X Es) (q := 3) (w := restrWdK P N (4 * K))
    (by norm_num) S.width_le sdiff_subset (fun Q hQ ib hib hX => ?_) (xw1_of_clustersFar hfar)
    hM (fun i => (had i).clash) hspread (by rw [hmax]; omega) hSc
    (fun i A E σ _ hEw hE => ?_) hL
    (fun Q hQ h => (mem_sdiff.mp h).2 (mem_relEr.mpr ⟨hL.erased_subset hQ, hD Q hQ⟩)) hLX href
  · obtain ⟨hQF, hQE⟩ := mem_sdiff.mp hQ
    exact hQE (mem_relEr.mpr ⟨hQF, Or.inl ⟨ib.1, hX, Critical.mem_support_of_fixed hib⟩⟩)
  · rw [hmax] at hEw
    exact hrig i E (fixX X σ)
      (fun x hx h => (mem_nrMovedSet.mp h) (fixX_fix σ hx)) hEw hE

end Regular

end Redundancy
