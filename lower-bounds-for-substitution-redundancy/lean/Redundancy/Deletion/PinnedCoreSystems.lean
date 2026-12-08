import Redundancy.Models.Regular.RegularPinnedCore
import Redundancy.Deletion.FreedVariableSystems
import Redundancy.Models.Regular.RegularCNF

/-!
# A core of deleted clauses on random regular 3-CNF

The lower bound of `RegularPinnedCore.lean` with high probability over the uniformly random simple
regular 3-CNF, for refutations on clauses (`bussThapen_uniform_simpleRegularCNF_hybrid_4304`).
Serves Theorem 4(a).
-/

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput
    ImpliedDeletion

open Cnf.Sparse Cnf.Fold

open Filter RandomClauses.FixedClauseThreshold Cnf.ConfigurationLocalLemma Cnf.TableRel

variable {P N : ℕ}

/-- The width spent on the core: the pin zone, the pin, the core and the restriction slack. -/
def hybSlack (P dd : ℕ) : ℕ := leZone P (2 * dd) + 2 * dd + dd + restrM P + 4

/-- **The hybrid lower bound, for a set of faces.** -/
def HybLowerBoundF (P N b dd W : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ¬ SatF F ∅ ∧
  ∀ (qs : List (Fin (N * 3))) (Es Er₀ : Finset (Pattern (N * 3))), qs.Nodup →
    Er₀.card ≤ dd → 2 * P * qs.length + Es.card + hybSlack P dd ≤ W →
    ClustersFar F qs.toFinset Es →
    ∀ (Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop)
    (ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop)
    (G D : Finset (Pattern (N * 3))) (L : List (Pattern (N * 3))),
    DelBud Sc ok F G L D → (∀ Q ∈ D, Q ∈ Er₀ ∨ ((∃ x ∈ qs, x ∈ Q.support) ∨ Q ∈ Es)) →
    Pattern.empty (N * 3) ∈ G → 2 ^ b ≤ 2 * Release.blowR (2 * P) qs.length L.length

open Classical in
/-- **The hybrid lower bound for a simple regular formula with the structure and local sparsity.**
-/
theorem hybLowerBoundF_of_fSimple {h γ μn K dd : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hdd : 2 * dd + 5 ≤ P) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hF : FSimple P N F) (S : NearRegularStructure P h N γ μn F)
    (hsp : ∀ C ⊆ F, C.card ≤ leSp P dd → 2 * C.card ≤ (C.biUnion Pattern.support).card) :
    HybLowerBoundF P N (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) F := by
  have S' := hF.structure3 S
  refine ⟨S.unsat, fun qs Es Er₀ hnd hEr hW hfar Sc ok G D L hL hD href => ?_⟩
  have hc : (Er₀ ∩ F).card ≤ dd := (card_le_card inter_subset_left).trans hEr
  obtain ⟨τ, hτ, hdbl, hloc⟩ := S'.dblHitLocal hdd hsp (Er₀ ∩ F) inter_subset_right hc
  have hW' : leZone P (2 * dd) + 2 * dd + (dd + (2 * P * qs.length + Es.card)) + restrM P + 4 ≤
      restrWdK P N (2 * K) := by
    unfold hybSlack at hW
    omega
  refine hybridRelease_lowerBound_of_structure3J (T := 2 * dd) (dd₀ := dd) (t := qs.length)
    (dd₁ := Es.card) hP (by omega) hK hgapJ hN hW' S' hc hτ hdbl hloc hnd le_rfl le_rfl hfar hL
    (fun Q hQ => ?_) href
  rcases hD Q hQ with h | h
  · exact Or.inl (mem_inter.mpr ⟨h, hL.erased_subset hQ⟩)
  · exact Or.inr h

section Of

variable {γ μn : ℕ}

open Classical in
/-- **The hybrid lower bound for a uniformly random simple regular 3-CNF**, `2dd + 5 ≤ P`, from the
structure with high probability. -/
theorem uniform_simpleRegular_hybrid_of (hP : 9 ≤ P) {K : ℕ} (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P) (hS : CfgStruct3Whp P γ μn) {dd : ℕ}
    (hdd : 2 * dd + 5 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F =>
          HybLowerBoundF P N (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) F).card : ℝ) := by
  refine formula_transfer_ev (P := P) (by omega)
    (fun N ω => NearRegularStructure P (P - 2) N γ μn (cfgF ω) ∧
      CExpD ω (bigR P N (leSp P dd + 1)) (leSp P dd + 1))
    (fun N F => HybLowerBoundF P N (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) F)
    (fun _ hε' => cfg_lateEvent_whp_of (by omega) hS dd hε') ?_ hε
  filter_upwards [eventually_le_bigR (P := P) (by omega) (leSp P dd + 1) (leSp P dd),
    eventually_bcrWd_ge (P := P) (by omega)
      (2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15))] with N hR hw
  intro ω hs h
  rw [← cfgF_eq_cfgRaw hs]
  exact hybLowerBoundF_of_fSimple (by omega) hdd hK hgapJ hw (fSimple_cfgF hs) h.1
    (cfgF_sparse h.2 hR (Nat.lt_succ_self _))

end Of

open Classical in
/-- **The hybrid lower bound for a uniformly random simple regular 3-CNF, `P ≥ 4304`.** For
`P ≥ 4304`, `K ≥ shellK P`, `2dd + 5 ≤ P` and `ε > 0`, eventually in `N`: simple regular formulas
exist and at least a `1 − ε` fraction of them has `HybLowerBoundF`. -/
theorem uniform_simpleRegular_hybrid_4304 (hP : 4304 ≤ P) {K : ℕ} (hK : shellK P ≤ K) {dd : ℕ}
    (hdd : 2 * dd + 5 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F =>
          HybLowerBoundF P N (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) F).card : ℝ) :=
  uniform_simpleRegular_hybrid_of (by omega) hK (gapJ_half hP) (cfgStruct3Whp_4304 hP) hdd hε

end Regular

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open Cnf.Sparse Cnf.Critical.Sparse Cnf.Critical

open Regular RandomClauses.FixedClauseThreshold KeepInput

open Cnf.TableRel

open Finset Filter

variable {n : ℕ}

/-- **The hybrid lower bound, for a CNF `G`**: unsatisfiable, and every refutation with deletion in
DBC⁻ … DSR⁻ whose deleted clauses of `G` lie in a set `Ec` of at most `dd` clauses, contain a
variable of the list `qs`, or belong to `Es` — the stars of `qs` and the clauses of `Es`
pairwise far apart, `2P |qs| + |Es| + hybSlack P dd ≤ W` — makes `s` additions with
`2^b ≤ 2 · blowR (2P) |qs| s`. -/
def CNFHybGood (P b dd W : ℕ) (G : CNF n) : Prop :=
  (∀ v : Fin n → Bool, ∃ C ∈ G, ¬ Satisfies v C) ∧
  ∀ (R : Rule) (E : List (DStep n)), DRefutation R G E →
    ∀ (qs : List (Fin n)) (Es Ec : Finset (Clause n)), qs.Nodup → Ec.card ≤ dd →
    2 * P * qs.length + Es.card + hybSlack P dd ≤ W → CClustersFar G qs.toFinset Es →
    (∀ C ∈ delInput G E, C ∈ Ec ∨ ((∃ x ∈ qs, x ∈ cvars C) ∨ C ∈ Es)) →
    2 ^ b ≤ 2 * Release.blowR (2 * P) qs.length (addCount E)

section Regular

variable {P N : ℕ}

/-- From the lower bound of the set of faces. -/
theorem cnfHybGood_of {b dd W : ℕ} {F : Finset (Pattern (N * 3))}
    (h : HybLowerBoundF P N b dd W F) : CNFHybGood P b dd W (cnfOf F) := by
  classical
  obtain ⟨hu, hcl⟩ := h
  refine ⟨unsat_cnfOf_of_not_satF hu, fun R E hE qs Es Ec hnd hEc hW hfar hdel => ?_⟩
  obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_of_dRefutation_track R E hE
  have h5 := hcl qs (patsIn F Es) (patsIn F Ec) hnd ((card_patsIn_le F Ec).trans hEc)
    (by have := card_patsIn_le F Es; omega) (clustersFar_of_cnf hfar) _ _ G' D' L' h1
    (fun Q hQ => by
      have hQD := h4 hQ
      rcases hdel _ (mem_delInput_of_inputDeleted hQD) with hQc | ⟨x, hx, hxQ⟩ | hQE
      · exact Or.inl (mem_filter.mpr ⟨(mem_filter.mp hQD).1, hQc⟩)
      · exact Or.inr (Or.inl ⟨x, hx, by rwa [cvars_clauseOf_support] at hxQ⟩)
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp hQD).1, hQE⟩))) h2
  exact h5.trans (Nat.mul_le_mul_left _ (blowR_mono (2 * P) qs.length h3))

open Classical in
/-- **The hybrid lower bound for a uniformly random simple regular 3-CNF, `P ≥ 4304`, in Buss and
Thapen's
systems.** For `P ≥ 4304`, `K ≥ shellK P`, `2dd + 5 ≤ P` and `ε > 0`, eventually in `N`: the set
of simple `2P`-regular sign-balanced 3-CNFs on `3N` variables is non-empty and at least a
`1 − ε` fraction of its elements `G` has
`CNFHybGood P (restrBK P N (2K)) dd (restrWdK P N (2K)) G`. -/
theorem bussThapen_uniform_simpleRegularCNF_hybrid_4304 (hP : 4304 ≤ P) {K : ℕ} (hK : shellK P ≤ K)
    {dd : ℕ} (hdd : 2 * dd + 5 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G =>
          CNFHybGood P (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) G).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_hybrid_4304 hP hK hdd hε] with N hN
  refine ⟨hN.1.image _, ?_⟩
  rw [card_simpleRegularSet]
  refine hN.2.trans ?_
  have h1 : ((fSimpleSet P N).filter fun F =>
      HybLowerBoundF P N (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) F).card ≤
      ((fSimpleSet P N).filter fun F =>
        CNFHybGood P (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) (cnfOf F)).card :=
    card_le_card fun F hF => by
      rw [mem_filter] at hF ⊢
      exact ⟨hF.1, cnfHybGood_of hF.2⟩
  have h2 : ((fSimpleSet P N).filter fun F =>
        CNFHybGood P (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) (cnfOf F)).card =
      ((simpleRegularSet P N).filter fun G =>
        CNFHybGood P (restrBK P N (2 * K)) dd (restrWdK P N (2 * K)) G).card := by
    unfold simpleRegularSet
    rw [filter_image, card_image_of_injective _ cnfOf_injective]
  exact_mod_cast h1.trans h2.le

end Regular

end Systems

end Redundancy
