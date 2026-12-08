import Redundancy.Models.Regular.RegularDeletionSystems
import Redundancy.Models.Regular.RegularLocalDeficit

/-!
# Deletion lower bounds for simple regular formulas

The deletion lower bounds for a CNF (implied deletion and boundedly many deleted input clauses) and
their transfer to uniformly random simple regular 3-CNF formulas. Serves Theorem 3.
-/

/-! ## Implied deletion and bounded input deletion, for sets of clauses

`simpleRegularSet P N` is the set of simple `2P`-regular
sign-balanced 3-CNFs on `3N` variables, as sets of clauses.

* `delInput G E`: the clauses of `G` that some step of `E` deletes.
* `CNFDelGood b b₂ dd G`: `G` is unsatisfiable; every refutation with deletion of `G` in
  DBC⁻ … DSR⁻ in which each deleted clause follows by unit propagation from the remaining ones
  (`ImpliedDel`), with `a` additions, has `2^b ≤ 2 a (2 (|G| + a) + 1)`; and every
  refutation with deletion of `G` that deletes at most `dd` distinct clauses of `G`, at any
  time (together with any derived clauses), makes `a` additions with `2^{b₂} ≤ 2 a`.
* **`bussThapen_uniform_simpleRegularCNF_deletion_4304`**: for `P ≥ 4304`, `K ≥ shellK P`, `2 dd + 5
  ≤ P`
  and `ε > 0`, eventually in `N` the set is non-empty and at least a `1 − ε` fraction of its
  elements has `CNFDelGood (restrBK P N K) (restrBK P N (2K)) dd`. -/

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse Redundancy.Cnf.Critical.Sparse
open Regular RandomClauses.FixedClauseThreshold Redundancy.KeepInput
open Finset Filter

variable {n : ℕ}

open Classical in
/-- The clauses of `G` that some step of `E` deletes. -/
noncomputable def delInput (G : CNF n) (E : List (DStep n)) : Finset (Clause n) :=
  G.filter fun C => DStep.del C ∈ E

/-- The deleted faces of `F` are as many as the deleted clauses of `cnfOf F`, at most. -/
theorem card_inputDeleted_le (F : Finset (Pattern n)) (E : List (DStep n)) :
    (inputDeleted F E).card ≤ (delInput (cnfOf F) E).card := by
  classical
  refine card_le_card_of_injOn clauseOf (fun Q hQ => ?_) clauseOf_injective.injOn
  obtain ⟨h1, h2⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨mem_image_of_mem _ h1, h2⟩

/-- **The deletion lower bounds for a CNF `G`**: unsatisfiable; the lower bound at exponent `b` for
refutations with deletion all of whose deletions are implied by unit propagation; the lower bound at
exponent `b₂` for refutations with deletion that delete at most `dd` distinct clauses of
`G`. -/
def CNFDelGood (b b₂ dd : ℕ) (G : CNF n) : Prop :=
  (∀ v : Fin n → Bool, ∃ C ∈ G, ¬ Satisfies v C) ∧
  (∀ (R : Rule) (E : List (DStep n)), DRefutation R G E → ImpliedDel G E →
    2 ^ b ≤ 2 * (addCount E * (2 * (G.card + addCount E) + 1))) ∧
  ∀ (R : Rule) (E : List (DStep n)), DRefutation R G E → (delInput G E).card ≤ dd →
    2 ^ b₂ ≤ 2 * addCount E

section Regular

variable {P N : ℕ}

/-- From the lower bounds of the set of faces. -/
theorem cnfDelGood_of {b b₂ dd : ℕ} {F : Finset (Pattern (N * 3))} (hk : KeepLowerBound F b)
    (hl : LateLowerBoundF N b₂ dd F) : CNFDelGood b b₂ dd (cnfOf F) := by
  refine ⟨unsat_cnfOf_of_not_satF hl.1, fun R E hE hm => ?_, fun R E hE hd =>
    lateLowerBoundF_transfer hl R E hE ((card_inputDeleted_le F E).trans hd)⟩
  have h := bussThapen_d1_lowerBound hk R E hE hm
  have hc : (cnfOf F).card = F.card := card_image_of_injective _ clauseOf_injective
  rwa [hc]

open Classical in
/-- **Implied deletion and bounded input deletion for a uniformly random simple regular
3-CNF**, from the structure with high probability. -/
theorem bussThapen_uniform_simpleRegularCNF_deletion_of {γ μn : ℕ} (hP : 9 ≤ P) {K : ℕ}
    (hK : shellK P ≤ K) (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hS : CfgStruct3Whp P γ μn) {dd : ℕ} (hdd : 2 * dd + 5 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G =>
          CNFDelGood (restrBK P N K) (restrBK P N (2 * K)) dd G).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_deletion_of hP hK hgapJ hS hdd hε] with N hN
  refine ⟨hN.1.image _, ?_⟩
  rw [card_simpleRegularSet]
  refine hN.2.trans ?_
  have h1 : ((fSimpleSet P N).filter fun F => KeepLowerBound F (restrBK P N K) ∧
      LateLowerBoundF N (restrBK P N (2 * K)) dd F).card ≤
      ((fSimpleSet P N).filter fun F =>
        CNFDelGood (restrBK P N K) (restrBK P N (2 * K)) dd (cnfOf F)).card :=
    card_le_card fun F hF => by
      rw [mem_filter] at hF ⊢
      exact ⟨hF.1, cnfDelGood_of hF.2.1 hF.2.2⟩
  have h2 : ((fSimpleSet P N).filter fun F =>
        CNFDelGood (restrBK P N K) (restrBK P N (2 * K)) dd (cnfOf F)).card =
      ((simpleRegularSet P N).filter fun G =>
        CNFDelGood (restrBK P N K) (restrBK P N (2 * K)) dd G).card := by
    unfold simpleRegularSet
    rw [filter_image, card_image_of_injective _ cnfOf_injective]
  exact_mod_cast h1.trans h2.le

open Classical in
/-- **Implied deletion and bounded input deletion for a uniformly random simple regular
3-CNF, `P ≥ 4304`.** For `P ≥ 4304`, `K ≥ shellK P`, `2 dd + 5 ≤ P` and `ε > 0`, eventually in
`N`: the set of simple `2P`-regular sign-balanced 3-CNFs on `3N` variables is non-empty and at
least a `1 − ε` fraction of its elements `G` has
`CNFDelGood (restrBK P N K) (restrBK P N (2K)) dd G`. -/
theorem bussThapen_uniform_simpleRegularCNF_deletion_4304 (hP : 4304 ≤ P) {K : ℕ} (hK : shellK P ≤
    K)
    {dd : ℕ} (hdd : 2 * dd + 5 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G =>
          CNFDelGood (restrBK P N K) (restrBK P N (2 * K)) dd G).card : ℝ) :=
  bussThapen_uniform_simpleRegularCNF_deletion_of (by omega) hK (gapJ_half hP)
      (cfgStruct3Whp_4304 hP)
    hdd hε

end Regular

end Redundancy.Systems
