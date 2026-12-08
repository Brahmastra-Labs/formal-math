import Redundancy.Deletion.BoundedErasureSystems
import Redundancy.Foundations.RandomClauses.Expansion
import Redundancy.Models.Regular.FormulaCNF
import Redundancy.Models.Regular.RegularStructure

/-!
# Deletion lower bounds from the structure

The structure of the configuration model with high probability, and the lower bounds with deletion
that follow from it. Serves Theorem 3.
-/

/-! ## Deletion on the uniformly random simple regular 3-CNF

`fSimpleSet P N` is the set of simple `2P`-regular sign-balanced
3-CNFs on `3N` variables, with the uniform distribution.

* `formula_transfer_ev`: `formula_transfer` with the implication required only
  eventually in `N`, and with non-emptiness in the conclusion. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold Redundancy.Cnf.ConfigurationLocalLemma

variable {P N : ℕ}

/-! ### Transfer, and the structure of a simple regular formula -/

/-- **Transfer to the uniform simple regular formula, eventual form.** If `G` has probability
`→ 1` on the configuration model and, eventually in `N`, on simple samples implies `Q` for the
raw formula, then eventually simple regular formulas exist and `Q` fails on at most an `ε`
fraction of them. -/
theorem formula_transfer_ev (hP : 1 ≤ P) (G : ∀ N : ℕ, CSample P N → Prop)
    (Q : ∀ N : ℕ, Finset (Pattern (N * 3)) → Prop) [∀ N, DecidablePred (Q N)]
    (hG : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 1 - ε ≤ uniformProbability (G N))
    (hGQ : ∀ᶠ N : ℕ in atTop, ∀ ω : CSample P N, CSimple ω → G N ω → Q N (cfgRaw ω)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤ (((fSimpleSet P N).filter (Q N)).card : ℝ) := by
  filter_upwards [formula_transfer (P := P) hP
    (fun N ω => G N ω ∧ ∀ ω' : CSample P N, CSimple ω' → G N ω' → Q N (cfgRaw ω')) Q
    (fun ε' hε' => by
      filter_upwards [hG ε' hε', hGQ] with N h1 h2
      exact h1.trans (uniformProbability_mono fun ω h => ⟨h, h2⟩))
    (fun N ω hs hg => hg.2 ω hs hg.1) hε,
    eventually_ge_atTop (768 * P ^ 4 * 8 ^ 12)] with N hN hbig
  exact ⟨fSimpleSet_nonempty hP (by omega), hN⟩

/-- A better lower bound on the literal degrees. -/
theorem NearRegularStructure.of_bal {h h' γ μn : ℕ} {F : Finset (Pattern (N * 3))}
    (S : NearRegularStructure P h N γ μn F)
    (hbal : ∀ (x : Fin (N * 3)) (b : Bool), h' ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card) :
    NearRegularStructure P h' N γ μn F where
  unsat := S.unsat
  supp3 := S.supp3
  deg := S.deg
  bal := hbal
  ls := S.ls
  sparse := S.sparse
  exp53 := S.exp53
  expD := S.expD
  h1 := S.h1
  h2 := S.h2

/-- **A simple regular formula with the structure has it with `h = P`**: every literal lies
in exactly `P` clauses. -/
theorem FSimple.structure3 {h γ μn : ℕ} {F : Finset (Pattern (N * 3))} (hF : FSimple P N F)
    (S : NearRegularStructure P h N γ μn F) : NearRegularStructure P P N γ μn F :=
  S.of_bal fun x b => (hF.reg (x, b)).ge

/-- The formula of a simple sample, with cleanup, is simple regular. -/
theorem fSimple_cfgF {ω : CSample P N} (hs : CSimple ω) : FSimple P N (cfgF ω) := by
  rw [cfgF_eq_cfgRaw hs]
  exact fSimple_cfgRaw hs

/-- **The structure of the configuration model with cleanup, with high probability**: local deficit
with
constant `γ`, map bound with budget `μn`, every literal in at least `P − 2` clauses. -/
def CfgStruct3Whp (P γ μn : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 1 - ε ≤ uniformProbability (fun ω : CSample P N =>
    NearRegularStructure P (P - 2) N γ μn (cfgF ω))

/-! ### Deletion of derived lines, and of implied clauses -/

section Of

variable {γ μn : ℕ}

/-- The lower bound with deletion of derived lines on the configuration model with cleanup. -/
theorem cfg_keepLowerBound_whp_of (hP : 9 ≤ P) {K : ℕ} (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P) (hS : CfgStruct3Whp P γ μn) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 - ε ≤ uniformProbability (fun ω : CSample P N =>
      ¬ SatF (cfgF ω) ∅ ∧ KeepLowerBound (cfgF ω) (restrBK P N K)) := by
  filter_upwards [hS ε hε,
    eventually_bcrWd_ge (P := P) (by omega)
      (K * (4 * 2 ^ restrAK P K) + 4 * (6 * P + 15))] with N hS' hw
  exact hS'.trans (uniformProbability_mono fun ω hω =>
    inputSubsumed_lowerBound_of_structure (by omega) (by omega) hK hgapJ hw hω)

open Classical in
/-- **The lower bound with deletion of derived lines for a uniformly random simple regular 3-CNF**,
from the structure with high probability. -/
theorem uniform_simpleRegular_keepLowerBound_of (hP : 9 ≤ P) {K : ℕ} (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P) (hS : CfgStruct3Whp P γ μn) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F =>
          ¬ SatF F ∅ ∧ KeepLowerBound F (restrBK P N K)).card : ℝ) :=
  formula_transfer_ev (P := P) (by omega)
    (fun N ω => ¬ SatF (cfgF ω) ∅ ∧ KeepLowerBound (cfgF ω) (restrBK P N K))
    (fun N F => ¬ SatF F ∅ ∧ KeepLowerBound F (restrBK P N K))
    (fun _ hε' => cfg_keepLowerBound_whp_of hP hK hgapJ hS hε')
    (Eventually.of_forall fun N ω hs hg => by rw [← cfgF_eq_cfgRaw hs]; exact hg) hε

end Of

/-! ### Late erasure at balance deficit two -/

/-! ### Late erasure with high probability -/

/-- The conclusion for a set of faces `F`: unsatisfiable, and every derivation of the empty
clause in full SR⁻ with erasure of derived lines and erasure, at any time, of at most `d`
clauses of `F` has `2^b ≤ 2 |L|`. -/
def LateLowerBoundF (N b d : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ¬ SatF F ∅ ∧ ∀ (Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop)
    (ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop)
    (G D : Finset (Pattern (N * 3))) (L : List (Pattern (N * 3))),
    DelBud Sc ok F G L D → D.card ≤ d → Pattern.empty (N * 3) ∈ G →
      2 ^ b ≤ 2 * L.length

section Of

variable {γ μn : ℕ}

/-- The model event for late erasure: the structure and `(2 − 1/d)` expansion at
`d = leSp P dd + 1`. -/
theorem cfg_lateEvent_whp_of (hP : 1 ≤ P) (hS : CfgStruct3Whp P γ μn) (dd : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 - ε ≤ uniformProbability (fun ω : CSample P N =>
      NearRegularStructure P (P - 2) N γ μn (cfgF ω) ∧
        CExpD ω (bigR P N (leSp P dd + 1)) (leSp P dd + 1)) := by
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [hS _ hε2,
    regular_expansion_whp (P := P) hP (d := leSp P dd + 1) (by omega) hε2] with N hS' hE
  have key := RandomCNF.uniformProbability_and_ge
    (fun ω : CSample P N => NearRegularStructure P (P - 2) N γ μn (cfgF ω))
    (fun ω : CSample P N => CExpD ω (bigR P N (leSp P dd + 1)) (leSp P dd + 1))
  rw [uniformProbability_not] at key
  linarith

/-- **Late erasure for a simple regular formula with the structure**: every literal lies in
exactly `P` clauses, so the budget is `2 dd + 5 ≤ P`. -/
theorem lateLowerBoundF_of_fSimple {h K dd : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hdd : 2 * dd + 5 ≤ P) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : leZone P (2 * dd) + 2 * dd + dd + restrM P + 4 ≤ restrWdK P N (2 * K))
    (hF : FSimple P N F) (S : NearRegularStructure P h N γ μn F)
    (hsp : ∀ C ⊆ F, C.card ≤ leSp P dd → 2 * C.card ≤ (C.biUnion Pattern.support).card) :
    LateLowerBoundF N (restrBK P N (2 * K)) dd F :=
  ⟨S.unsat, fun _ _ _ _ _ hL hD href =>
    lateErasure_many_of_structure3J hP (by omega) hdd hK hgapJ hN hN2 (hF.structure3 S) hsp
      hL hD href⟩

open Classical in
/-- **Deletion of derived lines and late erasure together**, for a uniformly random simple
regular 3-CNF, from the structure with high probability: one event for both lower bounds. -/
theorem uniform_simpleRegular_deletion_of (hP : 9 ≤ P) {K : ℕ} (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P) (hS : CfgStruct3Whp P γ μn) {dd : ℕ}
    (hdd : 2 * dd + 5 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => KeepLowerBound F (restrBK P N K) ∧
          LateLowerBoundF N (restrBK P N (2 * K)) dd F).card : ℝ) := by
  have hK0 : 0 < 2 * K := by
    have := shellX_ge P (by omega)
    have : shellX P ≤ shellK P := Nat.le_add_left _ _
    omega
  refine formula_transfer_ev (P := P) (by omega)
    (fun N ω => NearRegularStructure P (P - 2) N γ μn (cfgF ω) ∧
      CExpD ω (bigR P N (leSp P dd + 1)) (leSp P dd + 1))
    (fun N F => KeepLowerBound F (restrBK P N K) ∧ LateLowerBoundF N (restrBK P N (2 * K)) dd F)
    (fun _ hε' => cfg_lateEvent_whp_of (by omega) hS dd hε') ?_ hε
  filter_upwards [eventually_le_bigR (P := P) (by omega) (leSp P dd + 1) (leSp P dd),
    eventually_bcrWd_ge (P := P) (by omega)
      (2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) +
        2 * K * (leZone P (2 * dd) + 2 * dd + dd + restrM P + 4)),
    eventually_bcrWd_ge (P := P) (by omega)
      (K * (4 * 2 ^ restrAK P K) + 4 * (6 * P + 15))] with N hR hw hw1
  intro ω hs h
  rw [← cfgF_eq_cfgRaw hs]
  refine ⟨(inputSubsumed_lowerBound_of_structure (by omega) (by omega) hK hgapJ hw1 h.1).2,
    lateLowerBoundF_of_fSimple (by omega) hdd hK hgapJ (by omega) ?_ (fSimple_cfgF hs) h.1
      (cfgF_sparse h.2 hR (Nat.lt_succ_self _))⟩
  unfold restrWdK
  rw [Nat.le_div_iff_mul_le hK0]
  calc (leZone P (2 * dd) + 2 * dd + dd + restrM P + 4) * (2 * K)
      = 2 * K * (leZone P (2 * dd) + 2 * dd + dd + restrM P + 4) := by ring
    _ ≤ restrWd P N := by omega

end Of

end Regular

end Redundancy

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse Redundancy.Cnf.Critical.Sparse
open Regular RandomClauses.FixedClauseThreshold Redundancy.KeepInput
open Finset Filter

variable {P N : ℕ}

/-- **A simple regular formula with the lower bound with deletion of derived lines has all the
lower bounds.** -/
theorem fGood_of_fSimple {b : ℕ} {F : Finset (Pattern (N * 3))} (hP : 1 ≤ P)
    (hF : FSimple P N F) (hu : ¬ SatF F ∅) (hk : KeepLowerBound F b) : FGood N b F := by
  have hocc : ∀ x, Occurs (cnfOf F) x := fun x => by
    obtain ⟨Q, hQF, hx⟩ := hF.occurs hP (x, true)
    refine ⟨clauseOf Q, Finset.mem_image_of_mem _ hQF, false, ?_⟩
    rw [mem_clauseOf]
    have hneg : Lit.neg (x, false) = (x, true) := by
      simp [Lit.neg]
    rw [hneg]
    exact hx
  refine ⟨fun C hC => ?_, hocc, unsat_cnfOf_of_not_satF hu, exists_refutation_of_unsat hu hocc,
    noDelLowerBound_of_lineChecked
      (KeepLowerBound.lineChecked hk), derivedDelLowerBound_of_keepLowerBound hk,
    regLowerBoundCNF_of_keepLowerBound hk⟩
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hC
  rw [card_clauseOf, hF.width3 Q hQ]

open Classical in
/-- **All the SR⁻ lower bounds of Buss and Thapen's systems for a uniformly random simple regular
3-CNF**, from the structure with high probability. -/
theorem bussThapen_uniform_simpleRegular_lowerBounds_of {γ μn : ℕ} (hP : 9 ≤ P) {K : ℕ}
    (hK : Critical.Sparse.shellK P ≤ K)
    (hgapJ : (Critical.Sparse.shellJs P + 8) * μn + 16 ≤ 16 * γ * Critical.Sparse.shellJs P)
    (hS : CfgStruct3Whp P γ μn) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F =>
          FGood N (Critical.Sparse.restrBK P N K) F).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_keepLowerBound_of hP hK hgapJ hS hε] with N hN
  refine ⟨hN.1, hN.2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, fGood_of_fSimple (by omega) (mem_fSimpleSet.mp hF.1) hF.2.1 hF.2.2⟩

open Classical in
/-- The same for the set of clause sets (`CNFGood`). -/
theorem bussThapen_uniform_simpleRegularCNF_lowerBounds_of {γ μn : ℕ} (hP : 9 ≤ P) {K : ℕ}
    (hK : Critical.Sparse.shellK P ≤ K)
    (hgapJ : (Critical.Sparse.shellJs P + 8) * μn + 16 ≤ 16 * γ * Critical.Sparse.shellJs P)
    (hS : CfgStruct3Whp P γ μn) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G =>
          CNFGood (Critical.Sparse.restrBK P N K) G).card : ℝ) := by
  filter_upwards [bussThapen_uniform_simpleRegular_lowerBounds_of hP hK hgapJ hS hε] with N hN
  refine ⟨hN.1.image _, ?_⟩
  rw [card_simpleRegularSet]
  refine hN.2.trans ?_
  have : ((fSimpleSet P N).filter fun F => FGood N (Critical.Sparse.restrBK P N K) F).card =
      ((simpleRegularSet P N).filter fun G => CNFGood (Critical.Sparse.restrBK P N K) G).card := by
    unfold simpleRegularSet
    rw [filter_image, card_image_of_injective _ cnfOf_injective]
    rfl
  exact_mod_cast this.le

/-- **Transfer of the late-erasure lower bound of a set of faces to Buss and Thapen's systems with
deletion.** -/
theorem lateLowerBoundF_transfer {b d : ℕ} {F : Finset (Pattern (N * 3))}
    (h : LateLowerBoundF N b d F)
    (R : Rule) (E : List (DStep (N * 3))) (hE : DRefutation R (cnfOf F) E)
    (hk : (inputDeleted F E).card ≤ d) : 2 ^ b ≤ 2 * addCount E := by
  have hstart : DelBud (wcls R) AnyOk F (pats (cnfOf F)) [] ∅ := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', D', h1, h2, h3, h4⟩ := delBud_of_dRefutationOf
    (fun _ _ => inference_wcls (R := R)) E _ [] ∅ hstart hE
  have h5 := h.2 _ _ G' D' L' h1
    ((card_le_card (h4.trans (by simp))).trans hk) h2
  simp only [List.length_nil, zero_add] at h3
  omega

end Redundancy.Systems
