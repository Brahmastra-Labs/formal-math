import Redundancy.Deletion.Registers
import Redundancy.Deletion.FreedVariableSystems

/-!
# Registers on random regular 3-CNF

The register lower bound from the structure of a regular formula, with high probability over the
uniformly random simple regular 3-CNF, for refutations on clauses
(`bussThapen_uniform_simpleRegularCNF_register_4304`). Serves the supporting register
lower bound (not in the paper).
-/

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput

open Cnf.Sparse Cnf.Fold

open Filter RandomClauses.FixedClauseThreshold Cnf.ConfigurationLocalLemma Cnf.TableRel

open Registers

variable {P N : ℕ}

/-- The registers' factor in the line width: `K₂ = 2^{r+1} · 4K`. -/
def regK (r K : ℕ) : ℕ := 2 ^ (r + 1) * (4 * K)

theorem lineReg_of_xw1 {n : ℕ} {X : Finset (Fin n)} {bl : Fin n → Finset (Fin n)} {r : ℕ}
    (hBl : BlkOK X bl r) {Q : Pattern n} (h : XW1 X Q) : LineReg X bl Q := by
  intro ib hib hX jb hjb hjX
  have e := h.eq hX hib hjb hjX
  rw [e]
  exact hBl.self _ hX

open Classical in
/-- **Linearly many released variables read as registers of at most `r` variables.** -/
theorem registerLocal_lowerBound_of_structure3J {h γ μn K t dd r : ℕ}
    {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : regK r K * (4 * 2 ^ restrAK P (regK r K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN2 : 2 * P * t + dd + 4 ≤ restrWdK P N (2 * K))
    (S : NearRegularStructure P h N γ μn F) {X : Finset (Fin (N * 3))} (hXt : X.card ≤ t)
    {Es : Finset (Pattern (N * 3))} (hEs : Es.card ≤ dd) (hfar : ClustersFar F X Es)
    {bl : Fin (N * 3) → Finset (Fin (N * 3))} (hBl : BlkOK X bl r)
    {Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop}
    {ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop}
    {G D : Finset (Pattern (N * 3))} {L : List (Pattern (N * 3))}
    (hL : DelBud Sc ok F G L D) (hSc : ∀ A σ, Sc A σ → RegImg X bl σ)
    (hD : ∀ Q ∈ D, (∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es)
    (hLX : ∀ A ∈ L, LineReg X bl A ∧ Atomic X bl A)
    (href : Pattern.empty (N * 3) ∈ G) :
    2 ^ restrBK P N (regK r K) ≤ L.length := by
  have hK1 : 1 ≤ K := by
    have := shellX_ge P (by omega)
    have : shellX P ≤ shellK P := Nat.le_add_left _ _
    omega
  set T := 2 ^ (r + 1) with hT
  have hT2 : 2 ≤ T := by
    rw [hT, pow_succ]
    have := Nat.one_le_two_pow (n := r)
    omega
  have hrT : r + 2 ≤ T := by
    have := Nat.lt_two_pow_self (n := r)
    rw [hT, pow_succ]
    omega
  set w := restrWdK P N (regK r K) with hw
  have hregK : regK r K = T * 4 * K := by unfold regK; rw [hT]; ring
  -- `w · K₂ ≤ restrWd`
  have hwK : w * (T * 4 * K) ≤ restrWd P N := by
    rw [hw, ← hregK]
    exact Nat.div_mul_le_self _ _
  have hw4 : 4 ≤ w := by
    rw [hw]
    unfold restrWdK
    rw [Nat.le_div_iff_mul_le (by rw [hregK]; positivity)]
    have h1 : 1 ≤ 2 ^ restrAK P (regK r K) := Nat.one_le_two_pow
    calc 4 * regK r K ≤ regK r K * (4 * 2 ^ restrAK P (regK r K)) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ restrWd P N := by omega
  have hmax : max w 3 = w := max_eq_left (by omega)
  -- `2T · w ≤ restrWdK P N (2K)`
  have hw2K : 2 * (T * w) ≤ restrWdK P N (2 * K) := by
    unfold restrWdK
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * (T * w) * (2 * K) = w * (T * 4 * K) := by ring
      _ ≤ restrWd P N := hwK
  have h2K := two_bcrWdK_le P N K (by omega)
  have hk4 : 4 * restrWd P N ≤ restrK P N := by
    unfold restrWd
    have := Nat.div_mul_le_self (restrK P N) 4
    omega
  have hpow : 2 ^ r * w ≤ T * w := by
    have : 2 ^ r ≤ T := by rw [hT]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_right _ this
  obtain ⟨M, ρ, fam, hM, had, hspread, -, hrig⟩ := release_rigid_structure3J
    (K₂ := regK r K) (wr := 2 ^ r * w) hP hh hK
    (by rw [hregK]; exact Nat.le_mul_of_pos_left K (by omega)) hgapJ hN
    (by omega) S hXt hEs hfar
  refine register_local_core (F' := F \ relEr F X Es) (q := 3) (w := w)
    (by norm_num) S.width_le sdiff_subset (fun Q hQ ib hib hX => ?_)
    (fun Q hQ => lineReg_of_xw1 hBl (xw1_of_clustersFar hfar Q hQ)) hBl
    hM (fun i => (had i).clash) hspread ?_ hSc
    (fun i A E σ _ hEw hE => ?_) hL
    (fun Q hQ h => (mem_sdiff.mp h).2 (mem_relEr.mpr ⟨hL.erased_subset hQ, hD Q hQ⟩)) hLX href
  · obtain ⟨hQF, hQE⟩ := mem_sdiff.mp hQ
    exact hQE (mem_relEr.mpr ⟨hQF, Or.inl ⟨ib.1, hX, Cnf.Critical.mem_support_of_fixed hib⟩⟩)
  · rw [hmax]
    have e : 2 ^ (r + 2) * w = 2 * (T * w) := by rw [hT, pow_succ]; ring
    have hU : 4 * (T * w) ≤ restrWd P N := by
      have h1 : T * 4 ≤ T * 4 * K := Nat.le_mul_of_pos_right _ (by omega)
      calc 4 * (T * w) = w * (T * 4) := by ring
        _ ≤ w * (T * 4 * K) := Nat.mul_le_mul_left _ h1
        _ ≤ restrWd P N := hwK
    have hTw : T ≤ T * w := Nat.le_mul_of_pos_right _ (by omega)
    rw [e]
    omega
  · rw [hmax] at hEw
    exact hrig i E (fixX X σ)
      (fun x hx h => (mem_nrMovedSet.mp h) (fixX_fix σ hx)) hEw hE

/-- **The lower bound with released variables read as registers, for a set of faces.** -/
def RegLowerBoundF (P N b W r : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ∀ (X : Finset (Fin (N * 3))) (Es : Finset (Pattern (N * 3)))
    (bl : Fin (N * 3) → Finset (Fin (N * 3))),
    2 * P * X.card + Es.card + 4 ≤ W → ClustersFar F X Es → BlkOK X bl r →
    ∀ (Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop)
    (ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop)
    (G D : Finset (Pattern (N * 3))) (L : List (Pattern (N * 3))),
    DelBud Sc ok F G L D → (∀ A σ, Sc A σ → RegImg X bl σ) →
    (∀ Q ∈ D, (∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es) →
    (∀ A ∈ L, LineReg X bl A ∧ Atomic X bl A) →
    Pattern.empty (N * 3) ∈ G → 2 ^ b ≤ L.length

theorem regLowerBoundF_of_structure3J {h γ μn K r : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : regK r K * (4 * 2 ^ restrAK P (regK r K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (S : NearRegularStructure P h N γ μn F) :
    ¬ SatF F ∅ ∧ RegLowerBoundF P N (restrBK P N (regK r K)) (restrWdK P N (2 * K)) r F :=
  ⟨S.unsat, fun _ _ _ hW hfar hBl _ _ _ _ _ hL hSc hD hLX href =>
    registerLocal_lowerBound_of_structure3J hP hh hK hgapJ hN hW S le_rfl le_rfl hfar hBl hL hSc hD
      hLX href⟩

open Classical in
/-- **Registers for a uniformly random simple regular 3-CNF, `P ≥ 4304`.** -/
theorem uniform_simpleRegular_register_4304 (hP : 4304 ≤ P) {K : ℕ} (hK : shellK P ≤ K) (r : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ SatF F ∅ ∧
          RegLowerBoundF P N (restrBK P N (regK r K)) (restrWdK P N (2 * K)) r F).card : ℝ) := by
  refine formula_transfer_ev (P := P) (by omega)
    (fun N ω => NearRegularStructure P (P - 2) N (gammaHalf P) (P + 8) (cfgF ω))
    (fun N F => ¬ SatF F ∅ ∧
      RegLowerBoundF P N (restrBK P N (regK r K)) (restrWdK P N (2 * K)) r F)
    (cfgStruct3Whp_4304 hP) ?_ hε
  filter_upwards [eventually_bcrWd_ge (P := P) (by omega)
      (regK r K * (4 * 2 ^ restrAK P (regK r K)) + 4 * (6 * P + 15))] with N hw
  intro ω hs h
  rw [← cfgF_eq_cfgRaw hs]
  exact regLowerBoundF_of_structure3J (by omega) (by omega) hK (gapJ_half hP) hw
    ((fSimple_cfgF hs).structure3 h)

end Regular

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open Cnf.Sparse Cnf.Critical.Sparse Cnf.Critical

open Regular RandomClauses.FixedClauseThreshold KeepInput

open Cnf.TableRel Registers

open Finset Filter

variable {n : ℕ}

open Classical in
/-- **The register of `x`**: the released variables of an added clause containing `x`, or `{x}`
if there is none. -/
noncomputable def regOf (E : List (DStep n)) (X : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) :=
  if h : ∃ C, DStep.add C ∈ E ∧ x ∈ cvars C ∧ x ∈ X then cvars h.choose ∩ X else {x}

/-- The added clauses read the released variables register by register. -/
def RegReading (E : List (DStep n)) (X : Finset (Fin n)) (r : ℕ) : Prop :=
  (∀ C, DStep.add C ∈ E → (cvars C ∩ X).card ≤ r) ∧
  ∀ C C', DStep.add C ∈ E → DStep.add C' ∈ E →
    cvars C ∩ X = cvars C' ∩ X ∨ Disjoint (cvars C ∩ X) (cvars C' ∩ X)

theorem regOf_eq {E : List (DStep n)} {X : Finset (Fin n)} {r : ℕ} (hE : RegReading E X r)
    {C : Clause n} (hC : DStep.add C ∈ E) {x : Fin n} (hxC : x ∈ cvars C) (hx : x ∈ X) :
    regOf E X x = cvars C ∩ X := by
  classical
  have h : ∃ C, DStep.add C ∈ E ∧ x ∈ cvars C ∧ x ∈ X := ⟨C, hC, hxC, hx⟩
  unfold regOf
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  rcases hE.2 _ _ h1 hC with e | e
  · exact e
  · exact absurd e (not_disjoint_iff.mpr ⟨x, mem_inter.mpr ⟨h2, h3⟩, mem_inter.mpr ⟨hxC, hx⟩⟩)

theorem regOf_blkOK {E : List (DStep n)} {X : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r)
    (hE : RegReading E X r) : BlkOK X (regOf E X) r := by
  classical
  have cases : ∀ x ∈ X, (∃ C, DStep.add C ∈ E ∧ x ∈ cvars C ∧ regOf E X x = cvars C ∩ X) ∨
      regOf E X x = {x} := by
    intro x hx
    by_cases h : ∃ C, DStep.add C ∈ E ∧ x ∈ cvars C ∧ x ∈ X
    · obtain ⟨C, hC, hxC, -⟩ := h
      exact Or.inl ⟨C, hC, hxC, regOf_eq hE hC hxC hx⟩
    · right
      unfold regOf
      rw [dif_neg h]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rcases cases x hx with ⟨C, -, hxC, e⟩ | e <;> rw [e]
    · exact mem_inter.mpr ⟨hxC, hx⟩
    · exact mem_singleton_self x
  · rcases cases x hx with ⟨C, -, -, e⟩ | e <;> rw [e]
    · exact inter_subset_right
    · exact singleton_subset_iff.mpr hx
  · rcases cases x hx with ⟨C, hC, -, e⟩ | e <;> rw [e]
    · exact hE.1 C hC
    · simpa using hr
  · rcases cases x hx with ⟨C, hC, -, e⟩ | e
    · rw [e] at hy ⊢
      obtain ⟨hyC, hyX⟩ := mem_inter.mp hy
      exact regOf_eq hE hC hyC hyX
    · rw [e] at hy ⊢
      rw [mem_singleton.mp hy, e]

theorem regOf_line {E : List (DStep n)} {X : Finset (Fin n)} {r : ℕ} (hE : RegReading E X r)
    {A : Pattern n} (hA : DStep.add (clauseOf A) ∈ E) :
    LineReg X (regOf E X) A ∧ Atomic X (regOf E X) A := by
  have key : ∀ ib ∈ A.fixed, ib.1 ∈ X → regOf E X ib.1 = A.support ∩ X := by
    intro ib hib hX
    rw [regOf_eq hE hA (by rw [cvars_clauseOf_support]; exact Cnf.mem_support_of_fixed hib) hX,
      cvars_clauseOf_support]
  refine ⟨fun ib hib hX jb hjb hjX => ?_, fun ib hib hX => ?_⟩
  · rw [key ib hib hX]
    exact mem_inter.mpr ⟨Cnf.mem_support_of_fixed hjb, hjX⟩
  · rw [key ib hib hX]
    exact inter_subset_left

/-- **The lower bound with released variables read as registers, for a CNF `G`**: every refutation
with deletion in DBC⁻, DRAT⁻, DSPR⁻ or DPR⁻ whose deleted clauses of `G` contain a variable of
`X` or belong to `Es` (far-apart clusters, `2P|X| + |Es| + 4 ≤ W`), and whose added clauses read
the released variables register by register (`RegReading E X r`), makes `≥ 2^b` additions. -/
def CNFRegGood (P b W r : ℕ) (G : CNF n) : Prop :=
  (∀ v : Fin n → Bool, ∃ C ∈ G, ¬ Satisfies v C) ∧
  ∀ (R : Rule) (E : List (DStep n)), R ≠ Rule.SR → DRefutation R G E →
    ∀ (X : Finset (Fin n)) (Es : Finset (Clause n)),
    2 * P * X.card + Es.card + 4 ≤ W → CClustersFar G X Es →
    (∀ C ∈ delInput G E, (∃ x ∈ X, x ∈ cvars C) ∨ C ∈ Es) →
    RegReading E X r → 2 ^ b ≤ addCount E

section Regular

variable {P N : ℕ}

theorem cnfRegGood_of {b W r : ℕ} (hr : 1 ≤ r) {F : Finset (Pattern (N * 3))}
    (h : ¬ SatF F ∅ ∧ RegLowerBoundF P N b W r F) : CNFRegGood P b W r (cnfOf F) := by
  classical
  obtain ⟨hu, hloc⟩ := h
  refine ⟨unsat_cnfOf_of_not_satF hu, fun R E hR hE X Es hW hfar hdel hreg => ?_⟩
  obtain ⟨G', L', D', h1, h2, h3, h4, h5⟩ := delBud_of_dRefutation_track R E hE
  have hc := card_patsIn_le F Es
  have hBl := regOf_blkOK hr hreg
  have h6 := hloc X (patsIn F Es) (regOf E X) (by omega) (clustersFar_of_cnf hfar) hBl _ _ G' D'
    L' h1 (fun A σ hS => noXImg_regImg hBl (noXImg_of_wcls hR X hS)) (fun Q hQ => by
      have hQD := h4 hQ
      rcases hdel _ (mem_delInput_of_inputDeleted hQD) with ⟨x, hx, hxQ⟩ | hQE
      · exact Or.inl ⟨x, hx, by rwa [cvars_clauseOf_support] at hxQ⟩
      · exact Or.inr (mem_filter.mpr ⟨(mem_filter.mp hQD).1, hQE⟩))
    (fun A hA => regOf_line hreg (h5 A hA)) h2
  exact h6.trans h3

open Classical in
/-- **Registers for a uniformly random simple regular 3-CNF, `P ≥ 4304`, in Buss and Thapen's
systems.**
For `P ≥ 4304`, `K ≥ shellK P`, `r ≥ 1` and `ε > 0`, eventually in `N`: the set of simple
`2P`-regular sign-balanced 3-CNFs on `3N` variables is non-empty and at least a `1 − ε`
fraction of its elements `G` has `CNFRegGood P (restrBK P N (regK r K)) (restrWdK P N (2K)) r G`. -/
theorem bussThapen_uniform_simpleRegularCNF_register_4304 (hP : 4304 ≤ P) {K : ℕ} (hK : shellK P ≤
    K)
    {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G => CNFRegGood P (restrBK P N (regK r K))
          (restrWdK P N (2 * K)) r G).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_register_4304 hP hK r hε] with N hN
  refine ⟨hN.1.image _, ?_⟩
  rw [card_simpleRegularSet]
  refine hN.2.trans ?_
  have h1 : ((fSimpleSet P N).filter fun F => ¬ SatF F ∅ ∧ RegLowerBoundF P N (restrBK P N (regK r
      K))
      (restrWdK P N (2 * K)) r F).card ≤
      ((fSimpleSet P N).filter fun F => CNFRegGood P (restrBK P N (regK r K))
        (restrWdK P N (2 * K)) r (cnfOf F)).card :=
    card_le_card fun F hF => by
      rw [mem_filter] at hF ⊢
      exact ⟨hF.1, cnfRegGood_of hr hF.2⟩
  have h2 : ((fSimpleSet P N).filter fun F => CNFRegGood P (restrBK P N (regK r K))
        (restrWdK P N (2 * K)) r (cnfOf F)).card =
      ((simpleRegularSet P N).filter fun G => CNFRegGood P (restrBK P N (regK r K))
        (restrWdK P N (2 * K)) r G).card := by
    unfold simpleRegularSet
    rw [filter_image, card_image_of_injective _ cnfOf_injective]
  exact_mod_cast h1.trans h2.le

end Regular

end Systems

end Redundancy
