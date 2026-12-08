import Redundancy.Bridge.Main
import Redundancy.Deletion.PinnedCoreSystems
import Redundancy.Models.Regular.ResidualUnsatSystems
import Redundancy.Deletion.XorReleasedSystems
import Redundancy.Deletion.RegistersSystems

/-!
# Released variables: from the library to the statements

The released-variable regimes of Theorem 4 (a core of arbitrary deleted input clauses next to
far-apart released variables), the supporting register bounds (not in the paper), the residual
unsatisfiability discussed after Theorem 4, and the supporting DBC⁻/DRAT⁻ form of Theorem 5 on
3-XOR systems, translated
from the library to the statements of `Statement.lean`.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

/-- In a layered 3-XOR system a variable lies in at most six equations: two kept positions
reading `x` lie in different layers. -/
theorem card_eqs_through_le {N m : ℕ} (ω : XorSample N) (rhs : XorKept ω → Bool)
    (e : Fin m ≃ XorKept ω) (x : Fin (N * 3)) :
    (univ.filter fun u : Fin m => (layeredXor ω rhs e).i u = x ∨ (layeredXor ω rhs e).j u = x ∨
      (layeredXor ω rhs e).k u = x).card ≤ 6 := by
  classical
  have key : ∀ u : Fin m, ((layeredXor ω rhs e).i u = x ∨ (layeredXor ω rhs e).j u = x ∨
      (layeredXor ω rhs e).k u = x) → ∃ c : Fin 3, tripleVar ω (e u).1 c = x := by
    intro u hu
    rcases hu with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have h := card_le_card_of_injOn (s := univ.filter fun u : Fin m =>
      (layeredXor ω rhs e).i u = x ∨ (layeredXor ω rhs e).j u = x ∨
        (layeredXor ω rhs e).k u = x) (t := (univ : Finset (Fin 6)))
    (fun u => (e u).1.1) (fun _ _ => mem_univ _) ?_
  · simpa using h
  intro u hu u' hu' hl
  obtain ⟨c, hc⟩ := key u (mem_filter.mp hu).2
  obtain ⟨c', hc'⟩ := key u' (mem_filter.mp hu').2
  simp only at hl
  have h1 : finProdFinEquiv ((e u).1.2, c) = finProdFinEquiv ((e u').1.2, c') := by
    apply (ω (e u).1.1).injective
    have : ω (e u).1.1 (finProdFinEquiv ((e u').1.2, c')) = x := by rw [hl]; exact hc'
    exact hc.trans this.symm
  have h2 : (e u).1.2 = (e u').1.2 := congrArg Prod.fst (finProdFinEquiv.injective h1)
  exact e.injective (Subtype.ext (Prod.ext hl h2))

/-- Four of the eight sign patterns of an equation give its clauses. -/
theorem card_parity_ne (c : Bool) :
    ((univ : Finset (Bool × Bool × Bool)).filter fun bs =>
      ((bs.1 ^^ bs.2.1) ^^ bs.2.2) ≠ c).card = 4 := by
  cases c <;> rfl

/-- **At most 24 clauses of a layered 3-XOR system contain a given variable.** -/
theorem card_star_layeredXor_le {N m : ℕ} (ω : XorSample N) (rhs : XorKept ω → Bool)
    (e : Fin m ≃ XorKept ω) (x : Fin (N * 3)) :
    ((layeredXor ω rhs e).cnf.filter fun C => x ∈ clauseVars C).card ≤ 24 := by
  classical
  set X := layeredXor ω rhs e with hX
  set S := (univ : Finset (Fin m × Bool × Bool × Bool)).filter fun t =>
    ((t.2.1 ^^ t.2.2.1) ^^ t.2.2.2) ≠ X.rhs t.1 ∧ (X.i t.1 = x ∨ X.j t.1 = x ∨ X.k t.1 = x)
    with hS
  have hsub : X.cnf.filter (fun C => x ∈ clauseVars C) ⊆ S.image fun t =>
      ({(X.i t.1, !t.2.1), (X.j t.1, !t.2.2.1), (X.k t.1, !t.2.2.2)} : Clause (N * 3)) := by
    intro C hC
    obtain ⟨hC, hx⟩ := mem_filter.mp hC
    unfold Xor3.cnf at hC
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hC
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2, ?_⟩, rfl⟩
    unfold clauseVars at hx
    simp only [image_insert, image_singleton, mem_insert, mem_singleton] at hx
    rcases hx with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  have hfib : ∀ u ∈ S.image Prod.fst, (S.filter fun t => t.1 = u).card ≤ 4 := by
    intro u _
    rw [← card_parity_ne (X.rhs u)]
    refine card_le_card_of_injOn (fun t => t.2) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
    · obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨-, ht3, -⟩ := mem_filter.mp ht1
      rw [ht2] at ht3
      exact mem_filter.mpr ⟨mem_univ _, ht3⟩
    · exact Prod.ext (((mem_filter.mp ht).2).trans ((mem_filter.mp ht').2).symm) h
  have h1 := card_le_mul_card_image S 4 hfib
  have h2 : (S.image Prod.fst).card ≤ 6 := by
    refine le_trans (card_le_card fun u hu => ?_) (card_eqs_through_le ω rhs e x)
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.2⟩
  calc _ ≤ (S.image fun t =>
      ({(X.i t.1, !t.2.1), (X.j t.1, !t.2.2.1), (X.k t.1, !t.2.2.2)} : Clause (N * 3))).card :=
        card_le_card hsub
    _ ≤ S.card := card_image_le
    _ ≤ 24 := by omega

/-- **The 3-XOR release row from the bounded-deletion row.** -/
theorem Bridge.xor_releasedOfBoundedDeletion : XorReleasedOfBoundedDeletion := by
  classical
  intro N ω rhs m e t b hfl R E hE X hX hdel
  refine hfl R E hE ?_
  have hsub : deletedInput (layeredXor ω rhs e).cnf E ⊆
      X.biUnion fun x => (layeredXor ω rhs e).cnf.filter fun C => x ∈ clauseVars C := by
    intro C hC
    obtain ⟨x, hx, hxC⟩ := hdel C hC
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨(mem_filter.mp hC).1, hxC⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x ∈ X, ((layeredXor ω rhs e).cnf.filter fun C => x ∈ clauseVars C).card :=
        card_biUnion_le
    _ ≤ ∑ _x ∈ X, 24 := sum_le_sum fun x _ => card_star_layeredXor_le ω rhs e x
    _ = 24 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 24 * t := Nat.mul_le_mul_left _ hX

section RegularHybrid

open Cnf.Sparse RandomClauses.FixedClauseThreshold

open Cnf.Critical.Sparse (shellK shellX_ge restrAK restrBK)

variable {P N : ℕ}

/-- `hybridSlack` is the library's `hybSlack`, by unfolding. -/
theorem hybridSlack_eq (P dd : ℕ) :
    hybridSlack P dd = Redundancy.Regular.hybSlack P dd := rfl

open Classical in
/-- **⁗′.** From `Systems.bussThapen_uniform_simpleRegularCNF_hybrid_4304` with `K = shellK P`
(`hybLowerBoundF_of_fSimple`, built on `hybridRelease_lowerBound_of_structure3J` and the
local-sparsity pin `NearRegularStructure.dblHitLocal`), and `Systems.restrBK_linear` for the
exponent. -/
theorem Bridge.randomRegular3Cnf_releasedCoreLowerBounds :
    RandomRegular3CnfReleasedCoreLowerBounds := by
  intro P hP dd hdd ε hε
  have hK1 : 1 ≤ shellK P := by
    have := shellX_ge P (by omega)
    unfold shellK
    omega
  filter_upwards [Systems.bussThapen_uniform_simpleRegularCNF_hybrid_4304 hP (K := shellK P) le_rfl
      hdd
    hε] with N hN
  have hb2 : N * 3 / cnfDeletionConstant P - 1 ≤ restrBK P N (2 * shellK P) := by
    rcases Nat.eq_zero_or_pos (N * 3 / cnfDeletionConstant P) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · refine Systems.restrBK_linear (by omega) (by omega) ?_
      rw [Nat.sub_add_cancel h0, ← cnfDeletionConstant_eq]
      exact Nat.div_mul_le_self _ _
  have hW : N * 3 / cnfFreedWidth P = Cnf.Critical.Sparse.restrWdK P N (2 * shellK P) := by
    rw [Cnf.Critical.Sparse.restrWdK_eq, cnfFreedWidth_eq]
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨F₀, Systems.mem_simpleRegularSet.mp hF₀⟩, ?_⟩
  rw [hset]
  refine hN2.trans ?_
  exact_mod_cast card_le_card fun F hF => by
    obtain ⟨hF1, hu, hcl⟩ := mem_filter.mp hF
    have hS := Systems.mem_simpleRegularSet.mp hF1
    have hdel : ∀ (E : List (DStep (N * 3))), ∀ C ∈ Systems.delInput F E,
        C ∈ deletedInput F E := by
      intro E C hC
      unfold Systems.delInput at hC
      unfold deletedInput
      obtain ⟨h1, h2⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨h1, h2⟩
    refine mem_filter.mpr ⟨mem_univ _, hS, hu, fun R E hE qs Es Ec hnd hEc hWle hfar hd => ?_⟩
    rw [adds_eq, elimBlow_eq]
    exact (Nat.pow_le_pow_right (by norm_num) hb2).trans
      (hcl R _ ((dRefutes_iff R F E).mp hE) qs Es Ec hnd hEc
        (by rw [← hybridSlack_eq, ← hW]; exact hWle)
        ((clustersFarApart_iff F _ Es).mp hfar) fun C hC => hd C (hdel E C hC))

end RegularHybrid

open Classical in
/-- **Residual barrier.** From `Systems.bussThapen_uniform_simpleRegularCNF_residualUnsat`
(`tendsto_cResidualSat_condProbability_tenth`, all `P ≥ 26`, all `N`). -/
theorem Bridge.randomRegular3Cnf_residualUnsat : RandomRegular3CnfResidualUnsat := by
  intro P hP ε hε
  filter_upwards [Systems.bussThapen_uniform_simpleRegularCNF_residualUnsat hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨F₀, Systems.mem_simpleRegularSet.mp hF₀⟩, ?_⟩
  rw [hset]
  refine hN2.trans ?_
  exact_mod_cast card_le_card fun F hF => by
    obtain ⟨hF1, hres⟩ := mem_filter.mp hF
    exact mem_filter.mpr ⟨mem_univ _, Systems.mem_simpleRegularSet.mp hF1, hres⟩

section XorRelease

variable {N : ℕ}

open Classical in
/-- **‴.** From `Systems.xorReleaseRAT_whp` (`Systems.bussThapen_xorRelease_lowerBound`,
`Systems.bussThapen_xorDel_lowerBound`, `XorRelease.xorRelease_lowerBound_of_facts`). -/
theorem Bridge.random3Xor_releasedRATLowerBounds : Random3XorReleasedRATLowerBounds := by
  intro ε hε
  filter_upwards [Systems.xorReleaseRAT_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorReleaseRATSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu => ?_⟩
  have hS : Systems.XorReleaseRATSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω :=
    (mem_filter.mp hω).2
  have hdel : ∀ (F : CNF (2 ^ 30 * M * 3)) (E : List (DStep (2 ^ 30 * M * 3))),
      ∀ C ∈ Systems.delInput F E, C ∈ deletedInput F E := by
    intro F E C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  refine ⟨fun R hR E hE X hX => ?_, fun R hR E hE => ?_⟩
  · obtain ⟨h1, -⟩ := hS rhs m e hu R hR _ ((dRefutes_iff R _ E).mp hE)
    rw [adds_eq, elimBlow_eq]
    exact h1 X fun C hC => hX C (hdel _ E C hC)
  · obtain ⟨-, h2⟩ := hS rhs m e hu R hR _ ((dRefutes_iff R _ E).mp hE)
    rw [adds_eq, elimBlow_eq]
    exact h2 _ (card_delInput_le _ E)

end XorRelease

open Cnf.Sparse RandomClauses.FixedClauseThreshold

open Cnf.Critical.Sparse (shellK shellX_ge restrAK restrBK)

open Classical in
/-- From `Systems.bussThapen_uniform_simpleRegularCNF_register_4304` with `K = shellK P`
(`registerLocal_lowerBound_of_structure3J`, `Redundancy.Registers.register_local_core`), and
`Systems.restrBK_linear` for the exponent. -/
theorem Bridge.randomRegular3Cnf_registerLowerBounds : RandomRegular3CnfRegisterLowerBounds := by
  intro P hP k hk ε hε
  have hK1 : 1 ≤ shellK P := by
    have := shellX_ge P (by omega)
    unfold shellK
    omega
  filter_upwards [Systems.bussThapen_uniform_simpleRegularCNF_register_4304 hP (K := shellK P)
      le_rfl hk hε]
    with N hN
  have hb : N * 3 / cnfRegisterConstant P k - 1 ≤
      restrBK P N (Redundancy.Regular.regK k (shellK P)) := by
    rcases Nat.eq_zero_or_pos (N * 3 / cnfRegisterConstant P k) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · refine Systems.restrBK_linear (by omega)
        (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) ?_
      rw [Nat.sub_add_cancel h0]
      exact Nat.div_mul_le_self (N * 3) (cnfRegisterConstant P k)
  have hW : N * 3 / cnfFreedWidth P = Cnf.Critical.Sparse.restrWdK P N (2 * shellK P) := by
    rw [Cnf.Critical.Sparse.restrWdK_eq, cnfFreedWidth_eq]
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨F₀, Systems.mem_simpleRegularSet.mp hF₀⟩, ?_⟩
  rw [hset]
  refine hN2.trans ?_
  exact_mod_cast card_le_card fun F hF => by
    obtain ⟨hF1, hu, hloc⟩ := mem_filter.mp hF
    have hS := Systems.mem_simpleRegularSet.mp hF1
    have hdel : ∀ (E : List (DStep (N * 3))), ∀ C ∈ Systems.delInput F E,
        C ∈ deletedInput F E := by
      intro E C hC
      unfold Systems.delInput at hC
      unfold deletedInput
      obtain ⟨h1, h2⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨h1, h2⟩
    refine mem_filter.mpr ⟨mem_univ _, hS, hu, fun R E hR hE X Es hWle hfar hd hcard hdisj => ?_⟩
    rw [adds_eq]
    exact (Nat.pow_le_pow_right (by norm_num) hb).trans
      (hloc R _ hR ((dRefutes_iff R F E).mp hE) X Es (hW ▸ hWle)
        ((clustersFarApart_iff F X Es).mp hfar) (fun C hC => hd C (hdel E C hC))
        ⟨fun C hC => hcard C hC,
          fun C C' hC hC' => hdisj C C' hC hC'⟩)

/-- The register lower bound contains the one-at-a-time lower bound. -/
theorem Bridge.registers_generaliseOneAtATime : RegistersGeneraliseOneAtATime := by
  intro n F P k b W hk h R E hR hE X Es hW hfar hd hadd
  refine h R E hR hE X Es hW hfar hd (fun C hC => (hadd C hC).trans hk) fun C C' hC hC' => ?_
  have h1 := hadd C hC
  have h2 := hadd C' hC'
  by_cases hd' : Disjoint (clauseVars C ∩ X) (clauseVars C' ∩ X)
  · exact Or.inr hd'
  · left
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hd'
    ext y
    constructor
    · intro hy
      rw [card_le_one.mp h1 y hy x hx]
      exact hx'
    · intro hy
      rw [card_le_one.mp h2 y hy x hx']
      exact hx

end Redundancy
