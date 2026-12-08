import Redundancy.Models.Regular.ResidualUnsatEvenDegree
import Redundancy.Models.Regular.FormulaCNF
import Redundancy.Bridge.Cnf

/-!
# Unsatisfiability after releasing a tenth of the variables

The first moment tends to zero, so with high probability a uniformly random simple regular 3-CNF
stays unsatisfiable after deleting all clauses that meet any `⌊3N/10⌋` variables
(`bussThapen_uniform_simpleRegularCNF_residualUnsat`). Serves the discussion after Theorem 4.
-/

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting Finset RandomClauses.FixedClauseThreshold

/-- `(n + k)! ≤ n! · (n + k)^k`. -/
theorem factorial_add_le_mul_pow (n k : ℕ) : (n + k).factorial ≤ n.factorial * (n + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ]
    calc (n + k + 1) * (n + k).factorial ≤ (n + k + 1) * (n.factorial * (n + k) ^ k) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (n + k + 1) * (n.factorial * (n + k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
      _ = n.factorial * (n + k + 1) ^ (k + 1) := by ring

/-- The remainder `r ≤ 1` costs at most a cube. -/
theorem factorial_add_three_mul_le (a r : ℕ) (hr : r ≤ 1) :
    (a + 3 * r).factorial ≤ a.factorial * (a + 3) ^ 3 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · simpa using Nat.le_mul_of_pos_right _ (by positivity : 0 < (a + 3) ^ 3)
  · simpa using factorial_add_le_mul_pow a 3

/-- **The factorial comparison for every `P` and `N`.** With `PN = 2q + r`, `q ≥ 1`, and at most
a tenth of the variables released, the marked-slot product is at most that of the split
`K = 5q + 3r`. -/
theorem residual_factorial_le_tenth (P N : ℕ) (U : Finset (Fin (N * 3)))
    (hU : U.card ≤ (N * 3) / 10) :
    (P * (N * 3 - U.card)).factorial * (6 * P * N - P * (N * 3 - U.card)).factorial ≤
      (5 * (P * N / 2) + 3 * (P * N % 2)).factorial *
        (7 * (P * N / 2) + 3 * (P * N % 2)).factorial := by
  set T := P * N with hT
  set q := T / 2 with hq'
  set r := T % 2 with hr'
  have hTqr : T = 2 * q + r := (Nat.div_add_mod T 2).symm
  have hr1 : r ≤ 1 := by have := Nat.mod_lt T (show 0 < 2 by norm_num); omega
  set A := P * (N * 3 - U.card) with hA
  set M := 6 * P * N with hM
  have hMT : M = 6 * T := by rw [hM, hT]; ring
  have h10 : 27 * N ≤ 10 * (N * 3 - U.card) := by
    have := Nat.div_mul_le_self (N * 3) 10
    omega
  have hKA : 5 * q + 3 * r ≤ A := by
    have h1 : P * (27 * N) ≤ P * (10 * (N * 3 - U.card)) := Nat.mul_le_mul_left _ h10
    have h2 : P * (27 * N) = 27 * T := by rw [hT]; ring
    have h3 : P * (10 * (N * 3 - U.card)) = 10 * A := by rw [hA]; ring
    omega
  have hAM : A ≤ M / 2 := by
    have h1 : A ≤ P * (N * 3) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : P * (N * 3) = 3 * T := by rw [hT]; ring
    omega
  have hchoose := choose_le_of_le_of_le_half M (5 * q + 3 * r) A hKA hAM
  have hprod := factorial_product_le_of_choose_le (by omega) (by omega) hchoose
  have hMK : M - (5 * q + 3 * r) = 7 * q + 3 * r := by omega
  rw [hMK] at hprod
  exact hprod

/-- **The residual numerator for every `P` and `N`.** -/
theorem cResidualSatBound_tenth_le (P N : ℕ) :
    cResidualSatBound P N ((N * 3) / 10) ≤
      2 ^ (6 * N) * (49 * (((5 * (P * N / 2) + 3) * (7 * (P * N / 2) + 3)) ^ 3 *
        (7 ^ (4 * (P * N / 2)) * ((5 * (P * N / 2)).factorial *
          (7 * (P * N / 2)).factorial)))) := by
  set q := P * N / 2 with hq'
  set r := P * N % 2 with hr'
  have hTqr : P * N = 2 * q + r := (Nat.div_add_mod (P * N) 2).symm
  have hr1 : r ≤ 1 := by have := Nat.mod_lt (P * N) (show 0 < 2 by norm_num); omega
  let Us : Finset (Finset (Fin (N * 3))) :=
    (univ : Finset (Finset (Fin (N * 3)))).filter fun U => U.card ≤ (N * 3) / 10
  let V : Finset (Vertex (N * 3)) := univ
  let B := 49 * (((5 * q + 3) * (7 * q + 3)) ^ 3 *
    (7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial)))
  have hUs : Us.card ≤ 2 ^ (3 * N) := by
    calc
      Us.card ≤ (univ : Finset (Finset (Fin (N * 3)))).card :=
        card_le_card (filter_subset _ _)
      _ = 2 ^ (3 * N) := by
        rw [card_univ, Fintype.card_finset, Fintype.card_fin]
        congr 1
        ring
  have hV : V.card = 2 ^ (3 * N) := by
    dsimp [V]
    change Fintype.card (Fin (N * 3) → Bool) = 2 ^ (3 * N)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    congr 1
    ring
  have h7 : 7 ^ (2 * P * N) ≤ 49 * 7 ^ (4 * q) := by
    have he : 2 * P * N = 4 * q + 2 * r := by rw [mul_assoc, hTqr]; ring
    rw [he, pow_add]
    have : 7 ^ (2 * r) ≤ 49 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h | h <;> rw [h] <;> norm_num
    calc 7 ^ (4 * q) * 7 ^ (2 * r) ≤ 7 ^ (4 * q) * 49 := Nat.mul_le_mul_left _ this
      _ = 49 * 7 ^ (4 * q) := by ring
  have hfacB : ∀ U ∈ Us, 7 ^ (2 * P * N) *
      ((P * (N * 3 - U.card)).factorial * (6 * P * N - P * (N * 3 - U.card)).factorial) ≤ B := by
    intro U hU
    have hfac := residual_factorial_le_tenth P N U (mem_filter.mp hU).2
    have h5 := factorial_add_three_mul_le (5 * q) r hr1
    have h7' := factorial_add_three_mul_le (7 * q) r hr1
    calc 7 ^ (2 * P * N) *
          ((P * (N * 3 - U.card)).factorial * (6 * P * N - P * (N * 3 - U.card)).factorial)
        ≤ (49 * 7 ^ (4 * q)) * ((5 * q + 3 * r).factorial * (7 * q + 3 * r).factorial) :=
          Nat.mul_le_mul h7 hfac
      _ ≤ (49 * 7 ^ (4 * q)) * (((5 * q).factorial * (5 * q + 3) ^ 3) *
          ((7 * q).factorial * (7 * q + 3) ^ 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h5 h7')
      _ = B := by dsimp [B]; ring
  change (∑ U ∈ Us, ∑ _v ∈ V,
    7 ^ (2 * P * N) * ((P * (N * 3 - U.card)).factorial *
      (6 * P * N - P * (N * 3 - U.card)).factorial)) ≤ 2 ^ (6 * N) * B
  calc
    (∑ U ∈ Us, ∑ _v ∈ V, 7 ^ (2 * P * N) * ((P * (N * 3 - U.card)).factorial *
      (6 * P * N - P * (N * 3 - U.card)).factorial))
      ≤ ∑ _U ∈ Us, ∑ _v ∈ V, B := sum_le_sum fun U hU => sum_le_sum fun _ _ => hfacB U hU
    _ = Us.card * (V.card * B) := by
      rw [sum_const, smul_eq_mul, sum_const, smul_eq_mul]
    _ ≤ 2 ^ (3 * N) * (2 ^ (3 * N) * B) := by
      rw [hV]
      exact Nat.mul_le_mul_right _ hUs
    _ = 2 ^ (6 * N) * B := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      ring

/-- Real normalized form, with the factorial of the `6PN` slots in the denominator. -/
theorem cResidualSatBound_tenth_ratio_le (P N : ℕ) :
    (cResidualSatBound P N ((N * 3) / 10) : ℝ) / ((6 * P * N).factorial : ℝ) ≤
      (2 : ℝ) ^ (6 * N) * (49 * ((((5 * (P * N / 2) + 3) * (7 * (P * N / 2) + 3)) ^ 3 : ℕ) : ℝ) *
        (((12 * (P * N / 2) + 1 : ℕ) : ℝ) * ((7 : ℝ) / 10) ^ (P * N / 2))) := by
  set q := P * N / 2 with hq'
  have hbound := cResidualSatBound_tenth_le P N
  have hF : (0 : ℝ) < ((12 * q).factorial : ℝ) := by positivity
  have hle : (12 * q).factorial ≤ (6 * P * N).factorial := by
    apply Nat.factorial_le
    have := Nat.div_mul_le_self (P * N) 2
    have h6 : 6 * P * N = 6 * (P * N) := by ring
    omega
  have hcast : (cResidualSatBound P N ((N * 3) / 10) : ℝ) ≤
      (2 : ℝ) ^ (6 * N) * (49 * (((((5 * q + 3) * (7 * q + 3)) ^ 3 : ℕ) : ℝ) *
        ((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ))) := by
    exact_mod_cast hbound
  have hratio := residual_factorial_entropy_ratio q
  have hleR : ((12 * q).factorial : ℝ) ≤ ((6 * P * N).factorial : ℝ) := by exact_mod_cast hle
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * N) * (49 * ((((5 * q + 3) * (7 * q + 3)) ^ 3 : ℕ) : ℝ)) := by
    positivity
  calc (cResidualSatBound P N ((N * 3) / 10) : ℝ) / ((6 * P * N).factorial : ℝ)
      ≤ (cResidualSatBound P N ((N * 3) / 10) : ℝ) / ((12 * q).factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hF hleR
    _ ≤ ((2 : ℝ) ^ (6 * N) * (49 * (((((5 * q + 3) * (7 * q + 3)) ^ 3 : ℕ) : ℝ) *
          ((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ)))) /
          ((12 * q).factorial : ℝ) := div_le_div_of_nonneg_right hcast hF.le
    _ = ((2 : ℝ) ^ (6 * N) * (49 * ((((5 * q + 3) * (7 * q + 3)) ^ 3 : ℕ) : ℝ))) *
          (((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ) /
            ((12 * q).factorial : ℝ)) := by ring
    _ ≤ ((2 : ℝ) ^ (6 * N) * (49 * ((((5 * q + 3) * (7 * q + 3)) ^ 3 : ℕ) : ℝ))) *
          (((12 * q + 1 : ℕ) : ℝ) * ((7 : ℝ) / 10) ^ q) := mul_le_mul_of_nonneg_left hratio hX
    _ = _ := by ring

/-- The explicit bound tends to zero for every `P ≥ 26`, along all `N`. -/
theorem tendsto_residual_tenth_tail_allN (P : ℕ) (hP : 26 ≤ P) :
    Filter.Tendsto (fun N : ℕ =>
      (2 : ℝ) ^ (6 * N) * (49 * ((((5 * (P * N / 2) + 3) * (7 * (P * N / 2) + 3)) ^ 3 : ℕ) : ℝ) *
        (((12 * (P * N / 2) + 1 : ℕ) : ℝ) * ((7 : ℝ) / 10) ^ (P * N / 2))))
      Filter.atTop (nhds 0) := by
  set p := P / 2 with hp
  have hp13 : 13 ≤ p := by omega
  have hbase : (2 : ℝ) ^ 6 * ((7 : ℝ) / 10) ^ p ≤ 3 / 4 :=
    residual_even_degree_base_le_three_quarters hp13
  set C : ℝ := 49 * (((8 * P) * (10 * P)) ^ 3 : ℕ) * ((13 * P : ℕ) : ℝ) with hC
  have hpoly := tendsto_pow_const_mul_const_pow_of_abs_lt_one 7
    (show |(3 / 4 : ℝ)| < 1 by norm_num)
  have hmajor : Filter.Tendsto (fun N : ℕ => C * ((N : ℝ) ^ 7 * (3 / 4 : ℝ) ^ N))
      Filter.atTop (nhds 0) := by
    simpa using hpoly.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Filter.Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  set q := P * N / 2 with hq
  have hqle : q ≤ P * N := Nat.div_le_self _ _
  have hqge : p * N ≤ q := by
    rw [hq, hp, Nat.le_div_iff_mul_le (by norm_num)]
    have := Nat.div_mul_le_self P 2
    calc P / 2 * N * 2 = P / 2 * 2 * N := by ring
      _ ≤ P * N := Nat.mul_le_mul_right _ this
  have hPN : 1 ≤ P * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h5 : 5 * q + 3 ≤ 8 * (P * N) := by omega
  have h7 : 7 * q + 3 ≤ 10 * (P * N) := by omega
  have h12 : 12 * q + 1 ≤ 13 * (P * N) := by omega
  have hcube : ((5 * q + 3) * (7 * q + 3)) ^ 3 ≤ ((8 * P) * (10 * P)) ^ 3 * N ^ 6 := by
    calc ((5 * q + 3) * (7 * q + 3)) ^ 3 ≤ ((8 * (P * N)) * (10 * (P * N))) ^ 3 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul h5 h7) 3
      _ = ((8 * P) * (10 * P)) ^ 3 * N ^ 6 := by ring
  have hcubeR : ((((5 * q + 3) * (7 * q + 3)) ^ 3 : ℕ) : ℝ) ≤
      ((((8 * P) * (10 * P)) ^ 3 : ℕ) : ℝ) * (N : ℝ) ^ 6 := by exact_mod_cast hcube
  have h12R : ((12 * q + 1 : ℕ) : ℝ) ≤ ((13 * P : ℕ) : ℝ) * (N : ℝ) := by
    have : 12 * q + 1 ≤ (13 * P) * N := by rw [mul_assoc]; exact h12
    exact_mod_cast this
  have hpowq : ((7 : ℝ) / 10) ^ q ≤ (((7 : ℝ) / 10) ^ p) ^ N := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hqge
  have hgeo : (2 : ℝ) ^ (6 * N) * (((7 : ℝ) / 10) ^ p) ^ N ≤ (3 / 4 : ℝ) ^ N := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase N
  calc (2 : ℝ) ^ (6 * N) * (49 * ((((5 * q + 3) * (7 * q + 3)) ^ 3 : ℕ) : ℝ) *
        (((12 * q + 1 : ℕ) : ℝ) * ((7 : ℝ) / 10) ^ q))
      ≤ (2 : ℝ) ^ (6 * N) * (49 * (((((8 * P) * (10 * P)) ^ 3 : ℕ) : ℝ) * (N : ℝ) ^ 6) *
        ((((13 * P : ℕ) : ℝ) * (N : ℝ)) * (((7 : ℝ) / 10) ^ p) ^ N)) := by
        gcongr
    _ = C * ((N : ℝ) ^ 7 * ((2 : ℝ) ^ (6 * N) * (((7 : ℝ) / 10) ^ p) ^ N)) := by
        rw [hC]; ring
    _ ≤ C * ((N : ℝ) ^ 7 * (3 / 4 : ℝ) ^ N) := by
        gcongr

open Classical in
/-- **Residual satisfiability after releasing a tenth of the variables has probability tending
to zero, for every `P ≥ 26`, along all `N`**, in the uniform simple configuration model. -/
theorem tendsto_cResidualSat_condProbability_tenth (P : ℕ) (hP : 26 ≤ P) :
    Filter.Tendsto (fun N : ℕ =>
      uniformProbability (fun ω : {ω : CSample P N // CSimple ω} =>
        CResidualSat P N ((N * 3) / 10) ω.1)) Filter.atTop (nhds 0) := by
  have htail := tendsto_residual_tenth_tail_allN P hP
  have hscaled := htail.const_mul ((cSimpleC P)⁻¹)
  rw [mul_zero] at hscaled
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
    (Filter.Eventually.of_forall fun N => uniformProbability_nonneg _) ?_
  have hprob := cResidualSat_condProbability_le_eventually_apply
    (P := P) (fun N => (N * 3) / 10) (by omega : 1 ≤ P)
  filter_upwards [hprob] with N hN
  have hc : 0 < cSimpleC P := cSimpleC_pos P
  have hr := cResidualSatBound_tenth_ratio_le P N
  calc
    uniformProbability (fun ω : {ω : CSample P N // CSimple ω} =>
        CResidualSat P N ((N * 3) / 10) ω.1) ≤
        (cResidualSatBound P N ((N * 3) / 10) : ℝ) /
          (cSimpleC P * ((6 * P * N).factorial : ℝ)) := hN
    _ = (cSimpleC P)⁻¹ * ((cResidualSatBound P N ((N * 3) / 10) : ℝ) /
          ((6 * P * N).factorial : ℝ)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hc.le)

/-- A set of faces whose residual after releasing some set of at most `⌊3N/10⌋` variables is
satisfiable. -/
def ResSatF (N : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ∃ U : Finset (Fin (N * 3)), U.card ≤ (N * 3) / 10 ∧
    SatF (F.filter fun Q => Disjoint Q.support U) ∅

open Classical in
/-- **Residual unsatisfiability for uniformly random simple regular formulas**, every `P ≥ 26`,
all `N`: at least a `1 − ε` fraction of the simple regular formulas keeps an unsatisfiable
residual after the clauses meeting *any* set of at most `⌊3N/10⌋` variables are deleted. The
conditioned configuration model is the uniform model on formulas (`card_simple_filter`). -/
theorem uniform_simpleRegular_residualUnsat {P : ℕ} (hP : 26 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ ResSatF N F).card : ℝ) := by
  have ht := tendsto_cResidualSat_condProbability_tenth P hP
  filter_upwards [(tendsto_order.1 ht).2 ε hε,
    Filter.eventually_ge_atTop (768 * P ^ 4 * 8 ^ 12)] with N hN hbig
  have hne := fSimpleSet_nonempty (P := P) (N := N) (by omega) (by omega)
  refine ⟨hne, ?_⟩
  have hfeq : (univ.filter fun ω : CSample P N => CResidualSat P N ((N * 3) / 10) ω ∧ CSimple ω) =
      (univ.filter fun ω : CSample P N => ResSatF N (cfgRaw ω) ∧ CSimple ω) := by
    refine filter_congr fun ω _ => ?_
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨by rw [← cfgF_eq_cfgRaw hs]; exact h, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨by unfold CResidualSat; rw [cfgF_eq_cfgRaw hs]; exact h, hs⟩
  have hprob : uniformProbability (fun ω : {ω : CSample P N // CSimple ω} =>
      CResidualSat P N ((N * 3) / 10) ω.1) =
      ((fibreM P N * ((fSimpleSet P N).filter (ResSatF N)).card : ℕ) : ℝ) /
        ((fibreM P N * (fSimpleSet P N).card : ℕ) : ℝ) := by
    unfold uniformProbability
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (CSimple : CSample P N → Prop)
      (CResidualSat P N ((N * 3) / 10)))]
    rw [Fintype.card_subtype, Fintype.card_subtype, ← card_simple_eq, ← card_simple_filter]
    congr 2
    rw [← hfeq]
    exact congrArg card (filter_congr fun ω _ => and_comm)
  have hM : (0 : ℝ) < fibreM P N := by exact_mod_cast fibreM_pos P N
  have hS : (0 : ℝ) < ((fSimpleSet P N).card : ℝ) := by exact_mod_cast hne.card_pos
  rw [hprob, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hM.ne',
    div_lt_iff₀ hS] at hN
  have h2 : ((fSimpleSet P N).card : ℝ) = (((fSimpleSet P N).filter (ResSatF N)).card : ℝ) +
      (((fSimpleSet P N).filter fun F => ¬ ResSatF N F).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := fSimpleSet P N) (ResSatF N)).symm
  nlinarith

end Regular

end Redundancy

namespace Redundancy

namespace Systems

open Clausal Redundancy Cnf Regular

open Finset Filter

/-- The residual of a clause set after deleting the clauses that meet `U`. -/
theorem cnfOf_filter_disjoint {n : ℕ} (F : Finset (Pattern n)) (U : Finset (Fin n)) :
    (cnfOf F).filter (fun C => Disjoint (cvars C) U) =
      cnfOf (F.filter fun Q => Disjoint Q.support U) := by
  classical
  ext C
  simp only [cnfOf, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨Q, hQ, rfl⟩, hd⟩
    exact ⟨Q, ⟨hQ, by rwa [cvars_clauseOf_support] at hd⟩, rfl⟩
  · rintro ⟨Q, ⟨hQ, hd⟩, rfl⟩
    exact ⟨⟨Q, hQ, rfl⟩, by rwa [cvars_clauseOf_support]⟩

open Classical in
/-- **Residual unsatisfiability for simple regular 3-CNFs (sets of clauses)**, every `P ≥ 26`,
all `N`. -/
theorem bussThapen_uniform_simpleRegularCNF_residualUnsat {P : ℕ} (hP : 26 ≤ P) {ε : ℝ} (hε : 0 <
    ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G => ∀ U : Finset (Fin (N * 3)),
          U.card ≤ (N * 3) / 10 → ∀ v : Fin (N * 3) → Bool,
            ∃ C ∈ G.filter (fun C => Disjoint (cvars C) U), ¬ Satisfies v C).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_residualUnsat hP hε] with N hN
  refine ⟨hN.1.image _, ?_⟩
  rw [card_simpleRegularSet]
  refine hN.2.trans ?_
  have h1 : ((fSimpleSet P N).filter fun F => ¬ ResSatF N F).card ≤
      ((fSimpleSet P N).filter fun F => ∀ U : Finset (Fin (N * 3)),
          U.card ≤ (N * 3) / 10 → ∀ v : Fin (N * 3) → Bool,
            ∃ C ∈ (cnfOf F).filter (fun C => Disjoint (cvars C) U), ¬ Satisfies v C).card :=
    card_le_card fun F hF => by
      rw [mem_filter] at hF ⊢
      refine ⟨hF.1, fun U hU v => ?_⟩
      rw [cnfOf_filter_disjoint]
      exact unsat_cnfOf_of_not_satF (fun h => hF.2 ⟨U, hU, h⟩) v
  have h2 : ((fSimpleSet P N).filter fun F => ∀ U : Finset (Fin (N * 3)),
          U.card ≤ (N * 3) / 10 → ∀ v : Fin (N * 3) → Bool,
            ∃ C ∈ (cnfOf F).filter (fun C => Disjoint (cvars C) U), ¬ Satisfies v C).card =
      ((simpleRegularSet P N).filter fun G => ∀ U : Finset (Fin (N * 3)),
          U.card ≤ (N * 3) / 10 → ∀ v : Fin (N * 3) → Bool,
            ∃ C ∈ G.filter (fun C => Disjoint (cvars C) U), ¬ Satisfies v C).card := by
    unfold simpleRegularSet
    rw [filter_image, card_image_of_injective _ cnfOf_injective]
  exact_mod_cast h1.trans h2.le

end Systems

end Redundancy
