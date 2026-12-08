import Redundancy.Models.Regular.ConfigurationLocalDeficit
import Redundancy.Models.Regular.RegularDeletion
import Redundancy.Models.Regular.RegularMapBound

/-!
# Local deficit for the configuration model

Local deficit with high probability for `P ≥ 606` (`regular_localDeficit_whp`) and the structure at
one sample. Used for Theorem 2.
-/

/-! ## The threshold `P ≥ 4304`

The threshold `28116` of is the gap `μ < 16 γ` at `μ = 6P/5 + 9`,
`γ = gammaClose P ≈ 0.0796 P − 122`. Three changes, none of them to the constants of the
exponent:

1. map bound with the heavy count `P/2`: `μ = P + 8`. With `γ = gammaClose P` the gap holds
   from `P = 7461` (`gap_half`, `cfg_srHardStructure2_whp_7461`).
2. The structure theorem with a free local deficit constant: `γ` need not be `≤ gammaClose P`; the
   gap is `(shellJs P + 8) μ + 16 ≤ 16 γ · shellJs P`.
3. local deficit at `y = 3/4` instead of `9/10` in the general statement `cfgH1_sharp_whp_of`:
   `γ = gammaHalf P = 16 ⌊r/145⌋ + ⌊(r mod 145)/10⌋ − 1`, `r = ⌊2P/3⌋ − 404`
   (`≈ 0.0736 P − 45.6`; the slope is smaller than that of `gammaClose`, the offset much
   smaller). `sign_three_quarters`, `regular_localDeficit_whp`.

* **`cfgStruct3Whp_4304`**: `CfgStruct3Whp P (gammaHalf P) (P + 8)` for `P ≥ 4304`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput

open Redundancy.Cnf.Sparse _root_.Redundancy.Cnf.Fold

open Filter RandomClauses.FixedClauseThreshold Redundancy.Cnf.ConfigurationLocalLemma

variable {P N : ℕ}

/-! ### local deficit at `y = 3/4` -/

/-- **The sign condition at `y = 3/4`, `ρ = 31/32`**: after the first `404` positions, `145`
positions per `16` units of `κ` and `10` per unit. -/
theorem sign_three_quarters {q j i : ℕ} (hq : 404 + 145 * j + 10 * i ≤ q) :
    Real.exp 1 * 2 ^ 17 * ((7 + 3 / 4 : ℝ) / 8) ^ q ≤ 31 / 32 * (3 / 4) ^ (16 * j + i) := by
  have e1 : ((7 + 3 / 4 : ℝ) / 8) = 31 / 32 := by norm_num
  rw [e1]
  have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hb1 : (31 / 32 : ℝ) ^ 145 ≤ (3 / 4) ^ 16 := by norm_num
  have hb2 : (31 / 32 : ℝ) ^ 10 ≤ (3 / 4) ^ 1 := by norm_num
  have h100 : (31 / 32 : ℝ) ^ 100 ≤ 418 / 10000 := by norm_num
  set c : ℝ := (31 / 32) ^ 100 with hc
  have hc0 : 0 ≤ c := by positivity
  have hbase : (2.7182818286 : ℝ) * 2 ^ 17 * (c * c * c * c * (31 / 32) ^ 4) ≤ 31 / 32 := by
    have h2 : c * c ≤ 418 / 10000 * (418 / 10000) :=
      mul_le_mul h100 h100 hc0 (by norm_num)
    have h4 : c * c * (c * c) ≤
        418 / 10000 * (418 / 10000) * (418 / 10000 * (418 / 10000)) :=
      mul_le_mul h2 h2 (by positivity) (by norm_num)
    calc (2.7182818286 : ℝ) * 2 ^ 17 * (c * c * c * c * (31 / 32) ^ 4)
        = 2.7182818286 * 2 ^ 17 * (31 / 32) ^ 4 * (c * c * (c * c)) := by ring
      _ ≤ 2.7182818286 * 2 ^ 17 * (31 / 32) ^ 4 *
            (418 / 10000 * (418 / 10000) * (418 / 10000 * (418 / 10000))) :=
          mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ 31 / 32 := by norm_num
  have hpow : (31 / 32 : ℝ) ^ q ≤ (31 / 32) ^ (100 + 100 + 100 + 100 + 4 + 145 * j + 10 * i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc Real.exp 1 * 2 ^ 17 * (31 / 32 : ℝ) ^ q
      ≤ 2.7182818286 * 2 ^ 17 *
          (31 / 32 : ℝ) ^ (100 + 100 + 100 + 100 + 4 + 145 * j + 10 * i) := by gcongr
    _ = (2.7182818286 * 2 ^ 17 * (c * c * c * c * (31 / 32) ^ 4)) *
          (((31 / 32 : ℝ) ^ 145) ^ j * ((31 / 32 : ℝ) ^ 10) ^ i) := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_mul, ← hc]
        ring
    _ ≤ 31 / 32 * (((3 / 4 : ℝ) ^ 16) ^ j * ((3 / 4 : ℝ) ^ 1) ^ i) :=
        mul_le_mul hbase (mul_le_mul (pow_le_pow_left₀ (by positivity) hb1 j)
          (pow_le_pow_left₀ (by positivity) hb2 i) (by positivity) (by positivity))
          (by positivity) (by norm_num)
    _ = 31 / 32 * (3 / 4) ^ (16 * j + i) := by rw [pow_add, pow_mul, pow_one]

/-- **The local deficit constant of **: about `0.1103 (⌊2P/3⌋ − 404) ≈ 0.0736 P − 45.6`. -/
def gammaHalf (P : ℕ) : ℕ :=
  16 * (((2 * P) / 3 - 404) / 145) + (((2 * P) / 3 - 404) % 145) / 10 - 1

/-- **local deficit for the configuration model with `γ = gammaHalf P`, with high probability**, for
`P ≥ 606`. -/
theorem regular_localDeficit_whp (hP : 606 ≤ P) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    uniformProbability (fun ω : CSample P N =>
      ¬ LocalDeficit (cfgF ω) (gammaHalf P) 1 (deficitRadius P N)) ≤ ε := by
  set j := ((2 * P) / 3 - 404) / 145 with hj
  set i := (((2 * P) / 3 - 404) % 145) / 10 with hi
  have hq : 404 + 145 * j + 10 * i ≤ (2 * P) / 3 := by omega
  have hG : gammaHalf P = 16 * j + i - 1 := rfl
  have hjP : 435 * j ≤ 2 * P := by omega
  have hi14 : i ≤ 14 := by omega
  have hκ : gammaHalf P * (16 * j + i + 1) ≤
      (16 * j + i) * 1 * (16 * j + i + 1 - 1) := by
    rw [hG]
    rcases Nat.eq_zero_or_pos (16 * j + i) with h0 | h0
    · rw [h0]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h0
      rw [hk]
      simp only [Nat.add_sub_cancel, mul_one]
      nlinarith
  have hmod : 256 * gammaHalf P + (58 * ((P + 3) / 4) + 256) * 1 + 1 ≤ 58 * 1 * P := by
    have h4 : (P + 3) / 4 * 4 ≤ P + 3 := Nat.div_mul_le_self _ _
    have h5 : gammaHalf P ≤ 16 * j + i := by rw [hG]; exact Nat.sub_le _ _
    linarith
  exact cfgH1_sharp_whp_of (κ := 16 * j + i) (m := 16 * j + i + 1) (by omega)
    (by omega) hκ hmod (y := 3 / 4) (ρ := 31 / 32) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (sign_three_quarters hq) hε

/-! ### The structure and the gap -/

/-- **The structure at one sample of the configuration model**, with a free local deficit constant,
from
the model event, local deficit and map bound (`srHardStructure2_cfgF`). -/
theorem srHardStructure3_cfgF {γ μn : ℕ} {ω : CSample P N} (hP : 1 ≤ P) (h : CfgModel P N ω)
    (hN : 75 * (108 * P) ^ 3 ≤ N) (hR : 2 * P * shellS P ≤ bigR P N (2 * P * shellS P + 1))
    (h1 : LocalDeficit (cfgF ω) γ 1 (deficitRadius P N))
    (h2 : MapBound (cfgF ω) μn 2 (deficitRadius P N)) : NearRegularStructure P (P - 2) N γ μn
      (cfgF ω) where
  unsat := h.unsat
  supp3 := cfgF_supp3 ω
  deg := cfgF_deg ω
  bal := fun x b => by have := cfgF_bal2 (h.noExcess hP hR) x b; omega
  ls := cfgF_ls ω
  sparse := cfgF_sparse h.eS hR (Nat.lt_succ_self _)
  exp53 := fun E hE hne hc =>
    cfgF_exp53 h.e3 E hE hne (hc.trans (le_bigR_of_le hP (sparseR_small hN)))
  expD := cfgF_expD h.eD
  h1 := h1
  h2 := h2

/-- **The structure with high probability, from local deficit at `γ` and map bound at `μn`.** -/
theorem cfgStruct3Whp_of_h12 {γ μn : ℕ} (hP : 8 ≤ P)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, uniformProbability (fun ω : CSample P N =>
      ¬ LocalDeficit (cfgF ω) γ 1 (deficitRadius P N)) ≤ ε)
    (h2 : RegularMapBoundWhp P μn) : CfgStruct3Whp P γ μn := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [cfgModel_whp hP hε3, h1 _ hε3, h2 _ hε3,
    eventually_ge_atTop (75 * (108 * P) ^ 3),
    eventually_le_bigR (P := P) (by omega) (2 * P * shellS P + 1) (2 * P * shellS P)]
    with N hM h1N h2N hN hR
  have k1 := RandomCNF.uniformProbability_and_ge (fun ω : CSample P N => CfgModel P N ω)
    (fun ω : CSample P N => LocalDeficit (cfgF ω) γ 1 (deficitRadius P N) ∧
      MapBound (cfgF ω) μn 2 (deficitRadius P N))
  have k2 := RandomCNF.uniformProbability_and_ge
    (fun ω : CSample P N => LocalDeficit (cfgF ω) γ 1 (deficitRadius P N))
    (fun ω : CSample P N => MapBound (cfgF ω) μn 2 (deficitRadius P N))
  have k3 := uniformProbability_not (fun ω : CSample P N =>
    LocalDeficit (cfgF ω) γ 1 (deficitRadius P N) ∧ MapBound (cfgF ω) μn 2 (deficitRadius P N))
  have hmono : uniformProbability (fun ω : CSample P N => CfgModel P N ω ∧
      (LocalDeficit (cfgF ω) γ 1 (deficitRadius P N) ∧
        MapBound (cfgF ω) μn 2 (deficitRadius P N))) ≤
      uniformProbability (fun ω : CSample P N =>
        NearRegularStructure P (P - 2) N γ μn (cfgF ω)) :=
    uniformProbability_mono fun ω h =>
      srHardStructure3_cfgF (by omega) h.1 hN hR h.2.1 h.2.2
  linarith

/-- `P + 10 ≤ 16 · gammaHalf P` for `P ≥ 4304`. -/
theorem gammaHalf_gap (hP : 4304 ≤ P) : P + 10 ≤ 16 * gammaHalf P := by
  have hG : gammaHalf P = 16 * (((2 * P) / 3 - 404) / 145) +
      (((2 * P) / 3 - 404) % 145) / 10 - 1 := rfl
  rw [hG]
  generalize hj : ((2 * P) / 3 - 404) / 145 = j
  generalize hi : (((2 * P) / 3 - 404) % 145) / 10 = i
  have hi14 : i ≤ 14 := by omega
  have hj0 : 17 ≤ j := by omega
  omega

/-- `4P + 48 ≤ shellJs P` for `P ≥ 4304`. -/
theorem shellJs_ge_half (hP : 4304 ≤ P) : 4 * P + 48 ≤ shellJs P := by
  have hG : gammaClose P = 21 * (((2 * P) / 3 - 1018) / 176) +
      5 * ((((2 * P) / 3 - 1018) % 176) / 42) - 1 := rfl
  unfold shellJs
  rw [hG]
  generalize hj : ((2 * P) / 3 - 1018) / 176 = j
  generalize hi : (((2 * P) / 3 - 1018) % 176) / 42 = i
  have hi4 : i ≤ 4 := by omega
  have hj0 : 10 ≤ j := by omega
  omega

/-- **The gap of at `γ = gammaHalf P`, `μ = P + 8`, for `P ≥ 4304`.** -/
theorem gapJ_half (hP : 4304 ≤ P) :
    (shellJs P + 8) * (P + 8) + 16 ≤ 16 * gammaHalf P * shellJs P := by
  have ha := gammaHalf_gap hP
  have hb := shellJs_ge_half hP
  calc (shellJs P + 8) * (P + 8) + 16 = shellJs P * (P + 8) + (8 * P + 80) := by ring
    _ ≤ shellJs P * (P + 8) + 2 * shellJs P := by omega
    _ = (P + 10) * shellJs P := by ring
    _ ≤ 16 * gammaHalf P * shellJs P := Nat.mul_le_mul_right _ ha

/-- **The structure of the configuration model holds with high probability for
`P ≥ 4304`**, with `γ = gammaHalf P` and `μn = P + 8`. -/
theorem cfgStruct3Whp_4304 (hP : 4304 ≤ P) : CfgStruct3Whp P (gammaHalf P) (P + 8) :=
  cfgStruct3Whp_of_h12 (by omega) (fun _ hε => regular_localDeficit_whp (by omega) hε)
    (regular_clauses_onto_clauses_whp (by omega))

end Regular

end Redundancy

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse Redundancy.Cnf.Critical.Sparse
open Regular RandomClauses.FixedClauseThreshold Redundancy.KeepInput
open Finset Filter

variable {P N : ℕ}

open Classical in
/-- The same for the set of clause sets (`CNFGood`), `P ≥ 4304`. -/
theorem bussThapen_uniform_simpleRegularCNF_lowerBounds_4304 (hP : 4304 ≤ P) {K : ℕ}
    (hK : Critical.Sparse.shellK P ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G =>
          CNFGood (Critical.Sparse.restrBK P N K) G).card : ℝ) :=
  bussThapen_uniform_simpleRegularCNF_lowerBounds_of (by omega) hK (gapJ_half hP)
      (cfgStruct3Whp_4304 hP) hε

end Redundancy.Systems
