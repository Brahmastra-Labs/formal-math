import Redundancy.Models.Regular.ConfigurationExpansion
import Redundancy.Models.Regular.ConfigurationUnsat
import Redundancy.Cnf.MapBound.HeavyFinal

/-!
# The configuration model: the structural event

The structural event (three expansions and unsatisfiability) holds with high probability and gives
every field of the structure used by the lower bound. Used for Theorem 2.
-/

/-! ## The model fields of the configuration model, and the conditional lower bound

* `CfgModel P N ω`: `(2 − 1/d)` expansion of the supports up to `3N / (108P)^d` at
  `d = 3`, `d = 4P + 1`, `d = 2P · shellS P + 1`, and `cfgF ω` unsatisfiable.
  `cfgModel_whp`: probability `→ 1` for `P ≥ 8`.
* `RegularLocalDeficitWhp P`, `RegularMapBoundWhp P μn`: the two statements that remain open for
  this model. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-- **The model event of the configuration model.** -/
structure CfgModel (P N : ℕ) (ω : CSample P N) : Prop where
  e3 : CExpD ω (bigR P N 3) 3
  eD : CExpD ω (bigR P N (4 * P + 1)) (4 * P + 1)
  eS : CExpD ω (bigR P N (2 * P * shellS P + 1)) (2 * P * shellS P + 1)
  unsat : ¬ SatF (cfgF ω) ∅

/-- **The model event holds with high probability** (`P ≥ 8`). -/
theorem cfgModel_whp (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    uniformProbability (fun ω : CSample P N => ¬ CfgModel P N ω) ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [regular_expansion_whp (P := P) (by omega) (d := 3) (by omega) hε4,
    regular_expansion_whp (P := P) (by omega) (d := 4 * P + 1) (by omega) hε4,
    regular_expansion_whp (P := P) (by omega) (d := 2 * P * shellS P + 1) (by omega) hε4,
    regular_unsat_whp hP hε4] with N h3 hD hS hU
  have hm : uniformProbability (fun ω : CSample P N => ¬ CfgModel P N ω) ≤
      uniformProbability (fun ω : CSample P N =>
        (¬ CExpD ω (bigR P N 3) 3 ∨ ¬ CExpD ω (bigR P N (4 * P + 1)) (4 * P + 1)) ∨
        (¬ CExpD ω (bigR P N (2 * P * shellS P + 1)) (2 * P * shellS P + 1) ∨
          SatF (cfgF ω) ∅)) :=
    uniformProbability_mono fun ω hω => by
      by_contra hc
      push Not at hc
      exact hω ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩
  have a1 := prob_or_le
    (fun ω : CSample P N =>
      ¬ CExpD ω (bigR P N 3) 3 ∨ ¬ CExpD ω (bigR P N (4 * P + 1)) (4 * P + 1))
    (fun ω : CSample P N =>
      ¬ CExpD ω (bigR P N (2 * P * shellS P + 1)) (2 * P * shellS P + 1) ∨ SatF (cfgF ω) ∅)
  have a2 := prob_or_le (fun ω : CSample P N => ¬ CExpD ω (bigR P N 3) 3)
    (fun ω : CSample P N => ¬ CExpD ω (bigR P N (4 * P + 1)) (4 * P + 1))
  have a3 := prob_or_le
    (fun ω : CSample P N => ¬ CExpD ω (bigR P N (2 * P * shellS P + 1)) (2 * P * shellS P + 1))
    (fun ω : CSample P N => SatF (cfgF ω) ∅)
  linarith

theorem shellS_ge (P : ℕ) (hP : 1 ≤ P) : 4 ≤ shellS P := by
  unfold shellS bcDupC
  have : 1 ≤ (4 * P + 1) * (3 * (2 * P) + 3) := Nat.mul_pos (by omega) (by omega)
  omega

/-- No excess at a sample of the model event, once the radius is at least `2P · shellS P`. -/
theorem CfgModel.noExcess {ω : CSample P N} (h : CfgModel P N ω) (hP : 1 ≤ P)
    (hR : 2 * P * shellS P ≤ bigR P N (2 * P * shellS P + 1)) : CNoExcess ω := by
  have h4 := shellS_ge P hP
  have h8 : 8 ≤ 2 * P * shellS P := by nlinarith
  exact cnoExcess_of_expD h.eS (h8.trans hR) (by omega)

/-- **map bound for the configuration model, with high probability** . -/
def RegularMapBoundWhp (P μn : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, uniformProbability (fun ω : CSample P N =>
    ¬ MapBound (cfgF ω) μn 2 (deficitRadius P N)) ≤ ε

end Regular

end Redundancy
