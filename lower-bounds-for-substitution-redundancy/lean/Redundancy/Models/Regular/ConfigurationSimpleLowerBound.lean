import Redundancy.Foundations.RandomClauses.Replacement
import Redundancy.Models.Regular.ConfigurationExpansion
import Redundancy.Models.Regular.ConfigurationSimple

/-!
# The configuration model conditioned on simplicity

The SR⁻ lower bound for the formula of the configuration model conditioned on having no short
configuration. Used for Theorem 2.
-/

/-! ## The lower bound on the configuration model conditioned on simplicity

**The conditioned model.** The uniform distribution on the samples `ω : CSample P N` (bijections
from the `6PN` slots to the `6PN` literal copies) with `CSimple ω`: no clause repeats a
variable, no two clauses share two variables, there is no 3-cycle and no 4-cycle of clauses
(). The formula is the **raw** formula `cfgRaw ω`: all `2PN` clauses, nothing deleted. On
`CSimple` it has exactly `2PN` distinct clauses of three distinct variables
(`card_cfgRaw_of_simple`) and every literal occurs in exactly `P` of them
(`cfgRaw_signDeg_of_simple`).

* `simple_transfer`: the general transfer, from any `c > 0` with `CSimpleLB P c`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold Redundancy.Cnf.ConfigurationLocalLemma

variable {P N : ℕ}

/-! ### The raw formula of a simple sample is regular -/

/-- **A simple sample has `2PN` distinct clauses.** -/
theorem card_cfgRaw_of_simple {ω : CSample P N} (h : CSimple ω) :
    (cfgRaw ω).card = 2 * P * N := by
  classical
  have hk : ∀ k : Fin (2 * P * N), k ∉ cdeleted ω := fun k => by
    rw [show cdeleted ω = ∅ from h]; simp
  unfold cfgRaw
  rw [card_image_of_injective _ fun k k' hkk => cclause_inj_kept (hk k) (hk k') hkk,
    card_univ, Fintype.card_fin]

theorem card_fixed_cclause_of_simple {ω : CSample P N} (h : CSimple ω)
    (t : Fin (2 * P * N)) : (cclause ω t).fixed.card = 3 := by
  classical
  have hinj := cvar_injective_of_simple h t
  simp only [cclause, dif_pos hinj]
  have hinj2 : Function.Injective fun c : Fin 3 => (cvar ω t c, csgn ω t c) :=
    fun c c' hcc => hinj (Prod.ext_iff.mp hcc).1
  rw [card_image_of_injective _ hinj2, card_univ, Fintype.card_fin]

/-- **In a simple sample every literal occurs in exactly `P` clauses of the raw formula.** -/
theorem cfgRaw_signDeg_of_simple {ω : CSample P N} (h : CSimple ω) (x : Fin (N * 3))
    (b : Bool) : ((cfgRaw ω).filter fun Q => (x, b) ∈ Q.fixed).card = P := by
  classical
  have hle : ∀ l : Fin (N * 3) × Bool,
      ((cfgRaw ω).filter fun Q => l ∈ Q.fixed).card ≤ P := by
    intro l
    rw [← cfgF_eq_cfgRaw h]
    exact cfgF_signDeg ω l.1 l.2
  have hfix : ∀ Q ∈ cfgRaw ω, Q.fixed.card = 3 := by
    intro Q hQ
    unfold cfgRaw at hQ
    obtain ⟨t, -, rfl⟩ := mem_image.mp hQ
    exact card_fixed_cclause_of_simple h t
  have hsum : ∑ l : Fin (N * 3) × Bool, ((cfgRaw ω).filter fun Q => l ∈ Q.fixed).card =
      ∑ Q ∈ cfgRaw ω, Q.fixed.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    simp
  by_contra hne
  have hlt := lt_of_le_of_ne (hle (x, b)) hne
  have hs := Finset.sum_lt_sum (fun l _ => hle l) ⟨(x, b), mem_univ _, hlt⟩
  rw [hsum, sum_const_nat hfix, card_cfgRaw_of_simple h, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at hs
  have e : 2 * P * N * 3 = N * 3 * 2 * P := by ring
  omega

/-! ### The transfer -/

/-- **Transfer to the conditioned model.** If simple samples have probability at least
`c > 0`, an event `G` of probability `→ 1` implies an event `G'` on the simple samples, then
`G'` fails on at most an `ε` fraction of the simple samples. -/
theorem simple_transfer {c : ℝ} (hc : 0 < c) (hLB : CSimpleLB P c)
    (G G' : ∀ N : ℕ, CSample P N → Prop)
    (hG : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 1 - ε ≤ uniformProbability (G N))
    (hGG : ∀ (N : ℕ) (ω : CSample P N), CSimple ω → G N ω → G' N ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      uniformProbability (fun ω : CSample P N => ¬ G' N ω ∧ CSimple ω) ≤
        ε * uniformProbability (fun ω : CSample P N => CSimple ω) := by
  filter_upwards [hG (ε * c) (mul_pos hε hc), hLB] with N h1 h2
  have h3 : uniformProbability (fun ω : CSample P N => ¬ G' N ω ∧ CSimple ω) ≤
      uniformProbability (fun ω : CSample P N => ¬ G N ω) :=
    uniformProbability_mono fun ω hω hg => hω.1 (hGG N ω hω.2 hg)
  rw [uniformProbability_not] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 hε.le
  linarith

/-! ### The lower bound -/

end Regular

end Redundancy

