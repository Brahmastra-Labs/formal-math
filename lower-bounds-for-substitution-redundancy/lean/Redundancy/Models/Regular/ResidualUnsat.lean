import Redundancy.Models.Regular.ConfigurationUnsat

/-!
# Satisfying the residual formula

For a configuration of the regular model and a set `U` of variables: an assignment that satisfies
every clause avoiding `U` has no monochromatic clause outside `U`. Serves the discussion after
Theorem 4.
-/

namespace Redundancy

namespace RandomClauses

namespace FixedClauseThreshold

open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

theorem uniformProbability_nonneg {α : Type*} [Fintype α] (p : α → Prop) :
    0 ≤ uniformProbability p := by
  unfold uniformProbability
  positivity

end

end FixedClauseThreshold

end RandomClauses

end Redundancy

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Cnf.Sparse

variable {P N : ℕ}

/-- A monochromatic kept configuration clause is an actual clause of the
residual whenever its three variables avoid `U`, and it is falsified by the
corner defining monochromaticity. -/
theorem cmono_mem_cfgResidual_and_covers {ω : CSample P N}
    (U : Finset (Fin (N * 3))) (v : Vertex (N * 3))
    {t : Fin (2 * P * N)} (ht : t ∉ cdeleted ω)
    (hout : Disjoint (cclause ω t).support U) (hmono : CMono ω v t) :
    cclause ω t ∈ (cfgF ω).filter (fun Q => Disjoint Q.support U) ∧
      (cclause ω t).Covers v := by
  constructor
  · exact mem_filter.mpr ⟨mem_cfgF.mpr ⟨t, ht, rfl⟩, hout⟩
  · intro xb hxb
    simp only [cclause, dif_pos (cvar_injective_of_kept ht), mem_image, mem_univ, true_and] at hxb
    obtain ⟨c, rfl⟩ := hxb
    have hc := congrFun hmono c
    simp only [cpat, cbadSet, decide_eq_true_eq, mem_filter, mem_univ, true_and] at hc
    exact hc.symm

/-- **Residual-satisfiability bridge.**  If the formula remaining outside `U`
is satisfiable, one of its satisfying corners has no monochromatic kept clause
whose support is disjoint from `U`.

This is the exact deterministic premise required before applying a union bound
over pairs `(U, v)` in the configuration model. -/
theorem sat_cfgResidual_witness_no_outside_mono (ω : CSample P N)
    (U : Finset (Fin (N * 3)))
    (hsat : SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅) :
    ∃ v : Vertex (N * 3), ∀ t : Fin (2 * P * N), t ∉ cdeleted ω →
      Disjoint (cclause ω t).support U → ¬ CMono ω v t := by
  obtain ⟨v, -, hsat⟩ := hsat
  refine ⟨v, fun t ht hout hmono => ?_⟩
  obtain ⟨hmem, hcov⟩ := cmono_mem_cfgResidual_and_covers U v ht hout hmono
  exact hsat _ hmem hcov

end Regular

end Redundancy
