import Redundancy.Spare.FreshHybrid

/-!
# Gluing refutations of slices

Gluing SR⁻ refutations of the slices of a formula, and the lower bound for SR⁻ with definitions over
a small reserved set of variables. Background for Theorem 9.
-/

/-! ## Gluing SR⁻ refutations of slices

Fix a set `V` of variables and a value `a` on `V`; write `ρ = slice V a`. -/

namespace Redundancy

namespace FreshNames

open Finset FreshVariables

variable {n : ℕ}

/-! ### Gluing a slice onto a derivation -/

theorem kills_mono {σ : LitSubst n} {s t : Finset (Fin n × Bool)} (h : σ.Kills s) (hst : s ⊆ t) :
    σ.Kills t := by
  obtain ⟨ib, hib, h⟩ := h
  exact ⟨ib, hst hib, h⟩

theorem pull_mono (σ : LitSubst n) {s t : Finset (Fin n × Bool)} (hst : s ⊆ t) :
    σ.pull s ⊆ σ.pull t := by
  intro jb hjb
  obtain ⟨ib, hib, hmem⟩ := mem_biUnion.mp hjb
  exact mem_biUnion.mpr ⟨ib, hst hib, hmem⟩

/-! ### The decision tree for SR⁻ -/

/-! ### Hybrid derivations with reserved inputs -/

variable {N : ℕ}

end FreshNames

end Redundancy
