import Redundancy.Cnf.MapBound.CoveredHeavy

/-!
# The obstruction bound for every witness

Shells around a line, a pigeonhole over them, and the obstruction bound from the local deficit and
the map bound for every witness. Used for Theorem 2.
-/

/-! ## `ObstrBound` without `FewCovered` -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Shells -/

/-! ### Disjoint boundaries and the pigeonhole -/

/-! ### Corners near a member -/

/-! ### `ObstrBound` -/

/-- Exceptional clauses meet the moved set, so there are at most `Δ |M|` of them. -/
theorem card_excSet_le_deg {F : Finset (Pattern n)} {Δ : ℕ}
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ) (σ : LitSubst n) :
    (excSet F σ).card ≤ Δ * (nrMovedSet σ).card := by
  classical
  refine (card_le_card fun Q hQ => ?_).trans (card_filter_meet_le hdeg _)
  obtain ⟨hQF, hnok⟩ := mem_excSet.mp hQ
  refine mem_filter.mpr ⟨hQF, fun hd => hnok (Or.inr (Or.inr ⟨Q, hQF, fun ib hib => ?_⟩))⟩
  have hx : ib.1 ∉ nrMovedSet σ := disjoint_left.mp hd
    ((Pattern.mem_support_iff Q _).mpr ⟨ib.2, hib⟩)
  have hσ : σ ib.1 = .inr (ib.1, false) := by
    by_contra h
    exact hx (mem_nrMovedSet.mpr h)
  exact mem_biUnion.mpr ⟨ib, hib, by simp [hσ, LitSubst.litPull]⟩

end Cnf

end Redundancy
