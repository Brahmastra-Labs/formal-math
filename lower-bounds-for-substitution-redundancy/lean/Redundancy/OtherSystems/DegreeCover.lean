import Redundancy.OtherSystems.DegreeCoverPoints
import Redundancy.Deletion.DRATRepairMaps
import Redundancy.OtherSystems.PCDegreeLowerBound
import Redundancy.OtherSystems.StandardMonomials

/-!
# The degree of a pattern

The indicator of the points of a pattern has degree equal to the number of its fixed variables
(`not_degLE_lits_fixed`). Used for `LowDegreeProxies.lean`.
-/

namespace Redundancy

namespace DRATNonlin

open Finset XorExpansion Cnf NearAutomorphism XorRigidity

variable {n : ℕ} {K : Type*} [Field K]

theorem lits_fixed (A : Pattern n) (v : Vertex n) :
    lits K A.fixed v = if A.Covers v then 1 else 0 := rfl

end DRATNonlin

end Redundancy

namespace Redundancy

namespace DegreeCover

open Finset DRATNonlin PolyCalc ARLowerBound DegreeSize DegreeCover

variable {n : ℕ} {K : Type*} [Field K]

/-- A vertex covered by a face. -/
def pt (P : Pattern n) : Vertex n := fun i => decide ((i, true) ∈ P.fixed)

theorem covers_pt (P : Pattern n) : P.Covers (pt P) := by
  rintro ⟨i, b⟩ hib
  cases b
  · have h : (i, true) ∉ P.fixed := fun h => P.consistent i ⟨h, hib⟩
    exact decide_eq_false h
  · exact decide_eq_true hib

/-- A face covers exactly the vertices that agree, on its support, with one vertex it covers. -/
theorem covers_iff_agree {P : Pattern n} {u : Vertex n} (hu : P.Covers u) (v : Vertex n) :
    P.Covers v ↔ ∀ i ∈ P.support, v i = u i := by
  constructor
  · intro hv i hi
    obtain ⟨b, hb⟩ := (P.mem_support_iff i).1 hi
    rw [hv (i, b) hb, hu (i, b) hb]
  · intro h ib hib
    have hmem : ib.1 ∈ P.support := (P.mem_support_iff ib.1).2 ⟨ib.2, hib⟩
    rw [h _ hmem]
    exact hu ib hib

theorem lits_fixed_eq_ptLits {P : Pattern n} {u : Vertex n} (hu : P.Covers u) :
    lits K P.fixed = lits K (ptLits P.support u) := by
  funext v
  rw [lits_fixed, lits_ptLits]
  exact if_congr (covers_iff_agree hu v) rfl rfl

/-- A monomial of degree `≤ k` is on at most `k` switches. -/
theorem card_le_of_mono_mem_degSub {S : Finset (Fin n)} {k : ℕ}
    (h : mono K S ∈ degSub K n k) : S.card ≤ k := by
  by_contra hS
  exact (linearIndependent_mono (K := K) (n := n)).notMem_span_image
    (s := {T : Finset (Fin n) | T.card ≤ k}) hS h

/-- **The indicator of a face of width `d` has degree exactly `d`.** -/
theorem not_degLE_lits_fixed (P : Pattern n) {d : ℕ} (hd : d < P.support.card) :
    ¬ DegLE K d (lits K P.fixed) := by
  intro h
  rw [lits_fixed_eq_ptLits (covers_pt P)] at h
  have h1 := mono_mem_span_ptLits (K := K) P.support (pt P)
  have h2 : Submodule.span K {lits K (ptLits P.support (pt P))} ≤
      degSub K n (P.support.card - 1) := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact degSub_mono (by omega) (degLE_iff_mem_degSub.mp h)
  have h3 : mono K P.support ∈ degSub K n (P.support.card - 1) := (sup_le h2 le_rfl) h1
  have h4 := card_le_of_mono_mem_degSub h3
  omega

end DegreeCover

end Redundancy
