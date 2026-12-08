import Redundancy.OtherSystems.PCDegreeLowerBound
import Redundancy.OtherSystems.StandardMonomials
import Redundancy.Deletion.DRATRepairMaps

/-!
# Indicators of points

The indicator of a point of the cube as a product of literals, and the span of a monomial by such
indicators and lower-degree monomials. Used for `LowDegreeProxies.lean`.
-/

namespace Redundancy

namespace DegreeCover

open Finset DRATNonlin PolyCalc ARLowerBound DegreeSize

variable {n : ℕ} {K : Type*} [Field K]

/-- The indicator of an assignment of `X`. -/
def ptLits (X : Finset (Fin n)) (u : Vertex n) : Finset (Fin n × Bool) :=
  X.image fun i => (i, u i)

theorem card_ptLits_le (X : Finset (Fin n)) (u : Vertex n) : (ptLits X u).card ≤ X.card :=
  card_image_le

theorem lits_ptLits (X : Finset (Fin n)) (u v : Vertex n) :
    lits K (ptLits X u) v = if ∀ i ∈ X, v i = u i then 1 else 0 := by
  unfold lits ptLits
  refine if_congr ⟨fun h i hi => h (i, u i) (mem_image_of_mem _ hi), fun h ib hib => ?_⟩ rfl rfl
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hib
  exact h i hi

/-- Splitting on one switch. -/
theorem lits_ptLits_update {X : Finset (Fin n)} {i : Fin n} (hi : i ∈ X) (u : Vertex n) :
    lits K (ptLits X (Function.update u i true)) + lits K (ptLits X (Function.update u i false)) =
      lits K (ptLits (X.erase i) u) := by
  funext v
  rw [Pi.add_apply, lits_ptLits, lits_ptLits, lits_ptLits]
  have key : ∀ b : Bool, (∀ j ∈ X, v j = Function.update u i b j) ↔
      (v i = b ∧ ∀ j ∈ X.erase i, v j = u j) := by
    intro b
    constructor
    · intro h
      refine ⟨by simpa using h i hi, fun j hj => ?_⟩
      have := h j (mem_of_mem_erase hj)
      rwa [Function.update_of_ne (ne_of_mem_erase hj)] at this
    · rintro ⟨h1, h2⟩ j hj
      by_cases hji : j = i
      · subst hji
        simpa using h1
      · rw [Function.update_of_ne hji]
        exact h2 j (mem_erase.mpr ⟨hji, hj⟩)
  rw [if_congr (key true) rfl rfl, if_congr (key false) rfl rfl]
  by_cases h2 : ∀ j ∈ X.erase i, v j = u j
  · cases hv : v i
    · rw [if_neg (fun h => Bool.noConfusion h.1), if_pos ⟨rfl, h2⟩, if_pos h2, zero_add]
    · rw [if_pos ⟨rfl, h2⟩, if_neg (fun h => Bool.noConfusion h.1), if_pos h2, add_zero]
  · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2), if_neg h2, add_zero]

/-- **The monomial `x_X` is, up to degree `< |X|`, a multiple of the indicator of any assignment
of `X`.** -/
theorem mono_mem_span_ptLits (X : Finset (Fin n)) (u : Vertex n) :
    mono K X ∈ Submodule.span K {lits K (ptLits X u)} ⊔ degSub K n (X.card - 1) := by
  classical
  induction hk : (X.filter fun i => u i = false).card generalizing u with
  | zero =>
    refine Submodule.mem_sup_left (Submodule.subset_span ?_)
    rw [Set.mem_singleton_iff, mono_eq_lits]
    congr 1
    unfold ptLits
    refine image_congr fun i hi => ?_
    have : i ∉ X.filter fun i => u i = false := by
      rw [card_eq_zero.mp hk]
      exact notMem_empty i
    have hui : u i = true := by
      cases h : u i
      · exact absurd (mem_filter.mpr ⟨hi, h⟩) this
      · rfl
    rw [hui]
  | succ k ih =>
    have hpos : 0 < (X.filter fun i => u i = false).card := by omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    obtain ⟨hiX, hui⟩ := mem_filter.mp hi
    set u' := Function.update u i true with hu'
    have hcard : (X.filter fun j => u' j = false).card = k := by
      have : (X.filter fun j => u' j = false) = (X.filter fun j => u j = false).erase i := by
        ext j
        rw [mem_filter, mem_erase, mem_filter]
        by_cases hji : j = i
        · subst hji
          simp [hu']
        · rw [hu', Function.update_of_ne hji]
          tauto
      rw [this, card_erase_of_mem hi]
      omega
    have h1 := ih u' hcard
    have hu0 : Function.update u i false = u := by
      rw [← hui]
      exact Function.update_eq_self i u
    have hsplit := lits_ptLits_update (K := K) hiX u
    rw [hu0] at hsplit
    have hdeg : lits K (ptLits (X.erase i) u) ∈ degSub K n (X.card - 1) := by
      refine degLE_iff_mem_degSub.mp (degLE_lits ?_)
      refine (card_ptLits_le _ _).trans ?_
      rw [card_erase_of_mem hiX]
    have hle : Submodule.span K {lits K (ptLits X u')} ≤
        Submodule.span K {lits K (ptLits X u)} ⊔ degSub K n (X.card - 1) := by
      rw [Submodule.span_singleton_le_iff_mem]
      have e : lits K (ptLits X u') = -lits K (ptLits X u) + lits K (ptLits (X.erase i) u) := by
        rw [← hsplit]
        abel
      rw [e]
      exact Submodule.add_mem_sup
        (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))) hdeg
    exact (sup_le hle le_sup_right) h1

end DegreeCover

end Redundancy
