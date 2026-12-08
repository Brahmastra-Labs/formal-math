import Redundancy.Foundations.Resolution

/-!
# Case splits by sunflowers

A sparsification step splits a family with a sunflower into a core and its petals, and both branches
are refuted by extended resolution. Used for Corollary 8.
-/

namespace Redundancy

variable {n N M : ℕ}

/-! ### Gluing a context face -/

/-! ### Definitions on a bigger cube -/

theorem lift_mem_defBlankets (φ : Fin M ↪ Fin N) {z a b : Fin M} {g : Bool → Bool → Bool}
    {P : Pattern M} (hP : P ∈ defBlankets z a b g) :
    P.lift φ ∈ defBlankets (φ z) (φ a) (φ b) g := by
  classical
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
  have hv' : v z ≠ g (v a) (v b) := (Finset.mem_filter.mp hv).2
  let w : Vertex N := Function.extend φ v fun _ => false
  have hw : ∀ i, w (φ i) = v i := fun i => φ.injective.extend_apply v _ i
  have heq : (Pattern.slice {z, a, b} v).lift φ = Pattern.slice {φ z, φ a, φ b} w := by
    apply Pattern.eq_of_fixed_eq
    ext ⟨j, c⟩
    show (j, c) ∈ (Pattern.slice {z, a, b} v).fixed.image (fun ib => (φ ib.1, ib.2)) ↔ _
    rw [Finset.mem_image, Pattern.mem_slice_fixed]
    constructor
    · rintro ⟨⟨i, c'⟩, hi, he⟩
      rw [Pattern.mem_slice_fixed] at hi
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, by rw [hw]; exact hi.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi.1 with rfl | rfl | rfl <;> simp
    · rintro ⟨hj, hc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      have : ∃ i ∈ ({z, a, b} : Finset (Fin M)), φ i = j := by
        rcases hj with rfl | rfl | rfl <;> simp
      obtain ⟨i, hi, rfl⟩ := this
      refine ⟨(i, c), ?_, rfl⟩
      rw [Pattern.mem_slice_fixed]
      exact ⟨hi, by rw [← hw]; exact hc⟩
  rw [heq]
  exact mem_defBlankets_of_ne (by rw [hw, hw, hw]; exact hv')

/-! ### Replaying a run along an embedding, under a context -/

/-! ### Local completeness of the sieve, with control of the variables used -/

/-! ### Refuting under a context -/

end Redundancy
