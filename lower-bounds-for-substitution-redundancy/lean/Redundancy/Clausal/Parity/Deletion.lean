import Redundancy.Xor.Expansion
import Redundancy.Clausal.Faces

/-!
# Upper bounds with deletion, on clauses

Every step of the library's deletion systems is a genuine step of Buss and Thapen's DRAT⁻, so short
or narrow runs of the library give refutations of the same size on clauses. Used for Theorems 6 and
7.
-/

namespace Redundancy.Clausal.Parity

open Finset Clausal

variable {n : ℕ}

/-! ### Unit resolution -/

/-! ### Sieve steps are RUP -/

/-! ### RAT lines are RAT clauses -/

/-! ### The current set -/

theorem pats_image_clauseOf (G : Finset (Pattern n)) : pats (G.image clauseOf) = G := by
  ext P
  rw [mem_pats, Finset.mem_image]
  exact ⟨fun ⟨Q, hQ, e⟩ => clauseOf_injective e ▸ hQ, fun h => ⟨P, h, rfl⟩⟩

theorem image_clauseOf_taut (G : Finset (Pattern n)) :
    ∀ D ∈ G.image clauseOf, ¬ Taut D := by
  intro D hD
  obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hD
  exact not_tautology_clauseOf P

open Classical in
theorem image_clauseOf_pats (F : CNF n) :
    (pats F).image clauseOf = F \ F.filter Taut := by
  ext C
  simp only [Finset.mem_image, mem_pats, Finset.mem_sdiff, Finset.mem_filter, not_and]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨hP, fun _ => not_tautology_clauseOf P⟩
  · rintro ⟨hC, ht⟩
    exact ⟨patOf C (ht hC), by rwa [clauseOf_patOf], clauseOf_patOf C _⟩

/-! ### Deleting the tautologies of `F` -/

/-! ### `DelZone` is DRAT -/

end Redundancy.Clausal.Parity
