import Redundancy.Clausal.Faces

/-!
# DRAT⁻ derivations with repair maps on clauses

Placing the library's DRAT⁻ derivations with repair maps inside DRAT⁻ on clauses, in both
directions. Used for Theorem 3.
-/

namespace Redundancy.Clausal.Parity

open Finset Clausal

variable {n : ℕ}

/-! ### Faces of a changing set of clauses -/

theorem pats_insert {Γ : CNF n} {C : Clause n} (h : ¬ Taut C) :
    pats (insert C Γ) = insert (patOf C h) (pats Γ) := by
  ext Q
  rw [mem_pats, Finset.mem_insert, Finset.mem_insert, mem_pats]
  refine or_congr_left ⟨fun e => clauseOf_injective (by rw [e, clauseOf_patOf]), fun e => ?_⟩
  rw [e, clauseOf_patOf]

theorem pats_erase {Γ : CNF n} {C : Clause n} (h : ¬ Taut C) :
    pats (Γ.erase C) = (pats Γ).erase (patOf C h) := by
  ext Q
  rw [mem_pats, Finset.mem_erase, Finset.mem_erase, mem_pats]
  refine and_congr_left fun _ => not_congr ⟨fun e => clauseOf_injective (by rw [e, clauseOf_patOf]),
    fun e => ?_⟩
  rw [e, clauseOf_patOf]

theorem pats_erase_taut {Γ : CNF n} {C : Clause n} (h : Taut C) :
    pats (Γ.erase C) = pats Γ := by
  ext Q
  rw [mem_pats, Finset.mem_erase, mem_pats]
  exact ⟨fun h' => h'.2, fun h' => ⟨fun e => not_tautology_clauseOf Q (e ▸ h), h'⟩⟩

/-! ### The formula is kept -/

/-! ### Repair maps -/

/-! ### Placing `DRATRepair` -/

end Redundancy.Clausal.Parity
