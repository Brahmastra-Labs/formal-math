import Redundancy.OtherSystems.BCLower
import Redundancy.Deletion.EliminationLowerBound
import Redundancy.Systems.DeletionChecked

/-!
# The cost of freeing names in DRAT⁻

A DRAT⁻ derivation that reaches an unsatisfiable family with many unread variables, and the bounds
around this cost. Used for Theorem 7.
-/

/-! ## Freeing cost

* **Davis–Putnam upper bounds.** -/

namespace Redundancy

namespace FreeCost

open Finset DeletionLemmas DeletionLowerBound Cnf

variable {n : ℕ}

/-- The variables of `X` are read by no face of `G`. -/
def Unread (G : Finset (Pattern n)) (X : Finset (Fin n)) : Prop :=
  ∀ P ∈ G, ∀ x ∈ X, x ∉ P.support

/-! ### The lower side: freeing is never harder than refuting -/

/-- A deletion derivation adds at most one face per step. -/
theorem DelChecked.card_le {S : Pattern n → LitSubst n → Prop} {base G : Finset (Pattern n)}
    {k : ℕ} (h : DelChecked S base G k) : G.card ≤ base.card + k := by
  induction h with
  | start => simp
  | sieve _ _ ih => exact (card_insert_le _ _).trans (by omega)
  | subst _ _ _ _ ih => exact (card_insert_le _ _).trans (by omega)
  | del P _ ih => exact (card_erase_le).trans (by omega)

/-! ### The upper side -/

/-! ### Davis–Putnam upper bounds -/

theorem card_elimFamily_le (G : Finset (Pattern n)) (x : Fin n) :
    (elimFamily G x).card ≤ G.card + G.card * G.card := by
  unfold elimFamily
  refine (card_union_le _ _).trans (Nat.add_le_add (card_filter_le _ _) ?_)
  have hr : (readBy G x).card ≤ G.card := card_filter_le _ _
  exact (card_resolvents_le G x).trans (Nat.mul_le_mul hr hr)

/-- Eliminating `x` keeps unread variables unread and makes `x` unread. -/
theorem unread_elimFamily {G : Finset (Pattern n)} {x : Fin n} {X : Finset (Fin n)}
    (hX : Unread G X) : Unread (elimFamily G x) (insert x X) := by
  intro P hP y hy hyP
  rcases mem_union.mp hP with hP | hP
  · obtain ⟨hP, hxP⟩ := mem_filter.mp hP
    rcases mem_insert.mp hy with rfl | hy
    · exact hxP hyP
    · exact hX P hP y hy hyP
  · obtain ⟨hne, P0, h0, -, P1, h1, -, hy'⟩ := resolvent_support hP hyP
    rcases mem_insert.mp hy with rfl | hy
    · exact hne rfl
    · rcases hy' with hy' | hy'
      · exact hX P0 h0 y hy hy'
      · exact hX P1 h1 y hy hy'

/-! ### The first moment at which `t` names are free -/

end FreeCost

end Redundancy
