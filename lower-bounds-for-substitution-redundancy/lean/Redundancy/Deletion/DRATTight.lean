import Redundancy.OtherSystems.BCLower
import Redundancy.Deletion.DRATGlobal
import Redundancy.Systems.DeletionChecked

/-!
# Tight sets of parity constraints

Every unsatisfiable parity system contains a tight set of constraints, and a tight 3-XOR system has
a polynomial DRAT⁻ refutation. Serves Theorem 6.
-/

/-! ## The tight case suffices

**Reading.** Buss–Thapen (LMCS 2021) ask whether DSPR⁻ refutes every unsatisfiable 3-XOR
system in polynomial size, and DRAT⁻ and DSPR⁻ are p-equivalent (their Theorem 3.3). By
`xor_dratMinus_of_xorTight` that question, for DRAT⁻, is exactly `XorTight` for some `C`, `d`.
The converse direction is immediate (a tight system is a system), so nothing is lost by passing to
tight systems. -/

namespace Redundancy

namespace DRATTight

open Finset DeletionLemmas Cnf DRATGlobal

variable {n : ℕ}

/-! ### Parity systems -/

section Parity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set `D` of constraints of a parity system is **tight**: its faces have no common hole, and
the faces of every proper subset have one (a minimal unsatisfiable sub-system). -/
def TightBoard (T : ParityBoard n ι) (D : Finset ι) : Prop :=
  patternHoles (subFaces T D) = ∅ ∧ ∀ D', D' ⊂ D → patternHoles (subFaces T D') ≠ ∅

omit [DecidableEq ι] in
theorem subFaces_univ (T : ParityBoard n ι) : subFaces T univ = boardFaces T := rfl

omit [DecidableEq ι] in
/-- **Every unsatisfiable parity system contains a tight set of constraints.** -/
theorem exists_tightBoard (T : ParityBoard n ι) (h : patternHoles (boardFaces T) = ∅) :
    ∃ D : Finset ι, TightBoard T D := by
  have hne : ((univ : Finset ι).powerset.filter fun D => patternHoles (subFaces T D) =
      ∅).Nonempty :=
    ⟨univ, mem_filter.mpr ⟨mem_powerset_self _, by rwa [subFaces_univ]⟩⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image _ Finset.card hne
  rw [mem_filter] at hD
  refine ⟨D, hD.2, fun D' hD' hD'0 => ?_⟩
  have := hmin D' (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hD'0⟩)
  exact absurd (card_lt_card hD') (not_lt.mpr this)

end Parity

def XorTight (C d : ℕ) : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : ParityBoard n ι) (D : Finset ι),
    TightBoard T D →
    ∃ H k, DelChecked OneLitOrId (subFaces T D) H k ∧ Pattern.empty n ∈ H ∧
      k ≤ C * (D.card + 1) ^ d

/-- **Every unsatisfiable 3-XOR family has a polynomial DRAT⁻ refutation, given `XorTight`.**
Erase everything outside a tight set of constraints, then refute that set. -/
theorem xor_dratMinus_of_xorTight {C d : ℕ} (hC : XorTight C d) {ι : Type} [Fintype ι]
    [DecidableEq ι] (T : ParityBoard n ι) (h : patternHoles (boardFaces T) = ∅) :
    ∃ G k, DelChecked OneLitOrId (boardFaces T) G k ∧ Pattern.empty n ∈ G ∧
      k ≤ (boardFaces T).card + C * (Fintype.card ι + 1) ^ d := by
  obtain ⟨D, hD⟩ := exists_tightBoard T h
  obtain ⟨H, k, hH, href, hk⟩ := hC n ι T D hD
  have hsub : subFaces T D ⊆ boardFaces T := subFaces_subset T D
  have h₀ : DelChecked OneLitOrId (boardFaces T) (subFaces T D)
      (0 + (boardFaces T \ subFaces T D).card) := by
    have h := (DelChecked.start (S := OneLitOrId) (base := boardFaces T)).sdiff
      (boardFaces T \ subFaces T D)
    rwa [Finset.sdiff_sdiff_eq_self hsub] at h
  have h1 := card_le_card (sdiff_subset (s := boardFaces T) (t := subFaces T D))
  have h2 : C * (D.card + 1) ^ d ≤ C * (Fintype.card ι + 1) ^ d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := card_le_univ D; omega) _)
  exact ⟨H, _, h₀.trans hH, href, by omega⟩

end DRATTight

end Redundancy
