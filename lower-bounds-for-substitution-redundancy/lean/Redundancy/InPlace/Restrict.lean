import Redundancy.Systems.SubstitutionRedundancy

/-!
# Restrictions that keep the variables

DRAT⁻ is closed under restrictions when the variables are kept, as unused names. Used for Theorem 7.
-/

/-! ## Restrictions keep DRAT⁻ refutations, and turn assigned variables into names

For a partial assignment `ρ` (a face), `PatternFamily.restrictBy G ρ` is the
usual restriction `G|ρ`: clauses satisfied by `ρ` are dropped (faces incompatible with `ρ`), the
literals falsified by `ρ` are removed (settings shared with `ρ` erased). It reads no variable of
`ρ` (`restrictBy_unread`).

* **`DelChecked.restrict`**: in any deletion system whose witness class contains the identity
  (RUP lines) and the single constants `x := c` (RAT lines), in particular DRAT⁻, a derivation
  `G → H` of `k` steps gives a derivation `G|ρ → H` of at most `k + 2|ρ| + 2|G|` steps, in the
  same cube. Construction: add the unit faces of `ρ` (each a RAT line on a variable no face reads),
  re-derive every face of `G` by unit propagation (a face compatible with `ρ` contains its
  restriction; an incompatible one contains a unit), erase everything else, run the original
  derivation. -/

namespace Redundancy

namespace DRATvsER

open Finset

variable {n : ℕ}

/-- The unit face of a setting `x = b`: it forbids `x = ¬b`. -/
def unitFace (ib : Fin n × Bool) : Pattern n := Pattern.sameSign (!ib.2) {ib.1}

theorem mem_unitFace_fixed {ib jc : Fin n × Bool} :
    jc ∈ (unitFace ib).fixed ↔ jc = (ib.1, !ib.2) := by
  obtain ⟨j, c⟩ := jc
  rw [unitFace, Pattern.mem_sameSign_fixed, mem_singleton, Prod.mk.injEq]

theorem mem_unitFace_support {ib : Fin n × Bool} {x : Fin n} :
    x ∈ (unitFace ib).support ↔ x = ib.1 := by
  rw [Pattern.mem_support_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact congrArg Prod.fst (mem_unitFace_fixed.mp hc)
  · rintro rfl
    exact ⟨!ib.2, mem_unitFace_fixed.mpr rfl⟩

end DRATvsER

end Redundancy
