import Redundancy.Systems.ExtendedResolution

/-!
# Faces read on slots

A face whose variables all have slots is recovered from its reading on the slots. Used for Corollary
7.
-/

/-! ## Variable space is the extension budget of DRAT⁻

* `famSupp G`: the variables that some face of `G` reads.
* `VSER s base G k`: ER with deletion (sieve, erase, define a gate on an unread variable) in an
  `N`-cube, in which every family reached by a sieve step reads at most `s` variables, and every
  definition touches at most `s` variables together with the present family. This is the
  usual *variable space* of a configuration-style refutation (Alekhnovich–Ben-Sasson–
  Razborov–Wigderson), for ER with deletion.
* `alloc`: **spare variable allocation**. Given the current placement of `≤ n` live variables
  in `n` slots, any `≤ n − |live|` further variables can be given slots without moving a live
  one.
* **`VSER.place`**: a run of variable space `n` is shadowed, step by step, by an
  `ERLive univ` run on the `n`-cube (`pullAlong` the current placement), with at most as many
  steps. Sieve steps that use variables without a slot are read on the slots
  (`FamilySieveStep.pullAlong`); definitions get slots by `alloc`. -/

namespace Redundancy

namespace ExtSpaceVar

open Finset

variable {n N : ℕ}

/-! ### Register allocation -/

/-- A face whose variables all have slots is recovered from its reading on the slots. -/
theorem lift_pull {ρ : Fin n ↪ Fin N} {Q : Pattern N} (hQ : ∀ x ∈ Q.support, ∃ j, ρ j = x) :
    (Q.pullAlong ρ).lift ρ = Q := by
  apply Pattern.eq_of_fixed_eq
  ext ⟨i, b⟩
  simp only [Pattern.lift, mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨k, c, hkc, rfl, rfl⟩
    exact (Q.mem_pullAlong_fixed ρ k c).mp hkc
  · intro h
    obtain ⟨j, rfl⟩ := hQ i ((Q.mem_support_iff i).mpr ⟨b, h⟩)
    exact ⟨j, b, (Q.mem_pullAlong_fixed ρ j b).mpr h, rfl, rfl⟩

/-! ### Shadowing a run of variable space `n` on the `n`-cube -/

/-! ### `ExtSpaceSim` is a variable-space statement -/

end ExtSpaceVar

end Redundancy
