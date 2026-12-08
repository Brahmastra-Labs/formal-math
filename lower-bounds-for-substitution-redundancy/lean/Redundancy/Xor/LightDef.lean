import Redundancy.Xor.Retractions

/-!
# The light event

The event of a light partial map of the variables explaining at least `7/4` triples per moved
variable. Used for Theorem 1.
-/

/-! ## The light partial event

Let `q` be a map of the variables and `X = movedSet q` the variables it moves
(so `q` is a map `X → V` without fixed points, extended by the identity). A position `r`
meeting `X` is *explained* by `q` when it is

* **hit**: `q` sends its three variables onto the three variables of a position (`hitSet`). The
  image position may be `r` itself (an *invariant* position);
* **folded**: two of its variables have the same image (`foldSet`).

A position cannot be both (a folded position has at most two images).

`LightPartialBad N g k₀` is the event that some `q` with fibres of at most `g` variables moves
at least `k₀` variables and explains at least `7/4` positions per moved variable. Unlike `lightBad`
(), `q` is not idempotent, and folded positions count. -/

namespace Redundancy

namespace RandomXor

open Finset

variable {N : ℕ}

open Classical in
/-- **The positions folded by `q`**: they meet the moved variables and two of their variables
have the same image. -/
noncomputable def foldSet (ω : Sample N) (q : Fin (N * 3) → Fin (N * 3)) : Finset (Pos N) :=
  univ.filter fun r => (rv ω r ∩ movedSet q).Nonempty ∧
    ∃ y ∈ rv ω r, ∃ y' ∈ rv ω r, y ≠ y' ∧ q y = q y'

/-- **The positions explained by `q`**: hit (sent onto a position, possibly itself) or folded. -/
noncomputable def explSet (ω : Sample N) (q : Fin (N * 3) → Fin (N * 3)) : Finset (Pos N) :=
  hitSet ω q ∪ foldSet ω q

open Classical in
/-- **The light partial event**: a map with fibres of at most `g` variables, moving at least
`k₀` variables `X`, with at least `7|X|/4` explained positions. -/
noncomputable def LightPartialBad (N g k₀ : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ∃ q : Fin (N * 3) → Fin (N * 3),
    (∀ a, (fibre q a).card ≤ g) ∧ k₀ ≤ (movedSet q).card ∧
      7 * (movedSet q).card ≤ 4 * (explSet ω q).card

theorem mem_foldSet {ω : Sample N} {q : Fin (N * 3) → Fin (N * 3)} {r : Pos N} :
    r ∈ foldSet ω q ↔ (rv ω r ∩ movedSet q).Nonempty ∧
      ∃ y ∈ rv ω r, ∃ y' ∈ rv ω r, y ≠ y' ∧ q y = q y' := by
  simp [foldSet]

theorem mem_hitSet {ω : Sample N} {q : Fin (N * 3) → Fin (N * 3)} {r : Pos N} :
    r ∈ hitSet ω q ↔ (rv ω r ∩ movedSet q).Nonempty ∧ ∃ k', rv ω k' = (rv ω r).image q := by
  simp [hitSet]

theorem mem_explSet {ω : Sample N} {q : Fin (N * 3) → Fin (N * 3)} {r : Pos N} :
    r ∈ explSet ω q ↔ r ∈ hitSet ω q ∨ r ∈ foldSet ω q := mem_union

theorem mem_lightPartialBad {g k₀ : ℕ} {ω : Sample N} :
    ω ∈ LightPartialBad N g k₀ ↔ ∃ q : Fin (N * 3) → Fin (N * 3),
      (∀ a, (fibre q a).card ≤ g) ∧ k₀ ≤ (movedSet q).card ∧
        7 * (movedSet q).card ≤ 4 * (explSet ω q).card := by
  simp [LightPartialBad]

end RandomXor

end Redundancy
