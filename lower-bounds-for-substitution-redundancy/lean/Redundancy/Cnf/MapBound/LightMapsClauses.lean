import Redundancy.Cnf.MapBound.LightMapsCount
import Redundancy.Cnf.LocalDeficit.NearRigidLarge

/-!
# Light maps and mapped clauses

Every clause mapped onto a clause sits at a position hit by the vertex map of the witness, so light
maps satisfy the map bound. Used for Theorem 2.
-/

/-! ## Mapped clauses are hit positions

`vmap σ` is the vertex map of a signed map `σ`: `x ↦ y` when
`σ x = ±y`, and `x ↦ x` when `σ x` is a constant.

* `lrv_injOn_kept`: distinct kept positions read distinct triples (cleanup).
* `mem_lhitSet_of_mem_mapCl` (**the bridge**): a mapped clause `Q ∈ mapCl (layF ω) σ` is the
  clause at a kept position `k` that is hit by `vmap σ`. The pull-back of `Q` contains a clause
  `Q'` at a kept position `k'`; every variable of `Q'` is the image of a variable of `Q`, so
  `vmap σ` carries the three variables of `k` onto those of `k'` (cardinality). If `vmap σ`
  moved no variable of `Q`, then `k' = k`, `vmap σ` is injective on `Q`, and a literal of `Q`
  could only pull back from itself, forcing `σ x = x` on the variable where `Q` meets the
  moved set: so pure sign flips and constants are never mapped. Signs, kills and
  tautologies are not used.
* `card_mapCl_le_hit`: `|mapCl (layF ω) σ| ≤ |lhitSet ω.1 (vmap σ)|`, and
  `card_movedSet_vmap_le`: `|movedSet (vmap σ)| ≤ |nrMovedSet σ|`.
* **`InjHit ω g μn μd T`**: the `MapBound` inequality `μd |mapCl| ≤ μn |M|` for the signed maps
  moving at least `T` variables whose vertex map has fibres of at most `g` vertices
  (injective vertex maps: `g = 1`). -/

namespace Redundancy

namespace Cnf

namespace MapBound

open Finset RandomXor Sparse

variable {P N : ℕ}

/-- **The vertex map of a signed map**: renamed variables go to their target, constants stay. -/
def vmap (σ : LitSubst (N * 3)) : Fin (N * 3) → Fin (N * 3) := fun x =>
  match σ x with
  | .inl _ => x
  | .inr yf => yf.1

theorem vmap_of_inr {σ : LitSubst (N * 3)} {x y : Fin (N * 3)} {f : Bool}
    (h : σ x = .inr (y, f)) : vmap σ x = y := by
  simp [vmap, h]

/-- Moved by the vertex map implies moved by `σ`. -/
theorem card_movedSet_vmap_le (σ : LitSubst (N * 3)) :
    (movedSet (vmap σ)).card ≤ (nrMovedSet σ).card := by
  classical
  refine card_le_card fun x hx => mem_nrMovedSet.mpr fun h => ?_
  have hv := (mem_filter.mp hx).2
  exact hv (vmap_of_inr h)

theorem mem_pull_iff {σ : LitSubst (N * 3)} {s : Finset (Fin (N * 3) × Bool)}
    {jb : Fin (N * 3) × Bool} :
    jb ∈ σ.pull s ↔ ∃ ib ∈ s, ∃ y f, σ ib.1 = .inr (y, f) ∧ jb = (y, ib.2 ^^ f) := by
  unfold LitSubst.pull
  rw [mem_biUnion]
  constructor
  · rintro ⟨ib, hib, hj⟩
    cases hσ : σ ib.1 with
    | inl c => simp [hσ, LitSubst.litPull] at hj
    | inr yf =>
      rw [hσ] at hj
      simp only [LitSubst.litPull, mem_singleton] at hj
      exact ⟨ib, hib, yf.1, yf.2, by rw [hσ], hj⟩
  · rintro ⟨ib, hib, y, f, hσ, rfl⟩
    exact ⟨ib, hib, by simp [hσ, LitSubst.litPull]⟩

end MapBound

end Cnf

end Redundancy
