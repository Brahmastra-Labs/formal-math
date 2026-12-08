import Redundancy.Spare.FreshProduct

/-!
# Many spare variables

Iterating the product simulation: `t` spare variables cost at most a `2^t`-th power. Serves Theorem
8.
-/

/-! ## Many fresh variables

The world witness `tauW p b σ` keeps every variable `q ≠ p` that `σ` fixes
fixed (`tauW_fix`). So the product simulation of can be run once per fresh variable: after
the run for `q₁, …, q_k` every witness fixes all of them, and the run for `q_{k+1}` keeps that.
The length squares (times `3`) at each run: `blow (k + 1) ℓ = 3 · (blow k ℓ)²`, and
`3 · blow k ℓ = (3ℓ)^{2^k}` (`three_mul_blow`). -/

namespace Redundancy

namespace FreshProduct

open Finset FreshVariables

variable {N : ℕ}

/-- The world witness keeps every other fixed variable fixed. -/
theorem tauW_fix {p q : Fin N} {b : Bool} {σ : LitSubst N} (h : FixP q σ) (hqp : q ≠ p) :
    FixP q (tauW p b σ) := by
  unfold FixP at h ⊢
  simp [tauW, hqp, h]

/-- The fresh variables of the `(n + t)`-cube, as a list. -/
def padList (n t : ℕ) : List (Fin (n + t)) := List.ofFn fun j : Fin t => ⟨n + j.val, by omega⟩

theorem padList_nodup (n t : ℕ) : (padList n t).Nodup := by
  refine List.nodup_ofFn.mpr fun a b h => Fin.ext ?_
  simpa using congrArg Fin.val h

theorem mem_padList {n t : ℕ} {i : Fin (n + t)} : i ∈ padList n t ↔ n ≤ i.val := by
  simp only [padList, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro h
    exact ⟨⟨i.val - n, by omega⟩, Fin.ext (by simp; omega)⟩

end FreshProduct

end Redundancy
