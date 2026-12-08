import Redundancy.Cnf.Blocked

/-!
# BC⁻ and RAT⁻ from flip-closed families

Flip-closed families are exactly consistency families for the formula with its criticality
constraints, and give BC⁻ and RAT⁻ lower bounds. Used for
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Criticality, flip-closure, and a BC⁻ / RAT⁻ meta-theorem

* **Criticality** (`CritAt F β x b`): some clause `Q` forbidding `x = b` (so satisfied by
  `x = ¬b`) has all its other settings inside `β`. If `β` sets `x = ¬b`, then `x` is the unique
  true literal of `Q` under `β`: flipping `x` falsifies `Q`.
  - crit-respecting and `w + |nbhd F x| ≤ k` for all `x` imply `FlipClosed F H w`: extend a
    narrow member over `nbhd F x` and read off the critical clause;
  - conversely `FlipClosed F H w` makes every member of width `≤ w` crit-respecting.
  So, up to the width shift `|nbhd F x| ≤ 1 + 2Δ`, a flip-closed `k`-consistency family for `F`
  **is** a `k`-consistency family for the CSP `F' = F ∧ ⋀ₓ crit_x`, whose satisfying
  assignments are the 1-isolated satisfying assignments of `F`. The "dynamic" critical
  Duplicator (re-match `x` among its clauses at query time) is exactly a Duplicator for `F'`.

* `crit_core.py`: deletion-minimal unsat cores of `F'` are as large as those of `F` (at
  `n = 90, 120`: about `280` / `385` clauses touching all variables, with only `0`–`45` crit
  constraints used). Criticality adds no short refutation.
* `peel.py`: with blocks `K_x = crit_x ∧ (clauses through x)` (separate clause and crit
  constraints have no boundary expansion: `{crit_x}` with the clauses through `x` has empty
  boundary), peeling by the exact robustness criterion (a block can be satisfied last from
  its boundary) empties radius-2 balls and random centre sets once the ball is tree-like
  (`n = 150000`); at `n ≤ 30000` radius-2 balls are stuck, a finite-size effect.
* `minstuck.py`: inclusion-minimal stuck centre sets grow with `n` (about `25` at
  `n = 3000`, `40` at `n = 6000`, `80` at `n = 12000`), consistent with linear-size boundary
  expansion of the blocks.
None of these falsify the route "Duplicator for `F'` ⇒ flip-closed family ⇒ BC⁻ lower bound". The
counting heuristic: a centre stuck at the peeling needs about two extra cycles through its
private clauses, while `5/3` expansion allows only `c/3 + 1` independent cycles on `c` clauses. -/

namespace Redundancy

namespace Cnf

open NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Criticality -/

/-! ### The BC⁻ / RAT⁻ meta-theorem -/

/-- **The witness class of BC⁻ / RAT⁻ with RUP lines**: the identity (RUP lines) or a single
constant `x := c` (RAT and blocked-clause lines). -/
def OneLitOrId (_A : Pattern n) (σ : LitSubst n) : Prop :=
  σ = LitSubst.id n ∨ ∃ x c, σ = constAt x c

theorem pull_id (s : Finset (Fin n × Bool)) : (LitSubst.id n).pull s = s := by
  ext ⟨i, b⟩
  simp [LitSubst.pull, LitSubst.id, LitSubst.litPull]

/-! ### Restrictions must leave no variable free -/

end Cnf

end Redundancy
