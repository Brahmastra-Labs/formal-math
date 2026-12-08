import Redundancy.Hosting.Rehosting

/-!
# A small hosted refutation

A formula on four input variables and a hosted refutation with two extension variables in use at
once and one change of host, checked by computation (`exRun`); the hosting theorem turns it into a
DRAT⁻ refutation of the formula on its own variables (`exRun_dratMinus`).
-/

namespace Redundancy

namespace Hosting

open Redundancy Finset

namespace Example

instance {n N : ℕ} (H : Host n N) (Γ : CNF N) (L : Finset (Fin N)) (y : Fin n) :
    Decidable (H.Clear Γ L y) := by unfold Host.Clear; infer_instance

instance {n N : ℕ} (H : Host n N) (L : Finset (Fin N)) (x : Fin n) (v : Fin N) :
    Decidable (H.ArgOk L x v) := by unfold Host.ArgOk; infer_instance

/-- The formula. -/
def F : CNF 4 :=
  {{(0, true), (1, true)}, {(0, true), (1, false)}, {(0, false), (1, true)},
    {(0, false), (1, false)}, {(2, true), (0, true)}, {(3, true), (0, false)}}

theorem le46 : 4 ≤ 6 := by decide

/-- The host map at the start (its values are irrelevant until a name is live). -/
def h₀ : Fin 6 → Fin 4 := fun _ => 0

/-- `F` read over the six names (bases `0 … 3`, extension names `4`, `5`). -/
def Γ₀ : CNF 6 :=
  {{(0, true), (1, true)}, {(0, true), (1, false)}, {(0, false), (1, true)},
    {(0, false), (1, false)}, {(2, true), (0, true)}, {(3, true), (0, false)}}

theorem embed_F : embed le46 F = Γ₀ := by simp [embed, F, Γ₀]

/-- Side conditions are discharged by unfolding and `simp` (then `decide` on what is left). -/
syntax "ex_tac" : tactic

macro_rules
  | `(tactic| ex_tac) => `(tactic| (simp [Γ₀, F, clauseVars, Host.extCl, Host.Clear, Host.ArgOk,
      Host.bv, Taut, Lit.neg, Function.update, Occurs]; all_goals decide))

/-- **The run.** Eleven events; both extension variables are live during the four middle lines;
every side condition is checked by `ex_tac`. -/
theorem exRun : ∃ (Γ : CNF 6) (L : Finset (Fin 6)) (host : Fin 6 → Fin 4),
    RRun le46 Γ₀ Γ L host 11 ∧ (∅ : Clause 6) ∈ Γ ∧ L = {5} := by
  -- `z₁ ↔ x ∧ y` on `u`
  have r1 := RRun.ext (le := le46) (Γ₀ := Γ₀) 4 (0, true) (1, true) 2 (.start h₀)
    (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
    (by ex_tac) (by ex_tac)
  -- `z₂ ↔ x̄ ∧ ȳ` on `v`
  have r2 := RRun.ext 5 (0, false) (1, false) 3 r1
    (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
    (by ex_tac) (by ex_tac)
  -- `z̄₁ ∨ x`, `x̄ ∨ ȳ` ⊢ `z̄₁ ∨ ȳ`
  have r3 := RRun.line (B₀ := {(4, false), (0, true)}) (B₁ := {(0, false), (1, false)})
    (p := (0, true)) r2 (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
  -- `z̄₁ ∨ ȳ`, `z̄₁ ∨ y` ⊢ `z̄₁`
  have r4 := RRun.line (B₀ := {(4, false), (1, false)}) (B₁ := {(4, false), (1, true)})
    (p := (1, false)) r3 (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
  -- `z̄₂ ∨ x̄`, `x ∨ y` ⊢ `z̄₂ ∨ y`
  have r5 := RRun.line (B₀ := {(5, false), (0, false)}) (B₁ := {(0, true), (1, true)})
    (p := (0, false)) r4 (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
  -- `z̄₂ ∨ y`, `z̄₂ ∨ ȳ` ⊢ `z̄₂`
  have r6 := RRun.line (B₀ := {(5, false), (1, true)}) (B₁ := {(5, false), (1, false)})
    (p := (1, true)) r5 (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
  -- retire `z₁`
  have r7 := RRun.retire 4 r6 (by ex_tac)
  -- move `z₂` from `v` to `u`
  have r8 := RRun.rehost 5 2 r7 (by ex_tac) (by ex_tac)
  -- `x ∨ y`, `x ∨ ȳ` ⊢ `x`
  have r9 := RRun.line (B₀ := {(0, true), (1, true)}) (B₁ := {(0, true), (1, false)})
    (p := (1, true)) r8 (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
  -- `x̄ ∨ y`, `x̄ ∨ ȳ` ⊢ `x̄`
  have r10 := RRun.line (B₀ := {(0, false), (1, true)}) (B₁ := {(0, false), (1, false)})
    (p := (1, true)) r9 (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
  -- `x`, `x̄` ⊢ `⊥`
  have r11 := RRun.line (B₀ := {(0, true)}) (B₁ := {(0, false)})
    (p := (0, true)) r10 (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac) (by ex_tac)
  exact ⟨_, _, _, r11, by ex_tac, by ex_tac⟩

/-- **The hosting theorem on the example**: a DRAT⁻ refutation of `F` on its four variables
with at most `2·11·evCost(|F| + 33)` steps. -/
theorem exRun_dratMinus :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ 2 * 11 * Host.evCost (F.card + 3 * 11) := by
  obtain ⟨Γ, L, host, h, he, -⟩ := exRun
  rw [← embed_F] at h
  exact Host.rehosted_dratMinus (F := F) (by ex_tac) (fun x => by fin_cases x <;> ex_tac) le46 h he

end Example

end Hosting

end Redundancy
