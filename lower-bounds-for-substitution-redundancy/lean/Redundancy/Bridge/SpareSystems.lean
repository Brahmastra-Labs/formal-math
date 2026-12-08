import Redundancy.Bridge.Spare
import Redundancy.Spare.OneSpareStrong
import Redundancy.Hosting.SpareHosts

/-!
# Spare variables with the rule of Buss and Thapen

Theorem 9 with the rule of Buss and Thapen in the hypothesis (`SpareVariablesLowerBoundSR`) and
the strong form of Proposition 17 (`EliminateSpareVariableStrong`), translated from
`Redundancy/Spare/PermissiveStepsLowerBound.lean` and `Redundancy/Spare/OneSpareStrong.lean`
to the statements of `Statement.lean`.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

theorem weakStep_iff (W : Subst n → Prop) (Γ : CNF n) (C : Clause n) :
    WeakStep W Γ C ↔ PermissiveSteps.Perm W Γ C :=
  or_congr Iff.rfl (exists_congr fun τ => and_congr Iff.rfl (weakWitness_iff Γ C τ))

theorem bussThapenStep_iff (W : Subst n → Prop) (Γ : CNF n) (C : Clause n) :
    BussThapenStep W Γ C ↔ PermissiveSteps.BussThapen W Γ C :=
  Iff.rfl

theorem keepRun_iff {line : Clause n → Prop} {step I : CNF n → Clause n → Prop}
    (h : ∀ Γ C, step Γ C ↔ I Γ C) {F Γ : CNF n} {k : ℕ} :
    KeepRun line step F Γ k ↔ PermissiveSteps.Keep line I F Γ k := by
  constructor
  · intro h'
    induction h' with
    | start => exact .start
    | add _ ht hl hs ih => exact .add ih ht hl ((h _ _).mp hs)
    | del C _ hC ih => exact .del C ih hC
  · intro h'
    induction h' with
    | start => exact .start
    | add _ ht hl hs ih => exact .add ih ht hl ((h _ _).mpr hs)
    | del C _ hC ih => exact .del C ih hC

theorem keepOk_of_keepRun {p : Fin n} {r : ℕ} {W : Subst n → Prop} {F Γ : CNF n} {k : ℕ}
    (h : KeepRun (fun _ => True) (fun Γ' C => OccursAtMost p r Γ' ∧ WeakStep W Γ' C) F Γ k) :
    PermissiveSteps.KeepOk (OccursAtMost p r) (PermissiveSteps.Perm W) F Γ k := by
  induction h with
  | start => exact .start
  | add _ ht _ hs ih => exact .add ih hs.1 ht ((weakStep_iff _ _ _).mp hs.2)
  | del C _ hC ih => exact .del C ih hC

/-- **Theorem 9 with the rule of Buss and Thapen in the hypothesis.** From
`PermissiveSteps.regLowerBoundCNF_of_btLowerBound`. -/
theorem Bridge.spareVariablesLowerBoundSR : SpareVariablesLowerBoundSR := by
  intro n F b hF h
  refine lowerBoundSpareVariables_of
    (PermissiveSteps.regLowerBoundCNF_of_btLowerBound hF (Hosting.occurs_full n)
      fun E hE hk => ?_)
  rw [← adds_eq]
  exact h E ((dRefutesFrom_iff .SR (full n) E F).mpr hE) hk

/-- **Proposition 17, strong form.** From `PermissiveSteps.eliminate_strong`,
`PermissiveSteps.eliminate_strong_foot` and `PermissiveSteps.eliminate_strong_bt`. -/
theorem Bridge.eliminateSpareVariableStrong : EliminateSpareVariableStrong := by
  intro n F p hF hp Γ s
  rw [davisPutnam_eq]
  refine ⟨fun h => ?_, fun r h => ?_, fun h => ?_⟩
  · obtain ⟨s', hs', h'⟩ :=
      PermissiveSteps.eliminate_strong hF hp ((keepRun_iff (weakStep_iff _)).mp h)
    exact ⟨s', hs', (keepRun_iff (weakStep_iff _)).mpr (h'.mono (fun _ h => h) fun _ _ h => h)⟩
  · obtain ⟨s', hs', h'⟩ := PermissiveSteps.eliminate_strong_foot hF hp (keepOk_of_keepRun h)
    exact ⟨s', hs', (keepRun_iff (weakStep_iff _)).mpr (h'.mono (fun _ h => h) fun _ _ h => h)⟩
  · obtain ⟨s', hs', h'⟩ :=
      PermissiveSteps.eliminate_strong_bt hF hp ((keepRun_iff (bussThapenStep_iff _)).mp h)
    exact ⟨s', hs',
      (keepRun_iff (bussThapenStep_iff _)).mpr (h'.mono (fun _ h => h) fun _ _ h => h)⟩

end Redundancy
