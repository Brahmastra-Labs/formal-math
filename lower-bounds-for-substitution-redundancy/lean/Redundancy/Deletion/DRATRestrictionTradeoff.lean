import Redundancy.Deletion.DRATBudget

/-!
# A size–restriction trade-off for DRAT⁻

Counting with a restriction that depends on the proof gives a trade-off between size and the number
of deletions of input clauses. Used for Theorem 3.
-/

/-! ## Erasures hit by a restriction are invisible to an adapted Duplicator

But `β`, a member of a family adapted to `ρ`, never clashes with `ρ`. So if `A ∪ σ.pull Q`
clashes with `τ` and `τ ⊆ ρ`, the configuration is impossible and the erased `Q` is never needed.
`HitOk τ` asks this for every erased `Q` at the time of the step (or that `σ` kills `Q`, or that
the check against `Q` passes from the current family with the erasures put back). Sufficient
forms, each proved:

**Headlines.**

* This is a reduction, not the lower bound. The layered keep lower bound is reached through a chain
  whose `Good` (relative expansion outside the support, support `≤ K`, no pure
  literal, `layeredSafeRestrictions`) is a property of tiny restrictions; a `τ` hitting `|D|` erased
  clauses sets `≥ |D|/3` variables (one clash per erased candidate is unavoidable in this
  template), so the merges are `Good` only when `|D|` is far below `K`. Nothing here proves that
  `ρ i ∪ τ` is `Good` for any `τ ≠ ∅` on the layered model; the input needed for the full lower
  bound is
  exactly that **Duplicator robustness under a proof-dependent hitting restriction** (equivalently
  a keep lower bound for `F` restricted by a linear-size `τ`), plus a bound on how often a random
  `ρ i` is consistent with `τ`.
* What the template cannot reach: derivations whose erased clauses are packed (an erased ball
  violates both Hall conditions; any hitting `τ` then destroys relative expansion), i.e. the
  regime in which DRAT⁻ frees linearly many clustered variables and reuses them as extension
  variables in both polarities. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity
open RandomXor Finset Filter DeletionLemmas Sparse

variable {n : ℕ}

/-! ### The side conditions -/

/-! ### Bookkeeping for `DelBud` -/

/-- The current family consists of initial clauses and lines. -/
theorem DelBud.subset {S : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {base G D : Finset (Pattern n)} {L : List (Pattern n)} (h : DelBud S ok base G L D) :
    G ⊆ base ∪ L.toFinset := by
  induction h with
  | start => exact subset_union_left
  | sieve _ _ ih =>
    rw [union_toFinset_cons]
    exact insert_subset_insert _ ih
  | subst _ _ _ _ _ ih =>
    rw [union_toFinset_cons]
    exact insert_subset_insert _ ih
  | delDerived P _ _ ih => exact (erase_subset _ _).trans ih
  | delInit P _ _ ih => exact (erase_subset _ _).trans ih

theorem DelBud.mono_witness {S S' : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    (hS : ∀ A σ, S A σ → S' A σ) {base G D : Finset (Pattern n)} {L : List (Pattern n)}
    (h : DelBud S ok base G L D) : DelBud S' ok base G L D := by
  induction h with
  | start => exact .start
  | sieve _ hs ih => exact .sieve ih hs
  | subst σ hσ _ hc ho ih => exact .subst σ (hS _ _ hσ) ih hc ho
  | delDerived P _ hP ih => exact .delDerived P ih hP
  | delInit P _ hP ih => exact .delInit P ih hP

/-- The witnesses of a derivation, as a finite class. -/
theorem DelBud.exists_witnesses {S : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {base G D : Finset (Pattern n)} {L : List (Pattern n)} (h : DelBud S ok base G L D) :
    ∃ W : Finset (Pattern n × LitSubst n), W.card ≤ L.length ∧ (∀ p ∈ W, S p.1 p.2) ∧
      DelBud (fun A σ => (A, σ) ∈ W) ok base G L D := by
  classical
  induction h with
  | start => exact ⟨∅, by simp, by simp, .start⟩
  | sieve _ hstep ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    exact ⟨W, by simp only [List.length_cons]; omega, hWS, .sieve hW hstep⟩
  | @subst G L D A σ hσ _ hcheck hok ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    refine ⟨insert (A, σ) W, ?_, ?_, .subst σ (mem_insert_self _ _)
      (hW.mono_witness fun _ _ h => mem_insert_of_mem h) hcheck hok⟩
    · have := card_insert_le (A, σ) W
      simp only [List.length_cons]
      omega
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hσ
      · exact hWS p hp
  | delDerived P _ hP ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    exact ⟨W, hWc, hWS, .delDerived P hW hP⟩
  | delInit P _ hP ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    exact ⟨W, hWc, hWS, .delInit P hW hP⟩

/-! ### The invariant -/

/-- **The unit-propagation step of the invariant**, isolated: a narrow face inside a member
is not refuted by unit propagation from a family of non-members whose faces compatible with `ρ`
are narrow. -/
theorem upContra {F : Finset (Pattern n)} {q k : ℕ} {ρ : Pattern n} (hq : 1 ≤ q)
    (H : ConsistencyFamily F k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hsat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P)
    {G : Finset (Pattern n)} (hG : ∀ B ∈ G, ¬ H.mem B) {M : ℕ} (hqM : q ≤ M) (hMk : M ≤ k)
    (hGw : ∀ B ∈ G, Compat ρ B → B.width ≤ M) {β : Pattern n} (hβ : H.mem β)
    {s : Finset (Fin n × Bool)} (hs : s ⊆ β.fixed) (hsk : s.card + M + 1 < k)
    (hup : UnitRefutable G s) : False := by
  set C' := subPat β s hs
  have hup' : UnitRefutable (restrictFam ρ G) C'.fixed :=
    unitRefutable_of_union (unitRefutable_restrict hup)
  have hG' : ∀ B ∈ restrictFam ρ G, ¬ H.mem B := by
    intro B hB hBm
    rcases mem_union.mp hB with h | h
    · obtain ⟨B0, hB0, rfl⟩ := mem_image.mp h
      obtain ⟨hB0G, hc⟩ := mem_filter.mp hB0
      refine hG B0 hB0G (hsat _ B0 hBm ?_ ?_)
      · intro ib hib
        by_cases hr : ib ∈ ρ.fixed
        · exact mem_union_right _ hr
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hib, hr⟩)
      · exact (hGw B0 hB0G hc).trans hMk
    · obtain ⟨ib, hib, rfl⟩ := mem_image.mp h
      have := hclash _ hBm (ib.1, !ib.2) (by simp [negUnit])
      simp only [Bool.not_not] at this
      exact this hib
  have hGw' : ∀ B ∈ restrictFam ρ G, B.width ≤ M := by
    intro B hB
    rcases mem_union.mp hB with h | h
    · obtain ⟨B0, hB0, rfl⟩ := mem_image.mp h
      obtain ⟨hB0G, hc⟩ := mem_filter.mp hB0
      exact (card_le_card sdiff_subset).trans (hGw B0 hB0G hc)
    · obtain ⟨ib, -, rfl⟩ := mem_image.mp h
      change ({(ib.1, !ib.2)} : Finset (Fin n × Bool)).card ≤ _
      rw [card_singleton]
      exact hq.trans hqM
  exact H.not_mem_of_unitRefutable hG' hGw' (C := C') hup' hsk
    (H.down hβ (subPat_le β _ hs))

/-! ### The counting -/

/-! ### The generic form: Duplicators at merged restrictions -/

/-! ### Doubly hitting sets from Hall's condition -/

/-! ### Non-faithful pivots confined to a set `X` -/

end Cnf

end Redundancy
