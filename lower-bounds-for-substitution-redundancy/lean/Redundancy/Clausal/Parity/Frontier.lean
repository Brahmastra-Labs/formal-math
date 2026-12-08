import Redundancy.InPlace.Defs
import Redundancy.Clausal.Parity.RepairMaps
import Redundancy.Clausal.Parity.Deletion
import Redundancy.Clausal.Parity.RATOverResLin

/-!
# Lower and upper bounds with deletion, on clauses

Both directions of the translation for refutations with deletion: clauses into the library's systems
for lower bounds, and the library's runs into DRAT⁻ for upper bounds. Used for Theorems 3 and 6.
-/

namespace Redundancy.Clausal.Parity

open Finset Clausal Redundancy.Cnf DRATNonlin

variable {n : ℕ}

/-! ### Small facts on faces -/

theorem pats_union (Γ D : CNF n) : pats (Γ ∪ D) = pats Γ ∪ pats D := by
  ext P
  simp [mem_pats]

theorem mem_vars {Γ : CNF n} {i : Fin n} : i ∈ Clausal.Parity.vars Γ ↔ ∃ C ∈ Γ, ∃ b, (i, b) ∈ C :=
    by
  simp only [Clausal.Parity.vars, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨C, hC, ⟨j, b⟩, hl, rfl⟩
    exact ⟨C, hC, b, hl⟩
  · rintro ⟨C, hC, b, hl⟩
    exact ⟨C, hC, (i, b), hl, rfl⟩

/-- A variable read by a face of `pats Γ` occurs in `Γ`. -/
theorem mem_vars_of_support {Γ : CNF n} {P : Pattern n} (hP : P ∈ pats Γ) {i : Fin n}
    (hi : i ∈ P.support) : i ∈ Clausal.Parity.vars Γ := by
  obtain ⟨d, hd⟩ := (P.mem_support_iff i).mp hi
  refine mem_vars.mpr ⟨clauseOf P, mem_pats.mp hP, !d, mem_clauseOf.mpr ?_⟩
  simpa [Lit.neg] using hd

theorem not_satisfies_of_res {v : Assignment n} {C B : Clause n} {q : Lit n}
    (hq : v q.1 ≠ q.2) (hsub : B.erase q ⊆ C) (hC : ¬ Satisfies v C) : ¬ Satisfies v B := by
  rintro ⟨l, hl, hv⟩
  by_cases e : l = q
  · exact hq (e ▸ hv)
  · exact hC ⟨l, hsub (Finset.mem_erase.mpr ⟨e, hl⟩), hv⟩

theorem covers_patOf {C : Clause n} (h : ¬ Taut C) (v : Assignment n) :
    (patOf C h).Covers v ↔ ¬ Satisfies v C := by
  rw [covers_iff, clauseOf_patOf]

/-- **No model ⇒ no hole.** -/
theorem holes_pats_eq_empty {F : CNF n} (h : ¬ Satisfiable F) : patternHoles (pats F) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun v hv => h ⟨v, fun C hC => ?_⟩
  by_cases ht : Taut C
  · exact satisfies_of_tautology ht v
  · by_contra hs
    exact mem_patternHoles.mp hv (patOf C ht) (mem_pats.mpr (by rwa [clauseOf_patOf]))
      ((covers_patOf ht v).mpr hs)

/-! ### Degree-`d` repair maps with narrow RAT clauses -/

/-! ### Runs and cones -/

/-! ### Erasing clauses of the formula -/

/-! ### Extended resolution with names -/

/-- **A resolution or weakening step is a sieve step.** -/
theorem resStep_sieve {Γ : CNF n} (hΓ : ∀ C ∈ Γ, ¬ Taut C) {C : Clause n}
    (h : ResStep Γ C) : FamilySieveStep (pats Γ) (patOf C h.1) := by
  obtain ⟨hC, ⟨B, hB, hsub⟩ | ⟨⟨i, b⟩, B₀, hB₀, B₁, hB₁, hp, hnp, h0, h1⟩⟩ := h
  · exact Or.inl ⟨patOf B (hΓ B hB), mem_pats.mpr (by rwa [clauseOf_patOf]),
      Finset.image_subset_image hsub⟩
  right
  have m0 : patOf B₀ (hΓ B₀ hB₀) ∈ pats Γ := mem_pats.mpr (by rwa [clauseOf_patOf])
  have m1 : patOf B₁ (hΓ B₁ hB₁) ∈ pats Γ := mem_pats.mpr (by rwa [clauseOf_patOf])
  cases b
  · -- `p = (i, false)`: `B₀` is falsified on `x_i = true`, `B₁` on `x_i = false`
    refine ⟨i, _, m1, _, m0, fun v ⟨hv, hvi⟩ => ?_, fun v ⟨hv, hvi⟩ => ?_⟩
    · rw [covers_patOf] at hv ⊢
      exact not_satisfies_of_res (q := (i, true)) (by simp [hvi]) h1 hv
    · rw [covers_patOf] at hv ⊢
      exact not_satisfies_of_res (q := (i, false)) (by simp [hvi]) h0 hv
  · refine ⟨i, _, m0, _, m1, fun v ⟨hv, hvi⟩ => ?_, fun v ⟨hv, hvi⟩ => ?_⟩
    · rw [covers_patOf] at hv ⊢
      exact not_satisfies_of_res (q := (i, true)) (by simp [hvi]) h0 hv
    · rw [covers_patOf] at hv ⊢
      exact not_satisfies_of_res (q := (i, false)) (by simp [hvi]) h1 hv

theorem defClauses_eq (z a b : Fin n) (g : Bool → Bool → Bool) :
    defClauses z a b g = (defBlankets z a b g).image clauseOf := by
  unfold defClauses defBlankets
  rw [Finset.image_image]
  refine Finset.image_congr fun v _ => ?_
  ext l
  simp only [Function.comp_apply, clauseOf, negate, Pattern.slice, Finset.image_image,
    Finset.mem_image, Function.comp_def, Lit.neg]

/-- **The `ERNames` bridge.** -/
theorem erNames_bridge {X : Finset (Fin n)} {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C)
    {Γ : CNF n} {k : ℕ} (h : ERNames X F Γ k) :
    (∀ C ∈ Γ, ¬ Taut C) ∧ DRATvsER.ERLive X (pats F) (pats Γ) k := by
  induction h with
  | start => exact ⟨hF, .start⟩
  | @ res Γ k C _ hs ih =>
    obtain ⟨hΓ, h'⟩ := ih
    refine ⟨fun D hD => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hs.1
      · exact hΓ D hD
    · rw [pats_insert hs.1]
      exact .sieve h' (resStep_sieve hΓ hs)
  | @ del Γ k C _ hC ih =>
    obtain ⟨hΓ, h'⟩ := ih
    refine ⟨fun D hD => hΓ D (Finset.mem_of_mem_erase hD), ?_⟩
    rw [pats_erase (hΓ C hC)]
    exact .del _ h'
  | @ define Γ k z a b g _ hz ha hb hzΓ ih =>
    obtain ⟨hΓ, h'⟩ := ih
    refine ⟨fun D hD => ?_, ?_⟩
    · rcases Finset.mem_union.mp hD with hD | hD
      · exact hΓ D hD
      · rw [defClauses_eq] at hD
        exact image_clauseOf_taut _ D hD
    · rw [pats_union, defClauses_eq, pats_image_clauseOf]
      exact .define z a b g h' hz ha hb fun Q hQ hzQ => hzΓ (mem_vars_of_support hQ hzQ)

end Redundancy.Clausal.Parity
