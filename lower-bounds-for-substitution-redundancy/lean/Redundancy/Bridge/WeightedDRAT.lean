import Redundancy.Bridge.BoundedDefinitions
import Redundancy.Deletion.WeightedDRATLowerBound

/-!
# Weighted DRAT⁻

Proposition 14 (`RandomRegular3CnfWeightedDRATLowerBound`), translated from the library to the
statements of `Statement.lean`: a weighted DRAT⁻ refutation on clauses is a run of
`WeightedDRAT.DelW` on faces (`delW_of_weightedDRAT`), to which
`WeightedDRAT.DelW.lowerBoundW` applies.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

theorem two_boundedERBase (P : ℕ) :
    2 * boundedERBase P = 16 * (28 * (108 * P) ^ (4 * P + 1)) := by
  unfold boundedERBase; ring

open Classical in
/-- From the good event `Cnf.Sparse.RegExp` to a statement about the simple regular formulas. -/
theorem whp_of_regExp {Q : ∀ N : ℕ, CNF (N * 3) → Prop} {P : ℕ} (hP : 8 ≤ P) {ε : ℝ}
    (hε : 0 < ε) (hQ : ∀ N (G : Finset (Pattern (N * 3))), Cnf.Sparse.RegExp P N G →
      Q N (Systems.cnfOf G)) :
    ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
      (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
        ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧ Q N F).card :
          ℝ) := by
  filter_upwards [Regular.uniform_simpleRegular_regExp hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hmem : ∀ G ∈ Regular.fSimpleSet P N, SimpleRegular P N (Systems.cnfOf G) := fun G hG =>
    Systems.mem_simpleRegularSet.mp (Finset.mem_image_of_mem _ hG)
  obtain ⟨⟨G₀, hG₀⟩, hN2⟩ := hN
  refine ⟨⟨_, hmem G₀ hG₀⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  exact_mod_cast Finset.card_le_card_of_injOn Systems.cnfOf
    (fun G hG => by
      obtain ⟨hG1, hR⟩ := mem_filter.mp hG
      exact mem_filter.mpr ⟨mem_univ _, hmem G hG1,
        fun v => Systems.unsat_cnfOf_of_not_satF hR.unsat v, hQ N G hR⟩)
    (fun _ _ _ _ h => Systems.cnfOf_injective h)

theorem ratW_patOf (δ : Fin n → ℕ) (C : Clause n) (h : ¬ Taut C) :
    WeightedDRAT.ratW δ (Clausal.patOf C h) = ∑ l ∈ C, δ l.1 := by
  unfold WeightedDRAT.ratW Clausal.patOf Clausal.negate
  rw [Finset.sum_image]
  · rfl
  · intro a _ b _ hab
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [Lit.neg, Prod.mk.injEq, Bool.not_inj_iff] at hab
    rw [hab.1, hab.2]

/-- **Clauses to faces**: a weighted DRAT⁻ refutation is a run of `WeightedDRAT.DelW` on the
faces of its clauses. -/
theorem delW_of_weightedDRAT {U : Finset (Fin n)} {w d : ℕ} {F Γ : CNF n} {δ : Fin n → ℕ}
    {k : ℕ} (hF : ∀ C ∈ F, ¬ Taut C) (h : WeightedDRAT U w d F Γ δ k) :
    (∀ C ∈ Γ, ¬ Taut C) ∧
      ∃ Ψ, WeightedDRAT.DelW U w d (Clausal.pats F) (Clausal.pats Γ) Ψ δ k := by
  induction h with
  | start => exact ⟨hF, id, .start⟩
  | @rup Γ δ k C _ hC hR ih =>
    obtain ⟨hΓ, Ψ, h'⟩ := ih
    refine ⟨fun D hD => ?_, Ψ, ?_⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hC
      · exact hΓ D hD
    · rw [Clausal.Parity.pats_insert hC]
      exact .rup h' (Clausal.rup_bridge hR)
  | @rat Γ δ k C p _ hC hr hw hd ih =>
    obtain ⟨hΓ, Ψ, h'⟩ := ih
    refine ⟨fun D hD => ?_, DRATNonlin.flipAt (Clausal.patOf C hC) p.1 p.2 ∘ Ψ, ?_⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hC
      · exact hΓ D hD
    · rw [Clausal.Parity.pats_insert hC, ← ratW_patOf δ C hC]
      have hp : p ∈ C := hr.1
      refine .rat p.1 p.2 h' ?_ ?_ ((Clausal.Parity.width_patOf C hC).trans hw)
        ((le_of_eq (ratW_patOf δ C hC)).trans hd)
      · exact Clausal.mem_negate.mpr (by simpa [Lit.neg] using hp)
      · have e : Clausal.clauseOf (Clausal.patOf C hC) = C := Clausal.clauseOf_patOf C hC
        have hr' : RATon Γ (Clausal.clauseOf (Clausal.patOf C hC)) p := by
          rw [e]; exact hr
        exact Systems.srCheck_constAt_of_ratAt hr'
  | @del Γ δ k C _ hC ih =>
    obtain ⟨hΓ, Ψ, h'⟩ := ih
    refine ⟨fun D hD => hΓ D (Finset.mem_of_mem_erase hD), Ψ, ?_⟩
    rw [Clausal.Parity.pats_erase (hΓ C hC)]
    exact .del _ h'

theorem lowerBoundWeightedDRAT_of {P N : ℕ} {G : Finset (Pattern (N * 3))} (hP : 1 ≤ P)
    (hG : Cnf.Sparse.RegExp P N G) : LowerBoundWeightedDRAT P N (Systems.cnfOf G) := by
  intro U w d Γ δ k hd h2u h8 hΓ hrun
  obtain ⟨-, Ψ, hr⟩ := delW_of_weightedDRAT (Systems.not_tautology_cnfOf G) hrun
  rw [Systems.pats_cnfOf] at hr
  have hemp : Pattern.empty (N * 3) ∈ Clausal.pats Γ := by
    rw [Clausal.mem_pats, Clausal.clauseOf_empty]
    exact hΓ
  have hcard : (Systems.cnfOf G).card = G.card :=
    Finset.card_image_of_injective _ Clausal.clauseOf_injective
  rw [hcard, two_boundedERBase]
  exact WeightedDRAT.DelW.lowerBoundW hG hP hd h2u h8 hr hemp

/-- **Proposition 14.** From `WeightedDRAT.DelW.lowerBoundW` (the firing certificate is bounded by
the weight of the RAT clause, not by its width) and `Regular.uniform_simpleRegular_regExp`. -/
theorem Bridge.randomRegular3Cnf_weightedDRATLowerBound :
    RandomRegular3CnfWeightedDRATLowerBound :=
  fun P hP ε hε =>
    whp_of_regExp (Q := fun N F => LowerBoundWeightedDRAT P N F) hP hε fun _ _ hG =>
      lowerBoundWeightedDRAT_of (by omega) hG

end Redundancy
