import Redundancy.InPlace.WidthTwo
import Redundancy.InPlace.OneSpare

/-!
# DRAT⁻ is polynomially equivalent to in-place extended resolution on `n + 1` names

* `Width2.drat2_simulates_drat` (`Redundancy/InPlace/WidthTwo.lean`): a DRAT⁻ refutation becomes
  one whose RAT lines have width at most two (DRAT⁻₂, the library's `Width2.NStep`), with no new
  variables. `widthTwoDRefutesFrom_of_nstep` reads it as `WidthTwoDRefutes` of `PaperDefinitions.lean`
  (the step `Width2.NStep` is `WidthTwoStep`, by definition); a formula in which no variable
  occurs is treated directly (`widthTwoDRAT_simulates_drat`, the statement
  `WidthTwoDRATSimulatesDRAT`).
* `delChecked_of_widthTwo`: a DRAT⁻₂ refutation is a `DelChecked NPlusOne.NarrowRat` derivation on
  faces, step for step (a RUP line is checked with the identity, a RAT line on `(x, b)` of width at
  most two with `x := b` on a face with at most two fixed coordinates).
* `InPlaceER.NPlusOne.erLive_of_narrowDratMinus` (`Redundancy/InPlace/OneSpare.lean`) replays it
  in binary in-place ER on `n + 1` names, and `inPlaceER_of_erLive` reads the run on clauses
  (`InPlaceER univ`). Conversely `InPlaceER.NPlusOne.dratMinus_of_erLive_succ` eliminates the
  spare name. Together: `drat_iff_inPlace_oneSpare`, the statement `DRATIffInPlaceOneSpare`
  (Theorem 7(a), (b) with one further name).
-/

namespace Redundancy

namespace OneSpare

open Finset

variable {n : ℕ}

/-! ### DRAT⁻₂ as a statement -/

/-- A refutation of the library with `Width2.NStep` lines is a `WidthTwoDRefutesFrom` refutation. -/
theorem widthTwoDRefutesFrom_of_nstep {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n), Systems.DRefutationOf Width2.NStep F Γ E →
      WidthTwoDRefutesFrom F Γ E
  | [], _, h => h
  | .add _ :: E, _, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, widthTwoDRefutesFrom_of_nstep E _ h4⟩
  | .del _ :: E, _, ⟨h1, h2⟩ => ⟨h1, widthTwoDRefutesFrom_of_nstep E _ h2⟩

theorem not_unitRes_empty {C : Clause n} (h : UnitRes (∅ : CNF n) C) : False := by
  induction h with
  | ax h => exact (Finset.notMem_empty _ h).elim
  | res _ _ _ _ ih => exact ih

/-- The empty formula has no DRAT⁻ refutation. -/
theorem not_dRefutesFrom_empty :
    ∀ E : List (DStep n), ¬ DRefutesFrom .RAT (∅ : CNF n) (∅ : CNF n) E
  | [], h => Finset.notMem_empty _ h
  | .add C :: _, ⟨_, hocc, hstep, _⟩ => by
    have hC : C = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => by
      obtain ⟨D, hD, -⟩ := hocc l hl
      exact Finset.notMem_empty _ hD
    subst hC
    rcases hstep with hr | ⟨p, hp, -⟩
    · have e : ((∅ : CNF n) ∪ (∅ : Clause n).image fun l => ({l.neg} : Clause n)) = ∅ := by
        simp
      exact not_unitRes_empty (by unfold RUP UP at hr; rw [e] at hr; exact hr)
    · exact Finset.notMem_empty _ hp
  | .del _ :: _, ⟨h, _⟩ => Finset.notMem_empty _ h

/-- **DRAT⁻₂ polynomially simulates DRAT⁻** (`Width2.drat2_simulates_drat`; if no variable occurs
in `F`, then `∅ ∈ F` and the empty refutation does). -/
theorem widthTwoDRAT_simulates_drat : WidthTwoDRATSimulatesDRAT := by
  intro n F E hF hE
  by_cases hv : ∃ v, Occurs F v
  · obtain ⟨v, hv⟩ := hv
    obtain ⟨E', hE', hl⟩ := Width2.drat2_simulates_drat hF ((dRefutes_iff .RAT F E).mp hE) v hv
    exact ⟨E', widthTwoDRefutesFrom_of_nstep E' F hE', hl⟩
  · push Not at hv
    have hF0 : ∀ C ∈ F, C = ∅ := fun C hC => Finset.eq_empty_of_forall_notMem fun l hl =>
      hv l.1 ⟨C, hC, l.2, hl⟩
    by_cases he : (∅ : Clause n) ∈ F
    · exact ⟨[], he, Nat.zero_le _⟩
    · have hFe : F = ∅ := Finset.eq_empty_of_forall_notMem fun C hC => he (hF0 C hC ▸ hC)
      subst hFe
      exact (not_dRefutesFrom_empty E hE).elim

/-! ### DRAT⁻₂ on faces -/

open DeletionLemmas Cnf DRATvsER InPlaceER.NPlusOne in
/-- **A DRAT⁻₂ refutation is a `DelChecked NarrowRat` derivation of the library**, step for step:
a RUP line is checked with the identity, a RAT line on `p = (x, b)` with `x := b`, and the face of
a clause has as many fixed coordinates as the clause has literals. -/
theorem delChecked_of_widthTwo {base : Finset (Pattern n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n) (k : ℕ),
      DelChecked NarrowRat base (Clausal.pats Γ) k → WidthTwoDRefutesFrom F Γ E →
      ∃ (G : Finset (Pattern n)) (k' : ℕ), DelChecked NarrowRat base G k' ∧
        Pattern.empty n ∈ G ∧ k' ≤ k + E.length
  | [], Γ, k, hd, hE => ⟨_, k, hd, empty_mem_pats hE, by simp⟩
  | .add C :: E, Γ, k, hd, hE => by
    obtain ⟨ht, -, hinf, hE'⟩ := hE
    have hp : Clausal.pats (insert C Γ) = insert (Clausal.patOf C ht) (Clausal.pats Γ) :=
      Clausal.Parity.pats_insert ht
    have hstep : DelChecked NarrowRat base (Clausal.pats (insert C Γ)) (k + 1) := by
      rw [hp]
      rcases hinf with hr | ⟨hw, p, hr⟩
      · exact .subst (LitSubst.id n) (Or.inl rfl) hd
          (Systems.srCheck_id_of_rup (by rwa [Clausal.clauseOf_patOf]))
      · have hw' : (Clausal.patOf C ht).fixed.card ≤ 2 := card_image_le.trans hw
        exact .subst (constAt p.1 p.2) (Or.inr ⟨⟨_, _, rfl⟩, hw'⟩) hd
          (Systems.srCheck_constAt_of_ratAt (by rwa [Clausal.clauseOf_patOf]))
    obtain ⟨G, k', h1, h2, h3⟩ := delChecked_of_widthTwo E _ _ hstep hE'
    exact ⟨G, k', h1, h2, by rw [List.length_cons]; omega⟩
  | .del C :: E, Γ, k, hd, hE => by
    obtain ⟨-, hE'⟩ := hE
    by_cases ht : Taut C
    · have hp : Clausal.pats (Γ.erase C) = Clausal.pats Γ := Clausal.Parity.pats_erase_taut ht
      rw [← hp] at hd
      obtain ⟨G, k', h1, h2, h3⟩ := delChecked_of_widthTwo E _ _ hd hE'
      exact ⟨G, k', h1, h2, by rw [List.length_cons]; omega⟩
    · have hp : Clausal.pats (Γ.erase C) = (Clausal.pats Γ).erase (Clausal.patOf C ht) :=
        Clausal.Parity.pats_erase ht
      have hstep : DelChecked NarrowRat base (Clausal.pats (Γ.erase C)) (k + 1) := by
        rw [hp]
        exact .del _ hd
      obtain ⟨G, k', h1, h2, h3⟩ := delChecked_of_widthTwo E _ _ hstep hE'
      exact ⟨G, k', h1, h2, by rw [List.length_cons]; omega⟩

/-! ### The equivalence -/

/-- `F` read on the first `n` variables of the `(n + 1)`-cube, on faces. -/
theorem pats_embed_succ {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) :
    Clausal.pats (embed (Nat.le_add_right n 1) F) =
      (Clausal.pats F).image (Pattern.lift (cubeEmb (Nat.le_add_right n 1))) := by
  have hbase : Systems.cnfOf ((Clausal.pats F).image
      (Pattern.lift (cubeEmb (Nat.le_add_right n 1)))) = embed (Nat.le_add_right n 1) F := by
    rw [← Systems.embed_cnfOf, cnfOf_pats hF]
  rw [← hbase, Systems.pats_cnfOf]

/-- **Theorem 7(a), (b) with one further name.** (→) `widthTwoDRAT_simulates_drat`, then
`delChecked_of_widthTwo`, `InPlaceER.NPlusOne.erLive_of_narrowDratMinus` and
`inPlaceER_of_erLive`. (←) `erLive_of`, then `InPlaceER.NPlusOne.dratMinus_of_erLive_succ`. -/
theorem drat_iff_inPlace_oneSpare : DRATIffInPlaceOneSpare := by
  intro n F hF
  refine ⟨fun E hE => ?_, fun hocc Γ k h he => ?_⟩
  · obtain ⟨E', hE', hl⟩ := widthTwoDRAT_simulates_drat n F E hF hE
    obtain ⟨G, k, hG, he, hk⟩ := delChecked_of_widthTwo (base := Clausal.pats F) E' F 0 .start hE'
    obtain ⟨G', k', hG', he', hk'⟩ := InPlaceER.NPlusOne.erLive_of_narrowDratMinus hG he
    obtain ⟨k'', hk'', hrun⟩ := inPlaceER_of_erLive hG'
    have hbase : Systems.cnfOf ((Clausal.pats F).image
        (Pattern.lift (cubeEmb (Nat.le_add_right n 1)))) = embed (Nat.le_add_right n 1) F := by
      rw [← Systems.embed_cnfOf, cnfOf_pats hF]
    rw [hbase] at hrun
    refine ⟨_, k'', hrun, Systems.empty_mem_cnfOf he', hk''.trans (hk'.trans ?_)⟩
    rw [Nat.zero_add] at hk
    rw [card_pats hF]
    have hk2 : k ≤ widthTwoCost n F.card E.length := hk.trans hl
    exact Nat.mul_le_mul hk2 (InPlaceER.NPlusOne.ncost_mono _ (by omega))
  · have hf : Function.Injective (Fin.castLE (Nat.le_add_right n 1)) := Fin.castLE_injective _
    have hF' : ∀ D ∈ embed (Nat.le_add_right n 1) F, ¬ Taut D := by
      intro D hD
      rw [SpareElimination.embed_eq_mapF] at hD
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
      exact fun ht => hF C hC ((SpareElimination.taut_map hf).mp ht)
    have h1 := erLive_of hF' h
    rw [pats_embed_succ hF] at h1
    exact InPlaceER.NPlusOne.dratMinus_of_erLive_succ hF hocc h1 (empty_mem_pats he)

end OneSpare

/-- `OneSpare.widthTwoDRAT_simulates_drat`. -/
theorem Bridge.widthTwoDRAT_simulates_drat : WidthTwoDRATSimulatesDRAT :=
  OneSpare.widthTwoDRAT_simulates_drat

/-- `OneSpare.drat_iff_inPlace_oneSpare`. -/
theorem Bridge.drat_iff_inPlace_oneSpare : DRATIffInPlaceOneSpare :=
  OneSpare.drat_iff_inPlace_oneSpare

end Redundancy
