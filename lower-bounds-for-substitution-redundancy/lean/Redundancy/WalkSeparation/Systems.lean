import Redundancy.Clausal.ParitySystems
import Redundancy.WalkSeparation.SubstitutionSteps
import Redundancy.WalkSeparation.Proof

/-!
# Walk systems on clauses

The walk systems of the library as 3-XOR systems on clauses, their short SR⁻ refutations in Buss and
Thapen's form, and the PR⁻ lower bound transported to clauses. Serves Proposition 10.
-/

namespace Redundancy.WalkSeparation

open Finset Clausal Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.NearAutomorphism Redundancy.SRversusPR

variable {ℓ d : ℕ}

theorem xorOf_toBoard (W : Walk ℓ d) :
    xorOf W.toBoard = walkXor W.lab (fun t => !W.charge t) := rfl

theorem walk_occurs (W : Walk ℓ d) (hlab : ∀ a, ∃ t, W.lab t = a) (x : Fin (ℓ + 2 + d)) :
    Occurs (xorOf W.toBoard).cnf x := by
  rcases W.cyc_or_lbl x with ⟨t, rfl⟩ | ⟨a, rfl⟩
  · exact (occurs_cnf _ t).1
  · obtain ⟨t, rfl⟩ := hlab a
    exact (occurs_cnf _ t).2.2

theorem clauseOf_unit {N : ℕ} (x : Fin N) : clauseOf (unit x true) = {(x, false)} := by
  simp [clauseOf, Clausal.negate, unit, Lit.neg]

/-- **The flip lines are SR in Buss and Thapen's literal form.** -/
theorem units_derivation (W : Walk ℓ d) (hev : W.EvenLabels)
    (hocc : ∀ x, Occurs (xorOf W.toBoard).cnf x) {k : ℕ} (hk : k ≤ d) :
    BTSRDerivation (xorOf W.toBoard).cnf ((W.units k).map clauseOf) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    unfold Walk.units
    rw [dif_pos (by omega), List.map_cons]
    set K := W.ker ⟨k, by omega⟩ with hKdef
    refine .step (ih (by omega)) (not_tautology_clauseOf _) (fun l _ => hocc l.1)
      (Or.inr ⟨flipSubst K (W.lbl ⟨k, by omega⟩) false, ?_⟩)
    rw [clauseOf_unit]
    refine srLiteral_flip (Finset.mem_insert_self _ _) false ?_
    intro D hD
    rcases Finset.mem_union.mp hD with hD | hD
    · refine Finset.mem_union_left _ (flip_mem_cnf _ K (fun u => ?_) D hD)
      have he := W.ker_even hev ⟨k, by omega⟩ u
      have ho : ¬ Odd (vars W.toBoard u ∩ K).card := Nat.not_odd_iff_even.mpr he
      rw [odd_iff_xor] at ho
      change ((decide (W.toBoard.i u ∈ K) ^^ decide (W.toBoard.j u ∈ K)) ^^
        decide (W.toBoard.k u ∈ K)) = false
      simpa using ho
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
      obtain ⟨s, hs, rfl⟩ := W.mem_units hP
      have hns : W.lbl s ∉ K := by
        rw [hKdef, Walk.mem_ker_lbl]
        intro h
        rw [h] at hs
        simp at hs
      refine Finset.mem_union_right _ ?_
      have e : (clauseOf (unit (W.lbl s) true)).image (flipLit K) =
          clauseOf (unit (W.lbl s) true) := by
        rw [clauseOf_unit]
        simp [flipLit, hns]
      change (clauseOf (unit (W.lbl s) true)).image (flipLit K) ∈ _
      rw [e]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hP)

/-- **The SR⁻ refutation of a walk system, in Buss and Thapen's exact sense**, with at most `2 n`
lines. -/
theorem walk_btsr (W : Walk ℓ d) (hev : W.EvenLabels) (hodd : W.OddCharge)
    (hlab : ∀ a, ∃ t, W.lab t = a) (hd : 1 ≤ d) :
    ∃ L, BTSRRefutation (xorOf W.toBoard).cnf L ∧ L.length ≤ 2 * (ℓ + 2 + d) := by
  have hocc := walk_occurs W hlab
  have h0 := units_derivation W hev hocc le_rfl
  have hchk := WalkW.proof_checked W hev hodd
  rw [WalkW.proof_eq] at hchk
  have htop := lineCheckedBy_append hchk
  have e : board W.toBoard ∪ (W.units d).toFinset =
      pats ((xorOf W.toBoard).cnf ∪ ((W.units d).map clauseOf).toFinset) := by
    have := pats_append (xorOf W.toBoard).cnf (W.units d) []
    simp only [List.append_nil, List.toFinset_nil, Finset.union_empty] at this
    rw [this, pats_cnf]
  rw [e] at htop
  have hder := btsrDerivation_of_idChecked h0 hocc htop (fun A hA σ hσ => by
    rcases hσ with h | ⟨s, rfl, -⟩
    · exact h
    · exact absurd rfl (WalkW.top_not_labelUnit W hA s))
  refine ⟨_, ⟨hder, ?_⟩, ?_⟩
  · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
    rw [← clauseOf_empty]
    exact List.mem_append_left _ (List.mem_map_of_mem (by simp [WalkW.top]))
  · rw [List.length_append, List.length_map, List.length_map, ← List.length_append,
      ← WalkW.proof_eq]
    exact WalkW.length_proof_le W hd

theorem walk_prLowerBound {W : Walk ℓ d} {B : ℕ}
    (h : ∀ L' : List (Pattern (ℓ + 2 + d)),
      LineCheckedBy (fun _ σ => PRWidthAtMost (ℓ + 2 + d) σ) (board W.toBoard) L' →
      RedundancyRefutes (board W.toBoard) L' → B ≤ 2 * L'.length) :
    ∀ L, SystemRefutation .PR (xorOf W.toBoard).cnf L → B ≤ 2 * L.length := by
  intro L hL
  refine lowerBound_transfer ?_ L hL
  rw [pats_cnf]
  exact h

/-! ### The separation on clauses -/

theorem quot_ge (s : ℕ) (hs : 2 ^ 232 ≤ s) : 7 ≤ s ^ 2 / (2 ^ 149 * 1986) := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have : (2 ^ 232) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
  refine le_trans ?_ this
  norm_num

theorem walkSRMinusVsPRMinus : WalkSRMinusVsPRMinus := by
  intro s hs ℓ hM
  obtain ⟨φ, hφ⟩ := exists_lift_prLowerBound hs hM
  obtain ⟨hev, hodd, -, hD, -, -⟩ := WalkFacts.liftFacts hM (WalkFacts.psi φ)
  have hocc6 : ∀ a, (univ.filter fun t => (WalkFacts.Wr hM φ).lab t = a).card = 6 :=
    WalkFacts.liftW_occ hM (WalkFacts.psi φ)
  have hlab : ∀ a, ∃ t, (WalkFacts.Wr hM φ).lab t = a := fun a => by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hocc6 a]; norm_num)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow hs
  have hd : 1 ≤ 331 * s ^ 10 := by
    have := Nat.one_le_pow 10 s hs1
    omega
  have e := xorOf_toBoard (WalkFacts.Wr hM φ)
  refine ⟨(WalkFacts.Wr hM φ).lab, fun t => !(WalkFacts.Wr hM φ).charge t, hocc6, ?_, ?_, ?_, ?_⟩
  · rw [← e]
    exact walk_occurs _ hlab
  · rw [← e]
    exact xor_unsat hD
  · rw [← e]
    exact walk_btsr _ hev hodd hlab hd
  · rw [← e]
    intro L hL
    have h2 := walk_prLowerBound hφ L hL
    obtain ⟨r, hr⟩ : ∃ r, s ^ 2 / (2 ^ 149 * 1986) = r + 3 :=
      ⟨_, (Nat.sub_add_cancel (le_trans (by norm_num) (quot_ge s hs))).symm⟩
    rw [hr] at h2 ⊢
    rw [show r + 3 - 2 = r + 1 by omega, pow_succ] at h2
    rw [show r + 3 - 3 = r by omega]
    omega

end Redundancy.WalkSeparation
