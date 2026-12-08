import Redundancy.Separation.WalkCutWin

/-!
# The separation of SR⁻ from PR⁻

The separation of `Redundancy/Separation/WalkCutWin.lean`, restated so that the walk system it
produces is visibly a lift of a fixed base sequence, together with the deterministic facts that then
apply. Serves Proposition 10.
-/

namespace Redundancy.WalkSeparation

open Finset Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.SRversusPR

variable {ℓ d : ℕ}

/-- **The witnesses of `Walk.proof`, recorded**: the identity, or (only on a unit line
"label `s` is on") the flip of the kernel element `ker s`. -/
def WalkWit (W : Walk ℓ d) (A : Pattern (ℓ + 2 + d)) (σ : LitSubst (ℓ + 2 + d)) : Prop :=
  σ = LitSubst.id _ ∨ ∃ s, A = unit (W.lbl s) true ∧ σ = NearAutomorphism.flip (W.ker s)

namespace WalkW

variable (W : Walk ℓ d)

theorem units_checked (hev : W.EvenLabels) {k : ℕ} (hk : k ≤ d) :
    LineCheckedBy (WalkWit W) (board W.toBoard) (W.units k) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    unfold Walk.units
    rw [dif_pos (by omega)]
    refine .subst (NearAutomorphism.flip (W.ker ⟨k, by omega⟩)) (Or.inr ⟨_, rfl, rfl⟩)
      (ih (by omega)) ?_
    refine kernel_flip_srCheck_of W.toBoard _ (W.ker_even hev _) (Finset.mem_insert_self _ _) true
      Finset.subset_union_left ?_
    intro P hP hPb ib hib
    have hPL : P ∈ W.units k := by
      rcases Finset.mem_union.mp hP with h | h
      · exact absurd h hPb
      · exact List.mem_toFinset.mp h
    obtain ⟨s, hs, rfl⟩ := W.mem_units hPL
    have : ib = (W.lbl s, true) := by simpa [unit] using hib
    subst this
    rw [Walk.mem_ker_lbl]
    intro h
    rw [h] at hs
    simp at hs

theorem chain_checked (hev : W.EvenLabels) {k : ℕ} (hk : k ≤ ℓ + 1) :
    LineCheckedBy (WalkWit W) (board W.toBoard) (W.chain k) := by
  induction k with
  | zero => exact units_checked W hev le_rfl
  | succ k ih =>
    have ih := ih (by omega)
    unfold Walk.chain
    rw [dif_pos (by omega)]
    have hstep : ∀ (a : Bool) (F : Finset (Pattern (ℓ + 2 + d))),
        board W.toBoard ∪ (W.chain k).toFinset ⊆ F →
        UnitRefutable F (W.A ⟨k, by omega⟩ a).fixed := by
      intro a F hF
      have hbF : board W.toBoard ⊆ F := Finset.subset_union_left.trans hF
      have hmem : ∀ P ∈ W.chain k, P ∈ F := fun P hP =>
        hF (Finset.mem_union_right _ (List.mem_toFinset.mpr hP))
      set t : Fin (ℓ + 2) := ⟨k, by omega⟩ with ht
      have hU : unit (W.lbl (W.lab t)) true ∈ F :=
        hmem _ (W.units_sub_chain k (W.unit_mem_units _ (W.lab t).isLt))
      refine W.rup_step hbF t hU (c := a ^^ bpre W.cf k) (w := !(a ^^ bpre W.cf (k + 1)))
        ?_ (W.charge_step a k (by omega)) ?_
      · simp only [Walk.A, Walk.pair, Finset.mem_insert, Finset.mem_singleton]
        right
        rw [W.cyc_succ_eq k (by omega)]
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · have h0 : (W.cyc t, a) ∈ insert (W.cyc t, !(a ^^ bpre W.cf 0))
              (insert (W.lbl (W.lab t), false) (W.A ⟨0, by omega⟩ a).fixed) := by
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            simp only [Walk.A, Walk.pair, Finset.mem_insert, Finset.mem_singleton]
            left
            rfl
          have h1 : (W.cyc t, !a) ∈ insert (W.cyc t, !(a ^^ bpre W.cf 0))
              (insert (W.lbl (W.lab t), false) (W.A ⟨0, by omega⟩ a).fixed) := by
            rw [show bpre W.cf 0 = false from rfl, Bool.xor_false]
            exact Finset.mem_insert_self _ _
          cases a
          · exact .clash _ h1 h0
          · exact .clash _ h0 h1
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          refine .conflict (hmem _ (W.A_mem_chain ⟨k', by omega⟩ (by simp) a)) ?_
          intro ib hib
          simp only [Walk.A, Walk.pair, Finset.mem_insert, Finset.mem_singleton] at hib
          rcases hib with rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
              simp [Walk.A, Walk.pair]))
          · have : W.cyc (⟨k', by omega⟩ : Fin (ℓ + 1)).succ = W.cyc t := by
              rw [Walk.cyc_inj, Fin.ext_iff]
              simp [ht]
            rw [this]
            exact Finset.mem_insert_self _ _
    refine .subst (LitSubst.id _) (Or.inl rfl) ?_ (srCheck_of_unitRefutable
      (hstep true _ ?_) _)
    · refine .subst (LitSubst.id _) (Or.inl rfl) ih (srCheck_of_unitRefutable
        (hstep false _ le_rfl) _)
    · intro P hP
      rcases Finset.mem_union.mp hP with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))

theorem proof_checked (hev : W.EvenLabels) (hodd : W.OddCharge) :
    LineCheckedBy (WalkWit W) (board W.toBoard) W.proof := by
  have hc := chain_checked W hev (le_refl (ℓ + 1))
  have hlast : ∀ (a : Bool) (F : Finset (Pattern (ℓ + 2 + d))),
      board W.toBoard ∪ (W.chain (ℓ + 1)).toFinset ⊆ F →
      UnitRefutable F (unit (W.cyc 0) a).fixed := by
    intro a F hF
    have hbF : board W.toBoard ⊆ F := Finset.subset_union_left.trans hF
    have hmem : ∀ P ∈ W.chain (ℓ + 1), P ∈ F := fun P hP =>
      hF (Finset.mem_union_right _ (List.mem_toFinset.mpr hP))
    set t : Fin (ℓ + 2) := Fin.last (ℓ + 1) with ht
    have hU : unit (W.lbl (W.lab t)) true ∈ F :=
      hmem _ (W.units_sub_chain _ (W.unit_mem_units _ (W.lab t).isLt))
    have htot := W.bpre_cf_total hodd
    rw [bpre_succ, show W.cf (ℓ + 1) = W.cf (t : ℕ) by simp [ht], Walk.cf_val] at htot
    refine W.rup_step hbF t hU (c := a ^^ bpre W.cf (ℓ + 1)) (w := a) ?_ ?_ ?_
    · have : t + 1 = 0 := by
        rw [Fin.ext_iff, Fin.val_add_one]
        simp [ht]
      rw [this]
      simp [unit]
    · revert htot
      cases a <;> cases bpre W.cf (ℓ + 1) <;> cases W.charge t <;> simp
    · refine .conflict (hmem _ (W.A_mem_chain ⟨ℓ, by omega⟩ (by simp) a)) ?_
      intro ib hib
      simp only [Walk.A, Walk.pair, Finset.mem_insert, Finset.mem_singleton] at hib
      rcases hib with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [unit]))
      · have : W.cyc (⟨ℓ, by omega⟩ : Fin (ℓ + 1)).succ = W.cyc t := by
          rw [Walk.cyc_inj, Fin.ext_iff]
          simp [ht]
        rw [this]
        exact Finset.mem_insert_self _ _
  have hsub : ∀ (Q : Pattern (ℓ + 2 + d)) (L : List (Pattern (ℓ + 2 + d))),
      board W.toBoard ∪ L.toFinset ⊆ board W.toBoard ∪ (Q :: L).toFinset := by
    intro Q L P hP
    rcases Finset.mem_union.mp hP with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
  have h1 : LineCheckedBy (WalkWit W) (board W.toBoard)
      (unit (W.cyc 0) false :: W.chain (ℓ + 1)) :=
    .subst (LitSubst.id _) (Or.inl rfl) hc (srCheck_of_unitRefutable (hlast false _ le_rfl) _)
  have h2 : LineCheckedBy (WalkWit W) (board W.toBoard)
      (unit (W.cyc 0) true :: unit (W.cyc 0) false :: W.chain (ℓ + 1)) :=
    .subst (LitSubst.id _) (Or.inl rfl) h1 (srCheck_of_unitRefutable
      (hlast true _ (hsub _ _)) _)
  refine .subst (LitSubst.id _) (Or.inl rfl) h2 (srCheck_of_unitRefutable ?_ _)
  have hT : unit (W.cyc 0) true ∈ board W.toBoard ∪
      (unit (W.cyc 0) true :: unit (W.cyc 0) false :: W.chain (ℓ + 1)).toFinset :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
  have hF : unit (W.cyc 0) false ∈ board W.toBoard ∪
      (unit (W.cyc 0) true :: unit (W.cyc 0) false :: W.chain (ℓ + 1)).toFinset :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ List.mem_cons_self))
  exact .unit (W.cyc 0) true hT (by simp [unit]) (.conflict hF (by simp [unit]))

/-! ### The list `Walk.proof`, cut into its flip part and its RUP part -/

/-- The chain lines without the flip lines underneath. -/
def topA : ℕ → List (Pattern (ℓ + 2 + d))
  | 0 => []
  | k + 1 => if h : k < ℓ + 1 then W.A ⟨k, h⟩ true :: W.A ⟨k, h⟩ false :: topA k else topA k

theorem chain_eq (k : ℕ) : W.chain k = topA W k ++ W.units d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Walk.chain topA
    split_ifs
    · rw [ih]; rfl
    · exact ih

/-- The lines of `Walk.proof` above the flip lines. -/
def top : List (Pattern (ℓ + 2 + d)) :=
  Pattern.empty _ :: unit (W.cyc 0) true :: unit (W.cyc 0) false :: topA W (ℓ + 1)

theorem proof_eq : W.proof = top W ++ W.units d := by
  simp only [Walk.proof, top, chain_eq, List.cons_append]

theorem mem_topA {k : ℕ} {P : Pattern (ℓ + 2 + d)} (h : P ∈ topA W k) :
    ∃ j a, P = W.A j a := by
  induction k with
  | zero => simp [topA] at h
  | succ k ih =>
    unfold topA at h
    split_ifs at h with hk
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, _, rfl⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, _, rfl⟩
      exact ih h
    · exact ih h

/-- **No line of the RUP part is a label unit**, so its witnesses are all the identity. -/
theorem top_not_labelUnit {P : Pattern (ℓ + 2 + d)} (hP : P ∈ top W) (s : Fin d) :
    P ≠ unit (W.lbl s) true := by
  intro he
  have hfix : P.fixed = {(W.lbl s, true)} := by rw [he]; rfl
  simp only [top, List.mem_cons] at hP
  rcases hP with rfl | rfl | rfl | hP
  · simp [Pattern.empty] at hfix
  · have := congrArg (fun S => (W.cyc 0, true) ∈ S) hfix
    simp [unit, W.cyc_ne_lbl] at this
  · have := congrArg (fun S => (W.cyc 0, false) ∈ S) hfix
    simp [unit, W.cyc_ne_lbl] at this
  · obtain ⟨j, a, rfl⟩ := mem_topA W hP
    have := congrArg (fun S => (W.cyc 0, a) ∈ S) hfix
    simp [Walk.A, Walk.pair, W.cyc_ne_lbl] at this

theorem length_proof_le (hd : 1 ≤ d) : W.proof.length ≤ 2 * (ℓ + 2 + d) := by
  rw [W.length_proof]
  omega

end WalkW

/-! ### The separation of `Redundancy/Separation/WalkCutWin.lean`, with its walk system named -/

section Sep

open Redundancy.WalkCutWin Redundancy.WalkFacts Redundancy.SafeRestrictions Redundancy.RandomXor

variable {s : ℕ}

/-- **The PR⁻ lower bound of `WalkCutWin.sep_srMinus_prMinus`, on a named lift `Wr hM φ`.** The
proof
is that of `WalkCutWin.sep_srMinus_prMinus_of_win` and `WalkCutWin.sep_srMinus_prMinus`, keeping
the lift `φ` in the conclusion. -/
theorem exists_lift_prLowerBound (hs : 2 ^ 232 ≤ s) {ℓ : ℕ} (hM : ℓ + 2 = 1986 * s ^ 10) :
    ∃ φ : Fin 1986 → Equiv.Perm (Fin (s ^ 10)),
      ∀ L : List (Pattern (ℓ + 2 + 331 * s ^ 10)),
        LineCheckedBy (fun _ σ => PRWidthAtMost (ℓ + 2 + 331 * s ^ 10) σ)
          (board (Wr hM φ).toBoard) L →
        RedundancyRefutes (board (Wr hM φ).toBoard) L →
          2 ^ (s ^ 2 / (2 ^ 149 * 1986) - 2) ≤ 2 * L.length := by
  have hcut : 2 * (univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin (s ^ 10)) =>
      ¬ Cut0Win (Wr hM φ) (rigG * s ^ 6)).card ≤ (s ^ 10).factorial ^ 1986 := by
    refine card_winBad_le hM ?_ ?_ ?_
    · have : 2 ^ 10 ≤ s ^ 10 := Nat.pow_le_pow_left (le_trans (by norm_num) hs) 10
      omega
    · have hs1 : 1 ≤ s := le_trans (Nat.one_le_two_pow) hs
      have : 1 ≤ s ^ 6 := Nat.one_le_pow _ _ hs1
      have hrig : 112 ≤ rigG := by simp only [rigG]; norm_num
      nlinarith
    · obtain ⟨-, hc2, -⟩ := big_consts hs
      have h5 : 5 * rigG ≤ s ^ 4 := by
        refine le_trans ?_ hc2
        simp only [expC, rigG]; norm_num
      calc 5 * (rigG * s ^ 6) = (5 * rigG) * s ^ 6 := by ring
        _ ≤ s ^ 4 * s ^ 6 := Nat.mul_le_mul_right _ h5
        _ = s ^ 10 := by rw [← pow_add]
  obtain ⟨φ, hφ⟩ := exists_good_liftW hs rfl hM hcut
  obtain ⟨-, -, hc3⟩ := big_consts hs
  have hs1 : 1 ≤ s := le_trans (Nat.one_le_two_pow) hs
  have hrig : 0 < rigG := by simp only [rigG]; norm_num
  have hdiv : rigG * s ^ 6 / rigG = s ^ 6 := by
    rw [Nat.mul_div_cancel_left _ hrig]
  have hs6 : 1 ≤ s ^ 6 := Nat.one_le_pow _ _ hs1
  have hlo : 2 ^ 149 * (ℓ + 2) ≤ (rigG * s ^ 6 / rigG + 1) ^ 2 := by
    rw [hdiv, hM]
    calc 2 ^ 149 * (1986 * s ^ 10) = (2 ^ 149 * 1986) * s ^ 10 := by ring
      _ ≤ s ^ 2 * s ^ 10 := Nat.mul_le_mul_right _ hc3
      _ = (s ^ 6) ^ 2 := by rw [← pow_add, ← pow_mul]
      _ ≤ (s ^ 6 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
  have hhi : rigG * s ^ 6 / rigG + 1 ≤ 2 ^ 68 * (ℓ + 2) := by
    rw [hdiv, hM]
    have : s ^ 6 ≤ s ^ 10 := Nat.pow_le_pow_right hs1 (by norm_num)
    have : 1 ≤ s ^ 10 := Nat.one_le_pow _ _ hs1
    nlinarith
  obtain ⟨-, hPR⟩ := sep_of_randomW hM (psi φ) hφ (by rw [hdiv]; exact hs6) hlo hhi
  refine ⟨φ, fun L hL href => le_trans (Nat.pow_le_pow_right (by norm_num) ?_)
    (hPR L hL href)⟩
  rw [hdiv, hM]
  have key : s ^ 2 / (2 ^ 149 * 1986) ≤ (s ^ 6 + 1) ^ 2 / (2 ^ 149 * (1986 * s ^ 10)) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc s ^ 2 / (2 ^ 149 * 1986) * (2 ^ 149 * (1986 * s ^ 10))
        = (s ^ 2 / (2 ^ 149 * 1986) * (2 ^ 149 * 1986)) * s ^ 10 := by ring
      _ ≤ s ^ 2 * s ^ 10 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (s ^ 6) ^ 2 := by rw [← pow_add, ← pow_mul]
      _ ≤ (s ^ 6 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
  omega

end Sep

end Redundancy.WalkSeparation
