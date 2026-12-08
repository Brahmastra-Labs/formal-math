import Redundancy.Xor.Residual

/-!
# Near-rigid signed maps

A signed map of a balanced, pair-sparse, expanding 3-CNF that moves `t` variables leaves at least
`(h − 3)t` clauses neither satisfied, nor tautological, nor mapped onto a clause. Deterministic.
Used for Theorem 2.
-/

/-! ## Near-inert maps of balanced 3-CNF

`F` is a CNF (clauses as forbidden faces), `σ` a signed map
(`LitSubst`).

* A clause `Q` is **OK** for `σ` (`ClauseOK`) if `σ` kills it, its pull-back is
  self-contradictory, or its pull-back contains a clause of `F`: the three alternatives of
  `InertF`. `σ` is **near-inert modulo `X`** (`NearInert F σ X`) if every clause outside
  `X` is OK; `excSet F σ` is the least such `X`. `NearInert F σ ∅ ↔ InertF F σ`.
* `nrMovedSet σ`: the variables `x` with `σ x ≠ x`.
* `NRHyp F R Δ h δ`: three variables per clause, two distinct clauses share at most one
  variable (**pair sparsity**), every nonempty set of at most `R` clauses reads at least `5/3`
  variables per clause, every variable occurs in at most `Δ` clauses, and **in at least
  `h - δ x` clauses with each sign** (balanced signs, with a deficit `δ x`). The layered model
  of has `Δ = 2P`, `h = P` and `δ x` the number of
  cleaned-up positions reading `x`; pair sparsity is its `sparse_ls` at two clauses.
* **Lonely clauses.** A clause meeting the moved set `M` in exactly one variable `x`:
  - if `σ x` is a constant `b`, the clause is OK iff `σ` kills it, i.e. iff `x` occurs in it
    with the sign `b` makes true (`not_ok_const`): the pull-back keeps two literals, which is no
    clause and no contradiction;
  - if `σ x = ±y`, the clause is OK only if `y` is another variable of the clause
    (`not_ok_ren`): otherwise the pull-back is a width-3 face sharing two variables with the
    clause, so by pair sparsity it is the clause itself, which forces `σ x = x`. By pair sparsity
    at most one clause holds both `x` and `y`.
  So every moved `x` owns at least `h` occurrences that are not OK when lonely
  (`exists_bad_occ`).
* **Expansion** (`sum_inter_le`): the clauses meeting `M` at least twice carry at most `3 |M|`
  occurrences of moved variables (from `5 |E| ≤ 3 |vars E|`, as long as `Δ |M| ≤ R`).

**Where the randomness went.** The task asked for a first moment over signs (`1/8` per clause).
With signs **balanced per variable** none is needed: a constant `b` on `x` falsifies exactly the
occurrences of sign `b`, at least `h` of them, deterministically. The first moment is only
needed for i.i.d. signs (where a variable can have one sign almost everywhere). -/

namespace Redundancy

namespace Cnf

open NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Definitions -/

/-- **A clause is OK for `σ`**: killed, self-contradictory pull-back, or the pull-back contains a
clause (the alternatives of `InertF`). -/
def ClauseOK (F : Finset (Pattern n)) (σ : LitSubst n) (Q : Pattern n) : Prop :=
  σ.Kills Q.fixed ∨ Contra (σ.pull Q.fixed) ∨ ∃ Q' ∈ F, Q'.fixed ⊆ σ.pull Q.fixed

/-- **The exceptional set**: the clauses that are not OK. -/
noncomputable def excSet (F : Finset (Pattern n)) (σ : LitSubst n) : Finset (Pattern n) := by
  classical exact F.filter fun Q => ¬ ClauseOK F σ Q

theorem mem_excSet {F : Finset (Pattern n)} {σ : LitSubst n} {Q : Pattern n} :
    Q ∈ excSet F σ ↔ Q ∈ F ∧ ¬ ClauseOK F σ Q := by
  classical
  simp [excSet]

/-- `σ` moves `x`. -/
def NRMoved (σ : LitSubst n) (x : Fin n) : Prop := σ x ≠ .inr (x, false)

/-- The moved variables. -/
noncomputable def nrMovedSet (σ : LitSubst n) : Finset (Fin n) := by
  classical exact univ.filter fun x => NRMoved σ x

theorem mem_nrMovedSet {σ : LitSubst n} {x : Fin n} : x ∈ nrMovedSet σ ↔ NRMoved σ x := by
  classical
  simp [nrMovedSet]

/-- **The hypotheses**: three variables per clause, pair sparsity, `5/3` expansion up to `R`,
degree at most `Δ`, and at least `h` occurrences of each sign. -/
structure NRHyp (F : Finset (Pattern n)) (R Δ h : ℕ) (δ : Fin n → ℕ) : Prop where
  supp3 : ∀ Q ∈ F, Q.support.card = 3
  pair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1
  exp : ∀ E ⊆ F, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion Pattern.support).card
  deg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ
  bal : ∀ (x : Fin n) (b : Bool), h ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card + δ x

/-! ### Lonely clauses are not OK -/

theorem fixed_card_eq {Q : Pattern n} (h : Q.support.card = 3) : Q.fixed.card = 3 := by
  rw [← h, ← width_eq_card_support]
  rfl

theorem eq_of_mem_fixed {Q : Pattern n} {x : Fin n} {b c : Bool} (hb : (x, b) ∈ Q.fixed)
    (hc : (x, c) ∈ Q.fixed) : b = c := by
  by_contra hne
  cases b <;> cases c
  · exact hne rfl
  · exact Q.consistent x ⟨hc, hb⟩
  · exact Q.consistent x ⟨hb, hc⟩
  · exact hne rfl

theorem not_contra_of_subset {Q : Pattern n} {s : Finset (Fin n × Bool)} (h : s ⊆ Q.fixed) :
    ¬ Contra s := fun ⟨i, h1, h2⟩ => Q.consistent i ⟨h h1, h h2⟩

/-- **A lonely clause through a constant, with the sign the constant makes false, is not OK.** -/
theorem not_ok_const {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {σ : LitSubst n} {Q : Pattern n} (hQ : Q ∈ F) {x : Fin n} {b : Bool}
    (hxb : (x, b) ∈ Q.fixed) (hσ : σ x = .inl b)
    (hrest : ∀ z ∈ Q.support, z ≠ x → σ z = .inr (z, false)) : ¬ ClauseOK F σ Q := by
  have hpull : σ.pull Q.fixed ⊆ Q.fixed.erase (x, b) := by
    intro jb hjb
    obtain ⟨ib, hib, hj⟩ := mem_biUnion.mp hjb
    by_cases hix : ib.1 = x
    · obtain ⟨i, c⟩ := ib
      simp only at hix
      subst hix
      simp [hσ, LitSubst.litPull] at hj
    · have hz := hrest ib.1 ((Pattern.mem_support_iff Q _).mpr ⟨ib.2, hib⟩) hix
      rw [hz] at hj
      simp only [LitSubst.litPull, Bool.xor_false, mem_singleton] at hj
      subst hj
      exact mem_erase.mpr ⟨fun h => hix (congrArg Prod.fst h), hib⟩
  rintro (⟨ib, hib, hk⟩ | hC | ⟨Q', hQ', hsub⟩)
  · by_cases hix : ib.1 = x
    · obtain ⟨i, c⟩ := ib
      simp only at hix hk
      subst hix
      have := eq_of_mem_fixed hxb hib
      subst this
      rw [hσ] at hk
      cases b <;> simp at hk
    · rw [hrest ib.1 ((Pattern.mem_support_iff Q _).mpr ⟨ib.2, hib⟩) hix] at hk
      cases hk
  · exact not_contra_of_subset (hpull.trans (erase_subset _ _)) hC
  · have h1 := card_le_card (hsub.trans hpull)
    rw [fixed_card_eq (h3 Q' hQ'), card_erase_of_mem hxb, fixed_card_eq (h3 Q hQ)] at h1
    omega

/-- The pull-back of a clause whose only moved variable `x` is renamed to `(y, f)`. -/
theorem mem_pull_ren {σ : LitSubst n} {Q : Pattern n} {x y : Fin n} {e f : Bool}
    (hxe : (x, e) ∈ Q.fixed) (hσ : σ x = .inr (y, f))
    (hrest : ∀ z ∈ Q.support, z ≠ x → σ z = .inr (z, false)) {jb : Fin n × Bool} :
    jb ∈ σ.pull Q.fixed ↔ jb = (y, e ^^ f) ∨ (jb ∈ Q.fixed ∧ jb.1 ≠ x) := by
  constructor
  · intro hjb
    obtain ⟨ib, hib, hj⟩ := mem_biUnion.mp hjb
    by_cases hix : ib.1 = x
    · obtain ⟨i, c⟩ := ib
      simp only at hix
      subst hix
      have := eq_of_mem_fixed hxe hib
      subst this
      simp only [hσ, LitSubst.litPull, mem_singleton] at hj
      exact Or.inl hj
    · have hz := hrest ib.1 ((Pattern.mem_support_iff Q _).mpr ⟨ib.2, hib⟩) hix
      rw [hz] at hj
      simp only [LitSubst.litPull, Bool.xor_false, mem_singleton] at hj
      subst hj
      exact Or.inr ⟨hib, hix⟩
  · rintro (rfl | ⟨hj, hjx⟩)
    · exact LitSubst.mem_pull hxe hσ
    · have hz := hrest jb.1 ((Pattern.mem_support_iff Q _).mpr ⟨jb.2, hj⟩) hjx
      have := LitSubst.mem_pull (σ := σ) hj hz
      simpa using this

/-- **A lonely clause through a renamed variable `x ↦ ±y`, with `y` not another variable of the
clause, is not OK** (pair sparsity). -/
theorem not_ok_ren {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    {σ : LitSubst n} {Q : Pattern n} (hQ : Q ∈ F) {x y : Fin n} {e f : Bool}
    (hxe : (x, e) ∈ Q.fixed) (hσ : σ x = .inr (y, f)) (hmv : NRMoved σ x)
    (hy : y = x ∨ y ∉ Q.support)
    (hrest : ∀ z ∈ Q.support, z ≠ x → σ z = .inr (z, false)) : ¬ ClauseOK F σ Q := by
  classical
  have hmem := fun jb => mem_pull_ren (jb := jb) hxe hσ hrest
  rintro (⟨ib, hib, hk⟩ | ⟨i, h1, h2⟩ | ⟨Q', hQ', hsub⟩)
  · by_cases hix : ib.1 = x
    · rw [hix, hσ] at hk; cases hk
    · rw [hrest ib.1 ((Pattern.mem_support_iff Q _).mpr ⟨ib.2, hib⟩) hix] at hk; cases hk
  · rcases (hmem _).mp h1 with h1 | ⟨h1, h1x⟩ <;> rcases (hmem _).mp h2 with h2 | ⟨h2, h2x⟩
    · have := h1.trans h2.symm; simp at this
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      rcases hy with hy | hy
      · exact h2x hy
      · exact hy ((Pattern.mem_support_iff Q _).mpr ⟨false, h2⟩)
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rcases hy with hy | hy
      · exact h1x hy
      · exact hy ((Pattern.mem_support_iff Q _).mpr ⟨true, h1⟩)
    · exact Q.consistent i ⟨h1, h2⟩
  · -- the pull-back has at most three literals, so it is `Q'`
    have hle : (σ.pull Q.fixed).card ≤ 3 :=
      (card_pull_le σ Q.fixed).trans (fixed_card_eq (h3 Q hQ)).le
    have heq : Q'.fixed = σ.pull Q.fixed :=
      eq_of_subset_of_card_le hsub (by rw [fixed_card_eq (h3 Q' hQ')]; exact hle)
    -- `Q'` contains the two other variables of `Q`
    have hsubs : Q.support.erase x ⊆ Q.support ∩ Q'.support := by
      intro z hz
      obtain ⟨hzx, hzQ⟩ := mem_erase.mp hz
      obtain ⟨c, hc⟩ := (Pattern.mem_support_iff Q z).mp hzQ
      refine mem_inter.mpr ⟨hzQ, (Pattern.mem_support_iff Q' z).mpr ⟨c, ?_⟩⟩
      rw [heq]
      exact (hmem _).mpr (Or.inr ⟨hc, hzx⟩)
    have hxQ : x ∈ Q.support := (Pattern.mem_support_iff Q x).mpr ⟨e, hxe⟩
    have h2 := card_le_card hsubs
    rw [card_erase_of_mem hxQ, h3 Q hQ] at h2
    have hQQ : Q = Q' := by
      by_contra hne
      have := hpair Q hQ Q' hQ' hne
      omega
    subst hQQ
    have hx := (hmem (x, e)).mp (heq ▸ hxe)
    rcases hx with hx | ⟨-, hx⟩
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, hef⟩ := hx
      have hf : f = false := by revert hef; cases e <;> cases f <;> simp
      exact hmv (hσ.trans (by rw [hf]))
    · exact hx rfl

/-! ### Each moved variable owns `h` bad occurrences -/

/-- **At most one clause holds two given variables** (pair sparsity). -/
theorem card_filter_two_le {F : Finset (Pattern n)}
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1) {x y : Fin n}
    (hxy : x ≠ y) : (F.filter fun Q => x ∈ Q.support ∧ y ∈ Q.support).card ≤ 1 := by
  refine card_le_one.mpr fun Q hQ Q' hQ' => ?_
  obtain ⟨hQF, hx, hy⟩ := mem_filter.mp hQ
  obtain ⟨hQF', hx', hy'⟩ := mem_filter.mp hQ'
  by_contra hne
  have h1 := hpair Q hQF Q' hQF' hne
  have h2 : ({x, y} : Finset (Fin n)) ⊆ Q.support ∩ Q'.support := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨hx, hx'⟩
    · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hy, hy'⟩
  have := card_le_card h2
  rw [card_pair hxy] at this
  omega

theorem card_filter_supp_ge {F : Finset (Pattern n)} {R Δ h : ℕ} {δ : Fin n →
    ℕ} (H : NRHyp F R Δ h δ)
    (x : Fin n) : 2 * h ≤ (F.filter fun Q => x ∈ Q.support).card + 2 * δ x := by
  classical
  have hd : Disjoint (F.filter fun Q => (x, true) ∈ Q.fixed)
      (F.filter fun Q => (x, false) ∈ Q.fixed) := by
    rw [disjoint_filter]
    intro Q _ ht hf
    exact Q.consistent x ⟨ht, hf⟩
  have hsub : (F.filter fun Q => (x, true) ∈ Q.fixed) ∪ (F.filter fun Q => (x, false) ∈ Q.fixed)
      ⊆ F.filter fun Q => x ∈ Q.support := by
    intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ <;> obtain ⟨hQF, hb⟩ := mem_filter.mp hQ <;>
      exact mem_filter.mpr ⟨hQF, (Pattern.mem_support_iff Q x).mpr ⟨_, hb⟩⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hd] at this
  have := H.bal x true
  have := H.bal x false
  omega

/-- **Bad occurrences.** For a moved `x` there are at least `h` clauses through `x` that are not
OK whenever `x` is their only moved variable. -/
theorem exists_bad_occ {F : Finset (Pattern n)} {R Δ h : ℕ} {δ : Fin n → ℕ} (H : NRHyp F R Δ h δ)
    {σ : LitSubst n} {x : Fin n} (hmv : NRMoved σ x) :
    ∃ P ⊆ F, h ≤ P.card + δ x ∧ ∀ Q ∈ P, x ∈ Q.support ∧
      ((∀ z ∈ Q.support, z ≠ x → σ z = .inr (z, false)) → ¬ ClauseOK F σ Q) := by
  classical
  cases hσ : σ x with
  | inl b =>
    refine ⟨F.filter fun Q => (x, b) ∈ Q.fixed, filter_subset _ _, H.bal x b, fun Q hQ => ?_⟩
    obtain ⟨hQF, hxb⟩ := mem_filter.mp hQ
    exact ⟨(Pattern.mem_support_iff Q x).mpr ⟨b, hxb⟩,
      fun hrest => not_ok_const H.supp3 hQF hxb hσ hrest⟩
  | inr p =>
    obtain ⟨y, f⟩ := p
    set P := (F.filter fun Q => x ∈ Q.support) \
      (F.filter fun Q => x ∈ Q.support ∧ y ∈ Q.support ∧ y ≠ x) with hP
    refine ⟨P, sdiff_subset.trans (filter_subset _ _), ?_, fun Q hQ => ?_⟩
    · have h1 := card_filter_supp_ge H x
      have h2 : (F.filter fun Q => x ∈ Q.support ∧ y ∈ Q.support ∧ y ≠ x).card ≤ 1 := by
        by_cases hxy : x = y
        · rw [filter_false_of_mem fun Q _ hQ => hQ.2.2 hxy.symm]; simp
        · refine le_trans (card_le_card fun Q hQ => ?_) (card_filter_two_le H.pair hxy)
          obtain ⟨hQF, hx, hy, -⟩ := mem_filter.mp hQ
          exact mem_filter.mpr ⟨hQF, hx, hy⟩
      have h3 : (F.filter fun Q => x ∈ Q.support).card ≤ P.card +
          (F.filter fun Q => x ∈ Q.support ∧ y ∈ Q.support ∧ y ≠ x).card :=
        card_le_card_sdiff_add_card
      omega
    · obtain ⟨hQ1, hQ2⟩ := mem_sdiff.mp hQ
      obtain ⟨hQF, hx⟩ := mem_filter.mp hQ1
      refine ⟨hx, fun hrest => ?_⟩
      obtain ⟨e, hxe⟩ := (Pattern.mem_support_iff Q x).mp hx
      have hy : y = x ∨ y ∉ Q.support := by
        by_contra hc
        push Not at hc
        exact hQ2 (mem_filter.mpr ⟨hQF, hx, hc.2, hc.1⟩)
      exact not_ok_ren H.supp3 H.pair hQF hxe hσ hmv hy hrest

/-! ### Expansion bounds the non-lonely occurrences -/

/-- **The clauses meeting `M` at least twice carry at most `3 |M|` occurrences of `M`.** -/
theorem sum_inter_le {F : Finset (Pattern n)} {R Δ h : ℕ} {δ : Fin n → ℕ} (H : NRHyp F R Δ h δ)
    (M : Finset (Fin n)) (hR : Δ * M.card ≤ R) :
    ∑ Q ∈ F.filter (fun Q => 2 ≤ (Q.support ∩ M).card), (Q.support ∩ M).card ≤ 3 * M.card := by
  classical
  set E := F.filter (fun Q => 2 ≤ (Q.support ∩ M).card) with hE
  set a := ∑ Q ∈ E, (Q.support ∩ M).card with ha
  rcases E.eq_empty_or_nonempty with h0 | hne
  · rw [ha, h0, sum_empty]; omega
  have hEF : E ⊆ F := filter_subset _ _
  -- `|E| ≤ Δ |M| ≤ R`
  have hEc : E.card ≤ R := by
    have hsub : E ⊆ M.biUnion fun x => F.filter fun Q => x ∈ Q.support := by
      intro Q hQ
      obtain ⟨hQF, h2⟩ := mem_filter.mp hQ
      obtain ⟨x, hx⟩ : (Q.support ∩ M).Nonempty := card_pos.mp (by omega)
      exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2, mem_filter.mpr ⟨hQF, (mem_inter.mp hx).1⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun x _ => H.deg x).trans ?_
    rw [sum_const, smul_eq_mul]
    linarith [hR]
  have hexp := H.exp E hEF hne hEc
  -- variables of `E`
  have hvars : (E.biUnion Pattern.support).card ≤ M.card + ∑ Q ∈ E, (Q.support \ M).card := by
    have hsub : E.biUnion Pattern.support ⊆ M ∪ E.biUnion fun Q => Q.support \ M := by
      intro z hz
      obtain ⟨Q, hQ, hzQ⟩ := mem_biUnion.mp hz
      by_cases hzM : z ∈ M
      · exact mem_union_left _ hzM
      · exact mem_union_right _ (mem_biUnion.mpr ⟨Q, hQ, mem_sdiff.mpr ⟨hzQ, hzM⟩⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hsplit : ∑ Q ∈ E, (Q.support \ M).card + a = 3 * E.card := by
    rw [ha, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun Q hQ => ?_
    rw [card_sdiff_add_card_inter, H.supp3 Q (hEF hQ)]
  have h2E : 2 * E.card ≤ a := by
    rw [ha, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun Q hQ => (mem_filter.mp hQ).2
  omega

/-- **Near-rigidity of balanced expanding 3-CNF.** A signed map moving `t` variables, with
`Δ t ≤ R`, has at least `(h - 3) t` clauses that are not OK. -/
theorem card_excSet_ge {F : Finset (Pattern n)} {R Δ h : ℕ} {δ : Fin n → ℕ} (H : NRHyp F R Δ h δ)
    (σ : LitSubst n) (hR : Δ * (nrMovedSet σ).card ≤ R) :
    (h - 3) * (nrMovedSet σ).card ≤ (excSet F σ).card + ∑ x ∈ nrMovedSet σ, δ x := by
  classical
  set M := nrMovedSet σ with hM
  set E := F.filter (fun Q => 2 ≤ (Q.support ∩ M).card) with hE
  -- the bad lonely clauses of each moved variable
  let B : Fin n → Finset (Pattern n) := fun x =>
    F.filter fun Q => Q.support ∩ M = {x} ∧ ¬ ClauseOK F σ Q
  have hBdisj : (M : Set (Fin n)).PairwiseDisjoint B := by
    intro x _ x' _ hxx'
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro Q _ h1 h2
    exact hxx' (singleton_injective (h1.1.symm.trans h2.1))
  have hBsub : M.biUnion B ⊆ excSet F σ := by
    intro Q hQ
    obtain ⟨x, -, hQx⟩ := mem_biUnion.mp hQ
    obtain ⟨hQF, -, hnok⟩ := mem_filter.mp hQx
    exact mem_excSet.mpr ⟨hQF, hnok⟩
  have hBcard : ∑ x ∈ M, (B x).card ≤ (excSet F σ).card := by
    rw [← card_biUnion hBdisj]
    exact card_le_card hBsub
  -- per variable: `h ≤ |B x| + #(clauses of E through x)`
  have hper : ∀ x ∈ M, h ≤ (B x).card + (E.filter fun Q => x ∈ Q.support).card + δ x := by
    intro x hx
    obtain ⟨P, hPF, hPc, hP⟩ := exists_bad_occ H (mem_nrMovedSet.mp hx)
    refine hPc.trans (Nat.add_le_add_right
      ((card_le_card fun Q hQ => ?_).trans (card_union_le _ _)) _)
    obtain ⟨hxQ, hbad⟩ := hP Q hQ
    have hQF := hPF hQ
    by_cases h2 : 2 ≤ (Q.support ∩ M).card
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hQF, h2⟩, hxQ⟩)
    · have hxQM : x ∈ Q.support ∩ M := mem_inter.mpr ⟨hxQ, hx⟩
      have hone : Q.support ∩ M = {x} := by
        refine (eq_singleton_iff_unique_mem.mpr ⟨hxQM, fun z hz => ?_⟩)
        by_contra hzx
        have : ({x, z} : Finset (Fin n)) ⊆ Q.support ∩ M := by
          intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact hxQM
          · rw [mem_singleton.mp hw]; exact hz
        have := card_le_card this
        rw [card_pair (Ne.symm hzx)] at this
        omega
      refine mem_union_left _ (mem_filter.mpr ⟨hQF, hone, hbad fun z hz hzx => ?_⟩)
      by_contra hmz
      have : z ∈ Q.support ∩ M := mem_inter.mpr ⟨hz, mem_nrMovedSet.mpr hmz⟩
      rw [hone] at this
      exact hzx (mem_singleton.mp this)
  -- double counting the occurrences in `E`
  have hdc : ∑ x ∈ M, (E.filter fun Q => x ∈ Q.support).card =
      ∑ Q ∈ E, (Q.support ∩ M).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M) (t := E)
      (r := fun x Q => x ∈ Q.support)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine sum_congr rfl fun Q _ => ?_
    congr 1
    ext z
    simp [and_comm]
  have hsum : h * M.card ≤ (excSet F σ).card + 3 * M.card + ∑ x ∈ M, δ x := by
    calc h * M.card = ∑ _x ∈ M, h := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ M, ((B x).card + (E.filter fun Q => x ∈ Q.support).card + δ x) :=
          sum_le_sum hper
      _ = ∑ x ∈ M, (B x).card + ∑ Q ∈ E, (Q.support ∩ M).card + ∑ x ∈ M, δ x := by
          rw [sum_add_distrib, sum_add_distrib, hdc]
      _ ≤ (excSet F σ).card + 3 * M.card + ∑ x ∈ M, δ x :=
          Nat.add_le_add_right (Nat.add_le_add hBcard (sum_inter_le H M hR)) _
  rw [Nat.sub_mul]
  omega

/-! ### Partial assignments and restricted autarkies -/

end Cnf

end Redundancy
