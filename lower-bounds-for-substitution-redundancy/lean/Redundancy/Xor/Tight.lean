import Redundancy.Xor.TightGraph

/-!
# Polynomial DRAT⁻ refutations of 3-XOR systems

Every unsatisfiable 3-XOR system has a polynomial DRAT⁻ refutation without new variables
(`xor3_dratMinus_poly`). Serves Theorem 6.
-/

/-! ## Tight 3-XOR systems are DRAT⁻-easy

Let `D` be a tight (minimally unsatisfiable) set of 3-XOR constraints. Its
equations form a state: an odd dependency (`Tight.dep`), widths `3`, and
`∑ (|q| − 2) = |D| ≤ n + 1` (`Tight.card_le`, the only place where minimality is used). From any
state, one of the following applies (`solve`):

1. an equation of width `≤ 2`: merge it with another equation reading one of its variables;
2. a *token witness* (two equations sharing `v`, joined by variables read twice other than `v`):
   slide `v` along and merge (`tok_prog`);
3. a variable read `≥ 4` times and an unread variable: split (`split_prog`);
4. a *width-3 witness* (two equations of width `3` joined by variables read twice): slide and merge
   into width `4` (`w3_prog`);
5. otherwise the state has at most `4` equations (`stuck_card`): refute directly.

Each of 1–4 lowers `mu = 5|S| + ∑ₓ (mult x − 2) ≤ 8|D|` at a cost of at most `8256 (|S| + 1)`
lines; every equation read along the way has at most `4` variables, and every intermediate face at
most `7`. Hence **`xorTight : XorTight (2^23) 2`**: every tight set `D` has a DRAT⁻ refutation of
at most `2^23 (|D| + 1)²` steps, using only the variables of the system (definitions reuse variables
that no current face reads).

**`xor3_dratMinus_poly`**: every parity system (3-XOR family) whose faces have no common hole has
a DRAT⁻ refutation with at most `|F| + 2^23 (m + 1)²` steps, `m` the number of constraints. By
Buss–Thapen (LMCS 2021, Thm 3.3) DRAT⁻ and DSPR⁻ are p-equivalent, so this answers positively,
for DSPR⁻ (and DRAT⁻), the question of their whether all unsatisfiable 3-XOR principles have
polynomial-size refutations. -/

namespace Redundancy

namespace XorTight

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf
open DRATvsER DelEasy DRATXor DRATGlobal DRATTight

open scoped symmDiff

variable {n : ℕ}

/-! ### The stuck case -/

theorem sum_card_eq_sum_mult (S : Finset (Eqn n)) :
    ∑ q ∈ S, q.1.card = ∑ x, mult S x := by
  have := sum_card_filter_mem S (fun _ => True)
  simp only [filter_true_of_mem fun _ _ => trivial] at this
  exact this

/-- **A state with no witness is small.** -/
theorem stuck_card {S : Finset (Eqn n)} (hS : Inv S) (h3 : ∀ q ∈ S, 3 ≤ q.1.card)
    (htok : ∀ v, ∀ e ∈ S, ∀ f ∈ S, e ≠ f → v ∈ e.1 → v ∈ f.1 →
      ¬ (g2 S (· ≠ v)).Reachable e f)
    (hw3 : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → e.1.card = 3 → f.1.card = 3 →
      ¬ (g2 S (fun _ => True)).Reachable e f)
    (hsp : (∀ y, mult S y < 4) ∨ (∀ z, mult S z ≠ 0)) : S.card ≤ 4 := by
  classical
  have hc := count_le S (univ.filter fun x => mult S x = 2) (fun x hx => (mem_filter.mp hx).2)
    (S.filter fun q => q.1.card = 3) (filter_subset _ _)
    (fun x hx a ha b hb hab hxa hxb hr => htok x a ha b hb hab hxa hxb
      (hr.mono (g2_mono fun y hy => (mem_erase.mp hy).1)))
    (fun a ha b hb hab hr => hw3 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hr.mono (g2_mono fun _ _ => trivial)))
  -- widths
  have hE := card_filter_add_card_filter_not (s := S) (fun q => q.1.card = 3)
  have hw4 : ∀ q ∈ S.filter (fun q => ¬ q.1.card = 3), q.1.card = 4 := fun q hq => by
    obtain ⟨hq, h⟩ := mem_filter.mp hq
    have := h3 q hq
    have := hS.wide q hq
    omega
  have hsw : ∑ q ∈ S, q.1.card = 3 * (S.filter fun q => q.1.card = 3).card +
      4 * (S.filter fun q => ¬ q.1.card = 3).card := by
    rw [← sum_filter_add_sum_filter_not S (fun q => q.1.card = 3)]
    rw [sum_congr rfl (fun q hq => (mem_filter.mp hq).2), sum_congr rfl hw4]
    simp only [sum_const, smul_eq_mul]
    ring
  have hsp2 : ∑ q ∈ S, (q.1.card - 2) = (S.filter fun q => q.1.card = 3).card +
      2 * (S.filter fun q => ¬ q.1.card = 3).card := by
    have hA : ∑ q ∈ S.filter (fun q => q.1.card = 3), (q.1.card - 2) =
        (S.filter fun q => q.1.card = 3).card := by
      rw [sum_congr rfl (fun q hq => show q.1.card - 2 = 1 by rw [(mem_filter.mp hq).2])]
      simp
    have hB : ∑ q ∈ S.filter (fun q => ¬ q.1.card = 3), (q.1.card - 2) =
        2 * (S.filter fun q => ¬ q.1.card = 3).card := by
      rw [sum_congr rfl (fun q hq => show q.1.card - 2 = 2 by rw [hw4 q hq])]
      simp only [sum_const, smul_eq_mul]
      ring
    rw [← sum_filter_add_sum_filter_not S (fun q => q.1.card = 3), hA, hB]
  -- multiplicities
  have hNh : (univ.filter fun x => ¬ mult S x = 2).filter (fun x => 4 ≤ mult S x) =
      univ.filter fun x => 4 ≤ mult S x := by
    rw [filter_filter]
    congr 1
    ext x
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hmul : ∑ x, mult S x = 2 * (univ.filter fun x => mult S x = 2).card +
      ∑ x ∈ univ.filter (fun x => 4 ≤ mult S x), mult S x := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => mult S x = 2)]
    rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2), sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← sum_filter_add_sum_filter_not (univ.filter fun x => ¬ mult S x = 2)
      (fun x => 4 ≤ mult S x)]
    have h0 : ∑ x ∈ (univ.filter fun x => ¬ mult S x = 2).filter (fun x => ¬ 4 ≤ mult S x),
        mult S x = 0 := by
      refine sum_eq_zero fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨k, hk⟩ := hS.dep.even x
      omega
    rw [h0, add_zero, hNh]
  have hH : 4 * (univ.filter fun x => 4 ≤ mult S x).card ≤
      ∑ x ∈ univ.filter (fun x => 4 ≤ mult S x), mult S x := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2
  have htot := sum_card_eq_sum_mult S
  have hphi := hS.phi
  rcases hsp with hno | hfree
  · have : (univ.filter fun x => 4 ≤ mult S x) = ∅ :=
      filter_eq_empty_iff.mpr fun x _ => by have := hno x; omega
    rw [this, sum_empty] at hmul
    omega
  · have hn : n = (univ.filter fun x => mult S x = 2).card +
        (univ.filter fun x => 4 ≤ mult S x).card := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun x => mult S x = 2)
      rw [card_univ, Fintype.card_fin] at h1
      have h2 : (univ.filter fun x => ¬ mult S x = 2) = univ.filter fun x => 4 ≤ mult S x := by
        ext x
        simp only [mem_filter, mem_univ, true_and]
        obtain ⟨k, hk⟩ := hS.dep.even x
        have := hfree x
        omega
      rw [h2] at h1
      omega
    omega

/-! ### The construction -/

/-- **From any state, a refutation.** -/
theorem solve {base : Finset (Pattern n)} :
    ∀ (m : ℕ) {S : Finset (Eqn n)} {G : Finset (Pattern n)} {B : ℕ}, mu S ≤ m → Inv S →
      Rep G S → Run base G B →
      ∃ H, Run base H (B + 2228224 + 8256 * (m + 1) * (S.card + 1)) ∧ Pattern.empty n ∈ H := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S G B hm hS hR hr
  -- one step
  have hstep : Prog base S (B + 8256 * (S.card + 1)) ∨
      ∃ H, Run base H (B + 2228224) ∧ Pattern.empty n ∈ H := by
    by_cases h0 : ∃ q ∈ S, q.1.card ≤ 2
    · obtain ⟨q, hq, hq2⟩ := h0
      obtain ⟨a, ha⟩ := hS.ne q hq
      obtain ⟨f, hf, hfq, haf⟩ := two_le_mult hS.dep hq ha
      have h1 := card_inter_union (A := q.1) (B := f.1)
      have h2 := card_symmDiff_add q.1 f.1
      have hpos : 0 < (q.1 ∩ f.1).card := card_pos.mpr ⟨a, mem_inter.mpr ⟨ha, haf⟩⟩
      have := hS.wide f hf
      exact Or.inl ((merge_prog hS hR hr hq hf hfq.symm (card_pos.mp hpos) (by omega)
        (by omega)).mono (by omega))
    push Not at h0
    have h3 : ∀ q ∈ S, 3 ≤ q.1.card := fun q hq => h0 q hq
    by_cases htok : ∃ v, ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧ v ∈ e.1 ∧ v ∈ f.1 ∧
        (g2 S (· ≠ v)).Reachable e f
    · obtain ⟨v, e, he, f, hf, hef, hve, hvf, hreach⟩ := htok
      obtain ⟨l, hl⟩ := TPath.of_reachable hreach hef
      have := tok_prog l.length le_rfl hS h3 hR hr hl hve hvf
      have hlen := hl.length_le
      exact Or.inl (this.mono (by omega))
    push Not at htok
    by_cases hsplit : ∃ y z, 4 ≤ mult S y ∧ mult S z = 0
    · obtain ⟨y, z, hy, hz⟩ := hsplit
      exact Or.inl ((split_prog hS hR hr hy hz).mono (by omega))
    push Not at hsplit
    by_cases hw : ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧ e.1.card = 3 ∧ f.1.card = 3 ∧
        (g2 S (fun _ => True)).Reachable e f
    · obtain ⟨e, he, f, hf, hef, h3e, h3f, hreach⟩ := hw
      obtain ⟨l, hl⟩ := TPath.of_reachable hreach hef
      have := w3_prog l.length le_rfl hS h3 hR hr hl h3e h3f
      have hlen := hl.length_le
      exact Or.inl (this.mono (by omega))
    push Not at hw
    have hsp : (∀ y, mult S y < 4) ∨ (∀ z, mult S z ≠ 0) := by
      by_contra hc
      push Not at hc
      obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hc
      exact hsplit y z hy hz
    have h4 := stuck_card hS h3 (fun v e he f hf hef hve hvf hr => htok v e he f hf hef hve hvf hr)
      (fun e he f hf hef h3e h3f hr => hw e he f hf hef h3e h3f hr) hsp
    exact Or.inr (base_refute hS hR hr h4)
  rcases hstep with (⟨H, hH, he⟩ | ⟨S', G', hI', hmu', hc', hR', hr'⟩) | ⟨H, hH, he⟩
  · refine ⟨H, hH.mono ?_, he⟩
    have : 8256 * (S.card + 1) ≤ 8256 * (m + 1) * (S.card + 1) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    linarith
  · have hlt : mu S' < m := lt_of_lt_of_le hmu' hm
    obtain ⟨H, hH, he⟩ := ih (mu S') hlt le_rfl hI' hR' hr'
    refine ⟨H, hH.mono ?_, he⟩
    have h1 : 8256 * (mu S' + 1) * (S'.card + 1) ≤ 8256 * m * (S.card + 1) := by
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hlt (by omega))
    have h2 : 8256 * (m + 1) * (S.card + 1) = 8256 * m * (S.card + 1) + 8256 * (S.card + 1) := by
      ring
    rw [h2]
    linarith
  · exact ⟨H, hH.mono (by omega), he⟩

/-! ### Parity systems -/

section Board

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem card_eqOf_le (T : ParityBoard n ι) (u : ι) : (eqOf T u).1.card ≤ 3 := card_le_three

omit [DecidableEq ι] in
theorem rep_subFaces (T : ParityBoard n ι) (D : Finset ι) :
    Rep (subFaces T D) (D.image (eqOf T)) := by
  classical
  refine ⟨fun q hq => ?_, fun P hP => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    exact xorIn_subFaces T hu
  · obtain ⟨u, hu, B, hB, rfl⟩ := mem_subFaces hP
    exact ⟨eqOf T u, mem_image_of_mem _ hu, (support_of_mem_group hB).le⟩

omit [DecidableEq ι] in
theorem inv_of_tight {T : ParityBoard n ι} {D : Finset ι} (hD : TightBoard T D) :
    Inv (D.image (eqOf T)) := by
  classical
  have hT := tight_of_tightBoard hD
  refine ⟨hT.dep, fun q hq => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := mem_image.mp hq
    exact (card_eqOf_le T u).trans (by norm_num)
  · obtain ⟨u, -, rfl⟩ := mem_image.mp hq
    exact insert_nonempty _ _
  · calc ∑ q ∈ D.image (eqOf T), (q.1.card - 2) ≤ ∑ _q ∈ D.image (eqOf T), 1 :=
          sum_le_sum fun q hq => by
            obtain ⟨u, -, rfl⟩ := mem_image.mp hq
            have := card_eqOf_le T u
            omega
      _ = (D.image (eqOf T)).card := by simp
      _ ≤ n + 1 := hT.card_le

omit [Fintype ι] [DecidableEq ι] in
theorem mu_le (T : ParityBoard n ι) (D : Finset ι) : mu (D.image (eqOf T)) ≤ 8 * D.card := by
  classical
  have hc : (D.image (eqOf T)).card ≤ D.card := card_image_le
  have hk : kap (D.image (eqOf T)) ≤ 3 * D.card := by
    calc kap (D.image (eqOf T)) ≤ ∑ x, mult (D.image (eqOf T)) x :=
          sum_le_sum fun x _ => Nat.sub_le _ _
      _ = ∑ q ∈ D.image (eqOf T), q.1.card := (sum_card_eq_sum_mult _).symm
      _ ≤ ∑ _q ∈ D.image (eqOf T), 3 := sum_le_sum fun q hq => by
          obtain ⟨u, -, rfl⟩ := mem_image.mp hq
          exact card_eqOf_le T u
      _ ≤ 3 * D.card := by rw [sum_const, smul_eq_mul]; omega
  unfold mu
  omega

end Board

/-- **Tight 3-XOR systems have quadratic DRAT⁻ refutations**: `XorTight (2^23) 2`. -/
theorem xorTight : XorTight (2 ^ 23) 2 := by
  classical
  intro n ι _ _ T D hD
  obtain ⟨H, ⟨k, hk, hb⟩, he⟩ := solve (base := subFaces T D) (8 * D.card) (mu_le T D)
    (inv_of_tight hD) (rep_subFaces T D) Run.start
  refine ⟨H, k, hk, he, ?_⟩
  have h1 := card_subFaces_le T D
  have h2 : (D.image (eqOf T)).card ≤ D.card := card_image_le
  have h3 : 8256 * (8 * D.card + 1) * ((D.image (eqOf T)).card + 1) ≤
      8256 * (8 * D.card + 1) * (D.card + 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : 8256 * (8 * D.card + 1) * (D.card + 1) + 4 * D.card + 2228224 ≤
      2 ^ 23 * (D.card + 1) ^ 2 := by
    nlinarith
  omega

/-- **Every unsatisfiable 3-XOR system has a polynomial DRAT⁻ refutation**, with no new
variables: a parity system whose faces have no common hole has a DRAT⁻ refutation of at most
`|F| + 2^23 (m + 1)²` steps (`m` constraints, `F` its faces). -/
theorem xor3_dratMinus_poly {ι : Type} [Fintype ι] [DecidableEq ι] (T : ParityBoard n ι)
    (h : patternHoles (boardFaces T) = ∅) :
    ∃ G k, DelChecked OneLitOrId (boardFaces T) G k ∧ Pattern.empty n ∈ G ∧
      k ≤ (boardFaces T).card + 2 ^ 23 * (Fintype.card ι + 1) ^ 2 :=
  xor_dratMinus_of_xorTight xorTight T h

end XorTight

end Redundancy
