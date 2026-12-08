import Mathlib

/-!
# The lopsided local lemma on a finite uniform space

The lopsided local lemma, and the two counting facts about pinned bijections that feed it. Used for
Appendix A.
-/

/-! ## The lopsided local lemma for random bijections

`Ω` is a finite set with the counting measure, `bad i` are events.

* `lll_cond`, `lll_prod`: **the lopsided local lemma** (Erdős–Spencer), in counting form.
  Suppose every event `i ∈ U` has a weight `0 ≤ x i ≤ 1`, the weights of the events adjacent to
  `i` sum to at most `1/2`, and for every set `S ⊆ U` of events not adjacent to `i`
  `2 · #(bad i ∧ no event of S) ≤ x i · #(no event of S)`. Then
  `∏_{i ∈ U} (1 − x i) · #Ω ≤ #(no event of U)`. No independence is assumed, only the displayed
  one-sided inequality.
* `exp_le_prod_one_sub`: `exp (−2 ∑ x) ≤ ∏ (1 − x)` for weights in `[0, 1/2]`.
* A **pin set** `A` is a finite set of pairs (slot, copy); a bijection `ω` *holds* `A` if
  `ω s = c` for every `(s, c) ∈ A`. Two pin sets are adjacent (`PAdj`) if they share a slot or
  share a copy.
* `card_pin_neg`: for a family `𝔖` of pin sets none adjacent to `A`,
  `#(ω holds A, holds no B ∈ 𝔖) · (m − |A|)^{|A|} ≤ #(ω holds no B ∈ 𝔖)`. Proof: change the
  value at one pinned slot by a transposition of copies; this cannot create a pin of `𝔖`, and
  it is injective.
* `card_pin_lower`: if some bijection holds `A`, then `#(all bijections) ≤ #(ω holds A) · m^{|A|}`.
* `pin_lll_hyp`: the two together, in the form the local lemma wants. -/

namespace Redundancy

namespace Cnf

namespace ConfigurationLocalLemma

open Finset

/-! ### The local lemma -/

section LLL

variable {Ω ι : Type*} [Fintype Ω]

open Classical in
/-- The points avoiding every event of `S`. -/
noncomputable def good (bad : ι → Ω → Prop) (S : Finset ι) : Finset Ω :=
  univ.filter fun ω => ∀ j ∈ S, ¬ bad j ω

open Classical in
/-- The points in event `i` avoiding every event of `S`. -/
noncomputable def badGood (bad : ι → Ω → Prop) (i : ι) (S : Finset ι) : Finset Ω :=
  univ.filter fun ω => bad i ω ∧ ∀ j ∈ S, ¬ bad j ω

theorem card_good_insert [DecidableEq ι] (bad : ι → Ω → Prop) (j : ι) (S : Finset ι) :
    ((good bad (insert j S)).card : ℝ) = (good bad S).card - (badGood bad j S).card := by
  classical
  have h1 : good bad (insert j S) = (good bad S).filter fun ω => ¬ bad j ω := by
    ext ω
    simp only [good, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
    tauto
  have h2 : badGood bad j S = (good bad S).filter fun ω => ¬ ¬ bad j ω := by
    ext ω
    simp only [good, badGood, mem_filter, mem_univ, true_and, not_not]
    tauto
  have h3 := Finset.card_filter_add_card_filter_not (s := good bad S) (fun ω => ¬ bad j ω)
  rw [← h1, ← h2] at h3
  have : ((good bad (insert j S)).card : ℝ) + (badGood bad j S).card = (good bad S).card := by
    exact_mod_cast h3
  linarith

theorem card_badGood_anti (bad : ι → Ω → Prop) (i : ι) {S T : Finset ι} (h : S ⊆ T) :
    (badGood bad i T).card ≤ (badGood bad i S).card := by
  classical
  refine card_le_card fun ω hω => ?_
  simp only [badGood, mem_filter, mem_univ, true_and] at hω ⊢
  exact ⟨hω.1, fun j hj => hω.2 j (h hj)⟩

/-- **The lopsided local lemma, conditional form.** -/
theorem lll_cond (bad : ι → Ω → Prop) (adj : ι → ι → Prop) (x : ι → ℝ) (U : Finset ι)
    (hx0 : ∀ i ∈ U, 0 ≤ x i) (hx1 : ∀ i ∈ U, x i ≤ 1)
    (hnb : ∀ i ∈ U, ∀ T ⊆ U, (∀ j ∈ T, adj i j) → ∑ j ∈ T, x j ≤ 1 / 2)
    (hneg : ∀ i ∈ U, ∀ S ⊆ U, (∀ j ∈ S, ¬ adj i j) →
      2 * ((badGood bad i S).card : ℝ) ≤ x i * (good bad S).card) :
    ∀ S ⊆ U, ∀ i ∈ U, ((badGood bad i S).card : ℝ) ≤ x i * (good bad S).card := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSU i hi
    set S1 := S.filter (adj i) with hS1
    set S2 := S.filter (fun j => ¬ adj i j) with hS2
    have hS1S : S1 ⊆ S := filter_subset _ _
    have hS2S : S2 ⊆ S := filter_subset _ _
    have hG2 : (0 : ℝ) ≤ (good bad S2).card := Nat.cast_nonneg _
    have key : ∀ T ⊆ S1, (1 - ∑ j ∈ T, x j) * (good bad S2).card ≤
        (good bad (S2 ∪ T)).card := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert j T hjT ihT =>
        intro hT
        have hjS1 : j ∈ S1 := hT (mem_insert_self _ _)
        have hTS1 : T ⊆ S1 := fun a ha => hT (mem_insert_of_mem ha)
        have h1 := ihT hTS1
        have hjS : j ∈ S := hS1S hjS1
        have hjU : j ∈ U := hSU hjS
        have hsub : S2 ∪ T ⊆ S := union_subset hS2S (hTS1.trans hS1S)
        have hjn : j ∉ S2 ∪ T := by
          intro h
          rcases mem_union.mp h with h | h
          · exact (mem_filter.mp h).2 (mem_filter.mp hjS1).2
          · exact hjT h
        have hss : S2 ∪ T ⊂ S := ⟨hsub, fun h => hjn (h hjS)⟩
        have h2 := ih (S2 ∪ T) hss (hsub.trans hSU) j hjU
        rw [union_insert, card_good_insert, sum_insert hjT]
        have hxj := hx0 j hjU
        have hxj1 := hx1 j hjU
        have hsum0 : 0 ≤ ∑ a ∈ T, x a :=
          sum_nonneg fun a ha => hx0 a (hSU (hS1S (hTS1 ha)))
        have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hxj1)
        have h4 := mul_nonneg (mul_nonneg hxj hsum0) hG2
        nlinarith
    have hk := key S1 subset_rfl
    have hS : S2 ∪ S1 = S := by
      rw [union_comm]; exact filter_union_filter_not_eq _ _
    rw [hS] at hk
    have hsum : ∑ j ∈ S1, x j ≤ 1 / 2 :=
      hnb i hi S1 (hS1S.trans hSU) fun j hj => (mem_filter.mp hj).2
    have hn := hneg i hi S2 (hS2S.trans hSU) fun j hj => (mem_filter.mp hj).2
    have hmono : ((badGood bad i S).card : ℝ) ≤ (badGood bad i S2).card := by
      exact_mod_cast card_badGood_anti bad i hS2S
    have hxi := hx0 i hi
    have hGS : (1 / 2 : ℝ) * (good bad S2).card ≤ (good bad S).card := by nlinarith
    nlinarith

/-- **The lopsided local lemma, product form.** -/
theorem lll_prod (bad : ι → Ω → Prop) (adj : ι → ι → Prop) (x : ι → ℝ) (U : Finset ι)
    (hx0 : ∀ i ∈ U, 0 ≤ x i) (hx1 : ∀ i ∈ U, x i ≤ 1)
    (hnb : ∀ i ∈ U, ∀ T ⊆ U, (∀ j ∈ T, adj i j) → ∑ j ∈ T, x j ≤ 1 / 2)
    (hneg : ∀ i ∈ U, ∀ S ⊆ U, (∀ j ∈ S, ¬ adj i j) →
      2 * ((badGood bad i S).card : ℝ) ≤ x i * (good bad S).card) :
    (∏ j ∈ U, (1 - x j)) * (Fintype.card Ω : ℝ) ≤ (good bad U).card := by
  classical
  have hc := lll_cond bad adj x U hx0 hx1 hnb hneg
  have key : ∀ S ⊆ U, (∏ j ∈ S, (1 - x j)) * (Fintype.card Ω : ℝ) ≤ (good bad S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [good]
    | insert j S hjS ihS =>
      intro hS
      have hSU : S ⊆ U := fun a ha => hS (mem_insert_of_mem ha)
      have hjU : j ∈ U := hS (mem_insert_self _ _)
      have h1 := ihS hSU
      have h2 := hc S hSU j hjU
      rw [card_good_insert, prod_insert hjS]
      have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hx1 j hjU))
      nlinarith
  exact key U subset_rfl

theorem exp_neg_two_mul_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h := Real.add_one_le_exp (2 * x)
  have hpos := Real.exp_pos (2 * x)
  have h2 : 1 ≤ (1 - x) * Real.exp (2 * x) := by nlinarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
  exact h2

/-- `exp (−2 ∑ x) ≤ ∏ (1 − x)` for weights in `[0, 1/2]`. -/
theorem exp_le_prod_one_sub (x : ι → ℝ) (U : Finset ι) (hx0 : ∀ i ∈ U, 0 ≤ x i)
    (hx1 : ∀ i ∈ U, x i ≤ 1 / 2) :
    Real.exp (-(2 * ∑ j ∈ U, x j)) ≤ ∏ j ∈ U, (1 - x j) := by
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod (fun j _ => (Real.exp_pos _).le)
    fun j hj => exp_neg_two_mul_le_one_sub (hx0 j hj) (hx1 j hj)

end LLL

/-! ### Pinned bijections -/

section Pins

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The bijection `ω` has the prescribed value at every pinned slot. -/
def Holds (ω : α ≃ β) (A : Finset (α × β)) : Prop := ∀ p ∈ A, ω p.1 = p.2

/-- Two pin sets share a slot or share a copy. -/
def PAdj (A B : Finset (α × β)) : Prop := ∃ p ∈ A, ∃ q ∈ B, p.1 = q.1 ∨ p.2 = q.2

open Classical in
/-- **One transposition.** -/
theorem card_pin_step (𝔖 : Finset (Finset (α × β))) (A A' : Finset (α × β)) (p : α × β)
    (hp : p ∈ A) (hpA' : p ∉ A') (hA' : A' ⊆ A) (hna : ∀ B ∈ 𝔖, ¬ PAdj A B) :
    (univ.filter fun ω : α ≃ β => Holds ω (insert p A') ∧ ∀ B ∈ 𝔖, ¬ Holds ω B).card *
        (Fintype.card β - A.card) ≤
      (univ.filter fun ω : α ≃ β => Holds ω A' ∧ ∀ B ∈ 𝔖, ¬ Holds ω B).card := by
  have hcard : Fintype.card β - A.card ≤ ((A.image Prod.snd)ᶜ : Finset β).card := by
    rw [card_compl]
    exact Nat.sub_le_sub_left card_image_le _
  refine (Nat.mul_le_mul_left _ hcard).trans ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun a : (α ≃ β) × β => a.1.trans (Equiv.swap p.2 a.2)) ?_ ?_
  · rintro ⟨ω, c⟩ ha
    obtain ⟨hω, hc⟩ := mem_product.mp (mem_coe.mp ha)
    obtain ⟨hH, hG⟩ := (mem_filter.mp hω).2
    have hc' : ∀ q ∈ A, q.2 ≠ c := fun q hq h =>
      (mem_compl.mp hc) (mem_image.mpr ⟨q, hq, h⟩)
    have hωp : ω p.1 = p.2 := hH p (mem_insert_self _ _)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
    · intro q hq
      have hωq : ω q.1 = q.2 := hH q (mem_insert_of_mem hq)
      have hne : q.2 ≠ p.2 := by
        intro h
        have : q.1 = p.1 := ω.injective (by rw [hωq, hωp, h])
        exact hpA' (by rwa [show p = q from (Prod.ext this h).symm])
      simp only [Equiv.trans_apply]
      rw [hωq, Equiv.swap_apply_of_ne_of_ne hne (hc' q (hA' hq))]
    · intro B hB hHB
      refine hG B hB fun q hq => ?_
      have hq' := hHB q hq
      simp only [Equiv.trans_apply] at hq'
      have hadj := hna B hB
      have hq1 : q.1 ≠ p.1 := fun h => hadj ⟨p, hp, q, hq, Or.inl h.symm⟩
      have hq2 : q.2 ≠ p.2 := fun h => hadj ⟨p, hp, q, hq, Or.inr h.symm⟩
      have hωq : ω q.1 = Equiv.swap p.2 c q.2 := by
        rw [← hq', Equiv.swap_apply_self]
      have hqc : q.2 ≠ c := by
        intro h
        rw [h, Equiv.swap_apply_right] at hωq
        exact hq1 (ω.injective (hωq.trans hωp.symm))
      rw [hωq, Equiv.swap_apply_of_ne_of_ne hq2 hqc]
  · rintro ⟨ω, c⟩ ha ⟨ω', c'⟩ ha' h
    obtain ⟨hω, -⟩ := mem_product.mp (mem_coe.mp ha)
    obtain ⟨hω', -⟩ := mem_product.mp (mem_coe.mp ha')
    have hωp : ω p.1 = p.2 := (mem_filter.mp hω).2.1 p (mem_insert_self _ _)
    have hωp' : ω' p.1 = p.2 := (mem_filter.mp hω').2.1 p (mem_insert_self _ _)
    have hcc : c = c' := by
      have := congrArg (fun e : α ≃ β => e p.1) h
      simpa [Equiv.trans_apply, hωp, hωp'] using this
    subst hcc
    have hωω : ω = ω' := by
      ext a
      have := congrArg (fun e : α ≃ β => e a) h
      simp only [Equiv.trans_apply] at this
      exact (Equiv.swap p.2 c).injective this
    rw [hωω]

open Classical in
/-- **Negative dependence of a pin set on a family of non-adjacent pin sets.** -/
theorem card_pin_neg (𝔖 : Finset (Finset (α × β))) (A : Finset (α × β))
    (hna : ∀ B ∈ 𝔖, ¬ PAdj A B) :
    (univ.filter fun ω : α ≃ β => Holds ω A ∧ ∀ B ∈ 𝔖, ¬ Holds ω B).card *
        (Fintype.card β - A.card) ^ A.card ≤
      (univ.filter fun ω : α ≃ β => ∀ B ∈ 𝔖, ¬ Holds ω B).card := by
  have key : ∀ A' ⊆ A,
      (univ.filter fun ω : α ≃ β => Holds ω A' ∧ ∀ B ∈ 𝔖, ¬ Holds ω B).card *
        (Fintype.card β - A.card) ^ A'.card ≤
      (univ.filter fun ω : α ≃ β => ∀ B ∈ 𝔖, ¬ Holds ω B).card := by
    intro A'
    induction A' using Finset.induction_on with
    | empty =>
      intro _
      rw [card_empty, pow_zero, mul_one]
      exact card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.2⟩
    | insert p A' hpA' ih =>
      intro hsub
      have hA' : A' ⊆ A := fun a ha => hsub (mem_insert_of_mem ha)
      have hstep := card_pin_step 𝔖 A A' p (hsub (mem_insert_self _ _)) hpA' hA' hna
      rw [card_insert_of_notMem hpA', pow_succ, ← mul_assoc, mul_right_comm]
      exact (Nat.mul_le_mul_right _ hstep).trans (ih hA')
  exact key A subset_rfl

open Classical in
theorem card_pin_lower_step (ω₀ : α ≃ β) (A' : Finset (α × β)) (p : α × β)
    (hp : ω₀ p.1 = p.2) (hA' : Holds ω₀ A') (hpA' : p ∉ A') :
    (univ.filter fun ω : α ≃ β => Holds ω A').card ≤
      (univ.filter fun ω : α ≃ β => Holds ω (insert p A')).card * Fintype.card β := by
  rw [← card_univ (α := β), ← card_product]
  refine card_le_card_of_injOn
    (fun ω : α ≃ β => (ω.trans (Equiv.swap (ω p.1) p.2), ω p.1)) ?_ ?_
  · intro ω hω
    have hH := (mem_filter.mp (mem_coe.mp hω)).2
    refine mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩)
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · have hωq : ω q.1 = q.2 := hH q hq
      have hq1 : q.1 ≠ p.1 := by
        intro h
        have : q.2 = p.2 := by rw [← hA' q hq, h, hp]
        exact hpA' (by rwa [show p = q from (Prod.ext h this).symm])
      have hne1 : q.2 ≠ ω p.1 := fun h => hq1 (ω.injective (hωq.trans h))
      have hne2 : q.2 ≠ p.2 := by
        intro h
        exact hq1 (ω₀.injective (by rw [hA' q hq, hp, h]))
      simp only [Equiv.trans_apply]
      rw [hωq, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · intro ω _ ω' _ h
    have h1 := (Prod.ext_iff.mp h).1
    have h2 : ω p.1 = ω' p.1 := (Prod.ext_iff.mp h).2
    simp only at h1
    rw [h2] at h1
    ext a
    have := congrArg (fun e : α ≃ β => e a) h1
    simp only [Equiv.trans_apply] at this
    exact (Equiv.swap (ω' p.1) p.2).injective this

open Classical in
/-- **A consistent pin set of size `k` holds in at least a `m^{-k}` fraction of the
bijections.** -/
theorem card_pin_lower (ω₀ : α ≃ β) (A : Finset (α × β)) (hA : Holds ω₀ A) :
    Fintype.card (α ≃ β) ≤
      (univ.filter fun ω : α ≃ β => Holds ω A).card * Fintype.card β ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [Holds]
  | insert p A' hpA' ih =>
    have hA' : Holds ω₀ A' := fun q hq => hA q (mem_insert_of_mem hq)
    have hstep := card_pin_lower_step ω₀ A' p (hA p (mem_insert_self _ _)) hA' hpA'
    rw [card_insert_of_notMem hpA', pow_succ, ← mul_assoc, mul_right_comm]
    exact (ih hA').trans (Nat.mul_le_mul_right _ hstep)

theorem pow_le_two_mul_sub_pow {M k : ℕ} (hk : k ≤ 12) (hM : 288 ≤ M) :
    (M : ℝ) ^ k ≤ 2 * ((M - k : ℕ) : ℝ) ^ k := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hkr : (k : ℝ) ≤ 12 := by exact_mod_cast hk
  have hMr : (288 : ℝ) ≤ M := by exact_mod_cast hM
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [Nat.cast_sub (by omega)]
  have ha : (k : ℝ) / M ≤ 12 / 288 := by
    rw [div_le_div_iff₀ hM0 (by norm_num)]; nlinarith
  have ha0 : (0 : ℝ) ≤ (k : ℝ) / M := by positivity
  have hb := one_add_mul_le_pow (a := -((k : ℝ) / M)) (by linarith) k
  have hfac : (M : ℝ) - k = M * (1 + -((k : ℝ) / M)) := by field_simp; ring
  rw [hfac, mul_pow]
  have hhalf : (1 : ℝ) / 2 ≤ (1 + -((k : ℝ) / M)) ^ k := by
    refine le_trans ?_ hb
    nlinarith
  have hMk : (0 : ℝ) ≤ (M : ℝ) ^ k := by positivity
  nlinarith

theorem pin_arith {X G b W D Mk : ℝ} (hXD : X * D ≤ G) (hW : W ≤ b * Mk) (hMk : Mk ≤ 2 * D)
    (hW0 : 0 < W) (hX0 : 0 ≤ X) (hb0 : 0 ≤ b) : 2 * X ≤ 4 * b / W * G := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hW0]
  have e1 : W ≤ b * (2 * D) := hW.trans (mul_le_mul_of_nonneg_left hMk hb0)
  have e2 : 2 * X * W ≤ 2 * X * (b * (2 * D)) := mul_le_mul_of_nonneg_left e1 (by positivity)
  have e3 : b * (X * D) ≤ b * G := mul_le_mul_of_nonneg_left hXD hb0
  nlinarith

open Classical in
/-- **The hypothesis of the local lemma for a consistent pin set of at most 12 pins**, with
weight four times its probability. -/
theorem pin_lll_hyp (ω₀ : α ≃ β) (A : Finset (α × β)) (hA : Holds ω₀ A) (hk : A.card ≤ 12)
    (hM : 288 ≤ Fintype.card β) (𝔖 : Finset (Finset (α × β)))
    (hna : ∀ B ∈ 𝔖, ¬ PAdj A B) :
    2 * ((badGood (fun (B : Finset (α × β)) (ω : α ≃ β) => Holds ω B) A 𝔖).card : ℝ) ≤
      4 * ((univ.filter fun ω : α ≃ β => Holds ω A).card : ℝ) / Fintype.card (α ≃ β) *
        (good (fun (B : Finset (α × β)) (ω : α ≃ β) => Holds ω B) 𝔖).card := by
  have h1 : (badGood (fun (B : Finset (α × β)) (ω : α ≃ β) => Holds ω B) A 𝔖).card *
      (Fintype.card β - A.card) ^ A.card ≤
      (good (fun (B : Finset (α × β)) (ω : α ≃ β) => Holds ω B) 𝔖).card := by
    have eB : badGood (fun (B : Finset (α × β)) (ω : α ≃ β) => Holds ω B) A 𝔖 =
        univ.filter fun ω : α ≃ β => Holds ω A ∧ ∀ B ∈ 𝔖, ¬ Holds ω B := by
      ext ω; simp only [badGood, mem_filter, mem_univ, true_and]
    have eG : good (fun (B : Finset (α × β)) (ω : α ≃ β) => Holds ω B) 𝔖 =
        univ.filter fun ω : α ≃ β => ∀ B ∈ 𝔖, ¬ Holds ω B := by
      ext ω; simp only [good, mem_filter, mem_univ, true_and]
    rw [eB, eG]
    exact card_pin_neg 𝔖 A hna
  have h2 := card_pin_lower ω₀ A hA
  refine pin_arith (D := ((Fintype.card β - A.card : ℕ) : ℝ) ^ A.card)
    (Mk := (Fintype.card β : ℝ) ^ A.card) ?_ ?_ (pow_le_two_mul_sub_pow hk hM) ?_
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω₀⟩

end Pins

end ConfigurationLocalLemma

end Cnf

end Redundancy
