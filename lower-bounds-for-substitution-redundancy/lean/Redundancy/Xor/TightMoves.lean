import Redundancy.Xor.TightRun

/-!
# The moves of the construction

The states and moves of the width-four construction: merging two equations, sliding a variable read
exactly twice, and splitting off two readers. Serves Theorem 6.
-/

/-! ## States and moves

A *state* is a system `S` with `Inv S`: an odd dependency, every equation
reads `1` to `4` variables, and `∑ (|q| − 2) ≤ n + 1` (truncated subtraction). Its measure is
`mu S = 5 |S| + ∑ₓ (mult S x − 2)`. A move either refutes, or reaches a state of smaller measure
and no more equations (`Prog`).

* `merge_prog`: replace two equations sharing a variable by their sum (if it reads `≤ 4` variables,
  and the two read `≤ 7` together); a sum equal to a third equation cancels it as well.
* `slide_run`, `inv_slide`: if `x` is read exactly by `u₀, u₁` and `u₀ ∩ u₁ = {x}`, replace them
  by `{x} ∪ K` and `{x} ∪ (u₀ ∆ u₁ \ K)` for any `K ⊆ u₀ ∆ u₁` (sum, erase all faces reading `x`,
  re-define `x := ⊕K`, sum). Every multiplicity is kept.
* `split_prog`: if `y` is read at least four times and `z` by no equation, rename `y` to `z` in
  two of its equations (define `z := y`, two sums). The measure drops by `2`.
* `base_refute`: a state with at most `4` equations is refuted by local completeness on its
  `≤ 16` variables. -/

namespace Redundancy

namespace XorTight

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf
open DRATvsER DelEasy DRATXor DRATGlobal DRATTight

open scoped symmDiff

variable {n : ℕ}

/-- **A state** of the construction. -/
structure Inv (S : Finset (Eqn n)) : Prop where
  dep : Dep S
  wide : ∀ q ∈ S, q.1.card ≤ 4
  ne : ∀ q ∈ S, q.1.Nonempty
  phi : ∑ q ∈ S, (q.1.card - 2) ≤ n + 1

/-- The excess multiplicity `∑ₓ (mult S x − 2)`. -/
def kap (S : Finset (Eqn n)) : ℕ := ∑ x, (mult S x - 2)

/-- **The measure.** -/
def mu (S : Finset (Eqn n)) : ℕ := 5 * S.card + kap S

/-- **Progress**: a refutation, or a state of smaller measure with no more equations. -/
def Prog (base : Finset (Pattern n)) (S : Finset (Eqn n)) (B : ℕ) : Prop :=
  (∃ H, Run base H B ∧ Pattern.empty n ∈ H) ∨
    ∃ S' G', Inv S' ∧ mu S' < mu S ∧ S'.card ≤ S.card ∧ Rep G' S' ∧ Run base G' B

theorem Prog.mono {base : Finset (Pattern n)} {S : Finset (Eqn n)} {B B' : ℕ}
    (h : Prog base S B) (hB : B ≤ B') : Prog base S B' := by
  rcases h with ⟨H, hH, he⟩ | ⟨S', G', h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨H, hH.mono hB, he⟩
  · exact Or.inr ⟨S', G', h1, h2, h3, h4, h5.mono hB⟩

/-! ### Sums over modified systems -/

theorem mult_eq_sum (S : Finset (Eqn n)) (x : Fin n) :
    mult S x = ∑ q ∈ S, if x ∈ q.1 then 1 else 0 := card_filter _ _

theorem ntrue_eq_sum (S : Finset (Eqn n)) :
    ntrue S = ∑ q ∈ S, if q.2 = true then 1 else 0 := card_filter _ _

theorem sum_erase2 {S : Finset (Eqn n)} {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (F : Eqn n → ℕ) : (∑ q ∈ (S.erase e).erase f, F q) + F e + F f = ∑ q ∈ S, F q := by
  have hf' : f ∈ S.erase e := mem_erase.mpr ⟨hef.symm, hf⟩
  rw [add_assoc, add_comm (F e), ← add_assoc, sum_erase_add _ _ hf', sum_erase_add _ _ he]

/-- Adding an equation, or cancelling it if it is already there. -/
def symmIns (T : Finset (Eqn n)) (g : Eqn n) : Finset (Eqn n) :=
  if g ∈ T then T.erase g else insert g T

theorem sum_symmIns (T : Finset (Eqn n)) (g : Eqn n) (F : Eqn n → ℕ) :
    (∑ q ∈ symmIns T g, F q) + (if g ∈ T then F g else 0) =
      (∑ q ∈ T, F q) + (if g ∈ T then 0 else F g) := by
  unfold symmIns
  split_ifs with hg
  · rw [add_zero, sum_erase_add _ _ hg]
  · rw [add_zero, sum_insert hg, add_comm]

theorem mem_symmIns {T : Finset (Eqn n)} {g q : Eqn n} (h : q ∈ symmIns T g) :
    q ∈ T ∨ q = g := by
  unfold symmIns at h
  split_ifs at h
  · exact Or.inl (mem_of_mem_erase h)
  · rcases mem_insert.mp h with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- The two equations reading a variable read exactly twice. -/
theorem eq_of_mult_two {S : Finset (Eqn n)} {x : Fin n} (h2 : mult S x = 2) {a b : Eqn n}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hxa : x ∈ a.1) (hxb : x ∈ b.1) :
    ∀ q ∈ S, x ∈ q.1 → q = a ∨ q = b := by
  intro q hq hxq
  have hsub : ({a, b} : Finset (Eqn n)) ⊆ S.filter fun q => x ∈ q.1 := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact mem_filter.mpr ⟨ha, hxa⟩
    · exact mem_filter.mpr ⟨hb, hxb⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hab]; exact h2.le)
  have : q ∈ ({a, b} : Finset (Eqn n)) := heq ▸ mem_filter.mpr ⟨hq, hxq⟩
  simpa using this

theorem two_le_mult {S : Finset (Eqn n)} (hS : Dep S) {x : Fin n} {q : Eqn n} (hq : q ∈ S)
    (hx : x ∈ q.1) : ∃ f ∈ S, f ≠ q ∧ x ∈ f.1 := by
  have h1 : 0 < mult S x := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hx⟩⟩
  have h2 : 2 ≤ mult S x := by
    obtain ⟨k, hk⟩ := hS.even x
    omega
  by_contra hc
  push Not at hc
  have : mult S x ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha, hxa⟩ := mem_filter.mp ha
    obtain ⟨hb, hxb⟩ := mem_filter.mp hb
    by_contra hab
    rcases eq_or_ne a q with rfl | haq
    · exact hc b hb (Ne.symm hab) hxb
    · exact hc a ha haq hxa
  omega

/-! ### Merging -/

/-- **The merged system.** -/
def mergeSet (S : Finset (Eqn n)) (e f : Eqn n) : Finset (Eqn n) :=
  symmIns ((S.erase e).erase f) (e.1 ∆ f.1, e.2 ^^ f.2)

theorem sum_mergeSet {S : Finset (Eqn n)} {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (F : Eqn n → ℕ) :
    (∑ q ∈ mergeSet S e f, F q) + F e + F f +
        (if (e.1 ∆ f.1, e.2 ^^ f.2) ∈ (S.erase e).erase f then F (e.1 ∆ f.1, e.2 ^^ f.2) else 0) =
      (∑ q ∈ S, F q) +
        (if (e.1 ∆ f.1, e.2 ^^ f.2) ∈ (S.erase e).erase f then 0 else F (e.1 ∆ f.1, e.2 ^^ f.2)) :=
            by
  have h1 := sum_symmIns ((S.erase e).erase f) (e.1 ∆ f.1, e.2 ^^ f.2) F
  have h2 := sum_erase2 he hf hef F
  unfold mergeSet
  split_ifs at h1 ⊢ <;> omega

theorem mem_symmDiff_ind (A B : Finset (Fin n)) (x : Fin n) :
    (if x ∈ A ∆ B then 1 else 0) + 2 * (if x ∈ A ∧ x ∈ B then 1 else 0) =
      (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [mem_symmDiff, ha, hb]

theorem ind_xor (a b : Bool) :
    (if (a ^^ b) = true then 1 else 0) + 2 * (if a = true ∧ b = true then 1 else 0) =
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem mult_mergeSet {S : Finset (Eqn n)} {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (x : Fin n) : mult (mergeSet S e f) x ≤ mult S x ∧
      mult (mergeSet S e f) x % 2 = mult S x % 2 := by
  have h := sum_mergeSet he hf hef (fun q => if x ∈ q.1 then 1 else 0)
  rw [← mult_eq_sum, ← mult_eq_sum] at h
  have hi := mem_symmDiff_ind e.1 f.1 x
  simp only at h
  split_ifs at h hi <;> omega

theorem ntrue_mergeSet {S : Finset (Eqn n)} {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S)
    (hef : e ≠ f) : ntrue (mergeSet S e f) % 2 = ntrue S % 2 := by
  have h := sum_mergeSet he hf hef (fun q => if q.2 = true then 1 else 0)
  rw [← ntrue_eq_sum, ← ntrue_eq_sum] at h
  have hi := ind_xor e.2 f.2
  simp only at h
  split_ifs at h hi <;> omega

theorem card_mergeSet {S : Finset (Eqn n)} {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S)
    (hef : e ≠ f) : (mergeSet S e f).card < S.card := by
  have h := sum_mergeSet he hf hef (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  split_ifs at h <;> omega

theorem kap_le_of_mult {S S' : Finset (Eqn n)} (h : ∀ x, mult S' x ≤ mult S x) :
    kap S' ≤ kap S :=
  sum_le_sum fun x _ => Nat.sub_le_sub_right (h x) 2

/-- **Merging keeps the invariant and lowers the measure.** -/
theorem inv_mergeSet {S : Finset (Eqn n)} (hS : Inv S) {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S)
    (hef : e ≠ f) (hsh : (e.1 ∩ f.1).Nonempty) (hw : (e.1 ∆ f.1).card ≤ 4)
    (hne : (e.1 ∆ f.1).Nonempty) :
    Inv (mergeSet S e f) ∧ mu (mergeSet S e f) < mu S ∧ (mergeSet S e f).card ≤ S.card := by
  have hc := card_mergeSet he hf hef
  have hmem : ∀ q ∈ mergeSet S e f, q ∈ S ∨ q = (e.1 ∆ f.1, e.2 ^^ f.2) := by
    intro q hq
    rcases mem_symmIns hq with h | h
    · exact Or.inl (mem_of_mem_erase (mem_of_mem_erase h))
    · exact Or.inr h
  refine ⟨⟨⟨fun x => ?_, ?_⟩, fun q hq => ?_, fun q hq => ?_, ?_⟩, ?_, hc.le⟩
  · have := (mult_mergeSet he hf hef x).2
    have h1 := hS.dep.even x
    rw [Nat.even_iff] at *
    omega
  · have := ntrue_mergeSet he hf hef
    have h1 := hS.dep.odd
    rw [Nat.odd_iff] at *
    omega
  · rcases hmem q hq with h | rfl
    · exact hS.wide q h
    · exact hw
  · rcases hmem q hq with h | rfl
    · exact hS.ne q h
    · exact hne
  · have h := sum_mergeSet he hf hef (fun q => q.1.card - 2)
    have hs := card_symmDiff_add e.1 f.1
    have h1 := card_pos.mpr hsh
    have h2 := card_le_card (inter_subset_left (s₁ := e.1) (s₂ := f.1))
    have h3 := card_le_card (inter_subset_right (s₁ := e.1) (s₂ := f.1))
    have := hS.phi
    simp only at h
    split_ifs at h <;> omega
  · unfold mu
    have := kap_le_of_mult fun x => (mult_mergeSet he hf hef x).1
    omega

/-- **The merge move.** -/
theorem merge_prog {base G : Finset (Pattern n)} {S : Finset (Eqn n)} {B : ℕ} (hS : Inv S)
    (hR : Rep G S) (hr : Run base G B) {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (hsh : (e.1 ∩ f.1).Nonempty) (hu : (e.1 ∪ f.1).card ≤ 7) (hw : (e.1 ∆ f.1).card ≤ 4) :
    Prog base S (B + 2048) := by
  obtain ⟨G', hGG', hr', hx⟩ := hr.sum (hR.1 e he) (hR.1 f hf) hu
  by_cases h0 : e.1 ∆ f.1 = ∅
  · have hEF : e.1 = f.1 := symmDiff_eq_bot.mp h0
    have h2 : e.2 ≠ f.2 := fun h => hef (Prod.ext hEF h)
    have ht : (e.2 ^^ f.2) = true := by
      revert h2
      cases e.2 <;> cases f.2 <;> simp
    rw [h0, ht] at hx
    exact Or.inl ⟨G', hr', hx.empty_mem⟩
  · obtain ⟨hI, hmu, hc⟩ := inv_mergeSet hS he hf hef hsh hw (nonempty_iff_ne_empty.mpr h0)
    obtain ⟨G'', hr'', hR''⟩ := hr'.toRep (S' := mergeSet S e f) (fun q hq => by
      rcases mem_symmIns hq with h | rfl
      · exact (hR.1 q (mem_of_mem_erase (mem_of_mem_erase h))).mono hGG'
      · exact hx)
    exact Or.inr ⟨_, G'', hI, hmu, hc, hR'', hr''⟩

/-! ### Sliding -/

/-- **The slid system**: `u₀, u₁` (sharing only `x`) become `{x} ∪ (u₀ ∆ u₁ \ K)` and
`{x} ∪ K`, the second with right-hand side `0`. -/
def slideSet (S : Finset (Eqn n)) (u₀ u₁ : Eqn n) (x : Fin n) (K : Finset (Fin n)) :
    Finset (Eqn n) :=
  insert (insert x ((u₀.1 ∆ u₁.1) \ K), u₀.2 ^^ u₁.2) (insert (insert x K, false)
    ((S.erase u₀).erase u₁))

/-- The data of a slide. -/
structure SlideOk (S : Finset (Eqn n)) (u₀ u₁ : Eqn n) (x : Fin n) (K : Finset (Fin n)) :
    Prop where
  h0 : u₀ ∈ S
  h1 : u₁ ∈ S
  ne : u₀ ≠ u₁
  two : mult S x = 2
  x0 : x ∈ u₀.1
  x1 : x ∈ u₁.1
  inter : u₀.1 ∩ u₁.1 = {x}
  K : K ⊆ u₀.1 ∆ u₁.1

section Slide

variable {S : Finset (Eqn n)} {u₀ u₁ : Eqn n} {x : Fin n} {K : Finset (Fin n)}

theorem SlideOk.notMem_pool (h : SlideOk S u₀ u₁ x K) : x ∉ u₀.1 ∆ u₁.1 := by
  rw [mem_symmDiff]
  have := h.x0
  have := h.x1
  tauto

theorem SlideOk.only (h : SlideOk S u₀ u₁ x K) : ∀ q ∈ S, x ∈ q.1 → q = u₀ ∨ q = u₁ :=
  eq_of_mult_two h.two h.h0 h.h1 h.ne h.x0 h.x1

theorem SlideOk.notMem_rest (h : SlideOk S u₀ u₁ x K) {q : Eqn n}
    (hq : q ∈ (S.erase u₀).erase u₁) : x ∉ q.1 := by
  intro hx
  obtain ⟨hq1, hq0⟩ := mem_erase.mp hq
  obtain ⟨hq0, hqS⟩ := mem_erase.mp hq0
  rcases h.only q hqS hx with rfl | rfl
  · exact hq0 rfl
  · exact hq1 rfl

theorem SlideOk.new_ne (h : SlideOk S u₀ u₁ x K) :
    ((insert x ((u₀.1 ∆ u₁.1) \ K), u₀.2 ^^ u₁.2) : Eqn n) ≠ (insert x K, false) ∨
      (u₀.1 ∆ u₁.1) = ∅ := by
  by_cases hp : (u₀.1 ∆ u₁.1) = ∅
  · exact Or.inr hp
  · left
    intro he
    have he1 := congrArg Prod.fst he
    simp only at he1
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hp
    have hyx : y ≠ x := fun e => h.notMem_pool (e ▸ hy)
    by_cases hyK : y ∈ K
    · have : y ∈ insert x ((u₀.1 ∆ u₁.1) \ K) := he1 ▸ mem_insert_of_mem hyK
      rcases mem_insert.mp this with h' | h'
      · exact hyx h'
      · exact (mem_sdiff.mp h').2 hyK
    · have : y ∈ insert x K := he1 ▸ mem_insert_of_mem (mem_sdiff.mpr ⟨hy, hyK⟩)
      rcases mem_insert.mp this with h' | h'
      · exact hyx h'
      · exact hyK h'

theorem SlideOk.sum (h : SlideOk S u₀ u₁ x K) (hp : (u₀.1 ∆ u₁.1).Nonempty)
    (F : Eqn n → ℕ) :
    (∑ q ∈ slideSet S u₀ u₁ x K, F q) + F u₀ + F u₁ =
      (∑ q ∈ S, F q) + F (insert x ((u₀.1 ∆ u₁.1) \ K), u₀.2 ^^ u₁.2) + F (insert x K, false) := by
  have hne := (h.new_ne).resolve_right (nonempty_iff_ne_empty.mp hp)
  have hA : (insert x K, false) ∉ (S.erase u₀).erase u₁ := fun hq =>
    h.notMem_rest hq (mem_insert_self _ _)
  have hB : (insert x ((u₀.1 ∆ u₁.1) \ K), u₀.2 ^^ u₁.2) ∉
      insert (insert x K, false) ((S.erase u₀).erase u₁) := by
    rw [mem_insert, not_or]
    exact ⟨hne, fun hq => h.notMem_rest hq (mem_insert_self _ _)⟩
  have h2 := sum_erase2 h.h0 h.h1 h.ne F
  unfold slideSet
  rw [sum_insert hB, sum_insert hA]
  linarith

theorem SlideOk.ind (h : SlideOk S u₀ u₁ x K) (y : Fin n) :
    (if y ∈ insert x ((u₀.1 ∆ u₁.1) \ K) then 1 else 0) + (if y ∈ insert x K then 1 else 0) =
      (if y ∈ u₀.1 then 1 else 0) + (if y ∈ u₁.1 then 1 else 0) := by
  have hK := h.K
  have hi := h.inter
  have hpx := h.notMem_pool
  by_cases hyx : y = x
  · subst hyx
    simp [h.x0, h.x1]
  · have hyi : ¬ (y ∈ u₀.1 ∧ y ∈ u₁.1) := fun hy => by
      have : y ∈ u₀.1 ∩ u₁.1 := mem_inter.mpr hy
      rw [hi] at this
      exact hyx (mem_singleton.mp this)
    by_cases hyK : y ∈ K
    · have := hK hyK
      rw [mem_symmDiff] at this
      simp only [mem_insert, hyx, false_or, mem_sdiff, hyK, not_true, and_false, if_false,
        if_true]
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · simp only [mem_insert, hyx, false_or, mem_sdiff, hyK, not_false_eq_true, and_true,
        if_false, add_zero, mem_symmDiff]
      by_cases h1 : y ∈ u₀.1 <;> by_cases h2 : y ∈ u₁.1 <;> simp_all

/-- **Sliding keeps every multiplicity.** -/
theorem SlideOk.mult_eq (h : SlideOk S u₀ u₁ x K) (hp : (u₀.1 ∆ u₁.1).Nonempty) (y : Fin n) :
    mult (slideSet S u₀ u₁ x K) y = mult S y := by
  have hs := h.sum hp (fun q => if y ∈ q.1 then 1 else 0)
  rw [← mult_eq_sum, ← mult_eq_sum] at hs
  have := h.ind y
  simp only at hs
  omega

theorem SlideOk.card_eq (h : SlideOk S u₀ u₁ x K) (hp : (u₀.1 ∆ u₁.1).Nonempty) :
    (slideSet S u₀ u₁ x K).card = S.card := by
  have hs := h.sum hp (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hs
  omega

theorem SlideOk.ntrue_mod (h : SlideOk S u₀ u₁ x K) (hp : (u₀.1 ∆ u₁.1).Nonempty) :
    ntrue (slideSet S u₀ u₁ x K) % 2 = ntrue S % 2 := by
  have hs := h.sum hp (fun q => if q.2 = true then 1 else 0)
  rw [← ntrue_eq_sum, ← ntrue_eq_sum] at hs
  have hi := ind_xor u₀.2 u₁.2
  simp only [Bool.false_eq_true, if_false, add_zero] at hs
  split_ifs at hs hi <;> omega

theorem SlideOk.mem (_h : SlideOk S u₀ u₁ x K) {q : Eqn n} (hq : q ∈ slideSet S u₀ u₁ x K) :
    q = (insert x ((u₀.1 ∆ u₁.1) \ K), u₀.2 ^^ u₁.2) ∨ q = (insert x K, false) ∨
      (q ∈ S ∧ q ≠ u₀ ∧ q ≠ u₁) := by
  unfold slideSet at hq
  rcases mem_insert.mp hq with h1 | hq
  · exact Or.inl h1
  rcases mem_insert.mp hq with h1 | hq
  · exact Or.inr (Or.inl h1)
  obtain ⟨hq1, hq0⟩ := mem_erase.mp hq
  obtain ⟨hq0, hqS⟩ := mem_erase.mp hq0
  exact Or.inr (Or.inr ⟨hqS, hq0, hq1⟩)

theorem SlideOk.mem_of (_h : SlideOk S u₀ u₁ x K) {q : Eqn n} (hq : q ∈ S) (h0 : q ≠ u₀)
    (h1 : q ≠ u₁) : q ∈ slideSet S u₀ u₁ x K :=
  mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hq⟩⟩))

theorem SlideOk.mem_new (_h : SlideOk S u₀ u₁ x K) :
    ((insert x K, false) : Eqn n) ∈ slideSet S u₀ u₁ x K :=
  mem_insert_of_mem (mem_insert_self _ _)

/-- **Sliding keeps the invariant**, when the two new widths are the two old ones. -/
theorem inv_slide (hS : Inv S) (h : SlideOk S u₀ u₁ x K) (hp : (u₀.1 ∆ u₁.1).Nonempty)
    (hw : ((insert x ((u₀.1 ∆ u₁.1) \ K)).card = u₀.1.card ∧ (insert x K).card = u₁.1.card) ∨
      ((insert x ((u₀.1 ∆ u₁.1) \ K)).card = u₁.1.card ∧ (insert x K).card = u₀.1.card)) :
    Inv (slideSet S u₀ u₁ x K) ∧ mu (slideSet S u₀ u₁ x K) = mu S ∧
      (slideSet S u₀ u₁ x K).card = S.card := by
  have hc := h.card_eq hp
  have hm := h.mult_eq hp
  have hw0 := hS.wide _ h.h0
  have hw1 := hS.wide _ h.h1
  refine ⟨⟨⟨fun y => by rw [hm]; exact hS.dep.even y, ?_⟩, fun q hq => ?_, fun q hq => ?_, ?_⟩,
    ?_, hc⟩
  · have := h.ntrue_mod hp
    have h1 := hS.dep.odd
    rw [Nat.odd_iff] at *
    omega
  · rcases h.mem hq with rfl | rfl | ⟨hq, -, -⟩
    · rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp only [h1] <;> omega
    · rcases hw with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp only [h1] <;> omega
    · exact hS.wide q hq
  · rcases h.mem hq with rfl | rfl | ⟨hq, -, -⟩
    · exact insert_nonempty _ _
    · exact insert_nonempty _ _
    · exact hS.ne q hq
  · have hs := h.sum hp (fun q => q.1.card - 2)
    have := hS.phi
    simp only at hs
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hs <;> omega
  · unfold mu kap
    simp only [hm, hc]

theorem pool_symmDiff (h : SlideOk S u₀ u₁ x K) :
    (u₀.1 ∆ u₁.1) ∆ insert x K = insert x ((u₀.1 ∆ u₁.1) \ K) := by
  have hK := h.K
  have hx := h.notMem_pool
  ext y
  simp only [mem_symmDiff, mem_insert, mem_sdiff]
  by_cases hyx : y = x
  · subst hyx
    have hyK : y ∉ K := fun hk => hx (hK hk)
    rw [mem_symmDiff] at hx
    simp only [true_or, hyK, not_true, and_false, false_or, true_and]
    tauto
  · have : y ∈ K → y ∈ u₀.1 ∆ u₁.1 := fun hy => hK hy
    rw [mem_symmDiff] at this
    tauto

theorem union_pool (h : SlideOk S u₀ u₁ x K) :
    (u₀.1 ∆ u₁.1) ∪ insert x K = u₀.1 ∪ u₁.1 := by
  have hK := h.K
  have hi : ∀ y, y ∈ u₀.1 → y ∈ u₁.1 → y = x := fun y h0 h1 => by
    have : y ∈ u₀.1 ∩ u₁.1 := mem_inter.mpr ⟨h0, h1⟩
    rw [h.inter] at this
    exact mem_singleton.mp this
  ext y
  simp only [mem_union, mem_insert, mem_symmDiff]
  constructor
  · rintro (h1 | h1 | h1)
    · tauto
    · subst h1
      exact Or.inl h.x0
    · have := hK h1
      rw [mem_symmDiff] at this
      tauto
  · intro hy
    by_cases h0 : y ∈ u₀.1 <;> by_cases h1 : y ∈ u₁.1
    · exact Or.inr (Or.inl (hi y h0 h1))
    · exact Or.inl (Or.inl ⟨h0, h1⟩)
    · exact Or.inl (Or.inr ⟨h1, h0⟩)
    · tauto

/-- **The slide as DRAT⁻ lines.** -/
theorem slide_run {base G : Finset (Pattern n)} {B : ℕ} (hR : Rep G S) (hr : Run base G B)
    (h : SlideOk S u₀ u₁ x K) (hu : (u₀.1 ∪ u₁.1).card ≤ 7)
    (hK3 : K.card ≤ 3) :
    ∃ G', Rep G' (slideSet S u₀ u₁ x K) ∧ Run base G' (B + 4128) := by
  classical
  obtain ⟨G₁, hG₁, hr₁, hx₁⟩ := hr.sum (hR.1 u₀ h.h0) (hR.1 u₁ h.h1) hu
  set S₂ := insert (u₀.1 ∆ u₁.1, u₀.2 ^^ u₁.2) ((S.erase u₀).erase u₁) with hS₂
  obtain ⟨G₂, hr₂, hR₂⟩ := hr₁.toRep (S' := S₂) (fun q hq => by
    rcases mem_insert.mp hq with rfl | hq
    · exact hx₁
    · exact (hR.1 q (mem_of_mem_erase (mem_of_mem_erase hq))).mono hG₁)
  have hun : ∀ Q ∈ G₂, x ∉ Q.support := hR₂.unread fun q hq => by
    rcases mem_insert.mp hq with rfl | hq
    · exact h.notMem_pool
    · exact h.notMem_rest hq
  have hxK : x ∉ K := fun hk => h.notMem_pool (h.K hk)
  obtain ⟨hr₃, hx₃⟩ := hr₂.define false hxK hun
  have hpool : XorIn (G₂ ∪ defXor x K false) (u₀.1 ∆ u₁.1) (u₀.2 ^^ u₁.2) :=
    (hR₂.1 _ (mem_insert_self _ _)).mono subset_union_left
  have hu' : ((u₀.1 ∆ u₁.1) ∪ insert x K).card ≤ 7 := by rw [union_pool h]; exact hu
  obtain ⟨G₄, hG₄, hr₄, hx₄⟩ := hr₃.sum hpool hx₃ hu'
  rw [pool_symmDiff h, Bool.xor_false] at hx₄
  obtain ⟨G₅, hr₅, hR₅⟩ := hr₄.toRep (S' := slideSet S u₀ u₁ x K) (fun q hq => by
    rcases h.mem hq with rfl | rfl | ⟨hq, h0, h1⟩
    · exact hx₄
    · exact hx₃.mono hG₄
    · exact ((hR₂.1 q (mem_insert_of_mem (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hq⟩⟩))).mono
        subset_union_left).mono hG₄)
  refine ⟨G₅, hR₅, hr₅.mono ?_⟩
  have : 2 * 2 ^ (K.card + 1) ≤ 32 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show K.card + 1 ≤ 4 by omega)
    omega
  omega

end Slide

/-! ### Splitting -/

/-- **The split system**: `y` is renamed `z` in `e₁` and `e₂`. -/
def splitSet (S : Finset (Eqn n)) (e₁ e₂ : Eqn n) (y z : Fin n) : Finset (Eqn n) :=
  insert (insert z (e₁.1.erase y), e₁.2) (insert (insert z (e₂.1.erase y), e₂.2)
    ((S.erase e₁).erase e₂))

theorem symmDiff_rename {A : Finset (Fin n)} {y z : Fin n} (hy : y ∈ A) (hz : z ∉ A) :
    A ∆ insert z {y} = insert z (A.erase y) := by
  ext a
  simp only [mem_symmDiff, mem_insert, mem_singleton, mem_erase]
  by_cases hay : a = y
  · subst hay
    have : a ≠ z := fun h => hz (h ▸ hy)
    tauto
  · by_cases haz : a = z
    · subst haz; tauto
    · tauto

/-- **The split move.** -/
theorem split_prog {base G : Finset (Pattern n)} {S : Finset (Eqn n)} {B : ℕ} (hS : Inv S)
    (hR : Rep G S) (hr : Run base G B) {y z : Fin n} (hy : 4 ≤ mult S y) (hz : mult S z = 0) :
    Prog base S (B + 4104) := by
  classical
  have hzS : ∀ q ∈ S, z ∉ q.1 := fun q hq hzq => by
    have : 0 < mult S z := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hzq⟩⟩
    omega
  have hyz : y ≠ z := fun h => by rw [h] at hy; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ : ∃ e₁ ∈ S.filter (fun q : Eqn n => y ∈ q.1),
      ∃ e₂ ∈ S.filter (fun q : Eqn n => y ∈ q.1), e₁ ≠ e₂ :=
    one_lt_card.mp (by unfold mult at hy; omega)
  obtain ⟨he₁S, hy₁⟩ := mem_filter.mp he₁
  obtain ⟨he₂S, hy₂⟩ := mem_filter.mp he₂
  -- the DRAT⁻ lines
  obtain ⟨hr₁, hx₁⟩ := hr.define (A := {y}) false (by simpa using hyz.symm) (hR.unread hzS)
  have hz₁ : z ∉ e₁.1 := hzS e₁ he₁S
  have hz₂ : z ∉ e₂.1 := hzS e₂ he₂S
  have hu : ∀ e : Eqn n, e.1.card ≤ 4 → (e.1 ∪ insert z {y}).card ≤ 7 := fun e he =>
    (card_union_le _ _).trans (by
      have := card_insert_le z ({y} : Finset (Fin n))
      simp at this ⊢; omega)
  obtain ⟨G₂, hG₂, hr₂, hx₂⟩ := hr₁.sum ((hR.1 e₁ he₁S).mono subset_union_left) hx₁
    (hu e₁ (hS.wide e₁ he₁S))
  rw [symmDiff_rename hy₁ hz₁, Bool.xor_false] at hx₂
  obtain ⟨G₃, hG₃, hr₃, hx₃⟩ := hr₂.sum (((hR.1 e₂ he₂S).mono subset_union_left).mono hG₂)
    (hx₁.mono hG₂) (hu e₂ (hS.wide e₂ he₂S))
  rw [symmDiff_rename hy₂ hz₂, Bool.xor_false] at hx₃
  set f₁ : Eqn n := (insert z (e₁.1.erase y), e₁.2)
  set f₂ : Eqn n := (insert z (e₂.1.erase y), e₂.2)
  have hT : ∀ q ∈ (S.erase e₁).erase e₂, q ∈ S := fun q hq =>
    mem_of_mem_erase (mem_of_mem_erase hq)
  obtain ⟨G₄, hr₄, hR₄⟩ := hr₃.toRep (S' := splitSet S e₁ e₂ y z) (fun q hq => by
    unfold splitSet at hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hx₂.mono hG₃
    rcases mem_insert.mp hq with rfl | hq
    · exact hx₃
    · exact (((hR.1 q (hT q hq)).mono subset_union_left).mono hG₂).mono hG₃)
  -- the new state
  have hf₁ : f₁ ∉ insert f₂ ((S.erase e₁).erase e₂) := by
    rw [mem_insert, not_or]
    refine ⟨fun he => hne ?_, fun hq => hzS f₁ (hT _ hq) (mem_insert_self _ _)⟩
    have h1' : f₁.1 = f₂.1 := congrArg Prod.fst he
    have h2' : f₁.2 = f₂.2 := congrArg Prod.snd he
    have h1 : insert z (e₁.1.erase y) = insert z (e₂.1.erase y) := h1'
    have h2 : e₁.2 = e₂.2 := h2'
    refine Prod.ext ?_ h2
    have key : ∀ e : Eqn n, y ∈ e.1 → z ∉ e.1 → e.1 = insert y ((insert z (e.1.erase y)).erase z)
        := by
      intro e hye hze
      rw [erase_insert (fun h => hze (mem_of_mem_erase h)), insert_erase hye]
    rw [key e₁ hy₁ hz₁, key e₂ hy₂ hz₂, h1]
  have hf₂ : f₂ ∉ (S.erase e₁).erase e₂ := fun hq => hzS f₂ (hT _ hq) (mem_insert_self _ _)
  have hsum : ∀ F : Eqn n → ℕ, (∑ q ∈ splitSet S e₁ e₂ y z, F q) + F e₁ + F e₂ =
      (∑ q ∈ S, F q) + F f₁ + F f₂ := by
    intro F
    have := sum_erase2 he₁S he₂S hne F
    unfold splitSet
    rw [sum_insert hf₁, sum_insert hf₂]
    omega
  have hwid : ∀ e : Eqn n, y ∈ e.1 → z ∉ e.1 → (insert z (e.1.erase y)).card = e.1.card := by
    intro e hye hze
    rw [card_insert_of_notMem (fun h => hze (mem_of_mem_erase h)), card_erase_of_mem hye]
    have := card_pos.mpr ⟨y, hye⟩
    omega
  have hmul : ∀ a : Fin n, mult (splitSet S e₁ e₂ y z) a + (if a = y then 2 else 0) =
      mult S a + (if a = z then 2 else 0) := by
    intro a
    have hs := hsum (fun q => if a ∈ q.1 then 1 else 0)
    rw [← mult_eq_sum, ← mult_eq_sum] at hs
    simp only [f₁, f₂, mem_insert, mem_erase] at hs
    by_cases hay : a = y
    · subst hay
      simp [hy₁, hy₂, hyz] at hs
      simp [hyz]
      omega
    · by_cases haz : a = z
      · subst haz
        simp [hz₁, hz₂, hyz.symm] at hs
        simp [hyz.symm, hz]
        omega
      · simp [hay, haz] at hs ⊢
        omega
  have hcard : (splitSet S e₁ e₂ y z).card = S.card := by
    have := hsum fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one] at this
    omega
  have hI : Inv (splitSet S e₁ e₂ y z) := by
    refine ⟨⟨fun a => ?_, ?_⟩, fun q hq => ?_, fun q hq => ?_, ?_⟩
    · have := hmul a
      have h1 := hS.dep.even a
      rw [Nat.even_iff] at *
      split_ifs at this <;> omega
    · have hs := hsum (fun q => if q.2 = true then 1 else 0)
      rw [← ntrue_eq_sum, ← ntrue_eq_sum] at hs
      have := hS.dep.odd
      simp only [f₁, f₂] at hs
      exact (by omega : ntrue (splitSet S e₁ e₂ y z) = ntrue S) ▸ this
    · unfold splitSet at hq
      rcases mem_insert.mp hq with rfl | hq
      · rw [hwid e₁ hy₁ hz₁]; exact hS.wide e₁ he₁S
      rcases mem_insert.mp hq with rfl | hq
      · rw [hwid e₂ hy₂ hz₂]; exact hS.wide e₂ he₂S
      · exact hS.wide q (hT q hq)
    · unfold splitSet at hq
      rcases mem_insert.mp hq with rfl | hq
      · exact insert_nonempty _ _
      rcases mem_insert.mp hq with rfl | hq
      · exact insert_nonempty _ _
      · exact hS.ne q (hT q hq)
    · have hs := hsum (fun q => q.1.card - 2)
      simp only [f₁, f₂, hwid e₁ hy₁ hz₁, hwid e₂ hy₂ hz₂] at hs
      have := hS.phi
      omega
  have hmu : mu (splitSet S e₁ e₂ y z) < mu S := by
    unfold mu kap
    rw [hcard]
    have hlt : ∑ a, (mult (splitSet S e₁ e₂ y z) a - 2) < ∑ a, (mult S a - 2) := by
      refine sum_lt_sum (fun a _ => ?_) ⟨y, mem_univ _, ?_⟩
      · have := hmul a
        split_ifs at this with h1 h2 h2
        · subst h1; exact absurd h2 hyz
        · omega
        · subst h2; rw [hz]; omega
        · omega
      · have := hmul y
        simp only [if_true, hyz, if_false, add_zero] at this
        omega
    omega
  exact Or.inr ⟨_, G₄, hI, hmu, hcard.le, hR₄, hr₄.mono (by simp only [card_singleton]; omega)⟩

/-! ### Small states -/

/-- **A state with at most four equations is refuted** on its at most `16` variables. -/
theorem base_refute {base G : Finset (Pattern n)} {S : Finset (Eqn n)} {B : ℕ} (hS : Inv S)
    (hR : Rep G S) (hr : Run base G B) (h4 : S.card ≤ 4) :
    ∃ H, Run base H (B + 2228224) ∧ Pattern.empty n ∈ H := by
  classical
  set W := S.biUnion fun q => q.1
  have hW : W.card ≤ 16 := (card_biUnion_le).trans <| (sum_le_sum fun q hq => hS.wide q hq).trans
    (by rw [sum_const, smul_eq_mul]; omega)
  obtain ⟨H, hH, he⟩ := hr.refute (W := W) fun w => by
    obtain ⟨q, hq, hv⟩ := exists_violated_of_dep hS.dep w
    obtain ⟨P, hP, hs, hc⟩ := hR.1 q hq w hv
    exact ⟨P, hP, hs.trans (subset_biUnion_of_mem _ hq), hc⟩
  refine ⟨H, hH.mono ?_, he⟩
  have : (W.card + 1) * 2 ^ W.card ≤ 17 * 2 ^ 16 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hW)
  omega

end XorTight

end Redundancy
