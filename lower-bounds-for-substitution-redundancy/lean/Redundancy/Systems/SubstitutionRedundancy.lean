import Redundancy.Foundations.Subcubes

/-!
# Substitution redundancy on faces

The width strategy for SR⁻, blocked faces under automorphisms, SR⁻ size lower bounds by restriction,
and near-automorphisms. Used for Theorems 1 and 2.
-/

open Computability Turing

universe u

/-! ## The collapse step of the SR⁻ width strategy, conditional on blocking

* RUP lines are narrow resolution (`UnitRefutable.narrowDerivable`): if every blanket of
  `G` is derived within width `k` and fixes at most `m` variables, a face `C` that unit
  propagation from `G` refutes is derived within width `k` when `|C| + m + 1 ≤ k`. The proof
  derives `C ∨ l` for every propagated literal `l` from its reason clause and the earlier
  `C ∨ lᵢ` (`NarrowDerivable.of_conflict`, `NarrowDerivable.elim_side`). Sieve steps are
  narrow too (`FamilySieveStep.narrowDerivable`).

**Deviation from the README.** The README says "width `≤ w + 3`". What is proved is
`w + max w 3 + 1` (at most `2w + 1` for `w ≥ 3`). A RUP line `C` over earlier lines of width
`w` resolves reason clauses that may themselves be earlier lines of width `w`, and the standard
simulation then writes clauses of width `|C| + w`. The `w + 3` bound would need every reason
clause to be an original 3-blanket. The factor of two is harmless: `W = Ω(n)` still gives
`w = Ω(n)`.

Contents: the blocking hypothesis; RUP lines are narrow; the collapse;
3-blanket systems, width lower bounds, Tseitin. -/

namespace Redundancy

section SRMinusCollapse

variable {n : ℕ}

/-! ### The blocking hypothesis -/

/-! ### A RUP line is a narrow resolution derivation -/

/-- The face `C` with the literal `l` set the other way is covered by a face that the
width-`k` sieve derives. -/
def NarrowCoversOff (base : List (Pattern n)) (k : ℕ) (C : Pattern n) (l : Fin n × Bool) :
    Prop :=
  ∃ D, NarrowDerivable base k (Pattern.empty n) D ∧ ∀ v, C.Covers v → v l.1 = !l.2 → D.Covers v

theorem Pattern.empty_le (R : Pattern n) : (Pattern.empty n).Le R := fun _ h => by
  simp [Pattern.empty] at h

theorem Pattern.card_sdiff_empty (R : Pattern n) :
    (R.fixed \ (Pattern.empty n).fixed).card = R.width := by
  simp [Pattern.width, Pattern.empty]

/-- A face lying inside a derived face is derived, if it is narrow enough. -/
theorem NarrowDerivable.of_covers {base : List (Pattern n)} {k : ℕ} {R P : Pattern n}
    (hP : NarrowDerivable base k (Pattern.empty n) P) (hR : R.width ≤ k)
    (hcov : ∀ v, R.Covers v → P.Covers v) : NarrowDerivable base k (Pattern.empty n) R :=
  .refine hP (Pattern.empty_le R) (by rw [Pattern.card_sdiff_empty]; exact hR) hcov

/-- **Eliminating side literals.** If the face "`C` and every literal of `T`" lies inside a
derived face `D0`, and for every literal `l` of `T` the face "`C` and not `l`" lies inside a
derived face, then every face between `C` and `C ∪ T` is derived within width
`|C| + |T|`. -/
theorem NarrowDerivable.elim_side {base : List (Pattern n)} {k : ℕ} {C D0 : Pattern n}
    {T : Finset (Fin n × Bool)} (hD0 : NarrowDerivable base k (Pattern.empty n) D0)
    (hcov0 : ∀ v, C.Covers v → (∀ l ∈ T, v l.1 = l.2) → D0.Covers v)
    (hT : ∀ l ∈ T, NarrowCoversOff base k C l)
    (hfree : ∀ l ∈ T, (l.1, !l.2) ∉ C.fixed) (hcons : ∀ l ∈ T, (l.1, !l.2) ∉ T)
    (hk : C.width + T.card ≤ k) :
    ∀ (m : ℕ) (R : Pattern n), C.fixed ⊆ R.fixed → R.fixed ⊆ C.fixed ∪ T →
      (T \ R.fixed).card = m → NarrowDerivable base k (Pattern.empty n) R := by
  intro m
  induction m with
  | zero =>
    intro R hCR hRT hm
    have hTR : T ⊆ R.fixed := by
      intro l hl
      by_contra hn
      have : l ∈ T \ R.fixed := Finset.mem_sdiff.mpr ⟨hl, hn⟩
      rw [Finset.card_eq_zero.mp hm] at this
      simp at this
    have hw : R.width ≤ k := (Finset.card_le_card hRT).trans
      ((Finset.card_union_le _ _).trans hk)
    exact hD0.of_covers hw fun v hv =>
      hcov0 v (fun ib hib => hv ib (hCR hib)) fun l hl => hv l (hTR hl)
  | succ m ih =>
    intro R hCR hRT hm
    obtain ⟨l, hl⟩ : (T \ R.fixed).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hlT, hlR⟩ := Finset.mem_sdiff.mp hl
    obtain ⟨x, c⟩ := l
    have hnot : (x, !c) ∉ R.fixed := by
      intro h
      rcases Finset.mem_union.mp (hRT h) with h' | h'
      · exact hfree _ hlT h'
      · exact hcons _ hlT h'
    have hf : R.Free x := by
      cases c
      · exact ⟨hnot, hlR⟩
      · exact ⟨hlR, hnot⟩
    have hRsub : R.fixed ⊆ C.fixed ∪ T.erase (x, c) := by
      intro ib hib
      rcases Finset.mem_union.mp (hRT hib) with h' | h'
      · exact Finset.mem_union_left _ h'
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, h'⟩)
        rintro rfl
        exact hlR hib
    have hRw : R.width + 1 ≤ k := by
      have h1 := (Finset.card_le_card hRsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_erase_of_mem hlT
      have h3 : 0 < T.card := Finset.card_pos.mpr ⟨_, hlT⟩
      unfold Pattern.width at hk ⊢
      omega
    -- the half on the side of `(x, c)`
    have h1 : NarrowDerivable base k (Pattern.empty n) (R.assign x c hf) := by
      refine ih _ (fun ib hib => Finset.mem_insert_of_mem (hCR hib)) ?_ ?_
      · intro ib hib
        rcases Finset.mem_insert.mp hib with rfl | h'
        · exact Finset.mem_union_right _ hlT
        · exact hRT h'
      · have : T \ (R.assign x c hf).fixed = (T \ R.fixed).erase (x, c) := by
          ext ib
          simp only [Pattern.assign, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [this, Finset.card_erase_of_mem hl, hm]
        rfl
    -- the half on the other side
    obtain ⟨D, hD, hDcov⟩ := hT _ hlT
    have h2 : NarrowDerivable base k (Pattern.empty n) (R.assign x (!c) hf) := by
      refine hD.of_covers ?_ fun v hv => ?_
      · have : (R.assign x (!c) hf).width = R.width + 1 := by
          unfold Pattern.width Pattern.assign
          exact Finset.card_insert_of_notMem hnot
        omega
      · obtain ⟨hvR, hvx⟩ := (R.assign_covers_iff x (!c) hf v).mp hv
        exact hDcov v (fun ib hib => hvR ib (hCR hib)) hvx
    exact .merge x c h1 h2 (Pattern.empty_le R) (by rw [Pattern.card_sdiff_empty]; omega)
      (fun v hv hvx => (R.assign_covers_iff x c hf v).mpr ⟨hv, hvx⟩)
      (fun v hv hvx => (R.assign_covers_iff x (!c) hf v).mpr ⟨hv, hvx⟩)

/-- **The conflict step.** If a derived face `B` fixes only literals of `C` and literals `l`
for which "`C` and not `l`" is already derived, then `C` is derived within width `|C| + |B|`.
(Technically: resolve the reason clause `B` against the clauses `C ∨ l`.) -/
theorem NarrowDerivable.of_conflict {base : List (Pattern n)} {k : ℕ} {C B : Pattern n}
    {s : Finset (Fin n × Bool)} (hB : NarrowDerivable base k (Pattern.empty n) B)
    (hBs : B.fixed ⊆ C.fixed ∪ s) (hs : ∀ l ∈ s, l ∈ C.fixed ∨ NarrowCoversOff base k C l)
    (hk : C.width + B.width ≤ k) : NarrowDerivable base k (Pattern.empty n) C := by
  set T := B.fixed \ C.fixed with hTdef
  have hoff : ∀ l ∈ T, NarrowCoversOff base k C l := by
    intro l hl
    obtain ⟨hlB, hlC⟩ := Finset.mem_sdiff.mp hl
    rcases Finset.mem_union.mp (hBs hlB) with h | h
    · exact absurd h hlC
    · exact (hs l h).resolve_left hlC
  by_cases hex : ∃ l ∈ T, (l.1, !l.2) ∈ C.fixed
  · obtain ⟨l, hl, hlC⟩ := hex
    obtain ⟨D, hD, hDcov⟩ := hoff l hl
    exact hD.of_covers (by omega) fun v hv => hDcov v hv (hv _ hlC)
  · push Not at hex
    have hTB : T.card ≤ B.width := Finset.card_le_card Finset.sdiff_subset
    refine NarrowDerivable.elim_side hB ?_ hoff hex ?_ (by omega) _ C (fun _ h => h)
      Finset.subset_union_left rfl
    · intro v hv hvT ib hib
      by_cases hC : ib ∈ C.fixed
      · exact hv ib hC
      · exact hvT ib (Finset.mem_sdiff.mpr ⟨hib, hC⟩)
    · intro l hl hl'
      have h1 := (Finset.mem_sdiff.mp hl).1
      have h2 := (Finset.mem_sdiff.mp hl').1
      obtain ⟨x, c⟩ := l
      cases c
      · exact B.consistent x ⟨h2, h1⟩
      · exact B.consistent x ⟨h1, h2⟩

/-- **Unit propagation is narrow resolution, relative to its blankets.** Let every blanket of
`G` be derived by the sieve within width `k`, and fix at most `m` variables. If unit
propagation from `G` refutes `s`, then every face `C` with `|C| + m + 1 ≤ k`, such that each
literal of `s` is in `C` or has "`C` and not the literal" derived, is derived within width
`k`. -/
theorem UnitRefutable.narrowDerivable_aux {base : List (Pattern n)} {k m : ℕ}
    {G : Finset (Pattern n)} {s : Finset (Fin n × Bool)} (h : UnitRefutable G s)
    (hG : ∀ P ∈ G, NarrowDerivable base k (Pattern.empty n) P) (hGw : ∀ P ∈ G, P.width ≤ m) :
    ∀ C : Pattern n, C.width + m + 1 ≤ k →
      (∀ l ∈ s, l ∈ C.fixed ∨ NarrowCoversOff base k C l) →
      NarrowDerivable base k (Pattern.empty n) C := by
  induction h with
  | @conflict s B hB hsub =>
    intro C hk hs
    have := hGw B hB
    exact NarrowDerivable.of_conflict (hG B hB) (hsub.trans Finset.subset_union_right) hs
      (by omega)
  | @clash s i ht hf =>
    intro C hk hs
    have hCw : C.width ≤ k := by omega
    rcases hs _ ht with h1 | ⟨D1, hD1, hc1⟩ <;> rcases hs _ hf with h0 | ⟨D0, hD0, hc0⟩
    · exact absurd ⟨h1, h0⟩ (C.consistent i)
    · exact hD0.of_covers hCw fun v hv => hc0 v hv (hv _ h1)
    · exact hD1.of_covers hCw fun v hv => hc1 v hv (hv _ h0)
    · exact .merge i false hD1 hD0 (Pattern.empty_le C)
        (by rw [Pattern.card_sdiff_empty]; exact hCw) (fun v hv hvi => hc1 v hv hvi)
        (fun v hv hvi => hc0 v hv hvi)
  | @unit s B i b hB hsub _ ih =>
    intro C hk hs
    have hBw := hGw B hB
    refine ih C hk fun l hl => ?_
    rcases Finset.mem_insert.mp hl with rfl | hl
    · by_cases h1 : (i, !b) ∈ C.fixed
      · exact Or.inl h1
      right
      by_cases h2 : (i, b) ∈ C.fixed
      · refine ⟨C, NarrowDerivable.of_conflict (hG B hB) ?_ hs (by omega),
          fun v hv _ => hv⟩
        intro ib hib
        rcases Finset.mem_insert.mp (hsub hib) with rfl | h'
        · exact Finset.mem_union_left _ h2
        · exact Finset.mem_union_right _ h'
      have hfC : C.Free i := by
        cases b
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
      set C' := C.assign i b hfC with hC'
      have hC'w : C'.width = C.width + 1 := by
        rw [hC']
        unfold Pattern.width Pattern.assign
        exact Finset.card_insert_of_notMem h2
      have hcovC : ∀ v, C'.Covers v → C.Covers v := fun v hv =>
        ((C.assign_covers_iff i b hfC v).mp hv).1
      have hs' : ∀ l ∈ s, l ∈ C'.fixed ∨ NarrowCoversOff base k C' l := by
        intro l hl
        rcases hs l hl with h | ⟨D, hD, hDc⟩
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr ⟨D, hD, fun v hv hvl => hDc v (hcovC v hv) hvl⟩
      have hBC' : B.fixed ⊆ C'.fixed ∪ s := by
        intro ib hib
        rcases Finset.mem_insert.mp (hsub hib) with rfl | h'
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ h'
      refine ⟨C', NarrowDerivable.of_conflict (hG B hB) hBC' hs' (by omega), fun v hv hvi => ?_⟩
      exact (C.assign_covers_iff i b hfC v).mpr ⟨hv, by simpa using hvi⟩
    · exact hs l hl

/-- **A RUP line is narrow.** If every blanket of `G` is derived within width `k` and fixes at
most `m` variables, a face `C` that unit propagation from `G` refutes is derived within width
`k` as soon as `|C| + m + 1 ≤ k`. (Technically: the input-resolution derivation of a RUP clause
`C` from clauses of width at most `m` has width at most `|C| + m + 1`.) -/
theorem UnitRefutable.narrowDerivable {base : List (Pattern n)} {k m : ℕ}
    {G : Finset (Pattern n)} {C : Pattern n} (h : UnitRefutable G C.fixed)
    (hG : ∀ P ∈ G, NarrowDerivable base k (Pattern.empty n) P) (hGw : ∀ P ∈ G, P.width ≤ m)
    (hk : C.width + m + 1 ≤ k) : NarrowDerivable base k (Pattern.empty n) C :=
  h.narrowDerivable_aux hG hGw C hk fun _ hl => Or.inl hl

/-! ### The collapse -/

/-! ### Collapse on 3-blanket systems, and the width lower bounds it transfers -/

end SRMinusCollapse

end Redundancy

/-! ## Blocking fails under automorphisms; a conditional SR⁻ size lower bound by restriction

**Deviations from the plan.** (1) Tseitin is dropped as a target: blocking is refuted there
(). (2) The literal closure of SR⁻ under restriction is false; the proved variant needs
`LitSubst.MapsInto`. Because a random restriction is not compatible with arbitrary witnesses, the
hypothesis is stated on the restricted lines of the original derivation, not as
`SRMinusBlocking (F|ρ) w`. (3) Restricted parity systems are not `ParityBoard`s (constraints lose
variables), and no width lower bound for rigid systems is proved here, so the restricted width lower
bound is a
hypothesis, as is the fraction of good seeds. (4) The Ben-Sasson–Wigderson tradeoff is not needed.

Contents: the obstruction; restrictions and (a); the hypothesis and the restricted
collapse; random restrictions and the size lower bound. -/

namespace Redundancy

/-! ### The automorphism obstruction -/

section SRMinusObstruction

variable {n : ℕ}

/-- The face fixing the one variable `x` to `b` (in clause terms: the unit clause `x ≠ b`). -/
def Pattern.lit (x : Fin n) (b : Bool) : Pattern n where
  fixed := {(x, b)}
  consistent := by
    intro i h
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := h
    rw [← h1] at h2
    cases h2

@[simp] theorem Pattern.lit_fixed (x : Fin n) (b : Bool) :
    (Pattern.lit x b).fixed = {(x, b)} := rfl

/-- The substitution that flips the variables of `E` and leaves the others alone. -/
def LitSubst.flipOn (E : Finset (Fin n)) : LitSubst n := fun y => .inr (y, decide (y ∈ E))

end SRMinusObstruction

/-! ### Restrictions, and closure of SR⁻ under restriction -/

section SRMinusRestriction

variable {n : ℕ}

/-- **The restriction `ρ` does not kill the face `P`.** `ρ` (a face, read as a partial assignment)
sets no variable of `P` the other way. In clause terms: `ρ` does not satisfy the clause `¬P`. -/
def Pattern.Compat (P ρ : Pattern n) : Prop := ∀ ib ∈ P.fixed, (ib.1, !ib.2) ∉ ρ.fixed

instance (P ρ : Pattern n) : Decidable (P.Compat ρ) := by
  unfold Pattern.Compat
  infer_instance

/-- **A face under a restriction.** The settings of `P` that `ρ` does not already make; for a face
not killed by `ρ` this is the clause `¬P` with its literals falsified by `ρ` removed. The cube is
not shrunk: the variables `ρ` sets simply stop occurring. -/
def Pattern.restrictBy (P ρ : Pattern n) : Pattern n where
  fixed := P.fixed \ ρ.fixed
  consistent := fun i h =>
    P.consistent i ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩

@[simp] theorem Pattern.restrictBy_fixed (P ρ : Pattern n) :
    (P.restrictBy ρ).fixed = P.fixed \ ρ.fixed := rfl

/-- A face does not set a variable both ways. -/
theorem Pattern.not_mem_neg {ρ : Pattern n} {x : Fin n} {c : Bool} (h : (x, c) ∈ ρ.fixed) :
    (x, !c) ∉ ρ.fixed := fun h' => by
  cases c
  · exact ρ.consistent x ⟨h', h⟩
  · exact ρ.consistent x ⟨h, h'⟩

/-- **A system under a restriction** `F|ρ`: the blankets not killed by `ρ`, restricted. -/
def PatternFamily.restrictBy (F : Finset (Pattern n)) (ρ : Pattern n) : Finset (Pattern n) :=
  (F.filter fun P => P.Compat ρ).image fun P => P.restrictBy ρ

theorem PatternFamily.mem_restrictBy {F : Finset (Pattern n)} {ρ Q : Pattern n} :
    Q ∈ PatternFamily.restrictBy F ρ ↔ ∃ P ∈ F, P.Compat ρ ∧ P.restrictBy ρ = Q := by
  simp [PatternFamily.restrictBy, and_assoc]

theorem PatternFamily.restrictBy_mem {F : Finset (Pattern n)} {ρ P : Pattern n} (hP : P ∈ F)
    (hc : P.Compat ρ) : P.restrictBy ρ ∈ PatternFamily.restrictBy F ρ :=
  PatternFamily.mem_restrictBy.mpr ⟨P, hP, hc, rfl⟩

/-- Unit propagation refutes every face inside a refuted face. -/
theorem UnitRefutable.mono_set {F : Finset (Pattern n)} {s t : Finset (Fin n × Bool)}
    (h : UnitRefutable F s) (hst : s ⊆ t) : UnitRefutable F t := by
  induction h generalizing t with
  | conflict hB hsub => exact .conflict hB (hsub.trans hst)
  | clash i ht hf => exact .clash i (hst ht) (hst hf)
  | unit i b hB hsub _ ih =>
    exact .unit i b hB (hsub.trans (Finset.insert_subset_insert _ hst))
      (ih (Finset.insert_subset_insert _ hst))

/-- **Unit propagation is closed under restriction.** If unit propagation from `F` refutes the
settings `s`, and `s` does not contradict `ρ`, then unit propagation from `F|ρ` refutes the
settings of `s` that `ρ` does not make. -/
theorem UnitRefutable.restrictBy {F : Finset (Pattern n)} {s : Finset (Fin n × Bool)}
    (h : UnitRefutable F s) (ρ : Pattern n) (hs : ∀ ib ∈ s, (ib.1, !ib.2) ∉ ρ.fixed) :
    UnitRefutable (PatternFamily.restrictBy F ρ) (s \ ρ.fixed) := by
  induction h with
  | @conflict s B hB hsub =>
    exact .conflict (PatternFamily.restrictBy_mem hB fun ib hib => hs ib (hsub hib))
      (Finset.sdiff_subset_sdiff hsub subset_rfl)
  | @clash s i ht hf =>
    exact .clash i (Finset.mem_sdiff.mpr ⟨ht, fun h => hs _ hf h⟩)
      (Finset.mem_sdiff.mpr ⟨hf, fun h => hs _ ht h⟩)
  | @unit s B i b hB hsub _ ih =>
    have hBc : (i, !b) ∉ ρ.fixed → B.Compat ρ := by
      intro hn ib hib
      rcases Finset.mem_insert.mp (hsub hib) with rfl | h
      · exact hn
      · exact hs ib h
    have hs' : (i, b) ∉ ρ.fixed → ∀ ib ∈ insert (i, !b) s, (ib.1, !ib.2) ∉ ρ.fixed := by
      intro hn ib hib
      rcases Finset.mem_insert.mp hib with rfl | h
      · simpa using hn
      · exact hs ib h
    by_cases h1 : (i, b) ∈ ρ.fixed
    · refine .conflict (PatternFamily.restrictBy_mem hB (hBc (Pattern.not_mem_neg h1))) ?_
      intro ib hib
      obtain ⟨hibB, hibρ⟩ := Finset.mem_sdiff.mp hib
      rcases Finset.mem_insert.mp (hsub hibB) with rfl | h
      · exact absurd h1 hibρ
      · exact Finset.mem_sdiff.mpr ⟨h, hibρ⟩
    by_cases h2 : (i, !b) ∈ ρ.fixed
    · have := ih (hs' h1)
      rwa [Finset.insert_sdiff_of_mem _ h2] at this
    · have := ih (hs' h1)
      rw [Finset.insert_sdiff_of_notMem _ h2] at this
      refine .unit i b (PatternFamily.restrictBy_mem hB (hBc h2)) ?_ this
      intro ib hib
      obtain ⟨hibB, hibρ⟩ := Finset.mem_sdiff.mp hib
      rcases Finset.mem_insert.mp (hsub hibB) with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h, hibρ⟩)

/-- If every corner of the half of `A` with variable `i` at `b` lies in `P`, and `A` does not set
`i`
to `!b`, then `P` fixes only settings of `A` and `(i, b)`. -/
theorem Pattern.subset_insert_of_half {A P : Pattern n} {i : Fin n} {b : Bool}
    (h : ∀ v, A.Covers v ∧ v i = b → P.Covers v) (hA : (i, !b) ∉ A.fixed) :
    P.fixed ⊆ insert (i, b) A.fixed := by
  rintro ⟨y, c⟩ hyc
  by_contra hn
  let v : Vertex n := fun z => if z = i then b else if (z, true) ∈ A.fixed then true
    else if (z, false) ∈ A.fixed then false else !c
  have hv : A.Covers v ∧ v i = b := by
    refine ⟨?_, by simp [v]⟩
    rintro ⟨z, d⟩ hzd
    simp only [v]
    by_cases hzi : z = i
    · subst hzi
      rw [if_pos rfl]
      cases b <;> cases d <;> simp_all
    · rw [if_neg hzi]
      cases d
      · have : (z, true) ∉ A.fixed := fun h => A.consistent z ⟨h, hzd⟩
        simp [this, hzd]
      · simp [hzd]
  have hc := h v hv (y, c) hyc
  simp only [v] at hc
  by_cases hyi : y = i
  · subst hyi
    rw [if_pos rfl] at hc
    exact hn (by rw [hc]; exact Finset.mem_insert_self _ _)
  · rw [if_neg hyi] at hc
    split_ifs at hc with h1 h2
    · exact hn (Finset.mem_insert_of_mem (by rw [← hc]; exact h1))
    · exact hn (Finset.mem_insert_of_mem (by rw [← hc]; exact h2))
    · cases c <;> simp at hc

/-- A face fixing only settings of `A` and one setting that `A` or `ρ` makes survives `ρ` and lies
over `A|ρ`. -/
theorem Pattern.restrict_le_of_subset_insert {A P ρ : Pattern n} {i : Fin n} {c : Bool}
    (hA : A.Compat ρ) (hsub : P.fixed ⊆ insert (i, c) A.fixed)
    (hic : (i, c) ∈ A.fixed ∨ (i, c) ∈ ρ.fixed) :
    P.Compat ρ ∧ (P.restrictBy ρ).Le (A.restrictBy ρ) := by
  constructor
  · intro ib hib
    rcases Finset.mem_insert.mp (hsub hib) with rfl | h
    · rcases hic with h | h
      · exact hA _ h
      · exact Pattern.not_mem_neg h
    · exact hA ib h
  · intro ib hib
    obtain ⟨hibP, hibρ⟩ := Finset.mem_sdiff.mp hib
    rcases Finset.mem_insert.mp (hsub hibP) with rfl | h
    · rcases hic with h | h
      · exact Finset.mem_sdiff.mpr ⟨h, hibρ⟩
      · exact absurd h hibρ
    · exact Finset.mem_sdiff.mpr ⟨h, hibρ⟩

/-- **Sieve steps are closed under restriction.** A merge on a variable that `ρ` sets becomes a
subsumption. -/
theorem FamilySieveStep.restrictBy {G : Finset (Pattern n)} {A ρ : Pattern n}
    (h : FamilySieveStep G A) (hA : A.Compat ρ) :
    FamilySieveStep (PatternFamily.restrictBy G ρ) (A.restrictBy ρ) := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨_, PatternFamily.restrictBy_mem hP fun ib hib => hA ib (hle hib),
      Finset.sdiff_subset_sdiff hle subset_rfl⟩
  by_cases hAt : (i, true) ∈ A.fixed
  · have hs1 := Pattern.subset_insert_of_half h1 (Pattern.not_mem_neg hAt)
    obtain ⟨hc, hle⟩ := Pattern.restrict_le_of_subset_insert hA hs1 (Or.inl hAt)
    exact Or.inl ⟨_, PatternFamily.restrictBy_mem hP1 hc, hle⟩
  by_cases hAf : (i, false) ∈ A.fixed
  · have hs0 := Pattern.subset_insert_of_half h0 (Pattern.not_mem_neg hAf)
    obtain ⟨hc, hle⟩ := Pattern.restrict_le_of_subset_insert hA hs0 (Or.inl hAf)
    exact Or.inl ⟨_, PatternFamily.restrictBy_mem hP0 hc, hle⟩
  have hs0 := Pattern.subset_insert_of_half h0 hAt
  have hs1 := Pattern.subset_insert_of_half h1 hAf
  by_cases hρf : (i, false) ∈ ρ.fixed
  · obtain ⟨hc, hle⟩ := Pattern.restrict_le_of_subset_insert hA hs0 (Or.inr hρf)
    exact Or.inl ⟨_, PatternFamily.restrictBy_mem hP0 hc, hle⟩
  by_cases hρt : (i, true) ∈ ρ.fixed
  · obtain ⟨hc, hle⟩ := Pattern.restrict_le_of_subset_insert hA hs1 (Or.inr hρt)
    exact Or.inl ⟨_, PatternFamily.restrictBy_mem hP1 hc, hle⟩
  have hc0 : P0.Compat ρ := by
    intro ib hib
    rcases Finset.mem_insert.mp (hs0 hib) with rfl | h
    · exact hρt
    · exact hA ib h
  have hc1 : P1.Compat ρ := by
    intro ib hib
    rcases Finset.mem_insert.mp (hs1 hib) with rfl | h
    · exact hρf
    · exact hA ib h
  refine Or.inr ⟨i, _, PatternFamily.restrictBy_mem hP0 hc0, _,
    PatternFamily.restrictBy_mem hP1 hc1, ?_, ?_⟩
  · rintro v ⟨hv, hvi⟩ ib hib
    obtain ⟨hibP, hibρ⟩ := Finset.mem_sdiff.mp hib
    rcases Finset.mem_insert.mp (hs0 hibP) with rfl | h
    · exact hvi
    · exact hv ib (Finset.mem_sdiff.mpr ⟨h, hibρ⟩)
  · rintro v ⟨hv, hvi⟩ ib hib
    obtain ⟨hibP, hibρ⟩ := Finset.mem_sdiff.mp hib
    rcases Finset.mem_insert.mp (hs1 hibP) with rfl | h
    · exact hvi
    · exact hv ib (Finset.mem_sdiff.mpr ⟨h, hibρ⟩)

/-- **The witness maps the face `ρ` into itself**: every variable that `ρ` sets is sent by `σ` to
the
constant `ρ` gives it, or to a variable that `ρ` sets, with the sign that makes the value agree. The
identity on the variables of `ρ` is the main case. Semantically, `σ` maps the corners of `ρ` to
corners of `ρ` (`LitSubst.MapsInto.apply_covers`). -/
def LitSubst.MapsInto (σ : LitSubst n) (ρ : Pattern n) : Prop :=
  ∀ xb ∈ ρ.fixed, σ xb.1 = .inl xb.2 ∨ ∃ jc ∈ ρ.fixed, σ xb.1 = .inr (jc.1, jc.2 ^^ xb.2)

/-- **A witness under a restriction**: a variable sent to a variable that `ρ` sets is sent to the
constant that results. -/
def LitSubst.restrictBy (σ : LitSubst n) (ρ : Pattern n) : LitSubst n := fun x =>
  match σ x with
  | .inl c => .inl c
  | .inr (j, f) =>
    if (j, true) ∈ ρ.fixed then .inl (true ^^ f)
    else if (j, false) ∈ ρ.fixed then .inl (false ^^ f) else .inr (j, f)

/-- **(a) The SR check is closed under restriction, for witnesses that map `ρ` into itself.** If
`C` passes `SRCheck` against `G` with witness `σ`, `ρ` does not kill `C`, and `σ.MapsInto ρ`, then
`C|ρ` passes `SRCheck` against `G|ρ` with witness `σ.restrictBy ρ`. Without `MapsInto` this fails
(`exists_srCheck_restrictBy_fails`). -/
theorem SRCheck.restrictBy {G : Finset (Pattern n)} {C ρ : Pattern n} {σ : LitSubst n}
    (h : SRCheck G C σ) (hC : C.Compat ρ) (hσ : σ.MapsInto ρ) :
    SRCheck (PatternFamily.restrictBy G ρ) (C.restrictBy ρ) (σ.restrictBy ρ) := by
  intro P' hP'
  obtain ⟨P, hP, hPc, rfl⟩ : ∃ P ∈ insert C G, P.Compat ρ ∧ P.restrictBy ρ = P' := by
    rcases Finset.mem_insert.mp hP' with rfl | hP'
    · exact ⟨C, Finset.mem_insert_self _ _, hC, rfl⟩
    · obtain ⟨P, hP, hc, rfl⟩ := PatternFamily.mem_restrictBy.mp hP'
      exact ⟨P, Finset.mem_insert_of_mem hP, hc, rfl⟩
  -- a literal of `P` set by `ρ` is sent by `σ` into `ρ`
  have hdom : ∀ x b, (x, b) ∈ P.fixed → (x, b) ∈ ρ.fixed →
      ∀ j f, σ x = .inr (j, f) → (j, b ^^ f) ∈ ρ.fixed := by
    intro x b _ hxρ j f hσx
    rcases hσ _ hxρ with h1 | ⟨⟨j', c⟩, hjc, h1⟩
    · simp only at h1
      rw [h1] at hσx
      cases hσx
    · simp only at h1
      rw [h1] at hσx
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hσx
      obtain ⟨rfl, rfl⟩ := hσx
      convert hjc using 2
      cases b <;> cases c <;> rfl
  rcases h P hP with ⟨⟨x, b⟩, hxb, hσx⟩ | hur
  · left
    have hxρ : (x, b) ∉ ρ.fixed := by
      intro hxρ
      rcases hσ _ hxρ with h1 | ⟨_, _, h1⟩ <;> simp only at h1 hσx <;> rw [h1] at hσx <;>
        simp at hσx
    exact ⟨(x, b), Finset.mem_sdiff.mpr ⟨hxb, hxρ⟩, by
      simp only at hσx ⊢
      simp [LitSubst.restrictBy, hσx]⟩
  by_cases hkill : (σ.restrictBy ρ).Kills (P.restrictBy ρ).fixed
  · exact Or.inl hkill
  right
  have hpull : ∀ ib ∈ σ.pull P.fixed, ∃ x b j f, (x, b) ∈ P.fixed ∧ σ x = .inr (j, f) ∧
      ib = (j, b ^^ f) := by
    intro ib hib
    obtain ⟨⟨x, b⟩, hxb, hmem⟩ := Finset.mem_biUnion.mp hib
    cases hσx : σ x with
    | inl c => simp [hσx, LitSubst.litPull] at hmem
    | inr p =>
      rw [hσx] at hmem
      simp only [LitSubst.litPull, Finset.mem_singleton] at hmem
      exact ⟨x, b, p.1, p.2, hxb, hσx, hmem⟩
  have hs : ∀ ib ∈ C.fixed ∪ σ.pull P.fixed, (ib.1, !ib.2) ∉ ρ.fixed := by
    intro ib hib
    rcases Finset.mem_union.mp hib with h1 | h1
    · exact hC ib h1
    · obtain ⟨x, b, j, f, hxb, hσx, rfl⟩ := hpull ib h1
      intro hneg
      simp only at hneg
      by_cases hxρ : (x, b) ∈ ρ.fixed
      · exact Pattern.not_mem_neg (hdom x b hxb hxρ j f hσx) hneg
      · apply hkill
        refine ⟨(x, b), Finset.mem_sdiff.mpr ⟨hxb, hxρ⟩, ?_⟩
        simp only
        cases hb : b <;> cases hf : f <;> subst hb hf <;> simp at hneg <;>
          simp [LitSubst.restrictBy, hσx, hneg] <;> exact Pattern.not_mem_neg hneg
  refine (hur.restrictBy ρ hs).mono_set ?_
  intro ib hib
  obtain ⟨hib1, hibρ⟩ := Finset.mem_sdiff.mp hib
  rcases Finset.mem_union.mp hib1 with h1 | h1
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, hibρ⟩)
  · obtain ⟨x, b, j, f, hxb, hσx, rfl⟩ := hpull ib h1
    have hneg := hs _ hib1
    simp only at hneg hibρ
    have hxρ : (x, b) ∉ ρ.fixed := fun hxρ => hibρ (hdom x b hxb hxρ j f hσx)
    have hjt : (j, true) ∉ ρ.fixed := by cases hb : (b ^^ f) <;> simp_all
    have hjf : (j, false) ∉ ρ.fixed := by cases hb : (b ^^ f) <;> simp_all
    refine Finset.mem_union_right _ (LitSubst.mem_pull (Finset.mem_sdiff.mpr ⟨hxb, hxρ⟩) ?_)
    simp [LitSubst.restrictBy, hσx, hjt, hjf]

/-! ### Blocking under restriction, and the restricted collapse -/

end SRMinusRestriction

/-! ### Random restrictions and the size lower bound -/

end Redundancy

/-! ## Near-automorphisms: no flip or PR witness for a unit on sparse parity systems

The blocking hypothesis of says that on expanding
systems every narrow line passing the SR check is already a RUP line. This section proves the
first case of it, for one family of witnesses. Take a parity system (`ParityBoard`: every
constraint reads three variables and forbids one parity of their sum) such that

* **local sparsity** (`NearAutomorphism.LocallySparse T g`): any `m ≤ g` constraints together read
  at
  least `2m + 1` variables, and
* **trivial kernel** (`NearAutomorphism.TrivialKernel T`): no nonempty set of variables meets every
  constraint in an even number of variables.

Add the unit blanket "variable `x` is at `b`" (`NearAutomorphism.unit x b`) as the first line.

**Deviations from the plan.** Only `LocallySparse T 3` is used (the plan assumed `LS 4`; `LS 4`
implies it by `NearAutomorphism.LocallySparse.mono`). The UP lemma is proved by an invariant (a
closed
region of variables and a corner satisfying every constraint that reads two of them), not by
counting a trace. The flip and PR cases are both derived from one statement about
variable-preserving witnesses. -/

namespace Redundancy

namespace NearAutomorphism

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions -/

/-- The three variables read by the parity constraint `u`. -/
def vars (T : ParityBoard n ι) (u : ι) : Finset (Fin n) := {T.i u, T.j u, T.k u}

omit [Fintype ι] [DecidableEq ι] in
theorem mem_vars {T : ParityBoard n ι} {u : ι} {x : Fin n} :
    x ∈ vars T u ↔ T.Reads u x := by
  simp [vars, ParityBoard.Reads]

omit [Fintype ι] [DecidableEq ι] in
theorem card_vars (T : ParityBoard n ι) (u : ι) : (vars T u).card = 3 := by
  simp [vars, T.hij u, T.hik u, T.hjk u]

/-- The blankets of a parity system, as the family of faces used . -/
noncomputable def board (T : ParityBoard n ι) : Finset (Pattern n) :=
  (T.blockerList.map Blocker.toPattern).toFinset

omit [DecidableEq ι] in
theorem mem_board {T : ParityBoard n ι} {P : Pattern n} :
    P ∈ board T ↔ ∃ u, ∃ B ∈ T.group u, B.toPattern = P := by
  simp only [board, List.mem_toFinset, List.mem_map, ParityBoard.mem_blockerList]
  constructor
  · rintro ⟨B, ⟨u, hu⟩, rfl⟩; exact ⟨u, B, hu, rfl⟩
  · rintro ⟨u, B, hu, rfl⟩; exact ⟨B, ⟨u, hu⟩, rfl⟩

/-- **Local sparsity.** Every nonempty set of at most `g` constraints reads at least
`2|E| + 1` variables in all. At `g = 2`: two constraints share at most one variable. -/
def LocallySparse (T : ParityBoard n ι) (g : ℕ) : Prop :=
  ∀ E : Finset ι, E.Nonempty → E.card ≤ g → 2 * E.card + 1 ≤ (E.biUnion (vars T)).card

omit [Fintype ι] [DecidableEq ι] in
theorem LocallySparse.mono {T : ParityBoard n ι} {g g' : ℕ} (h : LocallySparse T g)
    (hg : g' ≤ g) : LocallySparse T g' := fun E hE hc => h E hE (hc.trans hg)

/-- **Trivial kernel.** No nonempty set `S` of variables meets every constraint in an even
number of variables (over `𝔽₂`: the columns of the constraint matrix are independent). -/
def TrivialKernel (T : ParityBoard n ι) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ u, Odd (vars T u ∩ S).card

/-- **The flip of `S`.** The substitution negating every variable of `S` and keeping the others. -/
def flip (S : Finset (Fin n)) : LitSubst n := fun i => .inr (i, decide (i ∈ S))

/-- **The unit blanket** "variable `x` is at `b`" (in clause terms, the unit clause `x = !b`). -/
def unit (x : Fin n) (b : Bool) : Pattern n where
  fixed := {(x, b)}
  consistent := by
    intro i h
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := h
    rw [← h1] at h2
    exact Bool.noConfusion h2

/-! ### Parity bookkeeping -/

omit [DecidableEq ι] in
theorem mem_violated {T : ParityBoard n ι} {v : Vertex n} {u : ι} :
    u ∈ T.violated v ↔ ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = T.charge u := by
  simp [ParityBoard.violated]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_group {T : ParityBoard n ι} {u : ι} {B : Blocker n} :
    B ∈ T.group u ↔
      B.i = T.i u ∧ B.j = T.j u ∧ B.k = T.k u ∧ ((B.bi ^^ B.bj) ^^ B.bk) = T.charge u :=
  Blocker.mem_parityClass

omit [DecidableEq ι] in
theorem violated_congr {T : ParityBoard n ι} {v w : Vertex n} {u : ι}
    (h : ∀ p ∈ vars T u, v p = w p) : u ∈ T.violated v ↔ u ∈ T.violated w := by
  rw [mem_violated, mem_violated, h _ (by simp [vars]), h _ (by simp [vars]),
    h _ (by simp [vars])]

theorem violated_flip_of_mem {T : ParityBoard n ι} {v : Vertex n} {u : ι} {z : Fin n}
    (hz : z ∈ vars T u) : u ∈ T.violated (flipVertex v z) ↔ u ∉ T.violated v := by
  rw [T.violated_flip, Finset.mem_symmDiff, T.mem_readers, ← mem_vars]
  tauto

theorem violated_flip_of_not_mem {T : ParityBoard n ι} {v : Vertex n} {u : ι} {z : Fin n}
    (hz : z ∉ vars T u) : u ∈ T.violated (flipVertex v z) ↔ u ∈ T.violated v := by
  rw [T.violated_flip, Finset.mem_symmDiff, T.mem_readers, ← mem_vars]
  tauto

omit [Fintype ι] [DecidableEq ι] in
/-- The xor of the three membership bits records the parity of `|vars u ∩ S|`. -/
theorem odd_iff_xor (T : ParityBoard n ι) (u : ι) (S : Finset (Fin n)) :
    Odd (vars T u ∩ S).card ↔
      ((decide (T.i u ∈ S) ^^ decide (T.j u ∈ S)) ^^ decide (T.k u ∈ S)) = true := by
  have hij := T.hij u
  have hik := T.hik u
  have hjk := T.hjk u
  simp only [vars]
  by_cases hi : T.i u ∈ S <;> by_cases hj : T.j u ∈ S <;> by_cases hk : T.k u ∈ S <;>
    simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, hi, hj, hk, hij, hik,
      hjk, Finset.card_insert_of_notMem, Nat.odd_iff]

/-! ### Unit propagation stays in a closed region -/

/-! ### The SR check of a unit against a variable-preserving witness -/

/-! ### Theorem A: no flip witness for a unit -/

/-! ### Theorem A′: a PR witness of a unit is an autarky -/

/-! ### Sanity check: a kernel element is an SR witness -/

omit [DecidableEq ι] in
/-- **A nonzero kernel element through `x` is an SR witness for the unit at `x`.** If every
constraint reads an even number of variables of `S` (on a Tseitin formula: `S` is a set of
cycles), and `x ∈ S`, then the flip of `S` maps the system onto itself and passes the SR check
for either unit blanket at `x`. So the trivial-kernel hypothesis of `not_srCheck_flip` cannot be
dropped. -/
theorem kernel_flip_srCheck (T : ParityBoard n ι) (S : Finset (Fin n))
    (hS : ∀ u, Even (vars T u ∩ S).card) {x : Fin n} (hx : x ∈ S) (b : Bool) :
    SRCheck (board T) (unit x b) (flip S) := by
  intro P hP
  right
  rcases Finset.mem_insert.mp hP with rfl | hP
  · have h1 : (x, b) ∈ (unit x b).fixed ∪ (flip S).pull (unit x b).fixed :=
      Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have h2 : (x, b ^^ decide (x ∈ S)) ∈ (unit x b).fixed ∪ (flip S).pull (unit x b).fixed :=
      Finset.mem_union_right _ (LitSubst.mem_pull (Finset.mem_singleton_self _) rfl)
    simp only [hx, decide_true] at h2
    cases b
    · exact .clash x (by simpa using h2) h1
    · exact .clash x h1 (by simpa using h2)
  · obtain ⟨u, B, hBu, rfl⟩ := mem_board.mp hP
    obtain ⟨hi, hj, hk, hpar⟩ := mem_group.mp hBu
    let B' : Blocker n := ⟨B.i, B.j, B.k, B.hij, B.hik, B.hjk, B.bi ^^ decide (B.i ∈ S),
      B.bj ^^ decide (B.j ∈ S), B.bk ^^ decide (B.k ∈ S)⟩
    have hB' : B' ∈ T.group u := by
      refine mem_group.mpr ⟨hi, hj, hk, ?_⟩
      have hev : ((decide (T.i u ∈ S) ^^ decide (T.j u ∈ S)) ^^ decide (T.k u ∈ S)) = false := by
        have := (odd_iff_xor T u S).not.mp (Nat.not_odd_iff_even.mpr (hS u))
        simpa using this
      show (((B.bi ^^ decide (B.i ∈ S)) ^^ (B.bj ^^ decide (B.j ∈ S))) ^^
        (B.bk ^^ decide (B.k ∈ S))) = T.charge u
      rw [hi, hj, hk, ← hpar]
      revert hev
      cases B.bi <;> cases B.bj <;> cases B.bk <;> cases decide (T.i u ∈ S) <;>
        cases decide (T.j u ∈ S) <;> cases decide (T.k u ∈ S) <;> simp
    refine .conflict (mem_board.mpr ⟨u, B', hB', rfl⟩) ?_
    intro ib hib
    apply Finset.mem_union_right
    simp only [B', Blocker.toPattern, Finset.mem_insert, Finset.mem_singleton] at hib
    rcases hib with rfl | rfl | rfl
    · exact LitSubst.mem_pull (by simp [Blocker.toPattern]) rfl
    · exact LitSubst.mem_pull (by simp [Blocker.toPattern]) rfl
    · exact LitSubst.mem_pull (by simp [Blocker.toPattern]) rfl

end NearAutomorphism

end Redundancy
