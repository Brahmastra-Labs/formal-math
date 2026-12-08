import Definitions.BussThapen

/-!
# Checks on the definitions of `Definitions/BussThapen.lean`

Nothing here is used by the proofs. The file gives a reader evidence that the definitions are
the intended ones:

* unit propagation is sound (`UnitRes.sound`, `UP.unsat`, `RUP.sound`);
* on two variables `x`, `y`: a clause that is blocked, a clause that is not blocked and not
  RAT, a clause that is RAT but not blocked, a clause that is RUP and one that is not;
* a clause that is SPR but not RAT, one that is PR but not SPR, and one that is SR but not
  PR; each negative claim is checked by `decide` over all candidate witnesses, with a
  certificate (`UPStuck`) that unit propagation fails;
* a refutation with deletion of `{x, x̄}`.

The hierarchy BC ⊆ RAT ⊆ SPR ⊆ PR ⊆ SR and the soundness and completeness of the refutation
systems are stated in `Statement.lean` (`RuleHierarchy`, `SoundAndComplete`) and proved in
`Solution.lean`. This file imports Mathlib only.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

/-- Unit propagation is sound: an assignment satisfying every clause of `Γ` satisfies every
clause derived from `Γ` by unit resolution. -/
theorem UnitRes.sound {Γ : CNF n} {v : Fin n → Bool} (hv : ∀ C ∈ Γ, Satisfies v C)
    {C : Clause n} (h : UnitRes Γ C) : Satisfies v C := by
  induction h with
  | ax hC => exact hv _ hC
  | res p _ _ _ ih1 ih2 =>
    obtain ⟨l, hl, hvl⟩ := ih2
    obtain ⟨l', hl', hvl'⟩ := ih1
    obtain rfl : l' = p := by simpa using hl'
    refine ⟨l, mem_erase.mpr ⟨?_, hl⟩, hvl⟩
    rintro rfl
    simp [Lit.neg, hvl'] at hvl

/-- No assignment satisfies the empty clause. -/
theorem not_satisfies_empty (v : Fin n → Bool) : ¬ Satisfies v (∅ : Clause n) := by
  simp [Satisfies]

/-- If `Γ ⊢₁ ⊥` then every assignment falsifies a clause of `Γ`. -/
theorem UP.unsat {Γ : CNF n} (h : UP Γ) (v : Fin n → Bool) : ∃ C ∈ Γ, ¬ Satisfies v C := by
  by_contra hc
  exact not_satisfies_empty v (UnitRes.sound (fun C hC => by_contra fun hn => hc ⟨C, hC, hn⟩) h)

/-- If `Γ ⊢₁ C` then every assignment satisfying `Γ` satisfies `C`. -/
theorem RUP.sound {Γ : CNF n} {C : Clause n} (h : RUP Γ C) {v : Fin n → Bool}
    (hv : ∀ D ∈ Γ, Satisfies v D) : Satisfies v C := by
  obtain ⟨D, hD, hDv⟩ := UP.unsat h v
  rcases mem_union.mp hD with hD | hD
  · exact absurd (hv D hD) hDv
  · obtain ⟨l, hl, rfl⟩ := mem_image.mp hD
    refine ⟨l, hl, ?_⟩
    by_contra hne
    refine hDv ⟨l.neg, mem_singleton_self _, ?_⟩
    cases h1 : v l.1 <;> cases h2 : l.2 <;> simp_all [Lit.neg]

/-! ### Examples on two variables -/

/-- The literal `x`. -/
abbrev exX : Lit 2 := (0, true)
/-- The literal `x̄`. -/
abbrev exNX : Lit 2 := (0, false)
/-- The literal `y`. -/
abbrev exY : Lit 2 := (1, true)
/-- The literal `ȳ`. -/
abbrev exNY : Lit 2 := (1, false)

/-- `x̄ ∨ ȳ` is blocked on `x̄` with respect to `{x ∨ y}`. -/
theorem blocked_example : Blocked ({{exX, exY}} : CNF 2) {exNX, exNY} exNX := by
  unfold Blocked Taut; decide

/-- The unit clause `x̄` is not blocked with respect to `{x ∨ y}`. -/
theorem not_blocked_example : ¬ ∃ p, Blocked ({{exX, exY}} : CNF 2) {exNX} p := by
  unfold Blocked Taut; decide

/-- `y` follows from `{x ∨ y, x̄ ∨ y}` by unit propagation. -/
theorem rup_example : RUP ({{exX, exY}, {exNX, exY}} : CNF 2) {exY} := by
  have h0 : UnitRes (({{exX, exY}, {exNX, exY}} : CNF 2) ∪
      ({exY} : Clause 2).image fun l => {l.neg}) {exNY} := .ax (by decide)
  have h1 : UnitRes (({{exX, exY}, {exNX, exY}} : CNF 2) ∪
      ({exY} : Clause 2).image fun l => {l.neg}) {exX, exY} := .ax (by decide)
  have h2 : UnitRes (({{exX, exY}, {exNX, exY}} : CNF 2) ∪
      ({exY} : Clause 2).image fun l => {l.neg}) {exNX, exY} := .ax (by decide)
  have hx := UnitRes.res exNY h0 h1 (by decide)
  rw [show ({exX, exY} : Clause 2).erase exNY.neg = {exX} by decide] at hx
  have hy := UnitRes.res exX hx h2 (by decide)
  rw [show ({exNX, exY} : Clause 2).erase exX.neg = {exY} by decide] at hy
  have := UnitRes.res exY hy h0 (by decide)
  rwa [show ({exNY} : Clause 2).erase exY.neg = ∅ by decide] at this

/-- `x̄` is not RUP with respect to `{x ∨ y}`: the assignment `x = 1`, `y = 0` satisfies
`x ∨ y` and falsifies `x̄`. -/
theorem not_rup_example : ¬ RUP ({{exX, exY}} : CNF 2) {exNX} := by
  intro h
  have := RUP.sound h (v := fun i => i = 0) (by unfold Satisfies; decide)
  revert this
  unfold Satisfies
  decide

/-- `x̄` is RAT on `x̄` with respect to `{x ∨ y, y}`, although it is not blocked. -/
theorem rat_example : RATon ({{exX, exY}, {exY}} : CNF 2) {exNX} exNX := by
  refine ⟨by decide, fun D hD hp => Or.inr ?_⟩
  obtain rfl : D = {exX, exY} := by revert D; decide
  have := UnitRes.res (Γ := ({{exX, exY}, {exY}} : CNF 2) ∪
      (({exNX} : Clause 2) ∪ ({exX, exY} : Clause 2).erase exNX.neg).image fun l => {l.neg})
    (C := {exNY}) exY (.ax (by decide)) (.ax (by decide)) (by decide)
  rwa [show ({exNY} : Clause 2).erase exY.neg = ∅ by decide] at this

/-- `x̄` is not blocked with respect to `{x ∨ y, y}`. -/
theorem rat_example_not_blocked :
    ¬ ∃ p, Blocked ({{exX, exY}, {exY}} : CNF 2) {exNX} p := by
  unfold Blocked Taut; decide

/-- `x̄` is not RAT with respect to `{x ∨ y}`. -/
theorem not_rat_example : ¬ ∃ p, RATon ({{exX, exY}} : CNF 2) {exNX} p := by
  rintro ⟨p, hp, h⟩
  obtain rfl : p = exNX := by simpa using hp
  rcases h {exX, exY} (by decide) (by decide) with h | h
  · revert h; unfold Taut; decide
  · have := RUP.sound h (v := fun i => i = 0) (by unfold Satisfies; decide)
    revert this
    unfold Satisfies
    decide

/-! ### Certificates

To show that a clause is *not* redundant by some rule, one has to show that a unit propagation
does *not* succeed. `UPStuck Γ U` is a finite certificate for this: `U` is a set of literals
such that, after the literals whose complement is in `U` are removed, every clause of `Γ` keeps
a literal, and every clause reduced to one literal has that literal in `U` (`U` is closed under
unit propagation). Then `Γ ⊬₁ ⊥` (`not_up_of_stuck`). The set `unitFix` computes the literals
set by unit propagation, so that `decide` can check the certificate. -/

/-- The complement of the complement of a literal is the literal. -/
theorem Lit.neg_neg (l : Lit n) : l.neg.neg = l := by
  obtain ⟨x, b⟩ := l
  simp [Lit.neg]

/-- The literals of `D` that are not falsified by the literals of `U`. -/
def reduce (U : Finset (Lit n)) (D : Clause n) : Clause n := D.filter fun l => l.neg ∉ U

/-- `U` is closed under unit propagation on `Γ` and no clause of `Γ` is falsified by `U`. -/
def UPStuck (Γ : CNF n) (U : Finset (Lit n)) : Prop :=
  ∀ D ∈ Γ, (reduce U D).Nonempty ∧ ((reduce U D).card = 1 → reduce U D ⊆ U)

instance (Γ : CNF n) (U : Finset (Lit n)) : Decidable (UPStuck Γ U) :=
  inferInstanceAs (Decidable (∀ D ∈ Γ, _ ∧ _))

/-- If `UPStuck Γ U`, then unit propagation does not refute `Γ`: every clause derived by unit
resolution contains the reduct of a clause of `Γ`, and these reducts are not empty. -/
theorem not_up_of_stuck {Γ : CNF n} {U : Finset (Lit n)} (h : UPStuck Γ U) : ¬ UP Γ := by
  have key : ∀ C, UnitRes Γ C → ∃ D ∈ Γ, reduce U D ⊆ C := by
    intro C hC
    induction hC with
    | ax hC => exact ⟨_, hC, filter_subset _ _⟩
    | res p _ _ hp ih1 ih2 =>
      obtain ⟨D₁, hD₁, h₁⟩ := ih1
      obtain ⟨D₂, hD₂, h₂⟩ := ih2
      have hpU : p ∈ U := by
        obtain ⟨hne, hunit⟩ := h D₁ hD₁
        have he : reduce U D₁ = {p} := (subset_singleton_iff.mp h₁).resolve_left hne.ne_empty
        exact hunit (by rw [he]; rfl) (he ▸ mem_singleton_self p)
      refine ⟨D₂, hD₂, fun l hl => ?_⟩
      have hl' := (mem_filter.mp (show l ∈ reduce U D₂ from hl)).2
      refine mem_erase.mpr ⟨?_, h₂ hl⟩
      rintro rfl
      exact hl' (by rwa [Lit.neg_neg])
  intro hup
  obtain ⟨D, hD, hsub⟩ := key ∅ hup
  exact (h D hD).1.ne_empty (subset_empty.mp hsub)

/-- One round of unit propagation: add the literal of every clause reduced to one literal. -/
def unitStep (Γ : CNF n) (U : Finset (Lit n)) : Finset (Lit n) :=
  U ∪ Γ.biUnion fun D => if (reduce U D).card = 1 then reduce U D else ∅

/-- `k` rounds of unit propagation from no literal. -/
def unitFix (Γ : CNF n) : ℕ → Finset (Lit n)
  | 0 => ∅
  | k + 1 => unitStep Γ (unitFix Γ k)

/-- A checkable reason why `Γ ⊬₁ E`: the literals found by unit propagation on `Γ ∧ Ē` form a
certificate `UPStuck`. -/
def NotRUP (Γ : CNF n) (E : Clause n) : Prop :=
  UPStuck (Γ ∪ E.image fun l => {l.neg}) (unitFix (Γ ∪ E.image fun l => {l.neg}) (2 * n + 1))

instance (Γ : CNF n) (E : Clause n) : Decidable (NotRUP Γ E) :=
  inferInstanceAs (Decidable (UPStuck _ _))

theorem not_rup_of {Γ : CNF n} {E : Clause n} (h : NotRUP Γ E) : ¬ RUP Γ E :=
  not_up_of_stuck h

/-- A clause of `Γ` follows from `Γ` by unit propagation. -/
theorem rup_of_mem {Γ : CNF n} {E : Clause n} (hE : E ∈ Γ) : RUP Γ E := by
  have key : ∀ D ⊆ E, UnitRes (Γ ∪ E.image fun l => {l.neg}) D →
      UnitRes (Γ ∪ E.image fun l => {l.neg}) ∅ := by
    intro D
    induction D using Finset.strongInduction with
    | H D ih =>
      intro hD hR
      rcases D.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
      · exact hR
      · have hu : UnitRes (Γ ∪ E.image fun l => {l.neg}) {l.neg} :=
          .ax (mem_union_right _ (mem_image.mpr ⟨l, hD hl, rfl⟩))
        have := UnitRes.res l.neg hu hR (by rwa [Lit.neg_neg])
        rw [Lit.neg_neg] at this
        exact ih _ (erase_ssubset hl) ((erase_subset _ _).trans hD) this
  exact key E subset_rfl (.ax (mem_union_left _ hE))

instance (τ : Subst n) (C : Clause n) : Decidable (SubstSat τ C) :=
  inferInstanceAs (Decidable ((∃ l ∈ C, substLit τ l = .inl true) ∨
    ∃ x, (x, true) ∈ substClause τ C ∧ (x, false) ∈ substClause τ C))

/-- `Γ|τ`, computed with a decidable filter (equal to `restrict τ Γ`). -/
def restrictD (τ : Subst n) (Γ : CNF n) : CNF n :=
  (Γ.filter fun C => ¬ SubstSat τ C).image (substClause τ)

theorem restrict_eq (τ : Subst n) (Γ : CNF n) : restrict τ Γ = restrictD τ Γ := by
  unfold restrict restrictD
  ext E
  simp only [mem_image, mem_filter]

/-- A checkable reason why `τ` is not a witness for `C`: `τ ⊭ C`, or some clause of `Γ|τ` does
not follow from `Γ|α` by unit propagation. -/
def WitnessFails (Γ : CNF n) (C : Clause n) (τ : Subst n) : Prop :=
  ¬ SubstSat τ C ∨ ∃ E ∈ restrictD τ Γ, NotRUP (restrictD (falsifier C) Γ) E

instance (Γ : CNF n) (C : Clause n) (τ : Subst n) : Decidable (WitnessFails Γ C τ) :=
  inferInstanceAs (Decidable (_ ∨ ∃ E ∈ _, _))

theorem not_witness_of {Γ : CNF n} {C : Clause n} {τ : Subst n} (h : WitnessFails Γ C τ) :
    ¬ Witness Γ C τ := by
  rintro ⟨hs, hw⟩
  rcases h with h | ⟨E, hE, hE'⟩
  · exact h hs
  · rw [← restrict_eq] at hE
    exact not_rup_of (restrict_eq _ _ ▸ hE') (hw E hE)

/-- If `Γ|τ ⊆ Γ|α` and `τ ⊨ C`, then `τ` is a witness for `C`. -/
theorem witness_of_subset {Γ : CNF n} {C : Clause n} {τ : Subst n} (hs : SubstSat τ C)
    (h : restrictD τ Γ ⊆ restrictD (falsifier C) Γ) : Witness Γ C τ :=
  ⟨hs, fun E hE => rup_of_mem (by rw [restrict_eq] at hE ⊢; exact h hE)⟩

/-- The partial assignment that sets `x` to `c` when `o x = some c` and leaves `x` alone when
`o x = none`. -/
def ofOption (o : Fin n → Option Bool) : Subst n := fun x =>
  match o x with
  | some c => .inl c
  | none => .inr (x, true)

/-- Every partial assignment is of the form `ofOption o`. -/
theorem exists_ofOption {τ : Subst n} (h : IsAssignment τ) : ∃ o, τ = ofOption o := by
  refine ⟨fun x => match τ x with | .inl c => some c | .inr _ => none, funext fun x => ?_⟩
  rcases h x with ⟨c, hc⟩ | hc <;> simp [ofOption, hc]

/-! ### A clause that is SPR but not RAT

With respect to `Γ = {x̄ ∨ y, x ∨ ȳ}` (that is, `x ↔ y`), the clause `x ∨ y` is SPR with the
witness `x := 1, y := 1`, which satisfies both clauses of `Γ`. It is not RAT: on `x`, the
resolvent with `x̄ ∨ y` is `x ∨ y` itself, which does not follow from `Γ` by unit propagation
(the assignment `x = y = 0` satisfies `Γ`); on `y` symmetrically. In particular it is not
blocked. -/

/-- `x ↔ y`. -/
abbrev sprGamma : CNF 2 := {{exNX, exY}, {exX, exNY}}

/-- `x ∨ y` is SPR with respect to `x ↔ y`. -/
theorem spr_example : Redundant .SPR sprGamma {exX, exY} :=
  ⟨ofOption ![some true, some true], by unfold IsAssignment ofOption; decide,
    by unfold dom ofOption; decide,
    witness_of_subset (by unfold ofOption; decide) (by unfold ofOption; decide)⟩

/-- `x ∨ y` is not RAT (on any of its literals) with respect to `x ↔ y`. -/
theorem spr_example_not_rat : ¬ ∃ p, RATon sprGamma {exX, exY} p := by
  rintro ⟨p, hp, h⟩
  have key : ∀ p ∈ ({exX, exY} : Clause 2), ∃ D ∈ sprGamma, p.neg ∈ D ∧
      ¬ Taut (({exX, exY} : Clause 2).erase p ∪ D.erase p.neg) ∧
      NotRUP sprGamma ({exX, exY} ∪ D.erase p.neg) := by
    unfold Taut; decide
  obtain ⟨D, hD, hpD, hT, hR⟩ := key p hp
  exact (h D hD hpD).elim hT (not_rup_of hR)

/-! ### A clause that is PR but not SPR

With respect to `Γ = {x̄ ∨ y}` the unit clause `x` is PR with the witness `x := 1, y := 1`. The
only SPR witness candidate is `x := 1` (a partial assignment with domain `{x}` satisfying `x`),
and it fails: `Γ|(x := 1) = {y}` does not follow from `Γ|(x := 0) = ∅`. -/

/-- `x → y`. -/
abbrev prGamma : CNF 2 := {{exNX, exY}}

/-- `x` is PR with respect to `x → y`. -/
theorem pr_example : Redundant .PR prGamma {exX} :=
  ⟨ofOption ![some true, some true], fun x => by unfold ofOption; fin_cases x <;> simp,
    witness_of_subset (by unfold ofOption; decide) (by unfold ofOption; decide)⟩

/-- `x` is not SPR with respect to `x → y`: no partial assignment with domain `{x}` is a
witness. -/
theorem pr_example_not_spr : ¬ Redundant .SPR prGamma {exX} := by
  rintro ⟨τ, hτ, hdom, hw⟩
  obtain ⟨o, rfl⟩ := exists_ofOption hτ
  have key : ∀ a b : Option Bool, dom (ofOption ![a, b]) = ({exX} : Clause 2).image Prod.fst →
      WitnessFails prGamma {exX} (ofOption ![a, b]) := by
    unfold dom ofOption; decide
  have ho : ![o 0, o 1] = o := by funext i; fin_cases i <;> rfl
  exact not_witness_of (ho ▸ key (o 0) (o 1) (ho ▸ hdom)) hw

/-! ### A clause that is SR but not PR

A single clause `C` with `Γ ∧ C` satisfiable is always PR: a total assignment satisfying
`Γ ∧ C` is a witness, since it satisfies every clause of `Γ`. So an example of a clause that is
SR but not PR needs `Γ ∧ C` unsatisfiable, and the failure of PR must come from unit
propagation being weaker than implication. The smallest example found by a computer search has
five variables `x₀ … x₄` and twelve clauses of width three or four. Write `a = x₀`:

* `a ∨ x̄₄ ∨ ℓ₁ ∨ ℓ₂` for the four choices of literals `ℓ₁` on `x₁`, `ℓ₂` on `x₂`, and
  `a ∨ x₄ ∨ ℓ₂` for both literals `ℓ₂` on `x₂`;
* `ā ∨ x₄ ∨ ℓ₁ ∨ ℓ₃` for the four choices on `x₁, x₃`, and `ā ∨ x̄₄ ∨ ℓ₃` for both
  literals `ℓ₃` on `x₃`.

Both `Γ ∧ a` and `Γ ∧ ā` are unsatisfiable, but no clause is a unit, so unit propagation
derives nothing. The substitution `τ : a ↦ 1, x₁ ↦ x̄₁, x₂ ↦ x₃, x₃ ↦ x̄₂, x₄ ↦ x̄₄` maps
`Γ|(a := 0)` onto `Γ|τ`, so `a` is SR with witness `τ`. Every partial assignment `σ` with `σ(a) =
1` leaves in
`Γ|σ` a clause that unit propagation does not derive from `Γ|(a := 0)` (checked by `decide` over
all `3⁵` partial assignments). The clause `a` itself is not RUP. -/

/-- The twelve clauses described above, on the variables `x₀ … x₄`. -/
def srGamma : CNF 5 :=
  {{(0, true), (1, false), (2, false), (4, false)}, {(0, true), (1, false), (2, true), (4, false)},
   {(0, true), (1, true), (2, false), (4, false)}, {(0, true), (1, true), (2, true), (4, false)},
   {(0, true), (2, false), (4, true)}, {(0, true), (2, true), (4, true)},
   {(0, false), (1, false), (3, false), (4, true)}, {(0, false), (1, false), (3, true), (4, true)},
   {(0, false), (1, true), (3, false), (4, true)}, {(0, false), (1, true), (3, true), (4, true)},
   {(0, false), (3, false), (4, false)}, {(0, false), (3, true), (4, false)}}

/-- The substitution `x₀ ↦ 1, x₁ ↦ x̄₁, x₂ ↦ x₃, x₃ ↦ x̄₂, x₄ ↦ x̄₄`. -/
def srTau : Subst 5 := ![.inl true, .inr (1, false), .inr (3, true), .inr (2, false),
  .inr (4, false)]

/-- The unit clause `x₀` is SR with respect to `srGamma`, with witness `srTau`. -/
theorem sr_example : Redundant .SR srGamma {(0, true)} :=
  ⟨srTau, witness_of_subset (by unfold srTau; decide) (by unfold srTau; decide +kernel)⟩

/-- No partial assignment is a witness for `x₀` with respect to `srGamma` (all `3⁵` of them are
checked). -/
theorem sr_example_witnessFails : ∀ a b c d e : Option Bool,
    WitnessFails srGamma {(0, true)} (ofOption ![a, b, c, d, e]) := by
  unfold ofOption; decide +kernel

/-- The unit clause `x₀` is not PR with respect to `srGamma`. -/
theorem sr_example_not_pr : ¬ Redundant .PR srGamma {(0, true)} := by
  rintro ⟨τ, hτ, hw⟩
  obtain ⟨o, rfl⟩ := exists_ofOption hτ
  have key := sr_example_witnessFails
  have ho : ![o 0, o 1, o 2, o 3, o 4] = o := by funext i; fin_cases i <;> rfl
  have h := key (o 0) (o 1) (o 2) (o 3) (o 4)
  rw [ho] at h
  exact not_witness_of h hw

/-- The unit clause `x₀` does not follow from `srGamma` by unit propagation. -/
theorem sr_example_not_rup : ¬ RUP srGamma {(0, true)} :=
  not_rup_of (by decide +kernel)

/-! ### A refutation with deletion -/

/-- The literal `z` on one variable. -/
abbrev exZ : Lit 1 := (0, true)
/-- The literal `z̄` on one variable. -/
abbrev exNZ : Lit 1 := (0, false)

/-- The empty clause follows from `{z, z̄}` by unit propagation. -/
theorem rup_empty_example : RUP ({{exZ}, {exNZ}} : CNF 1) ∅ := by
  have h := UnitRes.res (Γ := ({{exZ}, {exNZ}} : CNF 1) ∪ (∅ : Clause 1).image fun l => {l.neg})
    (C := {exNZ}) exZ (.ax (by decide)) (.ax (by decide)) (by decide)
  rwa [show ({exNZ} : Clause 1).erase (Lit.neg exZ) = ∅ by decide] at h

/-- A DRAT⁻ refutation of `{z, z̄}` on one variable: add the empty clause, which follows by unit
propagation, then delete the clause `z`. -/
theorem drat_example : DRefutes .RAT ({{exZ}, {exNZ}} : CNF 1) [.add ∅, .del {exZ}] := by
  unfold DRefutes DRefutesFrom DRefutesFrom DRefutesFrom
  exact ⟨by unfold Taut; decide, by simp, Or.inl rup_empty_example, by decide, by decide⟩

end Redundancy
