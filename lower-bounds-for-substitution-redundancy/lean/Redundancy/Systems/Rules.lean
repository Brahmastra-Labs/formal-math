import Redundancy.OtherSystems.BCLower
import Redundancy.Systems.RulesDefs
import Redundancy.Clausal.Deletion
import Redundancy.Clausal.UnitPropagation
import Redundancy.WalkSeparation.SubstitutionSteps

/-!
# Buss and Thapen's systems as checked runs

Every step of Buss and Thapen's systems is a checked step on faces with a witness of the
corresponding kind, and conversely checked runs with suitable witnesses are refutations in their
systems (`redundant_mono` and the translations). Used throughout.
-/

namespace Redundancy.Systems

open Clausal Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.DeletionLemmas Redundancy.Cnf

variable {n : ℕ}

/-! ### Unit propagation is Buss and Thapen's -/

/-! ### Faces and clauses -/

/-- **The CNF of a family of faces**: the clause of each face. -/
def cnfOf (G : Finset (Pattern n)) : CNF n := G.image clauseOf

theorem pats_cnfOf (G : Finset (Pattern n)) : pats (cnfOf G) = G := del_pats_image G

theorem not_tautology_cnfOf (G : Finset (Pattern n)) : ∀ D ∈ cnfOf G, ¬ Taut D := by
  intro D hD
  obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hD
  exact not_tautology_clauseOf P

theorem cnfOf_insert (A : Pattern n) (G : Finset (Pattern n)) :
    cnfOf (insert A G) = insert (clauseOf A) (cnfOf G) := Finset.image_insert _ _ _

theorem cnfOf_erase (G : Finset (Pattern n)) (P : Pattern n) :
    cnfOf (G.erase P) = (cnfOf G).erase (clauseOf P) := Finset.image_erase clauseOf_injective _ _

theorem cnfOf_union_toFinset (base : Finset (Pattern n)) (L : List (Pattern n)) :
    cnfOf (base ∪ L.toFinset) = cnfOf base ∪ (L.map clauseOf).toFinset := by
  ext C
  simp only [cnfOf, Finset.mem_image, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨P, hP | hP, rfl⟩
    · exact Or.inl ⟨P, hP, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩
  · rintro (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact ⟨P, Or.inl hP, rfl⟩
    · exact ⟨P, Or.inr hP, rfl⟩

theorem empty_mem_cnfOf {G : Finset (Pattern n)} (h : Pattern.empty n ∈ G) :
    (∅ : Clause n) ∈ cnfOf G := by
  have := Finset.mem_image_of_mem clauseOf h
  rwa [clauseOf_empty] at this

theorem cvars_clauseOf (A : Pattern n) : (clauseOf A).image Prod.fst = A.fixed.image Prod.fst := by
  unfold clauseOf negate
  rw [Finset.image_image]
  rfl

theorem ofPattern_empty : LitSubst.ofPattern (Pattern.empty n) = LitSubst.id n := by
  funext i
  simp [LitSubst.ofPattern, LitSubst.id, Pattern.empty]

/-! ### The witness classes -/

/-- **Buss and Thapen's SPR witnesses, on faces**: a partial assignment `ω` on variables of the
line. Followed
by `α = C̄` it is a partial assignment with domain exactly `dom α` (Buss and Thapen, Definition
1.11), and
every partial assignment with domain `dom α` is of this kind. The identity (`ω` empty, for RUP
lines) is included. -/
def BTSPRWitness (A : Pattern n) (σ : LitSubst n) : Prop :=
  ∃ ω : Pattern n, ω.fixed.image Prod.fst ⊆ A.fixed.image Prod.fst ∧ σ = LitSubst.ofPattern ω

def wcls : Rule → Pattern n → LitSubst n → Prop
  | .BC => OneLitOrId
  | .RAT => OneLitOrId
  | .SPR => BTSPRWitness
  | .PR => fun _ σ => PRWidthAtMost n σ
  | .SR => fun _ _ => True

/-! ### Buss and Thapen's steps are checked steps -/

/-- **RUP is the checked rule with the identity witness.** -/
theorem srCheck_id_of_rup {Γ : CNF n} {A : Pattern n} (h : RUP Γ (clauseOf A)) :
    SRCheck (pats Γ) A (LitSubst.id n) := by
  rw [← ofPattern_empty]
  exact rup_check h

/-- **RAT with respect to `p = (x, b)` is the checked rule with the witness `x := b`**
(Buss and Thapen, Definition 1.7, read clause by clause). -/
theorem srCheck_constAt_of_ratAt {Γ : CNF n} {A : Pattern n} {p : Lit n}
    (h : RATon Γ (clauseOf A) p) : SRCheck (pats Γ) A (constAt p.1 p.2) := by
  classical
  obtain ⟨hp, hrat⟩ := h
  obtain ⟨x, b⟩ := p
  have hxA : (x, !b) ∈ A.fixed := by simpa [Lit.neg] using mem_clauseOf.mp hp
  have kills : ∀ {s : Finset (Fin n × Bool)}, (x, !b) ∈ s → (constAt x b).Kills s :=
    fun h => ⟨(x, !b), h, by simp [constAt]⟩
  intro P hP
  rcases Finset.mem_insert.mp hP with rfl | hP
  · exact Or.inl (kills hxA)
  by_cases hk : (x, !b) ∈ P.fixed
  · exact Or.inl (kills hk)
  right
  rw [pull_constAt_eq_filter]
  by_cases hxb : (x, b) ∈ P.fixed
  · have hD : Lit.neg (x, b) ∈ clauseOf P :=
      mem_clauseOf.mpr (by simpa [Lit.neg] using hxb)
    have hmem : ∀ m ∈ clauseOf A ∪ (clauseOf P).erase (Lit.neg (x, b)),
        Lit.neg m ∈ A.fixed ∪ P.fixed.filter fun ib => ib.1 ≠ x := by
      intro m hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact Finset.mem_union_left _ (mem_clauseOf.mp hm)
      · obtain ⟨hne, hmP⟩ := Finset.mem_erase.mp hm
        have hmP' : Lit.neg m ∈ P.fixed := mem_clauseOf.mp hmP
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmP', ?_⟩)
        intro hx
        obtain ⟨y, e⟩ := m
        simp only [Lit.neg] at hx hmP' hne
        subst hx
        cases e <;> cases b <;> simp_all
    rcases hrat _ (mem_pats.mp hP) hD with ⟨y, h1, h2⟩ | hr
    · have hsub : (clauseOf A).erase (x, b) ∪ (clauseOf P).erase (Lit.neg (x, b)) ⊆
          clauseOf A ∪ (clauseOf P).erase (Lit.neg (x, b)) :=
        Finset.union_subset_union (Finset.erase_subset _ _) le_rfl
      exact .clash y (hmem _ (hsub h2)) (hmem _ (hsub h1))
    · exact (rup_bridge hr).superset fun l hl => by
        have := hmem _ (mem_negate.mp hl)
        rwa [neg_neg] at this
  · have e : (P.fixed.filter fun ib => ib.1 ≠ x) = P.fixed := by
      refine Finset.filter_true_of_mem fun ib hib hx => ?_
      obtain ⟨i, c⟩ := ib
      simp only at hx
      subst hx
      cases c <;> cases b <;> simp_all
    rw [e]
    exact .conflict hP Finset.subset_union_right

/-- The face of a partial assignment has its domain. -/
theorem asgPat_vars {τ : Subst n} (h : IsAssignment τ) :
    (asgPat τ).fixed.image Prod.fst = dom τ := by
  ext x
  simp only [Finset.mem_image, dom, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, rfl⟩ he
    rw [mem_asgPat.mp hl] at he
    cases he
  · intro hne
    rcases h x with ⟨c, hc⟩ | hx
    · exact ⟨(x, c), mem_asgPat.mpr hc, rfl⟩
    · exact absurd hx hne

/-- **Every step of Buss and Thapen's system `R` is a checked step with a witness in `wcls R`.** -/
theorem inference_wcls {R : Rule} {Γ : CNF n} {A : Pattern n} (h : Step R Γ (clauseOf A)) :
    ∃ σ, wcls R A σ ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | h
  · refine ⟨LitSubst.id n, ?_, srCheck_id_of_rup h⟩
    cases R
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact ⟨Pattern.empty n, by simp [Pattern.empty], ofPattern_empty.symm⟩
    · exact ⟨Pattern.empty n, by simp [Pattern.width, Pattern.empty], ofPattern_empty.symm⟩
    · trivial
  · cases R with
    | BC =>
      obtain ⟨p, hp, hb⟩ := h
      exact ⟨_, Or.inr ⟨p.1, p.2, rfl⟩,
        srCheck_constAt_of_ratAt ⟨hp, fun D hD hpD => Or.inl (hb D hD hpD)⟩⟩
    | RAT =>
      obtain ⟨p, hp⟩ := h
      exact ⟨_, Or.inr ⟨p.1, p.2, rfl⟩, srCheck_constAt_of_ratAt hp⟩
    | SPR =>
      obtain ⟨τ, ha, hd, hsr⟩ := h
      exact ⟨toLit τ, ⟨asgPat τ, le_of_eq ((asgPat_vars ha).trans (hd.trans (cvars_clauseOf A))),
        toLit_eq_ofPattern ha⟩, sr_bridge (srLiteral_sr hsr)⟩
    | PR =>
      obtain ⟨τ, ha, hsr⟩ := h
      exact ⟨toLit τ, ⟨asgPat τ, (asgPat τ).width_le, toLit_eq_ofPattern ha⟩,
        sr_bridge (srLiteral_sr hsr)⟩
    | SR =>
      obtain ⟨τ, hsr⟩ := h
      exact ⟨toLit τ, trivial, sr_bridge (srLiteral_sr hsr)⟩

theorem lineChecked_of_derivationOf {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, S A σ ∧ SRCheck (pats Γ) A σ)
    {F : CNF n} {L : List (Clause n)} (h : DerivationOf I F L) :
    LineCheckedBy S (pats F) (patList L) := by
  induction h with
  | nil => exact .nil
  | @step C L _ ht _ hinf ih =>
    rw [patList_cons L ht]
    have hinf' : I (F ∪ L.toFinset) (clauseOf (patOf C ht)) := by rwa [clauseOf_patOf]
    obtain ⟨σ, h1, h2⟩ := hI _ _ hinf'
    rw [pats_union_toFinset] at h2
    exact .subst σ h1 ih h2

/-- **Transfer of a size lower bound.** If every checked refutation `L'` of the family `G` with
witnesses in `S` has `B ≤ c · |L'|`, then every refutation `L` of the CNF of `G` by steps of
kind `I` has `B ≤ c · |L|`. The cube may have more variables than the formula: the hypothesis
that the lines of `L` use only variables of the formula is not needed. -/
theorem lowerBound_transferOf {I : CNF n → Clause n → Prop} {S : Pattern n → LitSubst n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, S A σ ∧ SRCheck (pats Γ) A σ)
    {G : Finset (Pattern n)} {B c : ℕ}
    (h : ∀ L' : List (Pattern n), LineCheckedBy S G L' → RedundancyRefutes G L' →
      B ≤ c * L'.length)
    (L : List (Clause n)) (hL : RefutationOf I (cnfOf G) L) : B ≤ c * L.length := by
  have hd := lineChecked_of_derivationOf hI hL.1
  rw [pats_cnfOf] at hd
  have href : RedundancyRefutes G (patList L) := by
    unfold RedundancyRefutes
    have := hL.2
    rw [← clauseOf_empty, ← mem_pats, pats_union_toFinset, pats_cnfOf] at this
    exact this
  exact (h _ hd href).trans (Nat.mul_le_mul_left c (length_patList_le L))

/-- **A size lower bound for `LineCheckedBy (wcls R)` is a size lower bound for Buss and Thapen's
`R⁻`.** -/
theorem lowerBound_transfer (R : Rule) {G : Finset (Pattern n)} {B c : ℕ}
    (h : ∀ L' : List (Pattern n), LineCheckedBy (wcls R) G L' → RedundancyRefutes G L' →
      B ≤ c * L'.length)
    (L : List (Clause n)) (hL : Refutation R (cnfOf G) L) : B ≤ c * L.length :=
  lowerBound_transferOf (fun _ _ => inference_wcls) h L hL

/-- A lower bound for all substitutions as witnesses is a lower bound for every `wcls R`. -/
theorem lowerBound_transfer_all (R : Rule) {G : Finset (Pattern n)} {B c : ℕ}
    (h : ∀ L' : List (Pattern n), LineCheckedBy (fun _ _ => True) G L' →
      RedundancyRefutes G L' → B ≤ c * L'.length)
    (L : List (Clause n)) (hL : Refutation R (cnfOf G) L) : B ≤ c * L.length :=
  lowerBound_transfer R (fun L' hL' => h L' (hL'.mono_witness fun _ _ _ => trivial)) L hL

/-! ### The rules of Buss and Thapen in increasing order of strength -/

theorem dom_ratWit {C : Clause n} {p : Lit n} (hp : p ∈ C) : dom (ratWit C p) = cvars C :=
    by
  have hw := (witness_ratWit hp).2
  ext x
  simp only [dom, cvars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hne
    rcases (witness_ratWit hp).1 x with hc | hx
    · obtain ⟨b, hb⟩ := (hw x).mp hc
      exact ⟨(x, b), hb, rfl⟩
    · exact absurd hx hne
  · rintro ⟨⟨y, b⟩, hb, rfl⟩ he
    obtain ⟨c, hc⟩ := (hw y).mpr ⟨b, hb⟩
    rw [hc] at he
    cases he

/-- **`BC ← RAT ← SPR ← PR ← SR`**, on clauses that are not tautologies (Buss and Thapen, Section
1.2;
RAT to SPR is Theorem 1.10). -/
def _root_.Redundancy.Rule.rank : Rule → ℕ
  | .BC => 0
  | .RAT => 1
  | .SPR => 2
  | .PR => 3
  | .SR => 4

theorem redundant_mono {R R' : Rule} (hR : R.rank ≤ R'.rank) {Γ : CNF n} {C : Clause n}
    (hΓ : ∀ D ∈ Γ, ¬ Taut D) (hC : ¬ Taut C) (h : Redundant R Γ C) :
    Redundant R' Γ C := by
  -- everything follows from: BC gives RAT, RAT gives SPR, SPR gives PR, PR gives SR
  have hrat : ∀ {R₀ : Rule}, R₀.rank ≤ 1 → Redundant R₀ Γ C → Redundant .RAT Γ C := by
    intro R₀ h0 h
    cases R₀ with
    | BC =>
      obtain ⟨p, hp, hb⟩ := h
      exact ⟨p, hp, fun D hD hpD => Or.inl (hb D hD hpD)⟩
    | RAT => exact h
    | SPR => simp [Rule.rank] at h0
    | PR => simp [Rule.rank] at h0
    | SR => simp [Rule.rank] at h0
  have hspr : ∀ {R₀ : Rule}, R₀.rank ≤ 2 → Redundant R₀ Γ C → Redundant .SPR Γ C := by
    intro R₀ h0 h
    by_cases h1 : R₀.rank ≤ 1
    · obtain ⟨p, hp, hr⟩ := hrat h1 h
      exact ⟨ratWit C p, (witness_ratWit hp).1, dom_ratWit hp, srLiteral_ratWit hΓ hC hp hr⟩
    · cases R₀ with
      | BC => simp [Rule.rank] at h1
      | RAT => simp [Rule.rank] at h1
      | SPR => exact h
      | PR => simp [Rule.rank] at h0
      | SR => simp [Rule.rank] at h0
  have hpr : ∀ {R₀ : Rule}, R₀.rank ≤ 3 → Redundant R₀ Γ C → Redundant .PR Γ C := by
    intro R₀ h0 h
    by_cases h1 : R₀.rank ≤ 2
    · obtain ⟨τ, ha, -, hs⟩ := hspr h1 h
      exact ⟨τ, ha, hs⟩
    · cases R₀ with
      | BC => simp [Rule.rank] at h1
      | RAT => simp [Rule.rank] at h1
      | SPR => simp [Rule.rank] at h1
      | PR => exact h
      | SR => simp [Rule.rank] at h0
  have hsr : ∀ {R₀ : Rule}, Redundant R₀ Γ C → Redundant .SR Γ C := by
    intro R₀ h
    by_cases h1 : R₀.rank ≤ 3
    · obtain ⟨τ, -, hs⟩ := hpr h1 h
      exact ⟨τ, hs⟩
    · cases R₀ with
      | BC => simp [Rule.rank] at h1
      | RAT => simp [Rule.rank] at h1
      | SPR => simp [Rule.rank] at h1
      | PR => simp [Rule.rank] at h1
      | SR => exact h
  cases R' with
  | BC =>
    cases R with
    | BC => exact h
    | RAT => simp [Rule.rank] at hR
    | SPR => simp [Rule.rank] at hR
    | PR => simp [Rule.rank] at hR
    | SR => simp [Rule.rank] at hR
  | RAT => exact hrat hR h
  | SPR => exact hspr hR h
  | PR => exact hpr hR h
  | SR => exact hsr h

theorem inference_mono {R R' : Rule} (hR : R.rank ≤ R'.rank) {Γ : CNF n} {C : Clause n}
    (hΓ : ∀ D ∈ Γ, ¬ Taut D) (hC : ¬ Taut C) (h : Step R Γ C) :
    Step R' Γ C :=
  h.imp_right (redundant_mono hR hΓ hC)

/-- A refutation with deletion in a weaker system is one in a stronger system: DBC⁻ ⊆ DRAT⁻ ⊆
DSPR⁻ ⊆ DPR⁻ ⊆ DSR⁻, step for step. -/
theorem dRefutationOf_mono {I I' : CNF n → Clause n → Prop}
    (hI : ∀ (Γ : CNF n) (C : Clause n), (∀ D ∈ Γ, ¬ Taut D) → ¬ Taut C → I Γ C →
      I' Γ C) {F : CNF n} {E : List (DStep n)} :
    ∀ {Γ : CNF n}, (∀ D ∈ Γ, ¬ Taut D) → DRefutationOf I F Γ E → DRefutationOf I' F Γ E := by
  induction E with
  | nil => exact fun _ h => h
  | cons s E ih =>
    intro Γ hΓ h
    cases s with
    | add C =>
      obtain ⟨hC, hocc, hinf, hrest⟩ := h
      refine ⟨hC, hocc, hI Γ C hΓ hC hinf, ih (fun D hD => ?_) hrest⟩
      rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hC
      · exact hΓ D hD
    | del C =>
      obtain ⟨hC, hrest⟩ := h
      exact ⟨hC, ih (fun D hD => hΓ D (Finset.mem_of_mem_erase hD)) hrest⟩

theorem dRefutation_mono {R R' : Rule} (hR : R.rank ≤ R'.rank) {F : CNF n}
    (hF : ∀ D ∈ F, ¬ Taut D) {E : List (DStep n)} (h : DRefutation R F E) :
    DRefutation R' F E :=
  dRefutationOf_mono (fun _ _ hΓ hC => inference_mono hR hΓ hC) hF h

/-- A derivation without deletion in a weaker system is one in a stronger system. -/
theorem derivation_mono {R R' : Rule} (hR : R.rank ≤ R'.rank) {F : CNF n}
    (hF : ∀ D ∈ F, ¬ Taut D) {L : List (Clause n)} (h : Derivation R F L) :
    Derivation R' F L ∧ ∀ D ∈ F ∪ L.toFinset, ¬ Taut D := by
  induction h with
  | nil => exact ⟨.nil, by simpa using hF⟩
  | @step C L _ ht hocc hinf ih =>
    refine ⟨.step ih.1 ht hocc (inference_mono hR ih.2 ht hinf), fun D hD => ?_⟩
    rw [List.toFinset_cons, Finset.union_insert] at hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact ht
    · exact ih.2 D hD

theorem refutation_mono {R R' : Rule} (hR : R.rank ≤ R'.rank) {F : CNF n}
    (hF : ∀ D ∈ F, ¬ Taut D) {L : List (Clause n)} (h : Refutation R F L) :
    Refutation R' F L :=
  ⟨(derivation_mono hR hF h.1).1, h.2⟩

/-! ### Checked steps are Buss and Thapen's steps: the witness `α ∘ σ` -/

/-- **The witness `α ∘ σ`** for a checked line `A` with witness `σ`: first `σ`, then the
assignment `α = C̄` of the line. A variable that `σ` sends to a literal on a variable of the line
gets the value that `α` gives this literal. -/
def btWit (A : Pattern n) (σ : LitSubst n) : Subst n := fun i =>
  match σ i with
  | .inl c => .inl c
  | .inr p =>
    if (p.1, true) ∈ A.fixed then .inl (!p.2)
    else if (p.1, false) ∈ A.fixed then .inl p.2
    else .inr (p.1, !p.2)

theorem substLit_btWit_const {A : Pattern n} {σ : LitSubst n} {l : Lit n} {c : Bool}
    (h : σ l.1 = .inl c) : substLit (btWit A σ) l = .inl (c == l.2) := by
  simp [substLit, btWit, h]

theorem substLit_btWit_true {A : Pattern n} {σ : LitSubst n} {l : Lit n} {j : Fin n}
    {f : Bool}
    (h : σ l.1 = .inr (j, f)) (hA : (j, true) ∈ A.fixed) :
    substLit (btWit A σ) l = .inl ((!f) == l.2) := by
  simp [substLit, btWit, h, hA]

theorem substLit_btWit_false {A : Pattern n} {σ : LitSubst n} {l : Lit n} {j : Fin n}
    {f : Bool}
    (h : σ l.1 = .inr (j, f)) (hA : (j, false) ∈ A.fixed) :
    substLit (btWit A σ) l = .inl (f == l.2) := by
  have hA' : (j, true) ∉ A.fixed := fun ht => A.consistent j ⟨ht, hA⟩
  simp [substLit, btWit, h, hA, hA']

theorem substLit_btWit_free {A : Pattern n} {σ : LitSubst n} {l : Lit n} {j : Fin n}
    {f : Bool}
    (h : σ l.1 = .inr (j, f)) (h1 : (j, true) ∉ A.fixed) (h2 : (j, false) ∉ A.fixed) :
    substLit (btWit A σ) l = .inr (j, (!f) == l.2) := by
  simp [substLit, btWit, h, h1, h2]

/-- A literal left by `α ∘ σ` is on a variable outside the line. -/
theorem substLit_btWit_inr {A : Pattern n} {σ : LitSubst n} {l q : Lit n}
    (h : substLit (btWit A σ) l = .inr q) : (q.1, true) ∉ A.fixed ∧ (q.1, false) ∉ A.fixed := by
  cases hσ : σ l.1 with
  | inl c => rw [substLit_btWit_const hσ] at h; cases h
  | inr p =>
    obtain ⟨j, f⟩ := p
    by_cases h1 : (j, true) ∈ A.fixed
    · rw [substLit_btWit_true hσ h1] at h; cases h
    by_cases h2 : (j, false) ∈ A.fixed
    · rw [substLit_btWit_false hσ h2] at h; cases h
    rw [substLit_btWit_free hσ h1 h2] at h
    cases h
    exact ⟨h1, h2⟩

/-- **The proviso of Buss and Thapen's rule, on faces**: `α ∘ σ ⊨ C` by a true literal. Either `σ`
itself
makes a literal of the line true, or `σ` sends a literal of the line to a literal that `α` makes
true. -/
def SatWit (A : Pattern n) (σ : LitSubst n) : Prop :=
  σ.Kills A.fixed ∨ ∃ ib ∈ σ.pull A.fixed, (ib.1, !ib.2) ∈ A.fixed

theorem substSat_btWit {A : Pattern n} {σ : LitSubst n} (h : SatWit A σ) :
    SubstSat (btWit A σ) (clauseOf A) := by
  left
  rcases h with ⟨⟨i, b⟩, hib, hk⟩ | ⟨⟨j, d⟩, hjd, hA⟩
  · refine ⟨(i, !b), mem_clauseOf.mpr (by simpa [Lit.neg] using hib), ?_⟩
    rw [substLit_btWit_const (l := (i, !b)) (c := !b) hk]
    simp
  · obtain ⟨⟨i, b⟩, hib, hm⟩ := Finset.mem_biUnion.mp hjd
    refine ⟨(i, !b), mem_clauseOf.mpr (by simpa [Lit.neg] using hib), ?_⟩
    cases hσ : σ i with
    | inl c => rw [hσ] at hm; simp [LitSubst.litPull] at hm
    | inr p =>
      obtain ⟨j', f⟩ := p
      rw [hσ] at hm
      simp only [LitSubst.litPull, Finset.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hA' : (j, !(b ^^ f)) ∈ A.fixed := hA
      cases hbf : (b ^^ f) with
      | false =>
        rw [hbf] at hA'
        rw [substLit_btWit_true (l := (i, !b)) hσ hA']
        revert hbf
        cases b <;> cases f <;> simp
      | true =>
        rw [hbf] at hA'
        rw [substLit_btWit_false (l := (i, !b)) hσ hA']
        revert hbf
        cases b <;> cases f <;> simp

/-- **A checked step is an SR step of Buss and Thapen with the witness `α ∘ σ`**, as soon as `α ∘ σ
⊨ C`
(Buss and Thapen, Definition 1.13: `τ ⊨ C` and `Γ|α ⊢₁ Γ|τ`). This is Buss and Thapen's Lemma 1.21
for substitutions,
with Fact 1.3 to pass from `Γ ∧ α` to `Γ|α`. -/
theorem srLiteral_of_srCheck {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (h : SRCheck G A σ) (hsat : SubstSat (btWit A σ) (clauseOf A)) :
    Witness (cnfOf G) (clauseOf A) (btWit A σ) := by
  classical
  rw [witness_iff_propagate]
  refine ⟨hsat, fun D hD => ?_⟩
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hD
  by_cases hs : SubstSat (btWit A σ) (clauseOf P)
  · exact Or.inl hs
  right
  have hE : ¬ Taut (substClause (btWit A σ) (clauseOf P)) := fun ht => hs (Or.inr ht)
  have hfree : ∀ l ∈ substClause (btWit A σ) (clauseOf P),
      (l.1, true) ∉ A.fixed ∧ (l.1, false) ∉ A.fixed := by
    intro l hl
    obtain ⟨l₀, -, he⟩ := mem_substClause.mp hl
    exact substLit_btWit_inr he
  have hsub : σ.pull P.fixed ⊆
      A.fixed ∪ negate (substClause (btWit A σ) (clauseOf P)) := by
    intro jd hjd
    obtain ⟨⟨i, b⟩, hib, hm⟩ := Finset.mem_biUnion.mp hjd
    have hl : ((i, !b) : Lit n) ∈ clauseOf P :=
        mem_clauseOf.mpr (by simpa [Lit.neg] using hib)
    cases hσ : σ i with
    | inl c => rw [hσ] at hm; simp [LitSubst.litPull] at hm
    | inr p =>
      obtain ⟨j, f⟩ := p
      rw [hσ] at hm
      simp only [LitSubst.litPull, Finset.mem_singleton] at hm
      subst hm
      by_cases h1 : (j, true) ∈ A.fixed
      · have e := substLit_btWit_true (l := (i, !b)) hσ h1
        by_cases hbf : b = f
        · exact absurd (Or.inl ⟨_, hl, by rw [e]; simp [hbf]⟩) hs
        · refine Finset.mem_union_left _ ?_
          have : (b ^^ f) = true := by revert hbf; cases b <;> cases f <;> simp
          rw [this]
          exact h1
      by_cases h2 : (j, false) ∈ A.fixed
      · have e := substLit_btWit_false (l := (i, !b)) hσ h2
        by_cases hbf : b = f
        · refine Finset.mem_union_left _ ?_
          have : (b ^^ f) = false := by revert hbf; cases b <;> cases f <;> simp
          rw [this]
          exact h2
        · exact absurd (Or.inl ⟨_, hl, by
            rw [e]; revert hbf; cases b <;> cases f <;> simp⟩) hs
      · have e := substLit_btWit_free (l := (i, !b)) hσ h1 h2
        refine Finset.mem_union_right _ (mem_negate.mpr (mem_substClause.mpr ⟨_, hl, ?_⟩))
        rw [e]
        cases b <;> cases f <;> simp [Lit.neg]
  rcases h P (Finset.mem_insert_of_mem hP) with ⟨⟨i, b⟩, hib, hk⟩ | hu
  · exact absurd (Or.inl ⟨(i, !b), mem_clauseOf.mpr (by simpa [Lit.neg] using hib), by
      rw [substLit_btWit_const (l := (i, !b)) (c := !b) hk]; simp⟩) hs
  have hu' : UnitRefutable (pats (cnfOf G))
      (A.fixed ∪ negate (substClause (btWit A σ) (clauseOf P))) := by
    rw [pats_cnfOf]
    exact hu.superset (Finset.union_subset Finset.subset_union_left hsub)
  rcases propagate_of_unitRefutable hu' with ⟨x, ht, hf⟩ | hp
  · exfalso
    rcases Finset.mem_union.mp ht with ht | ht <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact A.consistent x ⟨ht, hf⟩
    · exact (hfree _ (mem_negate.mp hf)).1 ht
    · exact (hfree _ (mem_negate.mp ht)).2 hf
    · exact hE ⟨x, by simpa [Lit.neg] using mem_negate.mp hf,
        by simpa [Lit.neg] using mem_negate.mp ht⟩
  rcases propagate_restrict (C := clauseOf A) (not_tautology_clauseOf A)
      (not_tautology_cnfOf G) hp with ⟨l, hl, hlC⟩ | hp'
  · exfalso
    have hlA : l.neg ∈ A.fixed := mem_clauseOf.mp hlC
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨x, c⟩ := l
      cases c
      · exact A.consistent x ⟨hlA, hl⟩
      · exact A.consistent x ⟨hl, hlA⟩
    · have hfr := hfree _ (mem_negate.mp hl)
      obtain ⟨x, c⟩ := l
      cases c
      · exact hfr.1 hlA
      · exact hfr.2 hlA
  · have e : negate (clauseOf A) = A.fixed := negate_negate _
    rw [e] at hp'
    refine Propagate.absorb (negate (substClause (btWit A σ) (clauseOf P)))
      (fun l hl => Finset.mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩)) (a := ∅) ?_
    refine hp'.mono Finset.subset_union_left ?_
    intro l hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_sdiff.mp hl
    rcases Finset.mem_union.mp hl1 with h | h
    · exact absurd h hl2
    · exact Finset.mem_union_left _ h

/-- A witness whose pull-back of the line stays inside the line, and which does not satisfy the
line, makes the line RUP. -/
theorem rup_of_srCheck_of_pull_subset {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (h : SRCheck G A σ) (hk : ¬ σ.Kills A.fixed) (hsub : σ.pull A.fixed ⊆ A.fixed) :
    RUP (cnfOf G) (clauseOf A) := by
  rcases h A (Finset.mem_insert_self _ _) with hk' | hu
  · exact absurd hk' hk
  · refine WalkSeparation.rup_of_unitRefutable ?_
    rw [pats_cnfOf]
    exact hu.superset (Finset.union_subset le_rfl hsub)

theorem isAssignment_btWit (A ω : Pattern n) : IsAssignment (btWit A (LitSubst.ofPattern ω)) := by
  intro x
  unfold btWit LitSubst.ofPattern
  by_cases h1 : (x, true) ∈ ω.fixed
  · exact Or.inl ⟨true, by simp [h1]⟩
  by_cases h2 : (x, false) ∈ ω.fixed
  · exact Or.inl ⟨false, by simp [h1, h2]⟩
  by_cases h3 : (x, true) ∈ A.fixed
  · exact Or.inl ⟨true, by simp [h1, h2, h3]⟩
  by_cases h4 : (x, false) ∈ A.fixed
  · exact Or.inl ⟨false, by simp [h1, h2, h3, h4]⟩
  · exact Or.inr (by simp [h1, h2, h3, h4])

/-- The domain of `α ∘ τ`, for a partial assignment `τ`, is `dom τ ∪ dom α`. -/
theorem dom_btWit (A ω : Pattern n) :
    dom (btWit A (LitSubst.ofPattern ω)) =
      ω.fixed.image Prod.fst ∪ A.fixed.image Prod.fst := by
  ext x
  simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right]
  unfold btWit LitSubst.ofPattern
  by_cases h1 : (x, true) ∈ ω.fixed
  · simp only [h1, if_true]
    exact ⟨fun _ => Or.inl ⟨true, h1⟩, fun _ => by simp⟩
  by_cases h2 : (x, false) ∈ ω.fixed
  · simp only [h1, h2, if_true, if_false]
    exact ⟨fun _ => Or.inl ⟨false, h2⟩, fun _ => by simp⟩
  by_cases h3 : (x, true) ∈ A.fixed
  · simp only [h1, h2, h3, if_true, if_false]
    exact ⟨fun _ => Or.inr ⟨true, h3⟩, fun _ => by simp⟩
  by_cases h4 : (x, false) ∈ A.fixed
  · simp only [h1, h2, h3, h4, if_true, if_false]
    exact ⟨fun _ => Or.inr ⟨false, h4⟩, fun _ => by simp⟩
  · simp only [h1, h2, h3, h4, if_false]
    constructor
    · intro h; simp at h
    · rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> cases b <;> simp_all

/-- **A checked step whose witness is a partial assignment is RUP or a PR step of Buss and Thapen**
(with the witness `α ∘ τ`, Buss and Thapen's Lemma 1.21). No proviso. -/
theorem inference_pr_of_srCheck {G : Finset (Pattern n)} {A ω : Pattern n}
    (h : SRCheck G A (LitSubst.ofPattern ω)) : Step .PR (cnfOf G) (clauseOf A) := by
  classical
  by_cases hk : (LitSubst.ofPattern ω).Kills A.fixed
  · exact Or.inr ⟨_, isAssignment_btWit A ω,
      srLiteral_of_srCheck h (substSat_btWit (Or.inl hk))⟩
  · refine Or.inl (rup_of_srCheck_of_pull_subset h hk ?_)
    rw [pull_ofPattern_eq]
    exact Finset.filter_subset _ _

/-- **A checked step whose witness is a partial assignment on variables of the line is RUP or an
SPR step of Buss and Thapen** (Definition 1.11): the witness `α ∘ τ` has `dom (α ∘ τ) = dom α`. -/
theorem inference_spr_of_srCheck {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (hσ : BTSPRWitness A σ) (h : SRCheck G A σ) : Step .SPR (cnfOf G) (clauseOf A) := by
  classical
  obtain ⟨ω, hω, rfl⟩ := hσ
  by_cases hk : (LitSubst.ofPattern ω).Kills A.fixed
  · refine Or.inr ⟨_, isAssignment_btWit A ω, ?_,
      srLiteral_of_srCheck h (substSat_btWit (Or.inl hk))⟩
    rw [dom_btWit, Finset.union_eq_right.mpr hω, cvars_clauseOf]
  · refine Or.inl (rup_of_srCheck_of_pull_subset h hk ?_)
    rw [pull_ofPattern_eq]
    exact Finset.filter_subset _ _

theorem rup_of_srCheck_id {G : Finset (Pattern n)} {A : Pattern n}
    (h : SRCheck G A (LitSubst.id n)) : RUP (cnfOf G) (clauseOf A) := by
  refine WalkSeparation.rup_of_unitRefutable ?_
  rw [pats_cnfOf]
  exact WalkSeparation.unitRefutable_of_srCheck_id h

theorem rup_of_sieve {G : Finset (Pattern n)} {A : Pattern n} (h : FamilySieveStep G A) :
    RUP (cnfOf G) (clauseOf A) := del_rup_of_sieve h

theorem constAt_eq_ofPattern (x : Fin n) (c : Bool) :
    constAt x c = LitSubst.ofPattern (Pattern.lit x c) := by
  funext i
  by_cases h : i = x
  · subst h
    rw [DelEasy.ofPattern_lit_self]
    simp [constAt]
  · rw [DelEasy.ofPattern_lit_of_ne c h]
    simp [constAt, h]

theorem inference_rat_of_ratWitness {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (hσ : DelEasy.RatWitness A σ) (h : SRCheck G A σ) :
    Step .RAT (cnfOf G) (clauseOf A) := by
  obtain ⟨p, hp, hr⟩ := rat_of_ratCheck hσ h
  exact Or.inr ⟨p, hp, hr⟩

/-- **A checked step with a `OneLitOrId` witness is RUP or a RAT step of Buss and Thapen.** If the
constant
`x := c` makes a literal of the line true it is the RAT check with that literal as pivot;
otherwise the check forces the line to be RUP. -/
theorem inference_rat_of_oneLit {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (hσ : OneLitOrId A σ) (h : SRCheck G A σ) : Step .RAT (cnfOf G) (clauseOf A) := by
  classical
  rcases hσ with rfl | ⟨x, c, rfl⟩
  · exact Or.inl (rup_of_srCheck_id h)
  by_cases hx : (x, !c) ∈ A.fixed
  · rw [constAt_eq_ofPattern] at h
    exact inference_rat_of_ratWitness ⟨x, c, hx, rfl⟩ h
  · refine Or.inl (rup_of_srCheck_of_pull_subset h ?_ ?_)
    · rintro ⟨⟨i, b⟩, hib, hk⟩
      by_cases hix : i = x
      · subst hix
        have : c = !b := by simpa [constAt] using hk
        subst this
        exact hx (by simpa using hib)
      · simp [constAt, hix] at hk
    · rw [pull_constAt_eq_filter]
      exact Finset.filter_subset _ _

/--* `RAT`: `OneLitOrId` or a RAT witness.
* `SPR`: a partial assignment on variables of the line (`BTSPRWitness`); also the RAT classes
  (Buss and Thapen, Theorem 1.10).
* `PR`: any partial assignment (this includes `SPRWitness`).
* `SR`: the identity, any partial assignment, or any substitution `σ` with `α ∘ σ ⊨ C`
  (`SatWit`). -/
def ucls : Rule → Pattern n → LitSubst n → Prop
  | .BC => fun _ σ => σ = LitSubst.id n
  | .RAT => fun A σ => OneLitOrId A σ ∨ DelEasy.RatWitness A σ
  | .SPR => fun A σ => OneLitOrId A σ ∨ DelEasy.RatWitness A σ ∨ BTSPRWitness A σ
  | .PR => fun _ σ => PRWidthAtMost n σ
  | .SR => fun A σ => PRWidthAtMost n σ ∨ SatWit A σ

/-- **Every checked step with a witness in `ucls R` is a step of Buss and Thapen's system `R`.** -/
theorem inference_of_ucls {R : Rule} {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (hσ : ucls R A σ) (h : SRCheck G A σ) : Step R (cnfOf G) (clauseOf A) := by
  have hΓ := not_tautology_cnfOf G
  have hC := not_tautology_clauseOf A
  cases R with
  | BC => rw [show σ = LitSubst.id n from hσ] at h; exact Or.inl (rup_of_srCheck_id h)
  | RAT =>
    rcases hσ with hσ | hσ
    · exact inference_rat_of_oneLit hσ h
    · exact inference_rat_of_ratWitness hσ h
  | SPR =>
    rcases hσ with hσ | hσ | hσ
    · exact inference_mono (R := .RAT) (by simp [Rule.rank]) hΓ hC (inference_rat_of_oneLit hσ h)
    · exact inference_mono (R := .RAT) (by simp [Rule.rank]) hΓ hC
        (inference_rat_of_ratWitness hσ h)
    · exact inference_spr_of_srCheck hσ h
  | PR =>
    obtain ⟨ω, -, rfl⟩ := hσ
    exact inference_pr_of_srCheck h
  | SR =>
    rcases hσ with ⟨ω, -, rfl⟩ | hσ
    · exact inference_mono (R := .PR) (by simp [Rule.rank]) hΓ hC (inference_pr_of_srCheck h)
    · exact Or.inr ⟨_, srLiteral_of_srCheck h (substSat_btWit hσ)⟩

/-! ### Checked derivations are Buss and Thapen's derivations -/

theorem derivationOf_of_lineChecked {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop} {base : Finset (Pattern n)}
    (hrup : ∀ (Γ : CNF n) (C : Clause n), RUP Γ C → I Γ C)
    (hI : ∀ (G : Finset (Pattern n)) (A : Pattern n) (σ : LitSubst n), S A σ → SRCheck G A σ →
      I (cnfOf G) (clauseOf A))
    {L : List (Pattern n)} (hocc : ∀ A ∈ L, ∀ l ∈ clauseOf A, Occurs (cnfOf base) l.1)
    (h : LineCheckedBy S base L) : DerivationOf I (cnfOf base) (L.map clauseOf) := by
  induction h with
  | nil => exact .nil
  | @sieve A L _ hstep ih =>
    rw [List.map_cons]
    refine .step (ih fun B hB => hocc B (List.mem_cons_of_mem _ hB)) (not_tautology_clauseOf A)
      (hocc A List.mem_cons_self) ?_
    rw [← cnfOf_union_toFinset]
    exact hrup _ _ (rup_of_sieve hstep)
  | @subst A L σ hσ _ hc ih =>
    rw [List.map_cons]
    refine .step (ih fun B hB => hocc B (List.mem_cons_of_mem _ hB)) (not_tautology_clauseOf A)
      (hocc A List.mem_cons_self) ?_
    rw [← cnfOf_union_toFinset]
    exact hI _ _ σ hσ hc

/-- **A checked refutation with witnesses in `ucls R` is a refutation of Buss and Thapen's `R⁻`**,
with the
same lines, when every variable of the cube occurs in the formula. -/
theorem refutation_of_lineChecked (R : Rule) {base : Finset (Pattern n)}
    (hocc : ∀ x, Occurs (cnfOf base) x) {L : List (Pattern n)}
    (h : LineCheckedBy (ucls R) base L) (href : RedundancyRefutes base L) :
    Refutation R (cnfOf base) (L.map clauseOf) ∧ (L.map clauseOf).length = L.length := by
  refine ⟨⟨derivationOf_of_lineChecked (fun _ _ h => Or.inl h)
    (fun _ _ _ hσ hc => inference_of_ucls hσ hc) (fun _ _ l _ => hocc l.1) h, ?_⟩,
    List.length_map _⟩
  rw [← cnfOf_union_toFinset]
  exact empty_mem_cnfOf href

/-- **A checked derivation with deletion is a refutation with deletion of Buss and Thapen**, step
for step
and no longer (a deletion of a face that is absent is dropped), when every variable of the cube
occurs in the formula. -/
theorem dRefutationOf_of_delChecked_aux {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop} {base G : Finset (Pattern n)} {k : ℕ}
    (hrup : ∀ (Γ : CNF n) (C : Clause n), RUP Γ C → I Γ C)
    (hI : ∀ (G : Finset (Pattern n)) (A : Pattern n) (σ : LitSubst n), S A σ → SRCheck G A σ →
      I (cnfOf G) (clauseOf A))
    (hocc : ∀ x, Occurs (cnfOf base) x) (h : DelChecked S base G k) :
    ∃ E₁ : List (DStep n), E₁.length ≤ k ∧ ∀ E₂ : List (DStep n),
      DRefutationOf I (cnfOf base) (cnfOf G) E₂ →
        DRefutationOf I (cnfOf base) (cnfOf base) (E₁ ++ E₂) := by
  classical
  induction h with
  | start => exact ⟨[], le_rfl, fun E₂ h => h⟩
  | @sieve G k A _ hstep ih =>
    obtain ⟨E₁, hl, hE⟩ := ih
    refine ⟨E₁ ++ [.add (clauseOf A)], by simp; omega, fun E₂ h2 => ?_⟩
    rw [List.append_assoc, List.singleton_append]
    refine hE _ ⟨not_tautology_clauseOf A, fun l _ => hocc _, hrup _ _ (rup_of_sieve hstep), ?_⟩
    rwa [← cnfOf_insert]
  | @subst G k A σ hσ _ hcheck ih =>
    obtain ⟨E₁, hl, hE⟩ := ih
    refine ⟨E₁ ++ [.add (clauseOf A)], by simp; omega, fun E₂ h2 => ?_⟩
    rw [List.append_assoc, List.singleton_append]
    refine hE _ ⟨not_tautology_clauseOf A, fun l _ => hocc _, hI _ _ σ hσ hcheck, ?_⟩
    rwa [← cnfOf_insert]
  | @del G k P _ ih =>
    obtain ⟨E₁, hl, hE⟩ := ih
    by_cases hP : P ∈ G
    · refine ⟨E₁ ++ [.del (clauseOf P)], by simp; omega, fun E₂ h2 => ?_⟩
      rw [List.append_assoc, List.singleton_append]
      refine hE _ ⟨Finset.mem_image_of_mem _ hP, ?_⟩
      rwa [← cnfOf_erase]
    · refine ⟨E₁, by omega, fun E₂ h2 => hE _ ?_⟩
      rwa [Finset.erase_eq_of_notMem hP] at h2

/-- **A checked refutation with deletion and witnesses in `ucls R` is a refutation of Buss and
Thapen's
`DR⁻`** of at most as many steps, when every variable of the cube occurs in the formula. -/
theorem dRefutation_of_delChecked (R : Rule) {base G : Finset (Pattern n)} {k : ℕ}
    (hocc : ∀ x, Occurs (cnfOf base) x) (h : DelChecked (ucls R) base G k)
    (hemp : Pattern.empty n ∈ G) :
    ∃ E : List (DStep n), DRefutation R (cnfOf base) E ∧ E.length ≤ k := by
  obtain ⟨E₁, hl, hE⟩ := dRefutationOf_of_delChecked_aux (I := Step R)
    (fun _ _ h => Or.inl h) (fun _ _ _ hσ hc => inference_of_ucls hσ hc) hocc h
  exact ⟨E₁ ++ [], hE [] (empty_mem_cnfOf hemp), by simpa using hl⟩

theorem delChecked_mono_witness {S S' : Pattern n → LitSubst n → Prop}
    (hS : ∀ A σ, S A σ → S' A σ) {base G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked S base G k) : DelChecked S' base G k := by
  induction h with
  | start => exact .start
  | sieve _ hstep ih => exact .sieve ih hstep
  | subst σ hσ _ hc ih => exact .subst σ (hS _ _ hσ) ih hc
  | del P _ ih => exact .del P ih

theorem dRefutation_of_delChecked_oneLit {R : Rule} (hR : 1 ≤ R.rank)
    {base G : Finset (Pattern n)} {k : ℕ} (hocc : ∀ x, Occurs (cnfOf base) x)
    (h : DelChecked OneLitOrId base G k) (hemp : Pattern.empty n ∈ G) :
    ∃ E : List (DStep n), DRefutation R (cnfOf base) E ∧ E.length ≤ k := by
  obtain ⟨E, hE, hl⟩ := dRefutation_of_delChecked .RAT hocc
    (delChecked_mono_witness (fun _ _ h => Or.inl h) h) hemp
  exact ⟨E, dRefutation_mono (R := .RAT) hR (not_tautology_cnfOf base) hE, hl⟩

/-! ### The two systems are the same for RAT, SPR and PR -/

/-! ### Soundness of Buss and Thapen's systems as stated -/

/-- **Buss and Thapen's systems as stated are sound** (so the upper bounds are not vacuous): a CNF
with a
refutation in `R⁻` has no satisfying assignment. -/
theorem refutation_sound (R : Rule) {G : Finset (Pattern n)} {L : List (Clause n)}
    (h : Refutation R (cnfOf G) L) : patternHoles G = ∅ := by
  have hd := lineChecked_of_derivationOf (fun _ _ => inference_wcls (R := R)) h.1
  rw [pats_cnfOf] at hd
  have href : RedundancyRefutes G (patList L) := by
    unfold RedundancyRefutes
    have := h.2
    rw [← clauseOf_empty, ← mem_pats, pats_union_toFinset, pats_cnfOf] at this
    exact this
  exact (WalkSeparation.redundancyChecked_of_lineChecked hd).patternHoles_eq_empty href

end Redundancy.Systems
