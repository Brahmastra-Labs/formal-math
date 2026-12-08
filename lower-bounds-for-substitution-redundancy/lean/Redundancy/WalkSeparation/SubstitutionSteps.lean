import Redundancy.Clausal.Rules
import Redundancy.WalkSeparation.Statement

/-!
# Short SR⁻ refutations of walk systems

A resolution step and a checked step with the identity witness are RUP steps, and flipping a set of
variables mapped onto itself gives SR steps in Buss and Thapen's form; together they give the linear
SR⁻ refutations of the walk systems. Serves Proposition 10.
-/

namespace Redundancy.WalkSeparation

open Clausal Redundancy.XorRigidity Redundancy.XorExpansion

variable {n : ℕ}

/-! ### Unit propagation, backwards -/

/-- The set of literals `a` sets some variable both ways. -/
def Clash (a : Finset (Lit n)) : Prop := ∃ x, (x, true) ∈ a ∧ (x, false) ∈ a

theorem propagate_or_clash {Γ : CNF n} {s : Finset (Lit n)} (h : UnitRefutable
    (pats Γ) s) :
    ∀ a : Finset (Lit n), s ⊆ a → Propagate Γ a ∨ Clash a := by
  induction h with
  | @conflict s B hB hsub =>
    intro a ha
    exact Or.inl (.conflict (mem_pats.mp hB) fun l hl => ha (hsub (mem_clauseOf.mp hl)))
  | clash i ht hf =>
    intro a ha
    exact Or.inr ⟨i, ha ht, ha hf⟩
  | @unit s B i b hB hsub _ ih =>
    intro a ha
    have hBΓ := mem_pats.mp hB
    by_cases hib : (i, b) ∈ a
    · refine Or.inl (.conflict hBΓ fun l hl => ?_)
      rcases Finset.mem_insert.mp (hsub (mem_clauseOf.mp hl)) with h | h
      · rw [h]; exact hib
      · exact ha h
    by_cases hB' : (i, b) ∈ B.fixed
    · have hl : ((i, !b) : Lit n) ∈ clauseOf B :=
        mem_clauseOf.mpr (by simpa [Lit.neg] using hB')
      have hrest : ∀ l' ∈ clauseOf B, l' ≠ (i, !b) → l'.neg ∈ a := by
        intro l' hl' hne
        rcases Finset.mem_insert.mp (hsub (mem_clauseOf.mp hl')) with h | h
        · exfalso
          apply hne
          have := congrArg Lit.neg h
          rw [neg_neg] at this
          rw [this]
          rfl
        · exact ha h
      rcases ih (insert (i, !b) a) (Finset.insert_subset_insert _ ha) with hp | ⟨x, h1, h2⟩
      · exact Or.inl (.unit (i, !b) hBΓ hl hrest hp)
      · rcases Finset.mem_insert.mp h1 with e1 | e1 <;>
          rcases Finset.mem_insert.mp h2 with e2 | e2
        · simp only [Prod.mk.injEq] at e1 e2
          rw [← e1.2] at e2
          exact absurd e2.2 (by simp)
        · simp only [Prod.mk.injEq] at e1
          obtain ⟨rfl, hb⟩ := e1
          have : b = false := by cases b <;> simp_all
          subst this
          exact absurd e2 hib
        · simp only [Prod.mk.injEq] at e2
          obtain ⟨rfl, hb⟩ := e2
          have : b = true := by cases b <;> simp_all
          subst this
          exact absurd e1 hib
        · exact Or.inr ⟨x, e1, e2⟩
    · refine Or.inl (.conflict hBΓ fun l hl => ?_)
      have hm := mem_clauseOf.mp hl
      rcases Finset.mem_insert.mp (hsub hm) with h | h
      · exact absurd (h ▸ hm) hB'
      · exact ha h

theorem not_clash (A : Pattern n) : ¬ Clash A.fixed := fun ⟨x, h1, h2⟩ =>
  A.consistent x ⟨h1, h2⟩

theorem pats_mono {Γ Γ' : CNF n} (h : Γ ⊆ Γ') : pats Γ ⊆ pats Γ' := fun _ hP =>
  mem_pats.mpr (h (mem_pats.mp hP))

theorem rup_of_unitRefutable {Γ : CNF n} {A : Pattern n} (h : UnitRefutable (pats Γ) A.fixed) :
    RUP Γ (clauseOf A) := by
  rw [rup_iff_propagate]
  have e : negate (clauseOf A) = A.fixed := negate_negate _
  rw [e]
  have h' := h.mono (pats_mono (Finset.subset_union_left (s₂ := units A.fixed)))
  rcases propagate_or_clash h' A.fixed le_rfl with hp | hc
  · refine Propagate.absorb A.fixed (fun l hl => ?_) (by simpa using hp)
    exact Finset.mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩)
  · exact absurd hc (not_clash A)

/-! ### Sieve steps and identity witnesses -/

/-- A face containing the half `v i = c` of `A` contains its settings and `(i, c)`. -/
theorem subset_of_covers {A P : Pattern n} {i : Fin n} {c : Bool} (hA : (i, !c) ∉ A.fixed)
    (h : ∀ v, A.Covers v ∧ v i = c → P.Covers v) : P.fixed ⊆ insert (i, c) A.fixed := by
  classical
  intro ib hib
  by_contra hno
  let v : Vertex n := fun x =>
    if x = i then c else if (x, true) ∈ A.fixed then true else if (x, false) ∈ A.fixed then false
      else if x = ib.1 then !ib.2 else false
  have hAv : A.Covers v := by
    rintro ⟨x, b⟩ hxb
    by_cases hxi : x = i
    · subst hxi
      simp only [v, if_pos rfl]
      cases b <;> cases c <;> simp_all
    · have hc := A.consistent x
      cases b
      · have : (x, true) ∉ A.fixed := fun h => hc ⟨h, hxb⟩
        simp [v, hxi, this, hxb]
      · simp [v, hxi, hxb]
  have hP := h v ⟨hAv, by simp [v]⟩ ib hib
  obtain ⟨y, b⟩ := ib
  have hne : (y, b) ∉ A.fixed := fun h' => hno (Finset.mem_insert_of_mem h')
  by_cases hyi : y = i
  · subst hyi
    have : b ≠ c := fun e => hno (by rw [e]; exact Finset.mem_insert_self _ _)
    simp only [v, if_pos rfl] at hP
    exact this hP.symm
  · simp only [v, if_neg hyi] at hP
    cases b
    · have h1 : (y, false) ∉ A.fixed := hne
      by_cases h2 : (y, true) ∈ A.fixed
      · simp [h2] at hP
      · simp [h1, h2] at hP
    · have h1 : (y, true) ∉ A.fixed := hne
      by_cases h2 : (y, false) ∈ A.fixed
      · simp [h1, h2] at hP
      · simp [h1, h2] at hP

/-- **A sieve step is a unit propagation step.** -/
theorem unitRefutable_of_sieve {G : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep G A) : UnitRefutable G A.fixed := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact .conflict hP hle
  by_cases ht : (i, true) ∈ A.fixed
  · have hf : (i, false) ∉ A.fixed := fun hf => A.consistent i ⟨ht, hf⟩
    refine .conflict hP1 ?_
    have := subset_of_covers (c := true) (by simpa using hf) h1
    rwa [Finset.insert_eq_of_mem ht] at this
  by_cases hf : (i, false) ∈ A.fixed
  · refine .conflict hP0 ?_
    have := subset_of_covers (c := false) (by simpa using ht) h0
    rwa [Finset.insert_eq_of_mem hf] at this
  · refine .unit i false hP0 (subset_of_covers (c := false) (by simpa using ht) h0) ?_
    exact .conflict hP1 (subset_of_covers (c := true) (by simpa using hf) h1)

theorem pull_id (s : Finset (Fin n × Bool)) : (LitSubst.id n).pull s = s := by
  ext ⟨i, b⟩
  simp [LitSubst.pull, LitSubst.id, LitSubst.litPull]

/-- **A checked line with the identity as witness is a unit propagation step.** -/
theorem unitRefutable_of_srCheck_id {G : Finset (Pattern n)} {A : Pattern n}
    (h : SRCheck G A (LitSubst.id n)) : UnitRefutable G A.fixed := by
  rcases h A (Finset.mem_insert_self _ _) with ⟨ib, -, hk⟩ | hu
  · simp [LitSubst.id] at hk
  · rwa [pull_id, Finset.union_self] at hu

/-! ### Faces of lists of lines -/

theorem pats_append (F : CNF n) (L : List (Pattern n)) (L0 : List (Clause n)) :
    pats (F ∪ (L.map clauseOf ++ L0).toFinset) = pats (F ∪ L0.toFinset) ∪ L.toFinset := by
  ext P
  simp only [mem_pats, Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨Q, hQ, e⟩ | h)
    · exact Or.inl (Or.inl h)
    · rw [← clauseOf_injective e]; exact Or.inr hQ
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨P, h, rfl⟩)

theorem lineCheckedBy_append {S : Pattern n → LitSubst n → Prop} {base : Finset (Pattern n)}
    {L0 : List (Pattern n)} :
    ∀ {L1 : List (Pattern n)}, LineCheckedBy S base (L1 ++ L0) →
      LineCheckedBy S (base ∪ L0.toFinset) L1
  | [], _ => .nil
  | A :: L1, h => by
    have e : base ∪ (L1 ++ L0).toFinset = base ∪ L0.toFinset ∪ L1.toFinset := by
      rw [List.toFinset_append, Finset.union_assoc, Finset.union_comm L1.toFinset]
    cases h with
    | sieve h' hstep =>
      change FamilySieveStep (base ∪ (L1 ++ L0).toFinset) A at hstep
      exact .sieve (lineCheckedBy_append h') (by rwa [e] at hstep)
    | subst σ hσ h' hc =>
      change SRCheck (base ∪ (L1 ++ L0).toFinset) A σ at hc
      exact .subst σ hσ (lineCheckedBy_append h') (by rwa [e] at hc)

/-- **A checked derivation whose substitution lines all use the identity is a Buss and Thapen SR⁻
derivation** (each of its lines is RUP), on top of any Buss and Thapen SR⁻ derivation `L0`. -/
theorem btsrDerivation_of_idChecked {F : CNF n} {L0 : List (Clause n)}
    (h0 : BTSRDerivation F L0) (hocc : ∀ x, Occurs F x) {S : Pattern n → LitSubst n → Prop}
    {L : List (Pattern n)} (h : LineCheckedBy S (pats (F ∪ L0.toFinset)) L)
    (hS : ∀ A ∈ L, ∀ σ, S A σ → σ = LitSubst.id n) :
    BTSRDerivation F (L.map clauseOf ++ L0) := by
  induction h with
  | nil => exact h0
  | @sieve A L _ hstep ih =>
    have ih := ih fun B hB => hS B (List.mem_cons_of_mem _ hB)
    refine .step ih (not_tautology_clauseOf A) (fun l _ => hocc l.1) (Or.inl ?_)
    refine rup_of_unitRefutable ?_
    change UnitRefutable (pats (F ∪ (L.map clauseOf ++ L0).toFinset)) A.fixed
    rw [pats_append]
    exact unitRefutable_of_sieve hstep
  | @subst A L σ hσ _ hc ih =>
    have ih := ih fun B hB => hS B (List.mem_cons_of_mem _ hB)
    refine .step ih (not_tautology_clauseOf A) (fun l _ => hocc l.1) (Or.inl ?_)
    refine rup_of_unitRefutable ?_
    change UnitRefutable (pats (F ∪ (L.map clauseOf ++ L0).toFinset)) A.fixed
    rw [pats_append]
    rw [hS A List.mem_cons_self σ hσ] at hc
    exact unitRefutable_of_srCheck_id hc

/-! ### Flips, in Buss and Thapen's literal form -/

/-- Flip the literals on the variables of `K`. -/
def flipLit (K : Finset (Fin n)) (l : Lit n) : Lit n := (l.1,
    l.2 ^^ decide (l.1 ∈ K))

/-- **The Buss and Thapen witness of a kernel flip** for the unit clause `{(x, c₀)}`: the variable
`x` goes to
the constant `c₀` (so the clause is satisfied), the other variables of `K` are negated, and the
remaining variables are unchanged. -/
def flipSubst (K : Finset (Fin n)) (x : Fin n) (c₀ : Bool) : Subst n := fun y =>
  if y = x then .inl c₀ else .inr (y, !decide (y ∈ K))

theorem substLit_flipSubst {K : Finset (Fin n)} {x : Fin n} (hx : x ∈ K) (c₀ : Bool)
    (l : Lit n) :
    substLit (flipSubst K x c₀) l = substLit (falsifier {(x, c₀)}) (flipLit K l) := by
  obtain ⟨y, c⟩ := l
  by_cases hy : y = x
  · subst hy
    cases c₀ <;> cases c <;> simp [substLit, falsifier, flipSubst, flipLit, hx]
  · have h1 : ((y, true) : Lit n) ∉ ({(x, c₀)} : Clause n) := by simp [hy]
    have h2 : ((y, false) : Lit n) ∉ ({(x, c₀)} : Clause n) := by simp [hy]
    by_cases hK : y ∈ K <;> cases c <;>
      simp [substLit, falsifier, flipSubst, flipLit, hy, hK, h1, h2]

theorem substClause_flipSubst {K : Finset (Fin n)} {x : Fin n} (hx : x ∈ K) (c₀ : Bool)
    (D : Clause n) :
    substClause (flipSubst K x c₀) D = substClause (falsifier {(x, c₀)}) (D.image (flipLit K)) := by
  classical
  simp only [substClause, Finset.image_biUnion]
  refine Finset.biUnion_congr rfl fun l _ => ?_
  rw [substLit_flipSubst hx]

theorem substSat_flipSubst {K : Finset (Fin n)} {x : Fin n} (hx : x ∈ K) (c₀ : Bool)
    (D : Clause n) :
    SubstSat (flipSubst K x c₀) D ↔ SubstSat (falsifier {(x, c₀)}) (D.image (flipLit K)) := by
  classical
  unfold SubstSat
  rw [substClause_flipSubst hx]
  refine or_congr_left ?_
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨l, hl, h⟩
    exact ⟨_, ⟨l, hl, rfl⟩, by rwa [← substLit_flipSubst hx]⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, by rwa [substLit_flipSubst hx]⟩

/-- **A kernel flip in Buss and Thapen's literal form (Definition 1.13).** If flipping the variables
of `K`
maps every clause of `Γ` to a clause of `Γ`, and `x ∈ K`, then the unit clause `{(x, c₀)}` is SR
with respect to `Γ` in the sense `Witness` (`τ ⊨ C` and `Γ|α ⊢₁ Γ|τ`), with witness
`flipSubst K x c₀`. Indeed `D|τ = D'|α` for the flipped clause `D' ∈ Γ`, so `D|τ ∈ Γ|α`. -/
theorem srLiteral_flip {Γ : CNF n} {K : Finset (Fin n)} {x : Fin n} (hx : x ∈ K) (c₀ : Bool)
    (hcl : ∀ D ∈ Γ, D.image (flipLit K) ∈ Γ) :
    Witness Γ {(x, c₀)} (flipSubst K x c₀) := by
  classical
  rw [witness_iff_propagate]
  refine ⟨Or.inl ⟨(x, c₀), Finset.mem_singleton_self _, by simp [substLit, flipSubst]⟩, ?_⟩
  intro D hD
  by_cases hs : SubstSat (flipSubst K x c₀) D
  · exact Or.inl hs
  right
  set E := substClause (flipSubst K x c₀) D with hE
  have hER : E ∈ restrict (falsifier {(x, c₀)}) Γ := by
    unfold restrict
    refine Finset.mem_image.mpr ⟨D.image (flipLit K), Finset.mem_filter.mpr ⟨hcl D hD, ?_⟩, ?_⟩
    · rwa [← substSat_flipSubst hx]
    · rw [hE, substClause_flipSubst hx]
  refine Propagate.absorb (negate E) (fun l hl => ?_) ?_
  · exact Finset.mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩)
  · rw [Finset.union_empty]
    refine .conflict (Finset.mem_union_left _ hER) fun l hl => ?_
    rw [mem_negate, neg_neg]
    exact hl

/-! ### 3-XOR formulas: flips and occurrences -/

theorem flip_mem_cnf {m : ℕ} (X : Xor3 n m) (K : Finset (Fin n))
    (hK : ∀ u, ((decide (X.i u ∈ K) ^^ decide (X.j u ∈ K)) ^^ decide (X.k u ∈ K)) = false) :
    ∀ D ∈ X.cnf, D.image (flipLit K) ∈ X.cnf := by
  intro D hD
  obtain ⟨⟨u, a, b, c⟩, ht, rfl⟩ := Finset.mem_image.mp hD
  have hne : ((a ^^ b) ^^ c) ≠ X.rhs u := (Finset.mem_filter.mp ht).2
  refine Finset.mem_image.mpr ⟨(u, a ^^ decide (X.i u ∈ K), b ^^ decide (X.j u ∈ K),
    c ^^ decide (X.k u ∈ K)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · have := hK u
    revert hne this
    cases a <;> cases b <;> cases c <;> cases decide (X.i u ∈ K) <;>
      cases decide (X.j u ∈ K) <;> cases decide (X.k u ∈ K) <;> simp
  · simp only [Finset.image_insert, Finset.image_singleton, flipLit]
    cases a <;> cases b <;> cases c <;> simp

theorem occurs_cnf {m : ℕ} (X : Xor3 n m) (u : Fin m) :
    Occurs X.cnf (X.i u) ∧ Occurs X.cnf (X.j u) ∧ Occurs X.cnf (X.k u) := by
  have hC : ({(X.i u, true), (X.j u, true), (X.k u, X.rhs u)} : Clause n) ∈ X.cnf := by
    refine Finset.mem_image.mpr ⟨(u, false, false, !X.rhs u),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases X.rhs u <;> simp⟩, ?_⟩
    simp
  exact ⟨⟨_, hC, true, by simp⟩, ⟨_, hC, true, by simp⟩, ⟨_, hC, X.rhs u, by simp⟩⟩

/-! ### Soundness and subsumption of the strict system -/

theorem redundancyChecked_of_lineChecked {S : Pattern n → LitSubst n → Prop}
    {base : Finset (Pattern n)} {L : List (Pattern n)} (h : LineCheckedBy S base L) :
    RedundancyChecked base L := by
  induction h with
  | nil => exact .nil
  | sieve _ hstep ih => exact .sieve ih hstep
  | subst σ _ _ hc ih => exact .subst σ ih hc

end Redundancy.WalkSeparation
