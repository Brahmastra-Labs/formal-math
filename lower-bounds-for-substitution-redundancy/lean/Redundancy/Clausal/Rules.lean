import Redundancy.Xor.Propagation.SPRReduction
import Redundancy.Clausal.Faces

/-!
# The redundancy rules as checked steps on faces

Every RUP, RAT, SPR, PR or SR step on clauses (in Buss and Thapen's form or in the permissive form)
is a checked step of the library on faces, with a witness of the corresponding kind; Buss and
Thapen's witness condition implies the permissive one. These translations carry every lower bound of
the paper from faces to clauses.
-/

namespace Redundancy.Clausal

open Redundancy.XorRigidity Redundancy.XorExpansion

variable {n : ℕ}

/-! ### Literals, clauses, faces -/

theorem mem_units {s : Finset (Lit n)} {C : Clause n} : C ∈ units s ↔ ∃ l ∈ s, C = {l} := by
  simp [units, eq_comm]

theorem units_union (s t : Finset (Lit n)) : units s ∪ units t = units (s ∪ t) := by
  simp [units, Finset.image_union]

open Classical in
/-- The faces of the lines that are not tautologies, in the same order. -/
noncomputable def patList (L : List (Clause n)) : List (Pattern n) :=
  L.filterMap fun C => if h : Taut C then none else some (patOf C h)

theorem mem_patList {L : List (Clause n)} {P : Pattern n} : P ∈ patList L ↔ clauseOf P ∈ L := by
  simp only [patList, List.mem_filterMap]
  constructor
  · rintro ⟨C, hC, h⟩
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    rwa [clauseOf_patOf]
  · intro h
    refine ⟨clauseOf P, h, ?_⟩
    rw [dif_neg (not_tautology_clauseOf P)]
    exact congrArg some (clauseOf_injective (clauseOf_patOf _ _))

theorem pats_union_toFinset (F : CNF n) (L : List (Clause n)) :
    pats (F ∪ L.toFinset) = pats F ∪ (patList L).toFinset := by
  ext P
  simp [mem_pats, mem_patList]

theorem length_patList_le (L : List (Clause n)) : (patList L).length ≤ L.length :=
  List.length_filterMap_le _ _

theorem patList_cons_of_tautology {C : Clause n} (L : List (Clause n)) (h : Taut C) :
    patList (C :: L) = patList L := by
  simp [patList, h]

theorem patList_cons {C : Clause n} (L : List (Clause n)) (h : ¬ Taut C) :
    patList (C :: L) = patOf C h :: patList L := by
  simp [patList, h]

/-! ### Unit propagation -/

/-- Literals that are unit clauses of `Γ` can be set by propagation. -/
theorem Propagate.absorb {Γ : CNF n} (s : Finset (Lit n)) (hs : ∀ l ∈ s, {l} ∈ Γ) :
    ∀ {a : Finset (Lit n)}, Propagate Γ (s ∪ a) → Propagate Γ a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun h => by simpa using h
  | insert l s _ ih =>
    intro a h
    rw [Finset.insert_union, ← Finset.union_insert] at h
    have h' := ih (fun l' hl' => hs l' (Finset.mem_insert_of_mem hl')) h
    exact .unit l (hs l (Finset.mem_insert_self _ _)) (Finset.mem_singleton_self l)
      (fun l' h1 h2 => absurd (Finset.mem_singleton.mp h1) h2) h'

theorem propagate_bridge {Γ : CNF n} {s a : Finset (Lit n)} (h : Propagate (Γ ∪ units s) a) :
    UnitRefutable (pats Γ) (s ∪ a) := by
  induction h with
  | @conflict a C hC hall =>
    rcases Finset.mem_union.mp hC with hC | hC
    · by_cases ht : Taut C
      · obtain ⟨x, h1, h2⟩ := ht
        exact .clash x (Finset.mem_union_right _ (hall _ h2)) (Finset.mem_union_right _ (hall _ h1))
      · refine .conflict (B := patOf C ht) (mem_pats.mpr (by rwa [clauseOf_patOf])) ?_
        intro l hl
        have h' := hall _ (mem_negate.mp hl)
        rw [neg_neg] at h'
        exact Finset.mem_union_right _ h'
    · obtain ⟨l, hl, rfl⟩ := mem_units.mp hC
      have h' := hall l (Finset.mem_singleton_self l)
      obtain ⟨x, b⟩ := l
      cases b
      · exact .clash x (Finset.mem_union_right _ h') (Finset.mem_union_left _ hl)
      · exact .clash x (Finset.mem_union_left _ hl) (Finset.mem_union_right _ h')
  | @unit a C l hC hl hall _ ih =>
    rcases Finset.mem_union.mp hC with hC | hC
    · by_cases ht : Taut C
      · obtain ⟨x, h1, h2⟩ := ht
        by_cases e1 : (x, true) = l
        · have hla : l ∈ a := by
            have h' := hall _ h2 (by rw [← e1]; simp)
            rw [← e1]
            exact h'
          rwa [Finset.insert_eq_of_mem hla] at ih
        · by_cases e2 : (x, false) = l
          · have hla : l ∈ a := by
              have h' := hall _ h1 e1
              rw [← e2]
              exact h'
            rwa [Finset.insert_eq_of_mem hla] at ih
          · exact .clash x (Finset.mem_union_right _ (hall _ h2 e2))
              (Finset.mem_union_right _ (hall _ h1 e1))
      · refine .unit (B := patOf C ht) l.1 (!l.2) (mem_pats.mpr (by rwa [clauseOf_patOf])) ?_ ?_
        · intro l' hl'
          have hl'' : Lit.neg l' ∈ C := mem_negate.mp hl'
          by_cases e : Lit.neg l' = l
          · have : l' = (l.1, !l.2) := by rw [← e, ← Lit.neg, neg_neg]
            rw [this]
            exact Finset.mem_insert_self _ _
          · have h' := hall _ hl'' e
            rw [neg_neg] at h'
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h')
        · have e : insert (l.1, !(!l.2)) (s ∪ a) = s ∪ insert l a := by
            rw [Bool.not_not, Finset.union_insert]
          rw [e]
          exact ih
    · obtain ⟨l', hl', rfl⟩ := mem_units.mp hC
      obtain rfl := Finset.mem_singleton.mp hl
      have e : s ∪ insert l a = s ∪ a := by
        rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hl')]
      rwa [e] at ih

theorem rup_bridge {Γ : CNF n} {C : Clause n} (h : RUP Γ C) :
    UnitRefutable (pats Γ) (negate C) := by
  have h' := propagate_bridge (rup_iff_propagate.mp h)
  rwa [Finset.union_empty] at h'

/-! ### Substitutions -/

theorem mem_substClause {τ : Subst n} {C : Clause n} {p : Lit n} :
    p ∈ substClause τ C ↔ ∃ l ∈ C, substLit τ l = .inr p := by
  simp only [substClause, Finset.mem_biUnion]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  cases substLit τ l <;> simp [eq_comm]

def toLit (τ : Subst n) : LitSubst n := fun i =>
  match τ i with
  | .inl c => .inl c
  | .inr p => .inr (p.1, !p.2)

theorem kills_iff (τ : Subst n) (P : Pattern n) :
    (toLit τ).Kills P.fixed ↔ ∃ l ∈ clauseOf P, substLit τ l = .inl true := by
  constructor
  · rintro ⟨⟨i, b⟩, hib, hk⟩
    refine ⟨(i, !b), mem_clauseOf.mpr (by simpa [Lit.neg] using hib), ?_⟩
    simp only [toLit] at hk
    simp only [substLit]
    cases hτ : τ i with
    | inl c => rw [hτ] at hk; simp only [Sum.inl.injEq] at hk; simp [hk]
    | inr p => rw [hτ] at hk; cases hk
  · rintro ⟨⟨i, b⟩, hib, hk⟩
    refine ⟨(i, !b), mem_clauseOf.mp hib, ?_⟩
    simp only [substLit] at hk
    simp only [toLit]
    cases hτ : τ i with
    | inl c =>
      rw [hτ] at hk
      simp only [Sum.inl.injEq, beq_iff_eq] at hk
      simp [hk]
    | inr p => rw [hτ] at hk; cases hk

theorem pull_eq (τ : Subst n) (P : Pattern n) :
    (toLit τ).pull P.fixed = negate (substClause τ (clauseOf P)) := by
  ext ⟨y, c⟩
  simp only [LitSubst.pull, Finset.mem_biUnion, mem_negate, mem_substClause, mem_clauseOf]
  constructor
  · rintro ⟨⟨i, b⟩, hib, hy⟩
    refine ⟨(i, !b), by simpa [Lit.neg] using hib, ?_⟩
    simp only [toLit] at hy
    simp only [substLit]
    cases hτ : τ i with
    | inl c' => rw [hτ] at hy; simp [LitSubst.litPull] at hy
    | inr p =>
      rw [hτ] at hy
      simp only [LitSubst.litPull, Finset.mem_singleton, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      obtain ⟨z, g⟩ := p
      cases b <;> cases g <;> simp [Lit.neg]
  · rintro ⟨⟨i, b⟩, hib, hy⟩
    refine ⟨(i, !b), hib, ?_⟩
    simp only [substLit] at hy
    simp only [toLit]
    cases hτ : τ i with
    | inl c' => rw [hτ] at hy; cases hy
    | inr p =>
      rw [hτ] at hy
      obtain ⟨z, g⟩ := p
      simp only [Sum.inr.injEq, Lit.neg, Prod.mk.injEq] at hy
      obtain ⟨rfl, h2⟩ := hy
      simp only [LitSubst.litPull, Finset.mem_singleton, Prod.mk.injEq, true_and]
      revert h2
      cases b <;> cases g <;> cases c <;> simp

theorem sr_bridge {Γ : CNF n} {A : Pattern n} {τ : Subst n} (h : PermissiveWitness Γ
    (clauseOf A) τ) :
    SRCheck (pats Γ) A (toLit τ) := by
  intro P hP
  have hD : clauseOf P ∈ insert (clauseOf A) Γ := by
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_pats.mp hP)
  rw [kills_iff, pull_eq]
  rcases h _ hD with (h1 | ⟨y, ht, hf⟩) | hu
  · exact Or.inl h1
  · exact Or.inr (.clash y (Finset.mem_union_right _ (mem_negate.mpr hf))
      (Finset.mem_union_right _ (mem_negate.mpr ht)))
  · right
    rw [Finset.union_assoc, units_union] at hu
    have h' := propagate_bridge (up_iff_propagate.mp hu)
    have e : negate (clauseOf A) = A.fixed := negate_negate _
    rwa [Finset.union_empty, e] at h'

/-! ### Buss and Thapen's form of the rule implies the permissive form -/

theorem restrict_falsifier {Γ : CNF n} {C Q : Clause n} (hQ : Q ∈ restrict (falsifier C) Γ) :
    ∃ P ∈ Γ, Q ⊆ P ∧ ∀ l ∈ P, l ∉ Q → l.neg ∈ negate C := by
  classical
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨hPΓ, hns⟩ := Finset.mem_filter.mp hP
  have hval : ∀ l ∈ P, l ∈ C ∨ substLit (falsifier C) l = .inr l := by
    rintro ⟨x, b⟩ hl
    by_cases h1 : (x, true) ∈ C
    · cases b
      · exact absurd (Or.inl ⟨(x, false), hl, by simp [substLit, falsifier, h1]⟩) hns
      · exact Or.inl h1
    · by_cases h2 : (x, false) ∈ C
      · cases b
        · exact Or.inl h2
        · exact absurd (Or.inl ⟨(x, true), hl, by simp [substLit, falsifier, h1, h2]⟩) hns
      · right
        cases b <;> simp [substLit, falsifier, h1, h2]
  refine ⟨P, hPΓ, fun p hp => ?_, fun l hl hlQ => ?_⟩
  · obtain ⟨l, hl, hlp⟩ := mem_substClause.mp hp
    rcases hval l hl with hC | hr
    · exfalso
      obtain ⟨x, b⟩ := l
      by_cases h1 : (x, true) ∈ C
      · simp [substLit, falsifier, h1] at hlp
      · by_cases h2 : (x, false) ∈ C
        · simp [substLit, falsifier, h1, h2] at hlp
        · cases b
          · exact h2 hC
          · exact h1 hC
    · rw [hr] at hlp
      obtain rfl := Sum.inr.inj hlp
      exact hl
  · rcases hval l hl with hC | hr
    · rw [mem_negate, neg_neg]
      exact hC
    · exact absurd (mem_substClause.mpr ⟨l, hl, hr⟩) hlQ

/-- Buss and Thapen's Lemma 1.5, the direction used: `Γ|α ∧ s ⊢₁ ⊥` implies `Γ ∧ α ∧ s ⊢₁ ⊥`. -/
theorem propagate_of_restrict {Γ Δ : CNF n} {c s : Finset (Lit n)}
    (key : ∀ Q ∈ Δ, ∃ P ∈ Γ, Q ⊆ P ∧ ∀ l ∈ P, l ∉ Q → l.neg ∈ c) {a : Finset (Lit n)}
    (h : Propagate (Δ ∪ units s) a) : Propagate (Γ ∪ units c ∪ units s) (c ∪ a) := by
  induction h with
  | @conflict a Q hQ hall =>
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨P, hP, -, hPQ⟩ := key Q hQ
      refine .conflict (Finset.mem_union_left _ (Finset.mem_union_left _ hP)) fun l hl => ?_
      by_cases hlQ : l ∈ Q
      · exact Finset.mem_union_right _ (hall l hlQ)
      · exact Finset.mem_union_left _ (hPQ l hl hlQ)
    · exact .conflict (Finset.mem_union_right _ hQ) fun l hl =>
        Finset.mem_union_right _ (hall l hl)
  | @unit a Q l hQ hl hall _ ih =>
    rw [Finset.union_insert] at ih
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨P, hP, hQP, hPQ⟩ := key Q hQ
      refine .unit l (Finset.mem_union_left _ (Finset.mem_union_left _ hP)) (hQP hl)
        (fun l' hl' hne => ?_) ih
      by_cases hlQ : l' ∈ Q
      · exact Finset.mem_union_right _ (hall l' hlQ hne)
      · exact Finset.mem_union_left _ (hPQ l' hl' hlQ)
    · exact .unit l (Finset.mem_union_right _ hQ) hl
        (fun l' hl' hne => Finset.mem_union_right _ (hall l' hl' hne)) ih

/-- **Buss and Thapen's Definition 1.13 implies the permissive form of the rule.** -/
theorem srLiteral_sr {Γ : CNF n} {C : Clause n} {τ : Subst n} (h : Witness Γ C τ) :
    PermissiveWitness Γ C τ := by
  rw [witness_iff_propagate] at h
  intro D hD
  rcases Finset.mem_insert.mp hD with rfl | hD
  · exact Or.inl h.1
  · rcases h.2 D hD with hs | hu
    · exact Or.inl hs
    · right
      have h' := propagate_of_restrict (Γ := Γ) (c := negate C)
        (fun Q hQ => restrict_falsifier hQ) hu
      rw [Finset.union_empty] at h'
      refine up_iff_propagate.mpr
        (Propagate.absorb (negate C) (fun l hl => ?_) (a := ∅) (by rwa [Finset.union_empty]))
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩))

/-! ### Partial assignments as witnesses -/

/-- `τ ⊨ C_P` for a partial assignment `τ` given as a face. -/
def tSat (τ P : Pattern n) : Prop := ∃ ib ∈ P.fixed, (ib.1, !ib.2) ∈ τ.fixed

/-- `¬(C_P|τ)`: the settings of `P` on the variables that `τ` leaves free. -/
def negReduct (τ P : Pattern n) : Finset (Fin n × Bool) :=
  P.fixed.filter fun ib => (ib.1, true) ∉ τ.fixed ∧ (ib.1, false) ∉ τ.fixed

theorem kills_ofPattern_iff (τ P : Pattern n) :
    (LitSubst.ofPattern τ).Kills P.fixed ↔ tSat τ P := by
  constructor
  · rintro ⟨⟨i, b⟩, hib, hk⟩
    refine ⟨(i, b), hib, ?_⟩
    simp only [LitSubst.ofPattern] at hk
    split_ifs at hk with h1 h2 <;> simp_all
  · rintro ⟨⟨i, b⟩, hib, hk⟩
    refine ⟨(i, b), hib, ?_⟩
    have hc := τ.consistent i
    cases b <;> simp_all [LitSubst.ofPattern]

theorem pull_ofPattern_eq (τ P : Pattern n) :
    (LitSubst.ofPattern τ).pull P.fixed = negReduct τ P := by
  classical
  ext ⟨j, c⟩
  simp only [LitSubst.pull, negReduct, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨⟨i, b⟩, hib, hj⟩
    by_cases h1 : (i, true) ∈ τ.fixed
    · simp [LitSubst.ofPattern, h1, LitSubst.litPull] at hj
    by_cases h2 : (i, false) ∈ τ.fixed
    · simp [LitSubst.ofPattern, h1, h2, LitSubst.litPull] at hj
    simp [LitSubst.ofPattern, h1, h2, LitSubst.litPull] at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact ⟨hib, h1, h2⟩
  · rintro ⟨hjc, h1, h2⟩
    exact ⟨(j, c), hjc, by simp [LitSubst.ofPattern, h1, h2, LitSubst.litPull]⟩

def cls : System → Pattern n → LitSubst n → Prop
  | .SR => fun _ _ => True
  | .PR => fun _ σ => PRWidthAtMost n σ
  | .SPR => SPRWitness

theorem cls_empty (S : System) (A : Pattern n) :
    cls S A (LitSubst.ofPattern (Pattern.empty n)) := by
  cases S
  · trivial
  · exact ⟨Pattern.empty n, by simp [Pattern.width, Pattern.empty], rfl⟩
  · exact ⟨Pattern.empty n, by simp [Pattern.width, Pattern.empty], rfl⟩

/-- A partial assignment of at most the width of the line is a witness in every system. -/
theorem cls_of_width {S : System} {A ω : Pattern n} (h : ω.width ≤ A.width) :
    cls S A (LitSubst.ofPattern ω) := by
  cases S
  · trivial
  · exact ⟨ω, ω.width_le, rfl⟩
  · exact ⟨ω, h, rfl⟩

/-- The face of a partial assignment: the settings it makes. -/
def asgPat (τ : Subst n) : Pattern n where
  fixed := (Finset.univ : Finset (Lit n)).filter fun l => τ l.1 = .inl l.2
  consistent x hx := by
    have h1 := (Finset.mem_filter.mp hx.1).2
    have h2 := (Finset.mem_filter.mp hx.2).2
    simp only at h1 h2
    rw [h1] at h2
    cases h2

theorem mem_asgPat {τ : Subst n} {l : Lit n} : l ∈ (asgPat τ).fixed ↔ τ l.1 = .inl l.2 := by
  simp [asgPat]

theorem toLit_eq_ofPattern {τ : Subst n} (h : IsAssignment τ) :
    toLit τ = LitSubst.ofPattern (asgPat τ) := by
  funext i
  rcases h i with ⟨c, hc⟩ | hi
  · cases c <;> simp [toLit, LitSubst.ofPattern, mem_asgPat, hc]
  · simp [toLit, LitSubst.ofPattern, mem_asgPat, hi]

/-- A face that only fixes variables of `U` has width at most `|U|`. -/
theorem width_le_card {ω : Pattern n} {U : Finset (Fin n)} (h : ∀ ib ∈ ω.fixed, ib.1 ∈ U) :
    ω.width ≤ U.card := by
  classical
  refine Finset.card_le_card_of_injOn Prod.fst (fun ib hib => h ib hib) ?_
  rintro ⟨i, b⟩ hib ⟨j, c⟩ hjc (hij : i = j)
  subst hij
  have hc := ω.consistent i
  have hib' : (i, b) ∈ ω.fixed := hib
  have hjc' : (i, c) ∈ ω.fixed := hjc
  cases b <;> cases c <;> simp_all

theorem witness_cls {S : System} {A : Pattern n} {τ : Subst n}
    (h : allowedWitness S (clauseOf A) τ) : cls S A (toLit τ) := by
  classical
  cases S
  · trivial
  · exact ⟨asgPat τ, (asgPat τ).width_le, toLit_eq_ofPattern h⟩
  · refine ⟨asgPat τ, ?_, toLit_eq_ofPattern h.1⟩
    refine (width_le_card (U := A.fixed.image Prod.fst) fun ib hib => ?_).trans
      Finset.card_image_le
    obtain ⟨b, hb⟩ := (h.2 ib.1).mp ⟨ib.2, mem_asgPat.mp hib⟩
    exact Finset.mem_image.mpr ⟨_, mem_clauseOf.mp hb, rfl⟩

/-- **RUP is the checked rule with the empty partial assignment.** -/
theorem rup_check {Γ : CNF n} {A : Pattern n} (h : RUP Γ (clauseOf A)) :
    SRCheck (pats Γ) A (LitSubst.ofPattern (Pattern.empty n)) := by
  classical
  have hu : UnitRefutable (pats Γ) A.fixed := by
    have h' := rup_bridge h
    rwa [clauseOf, negate_negate] at h'
  intro P hP
  right
  rw [pull_ofPattern_eq]
  have e : negReduct (Pattern.empty n) P = P.fixed := by
    ext
    simp [negReduct, Pattern.empty]
  rw [e]
  rcases Finset.mem_insert.mp hP with rfl | hP
  · simpa using hu
  · exact .conflict hP Finset.subset_union_right

/-- **RAT is the checked rule with the assignment `α` flipped at `p`** (Buss and Thapen, Theorem
1.10), a
partial assignment on the variables of the line. -/
theorem rat_check {Γ : CNF n} {A : Pattern n} (h : ∃ p, RATon Γ (clauseOf A) p) :
    ∃ ω : Pattern n, ω.width ≤ A.width ∧ SRCheck (pats Γ) A (LitSubst.ofPattern ω) := by
  classical
  obtain ⟨p, hp, hrat⟩ := h
  have hq : p.neg ∈ A.fixed := mem_clauseOf.mp hp
  have hpA : p ∉ A.fixed := by
    intro hpA
    obtain ⟨x, b⟩ := p
    cases b
    · exact A.consistent x ⟨hq, hpA⟩
    · exact A.consistent x ⟨hpA, hq⟩
  let ω : Pattern n :=
    { fixed := insert p (A.fixed.erase p.neg)
      consistent := by
        rintro x ⟨h1, h2⟩
        rw [Finset.mem_insert, Finset.mem_erase] at h1 h2
        rcases h1 with h1 | ⟨n1, h1⟩
        · rcases h2 with h2 | ⟨n2, -⟩
          · rw [← h1] at h2
            cases h2
          · exact n2 (by rw [← h1]; rfl)
        · rcases h2 with h2 | ⟨-, h2⟩
          · exact n1 (by rw [← h2]; rfl)
          · exact A.consistent x ⟨h1, h2⟩ }
  have hω : ∀ ib, ib ∈ ω.fixed ↔ ib = p ∨ (ib ≠ p.neg ∧ ib ∈ A.fixed) := fun ib => by
    change ib ∈ insert p (A.fixed.erase p.neg) ↔ _
    rw [Finset.mem_insert, Finset.mem_erase]
  refine ⟨ω, ?_, ?_⟩
  · change (insert p (A.fixed.erase p.neg)).card ≤ A.fixed.card
    have h1 := Finset.card_insert_le p (A.fixed.erase p.neg)
    have h2 := Finset.card_erase_of_mem hq
    have h3 := Finset.card_pos.mpr ⟨_, hq⟩
    omega
  · intro P hP
    rw [kills_ofPattern_iff, pull_ofPattern_eq]
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact Or.inl ⟨p.neg, hq, (hω _).mpr (Or.inl (neg_neg p))⟩
    by_cases hs : tSat ω P
    · exact Or.inl hs
    right
    -- a setting of `P` other than `p` is a setting of `A` or is left free by `ω`
    have key : ∀ ib ∈ P.fixed, ib ≠ p → ib ∈ A.fixed ∪ negReduct ω P := by
      intro ib hib hne
      by_cases hfree : (ib.1, true) ∉ ω.fixed ∧ (ib.1, false) ∉ ω.fixed
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hib, hfree⟩)
      · have hnot : (ib.1, !ib.2) ∉ ω.fixed := fun hmem => hs ⟨ib, hib, hmem⟩
        have hor : (ib.1, true) ∈ ω.fixed ∨ (ib.1, false) ∈ ω.fixed := by
          by_contra hcon
          exact hfree ⟨fun h => hcon (Or.inl h), fun h => hcon (Or.inr h)⟩
        have hmem : ib ∈ ω.fixed := by
          obtain ⟨i, b⟩ := ib
          cases b
          · rcases hor with h | h
            · exact absurd h hnot
            · exact h
          · rcases hor with h | h
            · exact h
            · exact absurd h hnot
        rcases (hω ib).mp hmem with e | ⟨-, hA⟩
        · exact absurd e hne
        · exact Finset.mem_union_left _ hA
    by_cases hpP : p ∈ P.fixed
    · have hsub : A.fixed ∪ P.fixed.erase p ⊆ A.fixed ∪ negReduct ω P := by
        intro ib hib
        rcases Finset.mem_union.mp hib with hA | hE
        · exact Finset.mem_union_left _ hA
        · exact key ib (Finset.mem_of_mem_erase hE) (Finset.ne_of_mem_erase hE)
      have hD : p.neg ∈ clauseOf P := mem_clauseOf.mpr (by rwa [neg_neg])
      have hmem : ∀ l : Lit n, l.neg ∈ clauseOf A ∪ (clauseOf P).erase p.neg →
          l ∈ A.fixed ∪ P.fixed.erase p := by
        intro l hl
        rcases Finset.mem_union.mp hl with hl | hl
        · exact Finset.mem_union_left _ (by simpa [neg_neg] using mem_clauseOf.mp hl)
        · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
          · rintro rfl
            exact Finset.ne_of_mem_erase hl rfl
          · simpa [neg_neg] using mem_clauseOf.mp (Finset.mem_of_mem_erase hl)
      refine UnitRefutable.superset ?_ hsub
      rcases hrat _ (mem_pats.mp hP) hD with ⟨x, h1, h2⟩ | hr
      · have hsub' : (clauseOf A).erase p ∪ (clauseOf P).erase p.neg ⊆
            clauseOf A ∪ (clauseOf P).erase p.neg :=
          Finset.union_subset_union (Finset.erase_subset _ _) le_rfl
        exact .clash x (hmem (x, true) (hsub' h2)) (hmem (x, false) (hsub' h1))
      · exact (rup_bridge hr).superset fun l hl => hmem l (mem_negate.mp hl)
    · exact .conflict hP fun ib hib => key ib hib fun e => hpP (e ▸ hib)

/-! ### Derivations -/

theorem inference_bridge {S : System} {Γ : CNF n} {A : Pattern n}
    (h : SystemStep S Γ (clauseOf A)) : ∃ σ, cls S A σ ∧ SRCheck (pats Γ) A σ := by
  rcases h with h | h | ⟨τ, hW, h | h⟩
  · exact ⟨_, cls_empty S A, rup_check h⟩
  · obtain ⟨ω, hω, hc⟩ := rat_check h
    exact ⟨_, cls_of_width hω, hc⟩
  · exact ⟨_, witness_cls hW, sr_bridge h⟩
  · exact ⟨_, witness_cls hW, sr_bridge (srLiteral_sr h)⟩

theorem derivation_bridge {S : System} {F : CNF n} {L : List (Clause n)}
    (h : SystemDerivation S F L) : LineCheckedBy (cls S) (pats F) (patList L) := by
  induction h with
  | nil => exact .nil
  | @step C L _ hinf ih =>
    by_cases ht : Taut C
    · rwa [patList_cons_of_tautology L ht]
    · rw [patList_cons L ht]
      have hinf' : SystemStep S (F ∪ L.toFinset) (clauseOf (patOf C ht)) := by
        rwa [clauseOf_patOf]
      obtain ⟨σ, h1, h2⟩ := inference_bridge hinf'
      rw [pats_union_toFinset] at h2
      exact .subst σ h1 ih h2

theorem lowerBound_transfer {S : System} {F : CNF n} {B c : ℕ}
    (h : ∀ L' : List (Pattern n), LineCheckedBy (cls S) (pats F) L' →
      RedundancyRefutes (pats F) L' → B ≤ c * L'.length)
    (L : List (Clause n)) (hL : SystemRefutation S F L) : B ≤ c * L.length := by
  have href : RedundancyRefutes (pats F) (patList L) := by
    unfold RedundancyRefutes
    rw [← pats_union_toFinset, mem_pats, clauseOf_empty]
    exact hL.2
  exact (h _ (derivation_bridge hL.1) href).trans (Nat.mul_le_mul_left c (length_patList_le L))

/-! ### Refutations exist -/

/-- A clause containing a clause of `Γ`, or containing a resolvent of two clauses of `Γ`, is
RUP: resolution with weakening. -/
def WeakResolves (Γ : CNF n) (A : Clause n) : Prop :=
  (∃ C ∈ Γ, C ⊆ A) ∨ ∃ x : Fin n, ∃ C₀ ∈ Γ, ∃ C₁ ∈ Γ,
    C₀ ⊆ insert (x, true) A ∧ C₁ ⊆ insert (x, false) A

/-- A resolution inference with weakening is RUP. -/
theorem rup_of_weakResolves {Γ : CNF n} {A : Clause n} (h : WeakResolves Γ A) : RUP Γ A := by
  classical
  have hunit : ∀ l ∈ negate A, ({l} : Clause n) ∈ Γ ∪ units (negate A) := fun l hl =>
    Finset.mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩)
  refine rup_iff_propagate.mpr (Propagate.absorb (negate A) hunit (a := ∅) ?_)
  rw [Finset.union_empty]
  rcases h with ⟨C, hC, hCA⟩ | ⟨x, C₀, hC₀, C₁, hC₁, h₀, h₁⟩
  · exact .conflict (Finset.mem_union_left _ hC) fun l hl =>
      mem_negate.mpr (by rw [neg_neg]; exact hCA hl)
  · have hfalse : ∀ l ∈ A, l.neg ∈ negate A := fun l hl => mem_negate.mpr (by rwa [neg_neg])
    by_cases hx : (x, true) ∈ C₀
    · refine .unit (x, true) (Finset.mem_union_left _ hC₀) hx (fun l' hl' hne => ?_) ?_
      · rcases Finset.mem_insert.mp (h₀ hl') with e | hA
        · exact absurd e hne
        · exact hfalse l' hA
      · refine .conflict (Finset.mem_union_left _ hC₁) fun l hl => ?_
        rcases Finset.mem_insert.mp (h₁ hl) with e | hA
        · rw [e]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hfalse l hA)
    · refine .conflict (Finset.mem_union_left _ hC₀) fun l hl => ?_
      rcases Finset.mem_insert.mp (h₀ hl) with e | hA
      · exact absurd (e ▸ hl) hx
      · exact hfalse l hA

end Redundancy.Clausal
