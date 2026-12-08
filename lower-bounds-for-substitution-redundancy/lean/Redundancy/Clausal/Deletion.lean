import Redundancy.Deletion.XorEasyWithDeletion
import Redundancy.Clausal.ParitySystems

/-!
# Refutations with deletion on clauses

A RAT step is an SPR step with the witness `α` flipped at the pivot (Buss and Thapen, Theorem 1.10);
deletions of faces and of clauses correspond; and the library's runs with deletion and one-literal
witnesses give refutations in the sense of Buss and Thapen. Used for Theorems 3, 6 and 7.
-/

namespace Redundancy.Clausal

open Redundancy.XorRigidity Redundancy.XorExpansion Redundancy.DeletionLemmas

variable {n : ℕ}

theorem propagate_of_unitRefutable {Γ : CNF n} {s : Finset (Lit n)}
    (h : UnitRefutable (pats Γ) s) :
    (∃ i, (i, true) ∈ s ∧ (i, false) ∈ s) ∨ Propagate Γ s := by
  induction h with
  | conflict hB hsub =>
    exact Or.inr (.conflict (mem_pats.mp hB) fun l hl => hsub (mem_clauseOf.mp hl))
  | clash i ht hf => exact Or.inl ⟨i, ht, hf⟩
  | @unit s B i b hB hsub _ ih =>
    have hconf : B.fixed ⊆ s → Propagate Γ s := fun h =>
      .conflict (mem_pats.mp hB) fun l hl => h (mem_clauseOf.mp hl)
    rcases ih with ⟨j, ht, hf⟩ | hp
    · rcases Finset.mem_insert.mp ht with e1 | ht'
      · rcases Finset.mem_insert.mp hf with e2 | hf'
        · exact absurd (e1.trans e2.symm) (by simp)
        · -- `(i, !b) = (j, true)`, so `(i, b) = (j, false) ∈ s`
          have hb : (i, b) ∈ s := by
            obtain ⟨rfl, hb⟩ := Prod.mk.inj e1
            have : b = false := by cases b <;> simp_all
            rw [this]; exact hf'
          right; refine hconf fun x hx => ?_
          rcases Finset.mem_insert.mp (hsub hx) with e | hx
          · rw [e]; exact hb
          · exact hx
      · rcases Finset.mem_insert.mp hf with e2 | hf'
        · have hb : (i, b) ∈ s := by
            obtain ⟨rfl, hb⟩ := Prod.mk.inj e2
            have : b = true := by cases b <;> simp_all
            rw [this]; exact ht'
          right; refine hconf fun x hx => ?_
          rcases Finset.mem_insert.mp (hsub hx) with e | hx
          · rw [e]; exact hb
          · exact hx
        · exact Or.inl ⟨j, ht', hf'⟩
    · right
      by_cases hib : (i, b) ∈ B.fixed
      · refine .unit (i, !b) (mem_pats.mp hB) (mem_clauseOf.mpr (by simpa [Lit.neg] using hib))
          (fun l' hl' hne => ?_) hp
        rcases Finset.mem_insert.mp (hsub (mem_clauseOf.mp hl')) with e | hx
        · exact absurd (by rw [← neg_neg l', e]; rfl) hne
        · exact hx
      · refine hconf fun x hx => ?_
        rcases Finset.mem_insert.mp (hsub hx) with e | hx'
        · exact absurd (e ▸ hx) hib
        · exact hx'

theorem rup_of_unitRefutable {Γ : CNF n} {D : Clause n} (hD : ¬ Taut D)
    (h : UnitRefutable (pats Γ) (negate D)) : RUP Γ D := by
  rcases propagate_of_unitRefutable h with ⟨i, ht, hf⟩ | hp
  · exact absurd ⟨i, by simpa [mem_negate, Lit.neg] using hf,
      by simpa [mem_negate, Lit.neg] using ht⟩ hD
  · have hunit : ∀ l ∈ negate D, ({l} : Clause n) ∈ Γ ∪ units (negate D) := fun l hl =>
      Finset.mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩)
    refine rup_iff_propagate.mpr (Propagate.absorb (negate D) hunit (a := ∅) ?_)
    rw [Finset.union_empty]
    exact hp.mono Finset.subset_union_left le_rfl

theorem del_pats_image (G : Finset (Pattern n)) : pats (G.image clauseOf) = G := by
  ext P
  rw [mem_pats]
  exact clauseOf_injective.mem_finset_image

/-! ### Literals under the partial assignment `C̄` -/

/-- A literal on a variable of `C` is in `C` or has its negation in `C`. -/
theorem del_mem_or_neg_mem {C : Clause n} {l : Lit n} {b : Bool} (h : (l.1, b) ∈ C) :
    l ∈ C ∨ l.neg ∈ C := by
  obtain ⟨x, c⟩ := l
  cases b <;> cases c <;> simp_all [Lit.neg]

theorem substLit_falsifier_mem {C : Clause n} (hC : ¬ Taut C) {l : Lit n} (hl : l ∈ C) :
    substLit (falsifier C) l = .inl false := by
  obtain ⟨x, c⟩ := l
  cases c
  · have : (x, true) ∉ C := fun h => hC ⟨x, h, hl⟩
    simp [substLit, falsifier, this, hl]
  · simp [substLit, falsifier, hl]

theorem substLit_falsifier_neg {C : Clause n} (hC : ¬ Taut C) {l : Lit n} (hl : l.neg ∈ C) :
    substLit (falsifier C) l = .inl true := by
  obtain ⟨x, c⟩ := l
  cases c
  · simp only [Lit.neg, Bool.not_false] at hl
    simp [substLit, falsifier, hl]
  · simp only [Lit.neg, Bool.not_true] at hl
    have : (x, true) ∉ C := fun h => hC ⟨x, h, hl⟩
    simp [substLit, falsifier, this, hl]

/-- A variable not in `C`. -/
def FreeOf (C : Clause n) (l : Lit n) : Prop := ∀ b, (l.1, b) ∉ C

theorem substLit_falsifier_free {C : Clause n} {l : Lit n} (h : FreeOf C l) :
    substLit (falsifier C) l = .inr l := by
  obtain ⟨x, c⟩ := l
  have h1 := h true
  have h2 := h false
  cases c <;> simp_all [substLit, falsifier]

theorem freeOf_of {C : Clause n} {l : Lit n} (h1 : l ∉ C) (h2 : l.neg ∉ C) : FreeOf C l :=
  fun _ hb => (del_mem_or_neg_mem hb).elim h1 h2

theorem not_mem_of_freeOf {C : Clause n} {l : Lit n} (h : FreeOf C l) : l ∉ C := h l.2

/-- What is left of a clause under `C̄`: its literals on variables outside `C`. -/
theorem mem_substClause_falsifier {C : Clause n} (hC : ¬ Taut C) {K : Clause n}
    {l : Lit n} : l ∈ substClause (falsifier C) K ↔ l ∈ K ∧ FreeOf C l := by
  rw [mem_substClause]
  constructor
  · rintro ⟨l', hl', he⟩
    by_cases h1 : l' ∈ C
    · rw [substLit_falsifier_mem hC h1] at he; cases he
    by_cases h2 : l'.neg ∈ C
    · rw [substLit_falsifier_neg hC h2] at he; cases he
    rw [substLit_falsifier_free (freeOf_of h1 h2)] at he
    cases he
    exact ⟨hl', freeOf_of h1 h2⟩
  · rintro ⟨hl, hf⟩
    exact ⟨l, hl, substLit_falsifier_free hf⟩

theorem del_not_tautology_of_subset {K K' : Clause n} (h : K' ⊆ K) (hK : ¬ Taut K) :
    ¬ Taut K' := fun ⟨x, h1, h2⟩ => hK ⟨x, h h1, h h2⟩

/-- A clause that is not a tautology is not satisfied by `C̄` unless one of its literals has its
negation in `C`. -/
theorem not_substSat_falsifier {C : Clause n} (hC : ¬ Taut C) {K : Clause n}
    (hK : ¬ Taut K) (h : ∀ l ∈ K, l.neg ∉ C) : ¬ SubstSat (falsifier C) K := by
  rintro (⟨l, hl, he⟩ | ht)
  · by_cases h1 : l ∈ C
    · rw [substLit_falsifier_mem hC h1] at he; cases he
    · rw [substLit_falsifier_free (freeOf_of h1 (h l hl))] at he; cases he
  · exact del_not_tautology_of_subset (fun l hl => ((mem_substClause_falsifier hC).mp hl).1) hK ht

theorem del_mem_restrict {τ : Subst n} {Δ : CNF n} {K : Clause n} (hK : K ∈ Δ)
    (h : ¬ SubstSat τ K) : substClause τ K ∈ restrict τ Δ := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hK, h⟩)

theorem del_mem_negate_iff_neg {C : Clause n} {l : Lit n} : l.neg ∈ negate C ↔ l ∈ C := by
  rw [mem_negate, neg_neg]

/-! ### Buss and Thapen's Fact 1.3 for the partial assignment `C̄` -/

/-- **Restricting a propagation by `α = C̄`** (Buss and Thapen, Fact 1.3). If `Δ` has no
tautological clause
and propagation from the settings `a` reaches a conflict, then either `a` sets a literal of `C`
(which `α` makes false), or propagation on `Δ|α` from the settings of `a` that `α` does not make
true reaches a conflict. -/
theorem propagate_restrict {C : Clause n} (hC : ¬ Taut C) {Δ : CNF n}
    (hΔ : ∀ K ∈ Δ, ¬ Taut K) {a : Finset (Lit n)} (h : Propagate Δ a) :
    (∃ l ∈ a, l ∈ C) ∨ Propagate (restrict (falsifier C) Δ) (a \ negate C) := by
  classical
  induction h with
  | @conflict a K hK hall =>
    by_cases hsat : ∃ l ∈ K, l.neg ∈ C
    · obtain ⟨l, hl, hlC⟩ := hsat
      exact Or.inl ⟨l.neg, hall l hl, hlC⟩
    · push Not at hsat
      refine Or.inr (.conflict (del_mem_restrict hK (not_substSat_falsifier hC (hΔ K hK) hsat))
        fun l hl => ?_)
      obtain ⟨hlK, hf⟩ := (mem_substClause_falsifier hC).mp hl
      exact Finset.mem_sdiff.mpr ⟨hall l hlK, fun h => not_mem_of_freeOf hf
        (del_mem_negate_iff_neg.mp h)⟩
  | @unit a K l hK hlK hoth _ ih =>
    by_cases hsat : ∃ l'' ∈ K, l'' ≠ l ∧ l''.neg ∈ C
    · obtain ⟨l'', hl'', hne, hC''⟩ := hsat
      exact Or.inl ⟨l''.neg, hoth l'' hl'' hne, hC''⟩
    push Not at hsat
    by_cases h1 : l.neg ∈ C
    · rcases ih with ⟨x, hx, hxC⟩ | hp
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact absurd ⟨x.1, by cases x with | mk y c => cases c <;> simp_all [Lit.neg],
            by cases x with | mk y c => cases c <;> simp_all [Lit.neg]⟩ hC
        · exact Or.inl ⟨x, hx, hxC⟩
      · right
        rwa [Finset.insert_sdiff_of_mem _ (mem_negate.mpr h1)] at hp
    have hKsat : ¬ SubstSat (falsifier C) K := not_substSat_falsifier hC (hΔ K hK)
      fun l'' hl'' => if e : l'' = l then e ▸ h1 else hsat l'' hl'' e
    have hrest := del_mem_restrict hK hKsat
    by_cases h2 : l ∈ C
    · refine Or.inr (.conflict hrest fun l' hl' => ?_)
      obtain ⟨hl'K, hf⟩ := (mem_substClause_falsifier hC).mp hl'
      have hne : l' ≠ l := fun e => not_mem_of_freeOf hf (e ▸ h2)
      exact Finset.mem_sdiff.mpr ⟨hoth l' hl'K hne, fun h => not_mem_of_freeOf hf
        (del_mem_negate_iff_neg.mp h)⟩
    have hf : FreeOf C l := freeOf_of h2 h1
    rcases ih with ⟨x, hx, hxC⟩ | hp
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact absurd hxC h2
      · exact Or.inl ⟨x, hx, hxC⟩
    · right
      rw [Finset.insert_sdiff_of_notMem _ (fun h => h1 (mem_negate.mp h))] at hp
      refine .unit l hrest ((mem_substClause_falsifier hC).mpr ⟨hlK, hf⟩)
        (fun l' hl' hne => ?_) hp
      obtain ⟨hl'K, hf'⟩ := (mem_substClause_falsifier hC).mp hl'
      exact Finset.mem_sdiff.mpr ⟨hoth l' hl'K hne, fun h => not_mem_of_freeOf hf'
        (del_mem_negate_iff_neg.mp h)⟩

/-! ### Buss and Thapen's Theorem 1.10: RAT is SPR with the standard witness -/

/-- **The standard RAT witness**: `α = C̄` with the pivot `p` flipped, i.e. `τ(p) = 1`. -/
def ratWit (C : Clause n) (p : Lit n) : Subst n := fun x =>
  if x = p.1 then .inl p.2 else falsifier C x

theorem substLit_ratWit_of_ne {C : Clause n} {p l : Lit n} (h : l.1 ≠ p.1) :
    substLit (ratWit C p) l = substLit (falsifier C) l := by
  simp [substLit, ratWit, h]

theorem substLit_ratWit_pivot (C : Clause n) (p : Lit n) :
    substLit (ratWit C p) p = .inl true := by
  simp [substLit, ratWit]

/-- The standard witness is a partial assignment whose domain is the set of variables of `C`. -/
theorem witness_ratWit {C : Clause n} {p : Lit n} (hp : p ∈ C) :
    allowedWitness .SPR C (ratWit C p) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold ratWit falsifier
    split_ifs <;> simp
  · unfold ratWit falsifier
    constructor
    · intro hc
      split_ifs at hc with h1 h2 h3
      · exact ⟨p.2, h1 ▸ hp⟩
      · exact ⟨true, h2⟩
      · exact ⟨false, h3⟩
      · simp at hc
    · rintro ⟨b, hb⟩
      split_ifs with h1 h2 h3 <;> try simp
      cases b
      · exact h3 hb
      · exact h2 hb

theorem del_same_var {l p : Lit n} (h : l.1 = p.1) : l = p ∨ l = p.neg := by
  obtain ⟨x, c⟩ := l
  obtain ⟨y, d⟩ := p
  simp only at h
  subst h
  cases c <;> cases d <;> simp [Lit.neg]

theorem del_not_tautology_singleton (l : Lit n) : ¬ Taut ({l} : Clause n) := by
  rintro ⟨x, h1, h2⟩
  rw [Finset.mem_singleton] at h1 h2
  rw [← h1] at h2
  cases h2

/-- **Buss and Thapen, Theorem 1.10** (the direction used): if `C` is RAT with respect to `p` and
`Γ`, and
`Γ` has no tautological clause, then `C` is substitution redundant in the form of Buss and Thapen's
Definition 1.13 with the witness `τ = α` with `p` flipped. -/
theorem srLiteral_ratWit {Γ : CNF n} {C : Clause n} (hΓ : ∀ D ∈ Γ, ¬ Taut D)
    (hC : ¬ Taut C) {p : Lit n} (hp : p ∈ C)
    (hrat : ∀ D ∈ Γ, p.neg ∈ D →
      Taut (C.erase p ∪ D.erase p.neg) ∨ RUP Γ (C ∪ D.erase p.neg)) :
    Witness Γ C (ratWit C p) := by
  classical
  rw [witness_iff_propagate]
  refine ⟨Or.inl ⟨p, hp, substLit_ratWit_pivot C p⟩, fun D hD => ?_⟩
  by_cases hs : SubstSat (ratWit C p) D
  · exact Or.inl hs
  right
  have hnp : p ∉ D := fun h => hs (Or.inl ⟨p, h, substLit_ratWit_pivot C p⟩)
  by_cases hpn : p.neg ∈ D
  · -- the literals of `D' = D ∖ p̄` are on other variables
    have hvar : ∀ l ∈ D.erase p.neg, l.1 ≠ p.1 := by
      intro l hl e
      rcases del_same_var e with rfl | rfl
      · exact hnp (Finset.mem_of_mem_erase hl)
      · exact (Finset.mem_erase.mp hl).1 rfl
    have key : ∀ l ∈ D.erase p.neg, l.neg ∉ C := fun l hl hlC =>
      hs (Or.inl ⟨l, Finset.mem_of_mem_erase hl, by
        rw [substLit_ratWit_of_ne (hvar l hl)]; exact substLit_falsifier_neg hC hlC⟩)
    rcases hrat D hD hpn with ⟨x, h1, h2⟩ | hr
    · exfalso
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
      · exact hC ⟨x, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩
      · exact key _ h2 (Finset.mem_of_mem_erase h1)
      · exact key _ h1 (Finset.mem_of_mem_erase h2)
      · exact hΓ D hD ⟨x, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩
    · have hΔ : ∀ K ∈ Γ ∪ units (negate (C ∪ D.erase p.neg)), ¬ Taut K := by
        intro K hK
        rcases Finset.mem_union.mp hK with hK | hK
        · exact hΓ K hK
        · obtain ⟨l, -, rfl⟩ := mem_units.mp hK
          exact del_not_tautology_singleton l
      rcases propagate_restrict hC hΔ (rup_iff_propagate.mp hr) with ⟨l, hl, -⟩ | hp'
      · simp at hl
      rw [Finset.empty_sdiff] at hp'
      refine hp'.mono ?_ le_rfl
      intro K' hK'
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
      obtain ⟨hKΔ, hKs⟩ := Finset.mem_filter.mp hK
      rcases Finset.mem_union.mp hKΔ with hKΓ | hKU
      · exact Finset.mem_union_left _ (del_mem_restrict hKΓ hKs)
      · obtain ⟨l', hl', rfl⟩ := mem_units.mp hKU
        have hl'' := mem_negate.mp hl'
        by_cases hc : l'.neg ∈ C
        · exact absurd (Or.inl ⟨l', Finset.mem_singleton_self _,
            substLit_falsifier_neg hC hc⟩) hKs
        have hd : l'.neg ∈ D.erase p.neg := by
          rcases Finset.mem_union.mp hl'' with h | h
          · exact absurd h hc
          · exact h
        have hc' : l' ∉ C := fun h => key _ hd (by rwa [neg_neg])
        have hf : FreeOf C l' := freeOf_of hc' hc
        have e : substClause (falsifier C) {l'} = {l'} := by
          ext x
          rw [mem_substClause_falsifier hC, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, hf⟩
        rw [e]
        refine Finset.mem_union_right _ (mem_units.mpr ⟨l', mem_negate.mpr ?_, rfl⟩)
        refine mem_substClause.mpr ⟨l'.neg, Finset.mem_of_mem_erase hd, ?_⟩
        rw [substLit_ratWit_of_ne (hvar _ hd), substLit_falsifier_free]
        intro b hb
        exact hf b hb
  · -- `D` has no literal on the variable of `p`: `τ` and `α` agree on it
    have hvar : ∀ l ∈ D, l.1 ≠ p.1 := by
      intro l hl e
      rcases del_same_var e with rfl | rfl
      · exact hnp hl
      · exact hpn hl
    have hagree : ∀ l ∈ D, substLit (ratWit C p) l = substLit (falsifier C) l :=
      fun l hl => substLit_ratWit_of_ne (hvar l hl)
    have he : substClause (ratWit C p) D = substClause (falsifier C) D := by
      ext x
      rw [mem_substClause, mem_substClause]
      exact exists_congr fun l => and_congr_right fun hl => by rw [hagree l hl]
    have hs' : ¬ SubstSat (falsifier C) D := by
      rintro (⟨l, hl, h⟩ | h)
      · exact hs (Or.inl ⟨l, hl, by rw [hagree l hl]; exact h⟩)
      · exact hs (Or.inr (he ▸ h))
    rw [he]
    set E := substClause (falsifier C) D
    have hunit : ∀ l ∈ negate E,
        ({l} : Clause n) ∈ restrict (falsifier C) Γ ∪ units (negate E) := fun l hl =>
      Finset.mem_union_right _ (mem_units.mpr ⟨l, hl, rfl⟩)
    refine Propagate.absorb (negate E) hunit (a := ∅) ?_
    rw [Finset.union_empty]
    exact .conflict (Finset.mem_union_left _ (del_mem_restrict hD hs')) fun l hl =>
      mem_negate.mpr (by rwa [neg_neg])

theorem del_clauseOf_mono {P A : Pattern n} (h : P.Le A) : clauseOf P ⊆ clauseOf A :=
  Finset.image_subset_image h

theorem del_clauseOf_subset_insert {P A : Pattern n} {i : Fin n} {b : Bool}
    (h : P.fixed ⊆ insert (i, b) A.fixed) : clauseOf P ⊆ insert (i, !b) (clauseOf A) := by
  intro l hl
  rcases Finset.mem_insert.mp (h (mem_clauseOf.mp hl)) with e | hA
  · have : l = (i, !b) := by rw [← neg_neg l, e]; rfl
    rw [this]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_clauseOf.mpr hA)

theorem del_rup_of_sieve {G : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep G A) : RUP (G.image clauseOf) (clauseOf A) := by
  refine rup_of_weakResolves ?_
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨_, Finset.mem_image_of_mem _ hP, del_clauseOf_mono hle⟩
  · by_cases ht : (i, true) ∈ A.fixed
    · exact Or.inl ⟨_, Finset.mem_image_of_mem _ hP1,
        del_clauseOf_mono (Pattern.le_of_forall_covers fun v hv => h1 v ⟨hv, hv _ ht⟩)⟩
    · by_cases hf : (i, false) ∈ A.fixed
      · exact Or.inl ⟨_, Finset.mem_image_of_mem _ hP0,
          del_clauseOf_mono (Pattern.le_of_forall_covers fun v hv => h0 v ⟨hv, hv _ hf⟩)⟩
      · have hfree : A.Free i := ⟨ht, hf⟩
        have l0 : P0.Le (A.assign i false hfree) := Pattern.le_of_forall_covers fun v hv =>
          h0 v ((Pattern.assign_covers_iff A i false hfree v).mp hv)
        have l1 : P1.Le (A.assign i true hfree) := Pattern.le_of_forall_covers fun v hv =>
          h1 v ((Pattern.assign_covers_iff A i true hfree v).mp hv)
        exact Or.inr ⟨i, _, Finset.mem_image_of_mem _ hP0, _, Finset.mem_image_of_mem _ hP1,
          del_clauseOf_subset_insert l0, del_clauseOf_subset_insert l1⟩

theorem rat_of_ratCheck {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n}
    (hσ : DelEasy.RatWitness A σ) (h : SRCheck G A σ) : ∃ p, RATon (G.image clauseOf)
      (clauseOf A) p := by
  classical
  obtain ⟨y, b, hy, rfl⟩ := hσ
  have hpA : ((y, b) : Lit n) ∈ clauseOf A := mem_clauseOf.mpr (by simpa [Lit.neg] using hy)
  refine ⟨(y, b), hpA, fun D hD hpD => ?_⟩
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hD
  have hyP : (y, b) ∈ P.fixed := by simpa [Lit.neg] using mem_clauseOf.mp hpD
  rcases h P (Finset.mem_insert_of_mem hP) with ⟨⟨i, c⟩, hic, hk⟩ | hu
  · exfalso
    by_cases hiy : i = y
    · subst hiy
      rw [DelEasy.ofPattern_lit_self] at hk
      have hc : c = !b := by cases b <;> cases c <;> simp_all
      subst hc
      cases b
      · exact P.consistent i ⟨hic, hyP⟩
      · exact P.consistent i ⟨hyP, hic⟩
    · rw [DelEasy.ofPattern_lit_of_ne b hiy] at hk
      cases hk
  · by_cases ht : Taut ((clauseOf A).erase (y, b) ∪ (clauseOf P).erase (Lit.neg (y, b)))
    · exact Or.inl ht
    right
    have hnt : ¬ Taut (clauseOf A ∪ (clauseOf P).erase (Lit.neg (y, b))) := by
      rintro ⟨x, h1, h2⟩
      have hx : x ≠ y := by
        rintro rfl
        -- one of `(x, true)`, `(x, false)` is `(y, !b)`, which is in neither part
        have hbad : ((x, !b) : Lit n) ∉ clauseOf A ∪ (clauseOf P).erase (Lit.neg (x, b)) := by
          intro hm
          rcases Finset.mem_union.mp hm with hm | hm
          · cases b
            · exact not_tautology_clauseOf A ⟨x, hm, hpA⟩
            · exact not_tautology_clauseOf A ⟨x, hpA, hm⟩
          · exact (Finset.mem_erase.mp hm).1 (by simp [Lit.neg])
        cases b
        · exact hbad h1
        · exact hbad h2
      refine ht ⟨x, ?_, ?_⟩
      · rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => hx (congrArg Prod.fst e),
            h⟩)
        · exact Finset.mem_union_right _ h
      · rcases Finset.mem_union.mp h2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => hx (congrArg Prod.fst e),
            h⟩)
        · exact Finset.mem_union_right _ h
    refine rup_of_unitRefutable hnt ?_
    rw [del_pats_image]
    refine hu.superset fun ib hib => ?_
    rw [negate, Finset.image_union]
    rcases Finset.mem_union.mp hib with h | h
    · exact Finset.mem_union_left _ (by rw [← negate, clauseOf, negate_negate]; exact h)
    · obtain ⟨⟨i, c⟩, hic, hm⟩ := Finset.mem_biUnion.mp h
      by_cases hiy : i = y
      · subst hiy
        rw [DelEasy.ofPattern_lit_self] at hm
        simp [LitSubst.litPull] at hm
      · rw [DelEasy.ofPattern_lit_of_ne b hiy] at hm
        simp only [LitSubst.litPull, Bool.xor_false, Finset.mem_singleton] at hm
        subst hm
        refine Finset.mem_union_right _ (mem_negate.mpr (Finset.mem_erase.mpr ⟨?_, ?_⟩))
        · simp [Lit.neg, hiy]
        · exact mem_clauseOf.mpr (by rwa [neg_neg])

/-! ### The separation -/

/-- A system with a trivial kernel reads every variable, so every variable occurs in the CNF of
its 3-XOR system. -/
theorem occurs_of_trivialKernel {m : ℕ} {T : ParityBoard n (Fin m)}
    (hK : NearAutomorphism.TrivialKernel T) (x : Fin n) : Occurs (xorOf T).cnf x := by
  classical
  obtain ⟨u, hu⟩ := hK {x} (Finset.singleton_nonempty x)
  have hx : x ∈ NearAutomorphism.vars T u := by
    by_contra hx
    rw [Finset.inter_singleton_of_notMem hx, Finset.card_empty] at hu
    exact (Nat.not_odd_zero hu)
  set X := xorOf T
  let c : Bool := !(X.rhs u)
  have hC : ({(X.i u, true), (X.j u, true), (X.k u, !c)} : Clause n) ∈ X.cnf := by
    refine Finset.mem_image.mpr ⟨(u, false, false, c), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp [c]
  refine ⟨_, hC, ?_⟩
  simp only [NearAutomorphism.vars, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨true, by simp [X, xorOf]⟩
  · exact ⟨true, by simp [X, xorOf]⟩
  · exact ⟨!c, by simp [X, xorOf]⟩

end Redundancy.Clausal
