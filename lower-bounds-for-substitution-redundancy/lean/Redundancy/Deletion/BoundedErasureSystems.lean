import Redundancy.Deletion.DRATBudget
import Redundancy.Deletion.KeepInputSystems

/-!
# Deletion of boundedly many input clauses, in Buss and Thapen's systems

A refutation with deletion in the sense of Buss and Thapen is a derivation of the library that
records the deleted input clauses, addition for addition. Serves Theorem 3(c).
-/

/-! ## DSR⁻ of Buss–Thapen with one deleted input clause

* `inputDeleted base E`: the clauses of the input that some step of `E` deletes.
* `delBud_of_dRefutationOf`: a refutation with deletion of Buss and Thapen is a `Cnf.DelBud`
  derivation,
  addition for addition, whose recorded erased set lies in `inputDeleted`. -/

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Finset Filter

variable {n : ℕ}

open Classical in
/-- The clauses of the input (as faces) that some step of `E` deletes. -/
noncomputable def inputDeleted (base : Finset (Pattern n)) (E : List (DStep n)) :
    Finset (Pattern n) :=
  base.filter fun P => DStep.del (clauseOf P) ∈ E

theorem inputDeleted_cons_subset (base : Finset (Pattern n)) (s : DStep n) (E : List (DStep n)) :
    inputDeleted base E ⊆ inputDeleted base (s :: E) := by
  classical
  intro P hP
  obtain ⟨h1, h2⟩ := mem_filter.mp hP
  exact mem_filter.mpr ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- **A refutation with deletion of Buss and Thapen is a `DelBud` derivation**, addition for
addition; the
erased clauses of the input are among those the refutation deletes. -/
theorem delBud_of_dRefutationOf {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, S A σ ∧ SRCheck (pats Γ) A σ)
    {base : Finset (Pattern n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n) (L : List (Pattern n)) (D : Finset (Pattern n)),
      DelBud S AnyOk base (pats Γ) L D → DRefutationOf I F Γ E →
      ∃ (G' : Finset (Pattern n)) (L' : List (Pattern n)) (D' : Finset (Pattern n)),
        DelBud S AnyOk base G' L' D' ∧ Pattern.empty n ∈ G' ∧
        L'.length ≤ L.length + addCount E ∧ D' ⊆ D ∪ inputDeleted base E
  | [], Γ, L, D, hd, hE => by
    refine ⟨pats Γ, L, D, hd, ?_, by simp [addCount], subset_union_left⟩
    rw [mem_pats, clauseOf_empty]
    exact hE
  | .add C :: E, Γ, L, D, hd, hE => by
    obtain ⟨ht, -, hinf, hE'⟩ := hE
    have hinf' : I Γ (clauseOf (patOf C ht)) := by rwa [clauseOf_patOf]
    obtain ⟨σ, h1, h2⟩ := hI _ _ hinf'
    have hp : pats (insert C Γ) = insert (patOf C ht) (pats Γ) := by
      ext P
      rw [mem_pats, mem_insert, mem_insert, mem_pats]
      constructor
      · rintro (h | h)
        · exact Or.inl (clauseOf_injective (h.trans (clauseOf_patOf C ht).symm))
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (h ▸ clauseOf_patOf C ht)
        · exact Or.inr h
    have hd' : DelBud S AnyOk base (pats (insert C Γ)) (patOf C ht :: L) D := by
      rw [hp]
      exact .subst σ h1 hd h2 trivial
    obtain ⟨G', L', D', h3, h4, h5, h6⟩ := delBud_of_dRefutationOf hI E _ _ _ hd' hE'
    refine ⟨G', L', D', h3, h4, ?_,
      h6.trans (union_subset_union subset_rfl (inputDeleted_cons_subset _ _ _))⟩
    simp only [addCount, List.length_cons] at h5 ⊢
    omega
  | .del C :: E, Γ, L, D, hd, hE => by
    classical
    obtain ⟨-, hE'⟩ := hE
    by_cases hC : ∃ P, clauseOf P = C
    · obtain ⟨P, rfl⟩ := hC
      have hp : pats (Γ.erase (clauseOf P)) = (pats Γ).erase P := by
        ext Q
        rw [mem_pats, mem_erase, mem_erase, mem_pats, clauseOf_injective.ne_iff]
      by_cases hP : P ∈ base
      · have hd' : DelBud S AnyOk base (pats (Γ.erase (clauseOf P))) L (insert P D) := by
          rw [hp]
          exact .delInit P hd hP
        obtain ⟨G', L', D', h3, h4, h5, h6⟩ := delBud_of_dRefutationOf hI E _ _ _ hd' hE'
        refine ⟨G', L', D', h3, h4, by simpa only [addCount] using h5, h6.trans ?_⟩
        intro Q hQ
        rcases mem_union.mp hQ with h | h
        · rcases mem_insert.mp h with rfl | h
          · exact mem_union_right _ (mem_filter.mpr ⟨hP, List.mem_cons_self⟩)
          · exact mem_union_left _ h
        · exact mem_union_right _ (inputDeleted_cons_subset _ _ _ h)
      · have hd' : DelBud S AnyOk base (pats (Γ.erase (clauseOf P))) L D := by
          rw [hp]
          exact .delDerived P hd hP
        obtain ⟨G', L', D', h3, h4, h5, h6⟩ := delBud_of_dRefutationOf hI E _ _ _ hd' hE'
        exact ⟨G', L', D', h3, h4, by simpa only [addCount] using h5,
          h6.trans (union_subset_union subset_rfl (inputDeleted_cons_subset _ _ _))⟩
    · have hp : pats (Γ.erase C) = pats Γ := by
        ext Q
        rw [mem_pats, mem_erase, mem_pats]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hC ⟨Q, e⟩, h⟩⟩
      have hd' : DelBud S AnyOk base (pats (Γ.erase C)) L D := by
        rw [hp]
        exact hd
      obtain ⟨G', L', D', h3, h4, h5, h6⟩ := delBud_of_dRefutationOf hI E _ _ _ hd' hE'
      exact ⟨G', L', D', h3, h4, by simpa only [addCount] using h5,
        h6.trans (union_subset_union subset_rfl (inputDeleted_cons_subset _ _ _))⟩

end Redundancy.Systems
