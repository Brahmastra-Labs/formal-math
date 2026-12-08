import Redundancy.Cnf.LargeWitness.CountLayered
import Redundancy.Deletion.KeepInputSystems
import Redundancy.Deletion.Implied

/-!
# Implied deletion in Buss and Thapen's systems

Deletion of implied clauses in the vocabulary of Buss and Thapen, for a uniformly random simple
regular 3-CNF. Serves Theorem 3(b).
-/

/-! ## DSR⁻ of Buss–Thapen with deletion of implied clauses

* `ImpliedDel Γ E`: every deletion step of `E`, run from `Γ`, deletes a clause `C` with
  `Γ ∖ {C} ⊢₁ C` (the clause is derived by unit propagation from the remaining ones). Clauses
  of the input may be deleted, at any time, as long as this holds.
* `sdel_of_dRefutationOf`: a refutation with deletion of Buss and Thapen satisfying `ImpliedDel` is
  a
  derivation `SDel D1` addition for addition.
* **`bussThapen_d1_lowerBound`**: a set of faces with the lower bound `KeepLowerBound F b`
  (deletion of
  derived lines):
  every refutation with deletion of `cnfOf F` in DBC⁻ … DSR⁻ satisfying `ImpliedDel`, with `a`
  additions, has `2^b ≤ 2 a (2 (|F| + a) + 1)`. -/

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.KeepInput Redundancy.ImpliedDeletion
open Finset Filter

variable {n : ℕ}

/-- **Every deletion removes a clause implied by unit propagation**: each step `del C` of `E`,
run from `Γ`, has `Γ ∖ {C} ⊢₁ C`. -/
def ImpliedDel : CNF n → List (DStep n) → Prop
  | _, [] => True
  | Γ, .add C :: E => ImpliedDel (insert C Γ) E
  | Γ, .del C :: E => RUP (Γ.erase C) C ∧ ImpliedDel (Γ.erase C) E

/-- **A refutation with deletion of Buss and Thapen in which every deletion is implied is an `SDel
D1`
derivation**, addition for addition. -/
theorem sdel_of_dRefutationOf {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, S A σ ∧ SRCheck (pats Γ) A σ)
    {base : Finset (Pattern n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n) (a d : ℕ),
      SDel D1 S base (pats Γ) a d → DRefutationOf I F Γ E → ImpliedDel Γ E →
      ∃ (G' : Finset (Pattern n)) (a' d' : ℕ),
        SDel D1 S base G' a' d' ∧ Pattern.empty n ∈ G' ∧ a' ≤ a + addCount E
  | [], Γ, a, d, hd, hE, _ => by
    refine ⟨pats Γ, a, d, hd, ?_, by simp [addCount]⟩
    rw [mem_pats, clauseOf_empty]
    exact hE
  | .add C :: E, Γ, a, d, hd, hE, hm => by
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
    have hd' : SDel D1 S base (pats (insert C Γ)) (a + 1) d := by
      rw [hp]
      exact .subst σ h1 hd h2
    obtain ⟨G', a', d', h3, h4, h5⟩ := sdel_of_dRefutationOf hI E _ _ _ hd' hE' hm
    refine ⟨G', a', d', h3, h4, ?_⟩
    simp only [addCount] at h5 ⊢
    omega
  | .del C :: E, Γ, a, d, hd, hE, hm => by
    classical
    obtain ⟨hCΓ, hE'⟩ := hE
    obtain ⟨hrup, hm'⟩ := hm
    by_cases hC : ∃ P, clauseOf P = C
    · obtain ⟨P, rfl⟩ := hC
      have hp : pats (Γ.erase (clauseOf P)) = (pats Γ).erase P := by
        ext Q
        rw [mem_pats, mem_erase, mem_erase, mem_pats, clauseOf_injective.ne_iff]
      have hu : UnitRefutable ((pats Γ).erase P) P.fixed := by
        have h' := rup_bridge hrup
        rw [hp] at h'
        rwa [clauseOf, negate_negate] at h'
      have hd' : SDel D1 S base (pats (Γ.erase (clauseOf P))) a
          (d + (pats Γ \ (pats Γ).erase P).card) := by
        rw [hp]
        exact .del hd ⟨P, mem_pats.mpr hCΓ, rfl, hu⟩
      obtain ⟨G', a', d', h3, h4, h5⟩ := sdel_of_dRefutationOf hI E _ _ _ hd' hE' hm'
      exact ⟨G', a', d', h3, h4, by simpa only [addCount] using h5⟩
    · have hp : pats (Γ.erase C) = pats Γ := by
        ext Q
        rw [mem_pats, mem_erase, mem_pats]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hC ⟨Q, e⟩, h⟩⟩
      have hd' : SDel D1 S base (pats (Γ.erase C)) a d := by
        rw [hp]
        exact hd
      obtain ⟨G', a', d', h3, h4, h5⟩ := sdel_of_dRefutationOf hI E _ _ _ hd' hE' hm'
      exact ⟨G', a', d', h3, h4, by simpa only [addCount] using h5⟩

/-- **The lower bound for deletion of implied clauses, in Buss and Thapen's systems.** If `F` has
the lower bound with
deletion of derived lines at exponent `b`, every refutation with deletion of `cnfOf F` in
DBC⁻ … DSR⁻ all of whose deletions are implied by unit propagation, with `a` additions, has
`2^b ≤ 2 a (2 (|F| + a) + 1)`. -/
theorem bussThapen_d1_lowerBound {F : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound F b)
    (R : Rule)
    (E : List (DStep n)) (hE : DRefutation R (cnfOf F) E) (hm : ImpliedDel (cnfOf F) E) :
    2 ^ b ≤ 2 * (addCount E * (2 * (F.card + addCount E) + 1)) := by
  have hstart : SDel D1 (fun _ _ => True) F (pats (cnfOf F)) 0 0 := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', a', d', h1, h2, h3⟩ := sdel_of_dRefutationOf
    (S := fun _ _ => True)
    (fun _ _ hi => by
      obtain ⟨σ, -, hσ⟩ := inference_wcls (R := R) hi
      exact ⟨σ, trivial, hσ⟩) E _ 0 0 hstart hE hm
  have h4 := d1_lowerBound_adds h h1 h2
  rw [zero_add] at h3
  have h5 : a' * (2 * (F.card + a') + 1) ≤ addCount E * (2 * (F.card + addCount E) + 1) :=
    Nat.mul_le_mul h3 (by omega)
  omega

end Redundancy.Systems
