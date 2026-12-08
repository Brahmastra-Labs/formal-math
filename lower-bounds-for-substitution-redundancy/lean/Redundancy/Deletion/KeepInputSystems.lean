import Redundancy.Bridge.Corollaries
import Redundancy.Systems.DeletionLowerBound
import Redundancy.Deletion.KeepInput

/-!
# Deletion that keeps the input, in Buss and Thapen's systems

The lower bounds of Theorem 3(a) for refutations with deletion that never delete an input clause,
and on 3-XOR the polynomial refutations once input clauses may be deleted
(`xor3_inputSubsumed_vs_inputDeletion`). Serves Theorems 3 and 6.
-/

/-! ## DSR⁻ without deletion of input clauses, after Buss–Thapen

Buss and Thapen (LMCS 2021) prove their lower bound for the bit pigeonhole
principle for "DRAT⁻ without deletion of clauses of the input" (their Theorem 5.4, as recorded ;
numbering not re-checked). The statements here are the analogue for the *strongest* of
their systems, DSR⁻, on random 3-CNF and random 3-XOR.

* `KeepsInput F E`: no step of `E` deletes a clause of `F`. `addCount E`: the number of
  additions of `E` (`addCount_le_length`: at most the number of steps, Buss and Thapen's size).
* `delKeep_of_dRefutationOf`: a refutation with deletion of Buss and Thapen that keeps the input is
  a
  `Cnf.DelKeep` derivation, addition for addition.
* `keepLowerBound_transfer`: `KeepInput.KeepLowerBound G b` gives `2^b ≤ 2 · addCount E` for every
  refutation `E` of `cnfOf G` in any of DBC⁻, DRAT⁻, DSPR⁻, DPR⁻, DSR⁻ that keeps the input. -/

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.KeepInput
open Finset Filter

variable {n m : ℕ}

/-! ### Refutations with deletion that keep the input -/

/-- The number of additions of a refutation with deletion. -/
def addCount : List (DStep n) → ℕ
  | [] => 0
  | .add _ :: E => addCount E + 1
  | .del _ :: E => addCount E

theorem addCount_le_length : ∀ E : List (DStep n), addCount E ≤ E.length
  | [] => le_rfl
  | .add _ :: E => by
    have := addCount_le_length E
    simp only [addCount, List.length_cons]
    omega
  | .del _ :: E => by
    have := addCount_le_length E
    simp only [addCount, List.length_cons]
    omega

/-- **No clause of the input is deleted.** -/
def KeepsInput (F : CNF n) (E : List (DStep n)) : Prop := ∀ C ∈ F, DStep.del C ∉ E

/-- **A refutation with deletion of Buss and Thapen that keeps the input is a `DelKeep`
derivation**,
addition for addition, for any kind of step that is a checked step with witnesses in `S`. -/
theorem delKeep_of_dRefutationOf {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, S A σ ∧ SRCheck (pats Γ) A σ)
    {base : Finset (Pattern n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n) (L : List (Pattern n)),
      DelKeep S base (pats Γ) L → DRefutationOf I F Γ E → KeepsInput (cnfOf base) E →
      ∃ (G' : Finset (Pattern n)) (L' : List (Pattern n)), DelKeep S base G' L' ∧
        Pattern.empty n ∈ G' ∧ L'.length ≤ L.length + addCount E
  | [], Γ, L, hd, hE, _ => by
    refine ⟨pats Γ, L, hd, ?_, by simp [addCount]⟩
    rw [mem_pats, clauseOf_empty]
    exact hE
  | .add C :: E, Γ, L, hd, hE, hk => by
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
    have hd' : DelKeep S base (pats (insert C Γ)) (patOf C ht :: L) := by
      rw [hp]
      exact .subst σ h1 hd h2
    obtain ⟨G', L', h3, h4, h5⟩ := delKeep_of_dRefutationOf hI E _ _ hd' hE'
      (fun D hD hmem => hk D hD (List.mem_cons_of_mem _ hmem))
    refine ⟨G', L', h3, h4, ?_⟩
    simp only [addCount, List.length_cons] at h5 ⊢
    omega
  | .del C :: E, Γ, L, hd, hE, hk => by
    obtain ⟨-, hE'⟩ := hE
    have hk' : KeepsInput (cnfOf base) E :=
      fun D hD hmem => hk D hD (List.mem_cons_of_mem _ hmem)
    by_cases hC : ∃ P, clauseOf P = C
    · obtain ⟨P, rfl⟩ := hC
      have hP : P ∉ base := fun hP =>
        hk (clauseOf P) (Finset.mem_image_of_mem _ hP) List.mem_cons_self
      have hp : pats (Γ.erase (clauseOf P)) = (pats Γ).erase P := by
        ext Q
        rw [mem_pats, mem_erase, mem_erase, mem_pats, clauseOf_injective.ne_iff]
      have hd' : DelKeep S base (pats (Γ.erase (clauseOf P))) L := by
        rw [hp]
        exact .del P hd hP
      obtain ⟨G', L', h3, h4, h5⟩ := delKeep_of_dRefutationOf hI E _ _ hd' hE' hk'
      exact ⟨G', L', h3, h4, by simpa only [addCount] using h5⟩
    · have hp : pats (Γ.erase C) = pats Γ := by
        ext Q
        rw [mem_pats, mem_erase, mem_pats]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hC ⟨Q, e⟩, h⟩⟩
      have hd' : DelKeep S base (pats (Γ.erase C)) L := by
        rw [hp]
        exact hd
      obtain ⟨G', L', h3, h4, h5⟩ := delKeep_of_dRefutationOf hI E _ _ hd' hE' hk'
      exact ⟨G', L', h3, h4, by simpa only [addCount] using h5⟩

/-- **Transfer of the lower bound with deletion of derived lines to Buss and Thapen's systems with
deletion.** If
`G` has the lower bound of at exponent `b`, every refutation with deletion of `cnfOf G` in any of
Buss and Thapen's systems that never deletes a clause of `cnfOf G` has `2^b ≤ 2 · (number of
additions)`. -/
theorem keepLowerBound_transfer {G : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound G b) (R : Rule)
    (E : List (DStep n)) (hE : DRefutation R (cnfOf G) E) (hk : KeepsInput (cnfOf G) E) :
    2 ^ b ≤ 2 * addCount E := by
  have hstart : DelKeep (wcls R) G (pats (cnfOf G)) [] := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', h1, h2, h3⟩ := delKeep_of_dRefutationOf
    (fun _ _ => inference_wcls (R := R)) E _ [] hstart hE hk
  have h4 := h.of_class h1 (refutes_of_mem h1 h2)
  simp only [List.length_nil, zero_add] at h3
  omega

/-- The same with Buss and Thapen's size (all steps). -/
theorem keepLowerBound_transfer_length {G : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound G b)
    (R : Rule) (E : List (DStep n)) (hE : DRefutation R (cnfOf G) E)
    (hk : KeepsInput (cnfOf G) E) : 2 ^ b ≤ 2 * E.length := by
  have h1 := keepLowerBound_transfer h R E hE hk
  have h2 := addCount_le_length E
  omega

/-! ### Random 3-CNF -/

/-! ### Random 3-XOR: the lower bound, and the input deletions that break it -/

/-- **Deletion of derived clauses against deletion of input clauses on 3-XOR.** A 3-XOR system
with an odd dependency, a trivial kernel and the lower bound of at exponent `b`: every variable
occurs; every refutation with deletion in any of Buss and Thapen's systems that keeps the input
makes at
least `2^b / 2` additions; and each of DRAT⁻, DSPR⁻, DPR⁻, DSR⁻ has a refutation with deletion
of at most `(2n)³ + 2²³ ((2n)³ + 1)²` steps, which deletes a clause of the input as soon as it
has fewer than `2^b / 2` steps. -/
theorem xor3_inputSubsumed_vs_inputDeletion {T : ParityBoard n (Fin m)} {D : Finset (Fin m)} {b : ℕ}
    (hD : OddDependency T D) (hK : TrivialKernel T) (h : KeepLowerBound (board T) b) :
    (∀ x, Occurs (cnfOf (board T)) x) ∧
    (∀ (R : Rule) (E : List (DStep n)), DRefutation R (cnfOf (board T)) E →
      KeepsInput (cnfOf (board T)) E → 2 ^ b ≤ 2 * addCount E) ∧
    ∀ R : Rule, 1 ≤ R.rank → ∃ E : List (DStep n), DRefutation R (cnfOf (board T)) E ∧
      E.length ≤ (2 * n) ^ 3 + 2 ^ 23 * ((2 * n) ^ 3 + 1) ^ 2 ∧
      (2 * E.length < 2 ^ b → ¬ KeepsInput (cnfOf (board T)) E) := by
  have h0 : patternHoles (board T) = ∅ := DSRLowerBound.patternHoles_board_eq_empty hD
  have hocc := occurs_board_of_trivialKernel hK
  refine ⟨hocc, fun R E hE hk => keepLowerBound_transfer h R E hE hk, fun R hR => ?_⟩
  have hb := XorDichotomy.board_eq_boardFaces T
  have h0' := h0
  have hocc' := hocc
  rw [hb] at h0' hocc'
  obtain ⟨G, k, hG, hemp, hk⟩ := XorDichotomy.xor3_dratMinus_poly_n T h0'
  obtain ⟨E, hE, hl⟩ := dRefutation_of_delChecked_oneLit hR hocc' hG hemp
  rw [← hb] at hE
  refine ⟨E, hE, hl.trans hk, fun hlt hkeep => ?_⟩
  have := keepLowerBound_transfer_length h R E hE hkeep
  omega

end Redundancy.Systems
