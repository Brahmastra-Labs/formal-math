import Redundancy.Systems.Rules
import Redundancy.Foundations.CoveringFamilies
import Redundancy.Cnf.LargeWitness.CountLayered

/-!
# Lower bounds for random 3-CNF in the rules of Buss and Thapen

The lower bounds proved for sets of faces of the cube are restated for clauses and for the
refutation systems BC⁻ to SR⁻ of `Definitions/BussThapen.lean`, with and without deletion. This is
the clause-level form used by Theorems 2 and 3.
-/

namespace Redundancy.Systems

open Clausal Redundancy.XorRigidity Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse
open Finset Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### The formula: a 3-CNF, unsatisfiable, every variable occurs -/

theorem unsat_cnfOf_of_not_satF {n : ℕ} {G : Finset (Pattern n)} (h : ¬ SatF G ∅)
    (v : Fin n → Bool) : ∃ C ∈ cnfOf G, ¬ Satisfies v C := by
  by_contra hno
  push Not at hno
  refine h ⟨v, fun ib hib => absurd hib (Finset.notMem_empty _), fun Q hQ hcov => ?_⟩
  obtain ⟨l, hl, hv⟩ := hno (clauseOf Q) (Finset.mem_image_of_mem _ hQ)
  have hc : v l.1 = !l.2 := hcov l.neg (mem_clauseOf.mp hl)
  rw [hv] at hc
  cases hb : l.2 <;> simp [hb] at hc

/-- A family without a common hole has no hole. -/
theorem patternHoles_eq_empty_of_not_satF {n : ℕ} {G : Finset (Pattern n)} (h : ¬ SatF G ∅) :
    patternHoles G = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact h ⟨v, fun ib hib => absurd hib (Finset.notMem_empty _), mem_patternHoles.mp hv⟩

/-! ### Refutations exist -/

/-- A sieve run (resolution with weakening) is a checked derivation for every witness class. -/
theorem lineChecked_of_sieveChecked {n : ℕ} (S : Pattern n → LitSubst n → Prop)
    {G : Finset (Pattern n)} {L : List (Pattern n)} (h : FamilySieveChecked G L) :
    LineCheckedBy S G L := by
  induction h with
  | nil => exact .nil
  | cons _ hstep ih => exact .sieve ih hstep

/-- **Completeness.** A family without a hole in which every variable occurs has a refutation in
each of Buss and Thapen's systems, by RUP steps alone. -/
theorem exists_refutation_of_unsat {n : ℕ} {G : Finset (Pattern n)} (h : ¬ SatF G ∅)
    (hocc : ∀ x, Occurs (cnfOf G) x) (R : Rule) :
    ∃ L : List (Clause n), Refutation R (cnfOf G) L := by
  obtain ⟨L, hL, href⟩ :=
      Redundancy.BoardCat.exists_sieve_refutation (patternHoles_eq_empty_of_not_satF h)
  have hbc := (refutation_of_lineChecked .BC hocc
    (lineChecked_of_sieveChecked (ucls .BC) hL) href).1
  exact ⟨_, refutation_mono (R := .BC) (R' := R) (by cases R <;> simp [Rule.rank])
    (not_tautology_cnfOf G) hbc⟩

/-! ### The exponent is linear in `n` -/

/-- **The exponent is linear in `n = 3N`**: `restrBK P N K ≥ m` once
`3N ≥ (m + 1) · restrCw P · K · 4 · 2 ^ restrAK P K`. -/
theorem restrBK_linear (hP : 1 ≤ P) {K : ℕ} (hK : 1 ≤ K) {m : ℕ}
    (h : (m + 1) * (Critical.Sparse.restrCw P * K * (4 * 2 ^ Critical.Sparse.restrAK P K)) ≤ N *
        3) :
    m ≤ Critical.Sparse.restrBK P N K := by
  have hc : 0 < Critical.Sparse.restrCw P := by
    unfold Critical.Sparse.restrCw Critical.Sparse.bcDupC
    positivity
  have hpos : 0 < Critical.Sparse.restrCw P * K * (4 * 2 ^ Critical.Sparse.restrAK P K) := by
    positivity
  have h1 : m + 1 ≤ N * 3 / (Critical.Sparse.restrCw P * K * (4 *
      2 ^ Critical.Sparse.restrAK P K)) :=
    (Nat.le_div_iff_mul_le hpos).mpr h
  unfold Critical.Sparse.restrBK
  rw [Critical.Sparse.restrWdK_eq, Nat.div_div_eq_div_mul]
  omega

/-! ### The lower bound -/

end Redundancy.Systems
