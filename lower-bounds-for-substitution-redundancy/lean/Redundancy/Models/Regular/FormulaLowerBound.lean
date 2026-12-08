import Redundancy.Bridge.LowerBounds
import Redundancy.Models.Regular.ConfigurationStructure
import Redundancy.Models.Regular.Formula

/-!
# Lower bounds for simple regular 3-CNF formulas

Transfer of events of probability tending to one from the configuration model to the uniform simple
regular formula, and the existence of simple regular formulas. Serves Theorems 2 to 4.
-/

/-! ## The uniformly random simple regular 3-CNF

`fSimpleSet P N` is the finite set of simple `2P`-regular
sign-balanced 3-CNFs on `3N` variables: three literals per clause, every literal in exactly `P`
clauses, any `1 ≤ j ≤ 4` clauses on at least `2j + 1` variables. The probability space is this
set with the uniform distribution. No sample, no cleanup, no selector.

* `Systems.FGood N b F`: `cnfOf F` is a 3-CNF in which every variable occurs, unsatisfiable,
  refutable in each of BC⁻ … SR⁻, with `NoDelLowerBound`, `DerivedDelLowerBound` and
  `RegLowerBoundCNF` at
  exponent `b`.
* `formula_transfer`: an event of probability `→ 1` on the configuration model with cleanup
  holds for all but an `ε` fraction of the simple regular formulas.
* `fSimpleSet_nonempty`: `fSimpleSet P N ≠ ∅` once `768 · 8^12 · P^4 ≤ 3N`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold Redundancy.Cnf.ConfigurationLocalLemma

variable {P N : ℕ}

/-! ### Deletion of derived lines and spare variables at deficit two -/

/-! ### From simple samples to simple regular formulas -/

/-- **Transfer to the uniform simple regular formula.** If `G` has probability `→ 1` on the
configuration model and, on simple samples, implies `Q` for the raw formula, then `Q` fails on
at most an `ε` fraction of the simple regular formulas. -/
theorem formula_transfer (hP : 1 ≤ P) (G : ∀ N : ℕ, CSample P N → Prop)
    (Q : ∀ N : ℕ, Finset (Pattern (N * 3)) → Prop) [∀ N, DecidablePred (Q N)]
    (hG : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 1 - ε ≤ uniformProbability (G N))
    (hGQ : ∀ (N : ℕ) (ω : CSample P N), CSimple ω → G N ω → Q N (cfgRaw ω)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
      (((fSimpleSet P N).filter (Q N)).card : ℝ) := by
  classical
  filter_upwards [simple_transfer (cSimpleC_pos P) (cSimpleLB hP) G
    (fun N ω => Q N (cfgRaw ω)) hG hGQ hε] with N hN
  have hcard : (0 : ℝ) < Fintype.card (CSample P N) := by
    exact_mod_cast Fintype.card_pos (α := CSample P N)
  unfold uniformProbability at hN
  rw [Fintype.card_subtype, Fintype.card_subtype, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hcard] at hN
  have hN' :
      ((univ.filter fun ω : CSample P N => ¬ Q N (cfgRaw ω) ∧ CSimple ω).card : ℝ) ≤
      ε * ((univ.filter fun ω : CSample P N => CSimple ω).card : ℝ) := by
    convert hN
  rw [card_simple_filter (fun F => ¬ Q N F), card_simple_eq, Nat.cast_mul, Nat.cast_mul]
    at hN'
  have hM : (0 : ℝ) < fibreM P N := by exact_mod_cast fibreM_pos P N
  have h1 : (((fSimpleSet P N).filter fun F => ¬ Q N F).card : ℝ) ≤
      ε * ((fSimpleSet P N).card : ℝ) := by
    have : (fibreM P N : ℝ) * (((fSimpleSet P N).filter fun F => ¬ Q N F).card : ℝ) ≤
        (fibreM P N : ℝ) * (ε * ((fSimpleSet P N).card : ℝ)) := by
      rw [← mul_assoc, mul_comm (fibreM P N : ℝ) ε, mul_assoc]
      exact hN'
    exact le_of_mul_le_mul_left this hM
  have h2 : ((fSimpleSet P N).card : ℝ) = (((fSimpleSet P N).filter (Q N)).card : ℝ) +
      (((fSimpleSet P N).filter fun F => ¬ Q N F).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := fSimpleSet P N) (Q N)).symm
  linarith

/-- **Simple regular formulas exist** once `768 · 8^12 · P^4 ≤ 3N`. -/
theorem fSimpleSet_nonempty (hP : 1 ≤ P) (hbig : 768 * P ^ 4 * 8 ^ 12 ≤ N * 3) :
    (fSimpleSet P N).Nonempty := by
  classical
  have h := card_simple_configurations_ge (N := N) hP hbig
  have hpos : (0 : ℝ) < ((univ.filter fun ω : CSample P N => CSimple ω).card : ℝ) :=
    lt_of_lt_of_le (mul_pos (cSimpleC_pos P) (by positivity)) h
  have hpos' : 0 < (univ.filter fun ω : CSample P N => CSimple ω).card := by
    exact_mod_cast hpos
  obtain ⟨ω, hω⟩ := card_pos.mp hpos'
  exact ⟨cfgRaw ω, mem_fSimpleSet.mpr (fSimple_cfgRaw (mem_filter.mp hω).2)⟩

end Regular

end Redundancy

namespace Redundancy.Systems

open Clausal Redundancy.XorRigidity Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse Redundancy.Cnf.Critical.Sparse
open Regular Redundancy.KeepInput
open Finset Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-- **All the lower bounds for a set of faces `F` on `3N` variables at exponent `b`**: `cnfOf F` is
a 3-CNF in which every variable occurs, unsatisfiable, refutable in each of BC⁻, RAT⁻, SPR⁻,
PR⁻, SR⁻; every such refutation has `2^b ≤ 2 |L|` (`NoDelLowerBound`); with deletion that keeps
the input subsumed, `2^b ≤ 2 · additions` (`DerivedDelLowerBound`); with `t` new variables and
subsumed input, `2^(b+1) ≤ (4 · additions)^(2^t)` (`RegLowerBoundCNF`). -/
def FGood (N b : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  (∀ C ∈ cnfOf F, C.card = 3) ∧
  (∀ x, Occurs (cnfOf F) x) ∧
  (∀ v : Fin (N * 3) → Bool, ∃ C ∈ cnfOf F, ¬ Satisfies v C) ∧
  (∀ R : Rule, ∃ L : List (Clause (N * 3)), Refutation R (cnfOf F) L) ∧
  NoDelLowerBound (cnfOf F) b ∧ DerivedDelLowerBound (cnfOf F) b ∧ RegLowerBoundCNF (cnfOf F) b

end Redundancy.Systems
