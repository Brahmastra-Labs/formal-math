import Redundancy.Bridge.XorLowerBounds
import Redundancy.Clausal.ExtendedResolution
import Redundancy.Clausal.SequentCalculus
import Redundancy.Clausal.ResLin

/-!
# Upper bounds for random 3-XOR systems in other systems

With high probability every unsatisfiable random 3-XOR system has polynomial refutations in extended
resolution, in the sequent calculus LK and in tree-like Res(⊕). Serves Proposition 11(a).
-/

namespace Redundancy.Systems


open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.KeepInput
open Finset Filter

variable {n m : ℕ}

/-- **The upper bounds for a 3-XOR system**: extended resolution, LK, tree-like Res(⊕), and the
systems with deletion from DRAT⁻ up. -/
def XorEasy (X : Xor3 n m) : Prop :=
  (∃ (N : ℕ) (h : n ≤ N) (E : List (ERStep N)),
      ERRefutes (embed h X.cnf) E ∧ erSize E ≤ erBound n) ∧
  (∃ L, LKRefutes X.cnf L ∧ lkSize L ≤ 66000 * n ^ 3 * (Nat.log 2 n + 2)) ∧
  (∃ s, TreeResLin X.cnf ∅ s ∧ s ≤ 32 * m + 6) ∧
  ∀ R : Rule, 1 ≤ R.rank → ∃ E : List (DStep n), DRefutation R X.cnf E ∧
    E.length ≤ (2 * n) ^ 3 + 2 ^ 23 * ((2 * n) ^ 3 + 1) ^ 2

/-- **A 3-XOR system with an odd dependency, a trivial kernel and `m ≤ 2n` equations is easy**
for extended resolution, LK, tree-like Res(⊕) and DRAT⁻. -/
theorem xorEasy_of_board {T : ParityBoard n (Fin m)} {D : Finset (Fin m)}
    (hD : OddDependency T D) (hK : TrivialKernel T) (hm : m ≤ 2 * n) : XorEasy (xorOf T) := by
  refine ⟨board_er hD.fullCover, board_lk hD hm, board_resXor hD, fun R hR => ?_⟩
  have h0 : patternHoles (board T) = ∅ := DSRLowerBound.patternHoles_board_eq_empty hD
  have hocc := occurs_board_of_trivialKernel hK
  have hb := XorDichotomy.board_eq_boardFaces T
  rw [← cnfOf_board, hb]
  rw [hb] at h0 hocc
  obtain ⟨G, k, hG, hemp, hk⟩ := XorDichotomy.xor3_dratMinus_poly_n T h0
  obtain ⟨E, hE, hl⟩ := dRefutation_of_delChecked_oneLit hR hocc hG hemp
  exact ⟨E, hE, hl.trans hk⟩

/-- A sample all of whose unsatisfiable systems are easy. -/
def XorSampleEasy (N : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
    (∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
      XorEasy (layeredXor ω rhs e)

theorem xorSampleEasy_of_keep {M : ℕ} {ω : Sample (tkA * M)} (h : SRKeepLowerBoundSample M ω) :
    XorSampleEasy (tkA * M) ω := by
  intro rhs m e hunsat
  obtain ⟨hK, hm, -⟩ := h.2 (fun u => !rhs u) m e
  rw [layeredXor_eq] at hunsat ⊢
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
  exact xorEasy_of_board hD hK hm

open Classical in
/-- **The separations on random layered 3-XOR, with probability tending to `1`.** For every
`ε > 0` and all large `M`, at least a `1 − ε` fraction of the samples of the layered
distribution on `n = 3 · 2³⁰ · M` variables is such that some right-hand sides make the system
unsatisfiable, and for every right-hand side that does: every variable occurs; BC⁻, RAT⁻, SBC⁻,
SPR⁻, PR⁻, SR⁻ need `2^{⌊n / prBs lpK⌋} / 2` lines, also with deletion that keeps the input
subsumed; and extended resolution, LK, tree-like Res(⊕), DRAT⁻, DSPR⁻, DPR⁻, DSR⁻ have
refutations of polynomial size. -/
theorem random3Xor_upperBounds_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : XorSample (tkA * M) =>
        XorSampleLowerBounds (tkA * M) (tkA * M * 3 / prBs lpK) ω ∧
          XorSampleEasy (tkA * M) ω).card : ℝ) := by
  filter_upwards [srKeep_lowerBound_whp hε] with M hM
  refine hM.trans ?_
  have hsub : (univ.filter fun ω : Sample (tkA * M) => SRKeepLowerBoundSample M ω) ⊆
      univ.filter fun ω : XorSample (tkA * M) =>
        XorSampleLowerBounds (tkA * M) (tkA * M * 3 / prBs lpK) ω ∧ XorSampleEasy (tkA * M) ω :=
    fun ω hω => mem_filter.mpr ⟨mem_univ _, xorSampleLowerBounds_of_keep (mem_filter.mp hω).2,
      xorSampleEasy_of_keep (mem_filter.mp hω).2⟩
  exact_mod_cast card_le_card hsub

end Redundancy.Systems
