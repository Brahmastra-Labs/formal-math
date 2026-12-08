import Redundancy.Bridge.XorDichotomy
import Redundancy.Systems.Rules
import Redundancy.WalkSeparation.Systems

/-!
# Consequences in the rules of Buss and Thapen

The separation of SR⁻ from PR⁻ (Proposition 10) and the polynomial DRAT⁻ refutations of 3-XOR
systems (Theorem 6), stated for refutations in the sense of Buss and Thapen, together with the
occurrence facts they need (every variable of a 3-XOR system with a trivial kernel occurs in its
CNF).
-/

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Finset Filter

variable {n m : ℕ}

/-! ### The formula of a parity system, and its variables -/

theorem cnfOf_board (T : ParityBoard n (Fin m)) : cnfOf (board T) = (xorOf T).cnf :=
  (cnf_eq T).symm

/-- A variable read by an equation occurs in the CNF. -/
theorem occurs_board_of_reads {T : ParityBoard n (Fin m)} (h : ∀ x, ∃ u, x ∈ vars T u)
    (x : Fin n) : Occurs (cnfOf (board T)) x := by
  obtain ⟨u, hx⟩ := h x
  rw [cnfOf_board]
  have ho := WalkSeparation.occurs_cnf (xorOf T) u
  simp only [vars, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ho.1
  · exact ho.2.1
  · exact ho.2.2

/-- **A system with a trivial kernel uses every variable of the cube.** -/
theorem occurs_board_of_trivialKernel {T : ParityBoard n (Fin m)} (hK : TrivialKernel T)
    (x : Fin n) : Occurs (cnfOf (board T)) x := by
  rw [cnfOf_board]
  exact occurs_of_trivialKernel hK x

/-! ### Lower bounds without deletion -/

/-! ### SR⁻ against PR⁻ -/

theorem refutation_sr_of_btsr {F : CNF n} {L : List (Clause n)}
    (h : WalkSeparation.BTSRRefutation F L) : Refutation .SR F L := by
  obtain ⟨hd, he⟩ := h
  refine ⟨?_, he⟩
  clear he
  induction hd with
  | nil => exact .nil
  | step _ ht hocc hinf ih => exact .step ih ht hocc hinf

theorem inference_srMinus_pr {R : Rule} (hR : R.rank ≤ 3) {Γ : CNF n} {C : Clause n}
    (h : Step R Γ C) : Clausal.SystemStep .PR Γ C := by
  rcases h with h | h
  · exact Or.inl h
  · cases R with
    | BC =>
      obtain ⟨p, hp, hb⟩ := h
      exact Or.inr (Or.inl ⟨p, hp, fun D hD hpD => Or.inl (hb D hD hpD)⟩)
    | RAT =>
      obtain ⟨p, hp, hr⟩ := h
      exact Or.inr (Or.inl ⟨p, hp, hr⟩)
    | SPR =>
      obtain ⟨τ, ha, -, hs⟩ := h
      exact Or.inr (Or.inr ⟨τ, ha, Or.inr hs⟩)
    | PR =>
      obtain ⟨τ, ha, hs⟩ := h
      exact Or.inr (Or.inr ⟨τ, ha, Or.inr hs⟩)
    | SR => simp [Rule.rank] at hR

theorem refutation_srMinus_pr {R : Rule} (hR : R.rank ≤ 3) {F : CNF n} {L : List (Clause n)}
    (h : Refutation R F L) : Clausal.SystemRefutation .PR F L := by
  obtain ⟨hd, he⟩ := h
  refine ⟨?_, he⟩
  clear he
  induction hd with
  | nil => exact .nil
  | step _ _ _ hinf ih => exact .step ih (inference_srMinus_pr hR hinf)

/-- **SR⁻ is not polynomially simulated by PR⁻, both in the sense of Buss and Thapen.** For
every `s ≥ 2²³²` and `ℓ + 2 = 1986 s¹⁰` there is a walk system `X = walkXor lab rhs`, a 3-XOR
system on `n = ℓ + 2 + 331 s¹⁰` variables, every one of which occurs in its CNF, that is
unsatisfiable, has an SR⁻ refutation with at most `2 n` lines, and all of whose refutations in
PR⁻ (or SPR⁻, RAT⁻, BC⁻) have at least `2^{⌊s² / (2¹⁴⁹ · 1986)⌋ - 3}` lines. -/
theorem sr_separated_from_pr (s : ℕ) (hs : 2 ^ 232 ≤ s) (ℓ : ℕ)
    (hM : ℓ + 2 = 1986 * s ^ 10) :
    ∃ (lab : Fin (ℓ + 2) → Fin (331 * s ^ 10)) (rhs : Fin (ℓ + 2) → Bool),
      (∀ x : Fin (ℓ + 2 + 331 * s ^ 10), Occurs (walkXor lab rhs).cnf x) ∧
      (∀ v : Fin (ℓ + 2 + 331 * s ^ 10) → Bool, ∃ u, ¬ (walkXor lab rhs).Holds v u) ∧
      (∃ L, Refutation .SR (walkXor lab rhs).cnf L ∧
        L.length ≤ 2 * (ℓ + 2 + 331 * s ^ 10)) ∧
      ∀ R : Rule, R.rank ≤ 3 → ∀ L, Refutation R (walkXor lab rhs).cnf L →
        2 ^ (s ^ 2 / (2 ^ 149 * 1986) - 3) ≤ L.length := by
  obtain ⟨lab, rhs, -, hocc, hunsat, ⟨L, hL, hlen⟩, hfl⟩ :=
    WalkSeparation.walkSRMinusVsPRMinus s hs ℓ hM
  exact ⟨lab, rhs, hocc, hunsat, ⟨L, refutation_sr_of_btsr hL, hlen⟩,
    fun R hR L hL => hfl L (refutation_srMinus_pr hR hL)⟩

/-! ### Deletion -/

/-- **Every unsatisfiable 3-XOR system has a polynomial refutation in Buss and Thapen's DRAT⁻** (and
DSPR⁻,
DPR⁻, DSR⁻). `T` is a system of `m` 3-XOR equations on `n` variables in which every variable is
read by some equation, and its CNF is unsatisfiable. The refutation has at most
`|F| + 2²³ (m + 1)²` steps. -/
theorem bussThapen_xor3_dratMinus_poly (T : ParityBoard n (Fin m)) (hread : ∀ x, ∃ u, x ∈ vars T u)
    (h : patternHoles (board T) = ∅) {R : Rule} (hR : 1 ≤ R.rank) :
    ∃ E : List (DStep n), DRefutation R (cnfOf (board T)) E ∧
      E.length ≤ (board T).card + 2 ^ 23 * (m + 1) ^ 2 := by
  have hb := XorDichotomy.board_eq_boardFaces T
  rw [hb] at h ⊢
  obtain ⟨G, k, hG, hemp, hk⟩ := XorTight.xor3_dratMinus_poly T h
  have hocc : ∀ x, Occurs (cnfOf (DRATGlobal.boardFaces T)) x := by
    rw [← hb]
    exact occurs_board_of_reads hread
  obtain ⟨E, hE, hl⟩ := dRefutation_of_delChecked_oneLit hR hocc hG hemp
  exact ⟨E, hE, hl.trans (by simpa using hk)⟩

/-! ### The pigeonhole principle in SPR⁻ -/

end Redundancy.Systems
