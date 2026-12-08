import Redundancy.Bridge.Answers
import Redundancy.OtherSystems.FregeSimulation

/-!
# The Frege system: the statements

`FregeRulesSound`, `FregeImplicationallyComplete`, `FregeSound`, `FregeSimulatesLK`, `Random3XorFregeUpperBound`,
`SRDoesNotSimulateFrege` and `EliminationBlowupClosedForm` of `Statement.lean`.

The simulation of LK is `Frege.frege_of_lk` of `Redundancy/OtherSystems/FregeSimulation.lean`; it
needs a variable, and a formula on no variable without the empty clause has no LK refutation
(soundness of LK). The upper bound for random 3-XOR systems and the answer for Frege follow from
the statements for LK (`Random3XorUpperBounds`, `SRDoesNotSimulateLK`), since the CNF of a 3-XOR
system has no empty clause.
-/

namespace Redundancy

open Finset Filter

theorem Bridge.fregeRulesSound : FregeRulesSound := fun _ _ _ _ h hp => Frege.rule_sound h hp

theorem Bridge.fregeImplicationallyComplete : FregeImplicationallyComplete :=
  fun _ As B h => Frege.implicationally_complete As B h

theorem Bridge.fregeSound : FregeSound := fun _ _ _ h => Frege.refutes_unsat h

theorem Bridge.fregeSimulatesLK : FregeSimulatesLK := by
  intro n F L hF h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    obtain ⟨C, hC, -⟩ := Bridge.lkSound 0 F L h (fun x => x.elim0)
    have hC0 : C = ∅ := Finset.eq_empty_of_isEmpty C
    exact hF (hC0 ▸ hC)
  · exact Frege.frege_of_lk ⟨0, hn⟩ hF h

/-- The CNF of a 3-XOR system has no empty clause. -/
theorem Frege.empty_notMem_xor3_cnf {n m : ℕ} (X : Xor3 n m) : (∅ : Clause n) ∉ X.cnf := by
  intro h
  unfold Xor3.cnf at h
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h
  have hmem : (X.i t.1, !t.2.1) ∈ (∅ : Clause n) := by
    rw [← ht]; simp
  simp at hmem

open Classical in
/-- **Proposition 11(a), for Frege.** From Proposition 11(a) for LK and the simulation. -/
theorem Bridge.random3Xor_fregeUpperBound : Random3XorFregeUpperBound := by
  intro ε hε
  filter_upwards [Bridge.random3Xor_upperBounds ε hε] with M hM
  refine hM.trans (Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_))
  rw [Finset.mem_filter] at hω ⊢
  refine ⟨hω.1, fun rhs m e hU => ?_⟩
  obtain ⟨-, ⟨L, hL, hsize⟩, -⟩ := hω.2 rhs m e hU
  obtain ⟨π, hπ, hs⟩ := Bridge.fregeSimulatesLK _ _ L (Frege.empty_notMem_xor3_cnf _) hL
  exact ⟨π, hπ, hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 4))⟩

/-- **SR⁻ does not polynomially simulate the Frege system.** Apply `SRDoesNotSimulateLK` to the
polynomial `x ↦ C (200000 x⁴ + 1)^k` and translate the LK refutation. -/
theorem Bridge.srDoesNotSimulateFrege : SRDoesNotSimulateFrege := by
  intro q ⟨C, k, hq⟩
  have hq' : Poly (fun x => C * (200000 * x ^ 4 + 1) ^ k) := by
    refine ⟨C * 200001 ^ k, 4 * k, fun x => ?_⟩
    have h1 : 200000 * x ^ 4 + 1 ≤ 200001 * (x + 1) ^ 4 := by
      have h2 : x ^ 4 ≤ (x + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h3 : 1 ≤ (x + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      omega
    calc C * (200000 * x ^ 4 + 1) ^ k ≤ C * (200001 * (x + 1) ^ 4) ^ k :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 k)
      _ = C * 200001 ^ k * (x + 1) ^ (4 * k) := by rw [mul_pow, ← pow_mul, ← mul_assoc]
  obtain ⟨n, m, X, L, hU, hUc, hocc, hL, hlow⟩ := Bridge.srDoesNotSimulateLK _ hq'
  obtain ⟨π, hπ, hs⟩ := Bridge.fregeSimulatesLK n X.cnf L (Frege.empty_notMem_xor3_cnf X) hL
  refine ⟨n, m, X, π, hU, hUc, hocc, hπ, fun R E hE => ?_⟩
  have h : C * (200000 * lkSize L ^ 4 + 1) ^ k < E.length := hlow R E hE
  have h' : q (fregeSize π) ≤ C * (200000 * lkSize L ^ 4 + 1) ^ k :=
    calc q (fregeSize π) ≤ C * (fregeSize π + 1) ^ k := hq _
      _ ≤ C * (200000 * lkSize L ^ 4 + 1) ^ k :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) k)
  exact lt_of_le_of_lt h' h

/-- **The closed form of the elimination loss.** One step maps `y = E + r` to
`r² + 4y²`, and `5(r² + 4y² + r + 1) ≤ (5(y + 1))²` because `r ≤ y`. -/
theorem Bridge.eliminationBlowup_closedForm : EliminationBlowupClosedForm := by
  have key : ∀ r k s : ℕ,
      5 * (eliminationBlowup r k s + r + 1) ≤ (5 * (s + r + 1)) ^ 2 ^ k := by
    intro r k
    induction k with
    | zero => intro s; simp [eliminationBlowup]
    | succ k ih =>
      intro s
      have h2 : (5 * (eliminationBlowup r k s + r + 1)) ^ 2 ≤
          ((5 * (s + r + 1)) ^ 2 ^ k) ^ 2 := Nat.pow_le_pow_left (ih s) 2
      rw [pow_succ, pow_mul]
      refine le_trans ?_ h2
      simp only [eliminationBlowup]
      generalize eliminationBlowup r k s = E
      nlinarith [Nat.zero_le (E * E), Nat.zero_le (E * r), Nat.zero_le E, Nat.zero_le r]
  intro r k s
  refine ⟨key r k s, fun b hb => ?_⟩
  have := key r k s
  omega

end Redundancy
