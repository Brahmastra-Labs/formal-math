import Redundancy.Cnf.LargeWitness.ClosePackage
import Redundancy.Cnf.LargeWitness.Finite
import Redundancy.Cnf.Critical.GraphWalks

/-!
# The package with supports

The package of restrictions with their supports exported, and the SR⁻ lower bound from the pointwise
statement on union-closed witnesses. Used for Theorem 2.
-/

/-! ## The lower bound from union-closed witnesses

* `UnionClosedWitness P N K g ω`: **the one statement that is left.** For every restriction `ρ` with
  `PeelRel` and at most `restrWdK + 1` fixed variables, every line `A` of width at most
  `restrWdK = restrWd / K` that is block-satisfiable with `ρ` on all sets of `2 bcDupC · restrK`
  centres, and every witness with at least `g` exceptional clauses and no small core, there
  is a `ClosedWitnessU`. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open _root_.Redundancy.Cnf.Sparse

variable {n : ℕ}

open Classical in
/-- **The restrictions with their peeling property and their support bound.** -/
theorem exists_crit2Families_supp {F : Finset (Pattern n)}
    {Δ R d R₀ R' a a₁ s w b K : ℕ} (hF : CNF3SparseD F Δ R) (hΔ : 1 ≤ Δ) (hocc : Occ2 F)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R₀ → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * Δ < d) (hR : Δ * R' ≤ R₀) (hsr : SmallRobust F 2 (2 * (d * (3 * Δ + 3))))
    (hA : 2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) ≤ 2 ^ a₁)
    (ha8 : 8 * (d * (3 * Δ + 3)) * a₁ ≤ a) (hs : 16 * (3 * Δ) ^ 2 ≤ 2 ^ s) (ha : 6 * s ≤ a)
    (hy : 2 * (F.card * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2) +
      (8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 + 2 * n * ((1 / 2 : ℝ) ^ a) ^ 2 *
        ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * (d * (3 * Δ + 3))))) ≤
      (1 / 2 : ℝ) ^ a * (w + 1) / 4)
    (hb : 4 * (b + 1) * 2 ^ a ≤ w + 1)
    (hK : (n : ℝ) * (1 / 2 : ℝ) ^ a + 2 * (F.card * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2) +
      (8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 + 2 * n * ((1 / 2 : ℝ) ^ a) ^ 2 *
        ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * (d * (3 * Δ + 3))))) ≤
      (K : ℝ) / 2) :
    ∃ (N : ℕ) (ρ : Fin N → Pattern n), 0 < N ∧
      (∀ i, PeelRel F (ρ i) R' (2 * (d * (3 * Δ + 3)))) ∧ (∀ i, (ρ i).support.card ≤ K) ∧
      ∀ A : Pattern n, w < A.width → 2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N := by
  have hc0 : 0 < d * (3 * Δ + 3) := Nat.mul_pos (by omega) (by omega)
  have hhalf := pW_le_half (Δ := Δ) (a := a) hc0 hA ha8
  obtain ⟨N, ρ, hN, -, hsupp, -, hpeel, hspread⟩ :=
    peelSafeRestrictions (R' := R') (c := 2 * (d * (3 * Δ + 3))) (b := b + 1) hF hΔ hocc hs ha
      (fun E _ => (qPeel_le_W hF hlit hexp hd hR hsr hA ha8 E).trans hhalf)
      (sum_qPeel_le hF hlit hexp hd hR hsr hA ha8) hy hb hK
  refine ⟨N, ρ, hN, hpeel, hsupp, fun A hA' => ?_⟩
  have h := hspread A hA'
  rw [pow_succ] at h
  generalize 2 ^ b = P at h ⊢
  have e : P * 2 * (univ.filter fun i => Compat (ρ i) A).card =
      2 * (P * (univ.filter fun i => Compat (ρ i) A).card) := by ring
  omega

namespace Sparse

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-- Real arithmetic for the support bound. -/
theorem supp_arith {p n Y X w : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n) (hY : 8 ≤ Y) (hp4 : p ≤ 1 / 4)
    (h2 : 8 * p * n * Y ≤ w + 1) (hX : X ≤ p * (w + 1) / 4) : n * p + X ≤ (w + 1) / 2 := by
  have hpn : 0 ≤ p * n := mul_nonneg hp hn
  have h1 := mul_le_mul_of_nonneg_left hY hpn
  have hw0 : 0 ≤ w + 1 := le_trans (by positivity) h2
  have h3 := mul_le_mul_of_nonneg_right hp4 hw0
  linarith

/-! ### The package with supports -/

/-! ### `LargeWitnessBound` from union-closed witnesses -/

/-! ### The lower bound -/

end Sparse

end Critical

end Cnf

end Redundancy
