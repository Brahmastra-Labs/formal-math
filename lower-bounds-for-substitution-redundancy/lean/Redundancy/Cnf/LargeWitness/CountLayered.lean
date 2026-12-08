import Redundancy.Cnf.MapBound.CoveredHeavyBound
import Redundancy.Cnf.LargeWitness.CountFinite
import Redundancy.Cnf.LargeWitness.FinitePackage

/-!
# Forced values: the counting step

The number of witnesses with forced values is bounded through the local deficit and the map bound.
Used for the case of many moved variables in Theorem 2.
-/

/-! ## `UnionClosedWitness` and the lower bound

* `shellS P = 4 · bcDupC P` (size of the local sets), `shellJs P = 128 γ + 8` (number of shells,
  `γ = gammaClose P`), `shellK P` (the factor by which the line width is retuned): explicit
  constants in `P`.
* `sparse_cand`: the candidate inequality of at one sample, from local deficit, map bound with the
  gap
  (above
  the expansion radius: `cand_large`) and from near-rigidity (below it: `cand_small`).
* **`largeWitness_of_threeValues`**: at one sample, the model events, local deficit, map bound and
  `BlockSat3 (layF ω) (shellS P)`
  give `UnionClosedWitness P N K (mgG P N 1 2) ω` for every `K ≥ shellK P` (and `restrWdK P N K ≥
  1`). -/

namespace Redundancy

namespace Cnf

namespace Critical

namespace Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### Constants -/

/-- The size of the local centre sets. -/
def shellS (P : ℕ) : ℕ := 4 * bcDupC P
/-- The number of shells. -/
def shellJs (P : ℕ) : ℕ := 128 * gammaClose P + 8
/-- The size factor of the outer shell. -/
def shellX (P : ℕ) : ℕ := restrM P ^ shellJs P
/-- The size factor of the zone. -/
def shellZc (P : ℕ) : ℕ := restrM P ^ (2 * shellS P + 2) * (1 + restrM P * bcDupC P)
/-- The band ratio. -/
def shellL (P : ℕ) : ℕ := 64 * shellJs P * (2 * P) * shellZc P * shellX P
/-- The first hub threshold. -/
def shellTh (P : ℕ) : ℕ := 8 * shellX P * restrCw P
/-- The constant of the pool inequality. -/
def shellC0 (P : ℕ) : ℕ :=
  56 * shellJs P * (2 * P) * (shellTh P * shellL P ^ (8 * (2 * P) * shellJs P)) * shellZc P +
    8 * shellJs P * (2 * P) * shellX P
/-- **The retuning factor of the line width.** -/
def shellK (P : ℕ) : ℕ := shellC0 P * (restrM P + 1) * (2 * P) + shellX P

theorem shellJs_pos (P : ℕ) : 0 < shellJs P := by unfold shellJs; omega

theorem shellX_ge (P : ℕ) (hP : 1 ≤ P) : 7 ≤ shellX P := by
  unfold shellX
  have h1 : 7 ≤ restrM P := by unfold restrM; omega
  calc 7 ≤ restrM P := h1
    _ = restrM P ^ 1 := (pow_one _).symm
    _ ≤ restrM P ^ shellJs P := Nat.pow_le_pow_right (by omega) (shellJs_pos P)

theorem shellZc_pos (P : ℕ) : 0 < shellZc P := by
  unfold shellZc
  have : 0 < restrM P := by unfold restrM; omega
  positivity

/-- `restrWd ≤ (restrM + 1) · mgG`. -/
theorem restrWd_le_mgG (hP : 8 ≤ P) (N : ℕ) : restrWd P N ≤ (restrM P + 1) * mgG P N 1 2 := by
  have hM0 : 0 < restrM P + 1 := by omega
  -- first term
  have h1 : restrWd P N ≤ (restrM P + 1) * ((P - 4) * (mgT P N + 1)) := by
    have ha : restrWd P N < (restrM P + 1) * (mgT P N + 1) := by
      unfold mgT
      exact Nat.lt_mul_div_succ _ hM0
    have hb : mgT P N + 1 ≤ (P - 4) * (mgT P N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    exact ha.le.trans (Nat.mul_le_mul_left _ hb)
  -- second term
  have h2 : restrWd P N ≤ (sparseR (2 * P) (N * 3) / (2 * P) + 1) / (8 * 1 * 2) := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hA : sparseA (2 * P) * (32 * P) ≤ restrCw P := by
      have hpow : sparseA (2 * P) ≤ (108 * P) ^ (4 * P + 1) := by
        unfold sparseA
        calc 2 ^ (40 + 3 * (2 * P)) ≤ 2 ^ (9 * (4 * P + 1)) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (2 ^ 9) ^ (4 * P + 1) := pow_mul _ _ _
          _ ≤ (108 * P) ^ (4 * P + 1) := Nat.pow_le_pow_left (by omega) _
      have hc : 1 ≤ bcDupC P := by unfold bcDupC; exact Nat.mul_pos (by omega) (by omega)
      unfold restrCw
      calc sparseA (2 * P) * (32 * P) ≤ (108 * P) ^ (4 * P + 1) * (32 * P) :=
            Nat.mul_le_mul_right _ hpow
        _ = (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * 1)) * 4 := by ring
        _ ≤ (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * bcDupC P)) * 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)))
    have hA0 : 0 < sparseA (2 * P) := by unfold sparseA; positivity
    have hwd : restrWd P N ≤ N * 3 / sparseA (2 * P) / (32 * P) := by
      rw [restrWd_eq, Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left hA (Nat.mul_pos hA0 (by omega))
    have h3 : restrWd P N * (32 * P) ≤ N * 3 / sparseA (2 * P) :=
      (Nat.mul_le_mul_right _ hwd).trans (Nat.div_mul_le_self _ _)
    have h4 : restrWd P N * (8 * 1 * 2) * (2 * P) ≤ sparseR (2 * P) (N * 3) := by
      unfold sparseR sparseK
      have : restrWd P N * (8 * 1 * 2) * (2 * P) = restrWd P N * (32 * P) := by ring
      omega
    have h5 := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * P)).mpr h4
    omega
  unfold mgG
  rcases le_total ((P - 4) * (mgT P N + 1))
    ((sparseR (2 * P) (N * 3) / (2 * P) + 1) / (8 * 1 * 2)) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]
    exact h2.trans (Nat.le_mul_of_pos_left _ hM0)

/-! ### The candidate inequality at one sample -/

theorem gap_arith {γ μn : ℕ} (hgap : μn < 16 * γ) :
    (128 * γ + 8 + 8) * μn + 16 ≤ 16 * γ * (128 * γ + 8) := by
  obtain ⟨m', hm'⟩ : ∃ m', 16 * γ = m' + 1 := ⟨16 * γ - 1, by omega⟩
  have hJ : 128 * γ + 8 = 8 * m' + 16 := by omega
  rw [hm', hJ]
  have h1 : (8 * m' + 16 + 8) * μn ≤ (8 * m' + 16 + 8) * m' :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (8 * m' + 16 + 8) * m' + 16 = (m' + 1) * (8 * m' + 16) := by ring
  omega

/-! ### `UnionClosedWitness` at one sample -/

/-- The numerical facts for `closedWitnessU_of_cand`. -/
theorem l3_numerics (hP : 8 ≤ P) {K M : ℕ} (hK : shellK P ≤ K) (hw1 : 1 ≤ restrWdK P N K)
    (hM : mgG P N 1 2 ≤ 2 * P * M) :
    shellX P * (2 * restrWdK P N K + 1) ≤ restrK P N ∧
    16 * (N * 3) * shellX P ≤ shellL P * shellTh P * restrK P N ∧
    shellC0 P * (2 * restrWdK P N K + 1) < 4 * M ∧ 4 ≤ restrK P N := by
  have hX7 := shellX_ge P (by omega)
  have hXK : shellX P ≤ K := le_trans (Nat.le_add_left _ _) hK
  have hCK : shellC0 P * (restrM P + 1) * (2 * P) ≤ K := le_trans (Nat.le_add_right _ _) hK
  have hKw : K * restrWdK P N K ≤ restrWd P N := by
    unfold restrWdK; exact Nat.mul_div_le _ _
  have hk4 : 4 * restrWd P N ≤ restrK P N := by
    unfold restrWd; exact Nat.mul_div_le _ _
  have hXw : shellX P * restrWdK P N K ≤ restrWd P N :=
    (Nat.mul_le_mul_right _ hXK).trans hKw
  have hwd1 : 1 ≤ restrWd P N := by
    have : 1 * 1 ≤ shellX P * restrWdK P N K := Nat.mul_le_mul (by omega) hw1
    omega
  refine ⟨?_, ?_, ?_, by omega⟩
  · have : shellX P * (2 * restrWdK P N K + 1) ≤ 3 * (shellX P * restrWdK P N K) := by
      have h1 : shellX P * 1 ≤ shellX P * restrWdK P N K := Nat.mul_le_mul_left _ hw1
      have h2 : shellX P * (2 * restrWdK P N K + 1) =
          2 * (shellX P * restrWdK P N K) + shellX P * 1 := by ring
      omega
    omega
  · have hCw0 : 0 < restrCw P := by unfold restrCw bcDupC; positivity
    have hn : N * 3 < restrCw P * (restrWd P N + 1) := by
      rw [restrWd_eq]; exact Nat.lt_mul_div_succ _ hCw0
    have hn2 : 2 * (N * 3) ≤ restrCw P * restrK P N := by
      have h1 : restrCw P * (restrWd P N + 1) ≤ restrCw P * (2 * restrWd P N) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * (restrCw P * (2 * restrWd P N)) = restrCw P * (4 * restrWd P N) := by ring
      have h3 : restrCw P * (4 * restrWd P N) ≤ restrCw P * restrK P N := Nat.mul_le_mul_left _ hk4
      omega
    have hL1 : 1 ≤ shellL P := by
      unfold shellL
      have := shellJs_pos P
      have := shellZc_pos P
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) ‹_›) (by omega))
        ‹_›) (by omega)
    calc 16 * (N * 3) * shellX P = 8 * shellX P * (2 * (N * 3)) := by ring
      _ ≤ 8 * shellX P * (restrCw P * restrK P N) := Nat.mul_le_mul_left _ hn2
      _ = 1 * (shellTh P * restrK P N) := by unfold shellTh; ring
      _ ≤ shellL P * (shellTh P * restrK P N) := Nat.mul_le_mul_right _ hL1
      _ = _ := by ring
  · have hg := restrWd_le_mgG hP N
    have hpos : 0 < (restrM P + 1) * (2 * P) := Nat.mul_pos (by omega) (by omega)
    refine Nat.lt_of_mul_lt_mul_left (a := (restrM P + 1) * (2 * P)) ?_
    have h1 : (restrM P + 1) * (2 * P) * (shellC0 P * (2 * restrWdK P N K + 1)) ≤
        3 * (K * restrWdK P N K) := by
      calc (restrM P + 1) * (2 * P) * (shellC0 P * (2 * restrWdK P N K + 1))
          ≤ (restrM P + 1) * (2 * P) * (shellC0 P * (3 * restrWdK P N K)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 3 * (shellC0 P * (restrM P + 1) * (2 * P) * restrWdK P N K) := by ring
        _ ≤ 3 * (K * restrWdK P N K) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCK)
    have h2 : 4 * restrWd P N ≤ (restrM P + 1) * (2 * P) * (4 * M) := by
      calc 4 * restrWd P N ≤ 4 * ((restrM P + 1) * mgG P N 1 2) := Nat.mul_le_mul_left _ hg
        _ ≤ 4 * ((restrM P + 1) * (2 * P * M)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
        _ = _ := by ring
    omega

/-! ### The lower bound -/

end Sparse

end Critical

end Cnf

end Redundancy
