import Redundancy.Models.Regular.ResidualUnsatCount
import Redundancy.Models.Regular.BinomialEstimates

/-!
# Entropy estimates for the residual formula

Factorial and binomial estimates that make the first moment of `ResidualUnsatCount.lean` small.
Serves the discussion after Theorem 4.
-/

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting Finset RandomClauses.FixedClauseThreshold

variable {P N n : ℕ}

/-- Binomial coefficients are increasing on the left half of their row. -/
theorem choose_le_of_le_of_le_half (M K A : ℕ) (hKA : K ≤ A) (hA : A ≤ M / 2) :
    M.choose K ≤ M.choose A := by
  induction A, hKA using Nat.le_induction with
  | base => rfl
  | succ A hKA ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Comparing binomial coefficients compares the complementary factorial
products in the opposite direction. -/
theorem factorial_product_le_of_choose_le {M K A : ℕ} (hK : K ≤ M) (hA : A ≤ M)
    (hchoose : M.choose K ≤ M.choose A) :
    A.factorial * (M - A).factorial ≤ K.factorial * (M - K).factorial := by
  have eA : M.choose A * (A.factorial * (M - A).factorial) = M.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hA
  have eK : M.choose K * (K.factorial * (M - K).factorial) = M.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hK
  have hmul : M.choose A * (A.factorial * (M - A).factorial) ≤
      M.choose A * (K.factorial * (M - K).factorial) := by
    calc
      M.choose A * (A.factorial * (M - A).factorial) = M.factorial := eA
      _ = M.choose K * (K.factorial * (M - K).factorial) := eK.symm
      _ ≤ M.choose A * (K.factorial * (M - K).factorial) :=
        Nat.mul_le_mul_right _ hchoose
  exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hA)

/-- The exact numerical slack at the `5/12` split. -/
theorem residual_tenth_numeric_gap :
    10 * (5 ^ 5 * 7 ^ 11) ≤ 7 * 12 ^ 12 := by
  norm_num

/-- Raising the concrete `5/12` numerical gap to an arbitrary natural power. -/
theorem residual_tenth_numeric_gap_pow (q : ℕ) :
    10 ^ q * (7 ^ (4 * q) * ((5 * q) ^ (5 * q) * (7 * q) ^ (7 * q))) ≤
      7 ^ q * (12 * q) ^ (12 * q) := by
  have h := Nat.pow_le_pow_left residual_tenth_numeric_gap q
  have hqpow : q ^ (q * 5) * q ^ (q * 7) = q ^ (12 * q) := by
    rw [← pow_add]
    congr 1
    ring
  have h7 : (7 ^ 4) ^ q * (7 ^ 7) ^ q = (7 ^ 11) ^ q := by
    rw [← Nat.mul_pow, ← pow_add]
  calc
    10 ^ q * (7 ^ (4 * q) * ((5 * q) ^ (5 * q) * (7 * q) ^ (7 * q))) =
        (10 * (5 ^ 5 * 7 ^ 11)) ^ q * q ^ (12 * q) := by
          rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
          rw [Nat.pow_mul 7 4 q, Nat.pow_mul 5 5 q, Nat.pow_mul 7 7 q]
          rw [Nat.mul_pow, ← hqpow, ← h7]
          ring
    _ ≤ (7 * 12 ^ 12) ^ q * q ^ (12 * q) := Nat.mul_le_mul_right _ h
    _ = 7 ^ q * (12 * q) ^ (12 * q) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      ring

/-- The binomial entropy lower bound and the numerical gap give a fully
integral factorial estimate. -/
theorem residual_factorial_entropy_nat (q : ℕ) :
    10 ^ q * (7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial)) ≤
      (12 * q + 1) * 7 ^ q * (12 * q).factorial := by
  by_cases hq : q = 0
  · subst q
    norm_num
  have hq1 : 0 < q := Nat.pos_of_ne_zero hq
  have hsub : 12 * q - 5 * q = 7 * q := by omega
  have hchoose : (12 * q).choose (5 * q) * ((5 * q).factorial * (7 * q).factorial) =
      (12 * q).factorial := by
    simpa [mul_assoc, hsub] using
      (Nat.choose_mul_factorial_mul_factorial (n := 12 * q) (k := 5 * q) (by omega))
  have hp := Redundancy.NearAutomorphism.pow_le_succ_mul_choose (12 * q) (5 * q) (by omega)
  rw [hsub] at hp
  have hent : (12 * q) ^ (12 * q) * ((5 * q).factorial * (7 * q).factorial) ≤
      (12 * q + 1) * ((5 * q) ^ (5 * q) * (7 * q) ^ (7 * q)) * (12 * q).factorial := by
    calc
      (12 * q) ^ (12 * q) * ((5 * q).factorial * (7 * q).factorial) ≤
          ((12 * q + 1) * ((12 * q).choose (5 * q) *
            ((5 * q) ^ (5 * q) * (7 * q) ^ (7 * q)))) *
              ((5 * q).factorial * (7 * q).factorial) := Nat.mul_le_mul_right _ hp
      _ = (12 * q + 1) * ((5 * q) ^ (5 * q) * (7 * q) ^ (7 * q)) *
          ((12 * q).choose (5 * q) * ((5 * q).factorial * (7 * q).factorial)) := by ring
      _ = _ := by rw [hchoose]
  have hgap := residual_tenth_numeric_gap_pow q
  have hmult := Nat.mul_le_mul_right ((12 * q + 1) * (12 * q).factorial) hgap
  have hleft := Nat.mul_le_mul_left (10 ^ q * 7 ^ (4 * q)) hent
  have hbridge :
      (10 ^ q * 7 ^ (4 * q)) *
          ((12 * q) ^ (12 * q) * ((5 * q).factorial * (7 * q).factorial)) ≤
        ((12 * q + 1) * (12 * q).factorial) *
          (7 ^ q * (12 * q) ^ (12 * q)) := by
    calc
      _ ≤ (10 ^ q * 7 ^ (4 * q)) *
          ((12 * q + 1) * ((5 * q) ^ (5 * q) * (7 * q) ^ (7 * q)) *
            (12 * q).factorial) := hleft
      _ = ((12 * q + 1) * (12 * q).factorial) *
          (10 ^ q * (7 ^ (4 * q) * ((5 * q) ^ (5 * q) * (7 * q) ^ (7 * q)))) := by ring
      _ ≤ _ := by
        convert hmult using 1 <;> ring
  have hfinal : (12 * q) ^ (12 * q) *
      (10 ^ q * (7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial))) ≤
      (12 * q) ^ (12 * q) * ((12 * q + 1) * 7 ^ q * (12 * q).factorial) := by
    convert hbridge using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (Nat.mul_pos (by omega) hq1))

/-- Real-valued form of `residual_factorial_entropy_nat`. -/
theorem residual_factorial_entropy_ratio (q : ℕ) :
    ((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ) /
        ((12 * q).factorial : ℝ) ≤
      ((12 * q + 1 : ℕ) : ℝ) * ((7 : ℝ) / 10) ^ q := by
  have hnat := residual_factorial_entropy_nat q
  have hreal : (10 : ℝ) ^ q *
      ((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ) ≤
      ((12 * q + 1 : ℕ) : ℝ) * (7 : ℝ) ^ q * ((12 * q).factorial : ℝ) := by
    exact_mod_cast hnat
  have hF : (0 : ℝ) < ((12 * q).factorial : ℝ) := by positivity
  have hdiv : ((10 : ℝ) ^ q *
      ((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ)) /
        ((12 * q).factorial : ℝ) ≤
      ((12 * q + 1 : ℕ) : ℝ) * (7 : ℝ) ^ q :=
    (div_le_iff₀ hF).mpr hreal
  have h10 : 0 < (10 : ℝ) ^ q := by positivity
  have hscale : (10 : ℝ) ^ q * ((7 : ℝ) / 10) ^ q = 7 ^ q := by
    rw [div_pow]
    field_simp
  refine le_of_mul_le_mul_left ?_ h10
  calc
    (10 : ℝ) ^ q *
        (((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ) /
          ((12 * q).factorial : ℝ)) =
        ((10 : ℝ) ^ q *
          ((7 ^ (4 * q) * ((5 * q).factorial * (7 * q).factorial) : ℕ) : ℝ)) /
          ((12 * q).factorial : ℝ) := (mul_div_assoc _ _ _).symm
    _ ≤ ((12 * q + 1 : ℕ) : ℝ) * (7 : ℝ) ^ q := hdiv
    _ = (10 : ℝ) ^ q * (((12 * q + 1 : ℕ) : ℝ) * ((7 : ℝ) / 10) ^ q) := by
      rw [← hscale]
      ring

end Regular

end Redundancy
