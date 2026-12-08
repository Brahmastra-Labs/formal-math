import Redundancy.Cnf.Critical.RadiusConstants

/-!
# Constants of the restrictions for two critical clauses

The explicit constants of the restrictions used for Theorem 2, as functions of `P` and `N`.
-/

namespace Redundancy

namespace Cnf

namespace Critical

namespace Sparse

open Redundancy.Cnf.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Filter

variable {P N : ℕ}

/-! ### The constants -/

def restrM (P : ℕ) : ℕ := 1 + 3 * (2 * P)
def restrA1 (P : ℕ) : ℕ := 5 * restrM P + 1
def restrS (P : ℕ) : ℕ := 6 * (2 * P) + 4
def restrW (P : ℕ) : ℕ := (2 * (restrM P ^ 4 * 2 ^ restrM P)) ^ (4 * bcDupC P)
def restrY (P : ℕ) : ℕ := 2 * P * 2 ^ (11 * restrS P) + 8 + 2 * restrW P
def restrCw (P : ℕ) : ℕ := (108 * P) ^ (4 * P + 1) * (2 * P) * (2 * (2 * bcDupC P)) * 4
def restrK (P N : ℕ) : ℕ := bcDupR P N / (2 * (2 * bcDupC P))
def restrWd (P N : ℕ) : ℕ := restrK P N / 4

theorem restrWd_eq (P N : ℕ) : restrWd P N = N * 3 / restrCw P := by
  unfold restrWd restrK bcDupR bcDupRexp restrCw
  simp only [Nat.div_div_eq_div_mul]

theorem bcr_hA (P : ℕ) : 2 * ((1 + 3 * (2 * P)) ^ 4 * 2 ^ (1 + 3 * (2 * P))) ≤ 2 ^ restrA1 P := by
  have hM : restrM P < 2 ^ restrM P := Nat.lt_two_pow_self
  have h4 : restrM P ^ 4 ≤ (2 ^ restrM P) ^ 4 := Nat.pow_le_pow_left hM.le 4
  have e : 2 ^ restrA1 P = 2 * ((2 ^ restrM P) ^ 4 * 2 ^ restrM P) := by
    unfold restrA1; rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
  rw [e]
  unfold restrM at h4 ⊢
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)

theorem bcr_hs (P : ℕ) : 16 * (3 * (2 * P)) ^ 2 ≤ 2 ^ restrS P := by
  have h : 3 * (2 * P) < 2 ^ (3 * (2 * P)) := Nat.lt_two_pow_self
  have h2 : (3 * (2 * P)) ^ 2 ≤ (2 ^ (3 * (2 * P))) ^ 2 := Nat.pow_le_pow_left h.le 2
  have e : 2 ^ restrS P = 16 * (2 ^ (3 * (2 * P))) ^ 2 := by
    unfold restrS; rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; ring
  rw [e]; exact Nat.mul_le_mul_left _ h2

/-! ### The lower bound at one sample -/

/-! ### With high probability -/

theorem eventually_bcrWd_ge (hP : 1 ≤ P) (M : ℕ) : ∀ᶠ N : ℕ in atTop, M ≤ restrWd P N := by
  filter_upwards [eventually_ge_atTop (restrCw P * M)] with N hN
  rw [restrWd_eq, Nat.le_div_iff_mul_le (by unfold restrCw bcDupC; positivity)]
  calc M * restrCw P = restrCw P * M := by ring
    _ ≤ N := hN
    _ ≤ N * 3 := by omega

end Sparse

end Critical

end Cnf

end Redundancy
