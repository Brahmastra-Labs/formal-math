import Redundancy.Foundations.RigidFamilyProof

/-!
# Binomial terms

Monotonicity and the maximum of the terms `C(n, k) x^k`. Used for the discussion after Theorem 4.
-/

namespace Redundancy

namespace NearAutomorphism

open Finset

section Entropy

/-- The binomial term `C(N,k) A^k (N−A)^{N−k}`. -/
def bterm (N A k : ℕ) : ℕ := N.choose k * (A ^ k * (N - A) ^ (N - k))

theorem bterm_succ (N A k : ℕ) (hk : k < N) :
    bterm N A (k + 1) * ((k + 1) * (N - A)) = bterm N A k * ((N - k) * A) := by
  unfold bterm
  have h1 := Nat.choose_succ_right_eq N k
  have h2 : N - k = (N - (k + 1)) + 1 := by omega
  rw [h2, pow_succ, pow_succ]
  calc N.choose (k + 1) * (A ^ k * A * (N - A) ^ (N - (k + 1))) * ((k + 1) * (N - A))
      = (N.choose (k + 1) * (k + 1)) * (A ^ k * A * (N - A) ^ (N - (k + 1)) * (N - A)) := by ring
    _ = (N.choose k * (N - k)) * (A ^ k * A * (N - A) ^ (N - (k + 1)) * (N - A)) := by rw [h1]
    _ = _ := by rw [h2]; ring

theorem bterm_le_up (N A k : ℕ) (hk : k < A) (hA : A ≤ N) : bterm N A k ≤ bterm N A (k + 1) := by
  have h := bterm_succ N A k (by omega)
  have hle : (k + 1) * (N - A) ≤ (N - k) * A := by
    have : (k + 1) * (N - A) + (N * (A - (k + 1)) + A) = (N - k) * A := by
      zify [hA, (by omega : k ≤ N), (by omega : k + 1 ≤ A)]
      ring
    omega
  have hpos : 0 < (N - k) * A := Nat.mul_pos (by omega) (by omega)
  have : bterm N A k * ((N - k) * A) ≤ bterm N A (k + 1) * ((N - k) * A) := by
    rw [← h]; exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right this hpos

theorem bterm_le_down (N A k : ℕ) (hk : A ≤ k) (hkN : k < N) :
    bterm N A (k + 1) ≤ bterm N A k := by
  have h := bterm_succ N A k hkN
  have hle : (N - k) * A ≤ (k + 1) * (N - A) := by
    have : (N - k) * A + (N * (k + 1 - A) - A) = (k + 1) * (N - A) := by
      have h3 : A ≤ N * (k + 1 - A) := by
        have : 1 ≤ k + 1 - A := by omega
        nlinarith
      zify [(by omega : A ≤ N), (by omega : k ≤ N), (by omega : A ≤ k + 1), h3]
      ring
    omega
  have hpos : 0 < (k + 1) * (N - A) := Nat.mul_pos (by omega) (by omega)
  have : bterm N A (k + 1) * ((k + 1) * (N - A)) ≤ bterm N A k * ((k + 1) * (N - A)) := by
    rw [h]; exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right this hpos

theorem bterm_le_max (N A k : ℕ) (hA : A ≤ N) (hk : k ≤ N) : bterm N A k ≤ bterm N A A := by
  rcases le_total k A with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, A = k + j := ⟨A - k, by omega⟩
    clear h
    induction j generalizing k with
    | zero => simp
    | succ j ih =>
      calc bterm N (k + (j + 1)) k ≤ bterm N (k + (j + 1)) (k + 1) :=
            bterm_le_up N _ k (by omega) hA
        _ ≤ bterm N (k + (j + 1)) (k + 1 + j) := by
            have := ih (k + 1) (by omega) (by omega)
            rwa [show k + 1 + j = k + (j + 1) by ring] at this ⊢
        _ = _ := by rw [show k + 1 + j = k + (j + 1) by ring]
  · obtain ⟨j, rfl⟩ : ∃ j, k = A + j := ⟨k - A, by omega⟩
    clear h
    induction j with
    | zero => simp
    | succ j ih =>
      calc bterm N A (A + (j + 1)) = bterm N A (A + j + 1) := by rw [add_assoc]
        _ ≤ bterm N A (A + j) := bterm_le_down N A (A + j) (by omega) (by omega)
        _ ≤ _ := ih (by omega)

/-- **The lower entropy bound for a binomial.** `N^N ≤ (N + 1) C(N, A) A^A (N − A)^{N − A}`. -/
theorem pow_le_succ_mul_choose (N A : ℕ) (hA : A ≤ N) :
    N ^ N ≤ (N + 1) * (N.choose A * (A ^ A * (N - A) ^ (N - A))) := by
  have h := add_pow (A : ℕ) (N - A) N
  rw [Nat.add_sub_cancel' hA] at h
  rw [h]
  calc ∑ k ∈ range (N + 1), A ^ k * (N - A) ^ (N - k) * N.choose k
      = ∑ k ∈ range (N + 1), bterm N A k := by
        refine Finset.sum_congr rfl fun k _ => ?_; unfold bterm; ring
    _ ≤ ∑ _k ∈ range (N + 1), bterm N A A :=
        Finset.sum_le_sum fun k hk => bterm_le_max N A k hA (by
          have := Finset.mem_range.mp hk; omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; rfl

end Entropy

end NearAutomorphism

end Redundancy
