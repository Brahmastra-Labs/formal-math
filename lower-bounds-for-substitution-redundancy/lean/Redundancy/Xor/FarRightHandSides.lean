import Mathlib

/-!
# Right-hand sides far from satisfiable

Counting the right-hand sides for which some assignment violates at most `d` equations
(`card_close_mul_pow_le`). Serves the supporting statement
`Random3XorFarRightHandSides` (not in the paper).
-/

namespace Redundancy

namespace XorKernel

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `b` is `d`-close to the image of `P`: some assignment violates at most `d` coordinates. -/
def Close {N : ℕ} (P : (Fin N → Bool) → ι → Bool) (d : ℕ) (b : ι → Bool) : Prop :=
  ∃ v : Fin N → Bool, (univ.filter fun u => P v u ≠ b u).card ≤ d

omit [DecidableEq ι] in
/-- Sets of size at most `d` are few: `8^(m-d) · #{S : |S| ≤ d} ≤ 9^m`. -/
theorem card_small_sets_le (d : ℕ) :
    8 ^ (Fintype.card ι - d) * ((univ : Finset (Finset ι)).filter fun S => S.card ≤ d).card ≤
      9 ^ Fintype.card ι := by
  classical
  have hsum := Finset.sum_pow_mul_eq_add_pow (1 : ℕ) 8 (univ : Finset ι)
  rw [card_univ, show (1 : ℕ) + 8 = 9 by norm_num] at hsum
  rw [← hsum, mul_comm, ← smul_eq_mul, ← sum_const, ← powerset_univ]
  calc ∑ _S ∈ (univ : Finset ι).powerset.filter (fun S => S.card ≤ d),
        8 ^ (Fintype.card ι - d)
      ≤ ∑ S ∈ (univ : Finset ι).powerset.filter (fun S => S.card ≤ d),
        1 ^ S.card * 8 ^ (Fintype.card ι - S.card) := by
        refine sum_le_sum fun S hS => ?_
        rw [one_pow, one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by have := (mem_filter.mp hS).2; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

open Classical in
/-- **Close right-hand sides are few**: `8^(m-d) · #{d-close b} ≤ 2^N · 9^m`. -/
theorem card_close_le {N : ℕ} (P : (Fin N → Bool) → ι → Bool) (d : ℕ) :
    8 ^ (Fintype.card ι - d) * (univ.filter (Close P d)).card ≤ 2 ^ N * 9 ^ Fintype.card ι := by
  classical
  set Sm := (univ : Finset (Finset ι)).filter fun S => S.card ≤ d
  have hsub : univ.filter (Close P d) ⊆ ((univ : Finset (Fin N → Bool)) ×ˢ Sm).image
      fun p => fun u => xor (P p.1 u) (decide (u ∈ p.2)) := by
    intro b hb
    obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
    refine mem_image.mpr ⟨(v, univ.filter fun u => P v u ≠ b u),
      mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hv⟩⟩, ?_⟩
    funext u
    by_cases h : P v u = b u <;> simp [h]
    cases hP : P v u <;> cases hb' : b u <;> simp_all
  have h1 : (univ.filter (Close P d)).card ≤ 2 ^ N * Sm.card := by
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc 8 ^ (Fintype.card ι - d) * (univ.filter (Close P d)).card
      ≤ 8 ^ (Fintype.card ι - d) * (2 ^ N * Sm.card) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ N * (8 ^ (Fintype.card ι - d) * Sm.card) := by ring
    _ ≤ 2 ^ N * 9 ^ Fintype.card ι := Nat.mul_le_mul_left _ (card_small_sets_le d)

/-- The numerical step: `2^{16a} · 9^m ≤ 16^m` once `m ≥ 20a`. -/
theorem pow_arith {a m : ℕ} (hm : 20 * a ≤ m) : 2 ^ (16 * a) * 9 ^ m ≤ 16 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hc : 2 ^ 16 * 9 ^ 20 ≤ 16 ^ 20 := by norm_num
  calc 2 ^ (16 * a) * 9 ^ (20 * a + r) = (2 ^ 16 * 9 ^ 20) ^ a * 9 ^ r := by
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm 16 a, mul_comm 20 a, mul_assoc]
    _ ≤ (16 ^ 20) ^ a * 16 ^ r :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hc a) (Nat.pow_le_pow_left (by norm_num) r)
    _ = 16 ^ (20 * a + r) := by rw [← pow_mul, pow_add, mul_comm 20 a]

open Classical in
/-- **Far right-hand sides, in numbers.** With `N ≤ 12a` variables, `m ≥ 20a` equations and
`d ≤ a`: `2^a · #{d-close b} ≤ 2^m`, i.e. a uniformly random right-hand side is `d`-close with
probability at most `2^{-a}`. -/
theorem card_close_mul_pow_le {nv a d : ℕ} (P : (Fin nv → Bool) → ι → Bool) (hnv : nv ≤ 12 * a)
    (hm : 20 * a ≤ Fintype.card ι) (hd : d ≤ a) :
    2 ^ a * (univ.filter (Close P d)).card ≤ 2 ^ Fintype.card ι := by
  set m := Fintype.card ι
  set B := (univ.filter (Close P d)).card
  have h : 8 ^ (m - d) * B ≤ 2 ^ (12 * a) * 9 ^ m :=
    (card_close_le P d).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hnv))
  have hdm : d ≤ m := by omega
  have h8 : 8 ^ d * 8 ^ (m - d) = 8 ^ m := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < 8 ^ (m - d) := by positivity
  -- 2^a·B·8^(m-d) ≤ 2^(13a)·9^m ≤ 2^m·8^(m-d)
  have key : 2 ^ (13 * a) * 9 ^ m * 8 ^ d ≤ 2 ^ m * 8 ^ m := by
    have h1 : 8 ^ d ≤ 8 ^ a := Nat.pow_le_pow_right (by norm_num) hd
    have h2 := pow_arith hm
    calc 2 ^ (13 * a) * 9 ^ m * 8 ^ d ≤ 2 ^ (13 * a) * 9 ^ m * 8 ^ a := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (16 * a) * 9 ^ m := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]; ring
      _ ≤ 16 ^ m := h2
      _ = 2 ^ m * 8 ^ m := by rw [← mul_pow]; norm_num
  have h3 : 2 ^ a * B * 8 ^ (m - d) * 8 ^ d ≤ 2 ^ m * 8 ^ (m - d) * 8 ^ d := by
    calc 2 ^ a * B * 8 ^ (m - d) * 8 ^ d = 2 ^ a * 8 ^ d * (8 ^ (m - d) * B) := by ring
      _ ≤ 2 ^ a * 8 ^ d * (2 ^ (12 * a) * 9 ^ m) := Nat.mul_le_mul_left _ h
      _ = 2 ^ (13 * a) * 9 ^ m * 8 ^ d := by ring
      _ ≤ 2 ^ m * 8 ^ m := key
      _ = 2 ^ m * 8 ^ (m - d) * 8 ^ d := by rw [← h8]; ring
  have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
  exact Nat.le_of_mul_le_mul_right h4 hpos

end XorKernel

end Redundancy
