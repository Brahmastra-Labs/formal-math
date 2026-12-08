import Redundancy.Models.LayeredXor.Kernel

/-!
# Random 3-XOR systems: a ratio of binomials

The ratio `C(N, j) 3^j / C(3N, 2j)` and the one-layer bound for even sets with exceptions. Used for
Theorem 1.
-/

/-! ## One layer

`G(x) = 2m(1 − m)` with `m = min(x, 1/2)`: the probability, up to
`1 + O(1/N)`, that a triple holding one `S`-slot holds exactly one more when a fraction `x` of
the remaining slots are `S`-slots.

* `choose_mul_three_pow_le`: `C(N, j) 3^j (N − j + 1) ≤ 3(N + 1) G(x)^j C(3N, 2j)` for
  `2j ≤ 3N x` (induction on `j`; the step is the polynomial inequality
  `9(N + 1)^3 (2j + 1) ≤ (N + 2)(3N + 2)(3N + 1)(2j + 2)` for `1 ≤ N`, `j ≤ N`).
* `choose_le_three_pow_mul`: `C(n, k) ≤ 3^{s − k} C(n, s)` for `k ≤ s`, `4s ≤ 3n + 1`.
* `card_layerEven_le`: for `|S| = s`, `|O'| = o`, `N ≥ 12 o + 8`, the permutations of one
  layer with every triple outside `O'` even on `S` number at most
  `n! · 8^o (3o + 1) 3^{3o + 2} (N + 1) · G(s/n)^{⌊(s − 3o)/2⌋}`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

/-! ### The function `G` -/

/-- `G(x) = 2m(1 − m)`, `m = min(x, 1/2)`. -/
noncomputable def Gf (x : ℝ) : ℝ := 2 * min x (1 / 2) * (1 - min x (1 / 2))

theorem Gf_le_half (x : ℝ) : Gf x ≤ 1 / 2 := by
  unfold Gf; nlinarith [sq_nonneg (2 * min x (1 / 2) - 1)]

theorem Gf_le_one (x : ℝ) : Gf x ≤ 1 := (Gf_le_half x).trans (by norm_num)

theorem Gf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Gf x := by
  unfold Gf
  have h1 : 0 ≤ min x (1 / 2) := le_min hx (by norm_num)
  have h2 : min x (1 / 2) ≤ 1 / 2 := min_le_right _ _
  nlinarith

/-- **`G` dominates `2y(1 − y)` below its argument.** -/
theorem two_mul_le_Gf {x y : ℝ} (_hy : 0 ≤ y) (hyx : y ≤ x) : 2 * y * (1 - y) ≤ Gf x := by
  unfold Gf
  by_cases h : y ≤ 1 / 2
  · have hm1 : y ≤ min x (1 / 2) := le_min hyx h
    have hm2 : min x (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith
  · push Not at h
    have : min x (1 / 2) = 1 / 2 := min_eq_right (by linarith)
    rw [this]
    nlinarith [sq_nonneg (2 * y - 1)]

theorem Gf_mono {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) : Gf y ≤ Gf x := by
  have h := two_mul_le_Gf (le_min hy (by norm_num : (0 : ℝ) ≤ 1 / 2))
    ((min_le_left y (1 / 2)).trans hyx)
  have e : Gf y = 2 * min y (1 / 2) * (1 - min y (1 / 2)) := rfl
  rw [e]; exact h

/-! ### The ratio -/

/-- **The ratio bound.** For `j ≤ N` and `2j ≤ 3N x`,
`C(N, j) 3^j (N − j + 1) ≤ 3(N + 1) G(x)^j C(3N, 2j)`. -/
theorem choose_mul_three_pow_le_aux (j : ℕ) :
    ∀ N : ℕ, j ≤ N → ∀ x : ℝ, 0 ≤ x → (2 * j : ℝ) ≤ 3 * N * x →
      (N.choose j : ℝ) * 3 ^ j * ((N - j + 1 : ℕ) : ℝ) ≤
        3 * (N + 1) * Gf x ^ j * ((N * 3).choose (2 * j) : ℝ) := by
  induction j with
  | zero =>
    intro N _ x _ _
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul,
      mul_zero]
    push_cast
    nlinarith
  | succ j ih =>
    intro N' hjN x hx hxj
    obtain ⟨N, rfl⟩ : ∃ N, N' = N + 1 := ⟨N' - 1, by omega⟩
    have hjN' : j ≤ N := by omega
    have hjr : (j : ℝ) ≤ N := by exact_mod_cast hjN'
    have hN0 : (0 : ℝ) ≤ N := by positivity
    push_cast at hxj
    have h33 : (0 : ℝ) < 3 * N + 3 := by positivity
    have hG0 : 0 ≤ Gf x := Gf_nonneg hx
    have hc : (0 : ℝ) ≤ 3 * N + 1 - 2 * j := by linarith
    -- `G` against the first triple
    have hGx : 2 * (2 * (j : ℝ) + 2) * (3 * N + 1 - 2 * j) ≤ Gf x * (3 * N + 3) ^ 2 := by
      have h2 := two_mul_le_Gf (x := x) (y := ((2 * j + 2) : ℝ) / (3 * N + 3)) (by positivity)
        (by rw [div_le_iff₀ h33]; nlinarith)
      have e : 2 * (((2 * j + 2) : ℝ) / (3 * N + 3)) * (1 - (2 * j + 2) / (3 * N + 3)) =
          2 * (2 * j + 2) * (3 * N + 1 - 2 * j) / (3 * N + 3) ^ 2 := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      exact h2
    -- the identities
    have i1 : ((j : ℝ) + 1) * ((N + 1).choose (j + 1) : ℝ) = ((N : ℝ) + 1) * (N.choose j : ℝ) := by
      have e := Nat.add_one_mul_choose_eq N j
      have e' : (j + 1) * (N + 1).choose (j + 1) = (N + 1) * N.choose j := by rw [e]; ring
      exact_mod_cast e'
    have hcast : ((3 * N + 1 - 2 * j : ℕ) : ℝ) = 3 * N + 1 - 2 * j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have i2 : (2 * (j : ℝ) + 2) * (2 * j + 1) * (3 * N + 1 - 2 * j) *
        (((N + 1) * 3).choose (2 * (j + 1)) : ℝ) =
        (3 * N + 3) * (3 * N + 2) * (3 * N + 1) * ((N * 3).choose (2 * j) : ℝ) := by
      have e1 := Nat.add_one_mul_choose_eq (3 * N + 2) (2 * j + 1)
      have e2 := Nat.add_one_mul_choose_eq (3 * N + 1) (2 * j)
      have e3 := Nat.choose_mul_succ_eq (3 * N) (2 * j)
      rw [show (N + 1) * 3 = 3 * N + 2 + 1 by ring, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
        show N * 3 = 3 * N by ring]
      have e1' : ((3 * N + 2 + 1 : ℕ) : ℝ) * ((3 * N + 2).choose (2 * j + 1) : ℝ) =
          ((3 * N + 2 + 1).choose (2 * j + 1 + 1) : ℝ) * ((2 * j + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast e1
      have e2' : ((3 * N + 1 + 1 : ℕ) : ℝ) * ((3 * N + 1).choose (2 * j) : ℝ) =
          ((3 * N + 1 + 1).choose (2 * j + 1) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) := by
        exact_mod_cast e2
      have e3' : ((3 * N).choose (2 * j) : ℝ) * ((3 * N + 1 : ℕ) : ℝ) =
          ((3 * N + 1).choose (2 * j) : ℝ) * ((3 * N + 1 - 2 * j : ℕ) : ℝ) := by
        exact_mod_cast e3
      rw [show 3 * N + 1 + 1 = 3 * N + 2 by ring] at e2'
      rw [hcast] at e3'
      push_cast at e1' e2' e3'
      linear_combination (-((2 * (j : ℝ) + 1) * (3 * N + 1 - 2 * j))) * e1' +
        (-((3 * (N : ℝ) + 3) * (3 * N + 1 - 2 * j))) * e2' +
        (-((3 * (N : ℝ) + 3) * (3 * N + 2))) * e3'
    -- the induction hypothesis at `N`
    have hIH := ih N hjN' x hx (by
      have : ((N : ℝ) + 1) * (2 * j) ≤ ((N : ℝ) + 1) * (3 * N * x) := by
        nlinarith [mul_le_mul_of_nonneg_left hxj hN0]
      exact le_of_mul_le_mul_left this (by positivity))
    rw [show N + 1 - (j + 1) + 1 = N - j + 1 by omega]
    set K := ((N - j + 1 : ℕ) : ℝ) with hKdef
    push_cast
    rcases Nat.eq_zero_or_pos N with hN | hNpos
    · subst hN
      obtain rfl : j = 0 := by omega
      norm_num [Nat.choose_two_right] at hGx ⊢
      nlinarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    set G := Gf x
    set A := (N.choose j : ℝ)
    set B := ((N * 3).choose (2 * j) : ℝ)
    set C1 := ((N + 1).choose (j + 1) : ℝ)
    set C2 := (((N + 1) * 3).choose (2 * (j + 1)) : ℝ)
    set c : ℝ := 3 * N + 1 - 2 * j
    have hB : 0 ≤ B := by positivity
    have hK : 0 ≤ K := by positivity
    have hP : 0 ≤ G ^ j * B := by positivity
    set D : ℝ := (2 * (j : ℝ) + 2) * (2 * j + 1) * c
    have hD : 0 ≤ D := by positivity
    have hpos : 0 < ((j : ℝ) + 1) * D := by
      have : (0 : ℝ) < c := by linarith
      positivity
    have key : 9 * ((N : ℝ) + 1) ^ 3 * (2 * j + 1) ≤
        ((N : ℝ) + 2) * (3 * N + 2) * (3 * N + 1) * (2 * j + 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hjr) (sub_nonneg.mpr hN1),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hjr) hN0) hN0,
        mul_nonneg (mul_nonneg hN0 hN0) hN0, mul_nonneg hN0 (sub_nonneg.mpr hN1)]
    have hscal : 9 * ((N : ℝ) + 1) ^ 2 * D ≤
        3 * ((N : ℝ) + 2) * G * ((j : ℝ) + 1) * ((3 * N + 3) * (3 * N + 2) * (3 * N + 1)) := by
      have hX : (0 : ℝ) ≤ ((N : ℝ) + 2) * ((j : ℝ) + 1) * (3 * N + 2) * (3 * N + 1) := by
        positivity
      have p1 := mul_le_mul_of_nonneg_right hGx hX
      have p2 := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (2 * j + 2) * c)
      have : ((N : ℝ) + 1) * (9 * ((N : ℝ) + 1) ^ 2 * D) ≤ ((N : ℝ) + 1) *
          (3 * ((N : ℝ) + 2) * G * ((j : ℝ) + 1) * ((3 * N + 3) * (3 * N + 2) * (3 * N + 1))) := by
        simp only [D]
        nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    refine le_of_mul_le_mul_right ?_ hpos
    calc C1 * 3 ^ (j + 1) * K * (((j : ℝ) + 1) * D)
        = 3 * D * (((j : ℝ) + 1) * C1) * 3 ^ j * K := by ring
      _ = 3 * D * ((N : ℝ) + 1) * (A * 3 ^ j * K) := by rw [i1]; ring
      _ ≤ 3 * D * ((N : ℝ) + 1) * (3 * ((N : ℝ) + 1) * G ^ j * B) := by
          gcongr
      _ = (9 * ((N : ℝ) + 1) ^ 2 * D) * (G ^ j * B) := by ring
      _ ≤ (3 * ((N : ℝ) + 2) * G * ((j : ℝ) + 1) * ((3 * N + 3) * (3 * N + 2) * (3 * N + 1))) *
            (G ^ j * B) := mul_le_mul_of_nonneg_right hscal hP
      _ = 3 * ((N : ℝ) + 1 + 1) * G ^ (j + 1) * C2 * (((j : ℝ) + 1) * D) := by
          have : D * C2 = (3 * N + 3) * (3 * N + 2) * (3 * N + 1) * B := i2
          rw [show 3 * ((N : ℝ) + 1 + 1) * G ^ (j + 1) * C2 * (((j : ℝ) + 1) * D) =
            3 * ((N : ℝ) + 1 + 1) * G ^ (j + 1) * ((j : ℝ) + 1) * (D * C2) by ring, this]
          ring

/-- **The ratio bound, plainly**: `C(N, j) 3^j ≤ 3(N + 1) G(x)^j C(3N, 2j)`. -/
theorem choose_mul_three_pow_le {N j : ℕ} (hj : j ≤ N) {x : ℝ} (hx : 0 ≤ x)
    (hxj : (2 * j : ℝ) ≤ 3 * N * x) :
    (N.choose j : ℝ) * 3 ^ j ≤ 3 * (N + 1) * Gf x ^ j * ((N * 3).choose (2 * j) : ℝ) := by
  have h := choose_mul_three_pow_le_aux j N hj x hx hxj
  have hK : (1 : ℝ) ≤ ((N - j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - j + 1)
  have h0 : (0 : ℝ) ≤ (N.choose j : ℝ) * 3 ^ j := by positivity
  nlinarith

/-! ### Binomials below the middle -/

theorem choose_le_three_mul_succ {n k : ℕ} (h : 4 * k + 3 ≤ 3 * n) :
    n.choose k ≤ 3 * n.choose (k + 1) := by
  have e := Nat.choose_succ_right_eq n k
  have hk : k + 1 ≤ 3 * (n - k) := by omega
  have hpos : 0 < n - k := by omega
  have : n.choose k * (n - k) ≤ 3 * n.choose (k + 1) * (n - k) := by
    rw [← e]
    calc n.choose (k + 1) * (k + 1) ≤ n.choose (k + 1) * (3 * (n - k)) :=
          Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- **`C(n, k) ≤ 3^{s − k} C(n, s)`** for `k ≤ s`, `4s ≤ 3n + 1`. -/
theorem choose_le_three_pow_mul {n k s : ℕ} (hks : k ≤ s) (hs : 4 * s ≤ 3 * n + 1) :
    n.choose k ≤ 3 ^ (s - k) * n.choose s := by
  obtain ⟨d, rfl⟩ : ∃ d, s = k + d := ⟨s - k, by omega⟩
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    have h1 := choose_le_three_mul_succ (n := n) (k := k) (by omega)
    have h2 := ih (k := k + 1) (by omega) (by omega)
    rw [show k + 1 + d = k + (d + 1) by ring] at h2
    rw [show k + (d + 1) - k = d + 1 by omega]
    rw [show k + (d + 1) - (k + 1) = d by omega] at h2
    calc n.choose k ≤ 3 * n.choose (k + 1) := h1
      _ ≤ 3 * (3 ^ d * n.choose (k + (d + 1))) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring

/-! ### One layer -/

/-- The layer constant `8^o (3o + 1) 3^{3o + 2}`. -/
def layerConst (o : ℕ) : ℕ := 8 ^ o * (3 * o + 1) * 3 ^ (3 * o + 2)

theorem layerConst_mono {o o' : ℕ} (h : o ≤ o') : layerConst o ≤ layerConst o' := by
  unfold layerConst
  gcongr <;> omega

/-- **One layer.** For `|S| = s`, `|O'| = o` and `N ≥ 12 o + 8`, the permutations of one layer
whose slot set `π⁻¹ S` is even on every triple outside `O'` number at most
`n! · layerConst o · (N + 1) · G(s/n)^{⌊(s − 3o)/2⌋}`. -/
theorem card_layerEven_le {N : ℕ} (S : Finset (Fin (N * 3))) (O' : Finset (Fin N))
    (hN : 12 * O'.card + 8 ≤ N) :
    ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatEven O' (pre π S)).card : ℝ) ≤
      ((N * 3).factorial : ℝ) * (layerConst O'.card : ℝ) * ((N : ℝ) + 1) *
        Gf ((S.card : ℝ) / (N * 3 : ℕ)) ^ ((S.card - 3 * O'.card) / 2) := by
  classical
  set s := S.card
  set o := O'.card
  set x : ℝ := (s : ℝ) / (N * 3 : ℕ)
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast (show 0 < N * 3 by omega)
  have hx : 0 ≤ x := by positivity
  have hsn : s ≤ N * 3 := by
    calc s ≤ (univ : Finset (Fin (N * 3))).card := Finset.card_le_univ _
      _ = N * 3 := by simp
  have hchoose : (0 : ℝ) < ((N * 3).choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  set G := Gf x
  have hG0 : 0 ≤ G := Gf_nonneg hx
  have hG1 : G ≤ 1 := Gf_le_one x
  set j0 := (s - 3 * o) / 2
  have havg := card_pre_mul_choose (PatEven O') S
  have hpat := card_patEven_le O' s
  -- each term of the pattern sum
  have hterm : ∀ c ∈ Finset.range (3 * o + 1), (evenPat N (s - c) : ℝ) ≤
      3 * ((N : ℝ) + 1) * 3 ^ (3 * o + 1) * G ^ j0 * ((N * 3).choose s : ℝ) := by
    intro c hc
    have hc' := Finset.mem_range.mp hc
    set j := (s - c) / 2
    have hEP := card_evenPat_le (N := N) (s - c)
    rw [show (s - c) / 2 = j from rfl] at hEP
    by_cases hjN : j ≤ N
    · have hQ := choose_mul_three_pow_le hjN hx (by
        show (2 * j : ℝ) ≤ 3 * N * ((s : ℝ) / (N * 3 : ℕ))
        rw [show (3 * (N : ℝ) * ((s : ℝ) / (N * 3 : ℕ))) = s by
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
          push_cast; field_simp]
        exact_mod_cast (show 2 * j ≤ s by omega))
      have hR := choose_le_three_pow_mul (n := N * 3) (k := 2 * j) (s := s) (by omega) (by omega)
      have hR' : (((N * 3).choose (2 * j) : ℕ) : ℝ) ≤ 3 ^ (3 * o + 1) * ((N * 3).choose s : ℝ) := by
        have h3 : 3 ^ (s - 2 * j) ≤ 3 ^ (3 * o + 1) := Nat.pow_le_pow_right (by norm_num)
          (by omega)
        have : (N * 3).choose (2 * j) ≤ 3 ^ (3 * o + 1) * (N * 3).choose s :=
          hR.trans (Nat.mul_le_mul_right _ h3)
        exact_mod_cast this
      have hGj : G ^ j ≤ G ^ j0 := pow_le_pow_of_le_one hG0 hG1 (by omega)
      calc (evenPat N (s - c) : ℝ) ≤ (N.choose j : ℝ) * 3 ^ j := by exact_mod_cast hEP
        _ ≤ 3 * (N + 1) * G ^ j * ((N * 3).choose (2 * j) : ℝ) := hQ
        _ ≤ 3 * (N + 1) * G ^ j0 * (3 ^ (3 * o + 1) * ((N * 3).choose s : ℝ)) := by
            gcongr
        _ = _ := by ring
    · have : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [this, zero_mul] at hEP
      have : evenPat N (s - c) = 0 := by omega
      rw [this, Nat.cast_zero]
      positivity
  have hsum : (∑ c ∈ Finset.range (3 * o + 1), (evenPat N (s - c) : ℝ)) ≤
      (3 * o + 1 : ℕ) * (3 * ((N : ℝ) + 1) * 3 ^ (3 * o + 1) * G ^ j0 * ((N * 3).choose s : ℝ)) :=
          by
    calc _ ≤ ∑ _c ∈ Finset.range (3 * o + 1),
          3 * ((N : ℝ) + 1) * 3 ^ (3 * o + 1) * G ^ j0 * ((N * 3).choose s : ℝ) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmain : ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatEven O' (pre π S)).card : ℝ) *
      ((N * 3).choose s : ℝ) ≤ ((N * 3).factorial : ℝ) * (8 ^ o * ((3 * o + 1 : ℕ) *
        (3 * ((N : ℝ) + 1) * 3 ^ (3 * o + 1) * G ^ j0 * ((N * 3).choose s : ℝ)))) := by
    have h1 : ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatEven O' (pre π S)).card : ℝ) *
        ((N * 3).choose s : ℝ) = ((N * 3).factorial : ℝ) *
          ((((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatEven O')).card : ℝ) := by
      exact_mod_cast havg
    rw [h1]
    gcongr
    calc ((((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatEven O')).card : ℝ)
        ≤ ((8 ^ o * ∑ c ∈ Finset.range (3 * o + 1), evenPat N (s - c) : ℕ) : ℝ) := by
          exact_mod_cast hpat
      _ = 8 ^ o * ∑ c ∈ Finset.range (3 * o + 1), (evenPat N (s - c) : ℝ) := by push_cast; rfl
      _ ≤ _ := by gcongr
  have hfin : ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatEven O' (pre π S)).card : ℝ) *
      ((N * 3).choose s : ℝ) ≤ (((N * 3).factorial : ℝ) * (layerConst o : ℝ) * ((N : ℝ) + 1) *
          G ^ j0) *
        ((N * 3).choose s : ℝ) := by
    refine hmain.trans (le_of_eq ?_)
    unfold layerConst
    push_cast
    ring
  exact le_of_mul_le_mul_right hfin hchoose

end RandomXor

end Redundancy
