import Redundancy.Separation.WalkUniqueNeighboursFirstMoment

/-!
# Unique neighbours: the numerical side

Random lifted walk systems have unique neighbours up to `t` unless `t³` is of order `N²`. Serves
Proposition 10.
-/

/-! ## Unique neighbours with high probability

* `fact_pow_le`: `n^n ≤ 3^n n!` (from `x^n / n! ≤ e^x`). `term_le`: for `r ≤ 3k`,
  `k ≤ t`, `C(m, r) C(t + r, r) C(t, 6k - 2r) k^{6k} ≤ m^r (5t)^{6k - r}` (Vandermonde, then
  `C(a, i) i! ≤ a^i` and `(6k)! ≤ 2^{6k} r! (6k - r)!`).
* `weight_le`: the `k`-th term of `card_bad_le` is at most `4 x^k (N!)^{1986}` with
  `x = unC t³ / N²`, `unC = 6^5 · 1986^3 · 125`, as long as `5 t ≤ m = 1986 N`. -/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

/-! ### Elementary bounds -/

/-- `n^n ≤ 3^n n!`. -/
theorem fact_pow_le (n : ℕ) : n ^ n ≤ 3 ^ n * n.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have he : Real.exp (n : ℝ) ≤ 3 ^ n := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have : (n : ℝ) ^ n ≤ 3 ^ n * n.factorial := by
    rw [div_le_iff₀ hf] at h
    linarith [h.trans (mul_le_mul_of_nonneg_right he hf.le)]
  exact_mod_cast this

theorem choose_mul_fact_le (a i : ℕ) : a.choose i * i.factorial ≤ a ^ i := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow a i

theorem choose_mul_choose_le (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (i, j) ∈ antidiagonal (i + j) by simp)

/-- **The `(k, r)` term.** -/
theorem term_le (m t k r : ℕ) (hkt : k ≤ t) (hr : r ≤ 3 * k) :
    m.choose r * (t + r).choose r * t.choose (6 * k - 2 * r) * k ^ (6 * k) ≤
      m ^ r * (5 * t) ^ (6 * k - r) := by
  set q := 6 * k - r with hq
  have hv : (t + r).choose r * t.choose (6 * k - 2 * r) ≤ (5 * t).choose q := by
    have := choose_mul_choose_le (t + r) t r (6 * k - 2 * r)
    rw [show r + (6 * k - 2 * r) = q by omega] at this
    exact this.trans (Nat.choose_le_choose _ (by omega))
  have h1 := choose_mul_fact_le m r
  have h2 := choose_mul_fact_le (5 * t) q
  have h3 : (6 * k).factorial ≤ 2 ^ (6 * k) * (r.factorial * q.factorial) := by
    have e := Nat.choose_mul_factorial_mul_factorial (show r ≤ 6 * k by omega)
    rw [← hq] at e
    have hc := Nat.choose_le_two_pow (6 * k) r
    calc (6 * k).factorial = (6 * k).choose r * r.factorial * q.factorial := e.symm
      _ = (6 * k).choose r * (r.factorial * q.factorial) := by ring
      _ ≤ 2 ^ (6 * k) * (r.factorial * q.factorial) := Nat.mul_le_mul_right _ hc
  have h4 := fact_pow_le (6 * k)
  set a := m.choose r
  set b := (5 * t).choose q
  have key : a * b * (6 * k) ^ (6 * k) ≤ 6 ^ (6 * k) * (m ^ r * (5 * t) ^ q) := by
    calc a * b * (6 * k) ^ (6 * k) ≤ a * b * (3 ^ (6 * k) * (6 * k).factorial) :=
          Nat.mul_le_mul_left _ h4
      _ ≤ a * b * (3 ^ (6 * k) * (2 ^ (6 * k) * (r.factorial * q.factorial))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = 6 ^ (6 * k) * ((a * r.factorial) * (b * q.factorial)) := by
          rw [show (6 : ℕ) ^ (6 * k) = 3 ^ (6 * k) * 2 ^ (6 * k) by
            rw [← mul_pow]; norm_num]
          ring
      _ ≤ 6 ^ (6 * k) * (m ^ r * (5 * t) ^ q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
  have key2 : a * b * k ^ (6 * k) ≤ m ^ r * (5 * t) ^ q := by
    have e : a * b * (6 * k) ^ (6 * k) = 6 ^ (6 * k) * (a * b * k ^ (6 * k)) := by
      rw [mul_pow]; ring
    rw [e] at key
    exact Nat.le_of_mul_le_mul_left key (by positivity)
  calc a * (t + r).choose r * t.choose (6 * k - 2 * r) * k ^ (6 * k)
      = a * ((t + r).choose r * t.choose (6 * k - 2 * r)) * k ^ (6 * k) := by ring
    _ ≤ a * b * k ^ (6 * k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)
    _ ≤ m ^ r * (5 * t) ^ q := key2

/-! ### The weight of the `k`-th term -/

/-- The constant of the unique-neighbour bound: `6^5 · 1986^3 · 125`. -/
def unC : ℕ := 6 ^ 5 * 1986 ^ 3 * 125

theorem pow_mix_le {m t r k : ℕ} (h5 : 5 * t ≤ m) (hr : r ≤ 3 * k) :
    m ^ r * (5 * t) ^ (6 * k - r) ≤ m ^ (3 * k) * (5 * t) ^ (3 * k) := by
  have e : 6 * k - r = (3 * k - r) + 3 * k := by omega
  rw [e, pow_add, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc m ^ r * (5 * t) ^ (3 * k - r) ≤ m ^ r * m ^ (3 * k - r) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _)
    _ = m ^ (3 * k) := by rw [← pow_add]; congr 1; omega

theorem term_weight {N t k r : ℕ} (h5 : 5 * t ≤ 1986 * N) (hkt : k ≤ t) (hr : r ≤ 3 * k) :
    (1986 * N).choose r * (t + r).choose r * t.choose (6 * k - 2 * r) * (6 * k) ^ (5 * k) *
      k ^ k ≤ unC ^ k * t ^ (3 * k) * N ^ (3 * k) := by
  have h1 := term_le (1986 * N) t k r hkt hr
  have h2 := pow_mix_le (k := k) (r := r) h5 hr
  set C := (1986 * N).choose r * (t + r).choose r * t.choose (6 * k - 2 * r)
  calc C * (6 * k) ^ (5 * k) * k ^ k = 6 ^ (5 * k) * (C * k ^ (6 * k)) := by
        rw [mul_pow, show 6 * k = 5 * k + k by ring, pow_add]; ring
    _ ≤ 6 ^ (5 * k) * ((1986 * N) ^ (3 * k) * (5 * t) ^ (3 * k)) :=
        Nat.mul_le_mul_left _ (h1.trans h2)
    _ = unC ^ k * t ^ (3 * k) * N ^ (3 * k) := by
        simp only [unC, mul_pow, ← pow_mul]
        rw [show (125 : ℕ) = 5 ^ 3 by norm_num, ← pow_mul]
        ring

/-- **The `k`-th term is at most `4 x^k`**, `x = unC t³ / N²`. -/
theorem weight_le {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N) {t k : ℕ} (h5 : 5 * t ≤ ℓ + 2)
    (hk : 1 ≤ k) (hkt : k ≤ t) :
    ((admPairs (ℓ + 2) t (6 * k)).card : ℝ) * ((6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k)) ≤
      4 * ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ^ k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast pos_of_hM hM
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hP := card_admPairs_le (M := ℓ + 2) t (6 * k)
  rw [show 6 * k / 2 = 3 * k by omega] at hP
  have hP' : ((admPairs (ℓ + 2) t (6 * k)).card : ℝ) ≤
      ∑ r ∈ range (3 * k + 1), (((ℓ + 2).choose r * (t + r).choose r *
        t.choose (6 * k - 2 * r) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hP
  have hterm : ∀ r ∈ range (3 * k + 1), (((ℓ + 2).choose r * (t + r).choose r *
      t.choose (6 * k - 2 * r) : ℕ) : ℝ) * ((6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k)) ≤
      ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ^ k / (k : ℝ) ^ k := by
    intro r hr
    have hr' : r ≤ 3 * k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have h := term_weight (N := N) (t := t) (k := k) (r := r) (hM ▸ h5) hkt hr'
    rw [← hM] at h
    have h' : (((ℓ + 2).choose r * (t + r).choose r * t.choose (6 * k - 2 * r) : ℕ) : ℝ) *
        (6 * k : ℝ) ^ (5 * k) * (k : ℝ) ^ k ≤ (unC : ℝ) ^ k * (t : ℝ) ^ (3 * k) *
          (N : ℝ) ^ (3 * k) := by exact_mod_cast h
    have eR : ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ^ k / (k : ℝ) ^ k =
        (unC : ℝ) ^ k * (t : ℝ) ^ (3 * k) / ((N : ℝ) ^ (2 * k) * (k : ℝ) ^ k) := by
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, div_div]
    rw [eR, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc (((ℓ + 2).choose r * (t + r).choose r * t.choose (6 * k - 2 * r) : ℕ) : ℝ) *
          (6 * k : ℝ) ^ (5 * k) * ((N : ℝ) ^ (2 * k) * (k : ℝ) ^ k)
        = (((ℓ + 2).choose r * (t + r).choose r * t.choose (6 * k - 2 * r) : ℕ) : ℝ) *
          (6 * k : ℝ) ^ (5 * k) * (k : ℝ) ^ k * (N : ℝ) ^ (2 * k) := by ring
      _ ≤ (unC : ℝ) ^ k * (t : ℝ) ^ (3 * k) * (N : ℝ) ^ (3 * k) * (N : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ = (unC : ℝ) ^ k * (t : ℝ) ^ (3 * k) * (N : ℝ) ^ (5 * k) := by
          rw [show 5 * k = 3 * k + 2 * k by ring, pow_add]; ring
  have hx : (0 : ℝ) ≤ ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ^ k := by positivity
  calc ((admPairs (ℓ + 2) t (6 * k)).card : ℝ) * ((6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k))
      ≤ (∑ r ∈ range (3 * k + 1), (((ℓ + 2).choose r * (t + r).choose r *
          t.choose (6 * k - 2 * r) : ℕ) : ℝ)) * ((6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k)) :=
        mul_le_mul_of_nonneg_right hP' (by positivity)
    _ = ∑ r ∈ range (3 * k + 1), (((ℓ + 2).choose r * (t + r).choose r *
          t.choose (6 * k - 2 * r) : ℕ) : ℝ) * ((6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k)) :=
        sum_mul _ _ _
    _ ≤ ∑ _r ∈ range (3 * k + 1), ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ^ k / (k : ℝ) ^ k :=
        sum_le_sum hterm
    _ = (3 * k + 1 : ℝ) * (((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ^ k / (k : ℝ) ^ k) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 * ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ^ k := by
        have hkk : (k : ℝ) ≤ (k : ℝ) ^ k := by
          have : k ≤ k ^ k := by
            calc k = k ^ 1 := (pow_one k).symm
              _ ≤ k ^ k := Nat.pow_le_pow_right hk hk
          exact_mod_cast this
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem sum_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (t : ℕ) :
    ∑ k ∈ Icc 1 t, x ^ k ≤ 2 * x := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc ∑ k ∈ range t, x ^ (1 + k) ≤ ∑ k ∈ range t, x * (1 / 2 : ℝ) ^ k := by
        refine sum_le_sum fun k _ => ?_
        rw [pow_add, pow_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx k) hx0
    _ = x * ∑ k ∈ range t, (1 / 2 : ℝ) ^ k := (mul_sum _ _ _).symm
    _ ≤ x * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le t) hx0
    _ = 2 * x := by ring

/-- **Unique neighbours with high probability.** If `t < m = 1986 N`, `5 t ≤ m`
and `2 unC t³ ≤ N²`, at most a fraction `8 unC t³ / N²` of the `φ ∈ (Perm (Fin N))^{1986}`
give a lifted walk system without unique neighbours up to `t`. -/
theorem card_bad_le_final {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N) {t : ℕ} (ht : t < ℓ + 2)
    (h5 : 5 * t ≤ ℓ + 2) (hx : 2 * (unC * t ^ 3) ≤ N ^ 2) :
    ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ HasUniqueNbr (Wr hM φ).toBoard t).card : ℝ) ≤
      8 * ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) * (N.factorial : ℝ) ^ 1986 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast pos_of_hM hM
  set x := (unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hxdef, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * (unC * t ^ 3) ≤ N ^ 2 := by exact_mod_cast hx
    linarith
  refine (card_bad_le hM ht).trans ?_
  have hF : (0 : ℝ) ≤ (N.factorial : ℝ) ^ 1986 := by positivity
  calc ∑ k ∈ Icc 1 t, ((admPairs (ℓ + 2) t (6 * k)).card : ℝ) *
        ((N.factorial : ℝ) ^ 1986 * (6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k))
      = ∑ k ∈ Icc 1 t, (N.factorial : ℝ) ^ 1986 * (((admPairs (ℓ + 2) t (6 * k)).card : ℝ) *
          ((6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k))) :=
        sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k ∈ Icc 1 t, (N.factorial : ℝ) ^ 1986 * (4 * x ^ k) := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ hF
        obtain ⟨hk1, hkt⟩ := mem_Icc.mp hk
        exact weight_le hM h5 hk1 hkt
    _ = (N.factorial : ℝ) ^ 1986 * (4 * ∑ k ∈ Icc 1 t, x ^ k) := by
        rw [← mul_sum, ← mul_sum]
    _ ≤ (N.factorial : ℝ) ^ 1986 * (4 * (2 * x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_pow_le hx0 hx2 t)
          (by norm_num)) hF
    _ = 8 * x * (N.factorial : ℝ) ^ 1986 := by ring

end WalkFacts

end Redundancy
