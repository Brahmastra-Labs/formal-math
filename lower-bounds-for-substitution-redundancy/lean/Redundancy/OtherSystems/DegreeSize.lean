import Redundancy.OtherSystems.ResLinSimulation

/-!
# Pang's degree–size relation for Res(⊕)

No polynomial calculus refutation of degree `D` over `𝔽₂` gives `exp(D² / (50(n + 1)))` lines in
dag-like Res(⊕). Serves Proposition 11(b) and
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## The degree–size relation for Res(⊕)

S. Pang, "A degree–size relation for resolution over polynomials"
(arXiv:2610.00837), Theorem 1.1 at `p = 2`, `r = 1`, that is Corollary 1.3, for the systems of
this development: `XorRefutation` (dag-like, semantic weakening) and the polynomial
calculus on functions `Refutes (ZMod 2)`.

* `conseq F D`: the degree-`D` consequences of `F`; it is `Absorbing`.
* **`xor_size_pow`**: if `F` has width `≤ w` and no refutation of degree `D`, then for `K ≥ 1`,
  `K + 2t + 2 ≤ D`, `K + t + w + 1 ≤ D` every refutation `L` has
  `(2 (n + 1))^t ≤ |L| · (2 (n + 1) - K)^t`.

The chain: (i) each line gets the approximator of `exists_approx`; (ii) the errors
`P_A · g` are measured by the rank `cP`; (iii) `macaulay_step` and `gain` shrink the
rank by `1 - K / (2 (n + 1))` per factor; (iv) if `|L| (1 - K/(2(n+1)))^t < 1` a multiplier
`f ∉ C` kills all errors (`exists_common_multiplier`); (v) `sim` then derives `f`, a
contradiction.

**Not claimed.** Odd primes, degree `r > 1`, Res(k), `AC⁰[p]`-Frege. The constant `50` is not
Pang's. Width is the number of literals of an axiom (faces), not disjunctions of affine
equations. -/

namespace Redundancy

namespace DegreeSize

open Finset ARLowerBound DRATNonlin Module SolverCertificates

variable {n : ℕ}

/-! ### The consequences of degree `D` -/

/-- **The degree-`D` consequences of `F` over `𝔽₂`**: the lines of the polynomial calculus on
functions (`PCF`). -/
def conseq (F : Finset (Pattern n)) (D : ℕ) : Submodule (ZMod 2) (Vertex n → ZMod 2) where
  carrier := {f | PCF (ZMod 2) (faceAx (ZMod 2) F) D f}
  add_mem' := fun ha hb => PCF.add ha hb
  zero_mem' := PCF.zero
  smul_mem' := fun c _ hf => PCF.smul c hf

theorem absorbing_conseq (F : Finset (Pattern n)) (D : ℕ) : Absorbing (conseq F D) D :=
  ⟨fun hf ha hb hab => PCF.mul _ _ _ hf ha hb hab⟩

/-- A formula with a Res(⊕) refutation and no degree-`D` refutation has `D < n`. -/
theorem deg_lt_of_xorRefutation {F : Finset (Pattern n)} {D : ℕ}
    (hfloor : ¬ Refutes (ZMod 2) F D) {L : List (XorLine n)} (hL : XorRefutation F L) :
    D < n := by
  by_contra hDn
  exact hfloor ((refutes_of_unsat (K := ZMod 2) hL.fullCover).mono (by omega))

/-! ### The degree–size relation -/

/-- **Pang's degree–size relation for Res(⊕), exact form.** Let `F` be a family of faces of
width `≤ w` with no polynomial calculus refutation of degree `D` over `𝔽₂`. For `K ≥ 1` and
`t` with `K + 2t + 2 ≤ D` and `K + t + w + 1 ≤ D`, every dag-like Res(⊕) refutation of `F`
has at least `(2 (n + 1) / (2 (n + 1) - K))^t` lines. -/
theorem xor_size_pow {F : Finset (Pattern n)} {D w Kk t : ℕ}
    (hfloor : ¬ Refutes (ZMod 2) F D) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w) (hK : 1 ≤ Kk)
    (hD1 : Kk + 2 * t + 2 ≤ D) (hD2 : Kk + t + w + 1 ≤ D) {L : List (XorLine n)}
    (hL : XorRefutation F L) :
    (2 * (n + 1)) ^ t ≤ L.length * (2 * (n + 1) - Kk) ^ t := by
  have hDn := deg_lt_of_xorRefutation hfloor hL
  have hKn : Kk ≤ n := by omega
  set C := conseq F D with hCdef
  have hC : Absorbing C D := absorbing_conseq F D
  have h1C : (1 : Vertex n → ZMod 2) ∉ C := hfloor
  have hpos : 0 < hDim C Kk := by
    unfold hDim
    by_contra hnot
    have hle : finrank (ZMod 2) (degSub (ZMod 2) n Kk) ≤
        finrank (ZMod 2) ↥(C ⊓ degSub (ZMod 2) n Kk) := by omega
    have heq := Submodule.eq_of_le_of_finrank_le
      (inf_le_right : C ⊓ degSub (ZMod 2) n Kk ≤ degSub (ZMod 2) n Kk) hle
    have h1 : (1 : Vertex n → ZMod 2) ∈ C ⊓ degSub (ZMod 2) n Kk := by
      rw [heq]
      exact degLE_iff_mem_degSub.mp (degLE_one Kk)
    exact h1C h1.1
  have hGdeg : ∀ (A : XorLine n), ∀ g ∈ A.map hfun, DegLE (ZMod 2) 1 g := by
    intro A g hg
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
    exact degLE_hfun e
  choose P hPdeg hP1 hPc using fun A : XorLine n =>
    exists_approx hC (hGdeg A) hK hKn t (by omega)
  by_contra hlt
  push Not at hlt
  have aux : ∀ l : List (XorLine n),
      (2 * (n + 1)) ^ t * (l.map fun A => cP C (P A) (A.map hfun) Kk).sum ≤
        l.length * ((2 * (n + 1) - Kk) ^ t * hDim C Kk) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, mul_add, add_mul, one_mul]
      have := hPc x
      omega
  have hsum : (L.map fun A => cP C (P A) (A.map hfun) Kk).sum < hDim C Kk := by
    have h2 : L.length * ((2 * (n + 1) - Kk) ^ t * hDim C Kk) <
        (2 * (n + 1)) ^ t * hDim C Kk := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hlt hpos
    exact Nat.lt_of_mul_lt_mul_left ((aux L).trans_lt h2)
  obtain ⟨f, hf, hfC, hgood⟩ :=
    exists_common_multiplier (C := C) (fun A : XorLine n => A.map hfun) P Kk L hsum
  have hax : ∀ Q ∈ F, lits (ZMod 2) Q.fixed ∈ C := fun Q hQ =>
    PCF.ax ⟨Q, hQ, rfl⟩ (degLE_lits ((hw Q hQ).trans (by omega)))
  have hsim := sim hC hax hw hf P hPdeg hP1 hD1 hD2 hL.1 hgood [] hL.2
  have hbot : errSpan ([] : List (Vertex n → ZMod 2)) t = ⊥ := by
    unfold errSpan
    rw [Submodule.span_eq_bot]
    rintro x ⟨g, hg, -⟩
    simp at hg
  have h0 : 1 + P [] = 0 := by
    have := hP1 []
    rw [List.map_nil, hbot, Submodule.mem_bot] at this
    exact this
  have hP1' : P [] = 1 := by
    linear_combination h0 - f2_add_self (1 : Vertex n → ZMod 2)
  rw [hP1', mul_one] at hsim
  exact hfC hsim

/-- **Pang's degree–size relation for Res(⊕)** (arXiv:2610.00837, Corollary 1.3; Theorem 1.1
at `p = 2`, `r = 1`). Let `F` be a CNF of width `≤ w` on `n` variables with no polynomial
calculus refutation of degree `D` over `𝔽₂`, `D ≥ 32 w` and `D ≥ 32`. Then every dag-like
Res(⊕) refutation of `F` has at least `exp (D² / (50 (n + 1)))` lines. -/
theorem xor_size_exp {F : Finset (Pattern n)} {D w : ℕ} (hfloor : ¬ Refutes (ZMod 2) F D)
    (hw : ∀ Q ∈ F, Q.fixed.card ≤ w) (hDw : 32 * w ≤ D) (hD : 32 ≤ D)
    {L : List (XorLine n)} (hL : XorRefutation F L) :
    Real.exp ((D : ℝ) ^ 2 / (50 * (n + 1))) ≤ L.length := by
  have hDn := deg_lt_of_xorRefutation hfloor hL
  set k := D / 4 with hk
  have hk5 : D ≤ 5 * k := by omega
  have hkN : k ≤ 2 * (n + 1) := by omega
  have hpow := xor_size_pow (Kk := k) (t := k) hfloor hw (by omega) (by omega) (by omega) hL
  have hpowR : ((2 * (n + 1) : ℕ) : ℝ) ^ k ≤
      (L.length : ℝ) * ((2 * (n + 1) - k : ℕ) : ℝ) ^ k := by exact_mod_cast hpow
  rw [Nat.cast_sub hkN] at hpowR
  set N : ℝ := ((2 * (n + 1) : ℕ) : ℝ) with hN
  have hNe : N = 2 * ((n : ℝ) + 1) := by rw [hN]; push_cast; ring
  have hNpos : 0 < N := by rw [hNe]; positivity
  set x : ℝ := (k : ℝ) / N with hx
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hNpos, hN]
    exact_mod_cast hkN
  have e1 : N - (k : ℝ) = N * (1 - x) := by
    rw [hx]
    field_simp
  rw [e1, mul_pow] at hpowR
  have h2 : (1 - x) ^ k ≤ Real.exp (-x) ^ k :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) k
  have hNk : 0 < N ^ k := by positivity
  have hS0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have h3 : N ^ k ≤ (L.length : ℝ) * (N ^ k * Real.exp (-x) ^ k) :=
    hpowR.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hNk.le) hS0)
  have h4 : 1 ≤ (L.length : ℝ) * Real.exp (-x) ^ k := by
    have h3' : N ^ k * 1 ≤ N ^ k * ((L.length : ℝ) * Real.exp (-x) ^ k) := by
      rw [mul_one]
      calc N ^ k ≤ (L.length : ℝ) * (N ^ k * Real.exp (-x) ^ k) := h3
        _ = N ^ k * ((L.length : ℝ) * Real.exp (-x) ^ k) := by ring
    exact le_of_mul_le_mul_left h3' hNk
  rw [← Real.exp_nat_mul] at h4
  have h5 : Real.exp ((k : ℝ) * x) ≤ L.length := by
    calc Real.exp ((k : ℝ) * x) = Real.exp ((k : ℝ) * x) * 1 := (mul_one _).symm
      _ ≤ Real.exp ((k : ℝ) * x) * ((L.length : ℝ) * Real.exp ((k : ℝ) * -x)) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = (L.length : ℝ) * (Real.exp ((k : ℝ) * x) * Real.exp ((k : ℝ) * -x)) := by ring
      _ = L.length := by
          rw [← Real.exp_add]
          have : (k : ℝ) * x + (k : ℝ) * -x = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  refine le_trans (Real.exp_le_exp.mpr ?_) h5
  have hkx : (k : ℝ) * x = (k : ℝ) ^ 2 / (2 * ((n : ℝ) + 1)) := by
    rw [hx, hNe]
    ring
  rw [hkx, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk5R : (D : ℝ) ≤ 5 * k := by exact_mod_cast hk5
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hsq : (D : ℝ) ^ 2 ≤ 25 * (k : ℝ) ^ 2 := by nlinarith
  have hn0 : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hsq hn0]

end DegreeSize

end Redundancy
