import Redundancy.Cnf.LargeWitness.CountLayered

/-!
# The structure behind the SR⁻ lower bound

A deterministic list of structural properties of a 3-CNF that gives the SR⁻ lower bound, and the
transfer to the configuration model. Serves Theorem 2.
-/

/-! ## The SR⁻ lower bound from structural properties

Fix `P` and `N`; the formula `F` lives on `n = 3N` variables, clauses are
forbidden faces. `UniformStructure P N μn F` says:

* `unsat`: `F` is unsatisfiable;
* `supp3`: every clause reads exactly three variables;
* `deg`: every variable is read by at most `2P` clauses;
* `bal`: every literal is forbidden by at least `P − 1` clauses (so degrees lie in
  `{2P − 2, 2P − 1, 2P}` and the signs are balanced up to one clause);
* `ls`: every `j ≤ 4` clauses read at least `2j + 1` variables (no cycle among four clauses);
* `sparse`: every `j ≤ 2P · shellS P` clauses read at least `2j` variables (at most one cycle in
  a set of constant size);
* `exp53`: `5/3` expansion up to `sparseR (2P) n` clauses;
* `expD`: `(2 − 1/(4P+1))` expansion up to `bcDupRexp P N = n / (108P)^{4P+1}` clauses;
* `h1`: `LocalDeficit F (gammaClose P) 1 (deficitRadius P N)` (local deficit);
* `h2`: `MapBound F μn 2 (deficitRadius P N)` (map bound).

**`srMinus_floor_of_structure`**: for `P ≥ 8`, `K ≥ shellK P`, the gap `μn < 16 · gammaClose P`
and `N` large (`K · 4 · 2^{restrAK P K} + 4 (6P + 15) ≤ restrWd P N`), every `F` with
`UniformStructure P N μn F` is unsatisfiable and every line-checked SR⁻ refutation `L` of `F`
has `2^{restrBK P N K} ≤ 2 |L|`.

The proof is the proof, and with `layF ω` replaced by `F`: every step of
the layered proof below the events of the model was already a statement about a general `F`.
`SmallRobust` and `BlockSat3` are consequences of `sparse`, `deg`, `bal` (`smallRobust`,
`blockSat3`). -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

variable {P N : ℕ}

/-! ### The structure -/

/-! ### The package of restrictions -/

open Classical in
/-- **The package for a general formula, line width a parameter, supports at most `w + 1`**
(`sparse_exists_crit2Families_supp` with `layF ω` replaced by `F`). -/
theorem exists_crit2Families_supp_of {F : Finset (Pattern (N * 3))} {A Y W Cw S w k B : ℕ}
    (hP : 1 ≤ P) (hF : CNF3SparseD F (2 * P) 0)
    (hlit : ∀ (x : Fin (N * 3)) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp0 : ∀ C ⊆ F, C.card ≤ bcDupRexp P N →
      (2 * (4 * P + 1) - 1) * C.card ≤ (4 * P + 1) * (C.biUnion Pattern.support).card)
    (hcard : F.card ≤ 2 * P * (N * 3))
    (hwEq : w = N * 3 / Cw) (hCw : 0 < Cw) (hlargeN : 16 * Cw * Y < 2 ^ A)
    (hYN : Y = 2 * P * 2 ^ (11 * S) + 8 + 2 * W)
    (hWN : W = (2 * ((1 + 3 * (2 * P)) ^ 4 * 2 ^ (1 + 3 * (2 * P)))) ^
      (4 * ((4 * P + 1) * (3 * (2 * P) + 3))))
    (hA8 : 8 * ((4 * P + 1) * (3 * (2 * P) + 3)) * restrA1 P + 6 * S ≤ A)
    (hs : 16 * (3 * (2 * P)) ^ 2 ≤ 2 ^ S)
    (hwk4 : w ≤ k / 4) (hB : B = w / (4 * 2 ^ A) - 1)
    (hk : 4 * (6 * P + 15) ≤ k) (hw : 4 * 2 ^ A ≤ w)
    (hsr : SmallRobust F 2 (2 * bcDupC P)) :
    w + 2 * max w 3 + 1 < k ∧
    ∃ (M : ℕ) (ρ : Fin M → Pattern (N * 3)), 0 < M ∧
      (∀ i, PeelRel F (ρ i) (bcDupR P N) (2 * bcDupC P)) ∧
      (∀ i, (ρ i).support.card ≤ w + 1) ∧
      ∀ A' : Pattern (N * 3), w < A'.width →
        2 ^ B * (univ.filter fun i => Compat (ρ i) A').card ≤ M := by
  have hocc : Occ2 F := fun ⟨x, b⟩ => le_trans (by norm_num) (hlit x b)
  have hexp := hexp0
  have hR : 2 * P * bcDupR P N ≤ bcDupRexp P N := by
    unfold bcDupR; rw [mul_comm]; exact Nat.div_mul_le_self _ _
  set p : ℝ := (1 / 2 : ℝ) ^ A with hp
  set Wr : ℝ := ((2 * ((1 + 3 * (2 * P)) ^ 4 * 2 ^ (1 + 3 * (2 * P))) : ℕ) : ℝ) ^
    (4 * ((4 * P + 1) * (3 * (2 * P) + 3))) with hWr
  have hWr' : Wr = (W : ℝ) := by rw [hWr, hWN]; push_cast; rfl
  have hp0 : 0 < p := by positivity
  have hpa : p * 2 ^ A = 1 := by rw [hp, ← mul_pow]; norm_num
  have hm : (F.card : ℝ) ≤ 2 * P * ((N * 3 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hnw : ((N * 3 : ℕ) : ℝ) < Cw * (w + 1) := by
    have h1 : w = (N * 3) / Cw := hwEq
    have hCpos : 0 < Cw := hCw
    have h2 : (N * 3) < Cw * ((N * 3) / Cw + 1) := by
      have := Nat.div_add_mod (N * 3) (Cw)
      have := Nat.mod_lt (N * 3) hCpos
      nlinarith
    rw [← h1] at h2
    exact_mod_cast h2
  have hlarge : (16 * Cw * Y : ℝ) < 2 ^ A := by exact_mod_cast hlargeN
  have hYdef : (Y : ℝ) = 2 * P * 2 ^ (11 * S) + 8 + 2 * (W : ℝ) := by
    rw [hYN]; push_cast; ring
  have hY0 : (0 : ℝ) ≤ Y := by positivity
  have hY8 : (8 : ℝ) ≤ Y := by
    rw [hYdef]
    have : (0 : ℝ) ≤ 2 * P * 2 ^ (11 * S) + 2 * (W : ℝ) := by positivity
    linarith
  have hn0 : (0 : ℝ) ≤ ((N * 3 : ℕ) : ℝ) := by positivity
  have h2 : 8 * p * ((N * 3 : ℕ) : ℝ) * Y ≤ w + 1 := by
    have hCw0 : (0 : ℝ) ≤ Cw := by positivity
    have h3 : 8 * p * ((N * 3 : ℕ) : ℝ) * Y ≤ 8 * p * (Cw * (w + 1)) * Y := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnw.le (by positivity)) hY0
    have h4 : 8 * p * (Cw * (w + 1)) * Y =
        (w + 1) * (p * (16 * Cw * Y)) / 2 := by ring
    have h5 : p * (16 * Cw * Y) ≤ 1 := by
      calc p * (16 * Cw * Y) ≤ p * 2 ^ A :=
            mul_le_mul_of_nonneg_left hlarge.le hp0.le
        _ = 1 := hpa
    have hw0 : (0 : ℝ) ≤ w + 1 := by positivity
    nlinarith
  have hy : 2 * (F.card * (2 ^ (11 * S) * p ^ 2) +
      (8 * ((N * 3 : ℕ) : ℝ) * p ^ 2 + 2 * ((N * 3 : ℕ) : ℝ) * p ^ 2 * Wr)) ≤ p * (w + 1) / 4 := by
    rw [hWr']
    have h1 : 2 * (F.card * (2 ^ (11 * S) * p ^ 2) +
        (8 * ((N * 3 : ℕ) : ℝ) * p ^ 2 + 2 * ((N * 3 : ℕ) : ℝ) * p ^ 2 * (W : ℝ))) ≤
          2 * p ^ 2 * ((N * 3 : ℕ) : ℝ) * Y := by
      rw [hYdef]
      have : (F.card : ℝ) * (2 ^ (11 * S) * p ^ 2) ≤
          2 * P * ((N * 3 : ℕ) : ℝ) * (2 ^ (11 * S) * p ^ 2) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      nlinarith
    nlinarith
  have hb : 4 * (B + 1) * 2 ^ A ≤ w + 1 := by
    have h1 : B + 1 = w / (4 * 2 ^ A) := by
      rw [hB]
      have : 1 ≤ w / (4 * 2 ^ A) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      omega
    rw [h1]
    have := Nat.div_mul_le_self (w) (4 * 2 ^ A)
    calc 4 * (w / (4 * 2 ^ A)) * 2 ^ A =
        w / (4 * 2 ^ A) * (4 * 2 ^ A) := by ring
      _ ≤ w := this
      _ ≤ w + 1 := Nat.le_succ (w)
  have hp4 : p ≤ 1 / 4 := by
    have ha2 : 2 ≤ A := by
      have h1 : 1 ≤ (4 * P + 1) * (3 * (2 * P) + 3) := Nat.mul_pos (by omega) (by omega)
      have h2 : 1 ≤ restrA1 P := by unfold restrA1; omega
      have : 8 ≤ 8 * ((4 * P + 1) * (3 * (2 * P) + 3)) * restrA1 P :=
        calc 8 = 8 * 1 * 1 := rfl
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2
      omega
    rw [hp]
    calc (1 / 2 : ℝ) ^ A ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
      _ = 1 / 4 := by norm_num
  have hK : ((N * 3 : ℕ) : ℝ) * p + 2 * (F.card * (2 ^ (11 * S) * p ^ 2) +
      (8 * ((N * 3 : ℕ) : ℝ) * p ^ 2 + 2 * ((N * 3 : ℕ) : ℝ) * p ^ 2 * Wr)) ≤
        ((w + 1 : ℕ) : ℝ) / 2 := by
    have h := supp_arith hp0.le hn0 hY8 hp4 h2 hy
    rw [Nat.cast_add, Nat.cast_one]
    exact h
  have hk2 : w + 2 * max (w) 3 + 1 < k := by
    rcases le_total w 3 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  exact ⟨hk2, exists_crit2Families_supp (Δ := 2 * P) (d := 4 * P + 1)
    (R₀ := bcDupRexp P N) (R' := bcDupR P N) (a := A) (a₁ := restrA1 P) (s := S) (w := w)
    (K := w + 1)
    hF (by omega) hocc hlit hexp (by omega) hR hsr (bcr_hA P)
    (by omega) hs (by omega) hy hb hK⟩

/-! ### The candidate inequality and the union-closed witness -/

/-! ### The lower bound -/

end Regular

end Redundancy
