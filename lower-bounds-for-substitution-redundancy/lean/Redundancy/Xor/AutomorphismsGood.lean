import Redundancy.Xor.Propagation.SPRReduction
import Redundancy.Xor.AutomorphismsCount
import Redundancy.Xor.UniqueNeighboursCount
import Redundancy.Models.LayeredXor.Basic
import Redundancy.Xor.VirtualCount

/-!
# No large automorphisms

On good samples every substitution with many moved variables fails to be an automorphism. Used for
Theorem 1.
-/

/-! ## No large automorphisms, and case (a) of `NoNormInertRuin`

* **Permutation substitutions** (`IsPermSubst σ`): no constants, and the source map is a
  permutation `π` (`σ x = (π x, f_x)`). These are case (a) of the asymmetry problem: signed
  automorphisms.
* **Deterministic part** (`NoLargeAut T s`: every permutation sending every constraint onto a
  constraint moves at most `s` variables). -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Permutation substitutions -/

/-- **No large automorphisms**: every permutation of the variables sending every constraint onto
a constraint moves at most `s` variables. -/
def NoLargeAut (T : ParityBoard n ι) (s : ℕ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), (∀ u, ∃ u', vars T u' = (vars T u).image π) → π.support.card ≤ s

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-! ### From the sample to the systems -/

theorem kept_noLargeAut {N : ℕ} {ω : Sample N} {s₁ : ℕ}
    (h : ∀ π : Equiv.Perm (Fin (N * 3)), AutKept ω π → π.support.card ≤ s₁)
    (χ : Kept ω → Bool) : NoLargeAut (keptBoard ω χ) s₁ := by
  intro π hπ
  refine h π fun k hk => ?_
  obtain ⟨u', hu'⟩ := hπ ⟨k, hk⟩
  exact ⟨u'.1, u'.2, hu'⟩

theorem noLargeAut_reindex {n : ℕ} {ι κ : Type*} {T : ParityBoard n ι} (e : κ ≃ ι) {s : ℕ}
    (h : NoLargeAut T s) : NoLargeAut (reindex T e) s := by
  intro π hπ
  refine h π fun u => ?_
  obtain ⟨u', hu'⟩ := hπ (e.symm u)
  rw [vars_reindex, vars_reindex, Equiv.apply_symm_apply] at hu'
  exact ⟨e u', hu'⟩

/-! ### The asymptotic estimate -/

/-- The constant in front of `M^3 e^{-M}`. -/
noncomputable def autConst : ℝ := 196 * (tkA : ℝ) ^ 3 * Real.exp (6 * asymC)

theorem autBound_le {M : ℕ} (hM : 1 ≤ M) :
    ((6 * ((tkA * M : ℕ) : ℝ) + 1) ^ 2 : ℝ) * ((((tkA * M) * 3 : ℕ) : ℝ) + 1) *
        (Real.exp (6 * asymC) * Real.exp (-(((tkA * M * 3 / 128 : ℕ) : ℝ) + 1))) ≤
      autConst * (M : ℝ) ^ 3 * (Real.exp (-1)) ^ M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : (1 : ℝ) ≤ tkA := by unfold tkA; norm_num
  have hs : M ≤ tkA * M * 3 / 128 := by unfold tkA; omega
  have hsr : (M : ℝ) ≤ ((tkA * M * 3 / 128 : ℕ) : ℝ) := by exact_mod_cast hs
  have hx : 1 ≤ (tkA : ℝ) * M := by nlinarith
  have h1 : (6 * ((tkA * M : ℕ) : ℝ) + 1) ^ 2 ≤ (7 * ((tkA : ℝ) * M)) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (((tkA * M * 3 : ℕ) : ℝ) + 1) ≤ 4 * ((tkA : ℝ) * M) := by push_cast; linarith
  have h3 : Real.exp (-(((tkA * M * 3 / 128 : ℕ) : ℝ) + 1)) ≤ (Real.exp (-1)) ^ M := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have he : 0 < Real.exp (6 * asymC) := Real.exp_pos _
  calc ((6 * ((tkA * M : ℕ) : ℝ) + 1) ^ 2 : ℝ) * ((((tkA * M) * 3 : ℕ) : ℝ) + 1) *
        (Real.exp (6 * asymC) * Real.exp (-(((tkA * M * 3 / 128 : ℕ) : ℝ) + 1)))
      ≤ (7 * ((tkA : ℝ) * M)) ^ 2 * (4 * ((tkA : ℝ) * M)) *
        (Real.exp (6 * asymC) * (Real.exp (-1)) ^ M) := by gcongr
    _ = autConst * (M : ℝ) ^ 3 * (Real.exp (-1)) ^ M := by unfold autConst; ring

theorem eventually_aut_small :
    ∀ᶠ M : ℕ in atTop, autConst * (M : ℝ) ^ 3 * (Real.exp (-1)) ^ M < 1 / 8 ∧
      Real.exp (8 * asymC) ≤ M := by
  have hr : |Real.exp (-1)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hr).const_mul autConst
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    eventually_ge_atTop ⌈Real.exp (8 * asymC)⌉₊] with M hM hM'
  refine ⟨by rw [mul_assoc]; exact hM, ?_⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast hM')

/-! ### A good sample without large automorphisms -/

/-! ### The systems -/

end RandomXor

end Redundancy
