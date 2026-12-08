import Redundancy.OtherSystems.BCXor
import Redundancy.OtherSystems.PCMultilinear
import Redundancy.OtherSystems.DegreeSize

/-!
# The degree–size relation in the forms used

The degree–size relations used for Res(⊕) and for RAT over Res(⊕) are theorems. Serves the
supporting lower bounds (not in the paper).
-/

/-! ## The named hypotheses of, proved

proves the relation from a degree lower bound in the polynomial calculus on
functions (`Refutes`). and state it from a lower bound in the polynomial calculus on
polynomials with the Boolean axioms (`PCRefutes` on `litsPoly` generators). The two calculi
refute the same families in the same degree (`pcRefutes_of_cornerRefutes`, : the Boolean
axioms multilinearize every line), so:

* **`pangDegreeSize_bcXor : BCXor.PangDegreeSize`** with `c = 100`, no polynomial factor;
* **`pangDegreeSize_pcGenXor : PCGenXor.PangDegreeSize`** with `c = 1/100`, `a = 1` (the factor
  `n + 1` only absorbs the range `D < 32`; the semantic weakening of `XorStep` costs nothing); -/

namespace Redundancy

namespace DegreeSize

open Finset ARLowerBound DRATNonlin PolyCalc SolverCertificates

variable {n : ℕ}

/-- A lower bound for `PCRefutes` is a lower bound for `Refutes`. -/
theorem not_refutes_of_not_pcRefutes {F : Finset (Pattern n)} {D : ℕ}
    (hw : ∀ Q ∈ F, Q.fixed.card ≤ D)
    (h : ¬ PCRefutes (fun Q : F => litsPoly (ZMod 2) Q.1.fixed) D) :
    ¬ Refutes (ZMod 2) F D := by
  intro href
  refine h (pcRefutes_of_cornerRefutes ?_)
  refine PCF.cornerLine (P := fun Q : F => litsPoly (ZMod 2) Q.1.fixed) (fun f hf => ?_) href
  obtain ⟨Q, hQ, rfl⟩ := hf
  exact ⟨⟨Q, hQ⟩, (totalDegree_litsPoly_le _).trans (hw Q hQ), cornerFn_litsPoly _⟩

/-- **`BCXor.PangDegreeSize` holds**, with `c = 100`. -/
theorem pangDegreeSize_bcXor : BCXor.PangDegreeSize := by
  refine ⟨100, by norm_num, fun n G w D L hw hD hpc hL => ?_⟩
  have hw' : ∀ Q ∈ G, Q.fixed.card ≤ w := hw
  have hfl := not_refutes_of_not_pcRefutes (fun Q hQ => (hw' Q hQ).trans (by omega)) hpc
  have hDn := deg_lt_of_xorRefutation hfl hL
  have hlen : 1 ≤ L.length := List.length_pos_of_mem hL.2
  by_cases h32 : 32 ≤ D
  · have hexp := xor_size_exp hfl hw' hD h32 hL
    set k := D ^ 2 / (100 * n) with hk
    have hkm : k * (100 * n) ≤ D ^ 2 := Nat.div_mul_le_self _ _
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hkR : (k : ℝ) * (100 * n) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hkm
    have hkle : (k : ℝ) ≤ (D : ℝ) ^ 2 / (50 * (n + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    have h2 : (2 : ℝ) ^ k ≤ Real.exp k := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 k
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h3 : (2 : ℝ) ^ k ≤ L.length := h2.trans ((Real.exp_le_exp.mpr hkle).trans hexp)
    exact_mod_cast h3
  · have hlt : D ^ 2 < 100 * n := by nlinarith
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact hlen

end DegreeSize

end Redundancy
