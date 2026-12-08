import Redundancy.Models.LayeredXor.Count

/-!
# No excess up to a fixed size

No configuration of at most `J` triples has excess, except on few samples. Used for Theorem 1.
-/

/-! ## No excess up to `J`

`NoExcessUpTo ω J`: no `1 ≤ j ≤ J` positions read at most `2j − 1`
variables. `NoExcess ω` is `NoExcessUpTo ω 8`. By the numeric bound, at most `J² · 108^J · (n!)^6 /
n` samples fail it
(`card_excessBadUpTo_le`). For `J = 9` this is `81 · 108^9 / n` of the samples. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

variable {N : ℕ}

/-- No configuration of at most `J` positions has excess. -/
def NoExcessUpTo (ω : Sample N) (J : ℕ) : Prop :=
  ∀ F : Finset (Pos N), 1 ≤ F.card → F.card ≤ J → 2 * F.card ≤ (F.biUnion (rv ω)).card

theorem NoExcessUpTo.noExcess {ω : Sample N} {J : ℕ} (h : NoExcessUpTo ω J) (hJ : 8 ≤ J) :
    NoExcess ω :=
  fun F h1 h8 => h F h1 (h8.trans hJ)

/-- The samples with excess at some `j ≤ J`. -/
noncomputable def excessBadUpTo (N J : ℕ) : Finset (Sample N) :=
  (Finset.Icc 1 J).biUnion fun j => denseBad N j (2 * j - 1)

theorem noExcessUpTo_of_not_mem {ω : Sample N} {J : ℕ} (h : ω ∉ excessBadUpTo N J) :
    NoExcessUpTo ω J := by
  classical
  intro F h1 hJ
  by_contra hlt
  push Not at hlt
  refine h (Finset.mem_biUnion.mpr ⟨F.card, Finset.mem_Icc.mpr ⟨h1, hJ⟩, ?_⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F, rfl, by omega⟩

/-- **No excess up to `J`, except on `J² · 108^J (n!)^6 / n` samples.** -/
theorem card_excessBadUpTo_le (hN : 0 < N) {J : ℕ} (hJn : 2 * J ≤ N * 3) :
    ((excessBadUpTo N J).card : ℝ) * (N * 3 : ℕ) ≤
      (J : ℝ) * J * 108 ^ J * ((N * 3).factorial : ℝ) ^ 6 := by
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast (show 0 < N * 3 by omega)
  have h1 := Finset.card_biUnion_le (s := Finset.Icc 1 J)
    (t := fun j => denseBad N j (2 * j - 1))
  have hterm : ∀ j ∈ Finset.Icc 1 J, ((denseBad N j (2 * j - 1)).card : ℝ) * (N * 3 : ℕ) ≤
      (J : ℝ) * 108 ^ J * ((N * 3).factorial : ℝ) ^ 6 := by
    intro j hj
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
    have := card_denseBad_le hN (j := j) (w := 2 * j - 1) (e := 1) hj1 (by omega) (by omega)
    rw [pow_one] at this
    have hj' : (j : ℝ) ≤ J := by exact_mod_cast hjJ
    have h108 : (108 : ℝ) ^ j ≤ 108 ^ J := pow_le_pow_right₀ (by norm_num) hjJ
    have hF : (0 : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 := by positivity
    calc ((denseBad N j (2 * j - 1)).card : ℝ) * (N * 3 : ℕ)
        ≤ 108 ^ j * ((j : ℝ) / (N * 3 : ℕ)) * ((N * 3).factorial : ℝ) ^ 6 * (N * 3 : ℕ) :=
          mul_le_mul_of_nonneg_right this hn.le
      _ = 108 ^ j * j * ((N * 3).factorial : ℝ) ^ 6 := by field_simp
      _ ≤ 108 ^ J * J * ((N * 3).factorial : ℝ) ^ 6 := by gcongr
      _ = _ := by ring
  calc ((excessBadUpTo N J).card : ℝ) * (N * 3 : ℕ)
      ≤ (∑ j ∈ Finset.Icc 1 J, ((denseBad N j (2 * j - 1)).card : ℝ)) * (N * 3 : ℕ) := by
        gcongr
        exact_mod_cast h1
    _ = ∑ j ∈ Finset.Icc 1 J, ((denseBad N j (2 * j - 1)).card : ℝ) * (N * 3 : ℕ) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 J, (J : ℝ) * 108 ^ J * ((N * 3).factorial : ℝ) ^ 6 :=
        Finset.sum_le_sum hterm
    _ = _ := by simp; ring

end RandomXor

end Redundancy
