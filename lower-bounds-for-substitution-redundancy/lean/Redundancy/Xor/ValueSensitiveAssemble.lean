import Redundancy.Xor.Assemble
import Redundancy.Xor.ValueSensitive

/-!
# SR⁻ from the value-sensitive statement

The SR⁻ lower bound from the value-sensitive statement, and the case of substitutions with a
constant. Used for Theorem 1.
-/

/-! ## The plug-in for `NoNormInertRuinV'`

* `ConstInertRuinFreeV' T r ρ s t`: case (b2) of `NoNormInertRuinV'`. No substitution with a
  constant that reads no variable of `supp β`, for `β` with `|supp β| ≤ s` locally consistent at
  radius `ρ`, is `InertModV` modulo `β` and moves more than `t` variables.
* `noNormInertRuinV'_of_const`: on a system with the facts of and no retraction moving more
  than `n / 128` variables (case (b1)), `ConstInertRuinFreeV'` gives `NoNormInertRuinV'`.
  Substitutions without constants are plain inert (`InertModV.inert_of_noConst`).
* `srMinus_lowerBound_of_noNormInertRuinV'` (deterministic): for `K ≥ 30` and `n ≥ prBs K`,
  `NoNormInertRuinV' T 28 (7 (3 (n / tkA) + 8) + 1) (n / 2^K) (n / tkA)` gives
  `2^{n / prBs K} ≤ 2 |L|` for every full SR⁻ refutation `L`.
  `srMinus_lowerBound_of_constV'` is the same from `NoLargeRetr` and `ConstInertRuinFreeV'`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset RandomXor

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Case (b2) of `NoNormInertRuinV'`**: the substitutions with a constant. -/
def ConstInertRuinFreeV' (T : ParityBoard n ι) (r ρ s t : ℕ) : Prop :=
  ∀ β : Pattern n, β.support.card ≤ s → LocConsistent T ρ β → ∀ σ : LitSubst n,
    ¬ (∀ x, ∃ q, σ x = .inr q) → xShadow σ β.support = ∅ → InertModV T r β σ → MovesAtMost t σ

/-- **The case split of `NoNormInertRuinV'`**: constant-free substitutions are inert, so they
are handled by the absence of large automorphisms and retractions. -/
theorem noNormInertRuinV'_of_const {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hK : TrivialKernel T) {s₁ : ℕ} (hU : HasUniqueNbr T s₁) (hA : NoLargeAut T s₁)
    (hR : NoLargeRetr T s₁) {r ρ s t : ℕ} (hc : ConstInertRuinFreeV' T r ρ s t) :
    NoNormInertRuinV' T r ρ s t := by
  intro β hβ hloc σ hx hI
  by_cases hσ : ∀ x, ∃ q, σ x = .inr q
  · exact caseB1_of_noLargeRetr hLS hK hU hA hR t σ hσ (hI.inert_of_noConst hσ)
  · exact hc β hβ hloc σ hσ hx hI

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

/-- **Full SR⁻ from the full-radius value-sensitive target, deterministically.** -/
theorem srMinus_lowerBound_of_noNormInertRuinV' {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hno : NoNormInertRuinV' T 28 (7 * (3 * (n / tkA) + 8) + 1) (n / 2 ^ K) (n / tkA)) :
    ∀ L : List (Pattern n), LineCheckedBy (fun _ _ => True) (board T) L →
      RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  obtain ⟨hb1, hb2, hb3⟩ := divK_bounds n hK
  exact srMinus_lowerBound_of_remainder K hK hn hP fun N ρ hexp hsupp hnear =>
    inertOutsideRemainder_of_noNormInertRuinV' (s₀ := n / 2 ^ (K + 6)) (w₀ := n / prWs K)
      (by norm_num) hexp le_rfl hsupp hnear (by omega) (by omega) le_rfl hno

/-- **Full SR⁻ from cases (b1) and (b2) of the full-radius target.** -/
theorem srMinus_lowerBound_of_constV' {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hR : NoLargeRetr T (n / 128))
    (hc : ConstInertRuinFreeV' T 28 (7 * (3 * (n / tkA) + 8) + 1) (n / 2 ^ K) (n / tkA)) :
    ∀ L : List (Pattern n), LineCheckedBy (fun _ _ => True) (board T) L →
      RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  have hP' := hP
  obtain ⟨-, hK', -, -, -, -, hLS, -, -, -, hUl, -, hA⟩ := hP'
  exact srMinus_lowerBound_of_noNormInertRuinV' K hK hn hP
    (noNormInertRuinV'_of_const (hLS.mono (by norm_num)) hK' hUl hA hR hc)

end RandomXor

end Redundancy
