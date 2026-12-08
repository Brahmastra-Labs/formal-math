import Redundancy.Xor.PRMiddleWidthFreeness
import Redundancy.Xor.Residual

/-!
# The PR⁻ lower bound on random 3-XOR systems

The full PR⁻ size lower bound on the random 3-XOR systems, unconditionally. Used for Theorem 1 and
Proposition 10.
-/

/-! ## Full PR⁻ on the layered systems

Take the systems,
lines of width at most `w = n / 2^200`, and the safe restrictions of with `τ = 68` and
support at most `w`. At each of these restrictions, every PR witness `ω` (a partial assignment
of any width) of a line of width `≤ w` in the expansion family gives the rigidity conclusion:

* `|ω| ≤ t`: it moves at most `t` variables (unique neighbours);
* `|ω| ≥ n − t`: it reads at most `t` variables (odd dependency);
* otherwise: the middle range, since `1200 · 19^{28} · 44 · w ≤ t`.

So the PR class is `AvgRigid` for this family with no exceptional index at all
(`avgRigid_prMinus`), and `size_lowerBound_of_avgRigid` gives:

- The constants are astronomical (`2^{-3060}` in the exponent), and the bound is linear in `n`
  only through them.
- The witness class is PR: `σ = ofPattern ω`. Witnesses with a large constant part and a
  nontrivial renaming elsewhere are not covered; the argument uses that the pull-back of a
  straddler stays on the straddler's own variables, which fails for a renaming.
- Nothing here bounds systems with new variables (parity systems have short ER refutations),
  and nothing decides `NP` versus `coNP`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

theorem nat_cast_div_le (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  have h1 : n < (n / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := n) hd
    nlinarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdr]
  exact_mod_cast h1.le

theorem nat_div_cast_ge (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
  have := nat_cast_div_le n d hd
  have h2 : ((n / d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have : (n : ℝ) / d - 1 ≤ (n : ℝ) / d := by linarith
  -- n / d - 1 < ⌊n / d⌋ + 1 - 1
  have h3 : (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdr]
    have := Nat.lt_div_mul_add (a := n) hd
    have : n < (n / d + 1) * d := by nlinarith
    exact_mod_cast this
  linarith

/-- **PR rigidity at every restriction of small support.** On a system with an odd dependency,
unique neighbours up to `t`, degree at most six, three boundary variables on sets of fewer than
`28` constraints and cut expansion avoiding a set at scale `t`: at every relative expander `ρ`
(up to `R = 14 k`, `k = 3t + 8`) with `1200 · 19^{28} (|supp ρ| + 43 w) ≤ t` and `w ≤ t`, every
PR witness of a line of width `≤ w` in the expansion family gives the rigidity conclusion. -/
theorem relRigidConclusion_prMinus {n m : ℕ} {T : ParityBoard n (Fin m)} {D : Finset (Fin m)}
    (hD : OddDependency T D) {t w : ℕ} (hU : HasUniqueNbr T t)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ K : Finset (Fin m), K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card)
    (hcut : ∀ W X : Finset (Fin n), t ≤ W.card → t ≤ n - W.card →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
          Disjoint (vars T u) X).card + 1200 * X.card)
    (hwt : w ≤ t) {ρ : Pattern n} (hR : RelExpander T ρ (2 * (7 * (3 * t + 8))) 7)
    (hρ : 1200 * (19 ^ 28 * (ρ.support.card + 43 * w)) ≤ t)
    {A : Pattern n} {σ : LitSubst n} (hσ : PRWidthAtMost n σ) (hA : A.width ≤ w)
    (hmem : RelMem T ρ 7 (3 * t + 8) A) : RelRigidConclusion T ρ 7 (3 * t + 8) A σ := by
  obtain ⟨ω, -, rfl⟩ := hσ
  have hk : 2 * (7 * (3 * t + 8)) ≤ 2 * (7 * (3 * t + 8)) := le_rfl
  by_cases h1 : ω.width ≤ t
  · exact RelRigid.of_restrictedRigid (restrictedRigid_movesAtMost T hU (w := w) (by omega)
      (S := fun _ σ => MovesAtMost t σ) fun _ _ h _ => h) hk (by omega) ρ hR A _
      ((movesAtMost_ofPattern ω).trans h1) hA hmem
  by_cases h2 : n ≤ ω.width + t
  · exact RelRigid.of_restrictedRigid (restrictedRigid_readsAtMost T hD (w := w) (r := t)
      (by omega) (S := fun _ σ => ReadsAtMost t σ) fun _ _ h _ => h) hk (by omega) ρ hR A _
      (readsAtMost_ofPattern h2) hA hmem
  have hsm : 1200 * (19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width)) <
      min ω.width (n - ω.width) := by
    have : 1200 * (19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width)) ≤
        1200 * (19 ^ 28 * (ρ.support.card + 43 * w)) := by
      norm_num
      nlinarith
    omega
  exact relRigidConclusion_prMid hR (by omega) hmem hdeg (fun K hK hK4 => hLB K hK (by omega))
    hcut (by omega) (by omega) (t := t) (by omega) (by omega) hsm

/-- **PR witnesses are averaged-rigid** (with no exceptional index) on the family of
`prSafeFamily`. -/
theorem avgRigid_prMinus {n m : ℕ} {T : ParityBoard n (Fin m)} {N c k w b : ℕ}
    {ρ : Fin N → Pattern n}
    (h : ∀ i (A : Pattern n) (σ : LitSubst n), PRWidthAtMost n σ → A.width ≤ w →
      RelMem T (ρ i) c k A → RelRigidConclusion T (ρ i) c k A σ) :
    AvgRigid T ρ c k w b (fun _ σ => PRWidthAtMost n σ) := by
  classical
  intro A σ hσ hA
  rw [filter_false_of_mem fun i _ hi => hi.2 (h i A σ hσ hA hi.1)]
  simp

end RandomXor

end Redundancy
