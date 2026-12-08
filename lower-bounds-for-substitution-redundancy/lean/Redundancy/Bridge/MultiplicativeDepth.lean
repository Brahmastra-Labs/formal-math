import Redundancy.Bridge.BoundedDefinitions
import Redundancy.InPlace.MultiplicativeDepth

/-!
# Corollary 12 for definitions of bounded multiplicative depth

`RandomRegular3CnfInPlaceMulDepthLowerBound` of `Statement.lean`: definitions of multiplicative
depth `≤ d` have `𝔽₂`-degree `≤ 2^d`, so the bounded-degree form of Corollary 12 applies with
`s = 2^d`.
-/

namespace Redundancy

namespace MultiplicativeDepth

open Finset Redundancy

variable {n : ℕ}

theorem isAffineGate_iff {g : Bool → Bool → Bool} :
    IsAffineGate g ↔ ERDegree.gateLin g = true := by
  unfold IsAffineGate ERDegree.gateLin
  simp

/-- The step of the multiplicative depth in `InPlaceERMulDepthAtMost` is the library's `mdG`. -/
theorem md_eq (g : Bool → Bool → Bool) (a b : ℕ) :
    (open Classical in if IsAffineGate g then max a b else max a b + 1) =
      mdG g a b := by
  unfold mdG
  by_cases hg : IsAffineGate g
  · rw [if_pos hg, if_pos (isAffineGate_iff.mp hg)]
  · rw [if_neg hg, if_neg (fun h => hg (isAffineGate_iff.mpr h))]

/-- **Multiplicative depth `≤ d` gives `𝔽₂`-degree `≤ 2^d`.** -/
theorem mulDepthInDeg {d : ℕ} {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ}
    (h : InPlaceERMulDepthAtMost d X F Γ k) : InPlaceERDegreeAtMost (2 ^ d) X F Γ k := by
  obtain ⟨μ, h⟩ := h
  suffices H : ∃ φ, (∀ x, F2DegreeLE (2 ^ μ x) fun v => if φ x v then 1 else 0) ∧
      InPlaceERLabelled (fun x v => v x) (fun g f₁ f₂ v => g (f₁ v) (f₂ v))
        (fun f => F2DegreeLE (2 ^ d) fun v => if f v then 1 else 0) X F Γ φ k by
    obtain ⟨φ, -, h'⟩ := H
    exact ⟨φ, h'⟩
  induction h with
  | start => exact ⟨_, fun x => BoundedDefinitions.degLE_var x, .start⟩
  | res _ hs ih =>
    obtain ⟨φ, hφ, h'⟩ := ih
    exact ⟨φ, hφ, .res h' hs⟩
  | del C _ hC ih =>
    obtain ⟨φ, hφ, h'⟩ := ih
    exact ⟨φ, hφ, .del C h' hC⟩
  | @define Γ μ k z a b g _ hz ha hb hzΓ hok ih =>
    obtain ⟨φ, hφ, h'⟩ := ih
    have hnew : F2DegreeLE (2 ^ mdG g (μ a) (μ b))
        fun v => if g (φ a v) (φ b v) then 1 else 0 := degLE_pow_mdG g (hφ a) (hφ b)
    have hd : mdG g (μ a) (μ b) ≤ d := by
      rw [← md_eq]; exact hok
    have hnew' : F2DegreeLE (2 ^ d) fun v => if g (φ a v) (φ b v) then 1 else 0 :=
      DRATNonlin.DegLE.mono hnew (Nat.pow_le_pow_right (by norm_num) hd)
    refine ⟨_, fun x => ?_, .define z a b g h' hz ha hb hzΓ hnew'⟩
    by_cases hx : x = z
    · rw [hx, Function.update_self, Function.update_self, md_eq]; exact hnew
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact hφ x

/-- **The multiplicative-depth lower bound from the restricted lower bound** (`s = 2^d`). -/
theorem inPlaceMulDepthLowerBound_of {P N : ℕ} {F : CNF (N * 3)} (h :
    LowerBoundInPlaceBoundedDefinitions P N F) :
    LowerBoundInPlaceMulDepth P N F := by
  intro t d X Γ k h8 hΓ hrun
  exact h t (2 ^ d) X Γ k (Nat.one_le_two_pow) h8 hΓ
    (Or.inr (Or.inl (mulDepthInDeg hrun)))

open Classical in
/-- **Corollary 12 for multiplicative depth, from Corollary 12 for bounded degree.** -/
theorem mulDepthWhp_of (H : RandomRegular3CnfInPlaceBoundedLowerBound) :
    RandomRegular3CnfInPlaceMulDepthLowerBound := by
  intro P hP ε hε
  filter_upwards [H P hP ε hε] with N hN
  obtain ⟨h1, h2⟩ := hN
  refine ⟨h1, h2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    have hF' := (mem_filter.mp hF).2
    exact mem_filter.mpr ⟨mem_univ _, hF'.1, hF'.2.1, inPlaceMulDepthLowerBound_of hF'.2.2⟩

end MultiplicativeDepth

/-- **Corollary 12, multiplicative depth.** From `Bridge.randomRegular3Cnf_inPlaceBoundedLowerBound`
with `s = 2^d`. -/
theorem Bridge.randomRegular3Cnf_inPlaceMulDepthLowerBound :
    RandomRegular3CnfInPlaceMulDepthLowerBound :=
  MultiplicativeDepth.mulDepthWhp_of Bridge.randomRegular3Cnf_inPlaceBoundedLowerBound

end Redundancy
