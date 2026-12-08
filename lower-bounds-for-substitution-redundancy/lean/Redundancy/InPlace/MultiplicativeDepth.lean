import Redundancy.InPlace.BoundedDefinitionsLowerBound

/-!
# Multiplicative depth of definitions

A definition of multiplicative depth `d` has `𝔽₂`-degree at most `2^d`. Used for the
multiplicative-depth form of Corollary 12.
-/

namespace Redundancy

namespace MultiplicativeDepth

open DRATNonlin ERDegree SolverCertificates BoundedDefinitions

/-- The multiplicative depth of a definition `z ↔ g(a, b)` from the depths of `a` and `b`. -/
def mdG (g : Bool → Bool → Bool) (a b : ℕ) : ℕ :=
  if gateLin g = true then max a b else max a b + 1

/-- The `𝔽₂` expansion of a gate of two functions, as functions. -/
theorem gate_expand {n' : ℕ} (g : Bool → Bool → Bool) (f₁ f₂ : Vertex n' → Bool) :
    (fun v => bitVal (g (f₁ v) (f₂ v))) =
      (fun _ => bitVal (g false false)) +
        (bitVal (g true false) + bitVal (g false false)) • (fun v => bitVal (f₁ v)) +
        (bitVal (g false true) + bitVal (g false false)) • (fun v => bitVal (f₂ v)) +
        (if gateLin g = true then 0 else (fun v => bitVal (f₁ v)) * fun v => bitVal (f₂ v)) := by
  funext v
  rw [bitVal_gate g (f₁ v) (f₂ v)]
  split_ifs <;> simp

/-- **An affine gate takes the `max` of the degrees.** -/
theorem degLE_gate_lin {n' : ℕ} {g : Bool → Bool → Bool} (hg : gateLin g = true)
    {f₁ f₂ : Vertex n' → Bool} {a b : ℕ} (h₁ : DegLE (ZMod 2) a fun v => bitVal (f₁ v))
    (h₂ : DegLE (ZMod 2) b fun v => bitVal (f₂ v)) :
    DegLE (ZMod 2) (max a b) fun v => bitVal (g (f₁ v) (f₂ v)) := by
  rw [gate_expand, if_pos hg]
  exact (((degLE_const _).add ((h₁.mono (le_max_left _ _)).smul _)).add
    ((h₂.mono (le_max_right _ _)).smul _)).add (DegLE.zero _)

/-- **Any gate: the degrees add.** -/
theorem degLE_gate_any {n' : ℕ} (g : Bool → Bool → Bool)
    {f₁ f₂ : Vertex n' → Bool} {a b : ℕ} (h₁ : DegLE (ZMod 2) a fun v => bitVal (f₁ v))
    (h₂ : DegLE (ZMod 2) b fun v => bitVal (f₂ v)) :
    DegLE (ZMod 2) (a + b) fun v => bitVal (g (f₁ v) (f₂ v)) := by
  rw [gate_expand]
  have hm : DegLE (ZMod 2) (a + b)
      (if gateLin g = true then 0 else (fun v => bitVal (f₁ v)) * fun v => bitVal (f₂ v)) := by
    split_ifs
    · exact DegLE.zero _
    · exact h₁.mul h₂
  exact (((degLE_const _).add ((h₁.mono (Nat.le_add_right _ _)).smul _)).add
    ((h₂.mono (Nat.le_add_left _ _)).smul _)).add hm

/-- **Multiplicative depth `md` gives degree `≤ 2 ^ md`.** -/
theorem degLE_pow_mdG {n' : ℕ} (g : Bool → Bool → Bool)
    {f₁ f₂ : Vertex n' → Bool} {a b : ℕ} (h₁ : DegLE (ZMod 2) (2 ^ a) fun v => bitVal (f₁ v))
    (h₂ : DegLE (ZMod 2) (2 ^ b) fun v => bitVal (f₂ v)) :
    DegLE (ZMod 2) (2 ^ mdG g a b) fun v => bitVal (g (f₁ v) (f₂ v)) := by
  unfold mdG
  split_ifs with hg
  · refine (degLE_gate_lin hg h₁ h₂).mono ?_
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by norm_num) h)]
    · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right (by norm_num) h)]
  · refine (degLE_gate_any g h₁ h₂).mono ?_
    have ha : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hb : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    omega

end MultiplicativeDepth

end Redundancy
