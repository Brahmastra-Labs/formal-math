import Redundancy.Clausal.UnitPropagation

/-!
# The walk systems and the SR⁻/PR⁻ separation

SR⁻ in exactly the form of Buss and Thapen (no RAT, no permissive witnesses) and the statement of
the separation of Proposition 10 on the walk systems `walkXor`. The two directions are stated each
in the safe direction: short SR⁻ refutations in Buss and Thapen's form, long PR⁻ refutations in the
more permissive library form.
-/

namespace Redundancy.WalkSeparation

open Clausal

variable {n : ℕ}

/-! ### SR⁻ exactly as in Buss–Thapen -/

/-- **One SR inference, exactly Buss and Thapen's Definition 1.16 for SR** (no RAT, no permissive
form): the clause `C` is RUP with respect to `Γ`, or it is SR with respect to `Γ` in the form of
Definition 1.13 (`Witness`: `τ ⊨ C` and `Γ|α ⊢₁ Γ|τ`, `α = C̄`) for some substitution `τ`. -/
def BTSRInference (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ : Subst n, Witness Γ C τ

/-- **An SR⁻ derivation from `F` in Buss and Thapen's sense** (Definitions 1.16 and 1.18), newest
line first. Every line `C` is a non-tautological clause, all of whose variables occur in `F`, and is
inferred by `BTSRInference` from `F` together with the earlier lines. Nothing is deleted. -/
inductive BTSRDerivation (F : CNF n) : List (Clause n) → Prop where
  | nil : BTSRDerivation F []
  | step {C : Clause n} {L : List (Clause n)} : BTSRDerivation F L → ¬ Taut C →
      (∀ l ∈ C, Occurs F l.1) → BTSRInference (F ∪ L.toFinset) C → BTSRDerivation F (C :: L)

/-- **An SR⁻ refutation of `F` in Buss and Thapen's sense**: a derivation after which the empty
clause is present. Its size is the number `L.length` of lines. -/
def BTSRRefutation (F : CNF n) (L : List (Clause n)) : Prop :=
  BTSRDerivation F L ∧ (∅ : Clause n) ∈ F ∪ L.toFinset

/-! ### Walk systems -/

/-! ### The constant -/

/-! ### The theorems -/

/-- **The same, on explicit walk systems, at every scale.** For every `s ≥ 2²³²` and `ℓ` with
`ℓ + 2 = 1986 s¹⁰` there are a label map `lab`, using each of the `d = 331 s¹⁰` labels exactly
six times, and right-hand sides `rhs` such that the walk system `X = walkXor lab rhs`, on
`n = ℓ + 2 + d = 2317 s¹⁰` variables, mentions every variable, is unsatisfiable, has an SR⁻
refutation in Buss and Thapen's exact
sense with at most `2 n` lines, and every PR⁻ refutation of it has at least
`2 ^ (⌊s² / (2¹⁴⁹ · 1986)⌋ - 3)` lines. -/
def WalkSRMinusVsPRMinus : Prop :=
  ∀ s : ℕ, 2 ^ 232 ≤ s → ∀ ℓ : ℕ, ℓ + 2 = 1986 * s ^ 10 →
    ∃ (lab : Fin (ℓ + 2) → Fin (331 * s ^ 10)) (rhs : Fin (ℓ + 2) → Bool),
      (∀ a, (Finset.univ.filter fun t => lab t = a).card = 6) ∧
      (∀ x : Fin (ℓ + 2 + 331 * s ^ 10), Occurs (walkXor lab rhs).cnf x) ∧
      (∀ v : Fin (ℓ + 2 + 331 * s ^ 10) → Bool, ∃ u, ¬ (walkXor lab rhs).Holds v u) ∧
      (∃ L, BTSRRefutation (walkXor lab rhs).cnf L ∧
        L.length ≤ 2 * (ℓ + 2 + 331 * s ^ 10)) ∧
      ∀ L, Clausal.SystemRefutation .PR (walkXor lab rhs).cnf L →
        2 ^ (s ^ 2 / (2 ^ 149 * 1986) - 3) ≤ L.length

end Redundancy.WalkSeparation
