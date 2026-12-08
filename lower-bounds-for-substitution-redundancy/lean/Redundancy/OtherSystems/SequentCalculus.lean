import Redundancy.Foundations.Patterns

/-!
# A syntactic sequent calculus on faces

A Tait-style sequent calculus whose lines are formulas over the variables, used to refute parity
systems. Serves Proposition 11(a).
-/

namespace Redundancy

namespace SynFrege

/-! ### Formulas -/

/-- **Formulas** in negation normal form with unbounded fan-in. -/
inductive Fm (N : ℕ) : Type where
  | lit : Fin N → Bool → Fm N
  | and : List (Fm N) → Fm N
  | or : List (Fm N) → Fm N

variable {N : ℕ}

/-- **Negation**: the De Morgan dual. -/
def Fm.neg : Fm N → Fm N
  | .lit i b => .lit i (!b)
  | .and As => .or (As.map Fm.neg)
  | .or As => .and (As.map Fm.neg)

/-- **Size**: the number of literal occurrences and gates. -/
def Fm.size : Fm N → ℕ
  | .lit _ _ => 1
  | .and As => (As.map Fm.size).sum + 1
  | .or As => (As.map Fm.size).sum + 1

theorem Fm.size_neg : ∀ A : Fm N, A.neg.size = A.size
  | .lit i b => by simp [Fm.neg, Fm.size]
  | .and As => by
    simp only [Fm.neg, Fm.size, List.map_map]
    rw [List.map_congr_left fun A _ => show (Fm.size ∘ Fm.neg) A = Fm.size A from
      Fm.size_neg A]
  | .or As => by
    simp only [Fm.neg, Fm.size, List.map_map]
    rw [List.map_congr_left fun A _ => show (Fm.size ∘ Fm.neg) A = Fm.size A from
      Fm.size_neg A]

/-! ### Lines -/

/-- A **line** (cedent): a list of formulas, read as their disjunction. -/
abbrev Line (N : ℕ) := List (Fm N)

/-- The size of a line: the size of its disjunction. -/
def lineSize (Γ : Line N) : ℕ := (Fm.or Γ).size

/-- **The size of a proof**: the total number of symbols. -/
def proofSize (L : List (Line N)) : ℕ := (L.map lineSize).sum

/-! ### The proof system -/

/-! ### Every syntactic step is a semantic step -/

/-! ### Soundness -/

end SynFrege

end Redundancy
