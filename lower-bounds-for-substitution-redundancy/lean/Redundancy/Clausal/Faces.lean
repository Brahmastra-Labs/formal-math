import Redundancy.Foundations.Resolution
import Redundancy.Clausal.UnitPropagation

/-!
# Clauses and faces of the cube

A clause that is not a tautology is falsified exactly at the corners of one face of the cube
(`Pattern`); `clauseOf` and `patOf` translate between the two, and `pats Γ` is the set of faces of
the non-tautological clauses of `Γ`. The library's lower bounds are proved for sets of faces and
transported to clauses through these maps.
-/

namespace Redundancy.Clausal

variable {n : ℕ}

/-- `F` is satisfiable: one total assignment satisfies every clause. -/
def Satisfiable (F : CNF n) : Prop := ∃ v : Fin n → Bool, ∀ C ∈ F, Satisfies v C

theorem mem_negate {C : Clause n} {l : Lit n} : l ∈ negate C ↔ l.neg ∈ C := by
  constructor
  · intro h
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp h
    rwa [neg_neg]
  · intro h
    exact Finset.mem_image.mpr ⟨l.neg, h, neg_neg l⟩

theorem negate_negate (C : Clause n) : negate (negate C) = C := by
  ext l
  rw [mem_negate, mem_negate, neg_neg]

/-- The clause falsified exactly at the corners of the face `P`. -/
def clauseOf (P : Pattern n) : Clause n := negate P.fixed

theorem mem_clauseOf {P : Pattern n} {l : Lit n} : l ∈ clauseOf P ↔ l.neg ∈ P.fixed := mem_negate

theorem clauseOf_injective : Function.Injective (clauseOf (n := n)) := fun P Q h =>
  Pattern.eq_of_fixed_eq (by
    have h' := congrArg negate h
    simpa only [clauseOf, negate_negate] using h')

theorem not_tautology_clauseOf (P : Pattern n) : ¬ Taut (clauseOf P) := by
  rintro ⟨x, h1, h2⟩
  rw [mem_clauseOf] at h1 h2
  exact P.consistent x ⟨h2, h1⟩

/-- The face of the corners that falsify a clause which is not a tautology. -/
def patOf (C : Clause n) (h : ¬ Taut C) : Pattern n where
  fixed := negate C
  consistent x hx := h ⟨x, mem_negate.mp hx.2, mem_negate.mp hx.1⟩

theorem clauseOf_patOf (C : Clause n) (h : ¬ Taut C) : clauseOf (patOf C h) = C :=
  negate_negate C

/-- The faces of the clauses of `Γ` that are not tautologies. -/
noncomputable def pats (Γ : CNF n) : Finset (Pattern n) :=
  Γ.preimage clauseOf clauseOf_injective.injOn

theorem mem_pats {Γ : CNF n} {P : Pattern n} : P ∈ pats Γ ↔ clauseOf P ∈ Γ := Finset.mem_preimage

theorem clauseOf_empty : clauseOf (Pattern.empty n) = ∅ := by
  simp [clauseOf, negate, Pattern.empty]

end Redundancy.Clausal
