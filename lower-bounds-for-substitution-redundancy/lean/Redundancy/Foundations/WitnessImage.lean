import Redundancy.Systems.SubstitutionRedundancy

/-!
# The image of a witness for the first line

What the image of the witness of a first line must contain on an unsatisfiable parity system. Used
for Theorem 1.
-/

namespace Redundancy

namespace NearAutomorphism

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Odd dependencies -/

/-- **An odd dependency.** Every variable is read by an even number of constraints of `D` (the rows
of `D` add up to zero over `𝔽₂`), and an odd number of constraints of `D` forbid the even parity
(their forbidden parities add up to `|D| + 1`, so the sum of the equations of `D` reads `0 = 1`). -/
def OddDependency (T : ParityBoard n ι) (D : Finset ι) : Prop :=
  (∀ p : Fin n, Even (D.filter fun w => p ∈ vars T w).card) ∧
    Odd (D.filter fun w => T.charge w = false).card

omit [Fintype ι] in
theorem odd_filter_symmDiff_iff (D A B : Finset ι) (hB : Even (D.filter fun w => w ∈ B).card) :
    Odd (D.filter fun w => w ∈ symmDiff A B).card ↔ Odd (D.filter fun w => w ∈ A).card := by
  have h1 : (D.filter fun w => w ∈ symmDiff A B) =
      (D.filter fun w => w ∈ A ∧ w ∉ B) ∪ (D.filter fun w => w ∈ B ∧ w ∉ A) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_symmDiff]; tauto
  have h2 : Disjoint (D.filter fun w => w ∈ A ∧ w ∉ B) (D.filter fun w => w ∈ B ∧ w ∉ A) := by
    rw [Finset.disjoint_filter]; tauto
  have hA := Finset.card_filter_add_card_filter_not (s := D.filter fun w => w ∈ A)
    (fun w => w ∈ B)
  have hB' := Finset.card_filter_add_card_filter_not (s := D.filter fun w => w ∈ B)
    (fun w => w ∈ A)
  simp only [Finset.filter_filter] at hA hB'
  have e1 : (D.filter fun w => w ∈ B ∧ w ∈ A) = D.filter fun w => w ∈ A ∧ w ∈ B := by
    ext w; simp only [Finset.mem_filter]; tauto
  rw [e1] at hB'
  rw [h1, Finset.card_union_of_disjoint h2, Nat.odd_iff, Nat.odd_iff]
  rw [Nat.even_iff] at hB
  omega

/-- Flipping a variable toggles exactly the constraints reading it. -/
theorem odd_violated_flip {T : ParityBoard n ι} {D : Finset ι}
    (hD : ∀ p : Fin n, Even (D.filter fun w => p ∈ vars T w).card) (v : Vertex n) (p : Fin n) :
    Odd (D.filter fun w => w ∈ T.violated (flipVertex v p)).card ↔
      Odd (D.filter fun w => w ∈ T.violated v).card := by
  classical
  rw [T.violated_flip]
  refine odd_filter_symmDiff_iff D _ _ ?_
  have : (D.filter fun w => w ∈ T.readers p) = D.filter fun w => p ∈ vars T w := by
    ext w; simp [T.mem_readers, mem_vars]
  rw [this]
  exact hD p

/-- **Every corner violates an odd number of constraints of an odd dependency.** -/
theorem OddDependency.odd_violated {T : ParityBoard n ι} {D : Finset ι} (hD : OddDependency T D)
    (v : Vertex n) : Odd (D.filter fun w => w ∈ T.violated v).card := by
  have base : Odd (D.filter fun w => w ∈ T.violated fun _ => false).card := by
    have : (D.filter fun w => w ∈ T.violated fun _ => false) =
        D.filter fun w => T.charge w = false := by
      ext w
      simp only [Finset.mem_filter, mem_violated, Bool.xor_false]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, h'.symm⟩
      · rintro ⟨h, h'⟩; exact ⟨h, h'.symm⟩
    rw [this]
    exact hD.2
  have key : ∀ S : Finset (Fin n),
      Odd (D.filter fun w => w ∈ T.violated fun p => decide (p ∈ S)).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using base
    | insert a S ha ih =>
      have : (fun p => decide (p ∈ insert a S)) = flipVertex (fun p => decide (p ∈ S)) a := by
        funext p
        by_cases hpa : p = a
        · subst hpa; simp [ha]
        · simp [flipVertex, hpa]
      rw [this, odd_violated_flip hD.1]
      exact ih
  have hv : v = fun p => decide (p ∈ Finset.univ.filter fun q => v q = true) := by
    funext p; simp
  rw [hv]
  exact key _

/-- An odd dependency makes the system unsatisfiable: its blankets cover the cube. -/
theorem OddDependency.fullCover {T : ParityBoard n ι} {D : Finset ι} (hD : OddDependency T D) :
    FullCoverBlockers T.blockers := by
  intro v
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (OddDependency.odd_violated hD v).pos
  obtain ⟨B, hB, hBv⟩ := (T.mem_violated_iff v w).mp (Finset.mem_filter.mp hw).2
  exact ⟨B, Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hB⟩, hBv⟩

/-! ### The dependency sum -/

/-! ### Boundary expansion -/

/-! ### Large images -/

/-! ### Collapse-only witnesses -/

end NearAutomorphism

end Redundancy
