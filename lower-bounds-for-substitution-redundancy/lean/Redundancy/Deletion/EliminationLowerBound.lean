import Redundancy.Foundations.ExtensionDepth

/-!
# Releasing variables by elimination

Davis–Putnam elimination inside a derivation with deletion, on an independent set of low-degree
variables, releases linearly many variables of any sparse unsatisfiable formula. Used for Theorems 3
and 4.
-/

/-! ## Every sparse family has linearly many cheaply freeable variables

The plan for a deletion lower bound asked for "a family where few variables can
ever be freed". A variable `x` is freed when no face of the current family reads it. Erasing
faces of the *base* frees only variables outside an unsatisfiable core, but a derivation can
first write the resolvents on `x` and then erase every face reading `x` (Davis–Putnam): the
family stays unsatisfiable, and `x` is free. So freeability is dynamic, and it is cheap.

* `resolvents G x`: the resolvents on `x` of the faces of `G` (a face fixing `x = 0` against a
  face fixing `x = 1`, when they agree elsewhere). Each is a sieve step of `G`
  (`resolvent_sieve`), none reads `x`, and each is at most `w₀ + w₁ − 2` wide.
* `DelChecked.eliminate`: in any deletion system (any witness class: only sieve and erase steps
  are used) this costs `|resolvents| + |readers of x| ≤ d² + d` steps, `d` the number of faces
  reading `x`.

**What this rules out.** Option (a) of the plan ("few variables can ever be freed") is
impossible for every family with `O(n)` faces of bounded width, in particular random 3-CNF at
every constant density and the majority-NW systems: a DRAT⁻ lower bound on such a family must hold
against extended resolution with `Ω(n)` simultaneously available, reusable extension variables
(on a formula of width `≤ 4` derived from the original). Static measures ("every unsatisfiable
sub-formula covers all but `h` variables") do not bound this: Davis–Putnam does not pass to a
sub-formula. -/

namespace Redundancy

namespace DeletionLowerBound

open Finset HelperDepth

variable {n : ℕ}

/-! ### Resolvents on one variable -/

/-- The faces of `G` reading `x`. -/
def readBy (G : Finset (Pattern n)) (x : Fin n) : Finset (Pattern n) :=
  G.filter fun P => x ∈ P.support

open Classical in
/-- **The resolvents on `x`.** For a face `P₀` fixing `x = 0` and a face `P₁` fixing `x = 1`
whose other settings agree, the face of both without `x`. -/
noncomputable def resolvents (G : Finset (Pattern n)) (x : Fin n) : Finset (Pattern n) :=
  (((G.filter fun P => (x, false) ∈ P.fixed) ×ˢ (G.filter fun P => (x, true) ∈ P.fixed)).filter
    fun pq => Meets (eraseOn {x} pq.1) (eraseOn {x} pq.2)).image
    fun pq => meetFace (eraseOn {x} pq.1) (eraseOn {x} pq.2)

theorem mem_resolvents {G : Finset (Pattern n)} {x : Fin n} {R : Pattern n} :
    R ∈ resolvents G x → ∃ P0 ∈ G, (x, false) ∈ P0.fixed ∧ ∃ P1 ∈ G, (x, true) ∈ P1.fixed ∧
      Meets (eraseOn {x} P0) (eraseOn {x} P1) ∧
      R = meetFace (eraseOn {x} P0) (eraseOn {x} P1) := by
  intro hR
  classical
  unfold resolvents at hR
  obtain ⟨⟨P0, P1⟩, hpq, rfl⟩ := mem_image.mp hR
  obtain ⟨hpq, hm⟩ := mem_filter.mp hpq
  obtain ⟨h0, h1⟩ := mem_product.mp hpq
  obtain ⟨h0, h0x⟩ := mem_filter.mp h0
  obtain ⟨h1, h1x⟩ := mem_filter.mp h1
  exact ⟨P0, h0, h0x, P1, h1, h1x, hm, rfl⟩

theorem resolvent_mem {G : Finset (Pattern n)} {x : Fin n} {P0 P1 : Pattern n} (h0 : P0 ∈ G)
    (h0x : (x, false) ∈ P0.fixed) (h1 : P1 ∈ G) (h1x : (x, true) ∈ P1.fixed)
    (hm : Meets (eraseOn {x} P0) (eraseOn {x} P1)) :
    meetFace (eraseOn {x} P0) (eraseOn {x} P1) ∈ resolvents G x := by
  classical
  unfold resolvents
  exact mem_image.mpr ⟨(P0, P1), mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h0, h0x⟩, mem_filter.mpr ⟨h1, h1x⟩⟩, hm⟩, rfl⟩

theorem mem_eraseOn_single {x : Fin n} {P : Pattern n} {ib : Fin n × Bool} :
    ib ∈ (eraseOn {x} P).fixed ↔ ib ∈ P.fixed ∧ ib.1 ≠ x := by
  rw [mem_eraseOn_fixed, Finset.mem_singleton]

/-- A face fixing `(x, b)` and a corner it covers off `x` with `v x = b`: covered. -/
theorem covers_of_eraseOn {x : Fin n} {P : Pattern n} {b : Bool} (hx : (x, b) ∈ P.fixed)
    {v : Vertex n} (hv : (eraseOn {x} P).Covers v) (hvx : v x = b) : P.Covers v := by
  intro ib hib
  by_cases he : ib.1 = x
  · obtain ⟨i, c⟩ := ib
    simp only at he
    subst he
    have hc : c = b := by
      by_contra hcb
      cases b <;> cases c <;> simp at hcb
      · exact P.consistent i ⟨hib, hx⟩
      · exact P.consistent i ⟨hx, hib⟩
    rw [hc]
    exact hvx
  · exact hv ib (mem_eraseOn_single.mpr ⟨hib, he⟩)

/-- **A resolvent is a sieve step.** -/
theorem resolvent_sieve {G : Finset (Pattern n)} {x : Fin n} {R : Pattern n}
    (hR : R ∈ resolvents G x) : FamilySieveStep G R := by
  obtain ⟨P0, h0, h0x, P1, h1, h1x, hm, rfl⟩ := mem_resolvents hR
  refine Or.inr ⟨x, P0, h0, P1, h1, fun v hv => ?_, fun v hv => ?_⟩
  · exact covers_of_eraseOn h0x ((covers_meetFace hm v).mp hv.1).1 hv.2
  · exact covers_of_eraseOn h1x ((covers_meetFace hm v).mp hv.1).2 hv.2

theorem resolvent_support {G : Finset (Pattern n)} {x : Fin n} {R : Pattern n}
    (hR : R ∈ resolvents G x) {i : Fin n} (hi : i ∈ R.support) :
    i ≠ x ∧ ∃ P0 ∈ G, (x, false) ∈ P0.fixed ∧ ∃ P1 ∈ G, (x, true) ∈ P1.fixed ∧
      (i ∈ P0.support ∨ i ∈ P1.support) := by
  obtain ⟨P0, h0, h0x, P1, h1, h1x, hm, rfl⟩ := mem_resolvents hR
  obtain ⟨b, hb⟩ := ((meetFace _ _).mem_support_iff i).mp hi
  rw [meetFace_fixed hm, Finset.mem_union] at hb
  rcases hb with hb | hb
  · obtain ⟨hb, hne⟩ := mem_eraseOn_single.mp hb
    exact ⟨hne, P0, h0, h0x, P1, h1, h1x, Or.inl ((P0.mem_support_iff i).mpr ⟨b, hb⟩)⟩
  · obtain ⟨hb, hne⟩ := mem_eraseOn_single.mp hb
    exact ⟨hne, P0, h0, h0x, P1, h1, h1x, Or.inr ((P1.mem_support_iff i).mpr ⟨b, hb⟩)⟩

theorem card_resolvents_le (G : Finset (Pattern n)) (x : Fin n) :
    (resolvents G x).card ≤ (readBy G x).card * (readBy G x).card := by
  classical
  unfold resolvents
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product]
  have h0 : (G.filter fun P => (x, false) ∈ P.fixed) ⊆ readBy G x := fun P hP => by
    obtain ⟨hP, hx⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨hP, (P.mem_support_iff x).mpr ⟨_, hx⟩⟩
  have h1 : (G.filter fun P => (x, true) ∈ P.fixed) ⊆ readBy G x := fun P hP => by
    obtain ⟨hP, hx⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨hP, (P.mem_support_iff x).mpr ⟨_, hx⟩⟩
  exact Nat.mul_le_mul (Finset.card_le_card h0) (Finset.card_le_card h1)

/-- The family after eliminating `x`. -/
noncomputable def elimFamily (G : Finset (Pattern n)) (x : Fin n) : Finset (Pattern n) :=
  G.filter (fun P => x ∉ P.support) ∪ resolvents G x

/-! ### Independent sets of variables -/

end DeletionLowerBound

end Redundancy
