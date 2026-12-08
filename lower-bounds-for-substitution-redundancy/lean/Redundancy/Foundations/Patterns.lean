import Redundancy.Foundations.Cube

/-!
# Faces of the cube

A `Pattern n` is a face of the cube `{0,1}ⁿ`: a consistent set of fixed coordinates. A clause is
represented by the face of the assignments falsifying it. Width, covering, freeing and fixing a
coordinate.
-/

namespace Redundancy

/-! ## Patterns: width and the polynomial/exponential boundary -/

/-- A partial pattern: a consistent finite set of fixed coordinate/bit pairs. -/
structure Pattern (n : Nat) where
  fixed : Finset (Fin n × Bool)
  consistent : ∀ i : Fin n, ¬ (((i, true) ∈ fixed) ∧ ((i, false) ∈ fixed))
  deriving DecidableEq

/-- The width of a pattern is the number of fixed coordinate/bit pairs. -/
def Pattern.width {n : Nat} (P : Pattern n) : Nat := P.fixed.card

/-- A vertex is covered by a pattern when it agrees on every fixed pair. -/
def Pattern.Covers {n : Nat} (P : Pattern n) (v : Vertex n) : Prop :=
  ∀ ib ∈ P.fixed, v ib.1 = ib.2

instance {n : Nat} (P : Pattern n) (v : Vertex n) : Decidable (P.Covers v) := by
  unfold Pattern.Covers
  infer_instance

/-- A coordinate is free in a pattern when neither Boolean value is fixed there. -/
def Pattern.Free {n : Nat} (P : Pattern n) (i : Fin n) : Prop :=
  (i, true) ∉ P.fixed ∧ (i, false) ∉ P.fixed

instance {n : Nat} (P : Pattern n) (i : Fin n) : Decidable (P.Free i) := by
  unfold Pattern.Free
  infer_instance

/-- Assigning a free coordinate intersects a face with one Boolean half. -/
def Pattern.assign {n : Nat} (P : Pattern n) (i : Fin n) (b : Bool)
    (hfree : P.Free i) : Pattern n where
  fixed := insert (i, b) P.fixed
  consistent := by
    intro j hbad
    rcases hbad with ⟨ht, hf⟩
    rw [Finset.mem_insert] at ht hf
    rcases ht with htnew | htold
    · rcases hf with hfnew | hfold
      · cases b <;> simp at htnew hfnew
      · rcases Prod.ext_iff.mp htnew with ⟨hji, hb⟩
        change j = i at hji
        change true = b at hb
        subst j
        subst b
        exact hfree.2 hfold
    · rcases hf with hfnew | hfold
      · rcases Prod.ext_iff.mp hfnew with ⟨hji, hb⟩
        change j = i at hji
        change false = b at hb
        subst j
        subst b
        exact hfree.1 htold
      · exact P.consistent j ⟨htold, hfold⟩

/-- Semantic meaning of assigning a free coordinate: cover the old pattern and have
the assigned bit. -/
theorem Pattern.assign_covers_iff {n : Nat} (P : Pattern n) (i : Fin n) (b : Bool)
    (hfree : P.Free i) (v : Vertex n) :
    (P.assign i b hfree).Covers v ↔ P.Covers v ∧ v i = b := by
  constructor
  · intro hcov
    constructor
    · intro ib hib
      exact hcov ib (by simp [Pattern.assign, hib])
    · exact hcov (i, b) (by simp [Pattern.assign])
  · rintro ⟨hP, hvb⟩ ib hib
    change ib ∈ insert (i, b) P.fixed at hib
    rw [Finset.mem_insert] at hib
    rcases hib with hibnew | hibold
    · subst ib
      exact hvb
    · exact hP ib hibold

/-- The coordinate support of a pattern. -/
def Pattern.support {n : Nat} (P : Pattern n) : Finset (Fin n) :=
  P.fixed.image Prod.fst

theorem Pattern.mem_support_iff {n : Nat} (P : Pattern n) (i : Fin n) :
    i ∈ P.support ↔ ∃ b : Bool, (i, b) ∈ P.fixed := by
  unfold Pattern.support
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨ib, hib, hfst⟩
    rcases ib with ⟨j, b⟩
    change j = i at hfst
    subst j
    exact ⟨b, hib⟩
  · rintro ⟨b, hib⟩
    exact Finset.mem_image.mpr ⟨(i, b), hib, rfl⟩

theorem Pattern.support_card_le_width {n : Nat} (P : Pattern n) :
    P.support.card ≤ P.width := by
  unfold Pattern.support Pattern.width
  exact Finset.card_image_le

/-- The empty pattern covers the whole cube. -/
def Pattern.empty (n : Nat) : Pattern n where
  fixed := ∅
  consistent := by simp

/-- The slice pattern determined by fixing every coordinate in `U` according to assignment `a`.
This is the normal-form slab object behind backdoors and coordinate branching. -/
def Pattern.slice {n : Nat} (U : Finset (Fin n)) (a : Fin n → Bool) : Pattern n where
  fixed := U.image fun i => (i, a i)
  consistent := by
    intro i hbad
    rcases hbad with ⟨ht, hf⟩
    obtain ⟨x, hxU, hx⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hyU, hy⟩ := Finset.mem_image.mp hf
    have hxi : x = i := by
      exact congrArg Prod.fst hx
    have hyi : y = i := by
      exact congrArg Prod.fst hy
    subst x
    subst y
    have htrue : a i = true := by
      exact congrArg Prod.snd hx
    have hfalse : a i = false := by
      exact congrArg Prod.snd hy
    rw [htrue] at hfalse
    simp at hfalse

@[simp] theorem Pattern.mem_slice_fixed {n : Nat} (U : Finset (Fin n))
    (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    (i, b) ∈ (Pattern.slice U a).fixed ↔ i ∈ U ∧ a i = b := by
  constructor
  · intro h
    obtain ⟨j, hjU, hj⟩ := Finset.mem_image.mp h
    have hji : j = i := congrArg Prod.fst hj
    subst j
    exact ⟨hjU, congrArg Prod.snd hj⟩
  · rintro ⟨hiU, hai⟩
    exact Finset.mem_image.mpr ⟨i, hiU, by simp [hai]⟩

/-- Slice coverage is exactly agreement with the chosen partial assignment on `U`. -/
theorem Pattern.slice_covers_iff {n : Nat} (U : Finset (Fin n)) (a : Fin n → Bool)
    (v : Vertex n) :
    (Pattern.slice U a).Covers v ↔ ∀ i : Fin n, i ∈ U → v i = a i := by
  constructor
  · intro hcov i hiU
    exact hcov (i, a i) ((Pattern.mem_slice_fixed U a i (a i)).mpr ⟨hiU, rfl⟩)
  · intro hagree ib hib
    rcases ib with ⟨i, b⟩
    rw [Pattern.mem_slice_fixed] at hib
    exact (hagree i hib.1).trans hib.2

/-- The width of a coordinate slice is exactly the number of fixed coordinates. -/
@[simp] theorem Pattern.slice_width {n : Nat} (U : Finset (Fin n)) (a : Fin n → Bool) :
    (Pattern.slice U a).width = U.card := by
  unfold Pattern.width Pattern.slice
  exact Finset.card_image_of_injective _ (by
    intro i j hij
    exact congrArg Prod.fst hij)

/-- The coordinate support of a slice is exactly its coordinate set. -/
@[simp] theorem Pattern.slice_support {n : Nat} (U : Finset (Fin n)) (a : Fin n → Bool) :
    (Pattern.slice U a).support = U := by
  ext i
  rw [Pattern.mem_support_iff]
  constructor
  · rintro ⟨b, hb⟩
    rw [Pattern.mem_slice_fixed] at hb
    exact hb.1
  · intro hi
    exact ⟨a i, (Pattern.mem_slice_fixed U a i (a i)).mpr ⟨hi, rfl⟩⟩

@[simp] theorem Pattern.empty_covers {n : Nat} (v : Vertex n) :
    (Pattern.empty n).Covers v := by
  intro ib hib
  simp [Pattern.empty] at hib

/-- Syntactic pattern order: fewer fixed pairs means a larger subcube. -/
def Pattern.Le {n : Nat} (P Q : Pattern n) : Prop :=
  P.fixed ⊆ Q.fixed

/-- Assigning a coordinate refines the parent face. -/
theorem Pattern.le_assign {n : Nat} (P : Pattern n) (i : Fin n) (b : Bool)
    (hfree : P.Free i) :
    P.Le (P.assign i b hfree) := by
  intro ib hib
  exact Finset.mem_insert_of_mem hib

/-- Two patterns are compatible when they never force opposite bits on the same coordinate. -/
def Pattern.Compatible {n : Nat} (P Q : Pattern n) : Prop :=
  ∀ i : Fin n, ¬ (((i, true) ∈ P.fixed ∧ (i, false) ∈ Q.fixed) ∨
                 ((i, false) ∈ P.fixed ∧ (i, true) ∈ Q.fixed))

/-- If `P` fixes a subset of `Q`'s coordinates/bits, then every vertex covered by `Q`
is covered by `P`. This is geometric subsumption. -/
theorem pattern_covers_of_subset {n : Nat} {P Q : Pattern n} (h : P.fixed ⊆ Q.fixed) :
    ∀ v, Q.Covers v → P.Covers v := by
  intro v hQ ib hib
  exact hQ ib (h hib)

/-- Pattern subsumption expressed with `Pattern.Le`. -/
theorem Pattern.covers_of_le {n : Nat} {P Q : Pattern n} (h : P.Le Q) :
    ∀ v, Q.Covers v → P.Covers v :=
  pattern_covers_of_subset h

/-! ### Information-theoretic face scores -/

/-- The finite set of vertices in a face/pattern. This is the remaining search mass if
we ignore blockers and look only at the geometric face. -/
def Pattern.vertices {n : Nat} (P : Pattern n) : Finset (Vertex n) :=
  (allVertices n).filter fun v => P.Covers v

@[simp] theorem Pattern.mem_vertices {n : Nat} (P : Pattern n) (v : Vertex n) :
    v ∈ P.vertices ↔ P.Covers v := by
  simp [Pattern.vertices]

/-! #### Blocker-aware candidate-solution mass -/

/-- If a vertex covers both patterns, then the patterns are compatible. -/
theorem Pattern.compatible_of_common_vertex {n : Nat} {P Q : Pattern n} {v : Vertex n}
    (hP : P.Covers v) (hQ : Q.Covers v) :
    P.Compatible Q := by
  intro i hbad
  rcases hbad with htf | hft
  · have ht : v i = true := hP (i, true) htf.1
    have hf : v i = false := hQ (i, false) htf.2
    rw [ht] at hf
    contradiction
  · have hf : v i = false := hP (i, false) hft.1
    have ht : v i = true := hQ (i, true) hft.2
    rw [ht] at hf
    contradiction

/-- The syntactic intersection of two compatible patterns: fix every bit fixed by either. -/
def Pattern.unionOfCompatible {n : Nat} (P Q : Pattern n) (hcompat : P.Compatible Q) :
    Pattern n where
  fixed := P.fixed ∪ Q.fixed
  consistent := by
    intro i hbad
    rcases hbad with ⟨htrue, hfalse⟩
    rw [Finset.mem_union] at htrue hfalse
    rcases htrue with htP | htQ
    · rcases hfalse with hfP | hfQ
      · exact P.consistent i ⟨htP, hfP⟩
      · exact hcompat i (Or.inl ⟨htP, hfQ⟩)
    · rcases hfalse with hfP | hfQ
      · exact hcompat i (Or.inr ⟨hfP, htQ⟩)
      · exact Q.consistent i ⟨htQ, hfQ⟩

/-- Compatible pattern intersection is represented by unioning their fixed assignments. -/
theorem Pattern.covers_unionOfCompatible_iff {n : Nat} (P Q : Pattern n)
    (hcompat : P.Compatible Q) (v : Vertex n) :
    (P.unionOfCompatible Q hcompat).Covers v ↔ P.Covers v ∧ Q.Covers v := by
  constructor
  · intro hcov
    constructor
    · intro ib hib
      exact hcov ib (by simp [Pattern.unionOfCompatible, hib])
    · intro ib hib
      exact hcov ib (by simp [Pattern.unionOfCompatible, hib])
  · rintro ⟨hP, hQ⟩ ib hib
    change ib ∈ P.fixed ∪ Q.fixed at hib
    rw [Finset.mem_union] at hib
    rcases hib with hPi | hQi
    · exact hP ib hPi
    · exact hQ ib hQi

/-! ### Solver-accounting semantics: bad regions -/

/-! ### .1 Classical SAT rules as hypercube rules -/

/-! #### Coordinate information exposure scores -/

/-! ### .2 Abstract solver calculus and strategy classification -/

/-! ### .2a Information-walk rule accounting -/

/-! ### .2 Information-optimal strategy contracts -/

/-! ### .3 Cost-aware information-optimal strategy contracts -/

/-! ### Full covers and minimal UNSAT cores -/

/-- A finite family of patterns fully covers the hypercube. -/
def FullCover {n : Nat} (Ps : Finset (Pattern n)) : Prop :=
  ∀ v : Vertex n, ∃ P ∈ Ps, P.Covers v

/-! ### Local satisfiability radius and supports -/

/-! ### Pattern operations and derivation chains -/

end Redundancy

open Computability Turing

universe u

namespace Redundancy

section RelationalSieve

variable {n : ℕ}

/-! ### Fusion and subsumption do not change the holes -/

/-- **The holes of a family of blankets.** The corners of the cube that no blanket of the
family covers. (Technically: the uncovered set of a finite family of patterns, i.e. of
subcubes of any width.) -/
def patternHoles (Ps : Finset (Pattern n)) : Finset (Vertex n) :=
  Finset.univ.filter fun v => ∀ P ∈ Ps, ¬ P.Covers v

@[simp] theorem mem_patternHoles {Ps : Finset (Pattern n)} {v : Vertex n} :
    v ∈ patternHoles Ps ↔ ∀ P ∈ Ps, ¬ P.Covers v := by
  simp [patternHoles]

/-- Two patterns with the same fixed bits are the same pattern. -/
theorem Pattern.eq_of_fixed_eq {P Q : Pattern n} (h : P.fixed = Q.fixed) : P = Q := by
  cases P
  cases Q
  simp_all

/-- A 3-SAT blanket (a `Blocker`: three fixed coordinates) as a pattern of width three. -/
def Blocker.toPattern (B : Blocker n) : Pattern n where
  fixed := {(B.i, B.bi), (B.j, B.bj), (B.k, B.bk)}
  consistent := by
    intro x h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    have hij := B.hij
    have hik := B.hik
    have hjk := B.hjk
    rcases h with ⟨(⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩), (⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩)⟩ <;>
      simp_all

@[simp] theorem Blocker.toPattern_covers_iff (B : Blocker n) (v : Vertex n) :
    B.toPattern.Covers v ↔ B.Covers v := by
  simp [Pattern.Covers, Blocker.toPattern, Blocker.Covers]

/-! ### Tree-overlap density: Hunter's bound -/

/-! ### A coordinate swap that keeps the family: count only half -/

/-! ### The handoff exit -/

end RelationalSieve

end Redundancy
