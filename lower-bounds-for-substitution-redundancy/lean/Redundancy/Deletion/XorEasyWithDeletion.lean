import Redundancy.Systems.DeletionChecked

/-!
# Parity constraints and deletion

Parity constraints of any width as families of faces, and the moves of a derivation with deletion on
them: adding two constraints, deleting down to a target, defining an unread variable. Used for
Theorem 6.
-/

/-! ## Parity constraints and the moves of a deletion derivation

A parity constraint `(S, c)` forbids the corners whose bits on the set `S`
of variables have parity `c`; its faces are `xorFaces S c` (the constraint of a parity system is
the case `|S| = 3`, `xorFaces_vars`). This section provides the moves used .

* `xpar`, `xpar_symmDiff`, `xpar_insert`: the parity of a corner on a set of variables.
* `RatWitness`: the witness assigns one variable `y` of the line the value opposite to the line
  (the witness of a RAT step; here every such step is a blocked face). It is an `SPRWitness`.

Nothing here is a lower bound. -/

namespace Redundancy

namespace DelEasy

open Finset NearAutomorphism DeletionLemmas

open scoped symmDiff

variable {n : ℕ}

/-! ### Parities -/

/-- The parity of the corner `w` on the variables of `S`. -/
def xpar (S : Finset (Fin n)) (w : Vertex n) : Bool :=
  decide (Odd (S.filter fun x => w x = true).card)

theorem xpar_congr {S : Finset (Fin n)} {w w' : Vertex n} (h : ∀ x ∈ S, w x = w' x) :
    xpar S w = xpar S w' := by
  have : (S.filter fun x => w x = true) = S.filter fun x => w' x = true :=
    Finset.filter_congr fun x hx => by rw [h x hx]
  unfold xpar
  rw [this]

@[simp] theorem xpar_empty (w : Vertex n) : xpar (∅ : Finset (Fin n)) w = false := by
  simp [xpar]

theorem xpar_insert {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) (w : Vertex n) :
    xpar (insert x S) w = (w x ^^ xpar S w) := by
  unfold xpar
  rw [Finset.filter_insert]
  cases hw : w x
  · simp
  · have hx' : x ∉ S.filter fun x => w x = true := fun h => hx (Finset.mem_filter.mp h).1
    simp [Finset.card_insert_of_notMem hx', Nat.odd_add_one, -Nat.not_odd_iff_even]

theorem card_symmDiff_add {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [show A ∆ B = (A \ B) ∪ (B \ A) from rfl]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  have h2 := Finset.card_sdiff_add_card_inter A B
  have h3 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h3
  omega

theorem xpar_symmDiff (S S' : Finset (Fin n)) (w : Vertex n) :
    xpar (S ∆ S') w = (xpar S w ^^ xpar S' w) := by
  have hf : ((S ∆ S').filter fun x => w x = true) =
      (S.filter fun x => w x = true) ∆ (S'.filter fun x => w x = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  have hc := card_symmDiff_add (S.filter fun x => w x = true) (S'.filter fun x => w x = true)
  unfold xpar
  rw [hf]
  by_cases ha : Odd (S.filter fun x => w x = true).card <;>
    by_cases hb : Odd (S'.filter fun x => w x = true).card <;>
    simp only [ha, hb, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not] <;>
    rw [Nat.odd_iff] at * <;> omega

/-! ### The faces of a parity constraint -/

theorem pattern_eq_of_fixed {P Q : Pattern n} (h : P.fixed = Q.fixed) : P = Q := by
  cases P; cases Q; simp_all

theorem slice_congr {U : Finset (Fin n)} {w w' : Vertex n} (h : ∀ x ∈ U, w x = w' x) :
    Pattern.slice U w = Pattern.slice U w' :=
  pattern_eq_of_fixed (Finset.image_congr fun x hx => by
    show (x, w x) = (x, w' x)
    rw [h x hx])

/-- At most `2^{|U|}` faces on a set `U` of variables. -/
theorem card_image_slice_le (U : Finset (Fin n)) (s : Finset (Vertex n)) :
    (s.image (Pattern.slice U)).card ≤ 2 ^ U.card := by
  have hsub : s.image (Pattern.slice U) ⊆
      U.powerset.image fun B => Pattern.slice U fun x => decide (x ∈ B) := by
    intro P hP
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hP
    refine Finset.mem_image.mpr ⟨U.filter fun x => w x = true,
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), slice_congr fun x hx => ?_⟩
    simp [hx]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
    rw [Finset.card_powerset]))

/-! ### Sieve steps and erasing -/

theorem familySieveStep_mono {G G' : Finset (Pattern n)} {A : Pattern n} (h : G ⊆ G')
    (hs : FamilySieveStep G A) : FamilySieveStep G' A := by
  rcases hs with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P, h hP, hle⟩
  · exact Or.inr ⟨i, P0, h hP0, P1, h hP1, h0, h1⟩

/-! ### The sum of two constraints -/

/-! ### Defining an unread variable -/

/-- **RAT witnesses**: the witness assigns one variable of the line the value opposite to the
line's. (In clause terms: it makes one literal of the clause true.) -/
def RatWitness (A : Pattern n) (σ : LitSubst n) : Prop :=
  ∃ (y : Fin n) (b : Bool), (y, !b) ∈ A.fixed ∧ σ = LitSubst.ofPattern (Pattern.lit y b)

theorem ofPattern_lit_self (y : Fin n) (b : Bool) :
    LitSubst.ofPattern (Pattern.lit y b) y = .inl b := by
  cases b <;> simp [LitSubst.ofPattern]

theorem ofPattern_lit_of_ne {y z : Fin n} (b : Bool) (h : z ≠ y) :
    LitSubst.ofPattern (Pattern.lit y b) z = .inr (z, false) := by
  simp [LitSubst.ofPattern, h]

/-! ### Parity systems -/

end DelEasy

end Redundancy
