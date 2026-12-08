import Redundancy.OtherSystems.BCClosure

/-!
# Double counting through centres

The clauses through a centre and a double count of incidences, used in block peeling. Used for
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Block peeling from vertex expansion

Let `E` be a set of `t` centres, `B` a blocked set, `C` the clauses through
the centres and `V` the variables they read.

* **Tokens** (`three_le_tokens`). A non-robust centre `x ∉ B` carries at least three tokens on
  its clauses: a clause through `x` and another centre gives one token, a clause with no other
  centre gives one token per non-private other variable. A private centre needs a bad clause of
  each sign or four clauses of one sign with a non-private variable (`≥ 4` tokens). A shared
  centre has a clause with another centre (one token) plus a bad clause (`2`) or four clauses
  of one sign with a non-private variable (`≥ 4`). This uses three variables per clause and
  four occurrences per literal.
* **The cycle count** (`tokens_le_excess`). Double counting the incidences of `C`: the tokens
  not coming from `B` are at most `4|C| − 2V + 2t`. Non-private, non-centre variables of a clause
  with a single centre occur in two clauses of `C`, and a clause with `a ≥ 2` centres carries
  `a ≤ 2a − 2` tokens. Blocked variables give at most `3D|B|` tokens.
* **Peeling** (`peel_of_expansion`). With `|C| ≤ Dt` and `(2d − 1)|C| ≤ dV`:
  `d t ≤ 2D t + d(3D + 3)|B|`. So for `d > 2D` a set of non-robust blocks has
  `|E| ≤ d(3D+3)|B|`, and with `B = ∅` there is none: **every nonempty set of at most `R/D`
  blocks contains a block that can be satisfied last.**

**Why the two-sign criterion.** The naive criterion "every clause through `x` has a private
variable" fails on loose hypergraph cycles `Q_i = {x_i, a_i, a_{i+1}}` (excess `1` in total, so
not excluded by any expansion): every centre has a clause with no private variable. A private
centre needs a bad clause of *each* sign, which costs excess about `1/2` per centre; the cheapest
stuck configuration found by hand (centre pairs sharing a clause, bad clauses in loose cycles)
has `V = 5|C|/3` exactly, so `5/3` expansion is not enough and some `d > 3` is needed. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Tokens -/

/-- The clauses through `x`. -/
noncomputable def clThrough (F : Finset (Pattern n)) (x : Fin n) : Finset (Pattern n) := by
  classical exact F.filter fun Q => x ∈ Q.support

theorem mem_nbhd_iff {F : Finset (Pattern n)} {y u : Fin n} :
    u ∈ nbhd F y ↔ u = y ∨ ∃ R ∈ F, y ∈ R.support ∧ u ∈ R.support := by
  classical
  unfold nbhd
  simp only [mem_insert, mem_biUnion, mem_filter]
  constructor
  · rintro (h | ⟨R, ⟨hR, hy⟩, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨R, hR, hy, hu⟩
  · rintro (h | ⟨R, hR, hy, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨R, ⟨hR, hy⟩, hu⟩

theorem mem_clThrough {F : Finset (Pattern n)} {x : Fin n} {Q : Pattern n} :
    Q ∈ clThrough F x ↔ Q ∈ F ∧ x ∈ Q.support := by
  classical
  unfold clThrough
  simp

/-! ### Double counting -/

/-- The clauses through some centre. -/
noncomputable def cenCl (F : Finset (Pattern n)) (E : Finset (Fin n)) : Finset (Pattern n) := by
  classical exact F.filter fun Q => ∃ x ∈ E, x ∈ Q.support

/-- The degree of `u` in a set of clauses. -/
noncomputable def degIn (C : Finset (Pattern n)) (u : Fin n) : ℕ := by
  classical exact (C.filter fun Q => u ∈ Q.support).card

theorem mem_cenCl {F : Finset (Pattern n)} {E : Finset (Fin n)} {Q : Pattern n} :
    Q ∈ cenCl F E ↔ Q ∈ F ∧ ∃ x ∈ E, x ∈ Q.support := by
  classical
  unfold cenCl
  simp

open Classical in
/-- **Double counting** the incidences of `C` filtered by `p`. -/
theorem sum_card_filter_support (C : Finset (Pattern n)) (p : Fin n → Prop) [DecidablePred p] :
    ∑ Q ∈ C, (Q.support.filter p).card = ∑ u, if p u then degIn C u else 0 := by
  have h1 : ∀ Q : Pattern n, (Q.support.filter p).card =
      ∑ u, if u ∈ Q.support ∧ p u then 1 else 0 := by
    intro Q
    rw [sum_boole]
    congr 1
    ext u
    simp
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_boole]
  unfold degIn
  split_ifs with hp
  · simp [hp]
  · simp [hp]

/-! ### Peeling -/

end Cnf

end Redundancy
