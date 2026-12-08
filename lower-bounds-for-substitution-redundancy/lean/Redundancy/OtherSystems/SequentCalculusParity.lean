import Redundancy.OtherSystems.SequentCalculus
import Redundancy.Foundations.WitnessImage

/-!
# The sequent calculus refutes parity systems

The sequent calculus refutes parity systems in polynomial size. Serves Proposition 11(a).
-/

namespace Redundancy

namespace SynFrege

variable {N : ℕ}

/-! ### Relative derivations -/

variable {Ax : Pattern N → Prop} {H : List (Line N)}

theorem proofSize_append (L L' : List (Line N)) :
    proofSize (L ++ L') = proofSize L + proofSize L' := by
  simp [proofSize]

theorem proofSize_cons (Γ : Line N) (L : List (Line N)) :
    proofSize (Γ :: L) = lineSize Γ + proofSize L := by
  simp [proofSize]

/-! ### The rules, relative to hypotheses -/

/-! ### Two connectives at a time -/

theorem neg_and2 (A B : Fm N) : (Fm.and [A, B]).neg = Fm.or [A.neg, B.neg] := by
  simp [Fm.neg]

theorem neg_or2 (A B : Fm N) : (Fm.or [A, B]).neg = Fm.and [A.neg, B.neg] := by
  simp [Fm.neg]

/-! ### Parity formulas on a fixed tree -/

/-- The constant "`b = 0`": `⊤` for `b = false`, `⊥` for `b = true`. -/
def cst (b : Bool) : Fm N := if b then .or [] else .and []

/-- A leaf at position `q`: the literal `x_q = b` if `q` is a variable that is present, the
constant `b = 0` otherwise. -/
def leafF (s : Fin N → Bool) (q : ℕ) (b : Bool) : Fm N :=
  if hq : q < N then (if s ⟨q, hq⟩ then .lit ⟨q, hq⟩ b else cst b) else cst b

/-- **The parity formula** `pf s h lo b`: the parity of the present variables among the positions
`lo, …, lo + 2^h − 1` is `b`, written on the complete binary tree of height `h`. -/
def pf (s : Fin N → Bool) : ℕ → ℕ → Bool → Fm N
  | 0, q, b => leafF s q b
  | h + 1, lo, b => .or [.and [pf s h lo false, pf s h (lo + 2 ^ h) b],
      .and [pf s h lo true, pf s h (lo + 2 ^ h) (!b)]]

theorem size_cst (b : Bool) : (cst b : Fm N).size = 1 := by
  cases b <;> simp [cst, Fm.size]

theorem size_leafF (s : Fin N → Bool) (q : ℕ) (b : Bool) : (leafF s q b).size = 1 := by
  unfold leafF
  split_ifs <;> simp [Fm.size, size_cst]

/-- **The size of a parity formula**: `2 · 4^h − 1`, whatever `s`, `lo`, `b`. -/
theorem size_pf_add_one (s : Fin N → Bool) : ∀ h lo b, (pf s h lo b).size + 1 = 2 * 4 ^ h
  | 0, lo, b => by simp [pf, size_leafF]
  | h + 1, lo, b => by
    have h1 := size_pf_add_one s h lo false
    have h2 := size_pf_add_one s h (lo + 2 ^ h) b
    have h3 := size_pf_add_one s h lo true
    have h4 := size_pf_add_one s h (lo + 2 ^ h) (!b)
    simp only [pf, Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [pow_succ]
    omega

theorem size_pf (s : Fin N → Bool) (h lo : ℕ) (b : Bool) : (pf s h lo b).size = 2 * 4 ^ h - 1 := by
  have := size_pf_add_one s h lo b
  omega

/-- A parity formula only reads the presence of the variables in its range. -/
theorem pf_congr {s s' : Fin N → Bool} : ∀ h lo,
    (∀ q : Fin N, lo ≤ q.val → q.val < lo + 2 ^ h → s q = s' q) → ∀ b, pf s h lo b = pf s' h lo b
  | 0, lo, hs, b => by
    simp only [pf]
    unfold leafF
    by_cases hq : lo < N
    · rw [dif_pos hq, dif_pos hq, hs ⟨lo, hq⟩ le_rfl (by simp)]
    · rw [dif_neg hq, dif_neg hq]
  | h + 1, lo, hs, b => by
    have e : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
    have h1 : ∀ q : Fin N, lo ≤ q.val → q.val < lo + 2 ^ h → s q = s' q :=
      fun q a c => hs q a (by omega)
    have h2 : ∀ q : Fin N, lo + 2 ^ h ≤ q.val → q.val < lo + 2 ^ h + 2 ^ h → s q = s' q :=
      fun q a c => hs q (by omega) (by omega)
    simp only [pf, pf_congr h lo h1, pf_congr h (lo + 2 ^ h) h2]

/-- **Toggling one variable**: `fl s x` is `s` with the presence of `x` flipped. -/
def fl (s : Fin N → Bool) (x : Fin N) : Fin N → Bool := Function.update s x (!s x)

theorem fl_apply (s : Fin N → Bool) (x q : Fin N) : fl s x q = (s q ^^ decide (q = x)) := by
  unfold fl
  by_cases h : q = x
  · subst h; simp
  · simp [h]

/-! ### One variable -/

/-! ### No variable present -/

/-- No variable present. -/
def noSw : Fin N → Bool := fun _ => false

theorem leafF_noSw (q : ℕ) (b : Bool) : leafF (noSw : Fin N → Bool) q b = cst b := by
  simp [leafF, noSw]

/-! ### One equation -/

/-! ### Parity systems -/

section Board

open NearAutomorphism

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The four clauses of a constraint are axioms of the system. -/
theorem board_ax (T : ParityBoard n ι) (u : ι) (a₁ a₂ a₃ : Bool)
    (h : ((a₁ ^^ a₂) ^^ a₃) = T.charge u) : ∃ P : Pattern n, P ∈ NearAutomorphism.board T ∧
      ∀ p ∈ P.fixed, p = (T.i u, a₁) ∨ p = (T.j u, a₂) ∨ p = (T.k u, a₃) := by
  refine ⟨(⟨T.i u, T.j u, T.k u, T.hij u, T.hik u, T.hjk u, a₁, a₂, a₃⟩ : Blocker n).toPattern,
    NearAutomorphism.mem_board.mpr ⟨u, _, Blocker.mem_parityClass.mpr ⟨rfl, rfl, rfl, h⟩, rfl⟩,
    fun p hp => ?_⟩
  simpa [Blocker.toPattern] using hp

/-- The variables read an odd number of times by `D`. -/
def oddSt (T : ParityBoard n ι) (D : Finset ι) : Fin n → Bool :=
  fun q => decide (Odd (D.filter fun w => q ∈ vars T w).card)

/-- The parity of the number of constraints of `D` of charge `false`: the right-hand side of
the sum of the equations of `D`. -/
def oddCh (T : ParityBoard n ι) (D : Finset ι) : Bool :=
  decide (Odd (D.filter fun w => T.charge w = false).card)

omit [Fintype ι] in
theorem odd_insert (p : ι → Prop) [DecidablePred p] {u : ι} {D : Finset ι} (hu : u ∉ D) :
    decide (Odd ((insert u D).filter p).card) =
      (decide (Odd (D.filter p).card) ^^ decide (p u)) := by
  rw [Finset.filter_insert]
  by_cases hp : p u
  · rw [if_pos hp, Finset.card_insert_of_notMem (fun h => hu (Finset.mem_filter.mp h).1)]
    simp only [hp, Nat.odd_add_one, decide_true, Bool.xor_true, decide_not]
  · rw [if_neg hp]
    simp [hp]

omit [Fintype ι] in
theorem oddSt_insert (T : ParityBoard n ι) {u : ι} {D : Finset ι} (hu : u ∉ D) :
    oddSt T (insert u D) = fl (fl (fl (oddSt T D) (T.i u)) (T.j u)) (T.k u) := by
  funext q
  simp only [oddSt, fl_apply]
  rw [odd_insert _ hu]
  have key : decide (q ∈ vars T u) =
      ((decide (q = T.i u) ^^ decide (q = T.j u)) ^^ decide (q = T.k u)) := by
    have := T.hij u
    have := T.hik u
    have := T.hjk u
    by_cases h1 : q = T.i u <;> by_cases h2 : q = T.j u <;> by_cases h3 : q = T.k u <;>
      simp_all [vars]
  rw [key]
  simp only [Bool.xor_assoc]

omit [Fintype ι] in
theorem oddCh_insert (T : ParityBoard n ι) {u : ι} {D : Finset ι} (hu : u ∉ D) :
    oddCh T (insert u D) = (oddCh T D ^^ !T.charge u) := by
  simp only [oddCh]
  rw [odd_insert _ hu]
  cases T.charge u <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem oddSt_empty (T : ParityBoard n ι) : oddSt T ∅ = noSw := by
  funext q
  simp [oddSt, noSw]

omit [Fintype ι] [DecidableEq ι] in
theorem oddCh_empty (T : ParityBoard n ι) : oddCh T ∅ = false := by
  simp [oddCh]

omit [Fintype ι] [DecidableEq ι] in
theorem oddSt_of_dep {T : ParityBoard n ι} {D : Finset ι} (hD : OddDependency T D) :
    oddSt T D = noSw := by
  funext q
  simp [oddSt, noSw, Nat.not_odd_iff_even.mpr (hD.1 q)]

omit [Fintype ι] [DecidableEq ι] in
theorem oddCh_of_dep {T : ParityBoard n ι} {D : Finset ι} (hD : OddDependency T D) :
    oddCh T D = true := by
  simp [oddCh, hD.2]

end Board

/-! ### What the parity formulas say -/

end SynFrege

end Redundancy
