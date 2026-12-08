import Redundancy.Xor.LightSystems
import Redundancy.Clausal.Rules

/-!
# Parity systems as 3-XOR systems

The CNF of a parity system of the library is the CNF of a 3-XOR system of `PaperDefinitions.lean`,
clause for face, and a system with an odd dependency is unsatisfiable. Used for Theorems 1, 6 and
Proposition 11(a).
-/

namespace Redundancy.Clausal

open Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.RandomXor

variable {n m : ℕ}

/-! ### Systems -/

def xorOf (T : ParityBoard n (Fin m)) : Xor3 n m :=
  ⟨T.i, T.j, T.k, T.hij, T.hik, T.hjk, fun u => !T.charge u⟩

theorem clauseOf_toPattern (B : Blocker n) :
    clauseOf B.toPattern = {(B.i, !B.bi), (B.j, !B.bj), (B.k, !B.bk)} := by
  simp [clauseOf, negate, Blocker.toPattern, Lit.neg, Finset.image_insert]

/-- **The CNF of the 3-XOR system is the system**, clause for face. -/
theorem cnf_eq (T : ParityBoard n (Fin m)) : (xorOf T).cnf = (board T).image clauseOf := by
  ext C
  simp only [Xor3.cnf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, a, b, c⟩, hne, rfl⟩
    refine ⟨Blocker.toPattern ⟨T.i u, T.j u, T.k u, T.hij u, T.hik u, T.hjk u, a, b, c⟩,
      mem_board.mpr ⟨u, _, Blocker.mem_parityClass.mpr ⟨rfl, rfl, rfl, ?_⟩, rfl⟩,
      clauseOf_toPattern _⟩
    have hne' : ((a ^^ b) ^^ c) ≠ !T.charge u := hne
    revert hne'
    cases (a ^^ b) ^^ c <;> cases T.charge u <;> simp
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨u, B, hB, rfl⟩ := mem_board.mp hP
    obtain ⟨hi, hj, hk, hc⟩ := Blocker.mem_parityClass.mp hB
    refine ⟨(u, B.bi, B.bj, B.bk), ?_, ?_⟩
    · change ((B.bi ^^ B.bj) ^^ B.bk) ≠ !T.charge u
      rw [hc]
      cases T.charge u <;> simp
    · rw [clauseOf_toPattern, hi, hj, hk]
      rfl

theorem pats_cnf (T : ParityBoard n (Fin m)) : pats (xorOf T).cnf = board T := by
  ext P
  rw [mem_pats, cnf_eq]
  exact clauseOf_injective.mem_finset_image

/-- A system with an odd dependency is an unsatisfiable 3-XOR system. -/
theorem xor_unsat {T : ParityBoard n (Fin m)} {D : Finset (Fin m)} (hD : OddDependency T D)
    (v : Fin n → Bool) : ∃ u, ¬ (xorOf T).Holds v u := by
  obtain ⟨B, hB, hBv⟩ := OddDependency.fullCover hD v
  obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.mp hB
  obtain ⟨hi, hj, hk, hc⟩ := Blocker.mem_parityClass.mp hu
  obtain ⟨h1, h2, h3⟩ := hBv
  refine ⟨u, ?_⟩
  change ¬ ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = !T.charge u
  rw [← hi, ← hj, ← hk, h1, h2, h3, hc]
  cases T.charge u <;> simp

/-! ### The constants

The proofs below never ask Lean to compare the towers by computation: they only rewrite. -/

theorem lpK_eq : lpK = retrK * retrK ^ retrK + 201 := by
  unfold lpK lpG
  generalize retrK * retrK ^ retrK = x
  omega

/-- The SR⁻ constant of `Statement.lean` is `prBs lpK`. -/
theorem srConstant_eq {d : ℕ} (h : IsXorConstant d) : d = prBs lpK := by
  obtain ⟨R, E, hR, hE, hd⟩ := h
  have hR' : R = retrK := hR.trans retrK_eq.symm
  rw [hR', ← lpK_eq] at hE
  rw [hd, hE, prBs, prTs]

end Redundancy.Clausal
