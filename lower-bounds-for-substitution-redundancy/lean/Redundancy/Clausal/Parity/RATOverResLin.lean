import Redundancy.OtherSystems.BCXor
import Redundancy.Clausal.Faces
import Redundancy.Clausal.Parity.Basic

/-!
# RAT over Res(⊕) on clauses

The system RAT over Res(⊕) on clauses, its soundness, and the embedding of RAT⁻ over resolution with
one-clause hints. Serves the supporting lower bounds for other systems (not in the paper).
-/

namespace Redundancy.Clausal.Parity

open Finset Clausal Redundancy.SolverCertificates

variable {n : ℕ}

/-! ### Lines -/

theorem not_satisfies_iff {v : Assignment n} {C : Clause n} :
    ¬ Satisfies v C ↔ ∀ l ∈ C, v l.1 ≠ l.2 :=
  ⟨fun h l hl hv => h ⟨l, hl, hv⟩, fun h ⟨l, hl, hv⟩ => h l hl hv⟩

theorem satisfies_of_tautology {C : Clause n} (h : Taut C) (v : Assignment n) :
    Satisfies v C := by
  obtain ⟨x, h1, h2⟩ := h
  cases hv : v x
  · exact ⟨_, h2, hv⟩
  · exact ⟨_, h1, hv⟩

/-- A face covers exactly the assignments falsifying its clause. -/
theorem covers_iff (P : Pattern n) (v : Assignment n) :
    P.Covers v ↔ ¬ Satisfies v (clauseOf P) := by
  rw [not_satisfies_iff]
  constructor
  · intro h l hl hv
    have h1 := h _ (mem_clauseOf.mp hl)
    simp only [Lit.neg] at h1
    rw [hv] at h1
    cases l.2 <;> simp at h1
  · intro h ib hib
    have h1 := h (Lit.neg ib) (mem_clauseOf.mpr (by rwa [Clausal.neg_neg]))
    simp only [Lit.neg] at h1
    cases hv : v ib.1 <;> cases hb : ib.2 <;> simp_all

/-! ### The check -/

/-! ### The simulation -/

/-! ### RAT⁻ over resolution with one-clause hints -/

end Redundancy.Clausal.Parity
