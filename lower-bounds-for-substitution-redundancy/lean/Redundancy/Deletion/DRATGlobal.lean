import Redundancy.Foundations.Resolution

/-!
# Faces of parity systems

The clauses of the constraints of a parity system, and of the whole system, as sets of faces. Used
for Theorem 6.
-/

/-! ## Deleting down to a core

**Reading.** For random 3-XOR with `Δ n` equations, `Δ > 4`, the equations inside the first
`n/2 − 2` variables number about `Δ n / 8 > (1 + δ) |U|` with high probability. Given the
hypergraph, their right-hand sides are independent and uniform, so this sub-system is
unsatisfiable with probability `≥ 1 − 2^{−δ|U|}`. With `XorChainGE`, random 3-XOR then has
DRAT⁻ refutations of size `O(n²)` and width `4` with high probability, although resolution
needs `2^{Ω(n)}` there. This kills random 3-XOR (and every argument that only uses expansion of
the clause–variable graph) as a route to a DRAT⁻ lower bound. Buss–Thapen (LMCS 2021) list
"does DSPR⁻ refute every unsatisfiable 3-XOR system in polynomial size" as open. DRAT⁻ and
DSPR⁻ are p-equivalent. This answers that question for dense random instances only: it says
nothing for minimal systems such as Tseitin on its own variables, which have no free names. The
mechanism (deletion supplies unused names, and DRAT⁻ then runs ER) is Buss–Thapen Theorem 2.4 /
Kiesl–Rebola-Pardo–Heule. What is new is the observation that random 3-XOR supplies the names
itself. -/

namespace Redundancy

namespace DRATGlobal

open Finset

variable {n : ℕ}

/-! ### Parity families and the Gaussian-elimination chain -/

section Parity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The faces (clauses) of the constraints of a parity system in `D`: four faces per
constraint, the falsifying corners of `x_i ⊕ x_j ⊕ x_k`. -/
noncomputable def subFaces (T : ParityBoard n ι) (D : Finset ι) : Finset (Pattern n) :=
  (D.biUnion T.group).image Blocker.toPattern

/-- The faces of the whole system: the 3-XOR CNF. -/
noncomputable def boardFaces (T : ParityBoard n ι) : Finset (Pattern n) :=
  T.blockers.image Blocker.toPattern

omit [DecidableEq ι] in
theorem subFaces_subset (T : ParityBoard n ι) (D : Finset ι) :
    subFaces T D ⊆ boardFaces T :=
  image_subset_image (biUnion_subset_biUnion_of_subset_left _ (subset_univ D))

end Parity

end DRATGlobal

end Redundancy
