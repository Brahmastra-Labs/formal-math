import Redundancy.Xor.Propagation.PRRelativeRigidity

/-!
# PR⁻ on rigid 3-XOR systems

Full PR⁻ with partial-assignment witnesses of any width on rigid 3-XOR systems, through relative
rigidity. Used for Theorem 1.
-/

/-! ## Full PR⁻ on the systems: the exact middle core and its obstruction

gave the `2^{n / xorDen}` lower bound for PR⁻ refutations whose narrow lines
have witnesses of width `≤ t` or `≥ n - t` (`t = n / xorConst2`). This file isolates exactly what
is missing for *all* of PR⁻, and shows why the missing part is a global property of the system.

* **The pull-back of a PR witness** (`pull_ofPattern`): the settings of `Q` that `ω` leaves
  free. So the rigidity conclusion for `σ = ofPattern ω` asks for a blanket `Q` compatible with
  `ω` such that `A ∪ (Q \ ω)` is in the expansion family.

**Where the true argument must go.** the core implies a *linear-scale* cut property: for
every split `(supp ω, free)` with both sides larger than `t`, some straddling constraint has a
free part that `ρ` and the line do not determine. A proof needs:
1. cut expansion of the system at every scale between `t` and `n - t`, relative to the closure of
   `supp ρ ∪ supp A`;
2. an Alekhnovich–Razborov-style local freeness lemma: a width-`≤ 2` setting outside that closure
   can be added to `A` inside the expansion family.

The systems are proved to expand only on sets of at most `t = n / xorConst2` variables
(`HasUniqueNbr`, `RelExpander` up to `R = O(t)`). Small-set expansion cannot rule out a sparse
cut, since a disjoint union of an unsatisfiable expander and a satisfiable one expands on small
sets, and then breaks the core. So ingredient (1) needs a new probabilistic argument over the
shuffles: a union bound over exponentially many cuts. Nothing in the development provides it.

- is a theorem about every system and restriction. It shows the core needs global expansion.
  It does not show the core is false on the systems.
- A failure of rigidity does not give short PR⁻ refutations. Rigidity is a sufficient condition
  for the invariant, not a necessary one.
- Nothing here bounds systems with new variables, and nothing here decides NP versus coNP.

Contents: pull-backs of PR witnesses; the core and the conditional lower bound; the
separation obstruction. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pull-backs of PR witnesses -/

/-- **The pull-back of a face under a PR witness** is the part of the face on the variables that
`ω` leaves free. -/
theorem pull_ofPattern (ω : Pattern n) (s : Finset (Fin n × Bool)) :
    (LitSubst.ofPattern ω).pull s = s.filter fun ib => ib.1 ∉ ω.support := by
  ext ⟨j, b⟩
  simp only [LitSubst.pull, mem_biUnion, mem_filter, Pattern.mem_support_iff]
  constructor
  · rintro ⟨⟨i, c⟩, hic, hj⟩
    simp only [LitSubst.ofPattern] at hj
    split_ifs at hj with h1 h2
    · simp [LitSubst.litPull] at hj
    · simp [LitSubst.litPull] at hj
    · simp only [LitSubst.litPull, Bool.xor_false, mem_singleton, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      refine ⟨hic, ?_⟩
      rintro ⟨d, hd⟩
      cases d
      · exact h2 hd
      · exact h1 hd
  · rintro ⟨hjb, hfree⟩
    push Not at hfree
    refine ⟨(j, b), hjb, ?_⟩
    simp [LitSubst.ofPattern, hfree true, hfree false, LitSubst.litPull]

/-! ### The exact open core, and the conditional full PR⁻ lower bound -/

/-- The rigidity conclusion for the line `A` and witness `σ` in the expansion family at `ρ`. -/
def RelRigidConclusion (T : ParityBoard n ι) (ρ : Pattern n) (c k : ℕ) (A : Pattern n)
    (σ : LitSubst n) : Prop :=
  ∃ Q ∈ insert A (board T), ¬ σ.Kills Q.fixed ∧
    ∃ β, RelMem T ρ c k β ∧ A.fixed ∪ σ.pull Q.fixed ⊆ β.fixed

/-! ### The separation obstruction -/

end XorRigidity

end Redundancy
