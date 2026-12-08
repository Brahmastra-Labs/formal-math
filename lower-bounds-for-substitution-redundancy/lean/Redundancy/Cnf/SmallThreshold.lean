import Redundancy.Cnf.Autarky
import Redundancy.Cnf.LocalDeficit.NearRigid

/-!
# Witnesses moving few variables

Blocked clauses moved by one constant are SR steps that are rigid in no consistency family, so
rigidity for witnesses moving few variables needs more than a threshold; the exact statement used in
Theorem 2.
-/

/-! ## The small-`t` residual: blocked lines

Fix a CNF `F` (clauses as forbidden faces), a variable `x` and a value `b`.

* `Blocks F x b A`: the face `A` sets `x = !b`, and every clause `Q` falsified by `x = b` has
  another literal that `A` sets the opposite way. In clause terms, the clause `¬A` is a
  **blocked clause** on the literal `x = b`.
* Consequences:
  - A member `A` is rigid for every `σ` that fixes the variables of `A`. So non-rigidity
    forces `σ` to move a variable of `A`.
  - Under relative expansion, every refutation obstructing an exceptional clause `Q` above `A`
    meets a variable of `σ*Q` outside `supp A ∪ supp ρ`.

**The task's path, step by step.**
1. *Obstruction lives in the closure.* True in the corrected form above: the refutation touches
   the new variables of `σ*Q`, and its boundary lies in the assigned variables
   (`bdryF_subset_of_minimal`).
2. *Moved variables are near the closure.* True but beside the point. A non-rigid `σ` moves a
   variable of `A`, so the moved set touches `A` itself.
3. *Hence a small core.* **False.** `SmallCore F r σ` (`HasCoreF`) does not depend on `ρ`
   or `A`: every image `σ(v)` must fall under a clause read through `Y`. For `σ = constAt x b`,
   such a core is a refutation of `F[x := b]` on `r` variables, which expansion excludes
   (`not_smallCore_constAt`). Localizing the moved set near `Cl(A ∪ ρ)` cannot produce one.
   The counterexample shape: `t = 1`, `σ = constAt x b`, and `A` a blocked face, of width at
   most `1 + deg_b(x)`. It is non-rigid at every restriction, not just at a constant fraction.
4. *Package `residualRigid_small`.* Impossible for any family whose restrictions leave some
   variable free above its neighbourhood at every index. The hypothesis
   `ResidualRigid … (· < t₀)` with `t₀ ≥ 2` forces `b ≤ 2 (1 + 2Δ)`.

**The corrected statement.** The witness class has to exclude blocked steps, or the lines have
to be such that blocked faces are rare members. Either the restriction kills blocked faces,
for example by forcing every `x` (not just pure ones; compare `cnfAvgRigid_restrPure_rare`),
or the meta-theorem must treat blocked-clause steps separately, as the sieve treats RUP lines.
Within the present interface the small-`t` residual is equivalent to "blocked faces of the
lines are rare members", and that is false whenever variables are free. -/

namespace Redundancy

namespace Cnf

open NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Blocked faces -/

theorem constAt_kills {x : Fin n} {b : Bool} {s : Finset (Fin n × Bool)} (h : (x, !b) ∈ s) :
    (constAt x b).Kills s :=
  ⟨(x, !b), h, by simp [constAt]⟩

/-! ### Blocked faces are rare members, and the cap -/

/-! ### Where blocked members come from: free variables -/

/-- The neighbourhood of `x`: the variables of the clauses through `x`, and `x`. -/
noncomputable def nbhd (F : Finset (Pattern n)) (x : Fin n) : Finset (Fin n) := by
  classical exact insert x ((F.filter fun Q => x ∈ Q.support).biUnion Pattern.support)

theorem support_subset_nbhd {F : Finset (Pattern n)} {x : Fin n} {Q : Pattern n} (hQ : Q ∈ F)
    (hx : x ∈ Q.support) : Q.support ⊆ nbhd F x := by
  classical
  intro p hp
  unfold nbhd
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨hQ, hx⟩, hp⟩)

/-- `|nbhd F x| ≤ 1 + 3Δ` when `x` lies in at most `Δ` clauses of width-3 support. -/
theorem card_nbhd_le {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3) {Δ : ℕ}
    (x : Fin n) (hdeg : (F.filter fun Q => x ∈ Q.support).card ≤ Δ) :
    (nbhd F x).card ≤ 1 + 3 * Δ := by
  classical
  unfold nbhd
  refine (card_insert_le _ _).trans ?_
  have := card_biUnion_le (s := F.filter fun Q => x ∈ Q.support) (t := Pattern.support)
  have h2 : ∑ Q ∈ F.filter (fun Q => x ∈ Q.support), Q.support.card ≤
      ∑ _Q ∈ F.filter (fun Q => x ∈ Q.support), 3 :=
    sum_le_sum fun Q hQ => (h3 Q (mem_filter.mp hQ).1).le
  rw [sum_const, smul_eq_mul] at h2
  omega

/-! ### What is true: non-rigidity moves `A`, and obstructions meet new variables -/

end Cnf

end Redundancy
