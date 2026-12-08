import Redundancy.Deletion.DRATSizeKeep
import Redundancy.Cnf.Critical.TwoCritical
import Redundancy.Counting.MetaTheoremXor

/-!
# Deletion that keeps the input

The SR⁻ size lower bound for refutations with deletion of derived lines only
(`inputSubsumed_lowerBound_of_hardFamily`). A solver that forgets learned clauses but never deletes
an input clause is inside this class. Serves Theorem 3(a).
-/

/-! ## SR⁻ with deletion of derived lines only

The system is `Cnf.DelKeep S F G L` of with an arbitrary witness
class `S` (for full SR⁻, `S = fun _ _ => True`): from the CNF `F`, each step either adds a line
`A` (a sieve step, or a substitution-redundant line with a witness in `S`) **checked against the
current family `G`**, or erases a face of `G` that is not a clause of `F`. `L` lists the lines
added, so `L.length` is the number of additions; erasures are free.

Erasing a derived line makes every later SR check *easier* (one clause fewer to preserve), so the
step relation is strictly larger than that of SR⁻ without deletion. The lower bound nevertheless
survives, with the same exponent, for the reason visible in `DelKeep.not_mem_of_rigidAt`:

* the invariant is "no face of the *current* family is a member of the consistency family";
* for a redundant line `A` with witness `σ`, rigidity gives a clause `Q ∈ insert A F` (a clause
  of the formula, or the line itself; never an earlier derived line) not killed by `σ` and a
  member above `A ∪ σ*Q`. `Q` is in the current family because `F` is never erased, so the check
  of `A` against `Q` was made: `A ∪ σ*Q` is unit-refutable from the current family;
* unit refutation from the current family `G ⊆ F ∪ L` contradicts the invariant for `G`
  (fewer clauses only weaken propagation);
* the counting ("a wide line is compatible with, a narrow non-rigid witness is a member at, at
  most a `2^{-b}` fraction of the restrictions") ranges over the lines **added** and never looks
  at erasures.

So no restriction beyond "clauses of `F` are never erased" is needed, and that one is used in
exactly one place (`Q ∈ G`).

* `exists_refuting_prefix`: if the empty clause was ever added (`RedundancyRefutes F L`),
  a prefix of the derivation has it in its current family. So "refutes" may be read as "the
  empty clause is derived at some time", whether or not it is erased later.
* `srKeep_size_lowerBound_of_avgRigidAt`: `Counting.size_lowerBound_of_averageRigid` for `DelKeep`.
* **`inputSubsumed_lowerBound_of_hardFamily`** (the meta-theorem): a CNF with an `HardFamily F q k w
  b`
  has `2^b ≤ 2 |L|` for every `DelKeep` refutation, for any witness class.
* `srKeep_lowerBound_of_mcrit`: the merged lower bound of for `DelKeep`.
* `srKeep_size_lowerBound_of_avgRigid`: the parity-system form (`size_lowerBound_of_avgRigid`) for
  `DelKeep`.
* `KeepLowerBound F b`, `KeepLowerBound.lineChecked`: the lower bound as a property, and it
  contains the lower
  bound
  without deletion. -/

namespace Redundancy

namespace KeepInput

open Counting NearAutomorphism XorExpansion XorRigidity Finset Cnf

variable {n : ℕ}

/-! ### Refutations -/

/-- **If the empty clause was ever added, a prefix has it in its current family.** -/
theorem exists_refuting_prefix {S : Pattern n → LitSubst n → Prop}
    {F G : Finset (Pattern n)} {L : List (Pattern n)} (h : DelKeep S F G L) :
    RedundancyRefutes F L → ∃ (G' : Finset (Pattern n)) (L' : List (Pattern n)),
      DelKeep S F G' L' ∧ Pattern.empty n ∈ G' ∧ L'.length ≤ L.length := by
  induction h with
  | start =>
    intro href
    refine ⟨F, [], .start, ?_, le_rfl⟩
    simpa [RedundancyRefutes] using href
  | @sieve G L A hd hs ih =>
    intro href
    unfold RedundancyRefutes at href
    rw [union_toFinset_cons] at href
    rcases mem_insert.mp href with hA | hA
    · exact ⟨insert A G, A :: L, .sieve hd hs, hA ▸ mem_insert_self _ _, le_rfl⟩
    · obtain ⟨G', L', h1, h2, h3⟩ := ih hA
      exact ⟨G', L', h1, h2, h3.trans (by simp)⟩
  | @subst G L A σ hσ hd hc ih =>
    intro href
    unfold RedundancyRefutes at href
    rw [union_toFinset_cons] at href
    rcases mem_insert.mp href with hA | hA
    · exact ⟨insert A G, A :: L, .subst σ hσ hd hc, hA ▸ mem_insert_self _ _, le_rfl⟩
    · obtain ⟨G', L', h1, h2, h3⟩ := ih hA
      exact ⟨G', L', h1, h2, h3.trans (by simp)⟩
  | del P _ _ ih => exact ih

/-- A current family containing the empty clause: the empty clause was added (or is in `F`). -/
theorem refutes_of_mem {S : Pattern n → LitSubst n → Prop}
    {F G : Finset (Pattern n)} {L : List (Pattern n)} (h : DelKeep S F G L)
    (hemp : Pattern.empty n ∈ G) : RedundancyRefutes F L := h.subset hemp

/-- **The lower bound with deletion of derived lines, as a property of a CNF**: every derivation in
full SR⁻ with erasure of derived lines that ever adds the empty clause adds at least `2^b / 2`
lines. -/
def KeepLowerBound (F : Finset (Pattern n)) (b : ℕ) : Prop :=
  ∀ (G : Finset (Pattern n)) (L : List (Pattern n)), DelKeep (fun _ _ => True) F G L →
    RedundancyRefutes F L → 2 ^ b ≤ 2 * L.length

/-- The lower bound with deletion of derived lines contains the lower bound without deletion. -/
theorem KeepLowerBound.lineChecked {F : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound F b) :
    ∀ L : List (Pattern n), LineCheckedBy (fun _ _ => True) F L →
      RedundancyRefutes F L → 2 ^ b ≤ 2 * L.length :=
  fun L hL href => h _ L (DelKeep.of_lineCheckedBy hL) href

/-- The lower bound for a smaller witness class. -/
theorem KeepLowerBound.of_class {F : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound F b)
    {S : Pattern n → LitSubst n → Prop} {G : Finset (Pattern n)} {L : List (Pattern n)}
    (hL : DelKeep S F G L) (href : RedundancyRefutes F L) : 2 ^ b ≤ 2 * L.length :=
  h G L (hL.mono_witness fun _ _ _ => trivial) href

/-! ### The meta-theorem -/

/-- **The size lower bound from averaged rigidity, with deletion of derived lines.** -/
theorem srKeep_size_lowerBound_of_avgRigidAt {F : Finset (Pattern n)} {q k w b N : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) {ρ : Fin N → Pattern n}
    {fam : Fin N → ConsistencyFamily F k}
    (hN : 0 < N) (had : ∀ i, AdaptedTo F (ρ i) (fam i))
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop} (hrig : AvgRigidAt F fam w b S)
    {G : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelKeep S F G L)
    (href : RedundancyRefutes F L) : 2 ^ b ≤ 2 * L.length := by
  obtain ⟨G', L', hL', hemp, hlen⟩ := exists_refuting_prefix hL href
  have := size_lowerBound_of_avgRigidAt_keep hq hFw hN had hspread hk2 hrig hL' hemp
  omega

/-- **The meta-theorem with deletion of derived lines.** A CNF with an `HardFamily` needs
`2^b / 2` additions in every SR⁻ refutation with erasure of derived lines, for any witness
class. -/
theorem inputSubsumed_lowerBound_of_hardFamily {F : Finset (Pattern n)} {q k w b : ℕ}
    (h : HardFamily F q k w b) {S : Pattern n → LitSubst n → Prop}
    {G : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelKeep S F G L)
    (href : RedundancyRefutes F L) : 2 ^ b ≤ 2 * L.length :=
  srKeep_size_lowerBound_of_avgRigidAt h.q_pos h.width_le h.pos h.adapted h.spread h.room
    (h.avgRigidAt S) hL href

open Classical in
/-- **The merged SR⁻ lower bound with deletion of derived lines** (`sr_lowerBound_of_twoCritical`).
-/
theorem srKeep_lowerBound_of_mcrit {F : Finset (Pattern n)} {q k w b N m J ν t : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {ρ : Fin N → Pattern n} {fam : Fin N → ConsistencyFamily F k}
    (hN : 0 < N) (had : ∀ i, AdaptedTo F (ρ i) (fam i))
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k) (hm : 1 ≤ m) (hsp : MSparse F m J)
    (hν : ∀ x, (Cnf.nbhd F x).card ≤ ν) (hcr : ∀ i, MCritRespecting F (fam i) m)
    (hJ : m * t ≤ J) (hroom : w + t * (ν + 1) ≤ k)
    {S : Pattern n → LitSubst n → Prop}
    (hlarge : AvgRigidAt F fam w b fun A σ => S A σ ∧ t < (nrMovedSet σ).card)
    {G : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelKeep S F G L)
    (href : RedundancyRefutes F L) : 2 ^ b ≤ 2 * L.length := by
  refine srKeep_size_lowerBound_of_avgRigidAt hq hFw hN had hspread hk2 ?_ hL href
  intro A σ hS hAw
  by_cases ht : (nrMovedSet σ).card ≤ t
  · rw [filter_false_of_mem fun i _ hi => hi.2
      (rigid_of_twoCritical h3 hm hsp hν (fam i) (hcr i) hi.1 ht hJ (by omega))]
    simp
  · exact hlarge A σ ⟨hS, not_le.mp ht⟩ hAw

/-! ### Parity systems -/

open Classical in
/-- **The size lower bound from averaged rigidity on a parity system, with deletion of derived
lines**
(`size_lowerBound_of_avgRigid`). -/
theorem srKeep_size_lowerBound_of_avgRigid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ParityBoard n ι} {N R c w b k : ℕ}
    {ρ : Fin N → Pattern n} (hN : 0 < N) (hexp : ∀ i, RelExpander T (ρ i) R c)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) (hk2 : w + 2 * max w 3 + 1 < k)
    {S : Pattern n → LitSubst n → Prop} (hrig : AvgRigid T ρ c k w b S)
    {G : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelKeep S (board T) G L)
    (href : RedundancyRefutes (board T) L) : 2 ^ b ≤ 2 * L.length := by
  refine srKeep_size_lowerBound_of_avgRigidAt (q := 3) (by norm_num) (board_width_le T) hN
    (fam := fun i => relFamily T (ρ i) (hexp i) hk hck)
    (fun i => adaptedTo_relFamily T (ρ i) (hexp i) hk hck) hspread hk2 ?_ hL href
  intro A σ hS hAw
  exact hrig A σ hS hAw

end KeepInput

end Redundancy
