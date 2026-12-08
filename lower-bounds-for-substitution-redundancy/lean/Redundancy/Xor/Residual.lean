import Redundancy.Xor.Propagation.PRFull
import Redundancy.Models.LayeredXor.Basic

/-!
# The remaining case of SR⁻ on 3-XOR

The exact obstruction (inert substitutions), a size lower bound that asks for rigidity at most
restrictions, and cut expansion. Used for Theorem 1.
-/

/-! ## Inert substitutions, averaged rigidity, and cut expansion avoiding a set

  - `RelRigid.noInertRuin`: rigidity of the residual class (the open hypothesis of /)
    therefore **implies** `NoInertRuin`: no inert substitution moving more than `t` variables
    ruins a line of width `≤ t` in any expansion family. This is a necessary global property
    of the system, of a different kind from the cut expansion . It says the system has no
    nontrivial "retraction" or endomorphism with a constant.

- `endo.py` encodes "there is an inert `σ` with at least one constant" as CNF and runs z3.
- Random 6-regular layered systems without deletion (`n = 12 … 48`, Lean charges and random
  charges, 3 seeds each): **none exists** (all UNSAT).
- With the short-configuration deletion, systems of this size are satisfiable. A satisfying
  constant corner is trivially inert, so they are not informative.
- `adv.py` runs an annealing search against the rigidity conclusion over all substitutions,
  with `ck ≤ 4` (forced on tiny systems).
  - At `ρ = ∅` on linear systems (`n = 30`) it found no failure.
  - At a dense restriction (density `0.1`) it found one residual failure.
  - That failure is **adapted to `ρ`** (`adapt.py`): the same witness passes at `ρ = ∅` and at
    `51/51` fresh restrictions. This is the phenomenon is designed to tolerate.
  - Failures on tiny dense systems (no deletion) come from short local implications that local
    sparsity and expansion exclude.
  See `results.txt`.

- No unconditional full SR⁻ size lower bound is proved. `RelRigid` (and `AvgRigid`) of the
  residual class stays open on the layered systems.
- The averaged interface is a sound weakening of `RelRigid`. On the layered systems themselves
  we know no witness that separates the two. The separating example of the experiments lives on
  a tiny system with a dense restriction.
- Nothing here bounds systems with new variables, and nothing decides NP versus coNP.

Contents: inert substitutions; averaged rigidity; cut expansion avoiding a
set. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Inert substitutions -/

/-- A set of settings that sets some variable both ways. -/
def Contra (s : Finset (Fin n × Bool)) : Prop := ∃ i, (i, true) ∈ s ∧ (i, false) ∈ s

/-- **An inert substitution.** Every system blanket is killed, pulls back to a self-contradictory
set of settings, or pulls back onto a superset of a system blanket. (At every corner `v`, `σ(v)`
violates a constraint only where `v` already violates one.) -/
def Inert (T : ParityBoard n ι) (σ : LitSubst n) : Prop :=
  ∀ Q ∈ board T, σ.Kills Q.fixed ∨ Contra (σ.pull Q.fixed) ∨
    ∃ Q' ∈ board T, Q'.fixed ⊆ σ.pull Q.fixed

/-! ### Averaged rigidity -/

open Classical in
/-- **Averaged rigidity** over an indexed family of restrictions: for each witness `σ` of a line
`A` of width `≤ w`, the restrictions at which `A` is in the expansion family but the rigidity
conclusion fails form at most a `2^{-b}` fraction. -/
def AvgRigid (T : ParityBoard n ι) {N : ℕ} (ρ : Fin N → Pattern n) (c k w b : ℕ)
    (S : Pattern n → LitSubst n → Prop) : Prop :=
  ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w →
    2 ^ b * (univ.filter fun i => RelMem T (ρ i) c k A ∧
      ¬ RelRigidConclusion T (ρ i) c k A σ).card ≤ N

omit [DecidableEq ι] in
/-- The old interface implies the new one. -/
theorem RelRigid.avgRigid {T : ParityBoard n ι} {N R c k w b : ℕ} {ρ : Fin N → Pattern n}
    {S : Pattern n → LitSubst n → Prop} (h : RelRigid T R c k w S)
    (hR : ∀ i, RelExpander T (ρ i) R c) : AvgRigid T ρ c k w b S := by
  classical
  intro A σ hσ hA
  rw [filter_false_of_mem fun i _ hi => hi.2 (h (ρ i) (hR i) A σ hσ hA hi.1)]
  simp

omit [DecidableEq ι] in
theorem AvgRigid.or {T : ParityBoard n ι} {N c k w b : ℕ} {ρ : Fin N → Pattern n}
    {S S' : Pattern n → LitSubst n → Prop} (h : AvgRigid T ρ c k w b S)
    (h' : AvgRigid T ρ c k w b S') : AvgRigid T ρ c k w b (fun A σ => S A σ ∨ S' A σ) := by
  rintro A σ (hσ | hσ) hA
  · exact h A σ hσ hA
  · exact h' A σ hσ hA

omit [DecidableEq ι] in
theorem AvgRigid.mono {T : ParityBoard n ι} {N c k w b : ℕ} {ρ : Fin N → Pattern n}
    {S S' : Pattern n → LitSubst n → Prop} (h : AvgRigid T ρ c k w b S)
    (hS : ∀ A σ, S' A σ → A.width ≤ w → S A σ) : AvgRigid T ρ c k w b S' :=
  fun A σ hσ hA => h A σ (hS A σ hσ hA) hA

/-- A checked derivation stays checked for a larger witness class. -/
theorem LineCheckedBy.mono_witness {S S' : Pattern n → LitSubst n → Prop}
    (hS : ∀ A σ, S A σ → S' A σ) {base : Finset (Pattern n)} {L : List (Pattern n)}
    (h : LineCheckedBy S base L) : LineCheckedBy S' base L := by
  induction h with
  | nil => exact .nil
  | sieve _ hstep ih => exact .sieve ih hstep
  | subst σ hσ _ hcheck ih => exact .subst σ (hS _ _ hσ) ih hcheck

/-- **The witnesses actually used**: a checked derivation is checked for a set of at most `|L|`
pairs (line, witness), each in the original class. -/
theorem LineCheckedBy.exists_witnesses {S : Pattern n → LitSubst n → Prop}
    {base : Finset (Pattern n)} {L : List (Pattern n)} (h : LineCheckedBy S base L) :
    ∃ W : Finset (Pattern n × LitSubst n), W.card ≤ L.length ∧ (∀ p ∈ W, S p.1 p.2) ∧
      LineCheckedBy (fun A σ => (A, σ) ∈ W) base L := by
  classical
  induction h with
  | nil => exact ⟨∅, by simp, by simp, .nil⟩
  | sieve _ hstep ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    exact ⟨W, by simp only [List.length_cons]; omega, hWS, .sieve hW hstep⟩
  | @subst A L σ hσ _ hcheck ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    refine ⟨insert (A, σ) W, ?_, ?_, .subst σ (mem_insert_self _ _)
      (hW.mono_witness fun _ _ h => mem_insert_of_mem h) hcheck⟩
    · have := card_insert_le (A, σ) W
      simp only [List.length_cons]
      omega
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hσ
      · exact hWS p hp

omit [DecidableEq ι] in
/-- **The size lower bound from averaged rigidity.** Indexed restrictions that are relative
expanders
and spread wide faces (each face wider than `w` compatible with at most a `2^{-b}` fraction),
together with averaged rigidity at the same `b`, give `2^b ≤ 2 |L|` for every refutation. -/
theorem size_lowerBound_of_avgRigid {T : ParityBoard n ι} {N R c w b k : ℕ}
    {ρ : Fin N → Pattern n} (hN : 0 < N) (hexp : ∀ i, RelExpander T (ρ i) R c)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) (hk2 : w + 2 * max w 3 + 1 < k)
    {S : Pattern n → LitSubst n → Prop} (hrig : AvgRigid T ρ c k w b S)
    {L : List (Pattern n)} (hL : LineCheckedBy S (board T) L)
    (href : RedundancyRefutes (board T) L) : 2 ^ b ≤ 2 * L.length := by
  classical
  obtain ⟨W, hWc, hWS, hLW⟩ := hL.exists_witnesses
  by_contra hlt
  push Not at hlt
  set Wide := L.toFinset.filter fun A => w < A.width with hWide
  set Nar := W.filter fun p => p.1.width ≤ w with hNar
  set Bad1 := Wide.biUnion fun A => (univ : Finset (Fin N)).filter fun i => Compat (ρ i) A
  set Bad2 := Nar.biUnion fun p => (univ : Finset (Fin N)).filter fun i =>
    RelMem T (ρ i) c k p.1 ∧ ¬ RelRigidConclusion T (ρ i) c k p.1 p.2
  have hWidec : Wide.card ≤ L.length := (card_filter_le _ _).trans (List.toFinset_card_le L)
  have hNarc : Nar.card ≤ L.length := (card_filter_le _ _).trans hWc
  have h1 : 2 ^ b * Bad1.card ≤ Wide.card * N := by
    calc 2 ^ b * Bad1.card ≤ 2 ^ b * ∑ A ∈ Wide,
          ((univ : Finset (Fin N)).filter fun i => Compat (ρ i) A).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ A ∈ Wide, 2 ^ b * ((univ : Finset (Fin N)).filter fun i => Compat (ρ i) A).card := by
          rw [mul_sum]
      _ ≤ ∑ _A ∈ Wide, N := sum_le_sum fun A hA => hspread A (mem_filter.mp hA).2
      _ = Wide.card * N := by rw [sum_const, smul_eq_mul]
  have h2 : 2 ^ b * Bad2.card ≤ Nar.card * N := by
    calc 2 ^ b * Bad2.card ≤ 2 ^ b * ∑ p ∈ Nar, ((univ : Finset (Fin N)).filter fun i =>
          RelMem T (ρ i) c k p.1 ∧ ¬ RelRigidConclusion T (ρ i) c k p.1 p.2).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Nar, 2 ^ b * ((univ : Finset (Fin N)).filter fun i =>
          RelMem T (ρ i) c k p.1 ∧ ¬ RelRigidConclusion T (ρ i) c k p.1 p.2).card := by
          rw [mul_sum]
      _ ≤ ∑ _p ∈ Nar, N := sum_le_sum fun p hp => by
          obtain ⟨hpW, hpw⟩ := mem_filter.mp hp
          convert hrig p.1 p.2 (hWS p hpW) hpw using 3
      _ = Nar.card * N := by rw [sum_const, smul_eq_mul]
  have hlt2 : (Bad1 ∪ Bad2).card < N := by
    by_contra hge
    push Not at hge
    have hu := card_union_le Bad1 Bad2
    have : 2 ^ b * N ≤ (Wide.card + Nar.card) * N := by
      calc 2 ^ b * N ≤ 2 ^ b * (Bad1 ∪ Bad2).card := Nat.mul_le_mul_left _ hge
        _ ≤ 2 ^ b * (Bad1.card + Bad2.card) := Nat.mul_le_mul_left _ hu
        _ = 2 ^ b * Bad1.card + 2 ^ b * Bad2.card := by ring
        _ ≤ Wide.card * N + Nar.card * N := Nat.add_le_add h1 h2
        _ = (Wide.card + Nar.card) * N := by ring
    have := Nat.le_of_mul_le_mul_right this hN
    omega
  obtain ⟨i, hiBad⟩ : ∃ i : Fin N, i ∉ Bad1 ∪ Bad2 := by
    by_contra hno
    push Not at hno
    have : (univ : Finset (Fin N)).card ≤ (Bad1 ∪ Bad2).card := card_le_card fun i _ => hno i
    rw [card_univ, Fintype.card_fin] at this
    omega
  set H := relFamily T (ρ i) (hexp i) hk hck
  obtain ⟨hclash, hsat⟩ := adapted_relFamily T (ρ i) (hexp i) hk hck
  have hLw : ∀ A ∈ L, Compat (ρ i) A → A.width ≤ w := by
    intro A hA hc
    by_contra hw
    push Not at hw
    exact hiBad (mem_union_left _ (mem_biUnion.mpr ⟨A, mem_filter.mpr
      ⟨List.mem_toFinset.mpr hA, hw⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩))
  refine hLW.not_mem_restricted_of_rigid H hclash hsat hk2 (fun A σ hp hA hmem => ?_) hLw _ href
    H.empty_mem
  by_contra hno
  exact hiBad (mem_union_right _ (mem_biUnion.mpr ⟨(A, σ), mem_filter.mpr ⟨hp, hA⟩,
    mem_filter.mpr ⟨mem_univ _, hmem, hno⟩⟩))

/-! ### Cut expansion avoiding a set of variables -/

omit [DecidableEq ι] in
/-- **Crossing constraints that miss `X`.** On a system where every variable is read by at most `6`
constraints, removing the constraints that read a variable of `X` loses at most `6 |X|` of the
constraints crossing `W`. -/
theorem card_cross_le_avoiding (T : ParityBoard n ι)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (W X : Finset (Fin n)) :
    (univ.filter fun u => (vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W).card ≤
      (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
        Disjoint (vars T u) X).card + 6 * X.card := by
  classical
  have hsub : (univ.filter fun u => (vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ⊆
      (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
        Disjoint (vars T u) X) ∪ X.biUnion fun p => univ.filter fun u => p ∈ vars T u := by
    intro u hu
    by_cases hd : Disjoint (vars T u) X
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2, hd⟩)
    · obtain ⟨p, hpu, hpX⟩ := not_disjoint_iff.mp hd
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hpX, mem_filter.mpr ⟨mem_univ _, hpu⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  calc (X.biUnion fun p => univ.filter fun u => p ∈ vars T u).card
      ≤ ∑ p ∈ X, (univ.filter fun u => p ∈ vars T u).card := card_biUnion_le
    _ ≤ ∑ _p ∈ X, 6 := sum_le_sum fun p _ => hdeg p
    _ = 6 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

end XorRigidity

end Redundancy
