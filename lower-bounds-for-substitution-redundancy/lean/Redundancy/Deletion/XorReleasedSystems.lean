import Redundancy.Deletion.XorReleased
import Redundancy.Deletion.FreedVariableSystems
import Redundancy.Bridge.XorLowerBounds

/-!
# Released variables on random 3-XOR systems

The lower bounds of `XorReleased.lean` for DBC⁻ and DRAT⁻ refutations on clauses, with high
probability over the random 3-XOR model (`xorReleaseRAT_whp`). Serves Theorem 5 (supporting form
for DBC⁻ and DRAT⁻).
-/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-- **Outside `whpBad L M` the sample is good at level `L`**, and outside the three extra
events. -/
theorem goodSampleL_of_not_mem_whpBad {L M : ℕ} (hM1 : 1 ≤ M) (hMd : 1000000 * L ≤ M)
    {ω : Sample (tkA * M)} (hω : ω ∉ whpBad L M) :
    GoodSampleL L M ω ∧ ω ∉ kerExBad M ∧ ω ∉ lightBad (tkA * M) retrG (M / 800) ∧
      ω ∉ LightPartialBad (tkA * M) lpG (M / 250) := by
  classical
  simp only [whpBad, Finset.mem_union, not_or] at hω
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hω
  have hdel : DelOK ω L := by
    by_contra h
    exact h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hNM : 9 * M ≤ tkA * M := by unfold tkA; omega
  have htk : TKOK ω L (21 * M + 1) :=
    (tkOK_of_not_mem_kerExBad h7).mono (by unfold kerExL; omega) (by omega)
  refine ⟨⟨hM1, by omega, by omega, by omega, by omega, noExcessUpTo_of_not_mem h1,
    expOK_of_not_mem h2, hdel, htk, ?_, ?_, ?_⟩, h7, h8, h9⟩
  · by_contra h
    exact h4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · by_contra h
    exact h5 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · intro π hπ
    by_contra h
    exact h6 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel, π, by omega, hπ⟩)

/-- **The system facts for every charge vector with an odd dependency**, on a good sample at
level `L`. -/
theorem GoodSampleL.systemProps {L M : ℕ} {ω : Sample (tkA * M)} (hg : GoodSampleL L M ω)
    (χ : Kept ω → Bool) {m : ℕ} (e : Fin m ≃ Kept ω) {D : Finset (Fin m)}
    (hD : OddDependency (reindex (keptBoard ω χ) e) D) :
    SRBoardProps (reindex (keptBoard ω χ) e) D := by
  obtain ⟨χ₀, D₀, hall⟩ := hg.exists_board
  obtain ⟨-, hK, ht3, hU, hdeg, hG, hLS, hm, hLB, hcut', hUl, hX9, hA⟩ := hall m e
  exact ⟨hD, hK, ht3, hU, hdeg, hG, hLS, hm, hLB, hcut', hUl, hX9, hA⟩

end RandomXor

end Redundancy

namespace Redundancy

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR

open Finset Filter

variable {n : ℕ}

/-- On a system with `PRFacts` and `n ≥ 2^545`, every variable lies in some equation. -/
theorem occurs_of_prFacts {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) : ∀ p, ∃ u, p ∈ vars T u := by
  classical
  obtain ⟨-, hU, -⟩ := hF
  have h30 : tkA ≤ n := by
    obtain ⟨E, hE⟩ : ∃ E, E = 545 := ⟨_, rfl⟩
    rw [← hE] at hn
    exact le_trans (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 30 ≤ E by omega)) hn
  have ht1 : 1 ≤ n / tkA :=
    (Nat.le_div_iff_mul_le (by unfold tkA; positivity)).mpr (by omega)
  intro p
  obtain ⟨u, hu⟩ := hU {p} (singleton_nonempty p) (by simpa using ht1)
  refine ⟨u, ?_⟩
  by_contra hp
  rw [inter_singleton_of_notMem hp, card_empty] at hu
  exact absurd hu (by norm_num)

/-- The one-literal class of BC and RAT. -/
theorem idOrConst_of_wcls {R : Rule} (hR : R = .BC ∨ R = .RAT) {A : Pattern n}
    {σ : LitSubst n} (h : wcls R A σ) : IdOrConst σ := by
  rcases hR with rfl | rfl <;> exact h

/-- **DBC⁻ / DRAT⁻ with released variables on a parity system.** -/
theorem bussThapen_xorRelease_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) (R : Rule) (hR : R = .BC ∨ R = .RAT)
    (E : List (DStep n)) (hE : DRefutation R (cnfOf (board T)) E) (X : Finset (Fin n))
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ X, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (19 * X.card) (addCount E) := by
  classical
  obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_of_dRefutation_track R E hE
  have hD : ∀ Q ∈ D', ∃ x ∈ X, x ∈ Q.support := by
    intro Q hQ
    have hQ' := h4 hQ
    unfold inputDeleted at hQ'
    obtain ⟨hQb, hdel⟩ := mem_filter.mp hQ'
    have hC : clauseOf Q ∈ delInput (cnfOf (board T)) E := by
      unfold delInput
      exact mem_filter.mpr ⟨mem_image.mpr ⟨Q, hQb, rfl⟩, hdel⟩
    obtain ⟨x, hx, hxC⟩ := hX _ hC
    rw [cvars_clauseOf_support] at hxC
    exact ⟨x, hx, hxC⟩
  have hfl := xorRelease_lowerBound_of_facts hn hF X (fun A σ h => idOrConst_of_wcls hR h) h1 hD h2
  have hcl := card_xorClosure_le T hF.2.2.1 (occurs_of_prFacts hn hF) X
  calc 2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (xorClosure T X).card L'.length := hfl
    _ ≤ 2 * blowR 24 (19 * X.card) (addCount E) := Nat.mul_le_mul_left _
        ((blowR_mono_left 24 _ hcl).trans (blowR_mono_right 24 _ h3))

/-- **DBC⁻ / DRAT⁻ with at most `d` deleted input clauses on a parity system.** -/
theorem bussThapen_xorDel_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) (R : Rule) (hR : R = .BC ∨ R = .RAT)
    (E : List (DStep n)) (hE : DRefutation R (cnfOf (board T)) E) (d : ℕ)
    (hd : (delInput (cnfOf (board T)) E).card ≤ d) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (19 * d) (addCount E) := by
  classical
  -- one variable of each deleted clause (the clauses of a system are nonempty)
  have hne : ∀ C ∈ delInput (cnfOf (board T)) E, (cvars C).Nonempty := by
    intro C hC
    unfold delInput at hC
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    rw [cvars_clauseOf_support]
    obtain ⟨u, B, -, rfl⟩ := mem_board.mp hQ
    exact ⟨B.i, by rw [Blocker.toPattern_support]; simp⟩
  set X := (delInput (cnfOf (board T)) E).attach.image fun C => (hne C.1 C.2).choose with hXd
  have hXc : X.card ≤ d := card_image_le.trans (card_attach.le.trans hd)
  have h := bussThapen_xorRelease_lowerBound hn hF R hR E hE X fun C hC =>
    ⟨(hne C hC).choose, mem_image.mpr ⟨⟨C, hC⟩, mem_attach _ _, rfl⟩, (hne C hC).choose_spec⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ (Nat.mul_le_mul_left _ hXc)))

/-- **The released-variable lower bound for DBC⁻ / DRAT⁻ as a property of a sample**: for every
right-hand side making the system unsatisfiable, every DBC⁻ or DRAT⁻ refutation with deletion
whose deleted input clauses all contain a variable of a set `X` makes `s` additions with
`2^b ≤ 2 · blowR 24 (19|X|) s`; and one deleting at most `d` input clauses has
`2^b ≤ 2 · blowR 24 (19 d) s`. -/
def XorReleaseRATSample (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
    (∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
      ∀ R : Rule, (R = .BC ∨ R = .RAT) → ∀ E : List (DStep (N * 3)),
        DRefutation R (layeredXor ω rhs e).cnf E →
          (∀ X : Finset (Fin (N * 3)),
            (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ X, x ∈ cvars C) →
              2 ^ b ≤ 2 * blowR 24 (19 * X.card) (addCount E)) ∧
          ∀ d : ℕ, (delInput (layeredXor ω rhs e).cnf E).card ≤ d →
              2 ^ b ≤ 2 * blowR 24 (19 * d) (addCount E)

theorem xorReleaseRATSample_of_good {L M : ℕ} {ω : Sample (tkA * M)}
    (hg : GoodSampleL L M ω) (hM : 2 ^ 545 ≤ M) :
    XorReleaseRATSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω := by
  intro rhs m e hunsat R hR E hE
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  rw [layeredXor_eq] at hunsat hE ⊢
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
  have hF := PRFacts.of_systemProps (hg.systemProps (fun u => !rhs u) e hD)
  rw [← cnfOf_board] at hE ⊢
  exact ⟨fun X hX => bussThapen_xorRelease_lowerBound (hM.trans hMn) hF R hR E hE X hX,
    fun d hd => bussThapen_xorDel_lowerBound (hM.trans hMn) hF R hR E hE d hd⟩

open Classical in
/-- **With high probability** (the `ε`-mass of the bad samples, as in
the PR⁻ lower bound), the layered 3-XOR sample has `XorReleaseRATSample` at exponent
`⌊n / 2^545⌋`, `n = 3 · 2^30 · M`. -/
theorem xorReleaseRAT_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        XorReleaseRATSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω).card : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈(8 * 108 ^ 4 : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  have hLε : (8 * 108 ^ 4 : ℝ) / ε ≤ L := by rw [hL]; exact Nat.le_ceil _
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdel : 4 * 108 ^ 4 / ((L : ℝ) + 1) ≤ ε / 2 := by
    have h1 : (8 * 108 ^ 4 : ℝ) ≤ L * ε := (div_le_iff₀ hε).mp hLε
    rw [div_le_iff₀ hL1]
    nlinarith
  filter_upwards [eventually_card_whpBad L (ε := ε / 16) (by positivity),
    eventually_ge_atTop (2 ^ 545)] with M hM hMs
  obtain ⟨⟨hM1, hMd, -⟩, hc⟩ := hM
  set P : Sample (tkA * M) → Prop :=
    fun ω => XorReleaseRATSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2
      (xorReleaseRATSample_of_good (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1 hMs)
  have h1 : ((univ.filter fun ω : Sample (tkA * M) => ¬ P ω).card : ℝ) ≤
      ((whpBad L M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Sample (tkA * M)))) P
  rw [Finset.card_univ, card_sample] at htot
  have htot' : ((univ.filter fun ω : Sample (tkA * M) => P ω).card : ℝ) +
      ((univ.filter fun ω : Sample (tkA * M) => ¬ P ω).card : ℝ) =
      (((tkA * M) * 3).factorial : ℝ) ^ 6 := by
    exact_mod_cast htot
  have hF : (0 : ℝ) ≤ (((tkA * M) * 3).factorial : ℝ) ^ 6 := by positivity
  have h2 : (4 * 108 ^ 4 / ((L : ℝ) + 1) + 8 * (ε / 16)) *
      (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤ ε * (((tkA * M) * 3).factorial : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith) hF
  linarith

end Systems

end Redundancy
