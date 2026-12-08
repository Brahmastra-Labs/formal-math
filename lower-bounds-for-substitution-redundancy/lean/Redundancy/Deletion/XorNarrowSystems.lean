import Redundancy.Deletion.XorNarrow
import Redundancy.Xor.KernelClosureExpansion

/-!
# Narrow witnesses and deleted input clauses

The lower bounds with narrow witnesses when the deleted input clauses meet a small set of
variables or are few, with high probability over the random 3-XOR model (`xorNarrowDel_whp`).
Serves Theorem 5 (supporting form with narrow witnesses).
-/

namespace Redundancy

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR XorNarrow

open Finset Filter

variable {n : ℕ}

theorem eight_mul_div_le (n : ℕ) : 8 * (n / 2 ^ 197) ≤ n / tkA := by
  have h1 : n / 2 ^ 197 ≤ n / 2 ^ 33 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by positivity)
  have h2 : 8 * (n / 2 ^ 33) ≤ n / tkA := by
    unfold tkA
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h := Nat.div_mul_le_self n (2 ^ 33)
    have e : (2 : ℕ) ^ 33 = 8 * 2 ^ 30 := by norm_num
    rw [e] at h ⊢
    calc 8 * (n / (8 * 2 ^ 30)) * 2 ^ 30 = n / (8 * 2 ^ 30) * (8 * 2 ^ 30) := by ring
      _ ≤ n := h
  omega

/-- **Narrow witnesses, released variables, minimum degree five.** On a parity system with
`PRFacts`, `n ≥ 2^545` and every variable in at least five equations: every refutation with
witnesses of domain `≤ r ≤ n/2^197` whose deleted input clauses meet a set `X` of at most
`n/2^197` variables has `2^{⌊n/2^545⌋} ≤ 2 · blowR 24 (3|X|) s`. -/
theorem bussThapen_xorNarrowRelease_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset
    (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {r : ℕ} (hr : r ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferencePRDom r) (cnfOf (board T)) (cnfOf (board T)) E)
    (X : Finset (Fin n)) (hXc : X.card ≤ n / 2 ^ 197)
    (hX : ∀ C ∈ delInput (cnfOf (board T)) E, ∃ x ∈ X, x ∈ cvars C) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (3 * X.card) (addCount E) := by
  classical
  have hF' := hF
  obtain ⟨-, -, hdeg, hG, -, -, -, -⟩ := hF'
  have h8 := eight_mul_div_le n
  obtain ⟨Y, hXY, hY, hYc⟩ := XorKernel.exists_small_kernelClosure (vars T)
    (R := 2 * (7 * (3 * (n / tkA) + 8))) (fun u => (card_vars T u).le) hlo hdeg hG X r
    (by omega)
  have h := bussThapen_xorReleaseAsg_lowerBound hn hF hr E hE Y hY fun C hC => by
    obtain ⟨x, hx, hxC⟩ := hX C hC
    exact ⟨x, hXY hx, hxC⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ hYc))

/-- **Narrow witnesses, at most `d` deleted input clauses.** -/
theorem bussThapen_xorNarrowDel_lowerBound {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {r : ℕ} (hr : r ≤ n / 2 ^ 197)
    (E : List (DStep n))
    (hE : DRefutationOf (InferencePRDom r) (cnfOf (board T)) (cnfOf (board T)) E) {d : ℕ}
    (hd : (delInput (cnfOf (board T)) E).card ≤ d) (hdn : d ≤ n / 2 ^ 197) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (3 * d) (addCount E) := by
  classical
  have hne : ∀ C ∈ delInput (cnfOf (board T)) E, (cvars C).Nonempty := by
    intro C hC
    unfold delInput at hC
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    rw [cvars_clauseOf_support]
    obtain ⟨u, B, -, rfl⟩ := mem_board.mp hQ
    exact ⟨B.i, by rw [Blocker.toPattern_support]; simp⟩
  set X := (delInput (cnfOf (board T)) E).attach.image fun C => (hne C.1 C.2).choose with hXd
  have hXc : X.card ≤ d := card_image_le.trans (card_attach.le.trans hd)
  have h := bussThapen_xorNarrowRelease_lowerBound hn hF hlo hr E hE X (hXc.trans hdn) fun C hC =>
    ⟨(hne C hC).choose, mem_image.mpr ⟨⟨C, hC⟩, mem_attach _ _, rfl⟩, (hne C hC).choose_spec⟩
  exact h.trans (Nat.mul_le_mul_left _ (blowR_mono_left 24 _ (Nat.mul_le_mul_left _ hXc)))

/-- **The narrow-witness deletion lower bounds as a property of a sample.** -/
def XorNarrowDelSample (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
    (∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
      ∀ r : ℕ, r ≤ N * 3 / 2 ^ 197 → ∀ E : List (DStep (N * 3)),
        DRefutationOf (InferencePRDom r) (layeredXor ω rhs e).cnf (layeredXor ω rhs e).cnf E →
          (∀ X : Finset (Fin (N * 3)), X.card ≤ N * 3 / 2 ^ 197 →
            (∀ C ∈ delInput (layeredXor ω rhs e).cnf E, ∃ x ∈ X, x ∈ cvars C) →
              2 ^ b ≤ 2 * blowR 24 (3 * X.card) (addCount E)) ∧
          ∀ d : ℕ, (delInput (layeredXor ω rhs e).cnf E).card ≤ d → d ≤ N * 3 / 2 ^ 197 →
              2 ^ b ≤ 2 * blowR 24 (3 * d) (addCount E)

theorem xorNarrowDelSample_of_good {L M : ℕ} {ω : Sample (tkA * M)}
    (hg : GoodSampleL L M ω) (hM : 2 ^ 545 ≤ M) :
    XorNarrowDelSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω := by
  classical
  intro rhs m e hunsat r hr E hE
  have hMn : M ≤ tkA * M * 3 := by unfold tkA; omega
  have hx : NoExcess ω := hg.2.2.2.2.2.1.noExcess (by norm_num)
  rw [layeredXor_eq] at hunsat hE ⊢
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
  have hF := PRFacts.of_systemProps (hg.systemProps (fun u => !rhs u) e hD)
  have hlo : ∀ p, 5 ≤ (univ.filter fun u =>
      p ∈ vars (reindex (keptBoard ω fun u => !rhs u) e) u).card := by
    intro p
    have h5 := five_le_card_readers hx (fun u => !rhs u) p
    have hc : (univ.filter fun u => p ∈ vars (reindex (keptBoard ω fun u => !rhs u) e) u).card =
        (univ.filter fun u : Kept ω => p ∈ vars (keptBoard ω fun u => !rhs u) u).card :=
      card_equiv e fun u => by simp [vars, reindex]
    rw [hc]; exact h5
  rw [← cnfOf_board] at hE ⊢
  exact ⟨fun X hXc hX => bussThapen_xorNarrowRelease_lowerBound (hM.trans hMn) hF hlo hr E hE X hXc
      hX,
    fun d hd hdn => bussThapen_xorNarrowDel_lowerBound (hM.trans hMn) hF hlo hr E hE hd hdn⟩

open Classical in
/-- **With high probability** the layered sample has `XorNarrowDelSample` at exponent
`⌊n / 2^545⌋`. -/
theorem xorNarrowDel_whp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Sample (tkA * M) =>
        XorNarrowDelSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω).card : ℝ) := by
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
    fun ω => XorNarrowDelSample (tkA * M) (tkA * M * 3 / 2 ^ 545) ω with hP
  have hsub : (univ.filter fun ω : Sample (tkA * M) => ¬ P ω) ⊆ whpBad L M := by
    intro ω hω
    by_contra hcon
    exact (mem_filter.mp hω).2
      (xorNarrowDelSample_of_good (goodSampleL_of_not_mem_whpBad hM1 hMd hcon).1 hMs)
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
