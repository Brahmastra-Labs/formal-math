import Redundancy.OtherSystems.BCRestrictions
import Redundancy.Cnf.SafeRestrictions

/-!
# BC⁻ and RAT⁻ size lower bounds with restrictions of small support

Restrictions of small support conditioned on no restricted pure literal and on relative expansion of
blocks, and the resulting size lower bound. Used for
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## The generic BC⁻ / RAT⁻ lower bound with small restrictions

* **Blocks.** The block of `x` is `K_x = crit_x ∧ (clauses through x)`; it reads `nbhd F x`.
  `bdryB F X` is the set of variables lying in exactly one `nbhd F x`, `x ∈ X`.
  `BlockRelExpanderOn F ρ 𝒳 c`: every test set `X ∈ 𝒳` of centres has
  `|X| ≤ c · |bdryB F X \ supp ρ|` (block-level relative expansion outside `supp ρ`). The test
  family `𝒳` is a parameter (for instance the connected centre sets up to some radius), so
  the Duplicator chooses which sets it needs.
* **The bad events** (`blockBad`, `qBlock`). "`X` loses its block boundary" is the random choice
  event
  `c · |bdryB F X \ sel| < |X|`; it is increasing in the random choice set. Its probability `qBlock`
  is **not** bounded here: the arity-3 counting of does
  not apply to blocks of arity up to `1 + 3Δ`, and the needed unrestricted block expansion is
  exactly the Duplicator's own expansion input. So the block events enter through an explicit
  hypothesis: each has probability `≤ 1/2` and their total is `≤ β_B`.
* **Harris–Kleitman for three decreasing families** (`harris_two`, `noBad_ge`). Sparse random
  choices
  (: proportion `≥ exp(-2 m 2^{11 s} p²)`), no `litBad` (each `≤ 4 p²`, `card_litBad_le`,
  total `≤ 8 n p²`) and no `blockBad` (total `≤ β_B`) together have proportion
  `≥ exp(-y)`, `y = 2 (m 2^{11 s} p² + 8 n p² + β_B)`.

**The lower bound as a function of `n`.** Take `m ≤ Δ n`, `p = 2^{-a}` and let `B = 8 (Δ 2^{11 s} +
8)`.
The conditions hold (with `β_B ≤ n p²`, say) as soon as `p ≈ w / (2 B n)`, giving support
`K ≈ 2 n p ≈ w / B` and spread `b ≈ p w / 4 ≈ w² / (8 B n)`. With the Duplicator's
`k ≈ n / 2^{380}` and `w ≈ k / 3`, `K ≈ w / B ≤ k / C` for `C ≤ 3B`, and
`b ≈ n / (72 B · 2^{760})`. At `Δ = 18` (`P = 9`), `s = 16` (`16 · 54² ≤ 2^{16}`),
`B = 8 (18 · 2^{176} + 8) ≈ 2^{183.2}`, so the lower bound is `2^{b - 1}` with `b ≈ n / 2^{950}`:
linear in `n` (and `p ≈ 2^{-566}`, far below the requirement `p ≤ 2^{-6s} = 2^{-96}`). -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Sparse SafeRestrictions

variable {n : ℕ}

/-! ### Blocks and block-level relative expansion -/

/-! ### Harris–Kleitman for the conditioning -/

/-- **Two decreasing families are positively correlated.** -/
theorem harris_two {a : ℕ} (P Q : Finset (Fin n × Fin a) → Prop) [DecidablePred P]
    [DecidablePred Q]
    (hP : ∀ u v : Finset (Fin n × Fin a), v ⊆ u → P u → P v)
    (hQ : ∀ u v : Finset (Fin n × Fin a), v ⊆ u → Q u → Q v) :
    (((univ : Finset (Finset (Fin n × Fin a))).filter P).card : ℝ) / 2 ^ (n * a) *
      ((((univ : Finset (Finset (Fin n × Fin a))).filter Q).card : ℝ) / 2 ^ (n * a)) ≤
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => P u ∧ Q u).card : ℝ) /
        2 ^ (n * a) := by
  have hcard : Fintype.card (Fin n × Fin a) = n * a := by simp
  have hH := harris_prod (α := Fin n × Fin a) (κ := Bool) (fun κ u => if κ then P u else Q u)
    (fun κ u v hvu h => by cases κ <;> simp_all <;> first | exact hQ u v hvu h | exact hP u v hvu h)
    univ
  rw [hcard] at hH
  simp only [Fintype.prod_bool, if_true, Bool.false_eq_true, if_false] at hH
  refine hH.trans (le_of_eq ?_)
  congr 3
  ext u
  simp only [mem_filter, mem_univ, true_and, Bool.forall_bool, if_true, Bool.false_eq_true,
    if_false]
  tauto

/-- **Avoiding a family of increasing events.** If each has probability `≤ 1/2` and the total is
`≤ β`, all are avoided with probability `≥ exp(-2β)`. -/
theorem noBad_ge {a : ℕ} {κ : Type*} [DecidableEq κ] (B : κ → Finset (Fin n × Fin a) → Prop)
    [∀ j, DecidablePred (B j)]
    (hB : ∀ j, ∀ u v : Finset (Fin n × Fin a), u ⊆ v → B j u → B j v) (𝒦 : Finset κ)
    (hhalf : ∀ j ∈ 𝒦, (((univ : Finset (Finset (Fin n × Fin a))).filter (B j)).card : ℝ) /
      2 ^ (n * a) ≤ 1 / 2) {β : ℝ}
    (hsum : ∑ j ∈ 𝒦, (((univ : Finset (Finset (Fin n × Fin a))).filter (B j)).card : ℝ) /
      2 ^ (n * a) ≤ β) :
    Real.exp (-(2 * β)) ≤
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => ∀ j ∈ 𝒦, ¬ B j u).card : ℝ) /
        2 ^ (n * a) := by
  have hcard : Fintype.card (Fin n × Fin a) = n * a := by simp
  have hH := harris_prod (α := Fin n × Fin a) (fun j u => ¬ B j u)
    (fun j u v hvu hu hv => hu (hB j v u hvu hv)) 𝒦
  rw [hcard] at hH
  refine le_trans ?_ hH
  set pB : κ → ℝ := fun j =>
    (((univ : Finset (Finset (Fin n × Fin a))).filter (B j)).card : ℝ) / 2 ^ (n * a)
  have hfac : ∀ j ∈ 𝒦, Real.exp (-(2 * pB j)) ≤
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => ¬ B j u).card : ℝ) /
        2 ^ (n * a) := by
    intro j hj
    rw [one_sub_prop_eq (B j)]
    exact exp_neg_two_mul_le (by positivity) (hhalf j hj)
  calc Real.exp (-(2 * β)) ≤ Real.exp (-(2 * ∑ j ∈ 𝒦, pB j)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ∏ j ∈ 𝒦, Real.exp (-(2 * pB j)) := by
        rw [← Real.exp_sum]; congr 1; rw [mul_sum, ← sum_neg_distrib]
    _ ≤ _ := prod_le_prod (fun j _ => (Real.exp_pos _).le) hfac

/-- **No literal is made pure**, with probability `≥ exp(-16 n p²)`. -/
theorem noLitBad_ge {F : Finset (Pattern n)} {Δ R a : ℕ} (hF : CNF3SparseD F Δ R)
    (hocc : Occ2 F) (ha2 : 2 ≤ a) :
    Real.exp (-(2 * (8 * n * ((1 / 2 : ℝ) ^ a) ^ 2))) ≤
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u =>
        ∀ xb ∈ (univ : Finset (Fin n × Bool)), ¬ litBad F xb u).card : ℝ) / 2 ^ (n * a) := by
  have hq2 : ((1 / 2 : ℝ) ^ a) ^ 2 ≤ 1 / 16 := by
    have h1 : (1 / 2 : ℝ) ^ a ≤ 1 / 4 :=
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
        _ = 1 / 4 := by norm_num
    have : (0 : ℝ) ≤ (1 / 2) ^ a := by positivity
    nlinarith
  have hhalf : ∀ xb ∈ (univ : Finset (Fin n × Bool)),
      (((univ : Finset (Finset (Fin n × Fin a))).filter (litBad F xb)).card : ℝ) /
        2 ^ (n * a) ≤ 1 / 2 := fun xb _ =>
    (card_litBad_le hF xb (hocc xb)).trans (by linarith)
  have hsum : ∑ xb ∈ (univ : Finset (Fin n × Bool)),
      (((univ : Finset (Finset (Fin n × Fin a))).filter (litBad F xb)).card : ℝ) /
        2 ^ (n * a) ≤ 8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 := by
    calc ∑ xb ∈ (univ : Finset (Fin n × Bool)),
        (((univ : Finset (Finset (Fin n × Fin a))).filter (litBad F xb)).card : ℝ) /
          2 ^ (n * a) ≤ ∑ _xb ∈ (univ : Finset (Fin n × Bool)), 4 * ((1 / 2 : ℝ) ^ a) ^ 2 :=
          sum_le_sum fun xb _ => card_litBad_le hF xb (hocc xb)
      _ = 8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul]
          push_cast; ring
  convert noBad_ge (fun xb => litBad F xb) (fun xb u v huv h => litBad_mono F xb u v huv h) univ
    hhalf hsum using 4
  ext u; simp

/-! ### The restrictions -/

/-- **Small-support restrictions conditioned on any family of increasing support events.**
The events `Pv j` (`j ∈ 𝒦`) are properties of the support, increasing in it; each has random choice
probability `≤ 1/2` and their total is `≤ β_B`. The restrictions avoid all of them. -/
theorem bcSafeRestrictionsGen {F : Finset (Pattern n)} {Δ R w b a s K : ℕ}
    (hF : CNF3SparseD F Δ R) (hΔ : 1 ≤ Δ) (hocc : Occ2 F) (hs : 16 * (3 * Δ) ^ 2 ≤ 2 ^ s)
    (ha : 6 * s ≤ a) {κ : Type*} [DecidableEq κ] (Pv : κ → Finset (Fin n) → Prop)
    [∀ j, DecidablePred (Pv j)] (hPv : ∀ j S S', S ⊆ S' → Pv j S → Pv j S') (𝒳 : Finset κ)
    {βB : ℝ}
    (hXhalf : ∀ X ∈ 𝒳, (((univ : Finset (Finset (Fin n × Fin a))).filter
      fun u => Pv X (sel u)).card : ℝ) / 2 ^ (n * a) ≤ 1 / 2)
    (hXsum : ∑ X ∈ 𝒳, (((univ : Finset (Finset (Fin n × Fin a))).filter
      fun u => Pv X (sel u)).card : ℝ) / 2 ^ (n * a) ≤ βB)
    (hy : 2 * (F.card * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2) +
      (8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 + βB)) ≤ (1 / 2 : ℝ) ^ a * (w + 1) / 4)
    (hb : 4 * b * 2 ^ a ≤ w + 1)
    (hK : (n : ℝ) * (1 / 2 : ℝ) ^ a + 2 * (F.card * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2) +
      (8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 + βB)) ≤ (K : ℝ) / 2) :
    ∃ (N : ℕ) (ρ : Fin N → Pattern n), 0 < N ∧ (∀ i, RelExpanderF F (ρ i) R 7) ∧
      (∀ i, (ρ i).support.card ≤ K) ∧ (∀ i, NoPureUnder F (ρ i)) ∧
      (∀ i, ∀ X ∈ 𝒳, ¬ Pv X (ρ i).support) ∧
      ∀ A : Pattern n, w < A.width → 2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ 2 * N :=
          by
  set T := cnfBoard F hF.supp3 with hT
  set q : ℝ := (1 / 2 : ℝ) ^ a with hq
  set C : ℝ := 2 ^ (11 * s) * q ^ 2 with hC
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hs
      have : 1 ≤ (3 * Δ) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    · exact h
  have ha2 : 2 ≤ a := by omega
  have hq2 : q ^ 2 ≤ 1 / 16 := by
    have : q ≤ 1 / 4 := by
      rw [hq]
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
        _ = 1 / 4 := by norm_num
    have : 0 ≤ q := by positivity
    nlinarith
  -- the three families
  set S1 := sparseCoins T R a with hS1
  have hS1ge : Real.exp (-(2 * (F.card * C))) ≤
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => u ∈ S1).card : ℝ) /
        2 ^ (n * a) := by
    have h := sparseCoins_ge2 T hΔ hF.board_deg hF.board_exp hF.board_ls hs ha (R := R)
    rw [fintype_card_clauses] at h
    convert h using 4
    ext u; simp [hS1]
  have hLge : Real.exp (-(2 * (8 * n * q ^ 2))) ≤
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u =>
        ∀ xb ∈ (univ : Finset (Fin n × Bool)), ¬ litBad F xb u).card : ℝ) / 2 ^ (n * a) :=
    noLitBad_ge hF hocc ha2
  have hXge : Real.exp (-(2 * βB)) ≤
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u =>
        ∀ X ∈ 𝒳, ¬ Pv X (sel u)).card : ℝ) / 2 ^ (n * a) :=
    noBad_ge (a := a) (fun X u => Pv X (sel u))
        (fun X u v huv h => hPv X _ _ (sel_mono huv) h) 𝒳 hXhalf hXsum
  -- combine
  set Sp := (univ : Finset (Finset (Fin n × Fin a))).filter fun u => u ∈ S1 ∧
    ((∀ xb ∈ (univ : Finset (Fin n × Bool)), ¬ litBad F xb u) ∧ ∀ X ∈ 𝒳, ¬ Pv X (sel u))
    with hSp
  set y : ℝ := 2 * (F.card * C + (8 * n * q ^ 2 + βB)) with hydef
  have hd1 : ∀ u v : Finset (Fin n × Fin a), v ⊆ u → u ∈ S1 → v ∈ S1 := by
    intro u v hvu hu
    refine mem_filter.mpr ⟨mem_univ _, fun K hK hv => (mem_filter.mp hu).2 K hK ?_⟩
    unfold Violates at hv ⊢
    have : (bdry T K \ sel u).card ≤ (bdry T K \ sel v).card :=
      card_le_card (sdiff_subset_sdiff le_rfl (sel_mono hvu))
    calc 7 * (bdry T K \ sel u).card ≤ 7 * (bdry T K \ sel v).card := Nat.mul_le_mul_left _ this
      _ < K.card := hv
  have hd2 : ∀ u v : Finset (Fin n × Fin a), v ⊆ u →
      (∀ xb ∈ (univ : Finset (Fin n × Bool)), ¬ litBad F xb u) →
      ∀ xb ∈ (univ : Finset (Fin n × Bool)), ¬ litBad F xb v :=
    fun u v hvu h xb hxb hv => h xb hxb (litBad_mono F xb v u hvu hv)
  have hd3 : ∀ u v : Finset (Fin n × Fin a), v ⊆ u → (∀ X ∈ 𝒳, ¬ Pv X (sel u)) →
      ∀ X ∈ 𝒳, ¬ Pv X (sel v) :=
    fun u v hvu h X hX hv => h X hX (hPv X _ _ (sel_mono hvu) hv)
  have h23 := harris_two _ _ hd2 hd3
  have h123 := harris_two (fun u => u ∈ S1) (fun u =>
    (∀ xb ∈ (univ : Finset (Fin n × Bool)), ¬ litBad F xb u) ∧ ∀ X ∈ 𝒳, ¬ Pv X (sel u))
    hd1 (fun u v hvu h => ⟨hd2 u v hvu h.1, hd3 u v hvu h.2⟩)
  have hSpge : Real.exp (-y) ≤ (Sp.card : ℝ) / 2 ^ (n * a) := by
    have e : Real.exp (-y) = Real.exp (-(2 * (F.card * C))) *
        (Real.exp (-(2 * (8 * n * q ^ 2))) * Real.exp (-(2 * βB))) := by
      rw [← Real.exp_add, ← Real.exp_add, hydef]; ring_nf
    rw [e]
    refine le_trans ?_ h123
    refine mul_le_mul hS1ge (le_trans (mul_le_mul hLge hXge (Real.exp_pos _).le
      (le_trans (Real.exp_pos _).le hLge)) h23) (by positivity)
      (le_trans (Real.exp_pos _).le hS1ge)
  -- the cut and the spread
  obtain ⟨hhalf, hΩpos⟩ := half_of_lower (K := K) Sp hSpge hK
  set Ω := Sp ×ˢ (univ : Finset (Fin n → Bool)) with hΩ
  set Ω' := Ω.filter fun ω => (sel ω.1).card ≤ K with hΩ'
  set e := Ω'.equivFin
  have hmemSp : ∀ i, (e.symm i).1.1 ∈ Sp := fun i =>
    (mem_product.mp (mem_filter.mp (e.symm i).2).1).1
  refine ⟨Ω'.card, fun i => rpat (e.symm i).1.1 (e.symm i).1.2, by omega, fun i => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_, fun A hA => ?_⟩
  · exact relExpanderF_rpat F hF.supp3 (mem_filter.mp (hmemSp i)).2.1 _
  · rw [support_rpat]
    exact (mem_filter.mp (e.symm i).2).2
  · intro x bb
    have hc := (mem_filter.mp (hmemSp i)).2.2.1 (x, bb) (mem_univ _)
    unfold litBad at hc
    push Not at hc
    obtain ⟨Q, hQ, hxQ, hy'⟩ := hc
    refine ⟨Q, hQ, hxQ, fun z hzQ hzx => ?_⟩
    rw [support_rpat]
    exact hy' z hzQ hzx
  · intro X hX
    have hc := (mem_filter.mp (hmemSp i)).2.2.2 X hX
    rw [support_rpat]
    exact hc
  · have hcard1 : ((univ : Finset (Fin Ω'.card)).filter fun i =>
        Compat (rpat (e.symm i).1.1 (e.symm i).1.2) A).card =
        (Ω'.filter fun ω => Compat (rpat ω.1 ω.2) A).card := by
      have h1 : ((univ : Finset (Fin Ω'.card)).filter fun i =>
          Compat (rpat (e.symm i).1.1 (e.symm i).1.2) A).card =
          ((univ : Finset Ω').filter fun x => Compat (rpat x.1.1 x.1.2) A).card :=
        card_equiv e.symm (fun i => by simp)
      rw [h1]
      refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
        (fun ω hω => ⟨⟨ω, (mem_filter.mp hω).1⟩, by simpa using (mem_filter.mp hω).2, rfl⟩)
      exact mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩
    rw [hcard1]
    have hsub : (Ω'.filter fun ω => Compat (rpat ω.1 ω.2) A) ⊆
        Ω.filter fun ω => Compat (rpat ω.1 ω.2) A := fun ω hω =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hω).1).1, (mem_filter.mp hω).2⟩
    have := two_pow_mul_card_compat_le_gen (w := w) (b := b) Sp hSpge hy hb A hA
    calc 2 ^ b * (Ω'.filter fun ω => Compat (rpat ω.1 ω.2) A).card
        ≤ 2 ^ b * (Ω.filter fun ω => Compat (rpat ω.1 ω.2) A).card :=
          Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ Ω.card := this
      _ ≤ 2 * Ω'.card := hhalf

/-! ### The generic lower bound -/

end Cnf

end Redundancy
