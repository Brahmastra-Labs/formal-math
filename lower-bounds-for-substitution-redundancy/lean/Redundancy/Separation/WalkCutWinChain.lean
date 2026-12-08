import Redundancy.Cnf.SafeRestrictions
import Redundancy.Cnf.SafeRestrictionsChain

/-!
# The PR⁻ lower bound with a windowed cut condition

The PR⁻ chain with the cut condition needed only below a threshold. Serves Proposition 10.
-/

/-! ## Where the cut condition is consumed, and how much of it is used

The cut clause of `PRFactsScaled` is consumed at exactly one place:
`relRigidConclusion_prMid`, with `W = supp ω` for a PR witness `ω` of middle width
(`t ≤ |ω| ≤ n - t`, any size, linear included) and `X = ball (28) Fix`. Only one consequence is
used there: **some** straddler of `W` avoids `X`, given `1200 |X| < min(|W|, n - |W|)`. In the
scaled chain also `1200 |X| ≤ t` (the rigidity budget `1200 · 19^{28} (K + 43 w) ≤ t`).

So the chain needs, for every `W` with `t ≤ |W| ≤ n - t`, only that the straddlers outnumber
`6 |X| ≤ t / 200`; a proportional bound `min(|W|, n - |W|) ≤ 200 · #crossing(W)` is needed only
when `200 · #crossing(W) ≤ t`. The size of `W` is **not** windowed (middle-width witnesses of
linear width do occur), but the *number of crossing constraints* is: a cut with more than `t/200`
crossing constraints is never a problem.

* `CutAvoid T t`: for `t ≤ |W| ≤ n - t` and `1200 |X| ≤ t`, `1200 |X| < min(|W|, n - |W|)`, some
  straddler of `W` avoids `X`.
* `cutAvoid_of_win`: on a system of degree at most six, it follows from the windowed deletion-free
  cut condition (`min(|W|, n - |W|) ≤ 200 · #crossing(W)` only when `200 · #crossing(W) ≤ t`).
* `relRigidConclusion_prMidW`, `relRigidConclusion_prMinusW`, `PRFactsScaledW`,
  `prMinus_lowerBound_of_facts_scaled2W`, `prMinus_lowerBound_sqrtW`, `sep_of_scaled2W`: the chain,
  copied
  with `CutAvoid` in place of the cut clause.
-/

namespace Redundancy

namespace WalkCutWin

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

/-- **The part of the cut condition the chain uses.** -/
def CutAvoid {ι : Type*} {n : ℕ} (T : ParityBoard n ι) (t : ℕ) : Prop :=
  ∀ W X : Finset (Fin n), t ≤ W.card → t ≤ n - W.card → 1200 * X.card ≤ t →
    1200 * X.card < min W.card (n - W.card) →
      ∃ u, ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧ Disjoint (vars T u) X

/-- **The windowed deletion-free cut condition gives `CutAvoid`** on a system of degree at most
six. -/
theorem cutAvoid_of_win {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) {t : ℕ}
    (h0 : ∀ W : Finset (Fin n), t ≤ W.card → t ≤ n - W.card →
      200 * (univ.filter fun u => (vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W).card ≤ t →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => (vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W).card) :
    CutAvoid T t := by
  classical
  intro W X h1 h2 hXt hXm
  set C := univ.filter fun u => (vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W
  set CX := univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
    Disjoint (vars T u) X
  have hsub : C ⊆ CX ∪ X.biUnion (fun x => univ.filter fun u => x ∈ vars T u) := by
    intro u hu
    rw [mem_filter] at hu
    by_cases hd : Disjoint (vars T u) X
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu.2, hd⟩)
    · rw [not_disjoint_iff] at hd
      obtain ⟨x, hxu, hxX⟩ := hd
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxX, mem_filter.mpr ⟨mem_univ _, hxu⟩⟩)
  have hb : (X.biUnion (fun x => univ.filter fun u => x ∈ vars T u)).card ≤ 6 * X.card := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ 6 fun x _ => hdeg x).trans ?_
    rw [smul_eq_mul, mul_comm]
  have hC := (card_le_card hsub).trans (card_union_le _ _)
  have hlt : 6 * X.card < C.card := by
    by_cases hc : 200 * C.card ≤ t
    · have : min W.card (n - W.card) ≤ 200 * C.card := h0 W h1 h2 hc
      omega
    · omega
  have hpos : CX.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hpos
  exact ⟨u, (mem_filter.mp hu).2⟩

/-- **The PR middle range at one restriction, from `CutAvoid`.** As
`relRigidConclusion_prMid`, with the threshold `1200 · 19^{4c} (|supp ρ| + (6c+1)|A|) ≤ t`. -/
theorem relRigidConclusion_prMidW {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {T : ParityBoard n ι} {ρ A : Pattern n} {R c k t : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 4 * c → 3 ≤ (bdry T K).card)
    (hcut : CutAvoid T t)
    (hkx : 3 * A.width + 2 ≤ k) (hRw : 2 * c * A.width + c * (A.width + 2) ≤ R)
    {ω : Pattern n} (ht1 : t ≤ ω.width) (ht2 : t ≤ n - ω.width)
    (hsmt : 1200 * (19 ^ (4 * c) * (ρ.support.card + (6 * c + 1) * A.width)) ≤ t)
    (hsmall : 1200 * (19 ^ (4 * c) * (ρ.support.card + (6 * c + 1) * A.width)) <
      min ω.width (n - ω.width)) :
    RelRigidConclusion T ρ c k A (LitSubst.ofPattern ω) := by
  classical
  obtain ⟨G, hG, hmax⟩ := exists_closure T ρ (ρ.support ∪ A.support) c R
  have hGc : G.card ≤ 2 * c * A.support.card := hG.card_le hR le_rfl
  have hAs := A.support_card_le_width
  have hGw : G.card ≤ 2 * c * A.width := hGc.trans (Nat.mul_le_mul_left _ hAs)
  have hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + 2) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card :=
    fun K hKs hKG hKne hKc => closure_max_lt hG hmax hKs hKG hKne (by omega)
  have hGk : G.card + c * (A.width + 2) ≤ c * k := by
    have : c * (3 * A.width + 2) ≤ c * k := Nat.mul_le_mul_left _ hkx
    nlinarith
  set Fix := ρ.support ∪ A.support ∪ G.biUnion (vars T) with hFix
  have hFixc : Fix.card ≤ ρ.support.card + (6 * c + 1) * A.width := by
    have h1 := card_union_le (ρ.support ∪ A.support) (G.biUnion (vars T))
    have h2 := card_union_le ρ.support A.support
    have h3 : (G.biUnion (vars T)).card ≤ 3 * G.card := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun u _ => card_vars T u, sum_const, smul_eq_mul, mul_comm]
    nlinarith
  set X := ball T (4 * c) Fix
  have hXc : X.card ≤ 19 ^ (4 * c) * (ρ.support.card + (6 * c + 1) * A.width) :=
    (card_ball_le hdeg Fix _).trans (Nat.mul_le_mul_left _ hFixc)
  have hW : ω.support.card = ω.width := (width_eq_card_support ω).symm
  have hX1 := Nat.mul_le_mul_left 1200 hXc
  obtain ⟨u₀, ⟨h1, h2⟩, hfar⟩ := hcut ω.support X (hW ▸ ht1) (hW ▸ ht2) (by omega)
    (by rw [hW]; omega)
  exact relRigidConclusion_of_far_straddler hR hk hA hGmax hGk hLB (by omega) h1 h2 hfar

/-- **PR rigidity at every restriction of small support, from `CutAvoid`.** As
`relRigidConclusion_prMinus`. -/
theorem relRigidConclusion_prMinusW {n m : ℕ} {T : ParityBoard n (Fin m)} {D : Finset (Fin m)}
    (hD : OddDependency T D) {t w : ℕ} (hU : HasUniqueNbr T t)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ K : Finset (Fin m), K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card)
    (hcut : CutAvoid T t)
    (hwt : w ≤ t) {ρ : Pattern n} (hR : RelExpander T ρ (2 * (7 * (3 * t + 8))) 7)
    (hρ : 1200 * (19 ^ 28 * (ρ.support.card + 43 * w)) ≤ t)
    {A : Pattern n} {σ : LitSubst n} (hσ : PRWidthAtMost n σ) (hA : A.width ≤ w)
    (hmem : RelMem T ρ 7 (3 * t + 8) A) : RelRigidConclusion T ρ 7 (3 * t + 8) A σ := by
  obtain ⟨ω, -, rfl⟩ := hσ
  have hk : 2 * (7 * (3 * t + 8)) ≤ 2 * (7 * (3 * t + 8)) := le_rfl
  by_cases h1 : ω.width ≤ t
  · exact RelRigid.of_restrictedRigid (restrictedRigid_movesAtMost T hU (w := w) (by omega)
      (S := fun _ σ => MovesAtMost t σ) fun _ _ h _ => h) hk (by omega) ρ hR A _
      ((movesAtMost_ofPattern ω).trans h1) hA hmem
  by_cases h2 : n ≤ ω.width + t
  · exact RelRigid.of_restrictedRigid (restrictedRigid_readsAtMost T hD (w := w) (r := t)
      (by omega) (S := fun _ σ => ReadsAtMost t σ) fun _ _ h _ => h) hk (by omega) ρ hR A _
      (readsAtMost_ofPattern h2) hA hmem
  have hle : 1200 * (19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width)) ≤
      1200 * (19 ^ 28 * (ρ.support.card + 43 * w)) := by
    norm_num
    nlinarith
  have hsm : 1200 * (19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width)) <
      min ω.width (n - ω.width) := by
    omega
  exact relRigidConclusion_prMidW hR (by omega) hmem hdeg (fun K hK hK4 => hLB K hK (by omega))
    hcut (by omega) (by omega) (t := t) (by omega) (by omega) (hle.trans hρ) hsm

/-- **The seven system facts at scale `t`, with `CutAvoid` as the cut clause.** -/
def PRFactsScaledW {n m : ℕ} (T : ParityBoard n (Fin m)) (D : Finset (Fin m)) (t : ℕ) : Prop :=
  OddDependency T D ∧ HasUniqueNbr T t ∧
    (∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) ∧
    (∀ E : Finset (Fin m), E.Nonempty → E.card ≤ 2 * (7 * (3 * t + 8)) →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card) ∧
    LocallySparse T 4 ∧
    (∀ K : Finset (Fin m), K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card) ∧
    CutAvoid T t

/-- **The PR⁻ size lower bound at any scale, from `PRFactsScaledW`.** -/
theorem prMinus_lowerBound_of_facts_scaled2W {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} {t w b a K : ℕ} (h : PRFactsScaledW T D t)
    (hp : ScaledParams2 m n t w b a K) :
    ∀ L : List (Pattern n), LineCheckedBy (fun _ σ => PRWidthAtMost n σ) (board T) L →
      RedundancyRefutes (board T) L → 2 ^ b ≤ 2 * L.length := by
  classical
  obtain ⟨hD, hU, hdeg, hG, hLS, hLB, hcut⟩ := h
  have hwt := hp.w_le
  obtain ⟨ha, hm, hb, hK, hsm⟩ := hp
  obtain ⟨N, ρ, hN, hexp, hsupp, hspread⟩ := smallSafeRestrictions2_six T hdeg hG hLS ha
    (by rwa [Fintype.card_fin]) hb (by rwa [Fintype.card_fin])
  have hspread' : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N := by
    intro A hA
    have h := hspread A hA
    rw [pow_succ] at h
    generalize 2 ^ b = P at h ⊢
    have e : P * 2 * (univ.filter fun i => Compat (ρ i) A).card =
        2 * (P * (univ.filter fun i => Compat (ρ i) A).card) := by ring
    omega
  have hpr : ∀ i (A : Pattern n) (σ : LitSubst n), PRWidthAtMost n σ → A.width ≤ w →
      RelMem T (ρ i) 7 (3 * t + 8) A → RelRigidConclusion T (ρ i) 7 (3 * t + 8) A σ :=
    fun i A σ hσ hA hmem => relRigidConclusion_prMinusW hD hU hdeg hLB hcut hwt (hexp i)
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := hsupp i; omega)))
        hsm) hσ hA hmem
  intro L hL href
  exact size_lowerBound_of_avgRigid hN hexp hspread' le_rfl (by omega) (by omega)
    (avgRigid_prMinus hpr) hL href

/-- **PR⁻ ≥ 2^{Ω(t²/m)} from `PRFactsScaledW`.** As `prMinus_floor_sqrt`. -/
theorem prMinus_lowerBound_sqrtW {n m : ℕ} {T : ParityBoard n (Fin m)} {D : Finset (Fin m)} {t : ℕ}
    (h : PRFactsScaledW T D t) (hn : n ≤ 2 * m) (hw : 1 ≤ t / rigG)
    (hlo : 2 ^ 149 * m ≤ (t / rigG + 1) ^ 2) (hhi : t / rigG + 1 ≤ 2 ^ 68 * m) :
    ∀ L : List (Pattern n), LineCheckedBy (fun _ σ => PRWidthAtMost n σ) (board T) L →
      RedundancyRefutes (board T) L →
        2 ^ ((t / rigG + 1) ^ 2 / (2 ^ 149 * m) - 2) ≤ 2 * L.length := by
  obtain ⟨a, b, hp, hb⟩ := scaledParams2_of hn hw hlo hhi
  intro L hL href
  have hfl := prMinus_lowerBound_of_facts_scaled2W h hp L hL href
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hfl
  have hm : 0 < 2 ^ 149 * m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hhi; omega
    · positivity
  have : (t / rigG + 1) ^ 2 / (2 ^ 149 * m) ≤ b + 2 :=
    (Nat.div_le_iff_le_mul_add_pred hm).mpr (by nlinarith)
  omega

/-- **The conditional separation on a walk system, from `PRFactsScaledW`.** As
`SafeRestrictions.Walk.sep_of_scaled2`. -/
theorem sep_of_scaled2W {ℓ d : ℕ} (W : SRversusPR.Walk ℓ d) (hev : W.EvenLabels)
    (hodd : W.OddCharge) {t : ℕ}
    (hf : PRFactsScaledW W.toBoard univ t) (hn : ℓ + 2 + d ≤ 2 * (ℓ + 2)) (hw : 1 ≤ t / rigG)
    (hlo : 2 ^ 149 * (ℓ + 2) ≤ (t / rigG + 1) ^ 2) (hhi : t / rigG + 1 ≤ 2 ^ 68 * (ℓ + 2)) :
    (∃ L : List (Pattern (ℓ + 2 + d)), LineCheckedBy (fun _ _ => True) (board W.toBoard) L ∧
      RedundancyRefutes (board W.toBoard) L ∧ L.length ≤ 2 * (ℓ + 2 + d)) ∧
    ∀ L : List (Pattern (ℓ + 2 + d)),
      LineCheckedBy (fun _ σ => PRWidthAtMost (ℓ + 2 + d) σ) (board W.toBoard) L →
      RedundancyRefutes (board W.toBoard) L →
        2 ^ ((t / rigG + 1) ^ 2 / (2 ^ 149 * (ℓ + 2)) - 2) ≤ 2 * L.length :=
  ⟨W.srMinus_refutation_full hev hodd, prMinus_lowerBound_sqrtW hf hn hw hlo hhi⟩

end WalkCutWin

end Redundancy
