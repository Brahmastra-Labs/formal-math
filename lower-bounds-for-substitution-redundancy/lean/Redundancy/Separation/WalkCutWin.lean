import Redundancy.Separation.WalkCutBalanced
import Redundancy.Separation.WalkCutWhole
import Redundancy.Separation.WalkCutWinChain

/-!
# The separation of SR⁻ from PR⁻ on random walk systems

The unconditional separation of SR⁻ from PR⁻ on random lifted walk systems. Serves Proposition 10.
-/

/-! ## The windowed cut condition holds whp, and the separation

By the PR⁻ chain needs the deletion-free cut condition only for cuts
with few crossing constraints:
* `Cut0Win W t`: `min(|X|, n - |X|) ≤ 200 · #crossing(X)` for `t ≤ |X| ≤ n - t` **with
  `200 · #crossing(X) ≤ t`**. (The size of `X` is not restricted; the number of crossing
  constraints is.)
* `exists_lunion_of_not_win`: a violation gives a label union `Q` of `cutSets` with, in
  addition, `200 |ends Q| ≤ t` (an end is crossing or precedes a crossing constraint).
* At `t = rigG s^6`, `N = s^{10}`: `5 t ≤ N`, so `1000 |ends Q| ≤ N`. The *mixed* unions
  `hardCut` all have `N < 1000 |ends Q|` and **never enter**. Of the middle unions only the
  few-runs ones remain: those with a balanced class are `unifCut` (`≤ 2^{-10}`), and those
  without are near-whole, impossible. With the small and co-small unions (`≤ 2^{-9}`), `Cut0Win`
  fails for at most `3 / 1024` of the lifts (`card_winBad_le`). -/

namespace Redundancy

namespace WalkCutWin

open Finset NearAutomorphism XorRigidity XorExpansion
open RandomXor SRversusPR SafeRestrictions WalkFacts

/-- **The windowed deletion-free cut condition**: only cuts with `200 · #crossing ≤ t`. -/
def Cut0Win {ℓ d : ℕ} (W : Walk ℓ d) (t : ℕ) : Prop :=
  ∀ X : Finset (Fin (ℓ + 2 + d)), t ≤ X.card → t ≤ ℓ + 2 + d - X.card →
    200 * (univ.filter fun u => (vars W.toBoard u ∩ X).Nonempty ∧ ¬ vars W.toBoard u ⊆ X).card
      ≤ t →
    min X.card (ℓ + 2 + d - X.card) ≤
      200 * (univ.filter fun u => (vars W.toBoard u ∩ X).Nonempty ∧ ¬ vars W.toBoard u ⊆ X).card

instance {ℓ d : ℕ} (W : Walk ℓ d) (t : ℕ) : Decidable (Cut0Win W t) := by
  unfold Cut0Win
  infer_instance

/-- **The three random facts at scale `t`, with the windowed cut condition.** -/
def RandomFactsW {ℓ d : ℕ} (W : Walk ℓ d) (t : ℕ) : Prop :=
  HasUniqueNbr W.toBoard t ∧ Exp53 W (2 * (7 * (3 * t + 8))) ∧ Cut0Win W t

section Facts

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N) (φ : Fin 1986 → Equiv.Perm (Fin N))

/-- On a lift, the random facts give all seven facts of `PRFactsScaledW`. -/
theorem prFactsScaledW_of_random {t : ℕ} (h : RandomFactsW (liftW hM φ) t) :
    PRFactsScaledW (liftW hM φ).toBoard univ t := by
  obtain ⟨hev, -, hdeg, hD, hLS, hB⟩ := liftFacts hM φ
  obtain ⟨hU, hG, hC⟩ := h
  exact ⟨hD, hU, hdeg, hG, hLS, hB, cutAvoid_of_win hdeg hC⟩

/-- **The separation on a lift, conditional on the windowed random facts.** -/
theorem sep_of_randomW {t : ℕ} (h : RandomFactsW (liftW hM φ) t) (hw : 1 ≤ t / rigG)
    (hlo : 2 ^ 149 * (ℓ + 2) ≤ (t / rigG + 1) ^ 2) (hhi : t / rigG + 1 ≤ 2 ^ 68 * (ℓ + 2)) :
    (∃ L : List (Pattern (ℓ + 2 + 331 * N)),
      LineCheckedBy (fun _ _ => True) (board (liftW hM φ).toBoard) L ∧
      RedundancyRefutes (board (liftW hM φ).toBoard) L ∧ L.length ≤ 2 * (ℓ + 2 + 331 * N)) ∧
    ∀ L : List (Pattern (ℓ + 2 + 331 * N)),
      LineCheckedBy (fun _ σ => PRWidthAtMost (ℓ + 2 + 331 * N) σ)
        (board (liftW hM φ).toBoard) L →
      RedundancyRefutes (board (liftW hM φ).toBoard) L →
        2 ^ ((t / rigG + 1) ^ 2 / (2 ^ 149 * (ℓ + 2)) - 2) ≤ 2 * L.length := by
  have hn : ℓ + 2 + 331 * N ≤ 2 * (ℓ + 2) := by rw [hM]; omega
  exact sep_of_scaled2W (liftW hM φ) (liftW_evenLabels hM φ)
    (lift_oddCharge hM base φ) (prFactsScaledW_of_random hM φ h) hn hw hlo hhi

end Facts

/-- **A violation of the windowed cut condition gives a label union with few runs.** -/
theorem exists_lunion_of_not_win {ℓ d : ℕ} (W : Walk ℓ d) (hocc : ∀ s, (W.occ s).card = 6)
    {t : ℕ} (h : ¬ Cut0Win W t) :
    ∃ S : Finset (Fin d),
      (168 * (ends (lunion W S)).card < min (lunion W S).card (ℓ + 2 - (lunion W S).card) ∧
      42 * t < 50 * min (lunion W S).card (ℓ + 2 - (lunion W S).card)) ∧
      200 * (ends (lunion W S)).card ≤ t := by
  unfold Cut0Win at h
  push Not at h
  obtain ⟨X, h1, h2, h0, h3⟩ := h
  change 200 * (cross W X).card ≤ t at h0
  change 200 * (cross W X).card < min X.card (ℓ + 2 + d - X.card) at h3
  refine ⟨(inside W X).image W.lab, ?_⟩
  change (168 * (ends (insideQ W X)).card < min (insideQ W X).card (ℓ + 2 - (insideQ W X).card) ∧
    42 * t < 50 * min (insideQ W X).card (ℓ + 2 - (insideQ W X).card)) ∧
      200 * (ends (insideQ W X)).card ≤ t
  have hE := ends_le_cross W X
  obtain ⟨hb1, hb2⟩ := cross_bound W X hocc
  have hq : (insideQ W X).card ≤ ℓ + 2 := by
    have := card_le_univ (insideQ W X)
    rwa [Fintype.card_fin] at this
  omega

/-- **The position sets of a bad windowed cut.** -/
def cutSetsW (M t : ℕ) [NeZero M] : Finset (Finset (Fin M)) :=
  (cutSets M t).filter fun Q => 200 * (ends Q).card ≤ t

section WinBad

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

theorem winBad_sub (t : ℕ) :
    (univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Cut0Win (Wr hM φ) t) ⊆
      (cutSetsW (ℓ + 2) t).biUnion fun Q => Fev hM Q := by
  refine univ_filter_sub_of fun φ hbad => ?_
  obtain ⟨S, h1, h2⟩ := exists_lunion_of_not_win (Wr hM φ) (wr_occ hM φ) hbad
  rw [mem_biUnion]
  refine ⟨lunion (Wr hM φ) S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩, ?_⟩
  rw [Fev, Fintype.mem_piFinset]
  exact mem_Fev_of_occ hM φ S

/-- The middle label unions with few runs. -/
def midW (t : ℕ) : Finset (Finset (Fin (ℓ + 2))) :=
  (midCut t).filter fun Q => 200 * (ends Q).card ≤ t

theorem cutSetsW_sub (t : ℕ) :
    cutSetsW (ℓ + 2) t ⊆ smallCut t ∪ cosmallCut t ∪ midW (ℓ := ℓ) t := by
  intro Q hQ
  obtain ⟨hQc, he⟩ := mem_filter.mp hQ
  simp only [mem_union, smallCut, cosmallCut, midW, midCut, mem_filter]
  rcases le_or_gt (50 * Q.card) (ℓ + 2) with h | h
  · exact Or.inl (Or.inl ⟨hQc, h⟩)
  rcases le_or_gt (50 * (ℓ + 2 - Q.card)) (ℓ + 2) with h' | h'
  · exact Or.inl (Or.inr ⟨hQc, h'⟩)
  · exact Or.inr ⟨⟨hQc, h, h'⟩, he⟩

/-- **The middle unions with few runs are `unifCut` or have empty `Fev`**, once `5 t ≤ N`. -/
theorem sum_midW_le (hN : 1000 ≤ N) {t : ℕ} (htN : 5 * t ≤ N) :
    ∑ Q ∈ midW (ℓ := ℓ) t, (Fev hM Q).card ≤ ∑ Q ∈ unifCut hM t, (Fev hM Q).card := by
  rw [← sum_filter_ne_zero]
  refine sum_le_sum_of_subset fun Q hQ' => ?_
  obtain ⟨hQw, hF⟩ := mem_filter.mp hQ'
  obtain ⟨hQ, he⟩ := mem_filter.mp hQw
  by_cases hb : ∃ i, N < 500 * (rows hM Q i).card ∧ N < 500 * (N - (rows hM Q i).card)
  · exact mem_filter.mpr ⟨hQ, by omega, hb⟩
  · exfalso
    push Not at hb
    refine not_nearWhole hM (by omega) hQ hF fun i => ?_
    have hiN : (rows hM Q i).card ≤ N := by
      have := card_le_univ (rows hM Q i); rwa [Fintype.card_fin] at this
    by_cases h : N < 500 * (rows hM Q i).card
    · right; have := hb i h; omega
    · left; omega

/-- **The windowed cut condition fails for at most `3/1024` of the lifts.** -/
theorem card_winBad_le (hN : 1000 ≤ N) {t : ℕ} (ht : 112 ≤ t) (htN : 5 * t ≤ N) :
    2 * (univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Cut0Win (Wr hM φ) t).card ≤
      N.factorial ^ 1986 := by
  have hnat : (univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Cut0Win (Wr hM φ) t).card ≤
      2 * ∑ Q ∈ smallCut t, (Fev hM Q).card + ∑ Q ∈ unifCut hM t, (Fev hM Q).card := by
    refine (card_le_card (winBad_sub hM t)).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum_of_subset (cutSetsW_sub t)).trans ?_
    refine (sum_union_le' _ _ _).trans ?_
    have h1 := sum_union_le' (smallCut t) (cosmallCut t) (fun Q => (Fev hM Q).card)
    have h2 := sum_cosmall_le hM t
    have h3 := sum_midW_le hM hN htN
    omega
  have h1 := sum_small_le hM ht
  have h2 := sum_unif_le hM hN t
  have h2' : (2 : ℝ) ^ 10 * ((∑ Q ∈ unifCut hM t, (Fev hM Q).card : ℕ) : ℝ) ≤
      (N.factorial : ℝ) ^ 1986 := by exact_mod_cast h2
  have hr : (2 : ℝ) * ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ Cut0Win (Wr hM φ) t).card : ℝ) ≤ (N.factorial : ℝ) ^ 1986 := by
    have := Nat.cast_le (α := ℝ) |>.mpr hnat
    push_cast at this h1 h2'
    have hF : (0 : ℝ) ≤ (N.factorial : ℝ) ^ 1986 := by positivity
    nlinarith
  exact_mod_cast hr

end WinBad

section Sep

variable {s : ℕ}

/-- **Some lift has all seven facts** (windowed cut), if `Cut0Win` fails for at most half. -/
theorem exists_good_liftW (hs : 2 ^ 232 ≤ s) {N : ℕ} (hN : N = s ^ 10) {ℓ : ℕ}
    (hM : ℓ + 2 = 1986 * N)
    (hcut : 2 * (univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ Cut0Win (Wr hM φ) (rigG * s ^ 6)).card ≤ N.factorial ^ 1986) :
    ∃ φ : Fin 1986 → Equiv.Perm (Fin N), RandomFactsW (Wr hM φ) (rigG * s ^ 6) := by
  obtain ⟨hc1, hc2, -⟩ := big_consts hs
  set t := rigG * s ^ 6 with ht
  set R := 2 * (7 * (3 * t + 8)) with hR
  have hs1 : 1 ≤ s := le_trans (Nat.one_le_two_pow) hs
  have hrig : 112 ≤ rigG := by simp only [rigG]; norm_num
  have hs6 : 1 ≤ s ^ 6 := Nat.one_le_pow _ _ hs1
  have ht112 : 112 ≤ t := le_trans hrig (Nat.le_mul_of_pos_right _ hs6)
  have hRt : R ≤ 43 * t := by omega
  -- `t ≤ N / 2^{200}`-type size facts
  have hs4 : 2 ^ 928 ≤ s ^ 4 := by
    calc (2 : ℕ) ^ 928 = (2 ^ 232) ^ 4 := by rw [← pow_mul]
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4
  have hrigs : 43 * rigG ≤ s ^ 4 := by
    have e4 : (2 : ℕ) ^ 928 = (2 ^ 116) ^ 8 := by rw [← pow_mul]
    rw [e4] at hs4
    refine le_trans ?_ hs4
    simp only [rigG]; norm_num
  have htN : 43 * t ≤ N := by
    calc 43 * t = (43 * rigG) * s ^ 6 := by rw [ht]; ring
      _ ≤ s ^ 4 * s ^ 6 := Nat.mul_le_mul_right _ hrigs
      _ = N := by rw [hN, ← pow_add]
  have hNM : N ≤ ℓ + 2 := by rw [hM]; omega
  -- unique neighbours
  have et : unC * t ^ 3 = unC * rigG ^ 3 * s ^ 18 := by rw [ht]; ring
  have hU := card_bad_le_final hM (t := t) (by omega) (by omega) (by
    have : 2 * (unC * t ^ 3) ≤ 32 * (unC * rigG ^ 3) * s ^ 18 := by
      rw [et]
      calc 2 * (unC * rigG ^ 3 * s ^ 18) ≤ 32 * (unC * rigG ^ 3 * s ^ 18) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = 32 * (unC * rigG ^ 3) * s ^ 18 := by ring
    calc 2 * (unC * t ^ 3) ≤ 32 * (unC * rigG ^ 3) * s ^ 18 := this
      _ ≤ s ^ 2 * s ^ 18 := Nat.mul_le_mul_right _ hc1
      _ = N ^ 2 := by rw [hN, ← pow_mul, ← pow_add])
  have hUq : 8 * ((unC : ℝ) * t ^ 3 / (N : ℝ) ^ 2) ≤ 1 / 4 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast pos_of_hM hM
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 32 * (unC * t ^ 3) ≤ N ^ 2 := by
      calc 32 * (unC * t ^ 3) = 32 * (unC * rigG ^ 3) * s ^ 18 := by
            rw [et]; ring
        _ ≤ s ^ 2 * s ^ 18 := Nat.mul_le_mul_right _ hc1
        _ = N ^ 2 := by rw [hN, ← pow_mul, ← pow_add]
    have : (32 : ℝ) * (unC * t ^ 3) ≤ (N : ℝ) ^ 2 := by exact_mod_cast this
    linarith
  -- expansion
  have hRN : 6400 * (expC * R) ≤ N := by
    calc 6400 * (expC * R) ≤ 6400 * (expC * (43 * t)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRt)
      _ = 6400 * (43 * (expC * rigG)) * s ^ 6 := by rw [ht]; ring
      _ ≤ s ^ 4 * s ^ 6 := Nat.mul_le_mul_right _ hc2
      _ = N := by rw [hN, ← pow_add]
  have hE := card_expBad_le_final hM (R := R) (by omega) (by omega)
  have hEq : 10 * Real.sqrt ((expC : ℝ) * R / N) ≤ 1 / 8 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast pos_of_hM hM
    have hq : (expC : ℝ) * R / N ≤ (1 / 80) ^ 2 := by
      rw [div_le_iff₀ hNpos]
      have : (6400 : ℝ) * (expC * R) ≤ N := by exact_mod_cast hRN
      norm_num
      linarith
    have := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_sq (by norm_num)] at this
    linarith
  -- combine
  have hF : (0 : ℝ) < (N.factorial : ℝ) ^ 1986 := by positivity
  have hcard : Fintype.card (Fin 1986 → Equiv.Perm (Fin N)) = N.factorial ^ 1986 := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  refine exists_of_three (fun φ => HasUniqueNbr (Wr hM φ).toBoard t)
    (fun φ => Exp53 (Wr hM φ) R) (fun φ => Cut0Win (Wr hM φ) t) ?_
  rw [hcard]
  have hC : ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ Cut0Win (Wr hM φ) t).card : ℝ) ≤ (N.factorial : ℝ) ^ 1986 / 2 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr hcut
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
    linarith
  have hU' : ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ HasUniqueNbr (Wr hM φ).toBoard t).card : ℝ) ≤ (N.factorial : ℝ) ^ 1986 / 4 := by
    have := mul_le_mul_of_nonneg_right hUq hF.le
    linarith
  have hE' : ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ Exp53 (Wr hM φ) R).card : ℝ) ≤ (N.factorial : ℝ) ^ 1986 / 8 := by
    have := mul_le_mul_of_nonneg_right hEq hF.le
    linarith
  have : ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ HasUniqueNbr (Wr hM φ).toBoard t).card : ℝ) +
      ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Exp53 (Wr hM φ) R).card : ℝ) +
      ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Cut0Win (Wr hM φ) t).card : ℝ) <
      ((N.factorial ^ 1986 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

end Sep

end WalkCutWin

end Redundancy
