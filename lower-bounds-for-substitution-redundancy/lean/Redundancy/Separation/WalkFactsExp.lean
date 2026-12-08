import Redundancy.Separation.WalkUniqueNeighboursBound

/-!
# Expansion of random walk systems

The `5/3` expansion of constraint sets on random lifted walk systems. Serves Proposition 10.
-/

/-! ## `5/3` expansion with high probability

A set `E` of `e` constraints with `r` runs reads `e + r + L` variables
(`L` labels). If `5 e > 3 (e + r + L)`, the occurrence set `Q` of its labels (`|Q| = 6 L` on a
lift) contains `E`, hence at least `e - r` adjacent pairs, so `Q` has fewer than `9 L / 2`
runs: a union of label classes packed into few runs. The same events `Fev Q` and the same run
count as for unique neighbours bound the probability.
* `exp_struct`: `3 |vars E| < 5 |E|` gives `2 |ends Q| + 3 |S| < 2 |Q|` for the label set
  `S` of `E` and its occurrences `Q ⊇ E`.
* `expBad_sub`, `card_expBad_le`: the `φ` violating `5/3` expansion up to `R` lie in the
  events `Fev Q`, `|Q| = 6L`, `Q ≠ univ`, `2 |starts Q| < 9 L`, `1 ≤ L ≤ R`. -/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions
open Fin.NatCast Fin.CommRing

/-! ### The structure of non-expanding constraint sets -/

theorem card_ends_eq {M : ℕ} [NeZero M] (E : Finset (Fin M)) :
    (ends E).card + (E.filter fun u => u + 1 ∈ E).card = E.card := by
  have := card_filter_add_card_filter_not (s := E) (fun u => u + 1 ∈ E)
  change _ + (ends E).card = _ at this
  omega

theorem exp_struct {ℓ d : ℕ} (W : Walk ℓ d) {E : Finset (Fin (ℓ + 2))}
    (hbad : 3 * (E.biUnion (vars W.toBoard)).card < 5 * E.card) :
    E ⊆ univ.filter (fun u => W.lab u ∈ E.image W.lab) ∧
      2 * (ends (univ.filter fun u => W.lab u ∈ E.image W.lab)).card + 3 * (E.image W.lab).card <
        2 * (univ.filter fun u => W.lab u ∈ E.image W.lab).card := by
  rw [card_biUnion_vars] at hbad
  set S := E.image W.lab
  set Q := univ.filter fun u => W.lab u ∈ S
  have hEQ : E ⊆ Q := fun u hu => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hu⟩
  refine ⟨hEQ, ?_⟩
  have hJ : (E.filter fun u => u + 1 ∈ E) ⊆ Q.filter fun u => u + 1 ∈ Q := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hEQ h1, hEQ h2⟩
  have h1 := card_ends_eq E
  have h2 := card_ends_eq Q
  have h3 := card_le_card hJ
  omega

/-! ### The bad events -/

/-- **`5/3` expansion of constraint sets up to `R`.** -/
def Exp53 {ℓ d : ℕ} (W : Walk ℓ d) (R : ℕ) : Prop :=
  ∀ E : Finset (Fin (ℓ + 2)), E.Nonempty → E.card ≤ R →
    5 * E.card ≤ 3 * (E.biUnion (vars W.toBoard)).card

instance {ℓ d : ℕ} (W : Walk ℓ d) (R : ℕ) : Decidable (Exp53 W R) := by
  unfold Exp53
  infer_instance

/-- The sets of `6 L` positions with fewer than `9 L / 2` runs. -/
def runSets (M L : ℕ) [NeZero M] : Finset (Finset (Fin M)) :=
  univ.filter fun Q => Q ≠ univ ∧ Q.card = 6 * L ∧ 2 * (starts Q).card < 9 * L

section ExpBad

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

theorem expBad_sub {R : ℕ} (h6 : 6 * R < ℓ + 2) :
    (univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Exp53 (Wr hM φ) R) ⊆
      (Icc 1 R).biUnion fun L => (runSets (ℓ + 2) L).biUnion fun Q => Fev hM Q := by
  refine univ_filter_sub_of fun φ hbad => ?_
  unfold Exp53 at hbad
  push Not at hbad
  obtain ⟨E, hE, hER, hlt⟩ := hbad
  obtain ⟨hEQ, hcnt⟩ := exp_struct (Wr hM φ) hlt
  set S := E.image (Wr hM φ).lab
  have hQ := card_occSet hM φ S
  have hS1 : 1 ≤ S.card := (hE.image _).card_pos
  have hSR : S.card ≤ R := card_image_le.trans hER
  rw [mem_biUnion]
  refine ⟨S.card, mem_Icc.mpr ⟨hS1, hSR⟩, mem_biUnion.mpr
    ⟨univ.filter fun u => (Wr hM φ).lab u ∈ S, ?_, ?_⟩⟩
  · rw [runSets, mem_filter, card_starts]
    refine ⟨mem_univ _, ne_univ_of_card_lt (by omega), hQ, by omega⟩
  · rw [Fev, Fintype.mem_piFinset]
    exact mem_Fev_of_occ hM φ S

theorem card_runSets_le (L : ℕ) :
    ((runSets (ℓ + 2) L).card : ℝ) ≤
      ∑ ρ ∈ range (9 * L / 2 + 1), (((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) := by
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ?_
  have hsub : runSets (ℓ + 2) L ⊆ (range (9 * L / 2 + 1)).biUnion fun ρ =>
      univ.filter fun A : Finset (Fin (ℓ + 2)) =>
        A ≠ univ ∧ A.card ≤ 6 * L ∧ (starts A).card = ρ := by
    intro Q hQ
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hQ
    rw [mem_biUnion]
    exact ⟨(starts Q).card, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, h1, h2.le, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun ρ _ => ?_))
  exact card_runs_le (6 * L) ρ

/-- **The first-moment bound for `5/3` expansion.** -/
theorem card_expBad_le {R : ℕ} (h6 : 6 * R < ℓ + 2) :
    ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Exp53 (Wr hM φ) R).card : ℝ) ≤
      ∑ L ∈ Icc 1 R, ((runSets (ℓ + 2) L).card : ℝ) *
        ((N.factorial : ℝ) ^ 1986 * (6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast pos_of_hM hM
  refine (Nat.cast_le.mpr ((card_le_card (expBad_sub hM h6)).trans card_biUnion_le)).trans ?_
  push_cast
  refine sum_le_sum fun L _ => ?_
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  push_cast
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun Q hQ => ?_
  have hQ6 := (mem_filter.mp hQ).2.2.1
  have h := card_Fev_le hM Q hQ6
  rw [le_div_iff₀ (pow_pos hN _)]
  exact_mod_cast h

end ExpBad

/-! ### The numeric side -/

/-- `L^ρ ≤ 3^L ρ!`. -/
theorem pow_le_three_pow_mul_fact (L ρ : ℕ) : L ^ ρ ≤ 3 ^ L * ρ.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (L : ℝ)) (Nat.cast_nonneg L) ρ
  have he : Real.exp (L : ℝ) ≤ 3 ^ L := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) L
  have hf : (0 : ℝ) < ρ.factorial := by exact_mod_cast ρ.factorial_pos
  have : (L : ℝ) ^ ρ ≤ 3 ^ L * ρ.factorial := by
    rw [div_le_iff₀ hf] at h
    linarith [h.trans (mul_le_mul_of_nonneg_right he hf.le)]
  exact_mod_cast this

/-- The constant of the expansion bound. -/
def expC : ℕ := 1986 ^ 9 * 9 * 2 ^ 22 * 6 ^ 10

theorem expTerm_nat {N L ρ : ℕ} (hL : L ≤ 1986 * N) (hρ : 2 * ρ ≤ 9 * L) :
    ((1986 * N).choose ρ * (6 * L + ρ).choose ρ * (6 * L) ^ (5 * L)) ^ 2 * N ^ L ≤
      (expC * L) ^ L * N ^ (10 * L) := by
  set m := 1986 * N with hm
  have h1 : m.choose ρ * L ^ ρ ≤ 3 ^ L * m ^ ρ := by
    calc m.choose ρ * L ^ ρ ≤ m.choose ρ * (3 ^ L * ρ.factorial) :=
          Nat.mul_le_mul_left _ (pow_le_three_pow_mul_fact L ρ)
      _ = 3 ^ L * (m.choose ρ * ρ.factorial) := by ring
      _ ≤ 3 ^ L * m ^ ρ := Nat.mul_le_mul_left _ (choose_mul_fact_le m ρ)
  have h2 : m.choose ρ ^ 2 * L ^ (9 * L) ≤ 9 ^ L * m ^ (9 * L) := by
    have e : 9 * L = 2 * ρ + (9 * L - 2 * ρ) := by omega
    calc m.choose ρ ^ 2 * L ^ (9 * L) = (m.choose ρ * L ^ ρ) ^ 2 * L ^ (9 * L - 2 * ρ) := by
          conv_lhs => rw [e]
          rw [pow_add]; ring
      _ ≤ (3 ^ L * m ^ ρ) ^ 2 * m ^ (9 * L - 2 * ρ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left hL _)
      _ = 9 ^ L * m ^ (9 * L) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show (3 : ℕ) ^ (L * 2) = 9 ^ L by
            rw [mul_comm, pow_mul]; norm_num, mul_assoc, ← pow_add]
          congr 2
          omega
  have h3 : (6 * L + ρ).choose ρ ^ 2 ≤ 2 ^ (22 * L) := by
    calc (6 * L + ρ).choose ρ ^ 2 ≤ (2 ^ (6 * L + ρ)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) 2
      _ = 2 ^ (2 * (6 * L + ρ)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (22 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc ((m.choose ρ * (6 * L + ρ).choose ρ * (6 * L) ^ (5 * L)) ^ 2 * N ^ L)
      = (m.choose ρ ^ 2 * L ^ (9 * L)) * (6 * L + ρ).choose ρ ^ 2 * (6 ^ (10 * L) * L ^ L) *
          N ^ L := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
          show 5 * L * 2 = 9 * L + L by ring, pow_add, show 10 * L = 5 * L * 2 by ring]
        ring
    _ ≤ (9 ^ L * m ^ (9 * L)) * 2 ^ (22 * L) * (6 ^ (10 * L) * L ^ L) * N ^ L := by
        gcongr
    _ = (expC * L) ^ L * N ^ (10 * L) := by
        rw [hm]
        simp only [expC, mul_pow, ← pow_mul]
        rw [show 10 * L = 9 * L + L by ring, pow_add]
        ring

theorem sum_mul_pow_le {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 4) (R : ℕ) :
    ∑ L ∈ Icc 1 R, (L : ℝ) * z ^ L ≤ 2 * z := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc ∑ k ∈ range R, ((1 + k : ℕ) : ℝ) * z ^ (1 + k)
      ≤ ∑ k ∈ range R, z * (1 / 2 : ℝ) ^ k := by
        refine sum_le_sum fun k _ => ?_
        have h2 : ((1 + k : ℕ) : ℝ) ≤ 2 ^ k := by
          have : 1 + k ≤ 2 ^ k := by
            have := Nat.lt_two_pow_self (n := k)
            omega
          exact_mod_cast this
        have h3 : z ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ hz0 hz k
        calc ((1 + k : ℕ) : ℝ) * z ^ (1 + k) = z * (((1 + k : ℕ) : ℝ) * z ^ k) := by ring
          _ ≤ z * (2 ^ k * (1 / 4 : ℝ) ^ k) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity)
                (by positivity)) hz0
          _ = z * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    _ = z * ∑ k ∈ range R, (1 / 2 : ℝ) ^ k := (mul_sum _ _ _).symm
    _ ≤ z * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le R) hz0
    _ = 2 * z := by ring

/-- **`5/3` expansion with high probability.** If `6 R < m = 1986 N` and
`16 expC R ≤ N`, at most a fraction `10 √(expC R / N)` of the `φ` give a lifted walk system
violating `5/3` expansion of constraint sets up to `R`. -/
theorem card_expBad_le_final {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N) {R : ℕ} (h6 : 6 * R < ℓ + 2)
    (hR : 16 * (expC * R) ≤ N) :
    ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) => ¬ Exp53 (Wr hM φ) R).card : ℝ) ≤
      10 * Real.sqrt ((expC : ℝ) * R / N) * (N.factorial : ℝ) ^ 1986 := by
  have hNp := pos_of_hM hM
  have hN : (0 : ℝ) < N := by exact_mod_cast hNp
  set z := Real.sqrt ((expC : ℝ) * R / N) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = (expC : ℝ) * R / N := Real.sq_sqrt (by positivity)
  have hz4 : z ≤ 1 / 4 := by
    have : z ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [hz2, div_le_iff₀ hN]
      have : (16 : ℝ) * (expC * R) ≤ N := by exact_mod_cast hR
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
  have hF : (0 : ℝ) ≤ (N.factorial : ℝ) ^ 1986 := by positivity
  -- each term is at most `z^L`
  have hterm : ∀ L ∈ Icc 1 R, ∀ ρ ∈ range (9 * L / 2 + 1),
      (((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) *
        ((6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L)) ≤ z ^ L := by
    intro L hL ρ hρ
    obtain ⟨hL1, hLR⟩ := mem_Icc.mp hL
    have hρ' : 2 * ρ ≤ 9 * L := by have := mem_range.mp hρ; omega
    have h := expTerm_nat (N := N) (L := L) (ρ := ρ) (by omega) hρ'
    rw [← hM] at h
    set T := (((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) *
      ((6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L))
    have hT0 : 0 ≤ T := by positivity
    have hT2 : T ^ 2 ≤ (z ^ L) ^ 2 := by
      have h' : ((((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) *
          (6 * L : ℝ) ^ (5 * L)) ^ 2 * (N : ℝ) ^ L ≤
          ((expC : ℝ) * L) ^ L * (N : ℝ) ^ (10 * L) := by exact_mod_cast h
      have e1 : T ^ 2 = ((((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) *
          (6 * L : ℝ) ^ (5 * L)) ^ 2 / (N : ℝ) ^ (10 * L) := by
        simp only [T]
        rw [show 10 * L = 5 * L * 2 by ring, pow_mul]
        ring
      have e2 : (z ^ L) ^ 2 = ((expC : ℝ) * R / N) ^ L := by
        rw [← pow_mul, mul_comm L 2, pow_mul, hz2]
      rw [e1, e2, div_le_iff₀ (by positivity)]
      have hLR' : ((expC : ℝ) * L) ^ L ≤ ((expC : ℝ) * R) ^ L := by
        have : (L : ℝ) ≤ R := by exact_mod_cast hLR
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left this (by positivity)) L
      calc ((((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) * (6 * L : ℝ) ^ (5 * L)) ^ 2
          = ((((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) * (6 * L : ℝ) ^ (5 * L)) ^ 2 *
              (N : ℝ) ^ L / (N : ℝ) ^ L := by field_simp
        _ ≤ ((expC : ℝ) * L) ^ L * (N : ℝ) ^ (10 * L) / (N : ℝ) ^ L :=
            div_le_div_of_nonneg_right h' (by positivity)
        _ ≤ ((expC : ℝ) * R) ^ L * (N : ℝ) ^ (10 * L) / (N : ℝ) ^ L := by
            gcongr
        _ = ((expC : ℝ) * R / N) ^ L * (N : ℝ) ^ (10 * L) := by
            rw [div_pow]
            field_simp
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hT2
  refine (card_expBad_le hM h6).trans ?_
  calc ∑ L ∈ Icc 1 R, ((runSets (ℓ + 2) L).card : ℝ) *
        ((N.factorial : ℝ) ^ 1986 * (6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L))
      ≤ ∑ L ∈ Icc 1 R, (N.factorial : ℝ) ^ 1986 * (5 * ((L : ℝ) * z ^ L)) := by
        refine sum_le_sum fun L hL => ?_
        have hL1 := (mem_Icc.mp hL).1
        have hW : (0 : ℝ) ≤ (6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L) := by positivity
        calc ((runSets (ℓ + 2) L).card : ℝ) *
              ((N.factorial : ℝ) ^ 1986 * (6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L))
            = (N.factorial : ℝ) ^ 1986 * (((runSets (ℓ + 2) L).card : ℝ) *
                ((6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L))) := by ring
          _ ≤ (N.factorial : ℝ) ^ 1986 * ((∑ ρ ∈ range (9 * L / 2 + 1),
                (((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ)) *
                ((6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_runSets_le L) hW) hF
          _ = (N.factorial : ℝ) ^ 1986 * ∑ ρ ∈ range (9 * L / 2 + 1),
                (((ℓ + 2).choose ρ * (6 * L + ρ).choose ρ : ℕ) : ℝ) *
                ((6 * L : ℝ) ^ (5 * L) / (N : ℝ) ^ (5 * L)) := by rw [sum_mul]
          _ ≤ (N.factorial : ℝ) ^ 1986 * ∑ _ρ ∈ range (9 * L / 2 + 1), z ^ L :=
              mul_le_mul_of_nonneg_left (sum_le_sum (hterm L hL)) hF
          _ ≤ (N.factorial : ℝ) ^ 1986 * (5 * ((L : ℝ) * z ^ L)) := by
              refine mul_le_mul_of_nonneg_left ?_ hF
              rw [sum_const, card_range, nsmul_eq_mul]
              have : ((9 * L / 2 + 1 : ℕ) : ℝ) ≤ 5 * L := by
                have : 9 * L / 2 + 1 ≤ 5 * L := by omega
                exact_mod_cast this
              nlinarith [pow_nonneg hz0 L]
    _ = (N.factorial : ℝ) ^ 1986 * (5 * ∑ L ∈ Icc 1 R, (L : ℝ) * z ^ L) := by
        rw [← mul_sum, ← mul_sum]
    _ ≤ (N.factorial : ℝ) ^ 1986 * (5 * (2 * z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_mul_pow_le hz0 hz4 R)
          (by norm_num)) hF
    _ = 10 * z * (N.factorial : ℝ) ^ 1986 := by ring

end WalkFacts

end Redundancy
