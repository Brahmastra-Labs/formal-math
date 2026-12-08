import Redundancy.Separation.WalkCutSmall

/-!
# Label unions close to the whole set

Near-whole label unions have many runs, a deterministic property of the base sequence. Serves
Proposition 10.
-/

/-! ## Near-whole label unions

Call a class of a label union `Q` *big* if it holds at least `499/500` of
the rows and *small* if it holds at most `1/500` of them; `Q` is *near-whole* if every class is
big or small. On a lift (`Fev Q ≠ ∅`) bigness depends only on the base label.
* `exists_descent`: in each round `c`, the labels `0, c+1, 2(c+1), …, 330(c+1)` followed by
  the first label `0` of the next round form a closed walk through all of `ℤ/331`; for a proper
  nonempty label set it leaves the set at least once. So each of the six rounds of every row
  has a big class followed by a small one (the last round crosses into the next row).
* Each such step contributes `≥ 498 N / 500 - 1` ends, so `500 ρ + 3000 ≥ 2988 N`.
* **Headline** `not_nearWhole`: a near-whole middle label union with `Fev Q ≠ ∅` does not
  exist once `N ≥ 101`: its runs give `168 ρ ≥ 1003 N - 1008`, while
  `500 min(|Q|, m - |Q|) ≤ 495996 N` (`|S| = 6 j` big classes, `min(6j, 1986 - 6j) ≤ 990`).
  This is the base fact behind the worst cut found numerically (the base's worst cut copied
  into every row, ratio `27.6`): unions of whole label classes are excluded deterministically,
  with no randomness.
-/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

/-! ### The closed walk of a round -/

/-- **Every round leaves a proper label set.** -/
theorem exists_descent (c : ℕ) (hc : c < 6) (P : ℕ → Prop) (ha : ∃ a < 331, P a)
    (hb : ∃ b < 331, ¬ P b) :
    ∃ q < 331, P ((c + 1) * q % 331) ∧ ¬ P ((c + 1) * (q + 1) % 331) := by
  classical
  obtain ⟨a, ha1, ha2⟩ := ha
  obtain ⟨b, hb1, hb2⟩ := hb
  set q1 := strideInv c * a % 331 with hq1
  set q0 := strideInv c * b % 331 with hq0
  have e1 : (c + 1) * q1 % 331 = a := stride_inv c a hc ha1
  have e0 : (c + 1) * q0 % 331 = b := stride_inv c b hc hb1
  have hq1l : q1 < 331 := Nat.mod_lt _ (by norm_num)
  have hq0l : q0 < 331 := Nat.mod_lt _ (by norm_num)
  have hex : ∃ d, ¬ P ((c + 1) * (q1 + d) % 331) := by
    refine ⟨q0 + 331 - q1, ?_⟩
    have : (c + 1) * (q1 + (q0 + 331 - q1)) % 331 = b := by
      rw [← e0]
      have : q1 + (q0 + 331 - q1) = q0 + 331 := by omega
      rw [this]
      interval_cases c <;> omega
    rw [this]
    exact hb2
  set d0 := Nat.find hex with hd0
  have hspec : ¬ P ((c + 1) * (q1 + d0) % 331) := Nat.find_spec hex
  have hd0pos : d0 ≠ 0 := by
    intro h
    rw [h, add_zero, e1] at hspec
    exact hspec ha2
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hd0pos
  have hmin : P ((c + 1) * (q1 + e) % 331) := by
    have := Nat.find_min hex (show e < d0 by omega)
    push Not at this
    exact this
  refine ⟨(q1 + e) % 331, Nat.mod_lt _ (by norm_num), ?_, ?_⟩
  · have : (c + 1) * ((q1 + e) % 331) % 331 = (c + 1) * (q1 + e) % 331 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [this]
    exact hmin
  · have : (c + 1) * ((q1 + e) % 331 + 1) % 331 = (c + 1) * (q1 + d0) % 331 := by
      rw [he, Nat.succ_eq_add_one, Nat.mul_mod, Nat.mod_add_mod, ← Nat.mul_mod]
      ring_nf
    rw [this]
    exact hspec

theorem bf_round (c q : ℕ) (hq : q < 331) : bf (331 * c + q) = (c + 1) * q % 331 := by
  unfold bf
  have e1 : (331 * c + q) / 331 = c := by omega
  have e2 : (331 * c + q) % 331 = q := by omega
  rw [e1, e2]

/-! ### Ends at a step from a big class to a small one -/

section Whole

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

/-- On a lift, the classes of a label have equal sizes. -/
theorem rows_rep_of_card_Fev {Q : Finset (Fin (ℓ + 2))} (h : (Fev hM Q).card ≠ 0)
    (i : Fin 1986) : (rows hM Q i).card = (rows hM Q (rep i)).card := by
  rw [Fev, Fintype.card_piFinset] at h
  by_cases hi : i.val < 331
  · exact congrArg (fun j => (rows hM Q j).card) (rep_of_lt hi).symm
  · have hne := (prod_ne_zero_iff.mp h) i (mem_univ _)
    rw [if_neg hi] at hne
    obtain ⟨σ, hσ⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [mem_filter] at hσ
    rw [← hσ.2, card_map]

/-- The successor row. -/
def succRow (hN : 0 < N) (r : Fin N) : Fin N := ⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩

theorem pos_wrap (hN : 0 < N) (r : Fin N) (hr : r.val + 1 < N) :
    pos hM 0 (succRow hN r) = pos hM ⟨1985, by norm_num⟩ r + 1 := by
  have h1 : 1986 * r.val + 1985 + 1 < ℓ + 2 := by rw [hM]; nlinarith
  ext
  rw [Fin.val_add, Fin.val_one]
  simp only [pos, succRow, Fin.val_zero, add_zero]
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h1]
  ring

/-- **The wrap step**: `κ_{1985} ≤ κ_0 + 1 + #(ends in class 1985)`. -/
theorem card_rows_wrap (Q : Finset (Fin (ℓ + 2))) :
    (rows hM Q ⟨1985, by norm_num⟩).card ≤ (rows hM Q 0).card + 1 +
      ((ends Q).filter fun p => cls hM p = ⟨1985, by norm_num⟩).card := by
  have hN : 0 < N := pos_of_hM hM
  set R := rows hM Q ⟨1985, by norm_num⟩
  set R0 := rows hM Q 0
  set A := R.filter fun r => r.val + 1 < N ∧ succRow hN r ∉ R0
  set B := R.filter fun r => ¬ r.val + 1 < N
  set C := R.filter fun r => r.val + 1 < N ∧ succRow hN r ∈ R0
  have hsub : R ⊆ A ∪ B ∪ C := by
    intro r hr
    simp only [A, B, C, mem_union, mem_filter]
    by_cases h1 : r.val + 1 < N
    · by_cases h2 : succRow hN r ∈ R0
      · exact Or.inr ⟨hr, h1, h2⟩
      · exact Or.inl (Or.inl ⟨hr, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨hr, h1⟩)
  have hB : B.card ≤ 1 := by
    refine card_le_one.mpr fun r hr r' hr' => ?_
    have h1 := (mem_filter.mp hr).2
    have h2 := (mem_filter.mp hr').2
    ext
    have := r.isLt
    have := r'.isLt
    omega
  have hC : C.card ≤ R0.card := by
    refine card_le_card_of_injOn (succRow hN) (fun r hr => (mem_filter.mp (mem_coe.mp hr)).2.2)
      (fun r hr r' hr' h => ?_)
    have h1 := (mem_filter.mp (mem_coe.mp hr)).2.1
    have h2 := (mem_filter.mp (mem_coe.mp hr')).2.1
    have := congrArg Fin.val h
    simp only [succRow] at this
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact Fin.ext (by omega)
  have hA : A.card ≤ ((ends Q).filter fun p => cls hM p = ⟨1985, by norm_num⟩).card := by
    refine card_le_card_of_injOn (fun r => pos hM ⟨1985, by norm_num⟩ r) (fun r hr => ?_)
      (fun r _ r' _ h => ?_)
    · obtain ⟨hr1, hr2, hr3⟩ := mem_filter.mp (mem_coe.mp hr)
      simp only [R, rows, mem_filter, mem_univ, true_and] at hr1
      simp only [R0, rows, mem_filter, mem_univ, true_and] at hr3
      simp only [coe_filter, Set.mem_ofPred_eq, ends, mem_filter]
      refine ⟨⟨hr1, ?_⟩, cls_pos hM _ r⟩
      rw [← pos_wrap hM hN r hr2]
      exact hr3
    · have := congrArg (row hM) h
      simp only [row_pos] at this
      exact this
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

/-- The ends in one class, for six distinct classes, sum to at most `ρ`. -/
theorem sum_ends_cls_le (Q : Finset (Fin (ℓ + 2))) (cl : ℕ → Fin 1986)
    (hcl : ∀ c < 6, (cl c).val / 331 = c) :
    ∑ c ∈ range 6, ((ends Q).filter fun p => cls hM p = cl c).card ≤ (ends Q).card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun c _ => filter_subset _ _)
  · intro c hc c' hc' hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    have e1 := (mem_filter.mp hp).2
    have e2 := (mem_filter.mp hp').2
    have := hcl c (mem_range.mp hc)
    have := hcl c' (mem_range.mp hc')
    rw [e1] at e2
    rw [e2] at *
    omega

/-! ### The exclusion -/

omit hM in
theorem sum_mul_ite (p : Fin 1986 → Prop) [DecidablePred p] (N a b : ℕ) :
    ∑ i, N * (if p i then a else b) =
      N * (a * (univ.filter p).card + b * (univ.filter fun i => ¬ p i).card) := by
  rw [← mul_sum, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  ring

/-- **Near-whole label unions are not bad cuts.** -/
theorem not_nearWhole (hN : 101 ≤ N) {t : ℕ} {Q : Finset (Fin (ℓ + 2))} (hQ : Q ∈ midCut t)
    (hF : (Fev hM Q).card ≠ 0)
    (hw : ∀ i, 500 * (rows hM Q i).card ≤ N ∨ 499 * N ≤ 500 * (rows hM Q i).card) : False := by
  obtain ⟨hQc, hm1, hm2⟩ := mem_filter.mp hQ
  obtain ⟨-, h1, -⟩ := mem_filter.mp hQc
  have hcons := rows_rep_of_card_Fev hM hF
  have hsum := sum_card_rows hM Q
  have hκN : ∀ i, (rows hM Q i).card ≤ N := fun i => by
    have := card_le_univ (rows hM Q i); rwa [Fintype.card_fin] at this
  have hPrep : ∀ i : Fin 1986, 499 * N ≤ 500 * (rows hM Q i).card ↔
      ∃ h : bf i < 1986, 499 * N ≤ 500 * (rows hM Q ⟨bf i, h⟩).card := by
    intro i
    have := hcons i
    change _ = (rows hM Q ⟨bf i, _⟩).card at this
    constructor
    · intro h
      exact ⟨lt_trans (bf_lt _) (by norm_num), by omega⟩
    · rintro ⟨_, h⟩
      omega
  -- some class is big, some is not
  have hex1 : ∃ i, 499 * N ≤ 500 * (rows hM Q i).card := by
    by_contra h
    push Not at h
    have hs : ∀ i, 500 * (rows hM Q i).card ≤ N := fun i => by
      rcases hw i with h' | h'
      · exact h'
      · exact absurd h' (not_le.mpr (h i))
    have : 500 * Q.card ≤ 1986 * N := by
      rw [← hsum, mul_sum]
      calc ∑ i, 500 * (rows hM Q i).card ≤ ∑ _i : Fin 1986, N := sum_le_sum fun i _ => hs i
        _ = 1986 * N := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hex0 : ∃ i, ¬ 499 * N ≤ 500 * (rows hM Q i).card := by
    by_contra h
    push Not at h
    have : 500 * (1986 * N) ≤ 500 * Q.card + 1986 * N := by
      rw [← hsum, mul_sum]
      calc 500 * (1986 * N) = ∑ _i : Fin 1986, 500 * N := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ ≤ ∑ i, (500 * (rows hM Q i).card + N) := sum_le_sum fun i _ => by
            have := h i; omega
        _ = ∑ i, 500 * (rows hM Q i).card + 1986 * N := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  set P : ℕ → Prop := fun v => ∃ h : v < 1986, 499 * N ≤ 500 * (rows hM Q ⟨v, h⟩).card with hP
  have ha : ∃ a < 331, P a := by
    obtain ⟨i, hi⟩ := hex1
    exact ⟨bf i, bf_lt _, (hPrep i).mp hi⟩
  have hb : ∃ b < 331, ¬ P b := by
    obtain ⟨i, hi⟩ := hex0
    exact ⟨bf i, bf_lt _, fun h => hi ((hPrep i).mpr h)⟩
  -- in each round, a big class followed by a small one
  have hround : ∀ c < 6, ∃ cl : Fin 1986, cl.val / 331 = c ∧
      498 * N ≤ 500 * ((ends Q).filter fun p => cls hM p = cl).card + 500 := by
    intro c hc
    obtain ⟨q, hq, hq1, hq2⟩ := exists_descent c hc P ha hb
    refine ⟨⟨331 * c + q, by omega⟩, by simp only; omega, ?_⟩
    have hbigc : 499 * N ≤ 500 * (rows hM Q ⟨331 * c + q, by omega⟩).card := by
      rw [hPrep]
      have e : bf (⟨331 * c + q, by omega⟩ : Fin 1986) = (c + 1) * q % 331 := bf_round c q hq
      rw [e]
      exact hq1
    by_cases hlast : c = 5 ∧ q = 330
    · obtain ⟨rfl, rfl⟩ := hlast
      have hw0 := card_rows_wrap hM Q
      have hsmall : ¬ 499 * N ≤ 500 * (rows hM Q 0).card := by
        rw [hPrep]
        have : bf (0 : Fin 1986) = (5 + 1) * (330 + 1) % 331 := by
          simp only [bf, Fin.val_zero]
        rw [this]
        exact hq2
      have h0 : 500 * (rows hM Q 0).card ≤ N := by
        rcases hw 0 with h | h
        · exact h
        · exact absurd h hsmall
      have e : (⟨331 * 5 + 330, by omega⟩ : Fin 1986) = ⟨1985, by norm_num⟩ := rfl
      rw [e] at hbigc ⊢
      omega
    · have hnext : 331 * c + q + 1 < 1986 := by omega
      have hstep := card_rows_le_succ hM Q ⟨331 * c + q, by omega⟩ hnext
      have hsmall : ¬ 499 * N ≤ 500 * (rows hM Q ⟨331 * c + q + 1, hnext⟩).card := by
        rw [hPrep]
        have : bf (⟨331 * c + q + 1, hnext⟩ : Fin 1986) = (c + 1) * (q + 1) % 331 := by
          change bf (331 * c + q + 1) = _
          rcases Nat.lt_or_ge q 330 with hq' | hq'
          · rw [show 331 * c + q + 1 = 331 * c + (q + 1) by ring, bf_round c (q + 1) (by omega)]
          · have hc5 : c < 5 := by omega
            have hq330 : q = 330 := by omega
            subst hq330
            rw [show 331 * c + 330 + 1 = 331 * (c + 1) + 0 by ring,
              bf_round (c + 1) 0 (by norm_num)]
            interval_cases c <;> norm_num
        rw [this]
        exact hq2
      have h0 : 500 * (rows hM Q ⟨331 * c + q + 1, hnext⟩).card ≤ N := by
        rcases hw ⟨331 * c + q + 1, hnext⟩ with h | h
        · exact h
        · exact absurd h hsmall
      simp only at hstep
      omega
  choose! cl hcl1 hcl2 using hround
  have hsumE := sum_ends_cls_le hM Q cl hcl1
  have hρ : 2988 * N ≤ 500 * (ends Q).card + 3000 := by
    have h' : ∑ c ∈ range 6, (498 * N) ≤
        ∑ c ∈ range 6, (500 * ((ends Q).filter fun p => cls hM p = cl c).card + 500) :=
      sum_le_sum fun c hc => hcl2 c (mem_range.mp hc)
    have e1 : ∑ c ∈ range 6, (498 * N) = 2988 * N := by
      rw [sum_const, card_range, smul_eq_mul]; ring
    have e2 : ∑ c ∈ range 6, (500 * ((ends Q).filter fun p => cls hM p = cl c).card + 500) =
        500 * ∑ c ∈ range 6, ((ends Q).filter fun p => cls hM p = cl c).card + 3000 := by
      rw [sum_add_distrib, mul_sum, sum_const, card_range, smul_eq_mul]
    rw [e1, e2] at h'
    omega
  -- the number of big classes is a multiple of six
  set s := (univ.filter fun i => 499 * N ≤ 500 * (rows hM Q i).card).card with hs
  set s' := (univ.filter fun i => ¬ 499 * N ≤ 500 * (rows hM Q i).card).card with hs'
  have hss : s + s' = 1986 := by
    rw [hs, hs', card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hs6 : ∃ j, s = 6 * j := by
    refine ⟨∑ j ∈ univ.filter (fun j : Fin 1986 => j.val < 331),
      if 499 * N ≤ 500 * (rows hM Q j).card then 1 else 0, ?_⟩
    rw [hs, card_filter, ← sum_rep (fun j => if 499 * N ≤ 500 * (rows hM Q j).card then 1 else 0)]
    exact sum_congr rfl fun i _ => by rw [hcons i]
  have hq1 : 500 * Q.card ≤ N * (500 * s + 1 * s') := by
    rw [← hsum, mul_sum, hs, hs', ← sum_mul_ite]
    exact sum_le_sum fun i _ => by
      split_ifs with h
      · have := hκN i; nlinarith
      · rcases hw i with h' | h'
        · omega
        · exact absurd h' h
  have hq2 : 500 * (1986 * N) ≤ 500 * Q.card + N * (1 * s + 500 * s') := by
    rw [← hsum, mul_sum, hs, hs', ← sum_mul_ite]
    calc 500 * (1986 * N) = ∑ _i : Fin 1986, 500 * N := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ ≤ ∑ i, (500 * (rows hM Q i).card + N * (if 499 * N ≤ 500 * (rows hM Q i).card
            then 1 else 500)) :=
          sum_le_sum fun i _ => by
            split_ifs with h
            · omega
            · omega
      _ = _ := sum_add_distrib
  have hmin : 500 * min Q.card (ℓ + 2 - Q.card) ≤ N * 495996 := by
    obtain ⟨j, hj⟩ := hs6
    rcases Nat.lt_or_ge s 993 with hs1 | hs1
    · have : 500 * s + 1 * s' ≤ 495996 := by omega
      have := Nat.mul_le_mul_left N this
      have : min Q.card (ℓ + 2 - Q.card) ≤ Q.card := min_le_left _ _
      omega
    · have : 1 * s + 500 * s' ≤ 495996 := by omega
      have := Nat.mul_le_mul_left N this
      have : min Q.card (ℓ + 2 - Q.card) ≤ ℓ + 2 - Q.card := min_le_right _ _
      have hq : Q.card ≤ ℓ + 2 := by have := card_le_univ Q; rwa [Fintype.card_fin] at this
      omega
  omega

end Whole

end WalkFacts

end Redundancy
