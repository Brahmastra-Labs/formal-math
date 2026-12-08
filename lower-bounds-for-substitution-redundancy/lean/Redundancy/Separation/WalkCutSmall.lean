import Redundancy.Separation.WalkCutFirstMoment

/-!
# Small label unions

The first moment over small label unions, and by complement over co-small ones. Serves Proposition
9.
-/

/-! ## Small label unions

Let `Q` be a set of positions with `ρ` runs and `κ_i` rows in class `i`.
* `card_Fev_le_K`: if every `κ_i ≤ K` and `|Q| = 6 k`, then
  `|Fev Q| N^{5k} ≤ (N!)^{1986} K^{5k}`.
* `small_term`: with `k ≥ 1`, `28 ρ < k`, `300 k ≤ 1986 N`, `154 K ≤ 6 k`:
  `C(m, ρ) C(6k + ρ, ρ) (K / N)^{5k} ≤ 4^{-k}`. -/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions

/-! ### Rows of a set with few runs -/

section Rows

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

theorem pos_succ (k : Fin 1986) (hk : k.val + 1 < 1986) (r : Fin N) :
    pos hM ⟨k.val + 1, hk⟩ r = pos hM k r + 1 := by
  have h1 := pos_lt hM ⟨k.val + 1, hk⟩ r
  ext
  rw [Fin.val_add, Fin.val_one]
  simp only [pos]
  simp only at h1
  rw [Nat.mod_eq_of_lt (by omega)]
  ring

theorem card_rows_le_succ (Q : Finset (Fin (ℓ + 2))) (k : Fin 1986) (hk : k.val + 1 < 1986) :
    (rows hM Q k).card ≤ (rows hM Q ⟨k.val + 1, hk⟩).card +
      ((ends Q).filter fun p => cls hM p = k).card := by
  have h1 : rows hM Q k ⊆ rows hM Q ⟨k.val + 1, hk⟩ ∪ (rows hM Q k \ rows hM Q ⟨k.val + 1, hk⟩) :=
    fun r hr => by
      by_cases h : r ∈ rows hM Q ⟨k.val + 1, hk⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hr, h⟩)
  have h2 : (rows hM Q k \ rows hM Q ⟨k.val + 1, hk⟩).card ≤
      ((ends Q).filter fun p => cls hM p = k).card := by
    refine card_le_card_of_injOn (fun r => pos hM k r) (fun r hr => ?_) (fun r _ r' _ h => ?_)
    · obtain ⟨hr1, hr2⟩ := mem_sdiff.mp (mem_coe.mp hr)
      simp only [rows, mem_filter, mem_univ, true_and] at hr1 hr2
      simp only [coe_filter, Set.mem_ofPred_eq, ends, mem_filter]
      refine ⟨⟨hr1, ?_⟩, cls_pos hM k r⟩
      rw [← pos_succ hM k hk r]
      exact hr2
    · have := congrArg (row hM) h
      simp only [row_pos] at this
      exact this
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left h2 _))

theorem card_rows_le_path (Q : Finset (Fin (ℓ + 2))) :
    ∀ d : ℕ, ∀ i j : Fin 1986, j.val = i.val + d →
      (rows hM Q i).card ≤ (rows hM Q j).card +
        ((ends Q).filter fun p => i.val ≤ (cls hM p).val ∧ (cls hM p).val < j.val).card := by
  intro d
  induction d with
  | zero =>
    intro i j h
    have : i = j := Fin.ext (by omega)
    subst this
    exact Nat.le_add_right _ _
  | succ d ih =>
    intro i j h
    have hj' : i.val + d < 1986 := by omega
    set j' : Fin 1986 := ⟨i.val + d, hj'⟩
    have h1 := ih i j' rfl
    have hj'v : j'.val = i.val + d := rfl
    have hjj : j = ⟨j'.val + 1, by simp only [j']; omega⟩ := Fin.ext (by simp only [j']; omega)
    have h2 := card_rows_le_succ hM Q j' (by simp only [j']; omega)
    rw [← hjj] at h2
    have hsub : ((ends Q).filter fun p => i.val ≤ (cls hM p).val ∧ (cls hM p).val < j'.val) ∪
        ((ends Q).filter fun p => cls hM p = j') ⊆
        (ends Q).filter fun p => i.val ≤ (cls hM p).val ∧ (cls hM p).val < j.val := by
      intro p hp
      simp only [mem_union, mem_filter] at hp ⊢
      rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2⟩
      · exact ⟨hp1, hp2, by omega⟩
      · have := congrArg Fin.val hp2
        exact ⟨hp1, by omega, by omega⟩
    have hdisj : Disjoint ((ends Q).filter fun p => i.val ≤ (cls hM p).val ∧
        (cls hM p).val < j'.val) ((ends Q).filter fun p => cls hM p = j') := by
      rw [disjoint_left]
      intro p hp hp'
      simp only [mem_filter] at hp hp'
      rw [hp'.2] at hp
      exact absurd hp.2.2 (lt_irrefl _)
    have h3 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h3
    omega

theorem card_rows_le_of_le (Q : Finset (Fin (ℓ + 2))) {i j : Fin 1986} (hij : i ≤ j) :
    (rows hM Q i).card ≤ (rows hM Q j).card + (ends Q).card := by
  have := card_rows_le_path hM Q (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
  exact this.trans (Nat.add_le_add_left (card_filter_le _ _) _)

theorem rows_compl (Q : Finset (Fin (ℓ + 2))) (i : Fin 1986) :
    rows hM Qᶜ i = (rows hM Q i)ᶜ := by
  ext r
  simp [rows]

/-- **Classes of a set with `ρ` runs differ by at most `ρ` rows.** -/
theorem card_rows_le_add (Q : Finset (Fin (ℓ + 2))) (i j : Fin 1986) :
    (rows hM Q i).card ≤ (rows hM Q j).card + (ends Q).card := by
  rcases le_total i j with h | h
  · exact card_rows_le_of_le hM Q h
  · have h1 := card_rows_le_of_le hM Qᶜ h
    rw [rows_compl, rows_compl, card_compl, card_compl, Fintype.card_fin,
      card_ends_compl] at h1
    have hi : (rows hM Q i).card ≤ N := by
      have := card_le_univ (rows hM Q i); rwa [Fintype.card_fin] at this
    have hj : (rows hM Q j).card ≤ N := by
      have := card_le_univ (rows hM Q j); rwa [Fintype.card_fin] at this
    omega

theorem exists_card_rows_le (Q : Finset (Fin (ℓ + 2))) :
    ∃ j : Fin 1986, 1986 * (rows hM Q j).card ≤ Q.card := by
  by_contra h
  push Not at h
  have := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 1986))) univ_nonempty
    (f := fun _ => Q.card) (g := fun j => 1986 * (rows hM Q j).card) fun j _ => h j
  rw [← mul_sum, sum_card_rows, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- **Few runs spread a set evenly**: if `168 ρ < |Q|`, every class has `154 κ_i < |Q|`. -/
theorem card_rows_lt_of_runs (Q : Finset (Fin (ℓ + 2))) (h : 168 * (ends Q).card < Q.card)
    (i : Fin 1986) : 154 * (rows hM Q i).card < Q.card := by
  obtain ⟨j, hj⟩ := exists_card_rows_le hM Q
  have := card_rows_le_add hM Q i j
  omega

end Rows

/-! ### The weight of `Fev Q` with a class bound -/

section Weight

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

/-- **`|Fev Q| N^{5k} ≤ (N!)^{1986} K^{5k}`** when `|Q| = 6 k` and every class has at most `K`
rows. -/
theorem card_Fev_le_K (Q : Finset (Fin (ℓ + 2))) {K : ℕ}
    (hK : ∀ i, (rows hM Q i).card ≤ K) :
    (Fev hM Q).card = 0 ∨ ∃ k, Q.card = 6 * k ∧
      (Fev hM Q).card * N ^ (5 * k) ≤ N.factorial ^ 1986 * K ^ (5 * k) := by
  rw [Fev, Fintype.card_piFinset]
  by_cases hall : ∀ i, (if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
      univ.filter fun σ : Equiv.Perm (Fin N) =>
        (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).Nonempty
  swap
  · left
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact prod_eq_zero (mem_univ i) (by rw [hi, card_empty])
  right
  have hcons : ∀ i, (rows hM Q i).card = (rows hM Q (rep i)).card := by
    intro i
    by_cases hi : i.val < 331
    · exact congrArg (fun j => (rows hM Q j).card) (rep_of_lt hi).symm
    · obtain ⟨σ, hσ⟩ := hall i
      rw [if_neg hi, mem_filter] at hσ
      rw [← hσ.2, card_map]
  set k := ∑ j ∈ univ.filter (fun j : Fin 1986 => j.val < 331), (rows hM Q j).card with hK0
  have hsum6 : Q.card = 6 * k := by
    rw [← sum_card_rows hM Q, sum_congr rfl fun i _ => hcons i,
      sum_rep (fun j => (rows hM Q j).card)]
  refine ⟨k, hsum6, ?_⟩
  set e : Fin 1986 → ℕ := fun i => if i.val < 331 then 0 else (rows hM Q i).card with he
  have hesum : ∑ i, e i = 5 * k := by
    have h1 := sum_card_rows hM Q
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 1986 => i.val < 331)] at h1
    have h2 : ∑ i, e i = ∑ i ∈ univ.filter (fun i : Fin 1986 => ¬ i.val < 331),
        (rows hM Q i).card := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 1986 => i.val < 331)]
      rw [sum_eq_zero fun i hi => by simp only [he, if_pos (mem_filter.mp hi).2], zero_add]
      exact sum_congr rfl fun i hi => by simp only [he, if_neg (mem_filter.mp hi).2]
    rw [h2]
    rw [← hK0] at h1
    omega
  have hle : ∀ i, (if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
      univ.filter fun σ : Equiv.Perm (Fin N) =>
        (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card * N ^ e i ≤
      N.factorial * K ^ e i := by
    intro i
    by_cases hi : i.val < 331
    · simp only [if_pos hi, he, pow_zero, mul_one, card_univ, Fintype.card_perm,
        Fintype.card_fin, le_refl]
    · simp only [if_neg hi, he]
      have hj : (rows hM Q i).card ≤ N := (card_le_univ _).trans (Fintype.card_fin N).le
      calc (univ.filter fun σ : Equiv.Perm (Fin N) =>
            (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card * N ^ (rows hM Q i).card
          ≤ (rows hM Q i).card.factorial * (N - (rows hM Q i).card).factorial *
              N ^ (rows hM Q i).card :=
            Nat.mul_le_mul_right _ (card_perm_map_le _ _)
        _ ≤ N.factorial * (rows hM Q i).card ^ (rows hM Q i).card := fact_mul_pow_le hj
        _ ≤ N.factorial * K ^ (rows hM Q i).card :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hK i) _)
  rw [← hesum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  calc ∏ i, ((if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
          univ.filter fun σ : Equiv.Perm (Fin N) =>
            (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card * N ^ e i)
      ≤ ∏ i : Fin 1986, (N.factorial * K ^ e i) := prod_le_prod' fun i _ => hle i
    _ = N.factorial ^ 1986 * ∏ i, K ^ e i := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

end Weight

/-! ### The numeric side -/

theorem choose_pow_le (a b : ℕ) : ∀ c : ℕ, a.choose b ^ c ≤ (c * a).choose (c * b)
  | 0 => by simp
  | c + 1 => by
    rw [pow_succ]
    refine (Nat.mul_le_mul_right _ (choose_pow_le a b c)).trans ?_
    have := choose_mul_choose_le (c * a) a (c * b) b
    rwa [show c * a + a = (c + 1) * a by ring, show c * b + b = (c + 1) * b by ring] at this

theorem choose_le_choose_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- The constant inequality of the small regime. -/
theorem small_const :
    84 * 1986 ^ 140 * 2 ^ 196 * 6 ^ 140 * 4 ^ 28 ≤ 154 ^ 140 * 300 ^ 139 := by
  norm_num

theorem small_term_nat {N k ρ K : ℕ} (hk : 1 ≤ k) (hρ : 28 * ρ < k) (hkN : 300 * k ≤ 1986 * N)
    (hK : 154 * K ≤ 6 * k) :
    ((1986 * N).choose ρ * (6 * k + ρ).choose ρ) ^ 28 * K ^ (140 * k) * 4 ^ (28 * k) ≤
      N ^ (140 * k) := by
  set M := 1986 * N with hMdef
  -- `C(M, ρ)^28 k^k ≤ (84 M)^k`
  have hA : (M.choose ρ) ^ 28 * k ^ k ≤ (84 * M) ^ k := by
    have h1 := choose_pow_le M ρ 28
    have hk2 : k ≤ 28 * M / 2 := by omega
    have h2 := choose_le_choose_of_le_half (n := 28 * M) (show 28 * ρ ≤ k by omega) hk2
    have h3 := choose_mul_fact_le (28 * M) k
    have h4 := fact_pow_le k
    calc M.choose ρ ^ 28 * k ^ k ≤ (28 * M).choose k * (3 ^ k * k.factorial) :=
          Nat.mul_le_mul (h1.trans h2) h4
      _ = 3 ^ k * ((28 * M).choose k * k.factorial) := by ring
      _ ≤ 3 ^ k * (28 * M) ^ k := Nat.mul_le_mul_left _ h3
      _ = (84 * M) ^ k := by rw [← mul_pow]; ring_nf
  have hB : ((6 * k + ρ).choose ρ) ^ 28 ≤ (2 ^ 196) ^ k := by
    rw [← pow_mul]
    calc ((6 * k + ρ).choose ρ) ^ 28 ≤ (2 ^ (6 * k + ρ)) ^ 28 :=
          Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) 28
      _ = 2 ^ (28 * (6 * k + ρ)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (196 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC : ((154 * K) ^ 140) ^ k ≤ ((6 * k) ^ 140) ^ k :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left hK _) _
  -- the base inequality
  have hbase : 84 * M * 2 ^ 196 * (6 * k) ^ 140 * 4 ^ 28 * 300 ^ 139 ≤
      N ^ 140 * k * 154 ^ 140 * 300 ^ 139 := by
    have h1 : k ^ 140 * 300 ^ 139 ≤ k * M ^ 139 := by
      calc k ^ 140 * 300 ^ 139 = k * (300 * k) ^ 139 := by ring
        _ ≤ k * M ^ 139 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkN _)
    calc 84 * M * 2 ^ 196 * (6 * k) ^ 140 * 4 ^ 28 * 300 ^ 139
        = (84 * 2 ^ 196 * 6 ^ 140 * 4 ^ 28) * M * (k ^ 140 * 300 ^ 139) := by ring
      _ ≤ (84 * 2 ^ 196 * 6 ^ 140 * 4 ^ 28) * M * (k * M ^ 139) := Nat.mul_le_mul_left _ h1
      _ = (84 * 1986 ^ 140 * 2 ^ 196 * 6 ^ 140 * 4 ^ 28) * (N ^ 140 * k) := by rw [hMdef]; ring
      _ ≤ (154 ^ 140 * 300 ^ 139) * (N ^ 140 * k) := Nat.mul_le_mul_right _ small_const
      _ = N ^ 140 * k * 154 ^ 140 * 300 ^ 139 := by ring
  have hpow := Nat.pow_le_pow_left hbase k
  set P := ((M.choose ρ) * (6 * k + ρ).choose ρ) ^ 28 * K ^ (140 * k) * 4 ^ (28 * k)
  have hpos : 0 < k ^ k * (154 ^ 140) ^ k * (300 ^ 139) ^ k := by positivity
  refine Nat.le_of_mul_le_mul_right (c := k ^ k * (154 ^ 140) ^ k * (300 ^ 139) ^ k) ?_ hpos
  have eP : P * (k ^ k * (154 ^ 140) ^ k * (300 ^ 139) ^ k) =
      (M.choose ρ ^ 28 * k ^ k) * (6 * k + ρ).choose ρ ^ 28 * ((154 * K) ^ 140) ^ k *
        (4 ^ 28) ^ k * (300 ^ 139) ^ k := by
    simp only [P, ← pow_mul, mul_pow]
    ring
  rw [eP]
  calc (M.choose ρ ^ 28 * k ^ k) * (6 * k + ρ).choose ρ ^ 28 * ((154 * K) ^ 140) ^ k *
        (4 ^ 28) ^ k * (300 ^ 139) ^ k
      ≤ (84 * M) ^ k * (2 ^ 196) ^ k * ((6 * k) ^ 140) ^ k * (4 ^ 28) ^ k * (300 ^ 139) ^ k := by
        gcongr
    _ = (84 * M * 2 ^ 196 * (6 * k) ^ 140 * 4 ^ 28 * 300 ^ 139) ^ k := by
        simp only [mul_pow]
    _ ≤ (N ^ 140 * k * 154 ^ 140 * 300 ^ 139) ^ k := hpow
    _ = N ^ (140 * k) * (k ^ k * (154 ^ 140) ^ k * (300 ^ 139) ^ k) := by
        simp only [mul_pow, ← pow_mul]
        ring

/-- **The small-regime term**: `C(m, ρ) C(6k + ρ, ρ) (K / N)^{5k} ≤ 4^{-k}`. -/
theorem small_term {N k ρ K : ℕ} (hk : 1 ≤ k) (hρ : 28 * ρ < k) (hkN : 300 * k ≤ 1986 * N)
    (hK : 154 * K ≤ 6 * k) :
    (((1986 * N).choose ρ * (6 * k + ρ).choose ρ : ℕ) : ℝ) * ((K : ℝ) / N) ^ (5 * k) ≤
      (1 / 4 : ℝ) ^ k := by
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := small_term_nat hk hρ hkN hK
  set A := (1986 * N).choose ρ * (6 * k + ρ).choose ρ
  have h' : ((A : ℝ) ^ 28 * (K : ℝ) ^ (140 * k) * 4 ^ (28 * k)) ≤ (N : ℝ) ^ (140 * k) := by
    exact_mod_cast h
  set T := (A : ℝ) * ((K : ℝ) / N) ^ (5 * k)
  have hT0 : 0 ≤ T := by positivity
  have key : (T * 4 ^ k) ^ 28 ≤ 1 := by
    have e : (T * 4 ^ k) ^ 28 = ((A : ℝ) ^ 28 * (K : ℝ) ^ (140 * k) * 4 ^ (28 * k)) /
        (N : ℝ) ^ (140 * k) := by
      simp only [T]
      rw [div_pow, mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show 5 * k * 28 = 140 * k by ring, show k * 28 = 28 * k by ring]
      field_simp
    rw [e, div_le_one (by positivity)]
    exact h'
  have h1 : T * 4 ^ k ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow₀ hc (show 28 ≠ 0 by norm_num)
    linarith
  calc T = T * 4 ^ k / 4 ^ k := by field_simp
    _ ≤ 1 / 4 ^ k := div_le_div_of_nonneg_right h1 (by positivity)
    _ = (1 / 4 : ℝ) ^ k := by rw [one_div_pow]

/-! ### The sum over small label unions -/

theorem two_pow_ge (k : ℕ) (hk : 16 ≤ k) : 2 ^ 11 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ]; omega

theorem sum_half_pow_le (R : ℕ) : ∑ k ∈ Icc 1 R, (1 / 2 : ℝ) ^ k ≤ 2 := by
  refine le_trans ?_ (sum_geometric_two_le (R + 1))
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
  have := (mem_Icc.mp hk).2
  exact mem_range.mpr (by omega)

theorem map_compl_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (R : Finset (Fin N)) :
    Rᶜ.map σ.toEmbedding = (R.map σ.toEmbedding)ᶜ := by
  ext y
  simp only [mem_map, mem_compl, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    exact hx (σ.injective h ▸ hx')
  · intro hy
    exact ⟨σ.symm y, fun h => hy ⟨_, h, by simp⟩, by simp⟩

section SmallSum

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

/-- **`Fev Qᶜ = Fev Q`.** -/
theorem Fev_compl (Q : Finset (Fin (ℓ + 2))) : Fev hM Qᶜ = Fev hM Q := by
  unfold Fev
  congr 1
  funext i
  split_ifs
  · rfl
  · ext σ
    simp only [mem_filter, mem_univ, true_and, rows_compl, map_compl_perm, compl_inj_iff]

/-- The small label unions of `cutSets`. -/
def smallCut (t : ℕ) : Finset (Finset (Fin (ℓ + 2))) :=
  (cutSets (ℓ + 2) t).filter fun Q => 50 * Q.card ≤ ℓ + 2

/-- The co-small label unions of `cutSets`. -/
def cosmallCut (t : ℕ) : Finset (Finset (Fin (ℓ + 2))) :=
  (cutSets (ℓ + 2) t).filter fun Q => 50 * (ℓ + 2 - Q.card) ≤ ℓ + 2

/-- The middle label unions of `cutSets`. -/
def midCut (t : ℕ) : Finset (Finset (Fin (ℓ + 2))) :=
  (cutSets (ℓ + 2) t).filter fun Q => ℓ + 2 < 50 * Q.card ∧ ℓ + 2 < 50 * (ℓ + 2 - Q.card)

/-- The small label unions with `|Q| = 6 k` and `ρ` runs. -/
def smallFam (t k ρ : ℕ) : Finset (Finset (Fin (ℓ + 2))) :=
  univ.filter fun Q => (Q ≠ univ ∧ Q.card ≤ 6 * k ∧ (starts Q).card = ρ) ∧ Q.card = 6 * k ∧
    28 * ρ < k ∧ 300 * k ≤ ℓ + 2 ∧ 7 * t < 50 * k ∧ ∀ i, (rows hM Q i).card ≤ 6 * k / 154

theorem card_smallFam_le (t k ρ : ℕ) :
    (smallFam hM t k ρ).card ≤ (ℓ + 2).choose ρ * (6 * k + ρ).choose ρ := by
  refine (card_le_card fun Q hQ => ?_).trans (card_runs_le (6 * k) ρ)
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hQ).2.1⟩

theorem sum_biUnion_le' {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

theorem small_sub (t : ℕ) :
    (smallCut t).filter (fun Q => (Fev hM Q).card ≠ 0) ⊆ (Icc 1 (ℓ + 2)).biUnion fun k =>
      (range (k + 1)).biUnion fun ρ => smallFam hM t k ρ := by
  intro Q hQ'
  obtain ⟨hQ, hne⟩ := mem_filter.mp hQ'
  obtain ⟨hQc, hQs⟩ := mem_filter.mp hQ
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hQc
  have hq : Q.card ≤ ℓ + 2 := by have := card_le_univ Q; rwa [Fintype.card_fin] at this
  have hmin : min Q.card (ℓ + 2 - Q.card) = Q.card := min_eq_left (by omega)
  rw [hmin] at h1 h2
  have hK : ∀ i, (rows hM Q i).card ≤ Q.card / 154 := fun i => by
    have := card_rows_lt_of_runs hM Q h1 i
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  rcases card_Fev_le_K hM Q hK with h0 | ⟨k, hk, -⟩
  · exact absurd h0 hne
  have hρ := card_starts Q
  rw [mem_biUnion]
  refine ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [mem_biUnion]
  refine ⟨(starts Q).card, mem_range.mpr (by omega), ?_⟩
  refine mem_filter.mpr ⟨mem_univ _, ⟨fun h => ?_, by omega, rfl⟩, hk, by omega, by omega,
    by omega, fun i => by rw [← hk]; exact hK i⟩
  rw [h, card_univ, Fintype.card_fin] at hQs
  omega

theorem card_Fev_smallFam_le {t k ρ : ℕ} {Q : Finset (Fin (ℓ + 2))}
    (hQ : Q ∈ smallFam hM t k ρ) :
    ((Fev hM Q).card : ℝ) ≤ (N.factorial : ℝ) ^ 1986 * (((6 * k / 154 : ℕ) : ℝ) / N) ^ (5 * k) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast pos_of_hM hM
  obtain ⟨-, hk, -, -, -, hK⟩ := (mem_filter.mp hQ).2
  rcases card_Fev_le_K hM Q hK with h0 | ⟨k', hk', h⟩
  · have h0' : ((Fev hM Q).card : ℝ) = 0 := by exact_mod_cast h0
    have : (0 : ℝ) ≤ (N.factorial : ℝ) ^ 1986 * (((6 * k / 154 : ℕ) : ℝ) / N) ^ (5 * k) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    linarith
  · have hkk : k' = k := by omega
    subst hkk
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hN _)]
    exact_mod_cast h

theorem smallFam_term_le (t k ρ : ℕ) (ht : 112 ≤ t) :
    ((smallFam hM t k ρ).card : ℝ) *
        ((N.factorial : ℝ) ^ 1986 * (((6 * k / 154 : ℕ) : ℝ) / N) ^ (5 * k)) ≤
      (N.factorial : ℝ) ^ 1986 * (1 / 2 ^ 11 * (1 / 2 : ℝ) ^ k / (k + 1)) := by
  have hF : (0 : ℝ) < (N.factorial : ℝ) ^ 1986 := by positivity
  rcases (smallFam hM t k ρ).eq_empty_or_nonempty with he | ⟨Q, hQ⟩
  · rw [he, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨-, -, h28, h300, h7, -⟩ := (mem_filter.mp hQ).2
  have hk1 : 1 ≤ k := by omega
  have hk16 : 16 ≤ k := by omega
  have hterm := small_term (N := N) (k := k) (ρ := ρ) (K := 6 * k / 154) hk1 h28 (by omega)
    (Nat.mul_div_le _ _)
  have hcard : ((smallFam hM t k ρ).card : ℝ) ≤
      (((1986 * N).choose ρ * (6 * k + ρ).choose ρ : ℕ) : ℝ) := by
    rw [← hM]
    exact_mod_cast card_smallFam_le hM t k ρ
  have h2 : (1 / 4 : ℝ) ^ k ≤ 1 / 2 ^ 11 * (1 / 2 : ℝ) ^ k / (k + 1) := by
    have hp := two_pow_ge k hk16
    have hp' : (2 : ℝ) ^ 11 * (k + 1) ≤ 2 ^ k := by exact_mod_cast hp
    rw [le_div_iff₀ (by positivity), show (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k by
      rw [← mul_pow]; norm_num]
    have : (1 / 2 : ℝ) ^ k * (k + 1) ≤ 1 / 2 ^ 11 := by
      rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity)
        (by positivity)]
      linarith
    calc (1 / 2 : ℝ) ^ k * (1 / 2) ^ k * (k + 1) = (1 / 2) ^ k * ((1 / 2) ^ k * (k + 1)) := by
          ring
      _ ≤ (1 / 2) ^ k * (1 / 2 ^ 11) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / 2 ^ 11 * (1 / 2) ^ k := by ring
  have hW : (0 : ℝ) ≤ (((6 * k / 154 : ℕ) : ℝ) / N) ^ (5 * k) := by positivity
  calc ((smallFam hM t k ρ).card : ℝ) *
        ((N.factorial : ℝ) ^ 1986 * (((6 * k / 154 : ℕ) : ℝ) / N) ^ (5 * k))
      = (N.factorial : ℝ) ^ 1986 * (((smallFam hM t k ρ).card : ℝ) *
          (((6 * k / 154 : ℕ) : ℝ) / N) ^ (5 * k)) := by ring
    _ ≤ (N.factorial : ℝ) ^ 1986 * ((((1986 * N).choose ρ * (6 * k + ρ).choose ρ : ℕ) : ℝ) *
          (((6 * k / 154 : ℕ) : ℝ) / N) ^ (5 * k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hW) hF.le
    _ ≤ (N.factorial : ℝ) ^ 1986 * (1 / 2 ^ 11 * (1 / 2 : ℝ) ^ k / (k + 1)) :=
        mul_le_mul_of_nonneg_left (hterm.trans h2) hF.le

/-- **Small label unions carry at most `2^{-10}` of the first moment.** -/
theorem sum_small_le {t : ℕ} (ht : 112 ≤ t) :
    ((∑ Q ∈ smallCut t, (Fev hM Q).card : ℕ) : ℝ) ≤ (N.factorial : ℝ) ^ 1986 / 2 ^ 10 := by
  have hF : (0 : ℝ) ≤ (N.factorial : ℝ) ^ 1986 := by positivity
  have hnat : ∑ Q ∈ smallCut t, (Fev hM Q).card ≤ ∑ k ∈ Icc 1 (ℓ + 2),
      ∑ ρ ∈ range (k + 1), ∑ Q ∈ smallFam hM t k ρ, (Fev hM Q).card := by
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset (small_sub hM t)).trans ?_
    refine (sum_biUnion_le' _ _ _).trans (sum_le_sum fun k _ => ?_)
    exact sum_biUnion_le' _ _ _
  refine (Nat.cast_le.mpr hnat).trans ?_
  push_cast
  calc ∑ k ∈ Icc 1 (ℓ + 2), ∑ ρ ∈ range (k + 1), ∑ Q ∈ smallFam hM t k ρ,
          ((Fev hM Q).card : ℝ)
      ≤ ∑ k ∈ Icc 1 (ℓ + 2), (N.factorial : ℝ) ^ 1986 * (1 / 2 ^ 11 * (1 / 2 : ℝ) ^ k) := by
        refine sum_le_sum fun k _ => ?_
        calc ∑ ρ ∈ range (k + 1), ∑ Q ∈ smallFam hM t k ρ, ((Fev hM Q).card : ℝ)
            ≤ ∑ ρ ∈ range (k + 1),
                (N.factorial : ℝ) ^ 1986 * (1 / 2 ^ 11 * (1 / 2 : ℝ) ^ k / (k + 1)) := by
              refine sum_le_sum fun ρ _ => ?_
              refine le_trans ?_ (smallFam_term_le hM t k ρ ht)
              rw [← nsmul_eq_mul]
              exact sum_le_card_nsmul _ _ _ fun Q hQ => card_Fev_smallFam_le hM hQ
          _ = (N.factorial : ℝ) ^ 1986 * (1 / 2 ^ 11 * (1 / 2 : ℝ) ^ k) := by
              rw [sum_const, card_range, nsmul_eq_mul]
              push_cast
              field_simp
    _ = (N.factorial : ℝ) ^ 1986 * (1 / 2 ^ 11) * ∑ k ∈ Icc 1 (ℓ + 2), (1 / 2 : ℝ) ^ k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => by ring
    _ ≤ (N.factorial : ℝ) ^ 1986 * (1 / 2 ^ 11) * 2 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_le _) (by positivity)
    _ = (N.factorial : ℝ) ^ 1986 / 2 ^ 10 := by ring

/-- **Co-small label unions are complements of small ones.** -/
theorem sum_cosmall_le (t : ℕ) :
    ∑ Q ∈ cosmallCut t, (Fev hM Q).card ≤ ∑ Q ∈ smallCut t, (Fev hM Q).card := by
  calc ∑ Q ∈ cosmallCut t, (Fev hM Q).card = ∑ Q ∈ cosmallCut t, (Fev hM Qᶜ).card :=
        sum_congr rfl fun Q _ => by rw [Fev_compl]
    _ = ∑ Q ∈ (cosmallCut t).image compl, (Fev hM Q).card :=
        (sum_image (f := fun Q => (Fev hM Q).card) (g := compl) (s := cosmallCut t)
          fun _ _ _ _ h => compl_inj_iff.mp h).symm
    _ ≤ ∑ Q ∈ smallCut t, (Fev hM Q).card := by
        refine sum_le_sum_of_subset fun Q' hQ' => ?_
        rw [mem_image] at hQ'
        obtain ⟨Q, hQ, hQQ⟩ := hQ'
        rw [← hQQ]
        obtain ⟨hQc, hQs⟩ := mem_filter.mp hQ
        obtain ⟨-, h1, h2⟩ := mem_filter.mp hQc
        have hq : Q.card ≤ ℓ + 2 := by have := card_le_univ Q; rwa [Fintype.card_fin] at this
        have hc : Qᶜ.card = ℓ + 2 - Q.card := by rw [card_compl, Fintype.card_fin]
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by omega⟩
        · rw [card_ends_compl, hc, show ℓ + 2 - (ℓ + 2 - Q.card) = Q.card by omega, min_comm]
          exact h1
        · rw [hc, show ℓ + 2 - (ℓ + 2 - Q.card) = Q.card by omega, min_comm]
          exact h2

theorem sum_union_le' {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have := sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  omega

end SmallSum

end WalkFacts

end Redundancy
