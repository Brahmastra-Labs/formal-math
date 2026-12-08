import Redundancy.Models.LayeredXor.Cut

/-!
# Unique neighbours at linear scale: first moment

A first moment over variable sets that no triple meets in exactly one variable. Used for Theorem 1
and Proposition 10.
-/

/-! ## No-unique-neighbour sets are rare up to `n / 64`

The moved core of an inert substitution meets no constraint in exactly one
variable. Here we show that on most samples of the layered model, every variable set `S`
with `s₀ ≤ |S| ≤ n / 64` is met in exactly one variable by some position outside any `L` given
positions.

* **Patterns** (`card_no1Pat_le`). A slot set meeting no triple in exactly one slot meets each
  triple it touches in two or three slots: it is a choice of `j` triples, with `2j ≤ s ≤ 3j`,
  and for each one of the four subsets of size `≥ 2`. So at most `∑ C(N, j) 4^j`.
* **One term** (`choose_mul_four_pow_le`). `C(N, j) 4^j ≤ 3 (N + 1) r^j C(3N, 2j)`
  with `r = 8 s / (3 n)`, and `C(3N, 2j) ≤ C(3N, s)` below the middle.
* **One layer** (`card_layerNo1_le`): at most `n! · K · r^{⌊(s − 3o)/3⌋}` permutations, with
  `K = 8^o (3o + 1)(s + 1) · 3 (N + 1)`.
* **All layers, all `S` and `O`** (`card_unBad_le`). `C(n, s) r^{2s} ≤ (64 s / (3n))^s ≤ 3^{-s}`
  for `s ≤ n / 64`; summing, at most `(n!)^6 · poly · 3^{-s₀}`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

variable {N : ℕ}

/-! ### Patterns -/

/-- `X` meets no triple outside `O'` in exactly one slot. -/
def PatNo1 (O' : Finset (Fin N)) (X : Finset (Fin (N * 3))) : Prop :=
  ∀ t, t ∉ O' → (corners X t).card ≠ 1

instance (O' : Finset (Fin N)) : DecidablePred (PatNo1 O') := fun _ => by
  unfold PatNo1; infer_instance

/-- The number of slot sets of size `s'` meeting no triple in exactly one slot. -/
noncomputable def no1Pat (N s' : ℕ) : ℕ :=
  (((univ : Finset (Fin (N * 3))).powersetCard s').filter (PatNo1 ∅)).card

/-- **Exceptions cost a factor `8^{|O'|}`.** -/
theorem card_patNo1_le (O' : Finset (Fin N)) (s : ℕ) :
    (((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatNo1 O')).card ≤
      8 ^ O'.card * ∑ c ∈ Finset.range (3 * O'.card + 1), no1Pat N (s - c) := by
  classical
  set A := oSlots O'
  let Y : ℕ → Finset (Finset (Fin (N * 3))) := fun c =>
    ((univ : Finset (Fin (N * 3))).powersetCard (s - c)).filter (PatNo1 ∅)
  have hmap : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatNo1 O'),
      (X ∩ A, X \ A) ∈ A.powerset ×ˢ (Finset.range (3 * O'.card + 1)).biUnion Y := by
    intro X hX
    obtain ⟨hXs, hXe⟩ := Finset.mem_filter.mp hX
    have hXc := (Finset.mem_powersetCard.mp hXs).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    have hle : (X ∩ A).card ≤ 3 * O'.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans (card_oSlots O').le
    refine Finset.mem_biUnion.mpr ⟨(X ∩ A).card, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      fun t _ => ?_⟩
    · show (X \ A).card = s - (X ∩ A).card
      have := Finset.card_sdiff_add_card_inter X A
      omega
    · by_cases ht : t ∈ O'
      · have : corners (X \ A) t = ∅ := by
          ext c
          simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.notMem_empty, iff_false, not_and, not_not]
          exact fun _ => slot_mem_oSlots.mpr ht
        rw [this]; simp
      · have : corners (X \ A) t = corners X t := by
          ext c
          simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h' => ht (slot_mem_oSlots.mp h')⟩⟩
        rw [this]; exact hXe t ht
  have hinj : Set.InjOn (fun X : Finset (Fin (N * 3)) => (X ∩ A, X \ A))
      (((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatNo1 O') : Set _) := by
    intro X _ X' _ h
    simp only [Prod.mk.injEq] at h
    ext x
    by_cases hA : x ∈ A
    · have := Finset.ext_iff.mp h.1 x
      simpa [hA] using this
    · have := Finset.ext_iff.mp h.2 x
      simpa [hA] using this
  calc _ ≤ (A.powerset ×ˢ (Finset.range (3 * O'.card + 1)).biUnion Y).card :=
        Finset.card_le_card_of_injOn _ hmap hinj
    _ ≤ A.powerset.card * ∑ c ∈ Finset.range (3 * O'.card + 1), (Y c).card := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = 8 ^ O'.card * ∑ c ∈ Finset.range (3 * O'.card + 1), no1Pat N (s - c) := by
        rw [Finset.card_powerset, card_oSlots, pow_mul]
        norm_num
        rfl

/-- The subsets of a triple with at least two corners (there are four). -/
def bigCorners : Finset (Finset (Fin 3)) := univ.filter fun c => 2 ≤ c.card

theorem card_bigCorners : bigCorners.card = 4 := by decide

/-- The encodings with `j` touched triples. -/
noncomputable def no1Codes (N j : ℕ) : Finset (Σ _ : Finset (Fin N), Fin N → Finset (Fin 3)) :=
  ((univ : Finset (Fin N)).powersetCard j).sigma fun J =>
    Fintype.piFinset fun t => if t ∈ J then bigCorners else {∅}

theorem card_no1Codes (N j : ℕ) : (no1Codes N j).card = N.choose j * 4 ^ j := by
  classical
  unfold no1Codes
  rw [Finset.card_sigma]
  rw [Finset.sum_congr rfl fun J hJ => (show
      (Fintype.piFinset fun t : Fin N => if t ∈ J then bigCorners else
        ({∅} : Finset (Finset (Fin 3)))).card = 4 ^ j by
    rw [Fintype.card_piFinset]
    rw [Finset.prod_congr rfl fun t _ => (show
        (if t ∈ J then bigCorners else ({∅} : Finset (Finset (Fin 3)))).card =
          if t ∈ J then 4 else 1 by
      split_ifs <;> simp [card_bigCorners])]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      (Finset.mem_powersetCard.mp hJ).2])]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem card_corners_le_three (X : Finset (Fin (N * 3))) (t : Fin N) :
    (corners X t).card ≤ 3 :=
  (Finset.card_le_univ _).trans (by simp)

/-- **Patterns with no single corner are few**: at most `∑ C(N, j) 4^j` over `2j ≤ s' ≤ 3j`. -/
theorem card_no1Pat_le (s' : ℕ) :
    no1Pat N s' ≤ ∑ j ∈ (Finset.range (s' + 1)).filter (fun j => 2 * j ≤ s' ∧ s' ≤ 3 * j),
      N.choose j * 4 ^ j := by
  classical
  set P := ((univ : Finset (Fin (N * 3))).powersetCard s').filter (PatNo1 ∅)
  let J : Finset (Fin (N * 3)) → Finset (Fin N) := fun X =>
    univ.filter fun t => (corners X t).Nonempty
  let F : Finset (Fin (N * 3)) → (Σ _ : Finset (Fin N), Fin N → Finset (Fin 3)) := fun X =>
    ⟨J X, corners X⟩
  have hbig : ∀ X ∈ P, ∀ t, (corners X t).Nonempty → 2 ≤ (corners X t).card := by
    intro X hX t ht
    have h1 := (Finset.mem_filter.mp hX).2 t (Finset.notMem_empty t)
    have h2 := ht.card_pos
    omega
  have hsum : ∀ X ∈ P, 2 * (J X).card ≤ s' ∧ s' ≤ 3 * (J X).card := by
    intro X hX
    have hXc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2
    have hs := card_eq_sum_corners X
    rw [hXc] at hs
    have e : ∑ t, (corners X t).card = ∑ t ∈ J X, (corners X t).card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    rw [e] at hs
    constructor
    · have : ∑ _t ∈ J X, 2 ≤ ∑ t ∈ J X, (corners X t).card :=
        Finset.sum_le_sum fun t ht => hbig X hX t (Finset.mem_filter.mp ht).2
      rw [Finset.sum_const, smul_eq_mul] at this
      omega
    · have : ∑ t ∈ J X, (corners X t).card ≤ ∑ _t ∈ J X, 3 :=
        Finset.sum_le_sum fun t _ => card_corners_le_three X t
      rw [Finset.sum_const, smul_eq_mul] at this
      omega
  set Jset := (Finset.range (s' + 1)).filter (fun j => 2 * j ≤ s' ∧ s' ≤ 3 * j)
  have hmapsto : ∀ X ∈ P, F X ∈ Jset.biUnion (no1Codes N) := by
    intro X hX
    obtain ⟨h1, h2⟩ := hsum X hX
    refine Finset.mem_biUnion.mpr ⟨(J X).card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), h1, h2⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Fintype.mem_piFinset.mpr fun t => ?_⟩
    by_cases ht : (corners X t).Nonempty
    · have htJ : t ∈ J X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      rw [if_pos htJ]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig X hX t ht⟩
    · have htJ : t ∉ J X := fun h => ht (Finset.mem_filter.mp h).2
      rw [if_neg htJ]
      show corners X t ∈ _
      rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact Finset.mem_singleton_self _
  have hinj : Set.InjOn F (P : Set _) := by
    intro X _ X' _ h
    have h2 : corners X = corners X' := eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
    ext x
    obtain ⟨t, c, rfl⟩ := exists_slot x
    have := Finset.ext_iff.mp (congrFun h2 t) c
    simpa [corners] using this
  calc no1Pat N s' = P.card := rfl
    _ ≤ (Jset.biUnion (no1Codes N)).card := Finset.card_le_card_of_injOn F hmapsto hinj
    _ ≤ ∑ j ∈ Jset, (no1Codes N j).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl fun j _ => card_no1Codes N j

/-! ### One term, one layer -/

theorem Gf_le_two_mul {x : ℝ} (hx : 0 ≤ x) : Gf x ≤ 2 * x := by
  unfold Gf
  have h1 : min x (1 / 2) ≤ x := min_le_left _ _
  have h0 : 0 ≤ min x (1 / 2) := le_min hx (by norm_num)
  nlinarith

/-- **One term**: `C(N, j) 4^j ≤ 3 (N + 1) r^j C(3N, s)`, `r = 8 s / (3 n)`, for `2j ≤ s ≤ 3N/2`. -/
theorem choose_mul_four_pow_le {N j s : ℕ} (hN : 0 < N) (hj : j ≤ N) (h2j : 2 * j ≤ s)
    (hs : 2 * s ≤ N * 3) :
    (N.choose j : ℝ) * 4 ^ j ≤
      3 * (N + 1) * (8 * s / (3 * (N * 3 : ℕ)) : ℝ) ^ j * ((N * 3).choose s : ℝ) := by
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast (show 0 < N * 3 by omega)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set x : ℝ := (s : ℝ) / (N * 3 : ℕ)
  have hx : 0 ≤ x := by positivity
  have hxj : (2 * j : ℝ) ≤ 3 * N * x := by
    have : 3 * (N : ℝ) * x = s := by
      simp only [x]; push_cast; field_simp
    rw [this]; exact_mod_cast h2j
  have h := choose_mul_three_pow_le hj hx hxj
  have hG := Gf_le_two_mul hx
  have hG0 := Gf_nonneg hx
  have hc : ((N * 3).choose (2 * j) : ℝ) ≤ ((N * 3).choose s : ℝ) := by
    exact_mod_cast choose_le_choose_of_le_half h2j (by omega)
  have er : (8 * s / (3 * (N * 3 : ℕ)) : ℝ) = 4 / 3 * (2 * x) := by
    simp only [x]; field_simp; ring
  rw [er]
  have e4 : (4 : ℝ) ^ j = 3 ^ j * (4 / 3) ^ j := by rw [← mul_pow]; norm_num
  calc (N.choose j : ℝ) * 4 ^ j = (N.choose j : ℝ) * 3 ^ j * (4 / 3) ^ j := by rw [e4]; ring
    _ ≤ 3 * (N + 1) * Gf x ^ j * ((N * 3).choose (2 * j) : ℝ) * (4 / 3) ^ j := by gcongr
    _ ≤ 3 * (N + 1) * (2 * x) ^ j * ((N * 3).choose s : ℝ) * (4 / 3) ^ j := by gcongr
    _ = _ := by rw [mul_pow (4 / 3 : ℝ) (2 * x)]; ring

/-- **Patterns against the binomial**: for `s' ≤ s`, `2s ≤ 3N` and `r = 8s/(3n) ≤ 1`,
`no1Pat N s' ≤ (s' + 1) · 3 (N + 1) · r^{⌊s'/3⌋} · C(3N, s)`. -/
theorem no1Pat_le_choose {N s s' : ℕ} (hN : 0 < N) (hs' : s' ≤ s) (hs : 2 * s ≤ N * 3)
    (hr : (8 * s / (3 * (N * 3 : ℕ)) : ℝ) ≤ 1) :
    (no1Pat N s' : ℝ) ≤ (s' + 1) * (3 * (N + 1) *
      (8 * s / (3 * (N * 3 : ℕ)) : ℝ) ^ (s' / 3) * ((N * 3).choose s : ℝ)) := by
  set r : ℝ := (8 * s / (3 * (N * 3 : ℕ)) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have h1 := card_no1Pat_le (N := N) s'
  set Jset := (Finset.range (s' + 1)).filter (fun j => 2 * j ≤ s' ∧ s' ≤ 3 * j)
  have hterm : ∀ j ∈ Jset, (N.choose j : ℝ) * 4 ^ j ≤
      3 * (N + 1) * r ^ (s' / 3) * ((N * 3).choose s : ℝ) := by
    intro j hj
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hj
    refine (choose_mul_four_pow_le hN (by omega) (by omega) hs).trans ?_
    have hp : r ^ j ≤ r ^ (s' / 3) := pow_le_pow_of_le_one hr0 hr (by omega)
    have hc0 : (0 : ℝ) ≤ ((N * 3).choose s : ℝ) := by positivity
    have hN1 : (0 : ℝ) ≤ 3 * ((N : ℝ) + 1) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hN1) hc0
  have hcard : (Jset.card : ℝ) ≤ s' + 1 := by
    have : Jset.card ≤ s' + 1 := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  calc (no1Pat N s' : ℝ) ≤ ((∑ j ∈ Jset, N.choose j * 4 ^ j : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ j ∈ Jset, (N.choose j : ℝ) * 4 ^ j := by push_cast; rfl
    _ ≤ ∑ _j ∈ Jset, 3 * (N + 1) * r ^ (s' / 3) * ((N * 3).choose s : ℝ) :=
        Finset.sum_le_sum hterm
    _ = Jset.card * (3 * (N + 1) * r ^ (s' / 3) * ((N * 3).choose s : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- The layer constant `8^o (3o + 1)(n + 1) · 3 (N + 1)`. -/
noncomputable def no1Const (N o : ℕ) : ℝ := 8 ^ o * (3 * o + 1) * ((N * 3 : ℕ) + 1) * (3 * (N + 1))

theorem no1Const_mono {N o o' : ℕ} (h : o ≤ o') : no1Const N o ≤ no1Const N o' := by
  unfold no1Const
  have h1 : (8 : ℝ) ^ o ≤ 8 ^ o' := pow_le_pow_right₀ (by norm_num) h
  have h2 : (3 * o + 1 : ℝ) ≤ 3 * o' + 1 := by
    have : (o : ℝ) ≤ o' := by exact_mod_cast h
    linarith
  gcongr

/-- **One layer.** For `|S| = s` with `128 s ≤ n`, the permutations of one layer whose slot set
meets no triple outside `O'` in exactly one slot number at most
`n! · no1Const N o · r^{⌊(s − 3o)/3⌋}`, `r = 8 s / (3n)`. -/
theorem card_layerNo1_le (S : Finset (Fin (N * 3))) (O' : Finset (Fin N))
    (hs : 128 * S.card ≤ N * 3) :
    ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatNo1 O' (pre π S)).card : ℝ) ≤
      ((N * 3).factorial : ℝ) * no1Const N O'.card *
        (8 * S.card / (3 * (N * 3 : ℕ)) : ℝ) ^ ((S.card - 3 * O'.card) / 3) := by
  classical
  set s := S.card
  set o := O'.card
  set r : ℝ := (8 * s / (3 * (N * 3 : ℕ)) : ℝ)
  have hsn : s ≤ N * 3 := by
    calc s ≤ (univ : Finset (Fin (N * 3))).card := Finset.card_le_univ _
      _ = N * 3 := by simp
  rcases Nat.eq_zero_or_pos (N * 3) with hn0 | hnpos
  · -- no variables: `S = ∅`, the bound is `n! · const`
    have hs0 : s = 0 := by omega
    have hc : ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatNo1 O' (pre π S)).card : ℝ)
        ≤ ((N * 3).factorial : ℝ) := by
      have := Finset.card_filter_le (univ : Finset (Equiv.Perm (Fin (N * 3))))
        (fun π => PatNo1 O' (pre π S))
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
      exact_mod_cast this
    rw [hs0, Nat.zero_sub, Nat.zero_div, pow_zero, mul_one]
    have : (1 : ℝ) ≤ no1Const N o := by
      unfold no1Const
      have : (1 : ℝ) ≤ 8 ^ o := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ 3 * o + 1 := by have : (0 : ℝ) ≤ o := by positivity
                                          linarith
      have h3 : (1 : ℝ) ≤ ((N * 3 : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ ((N * 3 : ℕ) : ℝ) := by positivity
        linarith
      have h4 : (1 : ℝ) ≤ 3 * ((N : ℝ) + 1) := by have : (0 : ℝ) ≤ N := by positivity
                                                  linarith
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have hf : (0 : ℝ) ≤ ((N * 3).factorial : ℝ) := by positivity
    nlinarith
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast hnpos
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    simp only [r]
    rw [div_le_one (by positivity)]
    have : (128 * s : ℝ) ≤ (N * 3 : ℕ) := by exact_mod_cast hs
    linarith
  have hchoose : (0 : ℝ) < ((N * 3).choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  set j0 := (s - 3 * o) / 3
  have havg := card_pre_mul_choose (PatNo1 O') S
  have hpat := card_patNo1_le O' s
  have hterm : ∀ c ∈ Finset.range (3 * o + 1), (no1Pat N (s - c) : ℝ) ≤
      ((N * 3 : ℕ) + 1) * (3 * (N + 1) * r ^ j0 * ((N * 3).choose s : ℝ)) := by
    intro c hc
    have hc' := Finset.mem_range.mp hc
    have h := no1Pat_le_choose (N := N) (s := s) (s' := s - c) (by omega) (by omega) (by omega) hr1
    refine h.trans ?_
    have e1 : ((s - c : ℕ) : ℝ) + 1 ≤ ((N * 3 : ℕ) : ℝ) + 1 := by
      have : ((s - c : ℕ) : ℝ) ≤ ((N * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : s - c ≤ N * 3)
      linarith
    have e2 : r ^ ((s - c) / 3) ≤ r ^ j0 := pow_le_pow_of_le_one hr0 hr1 (by omega)
    gcongr
  have hsum : (∑ c ∈ Finset.range (3 * o + 1), (no1Pat N (s - c) : ℝ)) ≤
      (3 * o + 1 : ℕ) * (((N * 3 : ℕ) + 1) * (3 * (N + 1) * r ^ j0 * ((N * 3).choose s : ℝ))) := by
    calc _ ≤ ∑ _c ∈ Finset.range (3 * o + 1),
          ((N * 3 : ℕ) + 1) * (3 * (N + 1) * r ^ j0 * ((N * 3).choose s : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmain : ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatNo1 O' (pre π S)).card : ℝ) *
      ((N * 3).choose s : ℝ) ≤ ((N * 3).factorial : ℝ) * (8 ^ o * ((3 * o + 1 : ℕ) *
        (((N * 3 : ℕ) + 1) * (3 * (N + 1) * r ^ j0 * ((N * 3).choose s : ℝ))))) := by
    have h1 : ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatNo1 O' (pre π S)).card : ℝ) *
        ((N * 3).choose s : ℝ) = ((N * 3).factorial : ℝ) *
          ((((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatNo1 O')).card : ℝ) := by
      exact_mod_cast havg
    rw [h1]
    gcongr
    calc ((((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatNo1 O')).card : ℝ)
        ≤ ((8 ^ o * ∑ c ∈ Finset.range (3 * o + 1), no1Pat N (s - c) : ℕ) : ℝ) := by
          exact_mod_cast hpat
      _ = 8 ^ o * ∑ c ∈ Finset.range (3 * o + 1), (no1Pat N (s - c) : ℝ) := by push_cast; rfl
      _ ≤ _ := by gcongr
  have hfin : ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatNo1 O' (pre π S)).card : ℝ) *
      ((N * 3).choose s : ℝ) ≤ (((N * 3).factorial : ℝ) * no1Const N o * r ^ j0) *
        ((N * 3).choose s : ℝ) := by
    refine hmain.trans (le_of_eq ?_)
    unfold no1Const
    push_cast
    ring
  exact le_of_mul_le_mul_right hfin hchoose

/-! ### All layers, all variable sets, all exceptions -/

/-- **Unique neighbours with exceptions**: every variable set `S` with `s₀ ≤ |S| ≤ s₁` is met in
exactly one variable by some position outside any `L` given positions. -/
def UNOK (ω : Sample N) (L s₀ s₁ : ℕ) : Prop :=
  ∀ S : Finset (Fin (N * 3)), s₀ ≤ S.card → S.card ≤ s₁ → ∀ O : Finset (Pos N), O.card ≤ L →
    ∃ k, k ∉ O ∧ (rv ω k ∩ S).card = 1

open Classical in
/-- The samples failing `UNOK`. -/
noncomputable def unBad (N L s₀ s₁ : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ¬ UNOK ω L s₀ s₁

open Classical in
/-- The samples in which no position outside `O` meets `S` in exactly one variable. -/
noncomputable def no1Off (S : Finset (Fin (N * 3))) (O : Finset (Pos N)) : Finset (Sample N) :=
  univ.filter fun ω => ∀ k, k ∉ O → (rv ω k ∩ S).card ≠ 1

theorem no1Off_subset (S : Finset (Fin (N * 3))) (O : Finset (Pos N)) :
    no1Off S O ⊆ Fintype.piFinset fun ℓ =>
      univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatNo1 (layerPart O ℓ) (pre π S) := by
  intro ω hω
  have h := (Finset.mem_filter.mp hω).2
  refine Fintype.mem_piFinset.mpr fun ℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro t ht
  have hk : (ℓ, t) ∉ O := fun h' => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have := h (ℓ, t) hk
  rw [card_rv_inter] at this
  convert this using 2
  ext c
  simp only [corners, pre, sw, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩

/-- **Fixed `S` and `O`.** -/
theorem card_no1Off_le (S : Finset (Fin (N * 3))) (O : Finset (Pos N)) {L : ℕ}
    (hO : O.card ≤ L) (hs : 128 * S.card ≤ N * 3) :
    ((no1Off S O).card : ℝ) ≤ (((N * 3).factorial : ℝ) * no1Const N L) ^ 6 *
      (8 * S.card / (3 * (N * 3 : ℕ)) : ℝ) ^ (6 * ((S.card - 3 * L) / 3)) := by
  classical
  set r : ℝ := (8 * S.card / (3 * (N * 3 : ℕ)) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    rcases Nat.eq_zero_or_pos (N * 3) with h0 | hpos
    · have : ((N * 3 : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      simp only [r]; rw [this]; simp
    · simp only [r]
      rw [div_le_one (by positivity)]
      have : (128 * S.card : ℝ) ≤ (N * 3 : ℕ) := by exact_mod_cast hs
      linarith
  have h1 := Finset.card_le_card (no1Off_subset S O)
  rw [Fintype.card_piFinset] at h1
  have hlayer : ∀ ℓ : Fin 6, ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
      PatNo1 (layerPart O ℓ) (pre π S)).card : ℝ) ≤
      ((N * 3).factorial : ℝ) * no1Const N L * r ^ ((S.card - 3 * L) / 3) := by
    intro ℓ
    have ho := (card_layerPart_le O ℓ).trans hO
    refine (card_layerNo1_le S (layerPart O ℓ) hs).trans ?_
    have hc : no1Const N (layerPart O ℓ).card ≤ no1Const N L := no1Const_mono ho
    have hp : r ^ ((S.card - 3 * (layerPart O ℓ).card) / 3) ≤ r ^ ((S.card - 3 * L) / 3) :=
      pow_le_pow_of_le_one hr0 hr1 (Nat.div_le_div_right (by omega))
    have hf : (0 : ℝ) ≤ ((N * 3).factorial : ℝ) := by positivity
    have hc0 : (0 : ℝ) ≤ no1Const N (layerPart O ℓ).card := by unfold no1Const; positivity
    calc ((N * 3).factorial : ℝ) * no1Const N (layerPart O ℓ).card *
          r ^ ((S.card - 3 * (layerPart O ℓ).card) / 3)
        ≤ ((N * 3).factorial : ℝ) * no1Const N L * r ^ ((S.card - 3 * (layerPart O ℓ).card) / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hf) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by unfold no1Const at *; positivity)
  calc ((no1Off S O).card : ℝ)
      ≤ ((∏ ℓ : Fin 6, (univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
          PatNo1 (layerPart O ℓ) (pre π S)).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∏ ℓ : Fin 6, ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
          PatNo1 (layerPart O ℓ) (pre π S)).card : ℝ) := by push_cast; rfl
    _ ≤ ∏ _ℓ : Fin 6, ((N * 3).factorial : ℝ) * no1Const N L * r ^ ((S.card - 3 * L) / 3) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun ℓ _ => hlayer ℓ)
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
          mul_comm _ 6]

theorem unBad_subset (N L s₀ s₁ : ℕ) :
    unBad N L s₀ s₁ ⊆ (Finset.Icc s₀ s₁).biUnion fun s =>
      ((univ : Finset (Fin (N * 3))).powersetCard s).biUnion fun S =>
        (smallSets N L).biUnion fun O => no1Off S O := by
  classical
  intro ω hω
  have h := (Finset.mem_filter.mp hω).2
  unfold UNOK at h
  push Not at h
  obtain ⟨S, hS, hS1, O, hO, hall⟩ := h
  refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS, hS1⟩,
    Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Finset.mem_biUnion.mpr ⟨O, ?_, ?_⟩⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨O.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => hall k hk⟩

/-- `C(n, s) r^{2s} ≤ 3^{-s}` for `r = 8s/(3n)`, `1 ≤ s`, `128 s ≤ n`. -/
theorem choose_mul_r_pow_le {n s : ℕ} (hs : 1 ≤ s) (hsn : 128 * s ≤ n) :
    (n.choose s : ℝ) * (8 * s / (3 * n) : ℝ) ^ (2 * s) ≤ (1 / 3) ^ s := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := choose_le_three_div_pow (n := n) hs
  calc (n.choose s : ℝ) * (8 * s / (3 * n) : ℝ) ^ (2 * s)
      ≤ (3 * n / s : ℝ) ^ s * (8 * s / (3 * n) : ℝ) ^ (2 * s) := by gcongr
    _ = (64 * s / (3 * n) : ℝ) ^ s := by
        rw [pow_mul, ← mul_pow]
        congr 1
        field_simp
        ring
    _ ≤ (1 / 3) ^ s := by
        refine pow_le_pow_left₀ (by positivity) ?_ s
        rw [div_le_iff₀ (by positivity)]
        have : (128 * s : ℝ) ≤ n := by exact_mod_cast hsn
        linarith

/-- **The no-unique-neighbour first moment.** With `r₀ = 8 θ₀ / 3`, `θ₀ n ≤ s₀`, `1 ≤ s₀` and
`128 s₁ ≤ n`: the samples failing `UNOK` number at most
`(n!)^6 · (L + 1)(6N)^L · no1Const^6 / r₀^{6L + 4} · (3/2) · 3^{-s₀}`. -/
theorem card_unBad_le (hN0 : 0 < N) {L s₀ s₁ : ℕ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hs₀ : θ₀ * (N * 3 : ℕ) ≤ s₀) (hs₀1 : 1 ≤ s₀) (hs₁ : 128 * s₁ ≤ N * 3) :
    ((unBad N L s₀ s₁).card : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 *
      ((L + 1) * (6 * N : ℝ) ^ L * no1Const N L ^ 6 / (8 * θ₀ / 3) ^ (6 * L + 4) * (3 / 2)) *
        (1 / 3) ^ s₀ := by
  classical
  set n := N * 3 with hn_def
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast (show 0 < n by omega)
  set r₀ : ℝ := 8 * θ₀ / 3
  have hr₀ : 0 < r₀ := by positivity
  set F := ((N * 3).factorial : ℝ)
  set W := no1Const N L
  have hW : 0 ≤ W := by unfold W no1Const; positivity
  set Om := (L + 1) * (6 * N : ℝ) ^ L
  have hOm : ((smallSets N L).card : ℝ) ≤ Om := card_smallSets_le hN0 L
  have hterm : ∀ s ∈ Finset.Icc s₀ s₁, ∀ S ∈ (univ : Finset (Fin n)).powersetCard s,
      ∑ O ∈ smallSets N L, ((no1Off S O).card : ℝ) ≤
        Om * ((F * W) ^ 6 / r₀ ^ (6 * L + 4)) * (8 * s / (3 * n) : ℝ) ^ (2 * s) := by
    intro s hs S hS
    obtain ⟨hs0, hs1⟩ := Finset.mem_Icc.mp hs
    have hSc := (Finset.mem_powersetCard.mp hS).2
    set r : ℝ := (8 * s / (3 * n) : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by
      simp only [r]
      rw [div_le_one (by positivity)]
      have : (128 * s : ℝ) ≤ (n : ℕ) := by exact_mod_cast (by omega : 128 * s ≤ n)
      linarith
    have hrr : r₀ ≤ r := by
      simp only [r₀, r]
      rw [le_div_iff₀ (by positivity)]
      have : (s₀ : ℝ) ≤ s := by exact_mod_cast hs0
      nlinarith
    have hexp : 2 * s ≤ 6 * ((s - 3 * L) / 3) + (6 * L + 4) := by omega
    have hsplit : r ^ (6 * ((s - 3 * L) / 3)) ≤ r ^ (2 * s) / r₀ ^ (6 * L + 4) := by
      rw [le_div_iff₀ (by positivity)]
      calc r ^ (6 * ((s - 3 * L) / 3)) * r₀ ^ (6 * L + 4)
          ≤ r ^ (6 * ((s - 3 * L) / 3)) * r ^ (6 * L + 4) := by gcongr
        _ = r ^ (6 * ((s - 3 * L) / 3) + (6 * L + 4)) := by rw [← pow_add]
        _ ≤ r ^ (2 * s) := pow_le_pow_of_le_one hr0 hr1 hexp
    calc ∑ O ∈ smallSets N L, ((no1Off S O).card : ℝ)
        ≤ ∑ _O ∈ smallSets N L, (F * W) ^ 6 * r ^ (6 * ((s - 3 * L) / 3)) := by
          refine Finset.sum_le_sum fun O hO => ?_
          have hOL : O.card ≤ L := by
            obtain ⟨o, ho, hOo⟩ := Finset.mem_biUnion.mp hO
            rw [(Finset.mem_powersetCard.mp hOo).2]
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)
          have := card_no1Off_le S O hOL (by rw [hSc]; omega)
          rw [hSc] at this
          exact this
      _ = ((smallSets N L).card : ℝ) * ((F * W) ^ 6 * r ^ (6 * ((s - 3 * L) / 3))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Om * ((F * W) ^ 6 * (r ^ (2 * s) / r₀ ^ (6 * L + 4))) := by
          gcongr
      _ = _ := by ring
  have hsum := Finset.card_le_card (unBad_subset N L s₀ s₁)
  have hb1 := Finset.card_biUnion_le (s := Finset.Icc s₀ s₁) (t := fun s =>
      ((univ : Finset (Fin n)).powersetCard s).biUnion fun S =>
        (smallSets N L).biUnion fun O => no1Off S O)
  have hK : 0 ≤ Om * ((F * W) ^ 6 / r₀ ^ (6 * L + 4)) := by positivity
  calc ((unBad N L s₀ s₁).card : ℝ)
      ≤ ∑ s ∈ Finset.Icc s₀ s₁, ∑ S ∈ (univ : Finset (Fin n)).powersetCard s,
          ∑ O ∈ smallSets N L, ((no1Off S O).card : ℝ) := by
        have : (unBad N L s₀ s₁).card ≤ ∑ s ∈ Finset.Icc s₀ s₁,
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard s,
              ∑ O ∈ smallSets N L, (no1Off S O).card := by
          refine hsum.trans (hb1.trans (Finset.sum_le_sum fun s _ => ?_))
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ => ?_)
          exact Finset.card_biUnion_le
        exact_mod_cast this
    _ ≤ ∑ s ∈ Finset.Icc s₀ s₁, ∑ _S ∈ (univ : Finset (Fin n)).powersetCard s,
          Om * ((F * W) ^ 6 / r₀ ^ (6 * L + 4)) * (8 * s / (3 * n) : ℝ) ^ (2 * s) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun S hS => hterm s hs S hS
    _ = ∑ s ∈ Finset.Icc s₀ s₁, Om * ((F * W) ^ 6 / r₀ ^ (6 * L + 4)) *
          ((n.choose s : ℝ) * (8 * s / (3 * n) : ℝ) ^ (2 * s)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ ∑ s ∈ Finset.Icc s₀ s₁, Om * ((F * W) ^ 6 / r₀ ^ (6 * L + 4)) * (1 / 3) ^ s := by
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨hs0, hs1⟩ := Finset.mem_Icc.mp hs
        gcongr
        exact choose_mul_r_pow_le (by omega) (by omega)
    _ = Om * ((F * W) ^ 6 / r₀ ^ (6 * L + 4)) * ∑ s ∈ Finset.Icc s₀ s₁, ((1 : ℝ) / 3) ^ s := by
        rw [Finset.mul_sum]
    _ ≤ Om * ((F * W) ^ 6 / r₀ ^ (6 * L + 4)) * ((1 / 3) ^ s₀ / (1 - 1 / 3)) := by
        gcongr; exact geom_tail_le' (by norm_num) (by norm_num) _ _
    _ = _ := by rw [mul_pow]; ring

end RandomXor

end Redundancy
