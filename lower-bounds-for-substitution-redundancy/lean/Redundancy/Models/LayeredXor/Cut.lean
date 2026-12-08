import Redundancy.Models.LayeredXor.EvenSets

/-!
# Random 3-XOR systems: cut expansion

Every set `W` of variables with `t ≤ |W| ≤ n/2` is crossed by at least `|W|/100` equations, except
on few samples. Used for Theorem 1.
-/

/-! ## Cut expansion

A position *crosses* `W` if it reads a variable of `W` and a variable outside.
If fewer than `|W|/100` positions cross `W`, then outside that set `O` of positions every
triple of every layer is *monochromatic* (inside `W` or outside). For fixed `W`, `O`:

* one layer (`card_layerMono_le`): by averaging and the pattern count, at most
  `n! · 8^o (3o + 1) C(N, ⌊w/3⌋) / C(n, w)` permutations (a monochromatic slot set of size
  `3i` is a choice of `i` full triples, `card_monoPat_le`, and `C(N, ·)` increases up to `N/2`);
* all layers and all `W` of size `w`: `C(n, w)^{-5}` against `C(N, I)^6`, `I = ⌊w/3⌋`; with
  Vandermonde `C(3N, 3I) ≥ C(N, I)^3` and `C(n, 3I) ≤ 9 C(n, w)` this is `9^5 / C(N, I)^9 ≤
  9^5 θ^{3w − 6}`, `θ = w/n ≤ 1/2` (`(N/I)^I ≤ C(N, I)`);
* the sets `O` of size `k`: `C(2n, k) ≤ (2e/θ)^k (w/k)^k ≤ (2e/θ)^k 2^w`, and `100k < w` lets
  `θ^w ≤ θ^{100k}` absorb `(64e/θ)^k`.

So each pair `(w, k)` contributes at most `9^5 · 64 · 2^{-w}` of the samples
(`card_cutBad_le`: in all at most `9^5 · 64 · 8 (3/4)^t`). On the kept system the deletions
remove at most `L` crossing positions, and complements handle `|W| > n/2`
(`kept_cut_expansion`): **every `W` with `t ≤ |W| ≤ n − t` is crossed by at least
`min(|W|, n − |W|)/200` kept constraints**, once `t ≥ 200 L`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

variable {N : ℕ}

/-! ### Binomial facts -/

theorem pow_mul_factorial_le (w k : ℕ) (hk : k ≤ w) :
    w ^ k * k.factorial ≤ k ^ k * w.descFactorial k := by
  have e1 : w ^ k = ∏ _i ∈ Finset.range k, w := by simp
  have e3 : k ^ k = ∏ _i ∈ Finset.range k, k := by simp
  have e2 : k.factorial = ∏ i ∈ Finset.range k, (k - i) := by
    rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    omega
  rw [e1, e2, e3, Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i hi => ?_
  rw [Nat.mul_sub, Nat.mul_sub, mul_comm w k]
  have : k * i ≤ w * i := Nat.mul_le_mul_right _ hk
  omega

/-- `(w/k)^k ≤ C(w, k)`. -/
theorem div_pow_le_choose {w k : ℕ} (hk : k ≤ w) :
    ((w : ℝ) / k) ^ k ≤ (w.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have h := pow_mul_factorial_le w k hk
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have h2 : w ^ k ≤ k ^ k * w.choose k := by
    have : w ^ k * k.factorial ≤ k ^ k * w.choose k * k.factorial := by
      calc w ^ k * k.factorial ≤ k ^ k * (k.factorial * w.choose k) := h
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hf
  have hkr : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_pow, div_le_iff₀ hkr]
  have : ((w ^ k : ℕ) : ℝ) ≤ ((k ^ k * w.choose k : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at this
  linarith

/-- `C(N, ·)` increases up to `N/2`. -/
theorem choose_le_choose_of_le_half {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N / 2) :
    N.choose a ≤ N.choose b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (by omega) (by omega)).trans ?_
    rw [show a + (d + 1) = a + d + 1 by ring]
    exact Nat.choose_le_succ_of_lt_half_left (by omega)

/-- **Vandermonde, one term**: `C(N, I)^3 ≤ C(3N, 3I)`. -/
theorem choose_pow_three_le (N I : ℕ) : N.choose I ^ 3 ≤ (N * 3).choose (I * 3) := by
  have v : ∀ m n a b : ℕ, m.choose a * n.choose b ≤ (m + n).choose (a + b) := by
    intro m n a b
    rw [Nat.add_choose_eq]
    exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
      (fun _ _ => Nat.zero_le _) (a := (a, b)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  calc N.choose I ^ 3 = N.choose I * (N.choose I * N.choose I) := by ring
    _ ≤ N.choose I * (N + N).choose (I + I) := Nat.mul_le_mul_left _ (v N N I I)
    _ ≤ (N + (N + N)).choose (I + (I + I)) := v _ _ _ _
    _ = (N * 3).choose (I * 3) := by congr 1 <;> ring

theorem three_mul_add_one_le_four_pow (o : ℕ) : 3 * o + 1 ≤ 4 ^ o := by
  induction o with
  | zero => simp
  | succ o ih => rw [pow_succ]; omega

/-! ### Monochromatic patterns -/

/-- `X` meets every triple outside `O'` in none or all of its slots. -/
def PatMono (O' : Finset (Fin N)) (X : Finset (Fin (N * 3))) : Prop :=
  ∀ t, t ∉ O' → corners X t = ∅ ∨ corners X t = univ

instance (O' : Finset (Fin N)) : DecidablePred (PatMono O') := fun _ => by
  unfold PatMono; infer_instance

/-- The number of slot sets of size `w'` monochromatic on every triple. -/
noncomputable def monoPat (N w' : ℕ) : ℕ :=
  (((univ : Finset (Fin (N * 3))).powersetCard w').filter (PatMono ∅)).card

/-- **Exceptions cost a factor `8^{|O'|}`.** -/
theorem card_patMono_le (O' : Finset (Fin N)) (w : ℕ) :
    (((univ : Finset (Fin (N * 3))).powersetCard w).filter (PatMono O')).card ≤
      8 ^ O'.card * ∑ c ∈ Finset.range (3 * O'.card + 1), monoPat N (w - c) := by
  classical
  set A := oSlots O'
  let Y : ℕ → Finset (Finset (Fin (N * 3))) := fun c =>
    ((univ : Finset (Fin (N * 3))).powersetCard (w - c)).filter (PatMono ∅)
  have hmap : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard w).filter (PatMono O'),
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
    · show (X \ A).card = w - (X ∩ A).card
      have := Finset.card_sdiff_add_card_inter X A
      omega
    · by_cases ht : t ∈ O'
      · left
        ext c
        simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.notMem_empty, iff_false, not_and, not_not]
        exact fun _ => slot_mem_oSlots.mpr ht
      · have : corners (X \ A) t = corners X t := by
          ext c
          simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h' => ht (slot_mem_oSlots.mp h')⟩⟩
        rw [this]; exact hXe t ht
  have hinj : Set.InjOn (fun X : Finset (Fin (N * 3)) => (X ∩ A, X \ A))
      (((univ : Finset (Fin (N * 3))).powersetCard w).filter (PatMono O') : Set _) := by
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
    _ = 8 ^ O'.card * ∑ c ∈ Finset.range (3 * O'.card + 1), monoPat N (w - c) := by
        rw [Finset.card_powerset, card_oSlots, pow_mul]
        norm_num
        rfl

/-- **Monochromatic patterns are few**: at most `C(N, w'/3)`. -/
theorem card_monoPat_le (w' : ℕ) : monoPat N w' ≤ N.choose (w' / 3) := by
  classical
  let F : Finset (Fin (N * 3)) → Finset (Fin N) := fun X =>
    univ.filter fun t => (corners X t).Nonempty
  have hfull : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard w').filter (PatMono ∅),
      ∀ t c, slot t c ∈ X ↔ (corners X t).Nonempty := by
    intro X hX t c
    rcases (Finset.mem_filter.mp hX).2 t (Finset.notMem_empty t) with h | h
    · rw [h]
      have : slot t c ∉ X := fun hx => by
        have : c ∈ corners X t := by simp [corners, hx]
        rw [h] at this; simp at this
      simp [this]
    · have hc : c ∈ corners X t := by rw [h]; exact Finset.mem_univ c
      exact ⟨fun _ => ⟨c, hc⟩, fun _ => (Finset.mem_filter.mp hc).2⟩
  have hmapsto : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard w').filter (PatMono ∅),
      F X ∈ (univ : Finset (Fin N)).powersetCard (w' / 3) := by
    intro X hX
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hXc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2
    have hsum := card_eq_sum_corners X
    have : ∑ t, (corners X t).card = ∑ t, if (corners X t).Nonempty then 3 else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases (Finset.mem_filter.mp hX).2 t (Finset.notMem_empty t) with h | h
      · rw [h]; simp
      · rw [h]; simp
    rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hsum
    change (univ.filter fun t => (corners X t).Nonempty).card = w' / 3
    omega
  have hinj : Set.InjOn F (((univ : Finset (Fin (N * 3))).powersetCard w').filter
      (PatMono ∅) : Set _) := by
    intro X hX X' hX' h
    ext x
    obtain ⟨t, c, rfl⟩ := exists_slot x
    rw [hfull X hX t c, hfull X' hX' t c]
    have := Finset.ext_iff.mp h t
    simpa [F] using this
  calc monoPat N w' ≤ ((univ : Finset (Fin N)).powersetCard (w' / 3)).card :=
        Finset.card_le_card_of_injOn F hmapsto hinj
    _ = N.choose (w' / 3) := by simp

/-! ### One layer, all layers -/

/-- **One layer.** For `2|W| ≤ n`: the permutations whose slot set is monochromatic off `O'`,
times `C(n, w)`, are at most `n! 8^o (3o + 1) C(N, ⌊w/3⌋)`. -/
theorem card_layerMono_le (W : Finset (Fin (N * 3))) (O' : Finset (Fin N))
    (hw : 2 * W.card ≤ N * 3) :
    (univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatMono O' (pre π W)).card *
        (N * 3).choose W.card ≤
      (N * 3).factorial * (8 ^ O'.card * ((3 * O'.card + 1) * N.choose (W.card / 3))) := by
  rw [card_pre_mul_choose]
  refine Nat.mul_le_mul_left _ ((card_patMono_le O' W.card).trans (Nat.mul_le_mul_left _ ?_))
  calc ∑ c ∈ Finset.range (3 * O'.card + 1), monoPat N (W.card - c)
      ≤ ∑ _c ∈ Finset.range (3 * O'.card + 1), N.choose (W.card / 3) := by
        refine Finset.sum_le_sum fun c _ => (card_monoPat_le _).trans ?_
        exact choose_le_choose_of_le_half (Nat.div_le_div_right (by omega)) (by omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- A position crosses `W`. -/
def Crosses (V : Finset (Fin (N * 3))) (W : Finset (Fin (N * 3))) : Prop :=
  (V ∩ W).Nonempty ∧ ¬ V ⊆ W

open Classical in
/-- The raw positions crossing `W`. -/
noncomputable def crossRaw (ω : Sample N) (W : Finset (Fin (N * 3))) : Finset (Pos N) :=
  univ.filter fun k => Crosses (rv ω k) W

open Classical in
/-- The samples in which no position outside `O` crosses `W`. -/
noncomputable def monoOff (W : Finset (Fin (N * 3))) (O : Finset (Pos N)) : Finset (Sample N) :=
  univ.filter fun ω => ∀ k, k ∉ O → ¬ Crosses (rv ω k) W

theorem monoOff_subset (W : Finset (Fin (N * 3))) (O : Finset (Pos N)) :
    monoOff W O ⊆ Fintype.piFinset fun ℓ =>
      univ.filter fun π : Equiv.Perm (Fin (N * 3)) => PatMono (layerPart O ℓ) (pre π W) := by
  classical
  intro ω hω
  have h := (Finset.mem_filter.mp hω).2
  refine Fintype.mem_piFinset.mpr fun ℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro t ht
  have hk : (ℓ, t) ∉ O := fun h' => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have hc := h (ℓ, t) hk
  have hcor : ∀ c, c ∈ corners (pre (ω ℓ) W) t ↔ sw ω (ℓ, t) c ∈ W := by
    intro c
    simp only [corners, pre, sw, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Crosses at hc
  by_cases hsub : rv ω (ℓ, t) ⊆ W
  · right
    ext c
    simp only [Finset.mem_univ, iff_true]
    exact (hcor c).mpr (hsub (mem_rv.mpr ⟨c, rfl⟩))
  · left
    have hne : ¬ (rv ω (ℓ, t) ∩ W).Nonempty := fun h' => hc ⟨h', hsub⟩
    ext c
    simp only [Finset.notMem_empty, iff_false]
    intro hcm
    exact hne ⟨_, Finset.mem_inter.mpr ⟨mem_rv.mpr ⟨c, rfl⟩, (hcor c).mp hcm⟩⟩

theorem sum_card_layerPart (O : Finset (Pos N)) : ∑ ℓ, (layerPart O ℓ).card = O.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  refine Finset.card_bij (fun t _ => (ℓ, t)) (fun t ht => ?_) (fun a _ b _ h => (Prod.mk.inj h).2)
    (fun k hk => ?_)
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, rfl⟩
  · obtain ⟨hkO, rfl⟩ := Finset.mem_filter.mp hk
    exact ⟨k.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkO⟩, rfl⟩

/-- **All layers, fixed `W` and `O`.** -/
theorem card_monoOff_le (W : Finset (Fin (N * 3))) (O : Finset (Pos N))
    (hw : 2 * W.card ≤ N * 3) :
    (monoOff W O).card * ((N * 3).choose W.card) ^ 6 ≤
      (N * 3).factorial ^ 6 * (32 ^ O.card * N.choose (W.card / 3) ^ 6) := by
  have h1 := Finset.card_le_card (monoOff_subset W O)
  rw [Fintype.card_piFinset] at h1
  calc (monoOff W O).card * ((N * 3).choose W.card) ^ 6
      ≤ (∏ ℓ : Fin 6, (univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
          PatMono (layerPart O ℓ) (pre π W)).card) * ((N * 3).choose W.card) ^ 6 :=
        Nat.mul_le_mul_right _ h1
    _ = ∏ ℓ : Fin 6, ((univ.filter fun π : Equiv.Perm (Fin (N * 3)) =>
          PatMono (layerPart O ℓ) (pre π W)).card * (N * 3).choose W.card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ ℓ : Fin 6, ((N * 3).factorial * (8 ^ (layerPart O ℓ).card *
          ((3 * (layerPart O ℓ).card + 1) * N.choose (W.card / 3)))) :=
        Finset.prod_le_prod' fun ℓ _ => card_layerMono_le W _ hw
    _ ≤ ∏ ℓ : Fin 6, ((N * 3).factorial * (32 ^ (layerPart O ℓ).card *
          N.choose (W.card / 3))) := by
        refine Finset.prod_le_prod' fun ℓ _ => Nat.mul_le_mul_left _ ?_
        rw [← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [show (32 : ℕ) = 8 * 4 by norm_num, mul_pow]
        exact Nat.mul_le_mul_left _ (three_mul_add_one_le_four_pow _)
    _ = (N * 3).factorial ^ 6 * (32 ^ O.card * N.choose (W.card / 3) ^ 6) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_layerPart, Finset.card_univ,
          Fintype.card_fin]

/-! ### The first moment of sparse cuts -/

/-- **The raw cut event**: every `W` with `t ≤ |W|`, `2|W| ≤ n` is crossed by at least
`|W|/100` positions. -/
def CutOK (ω : Sample N) (t : ℕ) : Prop :=
  ∀ W : Finset (Fin (N * 3)), t ≤ W.card → 2 * W.card ≤ N * 3 →
    W.card ≤ 100 * (crossRaw ω W).card

open Classical in
/-- The samples failing the cut event. -/
noncomputable def cutBad (N t : ℕ) : Finset (Sample N) := univ.filter fun ω => ¬ CutOK ω t

theorem cutBad_subset (N t : ℕ) :
    cutBad N t ⊆ ((Finset.Icc t (N * 3)).filter fun w => 2 * w ≤ N * 3).biUnion fun w =>
      ((univ : Finset (Fin (N * 3))).powersetCard w).biUnion fun W =>
        ((Finset.range w).filter fun k => 100 * k < w).biUnion fun k =>
          ((univ : Finset (Pos N)).powersetCard k).biUnion fun O => monoOff W O := by
  classical
  intro ω hω
  have h := (Finset.mem_filter.mp hω).2
  unfold CutOK at h
  push Not at h
  obtain ⟨W, htW, h2W, hlt⟩ := h
  have hWn : W.card ≤ N * 3 := (Finset.card_le_univ W).trans (by simp)
  refine Finset.mem_biUnion.mpr ⟨W.card, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨htW, hWn⟩, h2W⟩, Finset.mem_biUnion.mpr ⟨W,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, Finset.mem_biUnion.mpr
        ⟨(crossRaw ω W).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩,
          Finset.mem_biUnion.mpr ⟨crossRaw ω W, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, rfl⟩, ?_⟩⟩⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk hc => hk ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩

/-- `C(2n, k) ≤ (2e)^k θ^{-k} 2^w` with `θ = w/n`. -/
theorem choose_two_mul_le {n w k : ℕ} (hn : 0 < n) (hkw : k ≤ w) (hw : 0 < w) :
    ((2 * n).choose k : ℝ) ≤ (2 * Real.exp 1) ^ k * ((n : ℝ) / w) ^ k * 2 ^ w := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    exact one_le_pow₀ (by norm_num)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have h1 := Nat.choose_le_pow_div (α := ℝ) k (2 * n)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hkr.le k
  rw [div_le_iff₀ hf] at h2
  have h3 := div_pow_le_choose hkw
  have h4 : (w.choose k : ℝ) ≤ 2 ^ w := by exact_mod_cast Nat.choose_le_two_pow w k
  have hek : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [hek] at h2
  -- `C(2n, k) ≤ (2n)^k / k! ≤ (2n)^k e^k / k^k`
  have h5 : ((2 * n).choose k : ℝ) ≤ (2 * n : ℝ) ^ k * Real.exp 1 ^ k / (k : ℝ) ^ k := by
    refine h1.trans ?_
    push_cast
    rw [div_le_div_iff₀ hf (by positivity)]
    have : (0 : ℝ) ≤ (2 * n : ℝ) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 this]
  refine h5.trans ?_
  have e : (2 * n : ℝ) ^ k * Real.exp 1 ^ k / (k : ℝ) ^ k =
      (2 * Real.exp 1) ^ k * ((n : ℝ) / w) ^ k * ((w : ℝ) / k) ^ k := by
    rw [mul_pow, mul_pow, div_pow, div_pow]
    field_simp
  rw [e]
  gcongr
  exact h3.trans h4

theorem nat_le_two_mul_pow (w : ℕ) : (w : ℝ) ≤ 2 * (3 / 2) ^ w := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    push_cast
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · norm_num
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    rw [pow_succ]
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := w)]

theorem two_pow_mul_half_pow {w : ℕ} (hw : 3 ≤ w) :
    (2 : ℝ) ^ w * (1 / 2) ^ (2 * w - 6) = 64 * (1 / 2) ^ w := by
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 3 := ⟨w - 3, by omega⟩
  have hx : (2 : ℝ) ^ u * (1 / 2) ^ u = 1 := by rw [← mul_pow]; norm_num
  rw [show 2 * (u + 3) - 6 = u + u by omega, pow_add, pow_add, pow_add]
  linear_combination (8 * (1 / 2 : ℝ) ^ u) * hx

/-- **One pair `(w, k)`.** -/
theorem sum_monoOff_le (hN : 0 < N) {w k : ℕ} (hw3 : 3 ≤ w) (h2w : 2 * w ≤ N * 3)
    (hk : 100 * k < w) :
    (∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
      ∑ O ∈ (univ : Finset (Pos N)).powersetCard k, ((monoOff W O).card : ℝ)) ≤
        ((N * 3).factorial : ℝ) ^ 6 * (9 ^ 5 * 64) * (1 / 2) ^ w := by
  set n := N * 3 with hn_def
  set I := w / 3
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set θ : ℝ := (w : ℝ) / n
  have hθ0 : 0 < θ := by positivity
  have hθ : θ ≤ 1 / 2 := by
    rw [div_le_iff₀ hnr]
    have : ((2 * w : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2w
    push_cast at this; linarith
  have hθ1 : θ ≤ 1 := hθ.trans (by norm_num)
  have hI1 : 1 ≤ I := by omega
  have hIN : I ≤ N := by omega
  have hCI : (0 : ℝ) < (N.choose I : ℝ) := by exact_mod_cast Nat.choose_pos hIN
  have hCw : (0 : ℝ) < (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  -- the lower bound `C(N, I)^3 ≤ 9 C(n, w)`
  have hV : (N.choose I : ℝ) ^ 3 ≤ 9 * (n.choose w : ℝ) := by
    have h1 := choose_pow_three_le N I
    have h2 := choose_le_three_pow_mul (n := n) (k := I * 3) (s := w) (by omega) (by omega)
    have h3 : 3 ^ (w - I * 3) ≤ 9 := by
      calc 3 ^ (w - I * 3) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 9 := by norm_num
    have : N.choose I ^ 3 ≤ 9 * n.choose w :=
      h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
    exact_mod_cast this
  -- `C(N, I)^{-9} ≤ θ^{3w - 6}`
  have hlow : (1 / θ) ^ I ≤ (N.choose I : ℝ) := by
    refine le_trans ?_ (div_pow_le_choose hIN)
    apply pow_le_pow_left₀ (by positivity)
    rw [one_div_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < I by omega))]
    have : ((I * n : ℕ) : ℝ) ≤ ((N * w : ℕ) : ℝ) := by
      exact_mod_cast (show I * n ≤ N * w by
        calc I * n = N * (I * 3) := by simp only [n]; ring
          _ ≤ N * w := Nat.mul_le_mul_left _ (Nat.div_mul_le_self w 3))
    push_cast at this
    linarith
  have hpow9 : 1 / (N.choose I : ℝ) ^ 9 ≤ θ ^ (2 * w - 6) * θ ^ (100 * k) := by
    have h1 : 1 / (N.choose I : ℝ) ^ 9 ≤ θ ^ (9 * I) := by
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) = (θ * (1 / θ)) ^ (9 * I) := by rw [mul_one_div_cancel hθ0.ne', one_pow]
        _ = θ ^ (9 * I) * ((1 / θ) ^ I) ^ 9 := by rw [mul_pow, pow_mul, mul_comm 9 I, pow_mul]
        _ ≤ θ ^ (9 * I) * (N.choose I : ℝ) ^ 9 := by gcongr
    refine h1.trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hθ0.le hθ1 (by omega)
  -- the count of `O`
  have hO := choose_two_mul_le (n := n) (w := w) (k := k) (by omega) (by omega) (by omega)
  have h6N : (univ : Finset (Pos N)).card = 2 * n := by
    simp [Fintype.card_prod, n]; ring
  -- assemble
  have hterm : ∀ W ∈ (univ : Finset (Fin n)).powersetCard w,
      ∀ O ∈ (univ : Finset (Pos N)).powersetCard k, ((monoOff W O).card : ℝ) ≤
        ((n.factorial : ℝ) ^ 6 * (32 ^ k * (N.choose I : ℝ) ^ 6)) / (n.choose w : ℝ) ^ 6 := by
    intro W hW O hO'
    have hWc := (Finset.mem_powersetCard.mp hW).2
    have hOc := (Finset.mem_powersetCard.mp hO').2
    have := card_monoOff_le W O (by omega)
    rw [hWc, hOc] at this
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast this
  calc (∑ W ∈ (univ : Finset (Fin n)).powersetCard w,
        ∑ O ∈ (univ : Finset (Pos N)).powersetCard k, ((monoOff W O).card : ℝ))
      ≤ ∑ _W ∈ (univ : Finset (Fin n)).powersetCard w,
          ∑ _O ∈ (univ : Finset (Pos N)).powersetCard k,
          ((n.factorial : ℝ) ^ 6 * (32 ^ k * (N.choose I : ℝ) ^ 6)) / (n.choose w : ℝ) ^ 6 :=
        Finset.sum_le_sum fun W hW => Finset.sum_le_sum fun O hO' => hterm W hW O hO'
    _ = (n.choose w : ℝ) * ((2 * n).choose k : ℝ) *
          (((n.factorial : ℝ) ^ 6 * (32 ^ k * (N.choose I : ℝ) ^ 6)) / (n.choose w : ℝ) ^ 6) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, h6N, nsmul_eq_mul,
          nsmul_eq_mul]
        ring
    _ = (n.factorial : ℝ) ^ 6 * ((2 * n).choose k : ℝ) * 32 ^ k *
          ((N.choose I : ℝ) ^ 6 / (n.choose w : ℝ) ^ 5) := by
        field_simp
    _ ≤ (n.factorial : ℝ) ^ 6 * ((2 * Real.exp 1) ^ k * ((n : ℝ) / w) ^ k * 2 ^ w) * 32 ^ k *
          (9 ^ 5 * (θ ^ (2 * w - 6) * θ ^ (100 * k))) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        have h95 : (N.choose I : ℝ) ^ 15 ≤ 9 ^ 5 * (n.choose w : ℝ) ^ 5 := by
          calc (N.choose I : ℝ) ^ 15 = ((N.choose I : ℝ) ^ 3) ^ 5 := by rw [← pow_mul]
            _ ≤ (9 * (n.choose w : ℝ)) ^ 5 := by gcongr
            _ = _ := by rw [mul_pow]
        have h9 : 1 ≤ (N.choose I : ℝ) ^ 9 * (θ ^ (2 * w - 6) * θ ^ (100 * k)) := by
          have := hpow9
          rw [div_le_iff₀ (by positivity)] at this
          linarith
        calc (N.choose I : ℝ) ^ 6 ≤ (N.choose I : ℝ) ^ 6 *
              ((N.choose I : ℝ) ^ 9 * (θ ^ (2 * w - 6) * θ ^ (100 * k))) := by
              nlinarith [pow_pos hCI 6]
          _ = (N.choose I : ℝ) ^ 15 * (θ ^ (2 * w - 6) * θ ^ (100 * k)) := by ring
          _ ≤ 9 ^ 5 * (n.choose w : ℝ) ^ 5 * (θ ^ (2 * w - 6) * θ ^ (100 * k)) := by gcongr
          _ = _ := by ring
    _ = (n.factorial : ℝ) ^ 6 * 9 ^ 5 * ((64 * Real.exp 1 * θ ^ 99) ^ k) *
          (2 ^ w * θ ^ (2 * w - 6)) := by
        have e1 : ((n : ℝ) / w) = 1 / θ := by simp only [θ]; rw [one_div_div]
        rw [e1, pow_mul, mul_pow, mul_pow, one_div_pow]
        field_simp
        rw [mul_pow (64 : ℝ), show (64 : ℝ) ^ k = 2 ^ k * 32 ^ k by rw [← mul_pow]; norm_num,
          show (θ ^ 100) ^ k = θ ^ k * (θ ^ 99) ^ k by rw [← mul_pow]; ring]
        ring
    _ ≤ (n.factorial : ℝ) ^ 6 * 9 ^ 5 * 1 * (2 ^ w * ((1 / 2) ^ (2 * w - 6))) := by
        gcongr
        · apply pow_le_one₀ (by positivity)
          have : θ ^ 99 ≤ (1 / 2) ^ 99 := pow_le_pow_left₀ hθ0.le hθ 99
          have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have : (0 : ℝ) ≤ θ ^ 99 := by positivity
          nlinarith [Real.exp_pos 1]
    _ = _ := by
        rw [two_pow_mul_half_pow hw3]
        ring

theorem geom_tail_le' {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a b : ℕ) :
    ∑ s ∈ Finset.Icc a b, r ^ s ≤ r ^ a / (1 - r) := by
  have e : Finset.Icc a b = (Finset.range (b + 1 - a)).map (addLeftEmbedding a) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨s - a, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [e, Finset.sum_map]
  simp only [addLeftEmbedding_apply, pow_add]
  rw [← Finset.mul_sum, geom_sum_eq h1.ne]
  have hp : (0 : ℝ) ≤ r ^ (b + 1 - a) := by positivity
  have ha : (0 : ℝ) ≤ r ^ a := by positivity
  have h1r : (0 : ℝ) < 1 - r := by linarith
  rw [show (r ^ (b + 1 - a) - 1) / (r - 1) = (1 - r ^ (b + 1 - a)) / (1 - r) by
    rw [show r - 1 = -(1 - r) by ring, show r ^ (b + 1 - a) - 1 = -(1 - r ^ (b + 1 - a)) by ring,
      neg_div_neg_eq], mul_div_assoc']
  apply div_le_div_of_nonneg_right _ h1r.le
  nlinarith

/-- **Sparse cuts are rare**: at most `9^5 · 64 · 8 · (3/4)^t` of the samples. -/
theorem card_cutBad_le (hN : 0 < N) {t : ℕ} (ht : 3 ≤ t) :
    ((cutBad N t).card : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 * (9 ^ 5 * 64 * 8) * (3 / 4) ^ t := by
  classical
  set F := ((N * 3).factorial : ℝ) ^ 6
  have hF : 0 ≤ F := by positivity
  set Wset := ((Finset.Icc t (N * 3)).filter fun w => 2 * w ≤ N * 3)
  have h1 : (cutBad N t).card ≤ ∑ w ∈ Wset, ∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
      ∑ k ∈ (Finset.range w).filter (fun k => 100 * k < w),
        ∑ O ∈ (univ : Finset (Pos N)).powersetCard k, (monoOff W O).card := by
    refine (Finset.card_le_card (cutBad_subset N t)).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun w _ => Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun W _ => Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun k _ => Finset.card_biUnion_le))))
  have hw : ∀ w ∈ Wset, (∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
      ∑ k ∈ (Finset.range w).filter (fun k => 100 * k < w),
        ∑ O ∈ (univ : Finset (Pos N)).powersetCard k, ((monoOff W O).card : ℝ)) ≤
          F * (9 ^ 5 * 64) * (2 * (3 / 4) ^ w) := by
    intro w hwW
    obtain ⟨hwI, h2w⟩ := Finset.mem_filter.mp hwW
    have hw3 : 3 ≤ w := le_trans ht (Finset.mem_Icc.mp hwI).1
    rw [Finset.sum_comm]
    calc ∑ k ∈ (Finset.range w).filter (fun k => 100 * k < w),
          ∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
            ∑ O ∈ (univ : Finset (Pos N)).powersetCard k, ((monoOff W O).card : ℝ)
        ≤ ∑ _k ∈ (Finset.range w).filter (fun k => 100 * k < w), F * (9 ^ 5 * 64) * (1 / 2) ^ w :=
          Finset.sum_le_sum fun k hk => sum_monoOff_le hN hw3 h2w (Finset.mem_filter.mp hk).2
      _ ≤ (w : ℝ) * (F * (9 ^ 5 * 64) * (1 / 2) ^ w) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have := Finset.card_filter_le (Finset.range w) (fun k => 100 * k < w)
          rw [Finset.card_range] at this
          exact_mod_cast this
      _ ≤ (2 * (3 / 2) ^ w) * (F * (9 ^ 5 * 64) * (1 / 2) ^ w) := by
          gcongr; exact nat_le_two_mul_pow w
      _ = F * (9 ^ 5 * 64) * (2 * (3 / 4) ^ w) := by
          rw [show (3 / 4 : ℝ) ^ w = (3 / 2) ^ w * (1 / 2) ^ w by rw [← mul_pow]; norm_num]
          ring
  calc ((cutBad N t).card : ℝ)
      ≤ ∑ w ∈ Wset, ∑ W ∈ (univ : Finset (Fin (N * 3))).powersetCard w,
          ∑ k ∈ (Finset.range w).filter (fun k => 100 * k < w),
            ∑ O ∈ (univ : Finset (Pos N)).powersetCard k, ((monoOff W O).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ w ∈ Wset, F * (9 ^ 5 * 64) * (2 * (3 / 4) ^ w) := Finset.sum_le_sum hw
    _ ≤ ∑ w ∈ Finset.Icc t (N * 3), F * (9 ^ 5 * 64) * (2 * (3 / 4) ^ w) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = F * (9 ^ 5 * 64) * 2 * ∑ w ∈ Finset.Icc t (N * 3), ((3 : ℝ) / 4) ^ w := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_; ring
    _ ≤ F * (9 ^ 5 * 64) * 2 * ((3 / 4) ^ t / (1 - 3 / 4)) := by
        gcongr; exact geom_tail_le' (by norm_num) (by norm_num) _ _
    _ = _ := by ring

/-! ### Cut expansion of the kept system -/

theorem crosses_compl (V W : Finset (Fin (N * 3))) : Crosses V Wᶜ ↔ Crosses V W := by
  unfold Crosses
  constructor
  · rintro ⟨⟨x, hx⟩, hsub⟩
    obtain ⟨hxV, hxW⟩ := Finset.mem_inter.mp hx
    refine ⟨?_, fun h => (Finset.mem_compl.mp hxW) (h hxV)⟩
    by_contra hne
    exact hsub fun y hy => Finset.mem_compl.mpr fun hyW =>
      hne ⟨y, Finset.mem_inter.mpr ⟨hy, hyW⟩⟩
  · rintro ⟨⟨x, hx⟩, hsub⟩
    obtain ⟨hxV, hxW⟩ := Finset.mem_inter.mp hx
    refine ⟨?_, fun h => (Finset.mem_compl.mp (h hxV)) hxW⟩
    by_contra hne
    exact hsub fun y hy => by
      by_contra hyW
      exact hne ⟨y, Finset.mem_inter.mpr ⟨hy, Finset.mem_compl.mpr hyW⟩⟩

open Classical in
/-- The kept constraints crossing `W`. -/
noncomputable def crossKept (ω : Sample N) (χ : Kept ω → Bool) (W : Finset (Fin (N * 3))) :
    Finset (Kept ω) :=
  univ.filter fun u => (vars (keptBoard ω χ) u ∩ W).Nonempty ∧ ¬ vars (keptBoard ω χ) u ⊆ W

theorem card_crossRaw_le (ω : Sample N) (χ : Kept ω → Bool) (W : Finset (Fin (N * 3))) :
    (crossRaw ω W).card ≤ (crossKept ω χ W).card + (deleted (rv ω)).card := by
  classical
  have hsub : crossRaw ω W ⊆ (crossKept ω χ W).map (Function.Embedding.subtype _) ∪
      deleted (rv ω) := by
    intro k hk
    by_cases hd : k ∈ deleted (rv ω)
    · exact Finset.mem_union_right _ hd
    · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨k, hd⟩, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_map]

/-- **Cut expansion of the kept system.** Every `W` with `t ≤ |W|` and `t ≤ n − |W|` is crossed
by at least `min(|W|, n − |W|)/200` kept constraints, once `200 L ≤ t`. -/
theorem kept_cut_expansion {ω : Sample N} {t L : ℕ} (hc : CutOK ω t) (hd : DelOK ω L)
    (htL : 200 * L ≤ t) (χ : Kept ω → Bool) (W : Finset (Fin (N * 3))) (h1 : t ≤ W.card)
    (h2 : t ≤ N * 3 - W.card) :
    min W.card (N * 3 - W.card) ≤ 200 * (crossKept ω χ W).card := by
  classical
  have hWn : W.card ≤ N * 3 := (Finset.card_le_univ W).trans (by simp)
  unfold DelOK at hd
  have hcompl : ∀ X : Finset (Fin (N * 3)), crossKept ω χ Xᶜ = crossKept ω χ X := by
    intro X
    ext u
    simp only [crossKept, Finset.mem_filter, Finset.mem_univ, true_and]
    exact crosses_compl _ _
  by_cases hW : 2 * W.card ≤ N * 3
  · have := hc W h1 hW
    have := card_crossRaw_le ω χ W
    have : min W.card (N * 3 - W.card) ≤ W.card := min_le_left _ _
    omega
  · have hcc : (Wᶜ).card = N * 3 - W.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have := hc Wᶜ (by omega) (by omega)
    have := card_crossRaw_le ω χ Wᶜ
    rw [hcompl] at this
    have : min W.card (N * 3 - W.card) ≤ N * 3 - W.card := min_le_right _ _
    omega

end RandomXor

end Redundancy
