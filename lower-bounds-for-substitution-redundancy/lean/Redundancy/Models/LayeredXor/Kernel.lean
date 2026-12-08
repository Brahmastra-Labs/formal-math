import Redundancy.Models.LayeredXor.Model

/-!
# Random 3-XOR systems: the kernel

A first moment over even sets of every size, with exceptions: the kernel is trivial at linear scale.
Used for Theorem 1.
-/

/-! ## Even sets at linear scale

Fix a variable set `S` of size `s` and a set `O` of at most `L` exceptional
positions. We bound the samples in which every position outside `O` reads `S` evenly.

* **Averaging** (`card_pre_mul_choose`). In one layer the event depends only on the slot set
  `X = π⁻¹ S`, and the number of permutations with a given property of `π⁻¹ S` does not depend
  on `S` beyond `|S|` (`card_pre_congr`, relabelling variables). So it is `n!/C(n, s)` times the
  number of good slot sets of size `s`.
* **Patterns** (`card_patEven_le`, `card_evenPat_le`). A slot set even on every triple outside
  `O'` is a subset of the `3|O'|` exceptional slots together with a set even on *every* triple.
  A set even on every triple with `2j` slots chooses `j` triples and one missing corner in each:
  at most `C(N, j) 3^j`.
* **The ratio** (`choose_mul_three_pow_le`). `Q(N, j) = C(N, j) 3^j / C(3N, 2j)` satisfies
  `Q(N, j) = f · Q(N − 1, j − 1)` with `f ≤ G(x) · 3N/(3N − 2)`, `G(x) = 2m(1 − m)`,
  `m = min(x, 1/2)`, for every `x ≥ 2j/(3N)`; the correction factors telescope, so
  `Q(N, j) ≤ 3(N + 1) G(x)^j`. (This is the sequential exposure of the triples: the next
  triple holding an `S`-slot must hold exactly one more.)
* **One layer** (`card_layerEven_le`): at most `n! · 216^{o} (3o + 1) · 9 (N + 1) · G(s/n)^{⌊(s −
  3o)/2⌋}` permutations, `o = |O'|`, once `N ≥ 12 o + 8`.
* **All layers and all `S`, `O`** (`card_tkBad_le`). With `C(n, s) ≤ (3n/s)^s` and
  `24 θ²(1 − θ)³ ≤ 6/7` (`θ ≤ 1/2`), resp. `C(n, s) ≤ 2^{2s}` (`θ > 1/2`), each size `s`
  contributes at most `(6/7)^s` times factors polynomial in `N`; summed over `s ≥ s₀` this is
  `poly(N) (6/7)^{s₀}`, which tends to zero when `s₀` is linear in `N`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

variable {N : ℕ}

/-! ### Averaging over the variable set -/

section Averaging

variable {n : ℕ}

/-- The slots that a permutation sends into `S`. -/
def pre (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => π x ∈ S

theorem card_pre (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : (pre π S).card = S.card := by
  refine Finset.card_bij (fun x _ => π x) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x _ y _ h => π.injective h) (fun y hy => ⟨π.symm y, ?_, by simp⟩)
  simpa [pre] using hy

/-- A permutation sending `S` onto `S'` (sets of the same size). -/
theorem exists_perm_iff {S S' : Finset (Fin n)} (h : S.card = S'.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x, σ x ∈ S' ↔ x ∈ S := by
  classical
  have e1 : {x // x ∈ S} ≃ {x // x ∈ S'} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, h])
  have e2 : {x // ¬ x ∈ S} ≃ {x // ¬ x ∈ S'} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, h])
  refine ⟨Equiv.subtypeCongr e1 e2, fun x => ?_⟩
  by_cases hx : x ∈ S
  · have : Equiv.subtypeCongr e1 e2 x = e1 ⟨x, hx⟩ := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [this]
    exact ⟨fun _ => hx, fun _ => (e1 ⟨x, hx⟩).2⟩
  · have : Equiv.subtypeCongr e1 e2 x = e2 ⟨x, hx⟩ := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    rw [this]
    exact ⟨fun h' => absurd h' (e2 ⟨x, hx⟩).2, fun h' => absurd h' hx⟩

/-- **Only the size of `S` matters.** -/
theorem card_pre_congr (Φ : Finset (Fin n) → Prop) [DecidablePred Φ] {S S' : Finset (Fin n)}
    (h : S.card = S'.card) :
    (univ.filter fun π : Equiv.Perm (Fin n) => Φ (pre π S)).card =
      (univ.filter fun π : Equiv.Perm (Fin n) => Φ (pre π S')).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_iff h
  refine Finset.card_nbij' (fun π => σ * π) (fun τ => σ⁻¹ * τ) (fun π hπ => ?_)
    (fun τ hτ => ?_) (fun π _ => by simp) (fun τ _ => by simp)
  · have hp : pre (σ * π) S' = pre π S := by
      ext x; simp [pre, hσ]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    rwa [hp]
  · have hp : pre (σ⁻¹ * τ) S = pre τ S' := by
      ext x
      simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
      refine (hσ _).symm.trans ?_
      simp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
    rwa [hp]

/-- **Averaging.** For `|S| = s`, the permutations whose slot set `π⁻¹ S` has property `Φ`,
times `C(n, s)`, are `n!` times the slot sets of size `s` with property `Φ`. -/
theorem card_pre_mul_choose (Φ : Finset (Fin n) → Prop) [DecidablePred Φ]
    (S : Finset (Fin n)) :
    (univ.filter fun π : Equiv.Perm (Fin n) => Φ (pre π S)).card * n.choose S.card =
      n.factorial * (((univ : Finset (Fin n)).powersetCard S.card).filter Φ).card := by
  classical
  set s := S.card
  have hsum : ∑ S' ∈ (univ : Finset (Fin n)).powersetCard s,
      (univ.filter fun π : Equiv.Perm (Fin n) => Φ (pre π S')).card =
      (univ.filter fun π : Equiv.Perm (Fin n) => Φ (pre π S)).card * n.choose s := by
    rw [Finset.sum_congr rfl fun S' hS' => card_pre_congr Φ
      ((Finset.mem_powersetCard.mp hS').2.trans rfl : S'.card = S.card), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [← hsum, sum_card_filter_comm]
  have hfix : ∀ π : Equiv.Perm (Fin n),
      (((univ : Finset (Fin n)).powersetCard s).filter fun S' => Φ (pre π S')).card =
        (((univ : Finset (Fin n)).powersetCard s).filter Φ).card := by
    intro π
    refine Finset.card_nbij' (fun S' => pre π S') (fun X => X.map π.toEmbedding)
      (fun S' hS' => ?_) (fun X hX => ?_) (fun S' _ => ?_) (fun X _ => ?_)
    · simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS' ⊢
      exact ⟨⟨Finset.subset_univ _, (card_pre π S').trans hS'.1.2⟩, hS'.2⟩
    · simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hX ⊢
      have hp : pre π (X.map π.toEmbedding) = X := by
        ext x; simp [pre]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hX.1.2⟩, ?_⟩
      rw [hp]; exact hX.2
    · ext y
      simp only [pre, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨π.symm y, by simpa using hy, by simp⟩⟩
    · ext x; simp [pre]
  rw [Finset.sum_congr rfl fun π _ => hfix π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

end Averaging

/-! ### Even patterns -/

/-- The corners of triple `t` in the slot set `X`. -/
def corners (X : Finset (Fin (N * 3))) (t : Fin N) : Finset (Fin 3) :=
  univ.filter fun c => slot t c ∈ X

/-- `X` meets every triple outside `O'` in an even number of slots. -/
def PatEven (O' : Finset (Fin N)) (X : Finset (Fin (N * 3))) : Prop :=
  ∀ t, t ∉ O' → Even (corners X t).card

instance (O' : Finset (Fin N)) : DecidablePred (PatEven O') := fun _ => by
  unfold PatEven; infer_instance

/-- The slots of the triples of `O'`. -/
def oSlots (O' : Finset (Fin N)) : Finset (Fin (N * 3)) :=
  (O' ×ˢ (univ : Finset (Fin 3))).image fun q => slot q.1 q.2

theorem card_oSlots (O' : Finset (Fin N)) : (oSlots O').card = 3 * O'.card := by
  rw [oSlots, Finset.card_image_of_injective _ slot_injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, mul_comm]

theorem slot_mem_oSlots {O' : Finset (Fin N)} {t : Fin N} {c : Fin 3} :
    slot t c ∈ oSlots O' ↔ t ∈ O' := by
  simp only [oSlots, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨t', c'⟩, ht', h⟩
    rw [(slot_inj.mp h).1] at ht'
    exact ht'
  · intro ht; exact ⟨(t, c), ht, rfl⟩

/-- The number of slot sets of size `s'` even on every triple. -/
noncomputable def evenPat (N s' : ℕ) : ℕ :=
  (((univ : Finset (Fin (N * 3))).powersetCard s').filter (PatEven ∅)).card

/-- **Exceptions cost a factor `8^{|O'|}`.** -/
theorem card_patEven_le (O' : Finset (Fin N)) (s : ℕ) :
    (((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatEven O')).card ≤
      8 ^ O'.card * ∑ c ∈ Finset.range (3 * O'.card + 1), evenPat N (s - c) := by
  classical
  set A := oSlots O'
  let Y : ℕ → Finset (Finset (Fin (N * 3))) := fun c =>
    ((univ : Finset (Fin (N * 3))).powersetCard (s - c)).filter (PatEven ∅)
  have hmap : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatEven O'),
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
        rw [this]; exact ⟨0, rfl⟩
      · have : corners (X \ A) t = corners X t := by
          ext c
          simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h' => ht (slot_mem_oSlots.mp h')⟩⟩
        rw [this]; exact hXe t ht
  have hinj : Set.InjOn (fun X : Finset (Fin (N * 3)) => (X ∩ A, X \ A))
      (((univ : Finset (Fin (N * 3))).powersetCard s).filter (PatEven O') : Set _) := by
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
    _ = 8 ^ O'.card * ∑ c ∈ Finset.range (3 * O'.card + 1), evenPat N (s - c) := by
        rw [Finset.card_powerset, card_oSlots, pow_mul]
        norm_num
        rfl

/-- The total size of a slot set, triple by triple. -/
theorem card_eq_sum_corners (X : Finset (Fin (N * 3))) :
    X.card = ∑ t, (corners X t).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := X) (t := univ)
    (f := fun x => (finProdFinEquiv.symm x).1) (fun _ _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.card_bij (fun x _ => (finProdFinEquiv.symm x).2) (fun x hx => ?_)
    (fun x hx y hy hxy => ?_) (fun c hc => ?_)
  · obtain ⟨hxX, hxt⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : slot t (finProdFinEquiv.symm x).2 = x := by
      rw [← hxt]
      show finProdFinEquiv ((finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2) = x
      rw [Prod.mk.eta]; exact Equiv.apply_symm_apply _ _
    rw [this]; exact hxX
  · have hx2 := (Finset.mem_filter.mp hx).2
    have hy2 := (Finset.mem_filter.mp hy).2
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (hx2.trans hy2.symm) hxy
  · have hc' := (Finset.mem_filter.mp hc).2
    refine ⟨slot t c, Finset.mem_filter.mpr ⟨hc', ?_⟩, ?_⟩
    · simp [slot]
    · simp [slot]

/-- The missing corner of a triple met twice. -/
noncomputable def missing (X : Finset (Fin (N * 3))) (t : Fin N) : Fin 3 :=
  if h : (univ.filter fun c => slot t c ∉ X).Nonempty then
    (univ.filter fun c => slot t c ∉ X).min' h else 0

/-- **Even patterns are few**: at most `C(N, s'/2) 3^{s'/2}`. -/
theorem card_evenPat_le (s' : ℕ) : evenPat N s' ≤ N.choose (s' / 2) * 3 ^ (s' / 2) := by
  classical
  set j := s' / 2
  let T : Finset (Σ _ : Finset (Fin N), Fin N → Fin 3) :=
    ((univ : Finset (Fin N)).powersetCard j).sigma fun J =>
      Fintype.piFinset fun t => if t ∈ J then univ else {0}
  have hT : T.card = N.choose j * 3 ^ j := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl fun J hJ => (show
        (Fintype.piFinset fun t : Fin N => if t ∈ J then (univ : Finset (Fin 3)) else {0}).card =
        3 ^ j by
      rw [Fintype.card_piFinset]
      rw [Finset.prod_congr rfl fun t _ => (show
          (if t ∈ J then (univ : Finset (Fin 3)) else {0}).card = if t ∈ J then 3 else 1 by
        split_ifs <;> simp)]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
        (Finset.mem_powersetCard.mp hJ).2])]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  let F : Finset (Fin (N * 3)) → (Σ _ : Finset (Fin N), Fin N → Fin 3) := fun X =>
    ⟨univ.filter fun t => (corners X t).Nonempty,
      fun t => if (corners X t).Nonempty then missing X t else 0⟩
  -- an even triple meets `X` in zero or two corners
  have htwo : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard s').filter (PatEven ∅),
      ∀ t, (corners X t).Nonempty → (corners X t).card = 2 := by
    intro X hX t ht
    have he := (Finset.mem_filter.mp hX).2 t (Finset.notMem_empty t)
    have h3 : (corners X t).card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
    have h1 := ht.card_pos
    obtain ⟨k, hk⟩ := he
    omega
  have hmiss : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard s').filter (PatEven ∅),
      ∀ t, (corners X t).Nonempty → ∀ c, slot t c ∈ X ↔ c ≠ missing X t := by
    intro X hX t ht c
    have h2 := htwo X hX t ht
    have hc : (univ.filter fun c => slot t c ∉ X).card = 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 3)))
        (fun c => slot t c ∈ X)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      change (corners X t).card + _ = 3 at this
      omega
    obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hc
    have hm : missing X t = c0 := by
      unfold missing
      rw [dif_pos (by rw [hc0]; exact Finset.singleton_nonempty _)]
      simp [hc0]
    rw [hm]
    have := Finset.ext_iff.mp hc0 c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
    tauto
  have hmapsto : ∀ X ∈ ((univ : Finset (Fin (N * 3))).powersetCard s').filter (PatEven ∅),
      F X ∈ T := by
    intro X hX
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Fintype.mem_piFinset.mpr fun t => ?_⟩
    · have hXc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2
      have hsum := card_eq_sum_corners X
      have : ∑ t, (corners X t).card =
          ∑ t, if (corners X t).Nonempty then 2 else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with h
        · exact htwo X hX t h
        · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hsum
      change (univ.filter fun t => (corners X t).Nonempty).card = s' / 2
      omega
    · show (if (corners X t).Nonempty then missing X t else 0) ∈
        if t ∈ univ.filter (fun t => (corners X t).Nonempty) then univ else {0}
      by_cases h : (corners X t).Nonempty
      · simp [h]
      · simp [h]
  have hinj : Set.InjOn F (((univ : Finset (Fin (N * 3))).powersetCard s').filter
      (PatEven ∅) : Set _) := by
    intro X hX X' hX' h
    have h1 : (univ.filter fun t => (corners X t).Nonempty) =
        univ.filter fun t => (corners X' t).Nonempty := congrArg Sigma.fst h
    have h2 := congrArg Sigma.snd h
    have h2' : ∀ t, (if (corners X t).Nonempty then missing X t else 0) =
        (if (corners X' t).Nonempty then missing X' t else 0) := by
      intro t
      have := congr_fun (eq_of_heq ((Sigma.mk.inj_iff.mp h).2)) t
      exact this
    ext x
    obtain ⟨t, c, rfl⟩ := exists_slot x
    have hne : (corners X t).Nonempty ↔ (corners X' t).Nonempty := by
      have := Finset.ext_iff.mp h1 t
      simpa using this
    by_cases ht : (corners X t).Nonempty
    · have ht' := hne.mp ht
      have hm := h2' t
      rw [if_pos ht, if_pos ht'] at hm
      rw [hmiss X hX t ht, hmiss X' hX' t ht', hm]
    · have ht' : ¬ (corners X' t).Nonempty := fun h => ht (hne.mpr h)
      have e1 : slot t c ∉ X := fun hx => ht ⟨c, by simp [corners, hx]⟩
      have e2 : slot t c ∉ X' := fun hx => ht' ⟨c, by simp [corners, hx]⟩
      exact ⟨fun hx => absurd hx e1, fun hx => absurd hx e2⟩
  calc evenPat N s' ≤ T.card := Finset.card_le_card_of_injOn F hmapsto hinj
    _ = _ := hT

end RandomXor

end Redundancy
