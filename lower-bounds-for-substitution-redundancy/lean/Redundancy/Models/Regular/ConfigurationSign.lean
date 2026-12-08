import Redundancy.Models.Regular.ConfigurationExpansion
import Redundancy.Cnf.LocalDeficit.SharpTail

/-!
# The configuration model: signs

The pairing of the clauses of the configuration model and the sign first moment for local deficit.
Used for Theorem 2.
-/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### The twist -/

/-- The copy number at a slot. -/
def cidx (ω : CSample P N) (t : Fin (2 * P * N)) (c : Fin 3) : Fin P := (ω (t, c)).2.2

/-- **The twist of the literal copies by a sign vector.** -/
def ctw (s : Signs P N) : CPoint P N ≃ CPoint P N where
  toFun q := (q.1, xor q.2.1 (s q.2.2 q.1), q.2.2)
  invFun q := (q.1, xor q.2.1 (s q.2.2 q.1), q.2.2)
  left_inv q := by
    obtain ⟨x, b, i⟩ := q
    simp
  right_inv q := by
    obtain ⟨x, b, i⟩ := q
    simp

/-- **The twisted sample.** -/
def ctwS (ω : CSample P N) (s : Signs P N) : CSample P N := ω.trans (ctw s)

theorem crv_ctwS (ω : CSample P N) (s : Signs P N) : crv (ctwS ω s) = crv ω := rfl

theorem cdeleted_ctwS (ω : CSample P N) (s : Signs P N) : cdeleted (ctwS ω s) = cdeleted ω := by
  unfold cdeleted
  rw [crv_ctwS]

/-- For every `s` the twist is a bijection of the sample space. -/
def ctwEquiv (s : Signs P N) : CSample P N ≃ CSample P N where
  toFun ω := ctwS ω s
  invFun ω := ctwS ω s
  left_inv ω := by
    ext a : 1
    show ctw s (ctw s (ω a)) = ω a
    exact (ctw s).left_inv (ω a)
  right_inv ω := by
    ext a : 1
    show ctw s (ctw s (ω a)) = ω a
    exact (ctw s).left_inv (ω a)

/-! ### Avoiding a set of clauses -/

/-- `v` falls under the clause `t` of the twisted sample. -/
def CCov (ω : CSample P N) (v : Fin (N * 3) → Bool) (s : Signs P N) (t : Fin (2 * P * N)) :
    Prop :=
  ∀ c, v (cvar ω t c) = xor (csgn ω t c) (s (cidx ω t c) (cvar ω t c))

instance (ω : CSample P N) (v : Fin (N * 3) → Bool) (s : Signs P N) (t : Fin (2 * P * N)) :
    Decidable (CCov ω v s t) := by
  unfold CCov; infer_instance

open Classical in
/-- Force the three bits of clause `t` so that it lies over `v`. -/
noncomputable def cforce (ω : CSample P N) (v : Fin (N * 3) → Bool) (t : Fin (2 * P * N))
    (s : Signs P N) : Signs P N := fun i x =>
  if h : ∃ c, cidx ω t c = i ∧ cvar ω t c = x then xor (csgn ω t h.choose) (v x) else s i x

theorem cforce_cov {ω : CSample P N} (v : Fin (N * 3) → Bool) {t : Fin (2 * P * N)}
    (hinj : Function.Injective (cvar ω t)) (s : Signs P N) : CCov ω v (cforce ω v t s) t := by
  intro c
  have h : ∃ c', cidx ω t c' = cidx ω t c ∧ cvar ω t c' = cvar ω t c := ⟨c, rfl, rfl⟩
  have hc : h.choose = c := hinj h.choose_spec.2
  have e : cforce ω v t s (cidx ω t c) (cvar ω t c) =
      xor (csgn ω t h.choose) (v (cvar ω t c)) := by
    unfold cforce
    rw [dif_pos h]
  rw [e, hc]
  cases csgn ω t c <;> cases v (cvar ω t c) <;> rfl

theorem cforce_not_cov {ω : CSample P N} {v : Fin (N * 3) → Bool} {t t' : Fin (2 * P * N)}
    (hne : t' ≠ t) {s : Signs P N} (hs : ¬ CCov ω v s t') : ¬ CCov ω v (cforce ω v t s) t' := by
  intro hcov
  by_cases hex : ∃ c', ∃ c, cidx ω t c = cidx ω t' c' ∧ cvar ω t c = cvar ω t' c'
  · obtain ⟨c', h⟩ := hex
    have hc := hcov c'
    have e : cforce ω v t s (cidx ω t' c') (cvar ω t' c') =
        xor (csgn ω t h.choose) (v (cvar ω t' c')) := by
      unfold cforce
      rw [dif_pos h]
    rw [e] at hc
    have hsg : csgn ω t' c' = csgn ω t h.choose := by
      revert hc
      cases csgn ω t' c' <;> cases csgn ω t h.choose <;> cases v (cvar ω t' c') <;> simp
    have heq : ω (t', c') = ω (t, h.choose) :=
      Prod.ext h.choose_spec.2.symm (Prod.ext hsg h.choose_spec.1.symm)
    exact hne (congrArg Prod.fst (ω.injective heq))
  · apply hs
    intro c'
    have hc := hcov c'
    have e : cforce ω v t s (cidx ω t' c') (cvar ω t' c') = s (cidx ω t' c') (cvar ω t' c') := by
      unfold cforce
      rw [dif_neg fun h => hex ⟨c', h⟩]
    rwa [e] at hc

theorem cforce_inj {ω : CSample P N} {v : Fin (N * 3) → Bool} {t : Fin (2 * P * N)}
    {s₁ s₂ : Signs P N} (hf : cforce ω v t s₁ = cforce ω v t s₂)
    (hc : ∀ c, s₁ (cidx ω t c) (cvar ω t c) = s₂ (cidx ω t c) (cvar ω t c)) : s₁ = s₂ := by
  funext i x
  by_cases h : ∃ c, cidx ω t c = i ∧ cvar ω t c = x
  · obtain ⟨c, rfl, rfl⟩ := h
    exact hc c
  · have := congrFun (congrFun hf i) x
    unfold cforce at this
    rwa [dif_neg h, dif_neg h] at this

open Classical in
/-- **Avoiding a set of clauses with distinct variables**, in whole numbers. -/
theorem card_cavoid_mul_le (ω : CSample P N) (v : Fin (N * 3) → Bool)
    (R : Finset (Fin (2 * P * N))) (hR : ∀ t ∈ R, Function.Injective (cvar ω t)) :
    ((univ : Finset (Signs P N)).filter fun s => ∀ t ∈ R, ¬ CCov ω v s t).card * 8 ^ R.card ≤
      7 ^ R.card * Fintype.card (Signs P N) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert t R ht ih =>
    have ih' := ih fun t' ht' => hR t' (mem_insert_of_mem ht')
    obtain ⟨A, hA⟩ : ∃ A, A = (univ : Finset (Signs P N)).filter
      fun s => ∀ t' ∈ R, ¬ CCov ω v s t' := ⟨_, rfl⟩
    rw [← hA] at ih'
    have hB : ((univ : Finset (Signs P N)).filter fun s => ∀ t' ∈ insert t R, ¬ CCov ω v s t') =
        A.filter fun s => ¬ CCov ω v s t := by
      ext s
      simp only [hA, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
      exact and_comm
    have hsplit := card_filter_add_card_filter_not (s := A) (fun s => CCov ω v s t)
    have hAC : A.card ≤ 8 * (A.filter fun s => CCov ω v s t).card := by
      have h1 := card_le_mul_card_image (f := cforce ω v t) A 8 (fun s' _ => by
        have h := card_le_card_of_injOn (s := A.filter fun s => cforce ω v t s = s')
          (t := (univ : Finset (Fin 3 → Bool))) (fun s c => s (cidx ω t c) (cvar ω t c))
          (fun _ _ => mem_univ _) (fun s₁ h₁ s₂ h₂ h =>
            cforce_inj ((mem_filter.mp (mem_coe.mp h₁)).2.trans
              (mem_filter.mp (mem_coe.mp h₂)).2.symm) (congrFun h))
        simpa using h)
      refine h1.trans (Nat.mul_le_mul_left _ (card_le_card fun s' hs' => ?_))
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
      rw [hA] at hs
      have hs2 := (mem_filter.mp hs).2
      refine mem_filter.mpr ⟨?_, cforce_cov v (hR t (mem_insert_self _ _)) s⟩
      rw [hA]
      exact mem_filter.mpr ⟨mem_univ _, fun t' ht' =>
        cforce_not_cov (by rintro rfl; exact ht ht') (hs2 t' ht')⟩
    rw [hB, card_insert_of_notMem ht, pow_succ, pow_succ]
    have h8 : (A.filter fun s => ¬ CCov ω v s t).card * 8 ≤ 7 * A.card := by omega
    calc (A.filter fun s => ¬ CCov ω v s t).card * (8 ^ R.card * 8)
        = (A.filter fun s => ¬ CCov ω v s t).card * 8 * 8 ^ R.card := by ring
      _ ≤ 7 * A.card * 8 ^ R.card := Nat.mul_le_mul_right _ h8
      _ = 7 * (A.card * 8 ^ R.card) := by ring
      _ ≤ 7 * (7 ^ R.card * Fintype.card (Signs P N)) := Nat.mul_le_mul_left _ ih'
      _ = _ := by ring

open Classical in
/-- **Avoiding a set of clauses**: at most a `(7/8)^{|K|}` fraction of sign vectors. -/
theorem card_cavoidK_le (ω : CSample P N) (v : Fin (N * 3) → Bool)
    (K : Finset (Fin (2 * P * N))) (hK : ∀ t ∈ K, Function.Injective (cvar ω t)) :
    (((univ : Finset (Signs P N)).filter fun s => ∀ k ∈ K, ¬ CCov ω v s k).card : ℝ) ≤
      (8 ^ N) ^ P * (7 / 8 : ℝ) ^ K.card := by
  have h := card_cavoid_mul_le ω v K hK
  rw [card_signs] at h
  have hr : (((univ : Finset (Signs P N)).filter fun s => ∀ k ∈ K, ¬ CCov ω v s k).card : ℝ) *
      8 ^ K.card ≤ 7 ^ K.card * ((2 : ℝ) ^ (N * 3)) ^ P := by exact_mod_cast h
  have h2n : (2 : ℝ) ^ (N * 3) = 8 ^ N := by rw [mul_comm, pow_mul]; norm_num
  rw [h2n] at hr
  have h8 : (0 : ℝ) < 8 ^ K.card := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ h8]
  linarith

/-! ### Clauses meeting `M` -/

/-- The clauses of `K` lying over `v`. -/
def ccovK (ω : CSample P N) (v : Fin (N * 3) → Bool) (K : Finset (Fin (2 * P * N)))
    (s : Signs P N) : Finset (Fin (2 * P * N)) :=
  K.filter fun k => CCov ω v s k

open Classical in
/-- The kept clauses meeting `M`. -/
noncomputable def CKM (ω : CSample P N) (M : Finset (Fin (N * 3))) : Finset (Fin (2 * P * N)) :=
  univ.filter fun k => k ∉ cdeleted ω ∧ ¬ Disjoint (crv ω k) M

open Classical in
/-- **Covered kept clauses give covered clauses of the twisted formula.** -/
theorem card_ccovK_le_touchCov (ω : CSample P N) (s : Signs P N) (M : Finset (Fin (N * 3)))
    (u : Fin (N * 3) → Bool) :
    (ccovK ω u (CKM ω M) s).card ≤ touchCov (cfgF (ctwS ω s)) M u := by
  unfold touchCov
  have hkept : ∀ k ∈ ccovK ω u (CKM ω M) s, k ∉ cdeleted (ctwS ω s) := fun k hk => by
    rw [cdeleted_ctwS]; exact (mem_filter.mp (mem_filter.mp hk).1).2.1
  refine card_le_card_of_injOn (cclause (ctwS ω s)) (fun k hk => ?_) (fun k hk k' hk' h =>
    cclause_inj_kept (hkept k (mem_coe.mp hk)) (hkept k' (mem_coe.mp hk')) h)
  have hk' := hkept k (mem_coe.mp hk)
  obtain ⟨hkK, hc⟩ := mem_filter.mp (mem_coe.mp hk)
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_cfgF.mpr ⟨k, hk', rfl⟩, ?_, ?_⟩)
  · rw [support_cclause (cvar_injective_of_kept hk')]
    exact (mem_filter.mp hkK).2.2
  · intro xb hxb
    simp only [cclause, dif_pos (cvar_injective_of_kept hk'), mem_image, mem_univ,
      true_and] at hxb
    obtain ⟨c, rfl⟩ := hxb
    exact hc c

open Classical in
/-- **Many kept clauses meet `M`**: `2P |M| ≤ 3 (|CKM| + |cdeleted|)`. -/
theorem card_CKM_ge (ω : CSample P N) (M : Finset (Fin (N * 3))) :
    2 * P * M.card ≤ 3 * ((CKM ω M).card + (cdeleted ω).card) := by
  set S := (univ : Finset (CSlot P N)).filter fun a => (ω a).1 ∈ M with hS
  have hSc : S.card = 2 * P * M.card := by
    have he : S = (M ×ˢ (univ : Finset (Bool × Fin P))).map ω.symm.toEmbedding := by
      ext a
      rw [mem_map_equiv, Equiv.symm_symm]
      simp [hS]
    rw [he, card_map, card_product, card_univ]
    simp [Fintype.card_prod]
    ring
  set A := (univ : Finset (Fin (2 * P * N))).filter fun k => ¬ Disjoint (crv ω k) M with hA
  have hSA : S ⊆ A ×ˢ (univ : Finset (Fin 3)) := by
    intro a ha
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
    rw [not_disjoint_iff]
    exact ⟨(ω a).1, mem_image.mpr ⟨a.2, mem_univ _, rfl⟩, (mem_filter.mp ha).2⟩
  have h3 := card_le_card hSA
  rw [card_product, card_univ, Fintype.card_fin, hSc] at h3
  have h4 : A ⊆ CKM ω M ∪ cdeleted ω := by
    intro k hk
    by_cases hkd : k ∈ cdeleted ω
    · exact mem_union_right _ hkd
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hkd, (mem_filter.mp hk).2⟩)
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  omega

/-! ### The Chernoff tail and the union over `M` -/

open Classical in
/-- **Factorial moments of the avoided positions**:
`Σ_s (1 + u)^{|K \ ccovK s|} ≤ 8^{NP} (1 + 7u/8)^{|K|}`. -/
theorem csum_one_add_pow_avoid_le (π : CSample P N) (v : Fin (N * 3) → Bool)
    (K : Finset (Fin (2 * P * N))) (hK : ∀ t ∈ K, Function.Injective (cvar π t)) {u : ℝ}
    (hu : 0 ≤ u) :
    ∑ s : Signs P N, (1 + u) ^ (K \ ccovK π v K s).card ≤
      (8 ^ N) ^ P * (1 + 7 * u / 8) ^ K.card := by
  have hw : ∀ s : Signs P N, (1 + u) ^ (K \ ccovK π v K s).card =
      ∑ R ∈ K.powerset, if R ⊆ K \ ccovK π v K s then u ^ R.card else 0 := by
    intro s
    have h1 := Finset.sum_pow_mul_eq_add_pow u (1 : ℝ) (K \ ccovK π v K s)
    rw [← sum_filter]
    have hf : K.powerset.filter (fun R => R ⊆ K \ ccovK π v K s) = (K \ ccovK π v K s).powerset :=
        by
      ext R
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans sdiff_subset, h⟩⟩
    rw [hf, add_comm, ← h1]
    exact sum_congr rfl fun R _ => by rw [one_pow, mul_one]
  have hS : ∀ R ∈ K.powerset,
      (((univ : Finset (Signs P N)).filter fun s => R ⊆ K \ ccovK π v K s).card : ℝ) ≤
        (8 ^ N) ^ P * (7 / 8 : ℝ) ^ R.card := by
    intro R hRK
    have hRK' := mem_powerset.mp hRK
    refine le_trans ?_ (card_cavoidK_le π v R fun t ht => hK t (hRK' ht))
    exact_mod_cast card_le_card fun s hs => by
      obtain ⟨-, hsub⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_univ _, fun j hj hc => ?_⟩
      exact (mem_sdiff.mp (hsub hj)).2 (mem_filter.mpr ⟨hRK' hj, hc⟩)
  calc ∑ s : Signs P N, (1 + u) ^ (K \ ccovK π v K s).card
      = ∑ s : Signs P N, ∑ R ∈ K.powerset, if R ⊆ K \ ccovK π v K s then u ^ R.card else 0 :=
        sum_congr rfl fun s _ => hw s
    _ = ∑ R ∈ K.powerset, u ^ R.card *
          (((univ : Finset (Signs P N)).filter fun s => R ⊆ K \ ccovK π v K s).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun R _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ R ∈ K.powerset, u ^ R.card * ((8 ^ N) ^ P * (7 / 8 : ℝ) ^ R.card) :=
        sum_le_sum fun R hRK => mul_le_mul_of_nonneg_left (hS R hRK) (by positivity)
    _ = (8 ^ N) ^ P * (1 + 7 * u / 8) ^ K.card := by
        rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        rw [one_pow, mul_one, show (7 * u / 8 : ℝ) = u * (7 / 8) by ring, mul_pow]
        ring

open Classical in
/-- **The Chernoff lower tail**: `#{s : |ccovK s| < k} · y^k ≤ 8^{NP} ((7 + y)/8)^{|K|}` for
`0 < y ≤ 1`. -/
theorem card_ccovK_lt_le_sharp (π : CSample P N) (v : Fin (N * 3) → Bool) (K : Finset (Fin (2 * P *
    N)))
    (hK : ∀ t ∈ K, Function.Injective (cvar π t)) (k : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (((univ : Finset (Signs P N)).filter fun s => (ccovK π v K s).card < k).card : ℝ) * y ^ k ≤
      (8 ^ N) ^ P * ((7 + y) / 8) ^ K.card := by
  set u : ℝ := 1 / y - 1 with hu
  have hu0 : 0 ≤ u := by
    rw [hu, sub_nonneg, le_div_iff₀ hy0]; linarith
  have h1u : 1 + u = 1 / y := by rw [hu]; ring
  have h7u : 1 + 7 * u / 8 = (7 + y) / 8 * (1 / y) := by
    rw [hu]; field_simp; ring
  have hmain := csum_one_add_pow_avoid_le π v K hK hu0
  rw [h1u, h7u, mul_pow] at hmain
  set Bd := (univ : Finset (Signs P N)).filter fun s => (ccovK π v K s).card < k with hBd
  have hinv1 : (1 : ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy0]; linarith
  -- each bad sign vector has weight at least `(1/y)^{|K| − k}`
  have hlow : (Bd.card : ℝ) * (1 / y) ^ (K.card - k) ≤
      ∑ s : Signs P N, (1 / y) ^ (K \ ccovK π v K s).card := by
    calc (Bd.card : ℝ) * (1 / y) ^ (K.card - k) = ∑ _s ∈ Bd, (1 / y) ^ (K.card - k) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Bd, (1 / y) ^ (K \ ccovK π v K s).card := by
          refine sum_le_sum fun s hs => pow_le_pow_right₀ hinv1 ?_
          have hlt := (mem_filter.mp hs).2
          have hc := card_sdiff_of_subset (show ccovK π v K s ⊆ K from filter_subset _ _)
          rw [hc]
          omega
      _ ≤ ∑ s : Signs P N, (1 / y) ^ (K \ ccovK π v K s).card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  -- `y^k ≤ y^{|K|} (1/y)^{|K| − k}`
  have hyk : y ^ k ≤ y ^ K.card * (1 / y) ^ (K.card - k) := by
    rcases le_total k K.card with hk | hk
    · have : y ^ K.card = y ^ k * y ^ (K.card - k) := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc, ← mul_pow, mul_one_div_cancel hy0.ne', one_pow, mul_one]
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      exact pow_le_pow_of_le_one hy0.le hy1 hk
  have hyK : (0 : ℝ) < y ^ K.card := by positivity
  calc (Bd.card : ℝ) * y ^ k ≤ (Bd.card : ℝ) * (y ^ K.card * (1 / y) ^ (K.card - k)) :=
        mul_le_mul_of_nonneg_left hyk (Nat.cast_nonneg _)
    _ = y ^ K.card * ((Bd.card : ℝ) * (1 / y) ^ (K.card - k)) := by ring
    _ ≤ y ^ K.card * ((8 ^ N) ^ P * (((7 + y) / 8) ^ K.card * (1 / y) ^ K.card)) :=
        mul_le_mul_of_nonneg_left (hlow.trans hmain) hyK.le
    _ = (8 ^ N) ^ P * ((7 + y) / 8) ^ K.card * (y ^ K.card * (1 / y) ^ K.card) := by ring
    _ = (8 ^ N) ^ P * ((7 + y) / 8) ^ K.card := by
        rw [← mul_pow, mul_one_div_cancel hy0.ne', one_pow, mul_one]

open Classical in
/-- **One corner, one `M`**, with the Chernoff rate. -/
theorem ccard_touchCov_lt_le_sharp (π : CSample P N) (M : Finset (Fin (N * 3)))
    (u : Vertex (N * 3)) (k : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (((univ : Finset (Signs P N)).filter fun s => touchCov (cfgF (ctwS π s)) M u < k).card : ℝ) ≤
      (8 ^ N) ^ P * ((7 + y) / 8) ^ (CKM π M).card / y ^ k := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (card_ccovK_lt_le_sharp π u (CKM π M)
    (fun t ht => cvar_injective_of_kept (mem_filter.mp ht).2.1) k hy0 hy1)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun s hs => mem_filter.mpr ⟨mem_univ _,
    lt_of_le_of_lt (card_ccovK_le_touchCov π s M u) (mem_filter.mp hs).2⟩

/-- **Markov over signs** with a general constant `c`. -/
theorem ccard_failAt_le_gen (π : CSample P N) (M : Finset (Fin (N * 3))) (k c : ℕ) {B : ℝ}
    (hB : ∀ u : Vertex (N * 3),
      (((univ : Finset (Signs P N)).filter fun s => touchCov (cfgF (ctwS π s)) M u < k).card : ℝ) ≤
          B) :
    (((univ : Finset (Signs P N)).filter fun s => 2 ^ (N * 3) < c *
      ((univ : Finset (Vertex (N * 3))).filter fun u =>
        touchCov (cfgF (ctwS π s)) M u < k).card).card : ℝ) ≤ c * B := by
  classical
  set Fl := (univ : Finset (Signs P N)).filter fun s => 2 ^ (N * 3) < c *
      ((univ : Finset (Vertex (N * 3))).filter fun u => touchCov (cfgF (ctwS π s)) M u < k).card
  have hswap : ∑ s : Signs P N, (((univ : Finset (Vertex (N * 3))).filter fun u =>
      touchCov (cfgF (ctwS π s)) M u < k).card : ℝ) = ∑ u : Vertex (N * 3),
      (((univ : Finset (Signs P N)).filter fun s => touchCov (cfgF (ctwS π s)) M u < k).card : ℝ)
          := by
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
  have hpos : (0 : ℝ) < 2 ^ (N * 3) := by positivity
  have hcardV : ((univ : Finset (Vertex (N * 3))).card : ℝ) = 2 ^ (N * 3) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring
  have key : (Fl.card : ℝ) * 2 ^ (N * 3) ≤ c * (2 ^ (N * 3) * B) := by
    calc (Fl.card : ℝ) * 2 ^ (N * 3) = ∑ _s ∈ Fl, (2 : ℝ) ^ (N * 3) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Fl, (c : ℝ) * (((univ : Finset (Vertex (N * 3))).filter fun u =>
            touchCov (cfgF (ctwS π s)) M u < k).card : ℝ) := by
          refine sum_le_sum fun s hs => ?_
          have := (mem_filter.mp hs).2
          exact_mod_cast this.le
      _ ≤ ∑ s : Signs P N, (c : ℝ) * (((univ : Finset (Vertex (N * 3))).filter
            fun u => touchCov (cfgF (ctwS π s)) M u < k).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = c * ∑ u : Vertex (N * 3),
            (((univ : Finset (Signs P N)).filter fun s =>
              touchCov (cfgF (ctwS π s)) M u < k).card : ℝ) := by rw [← mul_sum, hswap]
      _ ≤ c * ∑ _u : Vertex (N * 3), B :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hB u) (by positivity)
      _ = c * (2 ^ (N * 3) * B) := by rw [sum_const, nsmul_eq_mul, hcardV]
  have h2 : (Fl.card : ℝ) * 2 ^ (N * 3) ≤ (c * B) * 2 ^ (N * 3) := by linarith [key]
  exact le_of_mul_le_mul_right h2 hpos

open Classical in
/-- **The local deficit of the layered CNF, sharp first moment**: for every `π` with at most
`D` deletions, all but an `(m / a^D) ρ^T / (1 − ρ)` fraction of sign vectors give
`LocalDeficit (cfgF (ctwS π s)) γn γd T`, where `a = (7 + y)/8`, `γn m ≤ κ γd (m − 1)` and
`e · 3N · 2 a^{⌊2P/3⌋} / y^κ ≤ ρ T`. -/
theorem ccard_not_localDeficit_sharp (π : CSample P N) {γn γd κ m T D : ℕ}
    (hm : 1 ≤ m) (hκ : γn * m ≤ κ * γd * (m - 1)) (hT : 1 ≤ T) (hD : (cdeleted π).card ≤
        D) {y ρ : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq : Real.exp 1 * (N * 3 : ℕ) * (2 * ((7 + y) / 8) ^ ((2 * P) / 3) / y ^ κ) ≤ ρ * T) :
    (((univ : Finset (Signs P N)).filter fun s =>
        ¬ LocalDeficit (cfgF (ctwS π s)) γn γd T).card : ℝ) ≤
      (8 ^ N) ^ P * (m / ((7 + y) / 8) ^ D) * (ρ ^ T / (1 - ρ)) := by
  set a := (7 + y) / 8 with hadef
  set q := 2 * a ^ ((2 * P) / 3) / y ^ κ with hqdef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [hadef]; linarith
  have hq0 : 0 ≤ q := by positivity
  let Fl : Finset (Fin (N * 3)) → Finset (Signs P N) := fun M =>
    (univ : Finset (Signs P N)).filter fun s => 2 ^ (N * 3) < m * 2 ^ M.card *
      ((univ : Finset (Vertex (N * 3))).filter fun u =>
        touchCov (cfgF (ctwS π s)) M u < κ * M.card).card
  -- step A: the union over `M`
  have hsub : ((univ : Finset (Signs P N)).filter fun s =>
      ¬ LocalDeficit (cfgF (ctwS π s)) γn γd T) ⊆
      ((univ : Finset (Finset (Fin (N * 3)))).filter fun M => T ≤ M.card).biUnion Fl := by
    intro s hs
    obtain ⟨M, hTM, hM⟩ := exists_bad_of_not_localDeficit_gen hm hκ (mem_filter.mp hs).2
    exact mem_biUnion.mpr ⟨M, mem_filter.mpr ⟨mem_univ _, hTM⟩,
      mem_filter.mpr ⟨mem_univ _, hM⟩⟩
  have hA : (((univ : Finset (Signs P N)).filter fun s =>
      ¬ LocalDeficit (cfgF (ctwS π s)) γn γd T).card : ℝ) ≤
      ∑ M ∈ (univ : Finset (Finset (Fin (N * 3)))).filter (fun M => T ≤ M.card),
        ((Fl M).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  -- step B: one `M`
  have hB : ∀ M : Finset (Fin (N * 3)), ((Fl M).card : ℝ) ≤
      (8 ^ N) ^ P * (m / a ^ D) * q ^ M.card := by
    intro M
    set t := M.card
    have h1 := ccard_failAt_le_gen π M (κ * t) (m * 2 ^ t)
      (B := (8 ^ N) ^ P * a ^ (CKM π M).card / y ^ (κ * t))
      fun u => ccard_touchCov_lt_le_sharp π M u (κ * t) hy0 hy1
    refine h1.trans ?_
    have hKM : (2 * P) / 3 * t ≤ (CKM π M).card + D := by
      have := card_CKM_ge π M
      have h3 : (2 * P) / 3 * 3 ≤ 2 * P := Nat.div_mul_le_self _ _
      nlinarith
    have hapow : a ^ (CKM π M).card * a ^ D ≤ a ^ ((2 * P) / 3 * t) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one ha0.le ha1 hKM
    have hD' : 0 < a ^ D := by positivity
    have e1 : a ^ (CKM π M).card ≤ a ^ ((2 * P) / 3 * t) / a ^ D := by
      rw [le_div_iff₀ hD']; exact hapow
    have hqt : q ^ t = 2 ^ t * (a ^ ((2 * P) / 3 * t)) / y ^ (κ * t) := by
      rw [hqdef, div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hyk : 0 < y ^ (κ * t) := by positivity
    have e2 : (8 ^ N) ^ P * a ^ (CKM π M).card / y ^ (κ * t) ≤
        (8 ^ N) ^ P * (a ^ ((2 * P) / 3 * t) / a ^ D) / y ^ (κ * t) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e1 (by positivity)) hyk.le
    calc ((m * 2 ^ t : ℕ) : ℝ) * ((8 ^ N) ^ P * a ^ (CKM π M).card / y ^ (κ * t))
        ≤ ((m * 2 ^ t : ℕ) : ℝ) * ((8 ^ N) ^ P * (a ^ ((2 * P) / 3 * t) / a ^ D) /
            y ^ (κ * t)) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (8 ^ N) ^ P * (m / a ^ D) * q ^ t := by
          rw [hqt]; push_cast; field_simp
  -- step C
  have hC := sum_pow_card_le_gen (N * 3) T hT hq0 hρ0 hρ1 hq
  calc (((univ : Finset (Signs P N)).filter fun s =>
        ¬ LocalDeficit (cfgF (ctwS π s)) γn γd T).card : ℝ)
      ≤ ∑ M ∈ (univ : Finset (Finset (Fin (N * 3)))).filter (fun M => T ≤ M.card),
          (8 ^ N) ^ P * (m / a ^ D) * q ^ M.card := hA.trans (sum_le_sum fun M _ => hB M)
    _ = (8 ^ N) ^ P * (m / a ^ D) *
          ∑ M ∈ (univ : Finset (Finset (Fin (N * 3)))).filter (fun M => T ≤ M.card),
            q ^ M.card := by rw [mul_sum]
    _ ≤ (8 ^ N) ^ P * (m / a ^ D) * (ρ ^ T / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hC (by positivity)

end Regular

end Redundancy
