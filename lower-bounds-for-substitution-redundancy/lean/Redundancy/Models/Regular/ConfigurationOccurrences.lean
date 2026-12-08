import Redundancy.Models.Regular.ConfigurationCount
import Redundancy.Cnf.Sparse.Inequalities

/-!
# The configuration model: occurrence sparsity

Occurrence sparsity of the configuration model up to `n / 2^16` variables, with high probability.
Used for Theorem 2.
-/

/-! ## Occurrence sparsity in the configuration model

`COccSparse ω C T`: every set `M` of at most `T` variables has
`Σ_{k : |crv ω k ∩ M| ≥ 2} |crv ω k ∩ M| ≤ C |M|` over the clauses `k` of the sample (all of
them). It implies `OccSparse (cfgF ω) C T` (`occSparse_of_cOccSparse`).

* `ccard_slots_into_le`: a fixed set `Z` of slots lands in a set `W` of variables in at most a
  `(|W|/n)^{|Z|}` fraction of the samples (the pin lemma ).
* `exists_slots_of_cbadM`: a failing `M` gives a slot set landing in `M` with more than `C|M|`
  slots and at least two per clause. (A clause may repeat a variable; the slot count is then
  at least the number of variables, which is the direction needed.) -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-- **Occurrence sparsity of the clauses of a sample up to `T`.** -/
def COccSparse (π : CSample P N) (C T : ℕ) : Prop :=
  ∀ M : Finset (Fin (N * 3)), M.card ≤ T →
    ∑ k ∈ (univ : Finset (Fin (2 * P * N))).filter (fun k => 2 ≤ (crv π k ∩ M).card),
      (crv π k ∩ M).card ≤ C * M.card

/-- **The clauses of the sample control the formula.** -/
theorem occSparse_of_cOccSparse {π : CSample P N} {C T : ℕ} (h : COccSparse π C T) :
    OccSparse (cfgF π) C T := by
  classical
  intro M hM
  refine le_trans ?_ (h M hM)
  set K' := (univ : Finset (Fin (2 * P * N))).filter
    (fun k => k ∉ cdeleted π ∧ 2 ≤ (crv π k ∩ M).card) with hK'
  have hsub : (cfgF π).filter (fun Q => 2 ≤ (Q.support ∩ M).card) ⊆ K'.image (cclause π) := by
    intro Q hQ
    obtain ⟨hQF, h2⟩ := mem_filter.mp hQ
    obtain ⟨k, hk, rfl⟩ := mem_cfgF.mp hQF
    rw [support_cclause (cvar_injective_of_kept hk)] at h2
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk, h2⟩, rfl⟩
  calc ∑ Q ∈ (cfgF π).filter (fun Q => 2 ≤ (Q.support ∩ M).card), (Q.support ∩ M).card
      ≤ ∑ Q ∈ K'.image (cclause π), (Q.support ∩ M).card :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ k ∈ K', ((cclause π k).support ∩ M).card := sum_image_le_nat _ _ _
    _ = ∑ k ∈ K', (crv π k ∩ M).card := sum_congr rfl fun k hk => by
        rw [support_cclause (cvar_injective_of_kept (mem_filter.mp hk).2.1)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hk).2.2⟩) (fun _ _ _ => Nat.zero_le _)

/-! ### Slots into a set -/

/-- **A fixed slot set lands in `W`** in at most a `(|W|/n)^{|Z|}` fraction of the samples. -/
theorem ccard_slots_into_le (hP : 0 < P) (hN : 0 < N) (Z : Finset (Fin (2 * P * N) × Fin 3))
    (W : Finset (Fin (N * 3))) :
    ((univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ W).card : ℝ) ≤
      ((6 * P * N).factorial : ℝ) * ((W.card : ℝ) / (N * 3 : ℕ)) ^ Z.card := by
  classical
  have hsub : (univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ W) ⊆
      univ.filter fun π : CSample P N => ∀ a ∈ Z,
        π a ∈ W ×ˢ (univ : Finset (Bool × Fin P)) := by
    intro π hπ
    have h := (mem_filter.mp hπ).2
    exact mem_filter.mpr ⟨mem_univ _, fun a ha => mem_product.mpr ⟨h a ha, mem_univ _⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_equivInto_mul (card_cslot P N) (card_cpoint P N) Z
    (W ×ˢ (univ : Finset (Bool × Fin P)))
  have hT : (W ×ˢ (univ : Finset (Bool × Fin P))).card = W.card * (2 * P) := by
    rw [card_product, card_univ]; simp [Fintype.card_prod]
  rw [hT] at h2
  set c := (univ.filter fun π : CSample P N => ∀ a ∈ Z,
        π a ∈ W ×ˢ (univ : Finset (Bool × Fin P))).card
  have h3 : ((c * (6 * P * N) ^ Z.card : ℕ) : ℝ) ≤
      (((W.card * (2 * P)) ^ Z.card * (6 * P * N).factorial : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h3
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (0 : ℝ) < (6 * (P : ℝ) * N) ^ Z.card := by positivity
  have hfrac : (W.card : ℝ) / (N * 3 : ℕ) = (W.card * (2 * P)) / (6 * P * N) := by
    push_cast; field_simp; ring
  calc ((univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ W).card : ℝ)
      ≤ (c : ℝ) := by exact_mod_cast h1
    _ ≤ ((6 * P * N).factorial : ℝ) * ((W.card : ℝ) / (N * 3 : ℕ)) ^ Z.card := by
        rw [hfrac, div_pow, mul_div_assoc', le_div_iff₀ hpow]
        linarith

/-! ### One set `M` -/

theorem card_crv_inter_le (π : CSample P N) (k : Fin (2 * P * N)) (M : Finset (Fin (N * 3))) :
    (crv π k ∩ M).card ≤ (univ.filter fun c : Fin 3 => cvar π k c ∈ M).card := by
  classical
  refine (card_le_card fun x hx => ?_).trans
    (card_image_le (s := univ.filter fun c : Fin 3 => cvar π k c ∈ M) (f := cvar π k))
  obtain ⟨h1, h2⟩ := mem_inter.mp hx
  obtain ⟨c, -, rfl⟩ := mem_image.mp h1
  exact mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩

open Classical in
/-- `M` fails occurrence sparsity at `C`. -/
def CBadM (π : CSample P N) (C : ℕ) (M : Finset (Fin (N * 3))) : Prop :=
  C * M.card < ∑ k ∈ (univ : Finset (Fin (2 * P * N))).filter
      (fun k => 2 ≤ (crv π k ∩ M).card), (crv π k ∩ M).card

open Classical in
/-- **A failing `M` gives a slot set landing in `M`.** -/
theorem exists_slots_of_cbadM {π : CSample P N} {C : ℕ} {M : Finset (Fin (N * 3))}
    (h : CBadM π C M) : ∃ K : Finset (Fin (2 * P * N)),
      ∃ Z ∈ (K ×ˢ (univ : Finset (Fin 3))).powerset,
      C * M.card + 1 ≤ Z.card ∧ 2 * K.card ≤ Z.card ∧ ∀ q ∈ Z, cvar π q.1 q.2 ∈ M := by
  classical
  set K := (univ : Finset (Fin (2 * P * N))).filter (fun k => 2 ≤ (crv π k ∩ M).card)
  set Z := (K ×ˢ (univ : Finset (Fin 3))).filter fun q => cvar π q.1 q.2 ∈ M
  have hZ : ∑ k ∈ K, (crv π k ∩ M).card ≤ Z.card := by
    rw [card_filter, sum_product]
    refine sum_le_sum fun k _ => ?_
    rw [← card_filter]
    exact card_crv_inter_le π k M
  refine ⟨K, Z, mem_powerset.mpr (filter_subset _ _), ?_, ?_, ?_⟩
  · have h' : C * M.card < ∑ k ∈ K, (crv π k ∩ M).card := h
    omega
  · refine le_trans ?_ hZ
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun k hk => (mem_filter.mp hk).2
  · intro q hq; exact (mem_filter.mp hq).2

open Classical in
/-- **One set `M`, with the quartic split.** -/
theorem ccard_badM_le_poly (hP : 0 < P) (hN : 0 < N) (C : ℕ) (M : Finset (Fin (N * 3))) :
    ((univ.filter fun π : CSample P N => CBadM π C M).card : ℝ) ≤
      ((6 * P * N).factorial : ℝ) *
        (1 + 8 * qrt ((M.card : ℝ) / (N * 3 : ℕ)) ^ 6) ^ (2 * P * N) *
        qrt ((M.card : ℝ) / (N * 3 : ℕ)) ^ (C * M.card + 1) := by
  classical
  set x : ℝ := (M.card : ℝ) / (N * 3 : ℕ) with hx
  have hn : (0 : ℝ) < (N * 3 : ℕ) := by exact_mod_cast (show 0 < N * 3 by omega)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hn]
    exact_mod_cast (by simpa using card_le_univ M)
  set u := qrt x with hu
  have hu0 : 0 ≤ u := qrt_nonneg x
  have hu1 : u ≤ 1 := qrt_le_one hx1
  have hu4 : u ^ 4 = x := qrt_pow_four hx0
  set a := C * M.card + 1
  set F := ((6 * P * N).factorial : ℝ)
  set 𝒵 : Finset (Fin (2 * P * N)) → Finset (Finset (Fin (2 * P * N) × Fin 3)) := fun K =>
    (K ×ˢ (univ : Finset (Fin 3))).powerset.filter fun Z =>
      C * M.card + 1 ≤ Z.card ∧ 2 * K.card ≤ Z.card
  have hsub : (univ.filter fun π : CSample P N => CBadM π C M) ⊆
      (univ : Finset (Finset (Fin (2 * P * N)))).biUnion fun K => (𝒵 K).biUnion fun Z =>
        univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M := by
    intro π hπ
    obtain ⟨K, Z, hZ, h1, h2, h3⟩ := exists_slots_of_cbadM (mem_filter.mp hπ).2
    exact mem_biUnion.mpr ⟨K, mem_univ _, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZ, h1, h2⟩,
      mem_filter.mpr ⟨mem_univ _, h3⟩⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hc' : ((univ.filter fun π : CSample P N => CBadM π C M).card : ℝ) ≤
      ∑ K : Finset (Fin (2 * P * N)), (((𝒵 K).biUnion fun Z =>
        univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M).card : ℝ) := by
    exact_mod_cast hc
  refine hc'.trans ?_
  have hK : ∀ K : Finset (Fin (2 * P * N)), (((𝒵 K).biUnion fun Z =>
      univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M).card : ℝ) ≤
      F * ((8 * u ^ 6) ^ K.card * u ^ a) := by
    intro K
    have h1 := card_biUnion_le (s := 𝒵 K) (t := fun Z =>
      univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M)
    have h1' : (((𝒵 K).biUnion fun Z =>
        univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M).card : ℝ) ≤
        ∑ Z ∈ 𝒵 K, ((univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M).card : ℝ) := by
      exact_mod_cast h1
    refine h1'.trans ?_
    have hterm : ∀ Z ∈ 𝒵 K,
        ((univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M).card : ℝ) ≤
          F * ((u ^ 6) ^ K.card * u ^ a) := by
      intro Z hZ
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hZ
      refine (ccard_slots_into_le hP hN Z M).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change x ^ Z.card ≤ _
      rw [← hu4, ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_card_le_of hu0 hu1 (by omega)
    have hcard : ((𝒵 K).card : ℝ) ≤ 8 ^ K.card := by
      have := card_le_card (filter_subset (fun Z =>
        C * M.card + 1 ≤ Z.card ∧ 2 * K.card ≤ Z.card) (K ×ˢ (univ : Finset (Fin 3))).powerset)
      rw [card_powerset, card_product, card_univ, Fintype.card_fin] at this
      have h8 : (2 : ℕ) ^ (K.card * 3) = 8 ^ K.card := by rw [pow_mul']; norm_num
      rw [h8] at this
      exact_mod_cast this
    calc ∑ Z ∈ 𝒵 K, ((univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M).card : ℝ)
        ≤ ∑ _Z ∈ 𝒵 K, F * ((u ^ 6) ^ K.card * u ^ a) := sum_le_sum hterm
      _ = ((𝒵 K).card : ℝ) * (F * ((u ^ 6) ^ K.card * u ^ a)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 8 ^ K.card * (F * ((u ^ 6) ^ K.card * u ^ a)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = F * ((8 * u ^ 6) ^ K.card * u ^ a) := by rw [mul_pow]; ring
  calc ∑ K : Finset (Fin (2 * P * N)), (((𝒵 K).biUnion fun Z =>
        univ.filter fun π : CSample P N => ∀ q ∈ Z, cvar π q.1 q.2 ∈ M).card : ℝ)
      ≤ ∑ K : Finset (Fin (2 * P * N)), F * ((8 * u ^ 6) ^ K.card * u ^ a) := sum_le_sum fun K _ =>
          hK K
    _ = F * (∑ K : Finset (Fin (2 * P * N)), (8 * u ^ 6) ^ K.card) * u ^ a := by
        rw [← mul_sum, ← sum_mul]; ring
    _ = F * (1 + 8 * u ^ 6) ^ (2 * P * N) * u ^ a := by
        have := sum_pow_mul_eq_add_pow (8 * u ^ 6) (1 : ℝ) (univ : Finset (Fin (2 * P * N)))
        simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at this
        rw [this, add_comm]

open Classical in
/-- The tuples failing at some `M` of size `t`. -/
noncomputable def cbadT (P N C t : ℕ) : Finset (CSample P N) :=
  univ.filter fun π => ∃ M : Finset (Fin (N * 3)), M.card = t ∧ CBadM π C M

open Classical in
/-- **All sets of size `t`, absolute radius**: at most a `(3 t / n)^t` fraction, for
`4C ≥ P ≥ 40` and `2^16 t ≤ n`. -/
theorem ccard_badT_le_const (hN : 0 < N) (hP : 40 ≤ P) {C : ℕ} (hC : P ≤ 4 * C) {t : ℕ}
    (ht : 1 ≤ t) (htn : (t : ℝ) * 65536 ≤ (N * 3 : ℕ)) :
    ((cbadT P N C t).card : ℝ) ≤ ((6 * P * N).factorial : ℝ) *
      (3 * ((t : ℝ) / (N * 3 : ℕ))) ^ t := by
  classical
  set n := N * 3 with hndef
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast (show 0 < n by omega)
  set x : ℝ := (t : ℝ) / n with hx
  have hx0 : 0 < x := by positivity
  have hxs : x ≤ 1 / 65536 := by rw [hx, div_le_iff₀ hn]; linarith
  have hx1 : x ≤ 1 := hxs.trans (by norm_num)
  set u := qrt x
  have hu0 : 0 ≤ u := qrt_nonneg x
  have hu1 : u ≤ 1 := qrt_le_one hx1
  have hu4 : u ^ 4 = x := qrt_pow_four hx0.le
  have hu16 : u ≤ 1 / 16 := by
    by_contra h
    push Not at h
    have : (1 / 16 : ℝ) ^ 4 < u ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hu4] at this
    norm_num at this
    linarith
  have hC8 : 8 ≤ C := by omega
  set F := ((6 * P * N).factorial : ℝ)
  have hF : 0 ≤ F := by positivity
  -- the key factor
  have hkey : Real.exp (16 / 3 * P * t * u ^ 2) * u ^ ((C - 8) * t) ≤ 1 := by
    have hu2 : u ^ 2 ≤ 1 / 256 := by
      calc u ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hu0 hu16 2
        _ = 1 / 256 := by norm_num
    have hPC : (P : ℝ) / 48 ≤ ((C - 8 : ℕ) : ℝ) := by
      have : 48 * (C - 8) ≥ P := by omega
      have h' : ((48 * (C - 8) : ℕ) : ℝ) ≥ P := by exact_mod_cast this
      rw [Nat.cast_mul] at h'
      push_cast at h'
      linarith
    have hexp : Real.exp (16 / 3 * P * t * u ^ 2) ≤ Real.exp 1 ^ ((C - 8) * t) := by
      rw [← Real.exp_nat_mul, mul_one]
      apply Real.exp_le_exp.mpr
      push_cast
      have ht0 : (0 : ℝ) ≤ t := by positivity
      have hP0 : (0 : ℝ) ≤ P := by positivity
      rw [Nat.cast_sub hC8] at hPC ⊢
      have : 16 / 3 * (P : ℝ) * u ^ 2 ≤ P / 48 := by nlinarith
      nlinarith
    have hu' : u ^ ((C - 8) * t) ≤ (1 / 16) ^ ((C - 8) * t) := pow_le_pow_left₀ hu0 hu16 _
    have he : Real.exp 1 ≤ 16 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp (16 / 3 * P * t * u ^ 2) * u ^ ((C - 8) * t)
        ≤ Real.exp 1 ^ ((C - 8) * t) * (1 / 16) ^ ((C - 8) * t) :=
          mul_le_mul hexp hu' (by positivity) (by positivity)
      _ = (Real.exp 1 * (1 / 16)) ^ ((C - 8) * t) := by rw [mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hsub : cbadT P N C t ⊆ ((univ : Finset (Fin n)).powersetCard t).biUnion fun M =>
      univ.filter fun π : CSample P N => CBadM π C M := by
    intro π hπ
    obtain ⟨M, hM, hb⟩ := (mem_filter.mp hπ).2
    exact mem_biUnion.mpr ⟨M, mem_powersetCard.mpr ⟨subset_univ _, hM⟩,
      mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hc' : ((cbadT P N C t).card : ℝ) ≤ ∑ M ∈ (univ : Finset (Fin n)).powersetCard t,
      ((univ.filter fun π : CSample P N => CBadM π C M).card : ℝ) := by exact_mod_cast hc
  have hterm : ∀ M ∈ (univ : Finset (Fin n)).powersetCard t,
      ((univ.filter fun π : CSample P N => CBadM π C M).card : ℝ) ≤ F * x ^ (2 * t) := by
    intro M hM
    have hMc := (mem_powersetCard.mp hM).2
    have h := ccard_badM_le_poly (P := P) (by omega) hN C M
    rw [hMc] at h
    refine h.trans ?_
    have h1 := one_add_pow_le_exp (P := P) t hN
    have h2 : u ^ (C * t + 1) ≤ x ^ (2 * t) * u ^ ((C - 8) * t) := by
      rw [← hu4, ← pow_mul, ← pow_add]
      exact pow_card_le_of hu0 hu1 (by
        have : C * t = (C - 8) * t + 8 * t := by rw [← add_mul, Nat.sub_add_cancel hC8]
        omega)
    calc F * (1 + 8 * u ^ 6) ^ (2 * P * N) * u ^ (C * t + 1)
        ≤ F * Real.exp (16 / 3 * P * t * u ^ 2) * (x ^ (2 * t) * u ^ ((C - 8) * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hF) h2 (by positivity) (by positivity)
      _ = F * x ^ (2 * t) * (Real.exp (16 / 3 * P * t * u ^ 2) * u ^ ((C - 8) * t)) := by ring
      _ ≤ F * x ^ (2 * t) * 1 := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = F * x ^ (2 * t) := mul_one _
  calc ((cbadT P N C t).card : ℝ)
      ≤ ∑ M ∈ (univ : Finset (Fin n)).powersetCard t, F * x ^ (2 * t) :=
        hc'.trans (sum_le_sum hterm)
    _ = (n.choose t : ℝ) * (F * x ^ (2 * t)) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (3 * n / t) ^ t * (F * x ^ (2 * t)) :=
        mul_le_mul_of_nonneg_right (choose_le_three_div_pow' n t ht) (by positivity)
    _ = F * (3 * x) ^ t := by
        have e : (3 * (n : ℝ) / t) = 3 / x := by rw [hx]; field_simp
        rw [e, div_pow, mul_pow, pow_mul]
        have hxt : (0 : ℝ) < x ^ t := by positivity
        field_simp
        ring

open Classical in
theorem cOccSparse_of_not_mem {π : CSample P N} {C T : ℕ}
    (h : ∀ t ∈ Icc 1 T, π ∉ cbadT P N C t) : COccSparse π C T := by
  classical
  intro M hM
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos M.card with h0 | h0
  · rw [card_eq_zero.mp h0] at hlt; simp at hlt
  · exact h M.card (mem_Icc.mpr ⟨h0, hM⟩)
      (mem_filter.mpr ⟨mem_univ _, M, rfl, hlt⟩)

open Classical in
/-- **All sizes up to `n / 2^16`, at `C ≥ P/4`.** -/
theorem card_not_cOccSparse_le_const (hN : 0 < N) (hP : 40 ≤ P) {C : ℕ} (hC : P ≤ 4 * C) (J : ℕ) :
    ((univ.filter fun π : CSample P N => ¬ COccSparse π C
      ((N * 3) / occurrenceConstant)).card : ℝ) ≤
      ((J : ℝ) ^ 2 * 3 / (N * 3 : ℕ) + 2 * (1 / 2) ^ J) *
        ((6 * P * N).factorial : ℝ) := by
  classical
  set n := N * 3 with hndef
  set T := n / occurrenceConstant
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast (show 0 < n by omega)
  set F := ((6 * P * N).factorial : ℝ)
  have hF : 0 ≤ F := by positivity
  have hTn : ∀ t ∈ Icc 1 T, (t : ℝ) * 65536 ≤ n := by
    intro t ht
    have htT := (mem_Icc.mp ht).2
    have h1 : t * occurrenceConstant ≤ n :=
        le_trans (Nat.mul_le_mul_right _ htT) (Nat.div_mul_le_self _ _)
    unfold occurrenceConstant at h1
    exact_mod_cast h1
  have hx4 : ∀ t ∈ Icc 1 T, 3 * ((t : ℝ) / n) ≤ 1 / 2 := by
    intro t ht
    have := hTn t ht
    rw [← mul_div_assoc, div_le_iff₀ hn]
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hTle : T ≤ n := Nat.div_le_self _ _
  have hsub : (univ.filter fun π : CSample P N => ¬ COccSparse π C T) ⊆
      (Icc 1 T).biUnion fun t => cbadT P N C t := by
    intro π hπ
    by_contra h
    refine (mem_filter.mp hπ).2 (cOccSparse_of_not_mem fun t ht hb => h ?_)
    exact mem_biUnion.mpr ⟨t, ht, hb⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hc' : ((univ.filter fun π : CSample P N => ¬ COccSparse π C T).card : ℝ) ≤
      ∑ t ∈ Icc 1 T, ((cbadT P N C t).card : ℝ) := by exact_mod_cast hc
  have hterm : ∀ t ∈ Icc 1 T, ((cbadT P N C t).card : ℝ) ≤ F * (3 * ((t : ℝ) / n)) ^ t := by
    intro t ht
    exact ccard_badT_le_const hN hP hC (mem_Icc.mp ht).1 (hTn t ht)
  have hlarge : ∀ t ∈ Icc 1 T, (3 * ((t : ℝ) / n)) ^ t ≤ (1 / 2) ^ t := fun t ht =>
    pow_le_pow_left₀ (by positivity) (hx4 t ht) _
  have hsmall : ∀ t ∈ Icc 1 T, t ≤ J → (3 * ((t : ℝ) / n)) ^ t ≤ 3 * J / n := by
    intro t ht htJ
    have h0 : 0 ≤ 3 * ((t : ℝ) / n) := by positivity
    have h1 : 3 * ((t : ℝ) / n) ≤ 1 := (hx4 t ht).trans (by norm_num)
    have htJ' : (t : ℝ) ≤ J := by exact_mod_cast htJ
    calc (3 * ((t : ℝ) / n)) ^ t ≤ (3 * ((t : ℝ) / n)) ^ 1 :=
          pow_le_pow_of_le_one h0 h1 (mem_Icc.mp ht).1
      _ = 3 * t / n := by rw [pow_one, mul_div_assoc]
      _ ≤ 3 * J / n := by gcongr
  have hsum : ∑ t ∈ Icc 1 T, (3 * ((t : ℝ) / n)) ^ t ≤
      (J : ℝ) ^ 2 * 3 / n + 2 * (1 / 2) ^ J := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 T) (fun t => t ≤ J)]
    have hA : ∑ t ∈ (Icc 1 T).filter (fun t => t ≤ J), (3 * ((t : ℝ) / n)) ^ t ≤
        (J : ℝ) ^ 2 * 3 / n := by
      calc ∑ t ∈ (Icc 1 T).filter (fun t => t ≤ J), (3 * ((t : ℝ) / n)) ^ t
          ≤ ∑ _t ∈ (Icc 1 T).filter (fun t => t ≤ J), 3 * (J : ℝ) / n :=
            sum_le_sum fun t ht => hsmall t (mem_filter.mp ht).1 (mem_filter.mp ht).2
        _ = (((Icc 1 T).filter (fun t => t ≤ J)).card : ℝ) * (3 * J / n) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (J : ℝ) * (3 * J / n) := by
            gcongr
            have : ((Icc 1 T).filter (fun t => t ≤ J)) ⊆ Icc 1 J := by
              intro t ht
              obtain ⟨h1, h2⟩ := mem_filter.mp ht
              exact mem_Icc.mpr ⟨(mem_Icc.mp h1).1, h2⟩
            have := card_le_card this
            rw [Nat.card_Icc] at this
            exact_mod_cast (by omega : ((Icc 1 T).filter (fun t => t ≤ J)).card ≤ J)
        _ = (J : ℝ) ^ 2 * 3 / n := by ring
    have hB : ∑ t ∈ (Icc 1 T).filter (fun t => ¬ t ≤ J), (3 * ((t : ℝ) / n)) ^ t ≤
        2 * (1 / 2) ^ J := by
      calc ∑ t ∈ (Icc 1 T).filter (fun t => ¬ t ≤ J), (3 * ((t : ℝ) / n)) ^ t
          ≤ ∑ t ∈ (Icc 1 T).filter (fun t => ¬ t ≤ J), ((1 : ℝ) / 2) ^ t :=
            sum_le_sum fun t ht => hlarge t (mem_filter.mp ht).1
        _ ≤ ∑ t ∈ Icc (J + 1) T, ((1 : ℝ) / 2) ^ t := by
            refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => by positivity)
            obtain ⟨h1, h2⟩ := mem_filter.mp ht
            exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp h1).2⟩
        _ ≤ 2 * (1 / 2) ^ (J + 1) := geom_tail_half _ _
        _ ≤ 2 * (1 / 2) ^ J := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
    linarith
  calc ((univ.filter fun π : CSample P N => ¬ COccSparse π C T).card : ℝ)
      ≤ ∑ t ∈ Icc 1 T, F * (3 * ((t : ℝ) / n)) ^ t := hc'.trans (sum_le_sum hterm)
    _ = F * ∑ t ∈ Icc 1 T, (3 * ((t : ℝ) / n)) ^ t := by rw [mul_sum]
    _ ≤ F * ((J : ℝ) ^ 2 * 3 / n + 2 * (1 / 2) ^ J) := mul_le_mul_of_nonneg_left hsum hF
    _ = _ := by ring

end Regular

end Redundancy
