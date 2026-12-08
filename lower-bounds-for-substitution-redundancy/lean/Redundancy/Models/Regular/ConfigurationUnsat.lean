import Redundancy.Models.Regular.ConfigurationCount
import Redundancy.Cnf.Sparse.Numerics

/-!
# The configuration model is unsatisfiable

For `P ≥ 8` the formula of the configuration model is unsatisfiable with high probability, by a
first moment over assignments (`regular_unsat_whp`). Used for Theorem 2 and Proposition 11(b).
-/

/-! ## Unsatisfiability of the configuration model

Fix an assignment `v`. Exactly half of the `6PN` literal copies are
falsified by `v` (`cbadSet v`, the copies `(x, v x, i)`: the clause forbids `x = v x`). A
clause is **monochromatic** when its three slots hold falsified copies; a kept monochromatic
clause forbids `v`. So if `v` satisfies the cleaned formula, every monochromatic clause is
deleted.

* `card_equivPre_le`: the bijections with a prescribed pre-image of a set `B` number at most
  `|B|! (m − |B|)!`.
* `card_cpat_fibre_le`: at most `((3PN)!)^2` samples have a given pattern of falsified slots.
* `card_fewMono_le`: at most `(D+1) (2PN+1)^D 8^D 7^{2PN} ((3PN)!)^2` samples have at most `D`
  monochromatic clauses (the patterns avoid the all-true row outside `D` clauses).
* `regular_unsat_whp`: for `P ≥ 8`, `P[cfgF ω satisfiable] → 0`. The base is
  `8 (7/8)^{2P} ≤ 19/20`, as in the layered model. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### Bijections with a prescribed pre-image -/

/-- **Bijections with a prescribed pre-image of `B`**: at most `|B|! (m − |B|)!`. -/
theorem card_equivPre_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset α) (B : Finset β) :
    Fintype.card {e : α ≃ β // ∀ a, a ∈ S ↔ e a ∈ B} ≤
      B.card.factorial * (Fintype.card β - B.card).factorial := by
  classical
  rcases isEmpty_or_nonempty {e : α ≃ β // ∀ a, a ∈ S ↔ e a ∈ B} with h | ⟨⟨e₀, h₀⟩⟩
  · rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  let f : {e : α ≃ β // ∀ a, a ∈ S ↔ e a ∈ B} →
      ({a // a ∈ S} ≃ {b // b ∈ B}) × ({a // a ∉ S} ≃ {b // b ∉ B}) :=
    fun e => (e.1.subtypeEquiv e.2, e.1.subtypeEquiv fun a => not_congr (e.2 a))
  have hf : Function.Injective f := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ h
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ S
    · have := congrArg (fun p => ((p.1 ⟨a, ha⟩ : {b // b ∈ B}) : β)) h
      simpa [f] using this
    · have := congrArg (fun p => ((p.2 ⟨a, ha⟩ : {b // b ∉ B}) : β)) h
      simpa [f] using this
  have h1 := Fintype.card_le_of_injective f hf
  have e1 : {a // a ∈ S} ≃ {b // b ∈ B} := e₀.subtypeEquiv h₀
  have e2 : {a // a ∉ S} ≃ {b // b ∉ B} := e₀.subtypeEquiv fun a => not_congr (h₀ a)
  rw [Fintype.card_prod, Fintype.card_equiv e1, Fintype.card_equiv e2, Fintype.card_congr e1,
    Fintype.card_congr e2, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe] at h1
  exact h1

/-! ### The pattern of falsified slots -/

/-- The literal copies falsified by `v`. -/
def cbadSet (P N : ℕ) (v : Fin (N * 3) → Bool) : Finset (CPoint P N) :=
  univ.filter fun q => q.2.1 = v q.1

theorem card_cbadSet (v : Fin (N * 3) → Bool) : (cbadSet P N v).card = 3 * P * N := by
  classical
  have h : cbadSet P N v =
      (univ : Finset (Fin (N * 3) × Fin P)).image fun p => (p.1, v p.1, p.2) := by
    ext ⟨x, b, i⟩
    simp only [cbadSet, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · intro hb; exact ⟨x, i, rfl, hb.symm, rfl⟩
    · rintro ⟨x', i', rfl, hb, rfl⟩; exact hb.symm
  rw [h, card_image_of_injective _ (fun p q hpq => by
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2.2), card_univ]
  simp [Fintype.card_prod]
  ring

/-- The pattern of falsified slots. -/
def cpat (ω : CSample P N) (v : Fin (N * 3) → Bool) : Fin (2 * P * N) → Fin 3 → Bool :=
  fun t c => decide (ω (t, c) ∈ cbadSet P N v)

/-- A clause all of whose literals are falsified by `v`. -/
def CMono (ω : CSample P N) (v : Fin (N * 3) → Bool) (t : Fin (2 * P * N)) : Prop :=
  cpat ω v t = fun _ => true

open Classical in
/-- **A kept monochromatic clause forbids `v`.** -/
theorem cmono_deleted_of_sat {ω : CSample P N} {v : Fin (N * 3) → Bool}
    (h : ∀ Q ∈ cfgF ω, ¬ Q.Covers v) {t : Fin (2 * P * N)} (ht : CMono ω v t) :
    t ∈ cdeleted ω := by
  by_contra hk
  refine h (cclause ω t) (mem_cfgF.mpr ⟨t, hk, rfl⟩) ?_
  intro xb hxb
  simp only [cclause, dif_pos (cvar_injective_of_kept hk), mem_image, mem_univ, true_and] at hxb
  obtain ⟨c, rfl⟩ := hxb
  have hc := congrFun ht c
  simp only [cpat, cbadSet, decide_eq_true_eq, mem_filter, mem_univ, true_and] at hc
  exact hc.symm

open Classical in
/-- **One pattern**: at most `((3PN)!)^2` samples. -/
theorem card_cpat_fibre_le (v : Fin (N * 3) → Bool) (p : Fin (2 * P * N) → Fin 3 → Bool) :
    ((univ : Finset (CSample P N)).filter fun ω => cpat ω v = p).card ≤
      (3 * P * N).factorial * (3 * P * N).factorial := by
  have h := card_equivPre_le ((univ : Finset (CSlot P N)).filter fun a => p a.1 a.2 = true)
    (cbadSet P N v)
  rw [card_cbadSet, card_cpoint, show 6 * P * N - 3 * P * N = 3 * P * N by
    have : 6 * P * N = 3 * P * N + 3 * P * N := by ring
    omega] at h
  refine le_trans ?_ h
  rw [Fintype.card_subtype]
  refine card_le_card fun ω hω => ?_
  have hp := (mem_filter.mp hω).2
  refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
  have := congrFun (congrFun hp a.1) a.2
  simp only [cpat] at this
  simp only [mem_filter, mem_univ, true_and]
  rw [← this, decide_eq_true_eq]

/-! ### Few monochromatic clauses -/

open Classical in
/-- The patterns with no all-true row outside `T`. -/
noncomputable def cpatSet (P N : ℕ) (T : Finset (Fin (2 * P * N))) :
    Finset (Fin (2 * P * N) → Fin 3 → Bool) :=
  Fintype.piFinset fun t => if t ∈ T then univ else univ.erase fun _ => true

open Classical in
theorem card_cpatSet_le (T : Finset (Fin (2 * P * N))) :
    (cpatSet P N T).card ≤ 8 ^ T.card * 7 ^ (2 * P * N) := by
  unfold cpatSet
  rw [Fintype.card_piFinset]
  have h8 : (univ : Finset (Fin 3 → Bool)).card = 8 := by simp
  have h7 : ((univ : Finset (Fin 3 → Bool)).erase fun _ => true).card = 7 := by
    rw [card_erase_of_mem (mem_univ _), h8]
  calc ∏ t : Fin (2 * P * N),
        (if t ∈ T then (univ : Finset (Fin 3 → Bool)) else univ.erase fun _ => true).card
      ≤ ∏ t : Fin (2 * P * N), ((if t ∈ T then 8 else 1) * 7) := by
        refine prod_le_prod' fun t _ => ?_
        by_cases ht : t ∈ T
        · simp [ht]
        · simp [ht, h7]
    _ = 8 ^ T.card * 7 ^ (2 * P * N) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem,
          univ_inter, prod_const]

open Classical in
/-- **No monochromatic clause outside `T`.** -/
theorem card_monoIn_le (v : Fin (N * 3) → Bool) (T : Finset (Fin (2 * P * N))) :
    ((univ : Finset (CSample P N)).filter fun ω => ∀ t, CMono ω v t → t ∈ T).card ≤
      8 ^ T.card * 7 ^ (2 * P * N) * ((3 * P * N).factorial * (3 * P * N).factorial) := by
  have hsub : ((univ : Finset (CSample P N)).filter fun ω => ∀ t, CMono ω v t → t ∈ T) ⊆
      (cpatSet P N T).biUnion fun p => univ.filter fun ω : CSample P N => cpat ω v = p := by
    intro ω hω
    have h := (mem_filter.mp hω).2
    refine mem_biUnion.mpr ⟨cpat ω v, Fintype.mem_piFinset.mpr fun t => ?_,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    by_cases ht : t ∈ T
    · simp [ht]
    · rw [if_neg ht]
      exact mem_erase.mpr ⟨fun hm => ht (h t hm), mem_univ _⟩
  calc _ ≤ ∑ p ∈ cpatSet P N T, ((univ : Finset (CSample P N)).filter
          fun ω => cpat ω v = p).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ cpatSet P N T, (3 * P * N).factorial * (3 * P * N).factorial :=
        sum_le_sum fun p _ => card_cpat_fibre_le v p
    _ = (cpatSet P N T).card * ((3 * P * N).factorial * (3 * P * N).factorial) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_cpatSet_le T)

theorem card_smallSets_le (m D : ℕ) :
    ((univ : Finset (Finset (Fin m))).filter fun T => T.card ≤ D).card ≤
      (D + 1) * (m + 1) ^ D := by
  classical
  have hsub : ((univ : Finset (Finset (Fin m))).filter fun T => T.card ≤ D) ⊆
      (range (D + 1)).biUnion fun j => (univ : Finset (Fin m)).powersetCard j := by
    intro T hT
    exact mem_biUnion.mpr ⟨T.card, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hT).2),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  calc _ ≤ ∑ j ∈ range (D + 1), ((univ : Finset (Fin m)).powersetCard j).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _j ∈ range (D + 1), (m + 1) ^ D := by
        refine sum_le_sum fun j hj => ?_
        rw [card_powersetCard, card_univ, Fintype.card_fin]
        calc m.choose j ≤ m ^ j := Nat.choose_le_pow m j
          _ ≤ (m + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ m) j
          _ ≤ (m + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos m)
              (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

open Classical in
/-- **At most `D` monochromatic clauses.** -/
theorem card_fewMono_le (v : Fin (N * 3) → Bool) (D : ℕ) :
    ((univ : Finset (CSample P N)).filter fun ω =>
        (univ.filter fun t => CMono ω v t).card ≤ D).card ≤
      (D + 1) * (2 * P * N + 1) ^ D *
        (8 ^ D * 7 ^ (2 * P * N) * ((3 * P * N).factorial * (3 * P * N).factorial)) := by
  have hsub : ((univ : Finset (CSample P N)).filter fun ω =>
        (univ.filter fun t => CMono ω v t).card ≤ D) ⊆
      ((univ : Finset (Finset (Fin (2 * P * N)))).filter fun T => T.card ≤ D).biUnion fun T =>
        (univ : Finset (CSample P N)).filter fun ω => ∀ t, CMono ω v t → t ∈ T := by
    intro ω hω
    refine mem_biUnion.mpr ⟨univ.filter fun t => CMono ω v t,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2⟩,
      mem_filter.mpr ⟨mem_univ _, fun t ht => mem_filter.mpr ⟨mem_univ _, ht⟩⟩⟩
  calc _ ≤ ∑ T ∈ (univ : Finset (Finset (Fin (2 * P * N)))).filter (fun T => T.card ≤ D),
          ((univ : Finset (CSample P N)).filter fun ω => ∀ t, CMono ω v t → t ∈ T).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _T ∈ (univ : Finset (Finset (Fin (2 * P * N)))).filter (fun T => T.card ≤ D),
          8 ^ D * 7 ^ (2 * P * N) * ((3 * P * N).factorial * (3 * P * N).factorial) := by
        refine sum_le_sum fun T hT => (card_monoIn_le v T).trans ?_
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hT).2))
    _ = ((univ : Finset (Finset (Fin (2 * P * N)))).filter fun T => T.card ≤ D).card *
          (8 ^ D * 7 ^ (2 * P * N) * ((3 * P * N).factorial * (3 * P * N).factorial)) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_smallSets_le _ D)

/-! ### The first moment -/

open Classical in
/-- **Satisfiable samples with at most `D` deletions**, in whole numbers. -/
theorem card_csat_few_del_le (D : ℕ) :
    ((univ : Finset (CSample P N)).filter fun ω =>
        (cdeleted ω).card ≤ D ∧ SatF (cfgF ω) ∅).card ≤
      2 ^ (N * 3) * ((D + 1) * (2 * P * N + 1) ^ D *
        (8 ^ D * 7 ^ (2 * P * N) * ((3 * P * N).factorial * (3 * P * N).factorial))) := by
  have hsub : ((univ : Finset (CSample P N)).filter fun ω =>
        (cdeleted ω).card ≤ D ∧ SatF (cfgF ω) ∅) ⊆
      (univ : Finset (Fin (N * 3) → Bool)).biUnion fun v =>
        (univ : Finset (CSample P N)).filter fun ω =>
          (univ.filter fun t => CMono ω v t).card ≤ D := by
    intro ω hω
    obtain ⟨hD, v, -, hv⟩ := (mem_filter.mp hω).2
    refine mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨mem_univ _, le_trans ?_ hD⟩⟩
    exact card_le_card fun t ht => cmono_deleted_of_sat hv (mem_filter.mp ht).2
  calc _ ≤ ∑ v : Fin (N * 3) → Bool, ((univ : Finset (CSample P N)).filter fun ω =>
          (univ.filter fun t => CMono ω v t).card ≤ D).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _v : Fin (N * 3) → Bool, (D + 1) * (2 * P * N + 1) ^ D *
          (8 ^ D * 7 ^ (2 * P * N) * ((3 * P * N).factorial * (3 * P * N).factorial)) :=
        sum_le_sum fun v _ => card_fewMono_le v D
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          smul_eq_mul]

theorem sq_factorial_mul_le (k : ℕ) :
    k.factorial * k.factorial * 4 ^ k ≤ (2 * k + 1) * (2 * k).factorial := by
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_central_binom k
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
  rw [show 2 * k - k = k by omega] at h2
  calc k.factorial * k.factorial * 4 ^ k
      ≤ k.factorial * k.factorial * ((2 * k + 1) * (2 * k).choose k) :=
        Nat.mul_le_mul_left _ h1
    _ = (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by ring
    _ = _ := by rw [h2]

open Classical in
/-- **The satisfiable fraction with few deletions.** -/
theorem card_csat_few_del_real_le (hP : 1 ≤ P) (hN : 1 ≤ N) (D : ℕ) :
    (((univ : Finset (CSample P N)).filter fun ω =>
        (cdeleted ω).card ≤ D ∧ SatF (cfgF ω) ∅).card : ℝ) ≤
      ((D + 1 : ℝ) * 8 ^ D * (7 * P) ^ (D + 1)) *
        ((N : ℝ) ^ (D + 1) * (8 * (7 / 8 : ℝ) ^ (2 * P)) ^ N) *
          ((6 * P * N).factorial : ℝ) := by
  have h := card_csat_few_del_le (P := P) (N := N) D
  have hs := sq_factorial_mul_le (3 * P * N)
  rw [show 2 * (3 * P * N) = 6 * P * N by ring] at hs
  have hr : (((univ : Finset (CSample P N)).filter fun ω =>
        (cdeleted ω).card ≤ D ∧ SatF (cfgF ω) ∅).card : ℝ) ≤
      2 ^ (N * 3) * ((D + 1) * (2 * P * N + 1) ^ D *
        (8 ^ D * 7 ^ (2 * P * N) * (((3 * P * N).factorial : ℝ) * (3 * P * N).factorial))) := by
    exact_mod_cast h
  have hsr : ((3 * P * N).factorial : ℝ) * (3 * P * N).factorial * 4 ^ (3 * P * N) ≤
      (6 * P * N + 1) * ((6 * P * N).factorial : ℝ) := by exact_mod_cast hs
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hPN : (1 : ℝ) ≤ P * N := by nlinarith
  have h4 : (0 : ℝ) < 4 ^ (3 * P * N) := by positivity
  have hff : ((3 * P * N).factorial : ℝ) * (3 * P * N).factorial ≤
      (6 * P * N + 1) * ((6 * P * N).factorial : ℝ) / 4 ^ (3 * P * N) := by
    rw [le_div_iff₀ h4]; exact hsr
  have hb1 : (2 * (P : ℝ) * N + 1) ^ D ≤ (7 * P) ^ D * (N : ℝ) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) D
  have hb2 : (6 * (P : ℝ) * N + 1) ≤ 7 * P * N := by nlinarith
  have e4 : (4 : ℝ) ^ (3 * P * N) = 8 ^ (2 * P * N) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
    congr 1; ring
  have e2 : (2 : ℝ) ^ (N * 3) = 8 ^ N := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]; congr 1; ring
  have e78 : (7 : ℝ) ^ (2 * P * N) / 8 ^ (2 * P * N) = ((7 / 8 : ℝ) ^ (2 * P)) ^ N := by
    rw [← div_pow, ← pow_mul]
  have hF : (0 : ℝ) ≤ ((6 * P * N).factorial : ℝ) := by positivity
  calc (((univ : Finset (CSample P N)).filter fun ω =>
        (cdeleted ω).card ≤ D ∧ SatF (cfgF ω) ∅).card : ℝ)
      ≤ 2 ^ (N * 3) * ((D + 1) * (2 * P * N + 1) ^ D *
        (8 ^ D * 7 ^ (2 * P * N) * (((3 * P * N).factorial : ℝ) * (3 * P * N).factorial))) := hr
    _ ≤ 2 ^ (N * 3) * ((D + 1) * ((7 * P) ^ D * (N : ℝ) ^ D) *
        (8 ^ D * 7 ^ (2 * P * N) *
          (7 * P * N * ((6 * P * N).factorial : ℝ) / 4 ^ (3 * P * N)))) := by
        have hff' : ((3 * P * N).factorial : ℝ) * (3 * P * N).factorial ≤
            7 * P * N * ((6 * P * N).factorial : ℝ) / 4 ^ (3 * P * N) :=
          hff.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hF) h4.le)
        gcongr
    _ = ((D + 1 : ℝ) * 8 ^ D * (7 * P) ^ (D + 1)) *
        ((N : ℝ) ^ (D + 1) * (8 * (7 / 8 : ℝ) ^ (2 * P)) ^ N) *
          ((6 * P * N).factorial : ℝ) := by
        rw [mul_pow 8 ((7 / 8 : ℝ) ^ (2 * P)) N, ← e78, e4, e2, pow_succ, pow_succ]
        field_simp

/-! ### With high probability -/

open Classical in
/-- **The configuration model is unsatisfiable with high probability** (`P ≥ 8`). -/
theorem regular_unsat_whp (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    uniformProbability (fun ω : CSample P N => SatF (cfgF ω) ∅) ≤ ε := by
  classical
  set D : ℕ := ⌈8 * (54 * (P : ℝ)) ^ 4 / ε⌉₊ with hDdef
  have hD : 4 * (54 * (P : ℝ)) ^ 4 / (D + 1) ≤ ε / 2 := by
    have h1 : 8 * (54 * (P : ℝ)) ^ 4 / ε ≤ D := Nat.le_ceil _
    have hD1 : (0 : ℝ) < D + 1 := by positivity
    rw [div_le_iff₀ hD1]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  have hr : |8 * (7 / 8 : ℝ) ^ (2 * P)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (eight_mul_seven_eighths_lt hP) (by norm_num)
  have t3 : Tendsto (fun N : ℕ => ((D + 1 : ℝ) * 8 ^ D * (7 * P) ^ (D + 1)) *
      ((N : ℝ) ^ (D + 1) * (8 * (7 / 8 : ℝ) ^ (2 * P)) ^ N)) atTop (nhds 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (D + 1) hr).const_mul
      ((D + 1 : ℝ) * 8 ^ D * (7 * P) ^ (D + 1))
    rwa [mul_zero] at this
  filter_upwards [t3.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    eventually_ge_atTop 3] with N h3 hN
  refine prob_le_of_card_le _ ?_
  have hsub : ((univ : Finset (CSample P N)).filter fun ω => SatF (cfgF ω) ∅) ⊆
      cdelBad P N D ∪ (univ : Finset (CSample P N)).filter fun ω =>
        (cdeleted ω).card ≤ D ∧ SatF (cfgF ω) ∅ := by
    intro ω hω
    by_cases hd : (cdeleted ω).card ≤ D
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hd, (mem_filter.mp hω).2⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' : (((univ : Finset (CSample P N)).filter fun ω => SatF (cfgF ω) ∅).card : ℝ) ≤
      ((cdelBad P N D).card : ℝ) + (((univ : Finset (CSample P N)).filter fun ω =>
        (cdeleted ω).card ≤ D ∧ SatF (cfgF ω) ∅).card : ℝ) := by exact_mod_cast hc
  have h4 := card_csat_few_del_real_le (P := P) (N := N) (by omega) (by omega) D
  have hdel := ccard_delBad_le (P := P) (N := N) (by omega) (by omega) (by omega) D
  set F := ((6 * P * N).factorial : ℝ)
  have hF0 : 0 < F := by positivity
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  have hdel' : ((cdelBad P N D).card : ℝ) ≤ 4 * (54 * (P : ℝ)) ^ 4 / (D + 1) * F := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD1]; linarith
  have e1 : ((cdelBad P N D).card : ℝ) ≤ ε / 2 * F :=
    hdel'.trans (mul_le_mul_of_nonneg_right hD hF0.le)
  have e2 := mul_le_mul_of_nonneg_right h3.le hF0.le
  rw [card_csample]
  linarith

end Regular

end Redundancy
