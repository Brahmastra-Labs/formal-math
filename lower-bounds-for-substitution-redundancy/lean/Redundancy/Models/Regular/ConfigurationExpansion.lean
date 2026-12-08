import Redundancy.Models.Regular.ConfigurationCount
import Redundancy.Models.Regular.LargeExpansion

/-!
# The configuration model: expansion

`(2 − 1/d)` expansion of the clause sets with high probability, for every `d`, and its deterministic
consequences. Used for Theorem 2 and Proposition 11(b).
-/

/-! ## Expansion in the configuration model and the fields it gives

* `CExpD ω R d`: every `1 ≤ j ≤ R` clauses read at least `(2 − 1/d) j` variables.
  `regular_expansion_whp`: for every `d ≥ 1` it holds up to `R = 3N / (108P)^d` with probability `→
  1`.
* From `CExpD` at one sample: `cfgF_expD` (the field `expD`), `cfgF_sparse` (`2j ≤ |V|` for
  `j < d`), `cfgF_exp53` (`d = 3`), `cnoExcess_of_expD` (`d ≥ 9`, `R ≥ 8`).
* Without excess: at most one deleted clause reads each variable
  (`cdeleted_reader_unique`), and every literal is forbidden by at least `P − 2` kept clauses
  (`cfgF_bal2`). -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### Expansion with high probability -/

/-- **`(2 − 1/d)` expansion of the supports** at every `1 ≤ j ≤ R`. -/
def CExpD (π : CSample P N) (R d : ℕ) : Prop :=
  ∀ K : Finset (Fin (2 * P * N)), 1 ≤ K.card → K.card ≤ R →
    (2 * d - 1) * K.card ≤ d * (K.biUnion (crv π)).card

/-- The samples failing `(2 − 1/d)` expansion. -/
noncomputable def cexpBadD (P N R d : ℕ) : Finset (CSample P N) :=
  (Finset.Icc 1 R).biUnion fun j => cdenseBad P N j (expWd d j)

theorem cexpD_of_not_mem {π : CSample P N} {R d : ℕ} (hd : 1 ≤ d) (h : π ∉ cexpBadD P N R d) :
    CExpD π R d := by
  classical
  intro K h1 hR
  by_contra hlt
  push Not at hlt
  refine h (Finset.mem_biUnion.mpr ⟨K.card, Finset.mem_Icc.mpr ⟨h1, hR⟩, ?_⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, rfl, ?_⟩
  unfold expWd
  rw [Nat.le_div_iff_mul_le hd, mul_comm]
  omega

/-- **`(2 − 1/d)` expansion up to `R`, except on a small fraction.** -/
theorem ccard_expBadD_le (hN : 0 < N) (hP : 1 ≤ P) {d R : ℕ} (hd : 1 ≤ d)
    (hR : (108 * P) ^ d * R ≤ N * 3) (J : ℕ) :
    ((cexpBadD P N R d).card : ℝ) ≤
      ((J : ℝ) ^ 2 * (54 * P) ^ J / ((N * 3 : ℕ) : ℝ) + 2 * (1 / 2) ^ J) *
        ((6 * P * N).factorial : ℝ) := by
  set n := N * 3 with hndef
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast (show 0 < n by omega)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ 54 * P := by linarith
  have h1 := Finset.card_biUnion_le (s := Finset.Icc 1 R) (t := fun j =>
      cdenseBad P N j (expWd d j))
  have h2 : 2 ≤ (108 * P) ^ d :=
    le_trans (by norm_num : 2 ≤ 108 ^ 1) (le_trans (Nat.pow_le_pow_left (by omega) 1)
      (Nat.pow_le_pow_right (by omega) hd))
  have hR' : 2 * R ≤ n := le_trans (Nat.mul_le_mul_right R h2) hR
  have hgen : ∀ j ∈ Finset.Icc 1 R, ((cdenseBad P N j (expWd d j)).card : ℝ) ≤
      (54 * P) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j) * ((6 * P * N).factorial : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjR⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hwe, -, -⟩ := expWd_facts hd hj1
    exact ccard_denseBad_le hP hN hj1 hwe (by omega)
  have hjn : ∀ j ∈ Finset.Icc 1 R, (j : ℝ) / n ≤ (1 / (108 * P)) ^ d := by
    intro j hj
    obtain ⟨-, hjR⟩ := Finset.mem_Icc.mp hj
    rw [div_le_iff₀ hn]
    have : (((108 * P) ^ d * j : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast (by
      calc (108 * P) ^ d * j ≤ (108 * P) ^ d * R := Nat.mul_le_mul_left _ hjR
        _ ≤ n := hR)
    push_cast at this
    have h108 : (0 : ℝ) < (108 * P) ^ d := by positivity
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ h108]
    linarith
  have hj1n : ∀ j ∈ Finset.Icc 1 R, (j : ℝ) / n ≤ 1 := by
    intro j hj
    have := hjn j hj
    have h1 : (1 / (108 * (P : ℝ))) ^ d ≤ 1 := pow_le_one₀ (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
    linarith
  have hlarge : ∀ j ∈ Finset.Icc 1 R, (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j) ≤
      (1 / 2) ^ j := by
    intro j hj
    obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
    obtain ⟨-, -, hde⟩ := expWd_facts hd hj1
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
    have hX : (0 : ℝ) < 1 / (108 * P) := by positivity
    have hX1 : 1 / (108 * (P : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j)
        ≤ (54 * P) ^ j * ((1 / (108 * P)) ^ d) ^ (2 * j - expWd d j) := by
          gcongr; exact hjn j hj
      _ = (54 * P) ^ j * (1 / (108 * P)) ^ (d * (2 * j - expWd d j)) := by rw [← pow_mul]
      _ ≤ (54 * P) ^ j * (1 / (108 * P)) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hX.le hX1 (by omega)) (by positivity)
      _ = (1 / 2) ^ j := by
          rw [← mul_pow]; congr 1; field_simp; ring
  have hsmall : ∀ j ∈ Finset.Icc 1 R, j ≤ J →
      (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j) ≤ (54 * P) ^ J * (J / n) := by
    intro j hj hjJ
    obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
    obtain ⟨-, he, -⟩ := expWd_facts hd hj1
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
    have hjJr : (j : ℝ) ≤ J := by exact_mod_cast hjJ
    calc (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j)
        ≤ (54 * P) ^ J * ((j : ℝ) / n) ^ 1 :=
          mul_le_mul (pow_le_pow_right₀ hP1 hjJ) (pow_le_pow_of_le_one hj0 (hj1n j hj) he)
            (by positivity) (by positivity)
      _ ≤ (54 * P) ^ J * (J / n) := by rw [pow_one]; gcongr
  have hsplit : ∑ j ∈ Finset.Icc 1 R, (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j) ≤
      (J : ℝ) ^ 2 * (54 * P) ^ J / (n : ℝ) + 2 * (1 / 2) ^ J := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R) (fun j => j ≤ J)]
    have hA : ∑ j ∈ (Finset.Icc 1 R).filter (fun j => j ≤ J),
        (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j) ≤
        (J : ℝ) ^ 2 * (54 * P) ^ J / (n : ℝ) := by
      calc ∑ j ∈ (Finset.Icc 1 R).filter (fun j => j ≤ J),
            (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j)
          ≤ ∑ _j ∈ (Finset.Icc 1 R).filter (fun j => j ≤ J), (54 * (P : ℝ)) ^ J * (J / n) :=
            Finset.sum_le_sum fun j hj => hsmall j (Finset.mem_filter.mp hj).1
              (Finset.mem_filter.mp hj).2
        _ = (((Finset.Icc 1 R).filter (fun j => j ≤ J)).card : ℝ) *
              ((54 * (P : ℝ)) ^ J * (J / n)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (J : ℝ) * ((54 * (P : ℝ)) ^ J * (J / n)) := by
            gcongr
            have : ((Finset.Icc 1 R).filter (fun j => j ≤ J)) ⊆ Finset.Icc 1 J := by
              intro j hj
              obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj1).1, hj2⟩
            have := Finset.card_le_card this
            rw [Nat.card_Icc] at this
            exact_mod_cast (by omega : ((Finset.Icc 1 R).filter (fun j => j ≤ J)).card ≤ J)
        _ = (J : ℝ) ^ 2 * (54 * P) ^ J / (n : ℝ) := by field_simp
    have hB : ∑ j ∈ (Finset.Icc 1 R).filter (fun j => ¬ j ≤ J),
        (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j) ≤ 2 * (1 / 2) ^ J := by
      calc ∑ j ∈ (Finset.Icc 1 R).filter (fun j => ¬ j ≤ J),
            (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j)
          ≤ ∑ j ∈ (Finset.Icc 1 R).filter (fun j => ¬ j ≤ J), ((1 : ℝ) / 2) ^ j :=
            Finset.sum_le_sum fun j hj => hlarge j (Finset.mem_filter.mp hj).1
        _ ≤ ∑ j ∈ Finset.Icc (J + 1) R, ((1 : ℝ) / 2) ^ j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
              (fun _ _ _ => by positivity)
            obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj1).2⟩
        _ ≤ 2 * (1 / 2) ^ (J + 1) := geom_tail_half _ _
        _ ≤ 2 * (1 / 2) ^ J := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
    linarith
  calc ((cexpBadD P N R d).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 R, ((cdenseBad P N j (expWd d j)).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ j ∈ Finset.Icc 1 R,
          (54 * P) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j) * ((6 * P * N).factorial : ℝ) :=
        Finset.sum_le_sum hgen
    _ = (∑ j ∈ Finset.Icc 1 R, (54 * (P : ℝ)) ^ j * ((j : ℝ) / n) ^ (2 * j - expWd d j)) *
          ((6 * P * N).factorial : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by gcongr

open Classical in
/-- **`(2 − 1/d)` expansion up to `3N / (108P)^d` with high probability, for every `d ≥ 1`.** -/
theorem regular_expansion_whp (hP : 1 ≤ P) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      uniformProbability (fun ω : CSample P N => ¬ CExpD ω (bigR P N d) d) ≤ ε := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 * (1 / 2 : ℝ) ^ J < ε / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  have t1 : Tendsto (fun N : ℕ => (J : ℝ) ^ 2 * (54 * (P : ℝ)) ^ J / ((N * 3 : ℕ) : ℝ)) atTop
      (nhds 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ((J : ℝ) ^ 2 * (54 * (P : ℝ)) ^ J / 3))
    refine this.congr fun N => ?_
    push_cast; field_simp
  filter_upwards [t1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    eventually_ge_atTop 1] with N h1 hN
  refine prob_le_of_card_le _ ?_
  have hsub : ((univ : Finset (CSample P N)).filter fun ω => ¬ CExpD ω (bigR P N d) d) ⊆
      cexpBadD P N (bigR P N d) d := by
    intro ω hω
    by_contra h
    exact (mem_filter.mp hω).2 (cexpD_of_not_mem hd h)
  have hb := ccard_expBadD_le (P := P) (N := N) (by omega) hP hd
    (R := bigR P N d) (by rw [mul_comm]; exact bigR_mul_le P N d) J
  have hF : (0 : ℝ) ≤ ((6 * P * N).factorial : ℝ) := by positivity
  rw [card_csample]
  calc (((univ : Finset (CSample P N)).filter fun ω => ¬ CExpD ω (bigR P N d) d).card : ℝ)
      ≤ ((cexpBadD P N (bigR P N d) d).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := hb
    _ ≤ ε * ((6 * P * N).factorial : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hF

/-! ### Consequences at one sample -/

/-- **The clause form of the expansion** (field `expD`). -/
theorem cfgF_expD {ω : CSample P N} {R d : ℕ} (he : CExpD ω R d) :
    ∀ C ⊆ cfgF ω, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card := by
  intro C hC hR
  obtain ⟨K, -, hKc, hKv⟩ := exists_slots_of_subset hC
  rcases Nat.eq_zero_or_pos C.card with h0 | h0
  · rw [h0]; simp
  have := he K (by omega) (by omega)
  rwa [hKc, hKv] at this

/-- **Local sparsity below `d`** (field `sparse`). -/
theorem cfgF_sparse {ω : CSample P N} {R d J : ℕ} (he : CExpD ω R d) (hJR : J ≤ R)
    (hJd : J < d) :
    ∀ C ⊆ cfgF ω, C.card ≤ J → 2 * C.card ≤ (C.biUnion Pattern.support).card :=
  sparse_of_expD (cfgF_expD he) hJR hJd

/-- **`5/3` expansion** (field `exp53`) from the expansion at `d = 3`. -/
theorem cfgF_exp53 {ω : CSample P N} {R : ℕ} (he : CExpD ω R 3) :
    ∀ E ⊆ cfgF ω, E.Nonempty → E.card ≤ R →
      5 * E.card ≤ 3 * (E.biUnion Pattern.support).card := by
  intro E hE _ hR
  exact cfgF_expD he E hE hR

/-- **No excess** from the expansion at `d ≥ 9`, radius at least `8`. -/
theorem cnoExcess_of_expD {ω : CSample P N} {R d : ℕ} (he : CExpD ω R d) (hR : 8 ≤ R)
    (hd : 9 ≤ d) : CNoExcess ω := by
  intro F h1 h8
  have h := he F h1 (h8.trans hR)
  by_contra hlt
  push Not at hlt
  have h1' : (2 * d - 1) * F.card + F.card = 2 * d * F.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h2 : d * ((F.biUnion (crv ω)).card + 1) ≤ d * (2 * F.card) := Nat.mul_le_mul_left _ hlt
  have h3 : d * (2 * F.card) = 2 * d * F.card := by ring
  have h4 : F.card < d := by omega
  have h5 : d * ((F.biUnion (crv ω)).card + 1) = d * (F.biUnion (crv ω)).card + d := by ring
  omega

/-- **At most one deleted clause reads a variable**, without excess. -/
theorem cdeleted_reader_unique {ω : CSample P N} (hx : CNoExcess ω) {k k' : Fin (2 * P * N)}
    {p : Fin (N * 3)} (hk : k ∈ cdeleted ω) (hk' : k' ∈ cdeleted ω) (hp : p ∈ crv ω k)
    (hp' : p ∈ crv ω k') : k = k' := by
  by_contra hne
  have h1 : k ∈ RandomXor.deleted (crv ω) := hk
  have h2 : k' ∈ RandomXor.deleted (crv ω) := hk'
  obtain ⟨F, hF1, hF8, hFd⟩ := RandomXor.dense_union_of_deleted (V := crv ω) hne h1 h2 hp hp'
  have := hx F hF1 hF8
  omega

/-- **Kept clauses give distinct faces.** -/
theorem cclause_inj_kept {ω : CSample P N} {k k' : Fin (2 * P * N)} (hk : k ∉ cdeleted ω)
    (hk' : k' ∉ cdeleted ω) (h : cclause ω k = cclause ω k') : k = k' := by
  classical
  by_contra hne
  have hs : crv ω k = crv ω k' := by
    rw [← support_cclause (cvar_injective_of_kept hk), h,
      support_cclause (cvar_injective_of_kept hk')]
  have h3 : (crv ω k').card = 3 := by
    rw [crv, card_image_of_injective _ (cvar_injective_of_kept hk'), card_univ, Fintype.card_fin]
  refine not_short_of_disjoint (V := crv ω) (E := {k, k'}) ?_ ⟨insert_nonempty _ _,
    by rw [card_pair hne]; norm_num, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hk
    · rw [mem_singleton.mp hj]; exact hk'
  · rw [card_pair hne, biUnion_insert, singleton_biUnion, hs, union_self, h3]
    norm_num

/-- The literal of a copy is forbidden by the clause holding it, if that clause is kept. -/
theorem mem_cclause_of_copy {ω : CSample P N} (x : Fin (N * 3)) (b : Bool) (i : Fin P)
    (hk : (ω.symm (x, b, i)).1 ∉ cdeleted ω) :
    (x, b) ∈ (cclause ω (ω.symm (x, b, i)).1).fixed := by
  classical
  simp only [cclause, dif_pos (cvar_injective_of_kept hk), mem_image, mem_univ, true_and,
    Prod.mk.injEq]
  refine ⟨(ω.symm (x, b, i)).2, ?_, ?_⟩
  · show (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, i)).2)).1 = x
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  · show (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, i)).2)).2.1 = b
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- **Every literal is forbidden by at least `P − 2` clauses**, without excess: the `P` copies
lie in distinct kept clauses, except those in the one deleted clause reading the variable,
which holds at most two of them. -/
theorem cfgF_bal2 {ω : CSample P N} (hx : CNoExcess ω) (x : Fin (N * 3)) (b : Bool) :
    P ≤ ((cfgF ω).filter fun Q => (x, b) ∈ Q.fixed).card + 2 := by
  classical
  let t : Fin P → Fin (2 * P * N) := fun i => (ω.symm (x, b, i)).1
  have hread : ∀ i, x ∈ crv ω (t i) := fun i => by
    refine mem_image.mpr ⟨(ω.symm (x, b, i)).2, mem_univ _, ?_⟩
    show (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, i)).2)).1 = x
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  set Kd := univ.filter fun i => t i ∈ cdeleted ω with hKd
  set Kk := univ.filter fun i => t i ∉ cdeleted ω with hKk
  have hsplit : Kd.card + Kk.card = P := by
    rw [hKd, hKk, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hd2 : Kd.card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨i₀, hi₀⟩ : Kd.Nonempty := card_pos.mp (by omega)
    have hall : ∀ i ∈ Kd, t i = t i₀ := fun i hi =>
      cdeleted_reader_unique hx (mem_filter.mp hi).2 (mem_filter.mp hi₀).2 (hread i) (hread i₀)
    have hinj : Set.InjOn (fun i => (ω.symm (x, b, i)).2) Kd := by
      intro i hi j hj hc
      have he : ω.symm (x, b, i) = ω.symm (x, b, j) :=
        Prod.ext ((hall i hi).trans (hall j hj).symm) hc
      have := ω.symm.injective he
      simpa using this
    have him : Kd.image (fun i => (ω.symm (x, b, i)).2) = univ := by
      refine eq_univ_of_card _ (le_antisymm (card_le_univ _) ?_)
      rw [card_image_of_injOn hinj, Fintype.card_fin]
      exact h
    have hcrv : crv ω (t i₀) ⊆ {x} := by
      intro y hy
      obtain ⟨c, -, rfl⟩ := mem_image.mp hy
      have hc : c ∈ Kd.image (fun i => (ω.symm (x, b, i)).2) := him ▸ mem_univ c
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      refine mem_singleton.mpr ?_
      show (ω (t i₀, (ω.symm (x, b, i)).2)).1 = x
      rw [← hall i hi]
      show (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, i)).2)).1 = x
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    have h2 := hx {t i₀} (by simp) (by simp)
    rw [singleton_biUnion, card_singleton] at h2
    have := card_le_card hcrv
    rw [card_singleton] at this
    omega
  have htinj : Set.InjOn t Kk := by
    intro i hi j hj hij
    have hkept : t i ∉ cdeleted ω := (mem_filter.mp hi).2
    have hc : (ω.symm (x, b, i)).2 = (ω.symm (x, b, j)).2 := by
      refine cvar_injective_of_kept hkept ?_
      show (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, i)).2)).1 =
        (ω ((ω.symm (x, b, i)).1, (ω.symm (x, b, j)).2)).1
      have hij' : (ω.symm (x, b, i)).1 = (ω.symm (x, b, j)).1 := hij
      rw [Prod.mk.eta, hij', Prod.mk.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have he : ω.symm (x, b, i) = ω.symm (x, b, j) := Prod.ext hij hc
    have := ω.symm.injective he
    simpa using this
  have hKk : Kk.card ≤ ((cfgF ω).filter fun Q => (x, b) ∈ Q.fixed).card := by
    refine card_le_card_of_injOn (fun i => cclause ω (t i)) (fun i hi => ?_) ?_
    · exact mem_filter.mpr ⟨mem_cfgF.mpr ⟨t i, (mem_filter.mp hi).2, rfl⟩,
        mem_cclause_of_copy x b i (mem_filter.mp hi).2⟩
    · intro i hi j hj h
      exact htinj hi hj (cclause_inj_kept (mem_filter.mp hi).2 (mem_filter.mp hj).2 h)
  omega

end Regular

end Redundancy
