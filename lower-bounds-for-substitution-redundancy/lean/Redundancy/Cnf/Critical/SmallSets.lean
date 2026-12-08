import Redundancy.Cnf.Critical.RobustCentres

/-!
# Small sets of centres

Refined tokens for small sets of centres: a centre that is not robust carries two tokens, three if
unblocked and four if private, and the tokens are bounded by the excess of the clauses through the
centres. Used for Theorem 2.
-/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Refined tokens -/

open Classical in
/-- **Refined tokens** of `(x, Q)`: one for another centre, else the non-private other variables
(blocked ones included). -/
noncomputable def tokP (F : Finset (Pattern n)) (E B : Finset (Fin n)) (x : Fin n)
    (Q : Pattern n) : ℕ :=
  if OCen E x Q then 1 else (Q.support.filter fun u => u ≠ x ∧ ¬ Priv F E B x u).card

open Classical in
theorem one_le_tokP {F : Finset (Pattern n)} {E B : Finset (Fin n)} {x : Fin n} {Q : Pattern n}
    (h : OCen E x Q ∨ ∃ u ∈ Q.support, u ≠ x ∧ ¬ Priv F E B x u) : 1 ≤ tokP F E B x Q := by
  unfold tokP
  split_ifs with hQ
  · exact le_rfl
  · rcases h with h | ⟨u, huQ, hux, hup⟩
    · exact absurd h hQ
    · exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huQ, hux, hup⟩⟩

open Classical in
theorem two_le_tokP {F : Finset (Pattern n)} {E B : Finset (Fin n)} {x : Fin n} {Q : Pattern n}
    (h3 : Q.support.card = 3) (hx : x ∈ Q.support) (hQ : ¬ OCen E x Q)
    (hall : ∀ u ∈ Q.support, u ≠ x → ¬ Priv F E B x u) : 2 ≤ tokP F E B x Q := by
  unfold tokP
  rw [if_neg hQ]
  have : Q.support.erase x ⊆ Q.support.filter fun u => u ≠ x ∧ ¬ Priv F E B x u := by
    intro u hu
    obtain ⟨hux, huQ⟩ := mem_erase.mp hu
    exact mem_filter.mpr ⟨huQ, hux, hall u huQ hux⟩
  have h2 := card_le_card this
  rw [card_erase_of_mem hx, h3] at h2
  omega

/-- **Token lower bounds for a non-robust centre**: `2` always, `3` if unblocked, `4` if
private. -/
theorem tokP_lower {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    {E B : Finset (Fin n)} {x : Fin n} (hnr : ¬ Robust F E B x) :
    2 ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q ∧
      (x ∉ B → 3 ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q) ∧
      (Priv F E B x x → 4 ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q) := by
  classical
  have hsub : ∀ b, (F.filter fun Q => (x, b) ∈ Q.fixed) ⊆ clThrough F x := fun b Q hQ =>
    mem_clThrough.mpr ⟨(mem_filter.mp hQ).1, mem_support_of_fixed (mem_filter.mp hQ).2⟩
  have caseA : ∀ b, (∃ Q₀ : Pattern n, ∀ Q ∈ F, Q ≠ Q₀ → (x, b) ∈ Q.fixed →
      OCen E x Q ∨ ∃ u ∈ Q.support, u ≠ x ∧ ¬ Priv F E B x u) →
      4 ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q := by
    rintro b ⟨Q₀, hb⟩
    refine le_trans ?_ (sum_le_sum_of_subset ((erase_subset Q₀ _).trans (hsub b)))
    have := card_nsmul_le_sum ((F.filter fun Q => (x, b) ∈ Q.fixed).erase Q₀)
      (fun Q => tokP F E B x Q) 1 fun Q hQ =>
        one_le_tokP (hb Q (mem_filter.mp (mem_of_mem_erase hQ)).1 (ne_of_mem_erase hQ)
          (mem_filter.mp (mem_of_mem_erase hQ)).2)
    simp only [smul_eq_mul, mul_one] at this
    have h5 := hlit x b
    have he := pred_card_le_card_erase (s := F.filter fun Q => (x, b) ∈ Q.fixed) (a := Q₀)
    omega
  have hng : ∀ s, ¬ GoodFor F E B x s →
      (∃ Q₀ : Pattern n, ∀ Q ∈ F, Q ≠ Q₀ → (x, !s) ∈ Q.fixed →
        OCen E x Q ∨ ∃ u ∈ Q.support, u ≠ x ∧ ¬ Priv F E B x u) ∨
      ∃ Q ∈ F, (x, s) ∈ Q.fixed ∧ ¬ OCen E x Q ∧ ∀ u ∈ Q.support, u ≠ x → ¬ Priv F E B x u := by
    intro s hs
    unfold GoodFor at hs
    by_cases hA : ∃ Q ∈ F, ∃ Q' ∈ F, Q ≠ Q' ∧
        ((x, !s) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u) ∧
        ((x, !s) ∈ Q'.fixed ∧ ∀ u ∈ Q'.support, u ≠ x → Priv F E B x u)
    · right
      have hB : ¬ ∀ Q ∈ F, (x, s) ∈ Q.fixed →
          (∃ u ∈ Q.support, u ≠ x ∧ Priv F E B x u) ∨ ∃ y ∈ E, y ≠ x ∧ y ∈ Q.support :=
        fun h => hs ⟨hA, h⟩
      push Not at hB
      obtain ⟨Q, hQ, hxs, h1, h2⟩ := hB
      exact ⟨Q, hQ, hxs, fun ⟨y, hy, hyx, hyQ⟩ => h2 y hy hyx hyQ, fun u hu hux hp =>
        h1 u hu hux hp⟩
    · left
      by_cases hA1 : ∃ Q ∈ F, (x, !s) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u
      · obtain ⟨Q₀, hQ₀, hx₀, hp₀⟩ := hA1
        refine ⟨Q₀, fun Q hQ hne hxQ => Or.inr ?_⟩
        by_contra hc
        push Not at hc
        exact hA ⟨Q₀, hQ₀, Q, hQ, hne.symm, ⟨hx₀, hp₀⟩, hxQ, fun u hu hux => hc u hu hux⟩
      · refine ⟨Pattern.empty n, fun Q hQ _ hxQ => Or.inr ?_⟩
        by_contra hc
        push Not at hc
        exact hA1 ⟨Q, hQ, hxQ, fun u hu hux => hc u hu hux⟩
  have hone : ∀ Q ∈ clThrough F x, tokP F E B x Q ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q :=
    fun Q hQ => single_le_sum (f := fun Q => tokP F E B x Q) (fun _ _ => Nat.zero_le _) hQ
  have hpair : ∀ Q₁ Q₂ : Pattern n, Q₁ ∈ clThrough F x → Q₂ ∈ clThrough F x → Q₁ ≠ Q₂ →
      tokP F E B x Q₁ + tokP F E B x Q₂ ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q := by
    intro Q₁ Q₂ h1 h2 hne
    have hs : ({Q₁, Q₂} : Finset (Pattern n)) ⊆ clThrough F x := by
      intro Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · exact h1
      · rw [mem_singleton.mp hQ]; exact h2
    have := sum_le_sum_of_subset (f := fun Q => tokP F E B x Q) hs
    rwa [sum_pair hne] at this
  have hmem : ∀ {Q : Pattern n} {b : Bool}, Q ∈ F → (x, b) ∈ Q.fixed → Q ∈ clThrough F x :=
    fun hQ hb => mem_clThrough.mpr ⟨hQ, mem_support_of_fixed hb⟩
  -- (a) two tokens
  have ha : 2 ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q := by
    obtain ⟨s, hs⟩ : ∃ s, ¬ GoodFor F E B x s := by
      by_contra h
      push Not at h
      exact hnr (Or.inr h)
    rcases hng s hs with hA | ⟨Q, hQ, hxQ, hcQ, haQ⟩
    · exact le_trans (by omega) (caseA _ hA)
    · exact (two_le_tokP (h3 Q hQ) (mem_support_of_fixed hxQ) hcQ haQ).trans (hone Q (hmem hQ hxQ))
  -- (c) a private centre: four tokens
  have hc : Priv F E B x x → 4 ≤ ∑ Q ∈ clThrough F x, tokP F E B x Q := by
    intro hpx
    have hnr' : ∀ s, ¬ GoodFor F E B x s := fun s hs => hnr (Or.inl ⟨hpx, s, hs⟩)
    rcases hng false (hnr' false) with hA | ⟨Q0, hQ0, hx0, hc0, ha0⟩
    · exact caseA _ hA
    rcases hng true (hnr' true) with hA | ⟨Q1, hQ1, hx1, hc1, ha1⟩
    · exact caseA _ hA
    have hne : Q0 ≠ Q1 := by
      rintro rfl
      exact not_both_fixed hx1 hx0
    have t0 := two_le_tokP (h3 Q0 hQ0) (mem_support_of_fixed hx0) hc0 ha0
    have t1 := two_le_tokP (h3 Q1 hQ1) (mem_support_of_fixed hx1) hc1 ha1
    have := hpair Q0 Q1 (hmem hQ0 hx0) (hmem hQ1 hx1) hne
    omega
  refine ⟨ha, fun hxB => ?_, hc⟩
  -- (b) an unblocked centre: three tokens
  by_cases hpx : Priv F E B x x
  · exact le_trans (by omega) (hc hpx)
  have hsh : ∃ y ∈ E, y ≠ x ∧ x ∈ nbhd F y := by
    unfold Priv at hpx
    push Not at hpx
    exact hpx hxB
  obtain ⟨y, hy, hyx, hxy⟩ := hsh
  obtain ⟨S, hS, hyS, hxS⟩ : ∃ S ∈ F, y ∈ S.support ∧ x ∈ S.support := by
    rcases mem_nbhd_iff.mp hxy with h | h
    · exact absurd h.symm hyx
    · exact h
  have hSc : OCen E x S := ⟨y, hy, hyx, hyS⟩
  obtain ⟨s, hs⟩ : ∃ s, ¬ GoodFor F E B x s := by
    by_contra h
    push Not at h
    exact hnr (Or.inr h)
  rcases hng s hs with hA | ⟨Q, hQ, hxQ, hcQ, haQ⟩
  · exact le_trans (by omega) (caseA _ hA)
  have hne : Q ≠ S := by
    rintro rfl
    exact hcQ hSc
  have tQ := two_le_tokP (h3 Q hQ) (mem_support_of_fixed hxQ) hcQ haQ
  have tS := one_le_tokP (F := F) (B := B) (Or.inl hSc)
  have := hpair Q S (hmem hQ hxQ) (mem_clThrough.mpr ⟨hS, hxS⟩) hne
  omega

/-! ### The refined cycle count -/

theorem mem_cenN_of_degIn {F : Finset (Pattern n)} {E : Finset (Fin n)} {u : Fin n}
    (h : 1 ≤ degIn (cenCl F E) u) : u ∈ cenN F E := by
  classical
  unfold degIn at h
  obtain ⟨Q, hQ⟩ := card_pos.mp h
  obtain ⟨hQC, huQ⟩ := mem_filter.mp hQ
  obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQC
  exact nbhd_subset_cenN F hx (support_subset_nbhd hQF hxQ huQ)

open Classical in
/-- **The refined per-clause bound.** -/
theorem tokP_clause_le {F : Finset (Pattern n)} {E B : Finset (Fin n)} {Q : Pattern n}
    (hQ : Q ∈ cenCl F E) :
    (∑ x ∈ Q.support.filter (· ∈ E), tokP F E B x Q) + 2 ≤
      2 * (Q.support.filter (· ∈ E)).card +
        (Q.support.filter fun u => u ∉ E ∧ 2 ≤ degIn (cenCl F E) u).card +
        (Q.support.filter fun u => u ∈ B ∧ u ∉ E ∧ degIn (cenCl F E) u ≤ 1).card := by
  obtain ⟨hQF, x0, hx0E, hx0Q⟩ := mem_cenCl.mp hQ
  have hpos : 1 ≤ (Q.support.filter (· ∈ E)).card :=
    card_pos.mpr ⟨x0, mem_filter.mpr ⟨hx0Q, hx0E⟩⟩
  rcases (show (Q.support.filter (· ∈ E)).card = 1 ∨ 2 ≤ (Q.support.filter (· ∈ E)).card by
    omega) with h1 | h2
  · obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hxm : x ∈ Q.support.filter (· ∈ E) := by rw [hx]; exact mem_singleton_self x
    obtain ⟨hxQ, hxE⟩ := mem_filter.mp hxm
    have hnoc : ¬ OCen E x Q := by
      rintro ⟨y, hy, hyx, hyQ⟩
      have : y ∈ Q.support.filter (· ∈ E) := mem_filter.mpr ⟨hyQ, hy⟩
      rw [hx] at this
      exact hyx (mem_singleton.mp this)
    rw [h1, hx, sum_singleton]
    unfold tokP
    rw [if_neg hnoc]
    have : (Q.support.filter fun u => u ≠ x ∧ ¬ Priv F E B x u) ⊆
        (Q.support.filter fun u => u ∉ E ∧ 2 ≤ degIn (cenCl F E) u) ∪
          (Q.support.filter fun u => u ∈ B ∧ u ∉ E ∧ degIn (cenCl F E) u ≤ 1) := by
      intro u hu
      obtain ⟨huQ, hux, hup⟩ := mem_filter.mp hu
      have huE : u ∉ E := fun huE => hnoc ⟨u, huE, hux, huQ⟩
      by_cases h2 : 2 ≤ degIn (cenCl F E) u
      · exact mem_union_left _ (mem_filter.mpr ⟨huQ, huE, h2⟩)
      by_cases huB : u ∈ B
      · exact mem_union_right _ (mem_filter.mpr ⟨huQ, huB, huE, by omega⟩)
      exfalso
      refine h2 ?_
      unfold Priv at hup
      push Not at hup
      obtain ⟨y, hy, hyx, huy⟩ := hup huB
      rcases mem_nbhd_iff.mp huy with rfl | ⟨R, hR, hyR, huR⟩
      · exact absurd hy huE
      have hRQ : R ≠ Q := by
        rintro rfl
        exact hnoc ⟨y, hy, hyx, hyR⟩
      unfold degIn
      have hsub : ({Q, R} : Finset (Pattern n)) ⊆
          (cenCl F E).filter fun Q' => u ∈ Q'.support := by
        intro Q' hQ'
        rcases mem_insert.mp hQ' with rfl | hQ'
        · exact mem_filter.mpr ⟨hQ, huQ⟩
        · rw [mem_singleton.mp hQ']
          exact mem_filter.mpr ⟨mem_cenCl.mpr ⟨hR, y, hy, hyR⟩, huR⟩
      have := card_le_card hsub
      rw [card_pair hRQ.symm] at this
      convert this
    have := (card_le_card this).trans (card_union_le _ _)
    omega
  · have hall : ∀ x ∈ Q.support.filter (· ∈ E), tokP F E B x Q = 1 := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < (Q.support.filter (· ∈ E)).card) x
      obtain ⟨hyQ, hyE⟩ := mem_filter.mp hy
      unfold tokP
      rw [if_pos ⟨y, hyE, hyx, hyQ⟩]
    rw [sum_congr rfl hall, sum_const, smul_eq_mul, mul_one]
    omega

open Classical in
/-- **The refined cycle count**: tokens against the excess of the clauses through the centres,
up to the blocked non-centre variables near `E`. -/
theorem tokP_le_excess (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (E B : Finset (Fin n)) :
    (∑ x ∈ E, ∑ Q ∈ clThrough F x, tokP F E B x Q) +
        2 * ((cenCl F E).biUnion Pattern.support).card ≤
      4 * (cenCl F E).card + 2 * E.card + ((B \ E) ∩ cenN F E).card := by
  rw [sum_centres_swap]
  have hper := sum_le_sum fun Q (hQ : Q ∈ cenCl F E) => tokP_clause_le (B := B) hQ
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum]
    at hper
  rw [sum_card_filter_support, sum_card_filter_support, sum_card_filter_support] at hper
  -- the blocked term
  have hXb : (∑ u, if u ∈ B ∧ u ∉ E ∧ degIn (cenCl F E) u ≤ 1 then degIn (cenCl F E) u else 0) ≤
      ((B \ E) ∩ cenN F E).card := by
    rw [card_eq_sum_ones, ← sum_filter_add_sum_filter_not univ (· ∈ (B \ E) ∩ cenN F E),
      filter_mem_eq_inter, univ_inter]
    have h0 : ∑ u ∈ univ.filter (fun u => ¬ u ∈ (B \ E) ∩ cenN F E),
        (if u ∈ B ∧ u ∉ E ∧ degIn (cenCl F E) u ≤ 1 then degIn (cenCl F E) u else 0) = 0 := by
      refine sum_eq_zero fun u hu => ?_
      have hu' := (mem_filter.mp hu).2
      split_ifs with hp
      · by_contra hne
        exact hu' (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hp.1, hp.2.1⟩,
          mem_cenN_of_degIn (by omega)⟩)
      · rfl
    rw [h0, add_zero]
    refine sum_le_sum fun u _ => ?_
    split_ifs with hp
    · exact hp.2.2
    · exact Nat.zero_le _
  -- incidences
  have h3C : ∑ Q ∈ cenCl F E, (Q.support.filter fun _ => True).card = 3 * (cenCl F E).card := by
    rw [sum_congr rfl fun Q hQ => by
      rw [filter_true_of_mem fun _ _ => trivial, h3 Q (mem_cenCl.mp hQ).1], sum_const,
      smul_eq_mul, mul_comm]
  rw [sum_card_filter_support] at h3C
  simp only [if_true] at h3C
  have hV : ((cenCl F E).biUnion Pattern.support).card =
      (univ.filter fun u => 1 ≤ degIn (cenCl F E) u).card := by
    congr 1
    ext u
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    unfold degIn
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
    exact ⟨fun ⟨Q, hQ, hu⟩ => ⟨Q, mem_filter.mpr ⟨hQ, hu⟩⟩,
      fun ⟨Q, hQ⟩ => ⟨Q, (mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩⟩
  have hVsplit : (univ.filter fun u => 1 ≤ degIn (cenCl F E) u).card ≤
      (univ.filter fun u => u ∉ E ∧ 1 ≤ degIn (cenCl F E) u).card + E.card := by
    have : (univ.filter fun u => 1 ≤ degIn (cenCl F E) u) ⊆
        (univ.filter fun u => u ∉ E ∧ 1 ≤ degIn (cenCl F E) u) ∪ E := by
      intro u hu
      by_cases huE : u ∈ E
      · exact mem_union_right _ huE
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, huE, (mem_filter.mp hu).2⟩)
    exact (card_le_card this).trans (card_union_le _ _)
  have hpt : ∀ u, 2 * (if u ∈ E then degIn (cenCl F E) u else 0) +
      (if u ∉ E ∧ 2 ≤ degIn (cenCl F E) u then degIn (cenCl F E) u else 0) +
      2 * (if u ∉ E ∧ 1 ≤ degIn (cenCl F E) u then 1 else 0) ≤ 2 * degIn (cenCl F E) u := by
    intro u
    by_cases huE : u ∈ E
    · simp [huE]
    · simp only [huE, if_false, not_false_eq_true, true_and]
      split_ifs <;> omega
  have hsum := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin n))) => hpt u
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  rw [← card_filter] at hsum
  rw [hV]
  omega

/-! ### Small sets -/

/-- **A centre all of whose neighbours are private is robust.** -/
theorem robust_of_allPriv {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    {E B : Finset (Fin n)} {x : Fin n} (h : ∀ w ∈ nbhd F x, w ≠ x → Priv F E B x w) :
    Robust F E B x := by
  classical
  refine Or.inr fun s => ⟨?_, fun Q hQ hxQ => Or.inl ?_⟩
  · obtain ⟨Q, hQ, Q', hQ', hne⟩ :=
      one_lt_card.mp (lt_of_lt_of_le (by norm_num) (hlit x (!s)))
    obtain ⟨hQF, hxQ⟩ := mem_filter.mp hQ
    obtain ⟨hQF', hxQ'⟩ := mem_filter.mp hQ'
    exact ⟨Q, hQF, Q', hQF', hne, ⟨hxQ, fun w hw hwx =>
      h w (support_subset_nbhd hQF (mem_support_of_fixed hxQ) hw) hwx⟩, hxQ', fun w hw hwx =>
      h w (support_subset_nbhd hQF' (mem_support_of_fixed hxQ') hw) hwx⟩
  · obtain ⟨w, hw, hwx⟩ := exists_mem_ne (by rw [h3 Q hQ]; norm_num : 1 < Q.support.card) x
    exact ⟨w, hw, hwx, h w (support_subset_nbhd hQ (mem_support_of_fixed hxQ) hw) hwx⟩

/-- **`SmallRobust F 2 s` from local sparsity.** If every set of at most `D s` clauses reads at
least twice as many variables, then every nonempty set of at most `s` centres with at most one
blocked variable nearby has a robust block. -/
theorem smallRobust_of_sparse {F : Finset (Pattern n)} {D s : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hsp : ∀ C ⊆ F, C.card ≤ D * s → 2 * C.card ≤ (C.biUnion Pattern.support).card) :
    SmallRobust F 2 s := by
  classical
  intro E B hne hEs hB
  by_contra hno
  push Not at hno
  have hcount := tokP_le_excess F h3 E B
  have hCt : (cenCl F E).card ≤ D * E.card := by
    have : cenCl F E ⊆ E.biUnion (clThrough F) := by
      intro Q hQ
      obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQ
      exact mem_biUnion.mpr ⟨x, hx, mem_clThrough.mpr ⟨hQF, hxQ⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    calc ∑ x ∈ E, (clThrough F x).card ≤ ∑ _x ∈ E, D := sum_le_sum fun x _ => by
          unfold clThrough; exact hdeg x
      _ = D * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hV := hsp (cenCl F E) (fun Q hQ => (mem_cenCl.mp hQ).1)
    (hCt.trans (Nat.mul_le_mul_left D hEs))
  have hEN : ∀ x ∈ E, x ∈ cenN F E := fun x hx => nbhd_subset_cenN F hx (mem_nbhd_self F x)
  have hB1 : ∀ w ∈ B ∩ cenN F E, ∀ w' ∈ B ∩ cenN F E, w = w' :=
    card_le_one.mp (by omega)
  by_cases hEB : ∃ u ∈ E, u ∈ B
  · -- the blocked variable is a centre
    obtain ⟨u, huE, huB⟩ := hEB
    have huN : u ∈ B ∩ cenN F E := mem_inter.mpr ⟨huB, hEN u huE⟩
    have hb0 : ((B \ E) ∩ cenN F E).card = 0 := by
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun w hw => ?_)
      obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
      obtain ⟨hwB, hwE⟩ := mem_sdiff.mp hw1
      rw [hB1 w (mem_inter.mpr ⟨hwB, hw2⟩) u huN] at hwE
      exact hwE huE
    have h2 : 3 * (E.erase u).card ≤ ∑ x ∈ E.erase u, ∑ Q ∈ clThrough F x, tokP F E B x Q := by
      calc 3 * (E.erase u).card = ∑ _x ∈ E.erase u, 3 := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => by
            obtain ⟨hxu, hxE⟩ := mem_erase.mp hx
            refine (tokP_lower h3 hlit (hno x hxE)).2.1 fun hxB => hxu ?_
            exact hB1 x (mem_inter.mpr ⟨hxB, hEN x hxE⟩) u huN
    have h1 := (tokP_lower h3 hlit (hno u huE)).1
    rw [← add_sum_erase E _ huE] at hcount
    rw [card_erase_of_mem huE] at h2
    have ht : E.card ≤ 1 := by omega
    refine hno u huE (robust_of_allPriv h3 hlit fun w hw hwu => ⟨fun hwB => hwu ?_,
      fun y hy hyu => absurd (card_le_one.mp ht y hy u huE) hyu⟩)
    exact hB1 w (mem_inter.mpr ⟨hwB, nbhd_subset_cenN F huE hw⟩) u huN
  · -- no blocked centre
    push Not at hEB
    have hb1 : ((B \ E) ∩ cenN F E).card ≤ 1 := by
      refine le_trans (card_le_card fun w hw => ?_) (by omega : (B ∩ cenN F E).card ≤ 1)
      obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨(mem_sdiff.mp hw1).1, hw2⟩
    have hlow : 3 * E.card ≤ ∑ x ∈ E, ∑ Q ∈ clThrough F x, tokP F E B x Q := by
      calc 3 * E.card = ∑ _x ∈ E, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => (tokP_lower h3 hlit (hno x hx)).2.1 (hEB x hx)
    have ht : E.card ≤ 1 := by omega
    obtain ⟨x, hx⟩ := hne
    have hpx : Priv F E B x x := ⟨hEB x hx, fun y hy hyx =>
      absurd (card_le_one.mp ht y hy x hx) hyx⟩
    have h4 := (tokP_lower h3 hlit (hno x hx)).2.2 hpx
    have hle := single_le_sum (f := fun x => ∑ Q ∈ clThrough F x, tokP F E B x Q)
      (fun _ _ => Nat.zero_le _) hx
    have hE1 : E.card = 1 := le_antisymm ht (card_pos.mpr ⟨x, hx⟩)
    omega

end Critical

end Cnf

end Redundancy
