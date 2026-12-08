import Redundancy.Cnf.Critical.Blocks

/-!
# Peeling sets of centres

Tokens of a centre set: a centre whose block cannot be satisfied last carries at least three tokens,
and a double count bounds the tokens by the excess of the clauses through the centres. Used for the
families of Theorem 2.
-/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Tokens -/

/-- The clauses through `x`. -/
noncomputable def clThrough (F : Finset (Pattern n)) (x : Fin n) : Finset (Pattern n) := by
  classical exact F.filter fun Q => x ∈ Q.support

/-- `Q` contains a centre other than `x`. -/
def OCen (E : Finset (Fin n)) (x : Fin n) (Q : Pattern n) : Prop :=
  ∃ y ∈ E, y ≠ x ∧ y ∈ Q.support

open Classical in
/-- The tokens of `(x, Q)` not coming from blocked variables. -/
noncomputable def tokA (F : Finset (Pattern n)) (E B : Finset (Fin n)) (x : Fin n)
    (Q : Pattern n) : ℕ :=
  if OCen E x Q then 1 else (Q.support.filter fun u => u ≠ x ∧ u ∉ B ∧ ¬ Priv F E B x u).card

open Classical in
/-- The blocked variables of `Q`. -/
noncomputable def tokB (B : Finset (Fin n)) (Q : Pattern n) : ℕ :=
  (Q.support.filter fun u => u ∈ B).card

theorem mem_nbhd_iff {F : Finset (Pattern n)} {y u : Fin n} :
    u ∈ nbhd F y ↔ u = y ∨ ∃ R ∈ F, y ∈ R.support ∧ u ∈ R.support := by
  classical
  unfold nbhd
  simp only [mem_insert, mem_biUnion, mem_filter]
  constructor
  · rintro (h | ⟨R, ⟨hR, hy⟩, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨R, hR, hy, hu⟩
  · rintro (h | ⟨R, hR, hy, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨R, ⟨hR, hy⟩, hu⟩

theorem mem_clThrough {F : Finset (Pattern n)} {x : Fin n} {Q : Pattern n} :
    Q ∈ clThrough F x ↔ Q ∈ F ∧ x ∈ Q.support := by
  classical
  unfold clThrough
  simp

open Classical in
/-- Without another centre, the tokens dominate the non-private other variables. -/
theorem np_le_tok {F : Finset (Pattern n)} {E B : Finset (Fin n)} {x : Fin n} {Q : Pattern n}
    (hQ : ¬ OCen E x Q) :
    (Q.support.filter fun u => u ≠ x ∧ ¬ Priv F E B x u).card ≤ tokA F E B x Q + tokB B Q := by
  unfold tokA tokB
  rw [if_neg hQ, ← card_union_of_disjoint]
  · refine card_le_card fun u hu => ?_
    obtain ⟨huQ, hux, hup⟩ := mem_filter.mp hu
    by_cases hB : u ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨huQ, hB⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨huQ, hux, hB, hup⟩)
  · rw [disjoint_left]
    intro u h1 h2
    exact (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2

open Classical in
theorem one_le_tok {F : Finset (Pattern n)} {E B : Finset (Fin n)} {x : Fin n} {Q : Pattern n}
    (h : OCen E x Q ∨ ∃ u ∈ Q.support, u ≠ x ∧ ¬ Priv F E B x u) :
    1 ≤ tokA F E B x Q + tokB B Q := by
  by_cases hQ : OCen E x Q
  · unfold tokA; rw [if_pos hQ]; omega
  · rcases h with h | ⟨u, huQ, hux, hup⟩
    · exact absurd h hQ
    · refine le_trans ?_ (np_le_tok hQ)
      exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huQ, hux, hup⟩⟩

open Classical in
theorem two_le_tok {F : Finset (Pattern n)} {E B : Finset (Fin n)} {x : Fin n} {Q : Pattern n}
    (h3 : Q.support.card = 3) (hx : x ∈ Q.support) (hQ : ¬ OCen E x Q)
    (hall : ∀ u ∈ Q.support, u ≠ x → ¬ Priv F E B x u) :
    2 ≤ tokA F E B x Q + tokB B Q := by
  refine le_trans ?_ (np_le_tok hQ)
  have : Q.support.erase x ⊆ Q.support.filter fun u => u ≠ x ∧ ¬ Priv F E B x u := by
    intro u hu
    obtain ⟨hux, huQ⟩ := mem_erase.mp hu
    exact mem_filter.mpr ⟨huQ, hux, hall u huQ hux⟩
  have h2 := card_le_card this
  rw [card_erase_of_mem hx, h3] at h2
  omega

/-- **A non-robust unblocked centre carries three tokens.** -/
theorem three_le_tokens {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    {E B : Finset (Fin n)} {x : Fin n} (hxB : x ∉ B) (hnr : ¬ Robust F E B x) :
    3 ≤ ∑ Q ∈ clThrough F x, (tokA F E B x Q + tokB B Q) := by
  classical
  -- the clauses forbidding `x = b` lie in `clThrough F x`
  have hsub : ∀ b, (F.filter fun Q => (x, b) ∈ Q.fixed) ⊆ clThrough F x := fun b Q hQ =>
    mem_clThrough.mpr ⟨(mem_filter.mp hQ).1, mem_support_of_fixed (mem_filter.mp hQ).2⟩
  -- case (A): every clause forbidding `x = b` has a token
  have caseA : ∀ b, (∃ Q₀ : Pattern n, ∀ Q ∈ F, Q ≠ Q₀ → (x, b) ∈ Q.fixed →
      OCen E x Q ∨ ∃ u ∈ Q.support, u ≠ x ∧ ¬ Priv F E B x u) →
      4 ≤ ∑ Q ∈ clThrough F x, (tokA F E B x Q + tokB B Q) := by
    rintro b ⟨Q₀, hb⟩
    refine le_trans ?_ (sum_le_sum_of_subset ((erase_subset Q₀ _).trans (hsub b)))
    have := card_nsmul_le_sum ((F.filter fun Q => (x, b) ∈ Q.fixed).erase Q₀)
      (fun Q => tokA F E B x Q + tokB B Q) 1 fun Q hQ =>
        one_le_tok (hb Q (mem_filter.mp (mem_of_mem_erase hQ)).1 (ne_of_mem_erase hQ)
          (mem_filter.mp (mem_of_mem_erase hQ)).2)
    simp only [smul_eq_mul, mul_one] at this
    have h5 := hlit x b
    have he := pred_card_le_card_erase (s := F.filter fun Q => (x, b) ∈ Q.fixed) (a := Q₀)
    omega
  -- unfolding non-goodness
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
  by_cases hpx : Priv F E B x x
  · -- private centre: no clause through `x` has another centre
    have hno : ∀ Q ∈ F, x ∈ Q.support → ¬ OCen E x Q := by
      rintro Q hQ hxQ ⟨y, hy, hyx, hyQ⟩
      exact hpx.2 y hy hyx (support_subset_nbhd hQ hyQ hxQ)
    have hnr' : ∀ s, ¬ GoodFor F E B x s := fun s hs => hnr (Or.inl ⟨hpx, s, hs⟩)
    rcases hng false (hnr' false) with hA | ⟨Q0, hQ0, hx0, hc0, ha0⟩
    · exact le_trans (by omega) (caseA _ hA)
    rcases hng true (hnr' true) with hA | ⟨Q1, hQ1, hx1, hc1, ha1⟩
    · exact le_trans (by omega) (caseA _ hA)
    have hne : Q0 ≠ Q1 := by
      rintro rfl
      exact not_both_fixed hx1 hx0
    have t0 := two_le_tok (h3 Q0 hQ0) (mem_support_of_fixed hx0) hc0 ha0
    have t1 := two_le_tok (h3 Q1 hQ1) (mem_support_of_fixed hx1) hc1 ha1
    have hs : ({Q0, Q1} : Finset (Pattern n)) ⊆ clThrough F x := by
      intro Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · exact mem_clThrough.mpr ⟨hQ0, mem_support_of_fixed hx0⟩
      · rw [mem_singleton.mp hQ]; exact mem_clThrough.mpr ⟨hQ1, mem_support_of_fixed hx1⟩
    have := sum_le_sum_of_subset (f := fun Q => tokA F E B x Q + tokB B Q) hs
    rw [sum_pair hne] at this
    omega
  · -- shared centre: some clause through `x` has another centre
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
    have hnr' : ∃ s, ¬ GoodFor F E B x s := by
      by_contra h
      push Not at h
      exact hnr (Or.inr h)
    obtain ⟨s, hs⟩ := hnr'
    rcases hng s hs with hA | ⟨Q, hQ, hxQ, hcQ, haQ⟩
    · exact le_trans (by omega) (caseA _ hA)
    have hne : Q ≠ S := by
      rintro rfl
      exact hcQ hSc
    have tQ := two_le_tok (h3 Q hQ) (mem_support_of_fixed hxQ) hcQ haQ
    have tS := one_le_tok (F := F) (B := B) (Or.inl hSc)
    have hs' : ({Q, S} : Finset (Pattern n)) ⊆ clThrough F x := by
      intro Q' hQ'
      rcases mem_insert.mp hQ' with rfl | hQ'
      · exact mem_clThrough.mpr ⟨hQ, mem_support_of_fixed hxQ⟩
      · rw [mem_singleton.mp hQ']; exact mem_clThrough.mpr ⟨hS, hxS⟩
    have := sum_le_sum_of_subset (f := fun Q => tokA F E B x Q + tokB B Q) hs'
    rw [sum_pair hne] at this
    omega

/-! ### Double counting -/

/-- The clauses through some centre. -/
noncomputable def cenCl (F : Finset (Pattern n)) (E : Finset (Fin n)) : Finset (Pattern n) := by
  classical exact F.filter fun Q => ∃ x ∈ E, x ∈ Q.support

/-- The degree of `u` in a set of clauses. -/
noncomputable def degIn (C : Finset (Pattern n)) (u : Fin n) : ℕ := by
  classical exact (C.filter fun Q => u ∈ Q.support).card

theorem mem_cenCl {F : Finset (Pattern n)} {E : Finset (Fin n)} {Q : Pattern n} :
    Q ∈ cenCl F E ↔ Q ∈ F ∧ ∃ x ∈ E, x ∈ Q.support := by
  classical
  unfold cenCl
  simp

open Classical in
/-- **Double counting** the incidences of `C` filtered by `p`. -/
theorem sum_card_filter_support (C : Finset (Pattern n)) (p : Fin n → Prop) [DecidablePred p] :
    ∑ Q ∈ C, (Q.support.filter p).card = ∑ u, if p u then degIn C u else 0 := by
  have h1 : ∀ Q : Pattern n, (Q.support.filter p).card =
      ∑ u, if u ∈ Q.support ∧ p u then 1 else 0 := by
    intro Q
    rw [sum_boole]
    congr 1
    ext u
    simp
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_boole]
  unfold degIn
  split_ifs with hp
  · simp [hp]
  · simp [hp]

open Classical in
/-- Swapping centres and clauses. -/
theorem sum_centres_swap (F : Finset (Pattern n)) (E : Finset (Fin n))
    (f : Fin n → Pattern n → ℕ) :
    ∑ x ∈ E, ∑ Q ∈ clThrough F x, f x Q =
      ∑ Q ∈ cenCl F E, ∑ x ∈ Q.support.filter (· ∈ E), f x Q := by
  have h1 : ∀ x ∈ E, ∑ Q ∈ clThrough F x, f x Q =
      ∑ Q ∈ cenCl F E, if x ∈ Q.support then f x Q else 0 := by
    intro x hx
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext Q
    simp only [mem_clThrough, mem_filter, mem_cenCl]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, x, hx, h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp [and_comm]

open Classical in
/-- **The per-clause bound.** -/
theorem tokA_clause_le {F : Finset (Pattern n)} {E B : Finset (Fin n)} {Q : Pattern n}
    (hQ : Q ∈ cenCl F E) :
    (∑ x ∈ Q.support.filter (· ∈ E), tokA F E B x Q) + 2 ≤
      2 * (Q.support.filter (· ∈ E)).card +
        (Q.support.filter fun u => u ∉ E ∧ 2 ≤ degIn (cenCl F E) u).card := by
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
    unfold tokA
    rw [if_neg hnoc]
    have : (Q.support.filter fun u => u ≠ x ∧ u ∉ B ∧ ¬ Priv F E B x u) ⊆
        Q.support.filter fun u => u ∉ E ∧ 2 ≤ degIn (cenCl F E) u := by
      intro u hu
      obtain ⟨huQ, hux, huB, hup⟩ := mem_filter.mp hu
      have huE : u ∉ E := fun huE => hnoc ⟨u, huE, hux, huQ⟩
      refine mem_filter.mpr ⟨huQ, huE, ?_⟩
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
    have := card_le_card this
    omega
  · have hall : ∀ x ∈ Q.support.filter (· ∈ E), tokA F E B x Q = 1 := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < (Q.support.filter (· ∈ E)).card) x
      obtain ⟨hyQ, hyE⟩ := mem_filter.mp hy
      unfold tokA
      rw [if_pos ⟨y, hyE, hyx, hyQ⟩]
    rw [sum_congr rfl hall, sum_const, smul_eq_mul, mul_one]
    omega

open Classical in
/-- **The cycle count**: tokens not from `B` against the excess of the clauses through the
centres. -/
theorem tokens_le_excess (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (E B : Finset (Fin n)) :
    (∑ x ∈ E, ∑ Q ∈ clThrough F x, tokA F E B x Q) + 2 *
        ((cenCl F E).biUnion Pattern.support).card ≤
      4 * (cenCl F E).card + 2 * E.card := by
  rw [sum_centres_swap]
  -- per clause
  have hper := sum_le_sum fun Q (hQ : Q ∈ cenCl F E) => tokA_clause_le (B := B) hQ
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at hper
  rw [sum_card_filter_support, sum_card_filter_support] at hper
  -- incidences
  have h3C : ∑ Q ∈ cenCl F E, (Q.support.filter fun _ => True).card = 3 * (cenCl F E).card := by
    rw [sum_congr rfl fun Q hQ => by
      rw [filter_true_of_mem fun _ _ => trivial, h3 Q (mem_cenCl.mp hQ).1], sum_const,
      smul_eq_mul, mul_comm]
  rw [sum_card_filter_support] at h3C
  simp only [if_true] at h3C
  -- the variables read
  have hV : ((cenCl F E).biUnion Pattern.support).card = (univ.filter fun u => 1 ≤
      degIn (cenCl F E) u).card := by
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
  -- pointwise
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

/-! ### Peeling -/

open Classical in
/-- Blocked variables give few tokens. -/
theorem tokB_sum_le (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3) {D : ℕ}
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D) (E B : Finset (Fin n)) :
    ∑ x ∈ E, ∑ Q ∈ clThrough F x, tokB B Q ≤ 3 * (D * B.card) := by
  rw [sum_centres_swap]
  have h1 : ∀ Q ∈ cenCl F E, ∑ x ∈ Q.support.filter (· ∈ E), tokB B Q ≤ 3 * tokB B Q := by
    intro Q hQ
    rw [sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
    rw [h3 Q (mem_cenCl.mp hQ).1]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  unfold tokB
  rw [sum_card_filter_support]
  calc (∑ u, if u ∈ B then degIn (cenCl F E) u else 0) = ∑ u ∈ B, degIn (cenCl F E) u := by
        rw [sum_ite_mem, univ_inter]
    _ ≤ ∑ _u ∈ B, D := sum_le_sum fun u _ => by
        unfold degIn
        refine (card_le_card fun Q hQ => ?_).trans (hdeg u)
        exact mem_filter.mpr ⟨(mem_cenCl.mp (mem_filter.mp hQ).1).1, (mem_filter.mp hQ).2⟩
    _ = D * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The peeling lemma.** Under `(2 − 1/d)` expansion of all sets of at most `R` clauses, a set
`E` of centres with `D |E| ≤ R`, all of whose blocks are non-robust relative to `B`, satisfies
`d |E| ≤ 2 D |E| + d (3D + 3) |B|`. -/
theorem peel_of_expansion {F : Finset (Pattern n)} {D d R : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    {E B : Finset (Fin n)} (hER : D * E.card ≤ R) (hnr : ∀ x ∈ E, ¬ Robust F E B x) :
    d * E.card ≤ 2 * D * E.card + d * (3 * D + 3) * B.card := by
  classical
  have hA := tokens_le_excess F h3 E B
  have hB := tokB_sum_le F h3 hdeg E B
  set C := cenCl F E
  have hCt : C.card ≤ D * E.card := by
    have : C ⊆ E.biUnion (clThrough F) := by
      intro Q hQ
      obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQ
      exact mem_biUnion.mpr ⟨x, hx, mem_clThrough.mpr ⟨hQF, hxQ⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    calc ∑ x ∈ E, (clThrough F x).card ≤ ∑ _x ∈ E, D := sum_le_sum fun x _ => by
          unfold clThrough; exact hdeg x
      _ = D * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hCF : C ⊆ F := fun Q hQ => (mem_cenCl.mp hQ).1
  have hex := hexp C hCF (hCt.trans hER)
  -- three tokens at every unblocked centre
  have hT : 3 * (E.filter fun x => x ∉ B).card ≤
      ∑ x ∈ E, ∑ Q ∈ clThrough F x, (tokA F E B x Q + tokB B Q) := by
    calc 3 * (E.filter fun x => x ∉ B).card = ∑ _x ∈ E.filter (fun x => x ∉ B), 3 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ E.filter (fun x => x ∉ B), ∑ Q ∈ clThrough F x, (tokA F E B x Q + tokB B Q) :=
          sum_le_sum fun x hx => three_le_tokens h3 hlit (mem_filter.mp hx).2
            (hnr x (mem_filter.mp hx).1)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  simp_rw [sum_add_distrib] at hT
  have hEB : E.card ≤ (E.filter fun x => x ∉ B).card + B.card := by
    have : E ⊆ (E.filter fun x => x ∉ B) ∪ B := by
      intro x hx
      by_cases h : x ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    exact (card_le_card this).trans (card_union_le _ _)
  -- the combination
  have key : E.card + 2 * (C.biUnion Pattern.support).card ≤ 4 * C.card + (3 * D + 3) * B.card := by
    have : 3 * E.card ≤ 3 * (E.filter fun x => x ∉ B).card + 3 * B.card := by omega
    nlinarith
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hex' : 2 * d * C.card ≤ d * (C.biUnion Pattern.support).card + C.card := by
    have : (2 * d - 1) * C.card + C.card = 2 * d * C.card := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have k1 := Nat.mul_le_mul_left d key
  nlinarith

end Critical

end Cnf

end Redundancy
