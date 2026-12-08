import Redundancy.Cnf.Critical.TwoCritical

/-!
# Blocks of critical clauses

The block of a variable (the clauses through it hold and it has two distinct critical clauses),
block satisfiability on a set of centres, and private variables. The combinatorial objects behind
the two-critical-clause families of Theorem 2.
-/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Blocks -/

/-- `Q` is critical for `y` at `v`: it forbids the opposite value of `y` and all its other
literals are false at `v`. -/
def CritCl (Q : Pattern n) (y : Fin n) (v : Vertex n) : Prop :=
  (y, !v y) ∈ Q.fixed ∧ ∀ ib ∈ Q.fixed, ib.1 ≠ y → v ib.1 = ib.2

/-- **The block `K_y` holds at `v`**: the clauses through `y` hold and `y` has **two distinct**
critical clauses. -/
def Blk (F : Finset (Pattern n)) (y : Fin n) (v : Vertex n) : Prop :=
  (∀ Q ∈ F, y ∈ Q.support → ¬ Q.Covers v) ∧
    ∃ Q ∈ F, ∃ Q' ∈ F, Q ≠ Q' ∧ CritCl Q y v ∧ CritCl Q' y v

/-- The blocks of `E` hold together with the settings `s` at some corner. -/
def BSat (F : Finset (Pattern n)) (E : Finset (Fin n)) (s : Finset (Fin n × Bool)) : Prop :=
  ∃ v : Vertex n, (∀ ib ∈ s, v ib.1 = ib.2) ∧ ∀ y ∈ E, Blk F y v

theorem BSat.mono {F : Finset (Pattern n)} {E E' : Finset (Fin n)} {s s' : Finset (Fin n × Bool)}
    (h : BSat F E s) (hE : E' ⊆ E) (hs : s' ⊆ s) : BSat F E' s' := by
  obtain ⟨v, hv, hvE⟩ := h
  exact ⟨v, fun ib hib => hv ib (hs hib), fun y hy => hvE y (hE hy)⟩

theorem mem_nbhd_self (F : Finset (Pattern n)) (x : Fin n) : x ∈ nbhd F x := by
  classical
  unfold nbhd
  exact mem_insert_self _ _

theorem mem_support_of_fixed {Q : Pattern n} {x : Fin n} {b : Bool} (h : (x, b) ∈ Q.fixed) :
    x ∈ Q.support := (Pattern.mem_support_iff Q x).mpr ⟨b, h⟩

/-- **A block depends only on its neighbourhood.** -/
theorem blk_congr {F : Finset (Pattern n)} {y : Fin n} {v v' : Vertex n}
    (hvv : ∀ u ∈ nbhd F y, v' u = v u) (h : Blk F y v) : Blk F y v' := by
  obtain ⟨h1, Q, hQ, Q₂, hQ₂, hQQ, ⟨hyQ, hQo⟩, hyQ₂, hQo₂⟩ := h
  have hy : v' y = v y := hvv y (mem_nbhd_self F y)
  refine ⟨fun Q' hQ' hy' hcov => h1 Q' hQ' hy' fun ib hib => ?_, Q, hQ, Q₂, hQ₂, hQQ,
    ⟨by rw [hy]; exact hyQ, fun ib hib hne => ?_⟩, by rw [hy]; exact hyQ₂, fun ib hib hne => ?_⟩
  · rw [← hvv ib.1 (support_subset_nbhd hQ' hy' (mem_support_of_fixed hib))]
    exact hcov ib hib
  · rw [hvv ib.1 (support_subset_nbhd hQ (mem_support_of_fixed hyQ) (mem_support_of_fixed hib))]
    exact hQo ib hib hne
  · rw [hvv ib.1 (support_subset_nbhd hQ₂ (mem_support_of_fixed hyQ₂) (mem_support_of_fixed hib))]
    exact hQo₂ ib hib hne

/-! ### The robustness criterion -/

/-- **`u` is private for the block of `x`** in the centre set `E`, off the blocked set `B`. -/
def Priv (F : Finset (Pattern n)) (E B : Finset (Fin n)) (x u : Fin n) : Prop :=
  u ∉ B ∧ ∀ y ∈ E, y ≠ x → u ∉ nbhd F y

/-- **`x = s` can be completed privately.** -/
def GoodFor (F : Finset (Pattern n)) (E B : Finset (Fin n)) (x : Fin n) (s : Bool) : Prop :=
  (∃ Q ∈ F, ∃ Q' ∈ F, Q ≠ Q' ∧
      ((x, !s) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u) ∧
      ((x, !s) ∈ Q'.fixed ∧ ∀ u ∈ Q'.support, u ≠ x → Priv F E B x u)) ∧
    ∀ Q ∈ F, (x, s) ∈ Q.fixed →
      (∃ u ∈ Q.support, u ≠ x ∧ Priv F E B x u) ∨ ∃ y ∈ E, y ≠ x ∧ y ∈ Q.support

/-- **The robustness criterion** for the block of `x`. -/
def Robust (F : Finset (Pattern n)) (E B : Finset (Fin n)) (x : Fin n) : Prop :=
  (Priv F E B x x ∧ ∃ s, GoodFor F E B x s) ∨ ∀ s, GoodFor F E B x s

/-- **Two distinct clauses share at most one variable.** -/
def TwoMeet (F : Finset (Pattern n)) : Prop :=
  ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → ∀ u w : Fin n, u ∈ Q.support → u ∈ Q'.support →
    w ∈ Q.support → w ∈ Q'.support → u = w

theorem not_both_fixed {Q : Pattern n} {x : Fin n} {b : Bool} (h1 : (x, b) ∈ Q.fixed)
    (h2 : (x, !b) ∈ Q.fixed) : False := by
  cases b
  · exact Q.consistent x ⟨h2, h1⟩
  · exact Q.consistent x ⟨h1, h2⟩

open Classical in
/-- **Robust blocks can be satisfied last.** -/
theorem robust_lastSat {F : Finset (Pattern n)} (hm : TwoMeet F) {E : Finset (Fin n)}
    {s : Finset (Fin n × Bool)} {x : Fin n} (hx : x ∈ E) (hr : Robust F E (litVars s) x)
    (h : BSat F (E.erase x) s) : BSat F E s := by
  obtain ⟨v, hvs, hvE⟩ := h
  -- the value of `x` and the good clause
  obtain ⟨s0, hg, hx0⟩ : ∃ s0, GoodFor F E (litVars s) x s0 ∧
      (Priv F E (litVars s) x x ∨ s0 = v x) := by
    rcases hr with ⟨hp, s0, hg⟩ | hall
    · exact ⟨s0, hg, Or.inl hp⟩
    · exact ⟨v x, hall _, Or.inr rfl⟩
  obtain ⟨⟨Q0, hQ0, Q1, hQ1, hQ01, ⟨hxQ0, hQ0p⟩, hxQ1, hQ1p⟩, hgood⟩ := hg
  let v' : Vertex n := fun u =>
    if u = x then s0 else if u ∈ Q0.support then decide ((u, true) ∈ Q0.fixed) else
      if u ∈ Q1.support then decide ((u, true) ∈ Q1.fixed) else
      if Priv F E (litVars s) x u then
        decide (∃ Q' ∈ F, x ∈ Q'.support ∧ (u, false) ∈ Q'.fixed) else v u
  have hv'x : v' x = s0 := by simp [v']
  have hsame : ∀ u, ¬ Priv F E (litVars s) x u → v' u = v u := by
    intro u hu
    by_cases hux : u = x
    · subst hux
      rcases hx0 with hp | hs
      · exact absurd hp hu
      · rw [hv'x, hs]
    · have hQ : u ∉ Q0.support := fun h => hu (hQ0p u h hux)
      have hQ' : u ∉ Q1.support := fun h => hu (hQ1p u h hux)
      simp [v', hux, hQ, hQ', hu]
  have hnb : ∀ y ∈ E, y ≠ x → ∀ u ∈ nbhd F y, ¬ Priv F E (litVars s) x u :=
    fun y hy hyx u hu hp => hp.2 y hy hyx hu
  refine ⟨v', fun ib hib => ?_, fun y hy => ?_⟩
  · have hnp : ¬ Priv F E (litVars s) x ib.1 := fun hp =>
      hp.1 (mem_image.mpr ⟨ib, hib, rfl⟩)
    rw [hsame _ hnp]
    exact hvs ib hib
  by_cases hyx : y = x
  swap
  · exact blk_congr (fun u hu => hsame u (hnb y hy hyx u hu)) (hvE y (mem_erase.mpr ⟨hyx, hy⟩))
  subst hyx
  refine ⟨fun Q hQ hyQ hcov => ?_, Q0, hQ0, Q1, hQ1, hQ01,
    ⟨by rw [hv'x]; exact hxQ0, fun ib hib hne => ?_⟩, by rw [hv'x]; exact hxQ1,
    fun ib hib hne => ?_⟩
  · obtain ⟨b, hb⟩ := (Pattern.mem_support_iff Q y).mp hyQ
    have hvb := hcov _ hb
    rw [hv'x] at hvb
    simp only at hvb
    subst hvb
    rcases hgood Q hQ hb with ⟨u, huQ, hux, hup⟩ | ⟨z, hz, hzy, hzQ⟩
    · have hQne : Q ≠ Q0 := by
        rintro rfl
        exact not_both_fixed hb hxQ0
      have hu0 : u ∉ Q0.support := fun h0 =>
        hux (hm Q hQ Q0 hQ0 hQne u y huQ h0 hyQ (mem_support_of_fixed hxQ0))
      have hQne1 : Q ≠ Q1 := by
        rintro rfl
        exact not_both_fixed hb hxQ1
      have hu1 : u ∉ Q1.support := fun h0 =>
        hux (hm Q hQ Q1 hQ1 hQne1 u y huQ h0 hyQ (mem_support_of_fixed hxQ1))
      obtain ⟨c, hc⟩ := (Pattern.mem_support_iff Q u).mp huQ
      have hvu := hcov _ hc
      simp only [v', hux, hu0, hu1, hup, if_false, if_true] at hvu
      cases c
      · exact absurd hvu (by simp; exact ⟨Q, hQ, hyQ, hc⟩)
      · refine absurd hvu ?_
        simp only [decide_eq_true_eq, not_exists, not_and]
        intro Q' hQ' hyQ' hQ'u
        have hne : Q' ≠ Q := by
          rintro rfl
          exact not_both_fixed hc hQ'u
        exact hux (hm Q' hQ' Q hQ hne u y (mem_support_of_fixed hQ'u) huQ hyQ' hyQ)
    · refine (hvE z (mem_erase.mpr ⟨hzy, hz⟩)).1 Q hQ hzQ fun ib hib => ?_
      rw [← hsame ib.1 (hnb z hz hzy ib.1 (support_subset_nbhd hQ hzQ (mem_support_of_fixed hib)))]
      exact hcov ib hib
  · have hu0 : ib.1 ∈ Q0.support := mem_support_of_fixed hib
    simp only [v', hne, hu0, if_false, if_true]
    obtain ⟨i, e⟩ := ib
    cases e
    · simp only [decide_eq_false_iff_not]
      exact fun ht => Q0.consistent i ⟨ht, hib⟩
    · simpa using hib
  · have hu1 : ib.1 ∈ Q1.support := mem_support_of_fixed hib
    have hu0 : ib.1 ∉ Q0.support := fun h0 =>
      hne (hm Q1 hQ1 Q0 hQ0 (Ne.symm hQ01) ib.1 y hu1 h0 (mem_support_of_fixed hxQ1)
        (mem_support_of_fixed hxQ0))
    simp only [v', hne, hu0, hu1, if_false, if_true]
    obtain ⟨i, e⟩ := ib
    cases e
    · simp only [decide_eq_false_iff_not]
      exact fun ht => Q1.consistent i ⟨ht, hib⟩
    · simpa using hib

/-! ### Minimal unsatisfiable block sets -/

/-- Every unsatisfiable set of blocks contains a minimal one. -/
theorem exists_minimal_unsatB {F : Finset (Pattern n)} {E : Finset (Fin n)}
    {s : Finset (Fin n × Bool)} (hE : ¬ BSat F E s) :
    ∃ E' ⊆ E, ¬ BSat F E' s ∧ ∀ x ∈ E', BSat F (E'.erase x) s := by
  classical
  obtain ⟨E', hE', hmin⟩ := (E.powerset.filter fun E' => ¬ BSat F E' s).exists_min_image card
    ⟨E, mem_filter.mpr ⟨mem_powerset_self E, hE⟩⟩
  rw [mem_filter, mem_powerset] at hE'
  refine ⟨E', hE'.1, hE'.2, fun x hx => ?_⟩
  by_contra h
  have h1 := hmin (E'.erase x)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hE'.1), h⟩)
  have h2 := card_erase_lt_of_mem hx
  omega

/-- **In a minimal unsatisfiable set of blocks, no block is robust.** -/
theorem nonrobust_of_minimal {F : Finset (Pattern n)} (hm : TwoMeet F) {E : Finset (Fin n)}
    {s : Finset (Fin n × Bool)} (hE : ¬ BSat F E s) (hmin : ∀ x ∈ E, BSat F (E.erase x) s) :
    ∀ x ∈ E, ¬ Robust F E (litVars s) x :=
  fun x hx hr => hE (robust_lastSat hm hx hr (hmin x hx))

/-! ### Block peeling and the family -/

/-- **Relative block peeling.** Every nonempty set of at most `R` centres whose blocks are all
non-robust relative to `B ⊇ supp ρ` has at most `c · |B \ supp ρ|` centres. -/
def PeelRel (F : Finset (Pattern n)) (ρ : Pattern n) (R c : ℕ) : Prop :=
  ∀ E : Finset (Fin n), E.Nonempty → E.card ≤ R → ∀ B : Finset (Fin n), ρ.support ⊆ B →
    (∀ x ∈ E, ¬ Robust F E B x) → E.card ≤ c * (B \ ρ.support).card

/-- **Small block cores.** -/
theorem small_coreB {F : Finset (Pattern n)} (hm : TwoMeet F) {ρ : Pattern n} {R c : ℕ}
    (hP : PeelRel F ρ R c) {E : Finset (Fin n)} (hER : E.card ≤ R)
    {s : Finset (Fin n × Bool)} (hρs : ρ.fixed ⊆ s) (hE : ¬ BSat F E s) :
    ∃ E' ⊆ E, ¬ BSat F E' s ∧ E'.card ≤ c * (litVars s \ ρ.support).card := by
  obtain ⟨E', hE'E, hE', hmin⟩ := exists_minimal_unsatB hE
  refine ⟨E', hE'E, hE', ?_⟩
  rcases E'.eq_empty_or_nonempty with h | hne
  · simp [h]
  refine hP E' hne ((card_le_card hE'E).trans hER) (litVars s) ?_ (nonrobust_of_minimal hm hE' hmin)
  intro i hi
  obtain ⟨ib, hib, rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨ib, hρs hib, rfl⟩

/-- **The block-expansion family**: a Duplicator for `F' = F ∧ ⋀ₓ crit_x`. -/
def dupFamily (F : Finset (Pattern n)) (hm : TwoMeet F) (hne : ∀ Q ∈ F, Q.support.Nonempty)
    (ρ : Pattern n) {R c k : ℕ} (hP : PeelRel F ρ R c) (hk : 2 * (c * k) ≤ R)
    (hck : 1 ≤ c * k) : ConsistencyFamily F k where
  mem β := β.width ≤ k ∧ ∀ E : Finset (Fin n), E.card ≤ c * k → BSat F E (β.fixed ∪ ρ.fixed)
  empty_mem := by
    refine ⟨by simp [Pattern.width, Pattern.empty], fun E hE => ?_⟩
    by_contra hno
    obtain ⟨E', -, hE', hc⟩ := small_coreB hm hP (by omega) subset_union_right hno
    have h0 := litVars_sdiff_card_le (Pattern.empty n) ρ
    have hw : (Pattern.empty n).width = 0 := by simp [Pattern.width, Pattern.empty]
    have hE0 : E' = ∅ := card_eq_zero.mp (by rw [hw] at h0; nlinarith)
    subst hE0
    refine hE' ⟨vtx ρ, fun ib hib => ?_, by simp⟩
    rcases mem_union.mp hib with h | h
    · simp [Pattern.empty] at h
    · exact covers_vtx ρ ib h
  down := by
    rintro R' β ⟨hw, hs⟩ hle
    exact ⟨(card_le_card hle).trans hw, fun E hE =>
      (hs E hE).mono le_rfl (union_subset_union hle le_rfl)⟩
  extend := by
    classical
    rintro β ⟨-, hs⟩ hw i hi
    by_contra hno
    push Not at hno
    have hwa : ∀ b, (β.assign i b hi).width ≤ k := by
      intro b
      change (insert (i, b) β.fixed).card ≤ k
      have := card_insert_le (i, b) β.fixed
      unfold Pattern.width at hw
      omega
    obtain ⟨E0, hE0, hn0⟩ := hno false (hwa false)
    obtain ⟨E1, hE1, hn1⟩ := hno true (hwa true)
    have hunsat : ¬ BSat F (E0 ∪ E1) (β.fixed ∪ ρ.fixed) := by
      rintro ⟨v, hv, hvE⟩
      have key : ∀ b, v i = b → BSat F (if b then E1 else E0)
          ((β.assign i b hi).fixed ∪ ρ.fixed) := by
        intro b hb
        refine ⟨v, fun ib hib => ?_, fun y hy => hvE y ?_⟩
        · rcases mem_union.mp hib with h | h
          · rcases mem_insert.mp h with rfl | h'
            · exact hb
            · exact hv ib (mem_union_left _ h')
          · exact hv ib (mem_union_right _ h)
        · cases b
          · exact mem_union_left _ hy
          · exact mem_union_right _ hy
      cases hvi : v i
      · exact hn0 (by simpa using key false hvi)
      · exact hn1 (by simpa using key true hvi)
    obtain ⟨E', hE'sub, hE', hc⟩ := small_coreB hm hP
      ((card_union_le _ _).trans (by omega)) subset_union_right hunsat
    have h0 := litVars_sdiff_card_le β ρ
    exact hE' (hs E' (hc.trans (Nat.mul_le_mul_left _ (h0.trans hw.le))))
  avoids := by
    rintro P hP' ⟨-, hs⟩
    obtain ⟨x, hx⟩ := hne P hP'
    obtain ⟨v, hv, hvE⟩ := hs {x} (by simpa using hck)
    exact (hvE x (mem_singleton_self x)).1 P hP' hx fun ib hib => hv ib (mem_union_left _ hib)

/-- A clause critical at a corner of `β` is critical at `β`, when `β` assigns the neighbourhood. -/
theorem critCl_fixed {F : Finset (Pattern n)} {β Q : Pattern n} {x : Fin n} {b : Bool}
    {v : Vertex n} (hQ : Q ∈ F) (hv : ∀ ib ∈ β.fixed, v ib.1 = ib.2) (hxb : (x, !b) ∈ β.fixed)
    (hN : nbhd F x ⊆ β.support) (hcr : CritCl Q x v) :
    (x, b) ∈ Q.fixed ∧ Q.fixed.filter (fun ib => ib.1 ≠ x) ⊆ β.fixed := by
  obtain ⟨hxQ, hQo⟩ := hcr
  have hvx : v x = !b := hv _ hxb
  rw [hvx, Bool.not_not] at hxQ
  refine ⟨hxQ, fun ib hib => ?_⟩
  obtain ⟨hibQ, hne'⟩ := mem_filter.mp hib
  obtain ⟨e, he⟩ := (Pattern.mem_support_iff β ib.1).mp
    (hN (support_subset_nbhd hQ (mem_support_of_fixed hxQ) (mem_support_of_fixed hibQ)))
  have h1 := hv _ he
  have h2 := hQo ib hibQ hne'
  simp only at h1
  obtain ⟨i, e'⟩ := ib
  simp only at h1 h2 he ⊢
  rw [h1] at h2
  rwa [h2] at he

/-- The block-expansion family is adapted to its restriction. -/
theorem adaptedTo_dupFamily (F : Finset (Pattern n)) (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) (ρ : Pattern n) {R c k : ℕ} (hP : PeelRel F ρ R c)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) :
    AdaptedTo F ρ (dupFamily F hm hne ρ hP hk hck) := by
  refine ⟨fun P hP ib hib hρ' => ?_, ?_⟩
  · obtain ⟨-, hs⟩ := hP
    obtain ⟨v, hv, -⟩ := hs ∅ (by simp)
    have h1 := hv _ (mem_union_left _ hib)
    have h2 := hv _ (mem_union_right _ hρ')
    simp only at h1 h2
    rw [h1] at h2
    cases ib.2 <;> simp at h2
  · rintro β P ⟨-, hs⟩ hsub hPw
    exact ⟨hPw, fun E hE => (hs E hE).mono le_rfl (union_subset hsub subset_union_right)⟩

/-- **The block-expansion family respects two-fold criticality.** -/
theorem mCritRespecting_dupFamily (F : Finset (Pattern n)) (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) (ρ : Pattern n) {R c k : ℕ} (hP : PeelRel F ρ R c)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) :
    MCritRespecting F (dupFamily F hm hne ρ hP hk hck) 2 := by
  classical
  rintro β x b ⟨-, hs⟩ hxb hN
  obtain ⟨v, hv, hvE⟩ := hs {x} (by simpa using hck)
  obtain ⟨-, Q, hQ, Q', hQ', hQQ, hcr, hcr'⟩ := hvE x (mem_singleton_self x)
  have hv' : ∀ ib ∈ β.fixed, v ib.1 = ib.2 := fun ib hib => hv ib (mem_union_left _ hib)
  refine ⟨{Q, Q'}, ?_, card_pair hQQ, fun R hR => ?_⟩
  · intro R hR
    rcases mem_insert.mp hR with rfl | hR
    · exact hQ
    · rw [mem_singleton.mp hR]; exact hQ'
  · rcases mem_insert.mp hR with rfl | hR
    · exact critCl_fixed hQ hv' hxb hN hcr
    · rw [mem_singleton.mp hR]; exact critCl_fixed hQ' hv' hxb hN hcr'

end Critical

end Cnf

end Redundancy
