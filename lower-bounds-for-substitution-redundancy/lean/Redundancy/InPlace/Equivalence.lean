import Redundancy.InPlace.Space
import Redundancy.InPlace.SpaceVariables
import Redundancy.InPlace.RatSimulation

/-!
# In-place elimination and its inverse

Eliminating one variable in place, and undoing a Davis–Putnam elimination in DRAT⁻ in any larger
cube (`restore_elim`). Used for Theorem 7 and Lemma 15.
-/

/-! ## The simulation question as a name-space question

* `elim_reach`: Davis–Putnam elimination of one variable is an in-place ER run (sieve
  steps and erasures). `restore_elim`: DRAT⁻ undoes it. From the reduct, the faces that read
  `x` come back as RAT lines on `x`, in any larger cube.
* `sv_of_unsat`: an unsatisfiable family has a sieve refutation of at most
  `2 ^ (n + 1) − 1` steps (used only for `n ≤ 1`).
* **`extSpaceSim_of_dratSimulatesER`**: if DRAT⁻ polynomially simulates ER with a monotone bound
  `q`, then in-place ER in the own cube polynomially simulates ER with the bound `ipBound q`. Proof:
  eliminate the last two variables of `F` (in place). The reduct `F₂` lives on `n − 2` variables.
  ER refutes `F₂` about as fast as `F` (`restore_elim`, then name elimination
  `nameElim_of_dratSimulatesER`), so DRAT⁻ refutes `F₂` on `n − 2` variables, and replays
  that refutation on `n` variables, with the two eliminated variables as the spare names. -/

namespace Redundancy

namespace InPlaceER

open Finset HelperDepth DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER

variable {M : ℕ}

/-! ### Davis–Putnam in place, and undone by RAT lines -/

/-- **Eliminating one variable in place**: write the resolvents, erase the faces reading `x`. -/
theorem elim_reach (G : Finset (Pattern M)) (x : Fin M) :
    Reach G (elimFamily G x) (G.card * G.card * 2 + G.card) := by
  obtain ⟨G₂, h1, h2, h3⟩ := Sv.all (resolvents G x)
    (fun R hR => Sv.step (resolvent_sieve hR)) G subset_rfl
  have hsub : elimFamily G x ⊆ G₂ :=
    union_subset ((filter_subset _ _).trans h1) h2
  have h4 := Reach.restrict hsub
  have hr : (readBy G x).card ≤ G.card := card_filter_le _ _
  have hR := (card_resolvents_le G x).trans (Nat.mul_le_mul hr hr)
  have hc := h3.card_le
  rw [mul_one] at h3 hc
  exact (h3.trans h4).mono (by omega)

/-- The one-literal check, when every face that sets `x = c` clashes with `A` off `x` or is
answered by a face of the family inside both. -/
theorem srCheck_const_of_res {H : Finset (Pattern M)} {A : Pattern M} {x : Fin M} {c : Bool}
    (hA : (x, !c) ∈ A.fixed)
    (hH : ∀ P ∈ H, (x, c) ∈ P.fixed → (∃ l ∈ P.fixed, l.1 ≠ x ∧ (l.1, !l.2) ∈ A.fixed) ∨
      ∃ R ∈ H, R.fixed ⊆ A.fixed ∪ P.fixed.filter (fun ib => ib.1 ≠ x)) :
    SRCheck H A (constAt x c) := by
  intro P hP
  rcases mem_insert.mp hP with rfl | hP
  · exact Or.inl (constAt_kills_iff.mpr hA)
  by_cases h1 : (x, !c) ∈ P.fixed
  · exact Or.inl (constAt_kills_iff.mpr h1)
  right
  rw [pull_constAt_eq_filter]
  by_cases h2 : (x, c) ∈ P.fixed
  · rcases hH P hP h2 with ⟨⟨i, d⟩, hl, hix, hneg⟩ | ⟨R, hR, hsub⟩
    · have hmem : (i, d) ∈ A.fixed ∪ P.fixed.filter (fun ib => ib.1 ≠ x) :=
        mem_union_right _ (mem_filter.mpr ⟨hl, hix⟩)
      have hmem' : (i, !d) ∈ A.fixed ∪ P.fixed.filter (fun ib => ib.1 ≠ x) :=
        mem_union_left _ hneg
      cases d
      · exact .clash i hmem' hmem
      · exact .clash i hmem hmem'
    · exact .conflict hR hsub
  · refine .conflict hP fun ib hib => mem_union_right _ (mem_filter.mpr ⟨hib, ?_⟩)
    intro hx
    obtain ⟨i, d⟩ := ib
    simp only at hx
    subst hx
    by_cases hd : d = c
    · exact h2 (hd ▸ hib)
    · have : d = !c := by cases d <;> cases c <;> simp_all
      exact h1 (this ▸ hib)

/-- Adding a set of RAT lines on one literal, each checked against the faces present. -/
theorem add_rat_many {S : Pattern M → LitSubst M → Prop}
    (hS : ∀ (A : Pattern M) (x : Fin M) (c : Bool), S A (constAt x c))
    {base cur : Finset (Pattern M)} {x : Fin M} {c : Bool} :
    ∀ T : Finset (Pattern M), (∀ A ∈ T, (x, !c) ∈ A.fixed) →
      (∀ A ∈ T, ∀ P ∈ cur ∪ T, (x, c) ∈ P.fixed →
        (∃ l ∈ P.fixed, l.1 ≠ x ∧ (l.1, !l.2) ∈ A.fixed) ∨
          ∃ R ∈ cur, R.fixed ⊆ A.fixed ∪ P.fixed.filter (fun ib => ib.1 ≠ x)) →
      ∀ {k : ℕ}, DelChecked S base cur k → DelChecked S base (cur ∪ T) (k + T.card) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _ k h; simpa using h
  | @insert A T hAT ih =>
    intro hT hcond k h
    have h1 := ih (fun B hB => hT B (mem_insert_of_mem hB))
      (fun B hB P hP => hcond B (mem_insert_of_mem hB) P
        (union_subset_union_right (subset_insert _ _) hP)) h
    have hchk : SRCheck (cur ∪ T) A (constAt x c) := by
      refine srCheck_const_of_res (hT A (mem_insert_self _ _)) fun P hP hPx => ?_
      rcases hcond A (mem_insert_self _ _) P
        (union_subset_union_right (subset_insert _ _) hP) hPx with h | ⟨R, hR, hsub⟩
      · exact Or.inl h
      · exact Or.inr ⟨R, mem_union_left _ hR, hsub⟩
    have h2 := DelChecked.subst (constAt x c) (hS _ _ _) h1 hchk
    rw [union_insert, card_insert_of_notMem hAT, ← add_assoc]
    exact h2

/-- **Undoing an elimination, abstractly.** `H` does not read `x`, contains the faces of `G`
that do not read `x`, and answers every pair of faces of `G` on opposite sides of `x` that do
not clash. Then DRAT⁻ reaches `G` from `H`: the faces with `x = 0` are RAT lines on `x`, then
the faces with `x = 1` are RAT lines on `¬x`, then the rest is erased. -/
theorem restore {S : Pattern M → LitSubst M → Prop}
    (hS : ∀ (A : Pattern M) (x : Fin M) (c : Bool), S A (constAt x c))
    {H G : Finset (Pattern M)} {x : Fin M} (hHx : ∀ Q ∈ H, x ∉ Q.support)
    (hsub : ∀ P ∈ G, x ∉ P.support → P ∈ H)
    (hres : ∀ P0 ∈ G, (x, false) ∈ P0.fixed → ∀ P1 ∈ G, (x, true) ∈ P1.fixed →
      (∃ l ∈ P0.fixed, l.1 ≠ x ∧ (l.1, !l.2) ∈ P1.fixed) ∨
        ∃ R ∈ H, R.fixed ⊆ P1.fixed ∪ P0.fixed.filter (fun ib => ib.1 ≠ x)) :
    ∃ k, k ≤ 2 * G.card + H.card ∧ DelChecked S H G k := by
  set G0 := G.filter fun P => (x, false) ∈ P.fixed with hG0
  set G1 := G.filter fun P => (x, true) ∈ P.fixed with hG1
  have hno : ∀ P ∈ H, ∀ b, (x, b) ∉ P.fixed := fun P hP b hb =>
    hHx P hP (mem_support_of_fixed hb)
  have h1 : DelChecked S H (H ∪ G0) (0 + G0.card) := by
    refine add_rat_many (c := true) hS G0 (fun A hA => (mem_filter.mp hA).2) ?_ .start
    intro A _ P hP hPx
    exfalso
    rcases mem_union.mp hP with hP | hP
    · exact hno P hP _ hPx
    · exact P.consistent x ⟨hPx, (mem_filter.mp hP).2⟩
  have h2 : DelChecked S H (H ∪ G0 ∪ G1) (0 + G0.card + G1.card) := by
    refine add_rat_many (c := false) hS G1 (fun A hA => (mem_filter.mp hA).2) ?_ h1
    intro A hA P hP hPx
    obtain ⟨hAG, hAx⟩ := mem_filter.mp hA
    have hPG : P ∈ G := by
      rcases mem_union.mp hP with hP | hP
      · rcases mem_union.mp hP with hP | hP
        · exact absurd hPx (hno P hP _)
        · exact (mem_filter.mp hP).1
      · exact absurd ⟨(mem_filter.mp hP).2, hPx⟩ (P.consistent x)
    rcases hres P hPG hPx A hAG hAx with h | ⟨R, hR, hsub'⟩
    · exact Or.inl h
    · exact Or.inr ⟨R, mem_union_left _ hR, hsub'⟩
  have hGsub : G ⊆ H ∪ G0 ∪ G1 := by
    intro P hP
    by_cases hx : x ∈ P.support
    · obtain ⟨b, hb⟩ := (P.mem_support_iff x).mp hx
      cases b
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hP, hb⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hP, hb⟩)
    · exact mem_union_left _ (mem_union_left _ (hsub P hP hx))
  have h3 := h2.sdiff ((H ∪ G0 ∪ G1) \ G)
  rw [Finset.sdiff_sdiff_eq_self hGsub] at h3
  refine ⟨_, ?_, h3⟩
  have hd : ((H ∪ G0 ∪ G1) \ G).card ≤ H.card := by
    refine card_le_card fun P hP => ?_
    obtain ⟨hP, hPG⟩ := mem_sdiff.mp hP
    rcases mem_union.mp hP with hP | hP
    · rcases mem_union.mp hP with hP | hP
      · exact hP
      · exact absurd (mem_filter.mp hP).1 hPG
    · exact absurd (mem_filter.mp hP).1 hPG
  have h0 : G0.card ≤ G.card := card_filter_le _ _
  have h1' : G1.card ≤ G.card := card_filter_le _ _
  omega

/-- Two faces that do not clash have a common corner. -/
theorem exists_clash_of_not_meets {A Q : Pattern M} (h : ¬ Meets A Q) :
    ∃ l ∈ A.fixed, (l.1, !l.2) ∈ Q.fixed := by
  by_contra hno
  push Not at hno
  have hc : A.Compatible Q := by
    rintro i (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hno (i, true) h1 h2
    · exact hno (i, false) h1 h2
  exact h ⟨(A.unionOfCompatible Q hc).cornerWith fun _ => false,
    (Pattern.covers_unionOfCompatible_iff A Q hc _).mp (Pattern.cornerWith_covers _ _)⟩

/-- **DRAT⁻ undoes a Davis–Putnam elimination, in any larger cube.** -/
theorem restore_elim {n N : ℕ} (e : Fin n ↪ Fin N) (G : Finset (Pattern n)) (x : Fin n) :
    ∃ k, k ≤ 2 * G.card + (elimFamily G x).card ∧
      DelChecked OneLitOrId ((elimFamily G x).image (Pattern.lift e))
        (G.image (Pattern.lift e)) k := by
  have hfix : ∀ (P : Pattern n) (j : Fin n) (b : Bool),
      (e j, b) ∈ (P.lift e).fixed ↔ (j, b) ∈ P.fixed := by
    intro P j b
    constructor
    · intro h
      obtain ⟨⟨j', d⟩, hj, heq⟩ := mem_image.mp h
      simp only [Prod.mk.injEq] at heq
      rw [← e.injective heq.1, ← heq.2]
      exact hj
    · exact fun h => mem_image_of_mem (fun ib : Fin n × Bool => (e ib.1, ib.2)) h
  have hsupp : ∀ (P : Pattern n), e x ∈ (P.lift e).support ↔ x ∈ P.support := by
    intro P
    rw [Pattern.mem_support_iff, Pattern.mem_support_iff]
    exact exists_congr fun b => hfix P x b
  obtain ⟨k, hk, hrun⟩ := restore (S := OneLitOrId) oneLitOrId_const
    (H := (elimFamily G x).image (Pattern.lift e)) (G := G.image (Pattern.lift e)) (x := e x)
    (by
      intro Q hQ
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hQ
      rw [hsupp]
      exact FreeCost.unread_elimFamily (X := ∅) (fun _ _ y hy => absurd hy (notMem_empty y))
        R hR x (mem_insert_self _ _))
    (by
      intro P' hP' hx
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hP'
      rw [hsupp] at hx
      exact mem_image_of_mem _ (mem_union_left _ (mem_filter.mpr ⟨hP, hx⟩)))
    (by
      intro P0' hP0' h0 P1' hP1' h1
      obtain ⟨P0, hP0, rfl⟩ := mem_image.mp hP0'
      obtain ⟨P1, hP1, rfl⟩ := mem_image.mp hP1'
      rw [hfix] at h0 h1
      by_cases hm : Meets (eraseOn {x} P0) (eraseOn {x} P1)
      · right
        refine ⟨_, mem_image_of_mem _ (mem_union_right _ (resolvent_mem hP0 h0 hP1 h1 hm)), ?_⟩
        intro y hy
        obtain ⟨⟨j, d⟩, hjd, rfl⟩ := mem_image.mp hy
        rw [meetFace_fixed hm, mem_union, mem_eraseOn_single, mem_eraseOn_single] at hjd
        rcases hjd with ⟨h, hne⟩ | ⟨h, hne⟩
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ h,
            fun heq => hne (e.injective heq)⟩)
        · exact mem_union_left _ (mem_image_of_mem _ h)
      · left
        obtain ⟨⟨j, d⟩, hl, hl'⟩ := exists_clash_of_not_meets hm
        obtain ⟨hl, hne⟩ := mem_eraseOn_single.mp hl
        obtain ⟨hl', -⟩ := mem_eraseOn_single.mp hl'
        exact ⟨(e j, d), mem_image_of_mem _ hl, fun heq => hne (e.injective heq),
          mem_image_of_mem (fun ib : Fin n × Bool => (e ib.1, ib.2)) hl'⟩)
  exact ⟨k, hk.trans (by
    have h1 : (G.image (Pattern.lift e)).card ≤ G.card := card_image_le
    have h2 : ((elimFamily G x).image (Pattern.lift e)).card ≤ (elimFamily G x).card :=
      card_image_le
    omega), hrun⟩

/-! ### The trivial refutation -/

/-- A face that fixes every variable lies inside a face of an unsatisfiable family. -/
theorem sv_full {F : Finset (Pattern M)} (hF : patternHoles F = ∅) {A : Pattern M}
    (hA : A.support = univ) : Sv F A 1 := by
  set v := A.cornerWith fun _ => false with hv
  have hAv : A.Covers v := A.cornerWith_covers _
  have hcov : ∃ B ∈ F, B.Covers v := by
    by_contra hno
    push Not at hno
    have : v ∈ patternHoles F := mem_patternHoles.mpr hno
    rw [hF] at this
    exact notMem_empty v this
  obtain ⟨B, hB, hBv⟩ := hcov
  refine Sv.step (Or.inl ⟨B, hB, ?_⟩)
  rintro ⟨i, b⟩ hib
  have h1 : v i = b := hBv (i, b) hib
  have h2 := fixed_of_covers hAv (show i ∈ A.support by rw [hA]; exact mem_univ i)
  rwa [h1] at h2

/-- **The trivial refutation.** Every face is written from an unsatisfiable family by at most
`2 ^ (d + 1) − 1` sieve steps, where `d` is the number of variables it leaves free. -/
theorem sv_of_unsat {F : Finset (Pattern M)} (hF : patternHoles F = ∅) :
    ∀ (d : ℕ) (A : Pattern M), M ≤ A.width + d → Sv F A (2 ^ (d + 1) - 1) := by
  intro d
  induction d with
  | zero =>
    intro A hA
    have hfull : A.support = univ := by
      apply eq_univ_of_card
      rw [A.card_support_eq_width, Fintype.card_fin]
      have := A.width_le
      omega
    simpa using sv_full hF hfull
  | succ d ih =>
    intro A hA
    by_cases hfull : A.support = univ
    · exact (sv_full hF hfull).mono subset_rfl (by
        have := Nat.one_le_two_pow (n := d + 1 + 1)
        omega)
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ A.support := by
        by_contra hno
        push Not at hno
        exact hfull (eq_univ_of_forall hno)
      have hfree : A.Free i :=
        ⟨fun h => hi (mem_support_of_fixed h), fun h => hi (mem_support_of_fixed h)⟩
      have hw : ∀ b, (A.assign i b hfree).width = A.width + 1 := by
        intro b
        unfold Pattern.width Pattern.assign
        exact card_insert_of_notMem fun h => hi (mem_support_of_fixed h)
      have h0 := ih (A.assign i false hfree) (by rw [hw]; omega)
      have h1 := ih (A.assign i true hfree) (by rw [hw]; omega)
      have h2 : Sv (insert (A.assign i true hfree) (insert (A.assign i false hfree) F)) A 1 :=
        Sv.split i false
          ⟨_, mem_insert_of_mem (mem_insert_self _ _), fun v hv hvi =>
            (A.assign_covers_iff i false hfree v).mpr ⟨hv, hvi⟩⟩
          ⟨_, mem_insert_self _ _, fun v hv hvi =>
            (A.assign_covers_iff i true hfree v).mpr ⟨hv, by simpa using hvi⟩⟩
      refine (h0.andThen ((h1.mono (subset_insert _ _) le_rfl).andThen h2)).mono subset_rfl ?_
      have := Nat.one_le_two_pow (n := d + 1)
      rw [pow_succ 2 (d + 1)]
      omega

/-! ### From a DRAT⁻ simulation of ER to an in-place simulation in the own cube -/

/-- One Davis–Putnam elimination at most squares the family: `s ↦ s + s²`. -/
def sq1 (s : ℕ) : ℕ := s + s * s

theorem sq1_mono {s s' : ℕ} (h : s ≤ s') : sq1 s ≤ sq1 s' :=
  Nat.add_le_add h (Nat.mul_le_mul h h)

/-- The bound of `nameElim_of_dratSimulatesER`. -/
def nePoly (x : ℕ) : ℕ := x + 4 * x * x + 1000 * (x + 1) ^ 4

theorem nePoly_mono {x x' : ℕ} (h : x ≤ x') : nePoly x ≤ nePoly x' := by
  unfold nePoly
  gcongr

theorem ratCost_mono₂ {M M' h h' : ℕ} (hM : M ≤ M') (hh : h ≤ h') :
    ratCost M h ≤ ratCost M' h' := by
  unfold ratCost
  gcongr

/-- The number of DRAT⁻ steps for the reduct, as a function of `x = N + |F| + size`. -/
def ipK (q : ℕ → ℕ) (x : ℕ) : ℕ := q (nePoly (2 * x + 3 * sq1 x + 2 * sq1 (sq1 x)))

/-- **The bound of the in-place simulation**, from the bound `q` of the DRAT⁻ simulation. It
is a polynomial when `q` is (`polyBound_ipBound`). -/
def ipBound (q : ℕ → ℕ) (x : ℕ) : ℕ :=
  3 + (x * x * 2 + x) + (sq1 x * sq1 x * 2 + sq1 x) +
    ipK q x * ratCost x (sq1 (sq1 x) + ipK q x)

/-- **If DRAT⁻ polynomially simulates ER, then in-place ER in the own cube polynomially
simulates ER.** With a monotone bound `q` for the first, `ipBound q` bounds the second. -/
theorem extSpaceSim_of_dratSimulatesER {q : ℕ → ℕ} (hmono : Monotone q)
    (hq : DRATSimulatesER q) : ERSpace.ExtSpaceSim (ipBound q) := by
  intro n N h F L hL
  obtain ⟨G0, k0, hG0, he0, -⟩ := hq n N h F L hL
  have hF : patternHoles F = ∅ := hG0.sound he0
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- at most one variable: the trivial refutation
    obtain ⟨G', -, hmem, j, hj, hrun⟩ :=
      sv_of_unsat hF n (Pattern.empty n) (by omega) F subset_rfl
    refine ⟨G', j, hrun, hmem, hj.trans ?_⟩
    have h2 : 2 ^ (n + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold ipBound
    omega
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have h2 : n' ≤ n' + 2 := Nat.le_add_right n' 2
  set x : Fin (n' + 2) := ⟨n' + 1, by omega⟩ with hx
  set y : Fin (n' + 2) := ⟨n', by omega⟩ with hy
  set E1 := elimFamily F x with hE1
  set E2 := elimFamily E1 y with hE2
  have hun1 : FreeCost.Unread E1 {x} :=
    FreeCost.unread_elimFamily (X := ∅) (fun _ _ z hz => absurd hz (notMem_empty z))
  have hun2 : FreeCost.Unread E2 {y, x} := FreeCost.unread_elimFamily hun1
  set F'' : Finset (Pattern n') := E2.image (Pattern.pullAlong (cubeEmb h2)) with hF''
  have hlift : F''.image (Pattern.lift (cubeEmb h2)) = E2 := by
    rw [hF'', image_image]
    conv_rhs => rw [← image_id (s := E2)]
    refine image_congr fun Q hQ => ?_
    refine ExtSpaceVar.lift_pull fun i hi => ?_
    have hix : i ≠ x := fun hh => hun2 Q hQ x (by simp) (hh ▸ hi)
    have hiy : i ≠ y := fun hh => hun2 Q hQ y (by simp) (hh ▸ hi)
    have hlt : i.val < n' := by
      have h1 : i.val ≠ n' + 1 := fun hh => hix (Fin.ext hh)
      have h3 : i.val ≠ n' := fun hh => hiy (Fin.ext hh)
      have := i.isLt
      omega
    exact ⟨⟨i.val, hlt⟩, Fin.ext (by simp [cubeEmb])⟩
  -- ER, hence DRAT⁻ on the `N`-cube, refutes the reduct
  obtain ⟨r1, hr1, hres1⟩ : ∃ k, k ≤ 2 * F.card + E1.card ∧
      DelChecked OneLitOrId (E1.image (Pattern.lift (cubeEmb h)))
        (F.image (Pattern.lift (cubeEmb h))) k := restore_elim (cubeEmb h) F x
  obtain ⟨r2, hr2, hres2⟩ : ∃ k, k ≤ 2 * E1.card + E2.card ∧
      DelChecked OneLitOrId (E2.image (Pattern.lift (cubeEmb h)))
        (E1.image (Pattern.lift (cubeEmb h))) k := restore_elim (cubeEmb h) E1 y
  obtain ⟨G1, k1, hG1, he1, hk1⟩ := erRefutes_dratMinus hL
  have hD : DelChecked OneLitOrId (E2.image (Pattern.lift (cubeEmb h))) G1 (r2 + r1 + k1) :=
    (hres2.trans hres1).trans hG1
  rw [← hlift, image_lift_lift h2 h] at hD
  obtain ⟨G', k', hG', he', hk'⟩ :=
    nameElim_of_dratSimulatesER hmono hq n' N (h2.trans h) F'' G1 _ hD he1
  -- replay on `n' + 2` variables
  obtain ⟨G3, k3, hG3, he3, hk3⟩ := erLive_of_dratMinus hG' he'
  rw [hlift] at hG3
  obtain ⟨j, hj, hrun⟩ : Reach F E2
      (F.card * F.card * 2 + F.card + (E1.card * E1.card * 2 + E1.card)) :=
    (elim_reach F x).trans (elim_reach E1 y)
  refine ⟨G3, j + k3, erLive_trans hrun hG3, he3, ?_⟩
  -- arithmetic
  set X := N + F.card + faceERSize L with hX
  have hs1 : E1.card ≤ sq1 X :=
    (FreeCost.card_elimFamily_le F x).trans (sq1_mono (s := F.card) (by omega))
  have hs2 : E2.card ≤ sq1 (sq1 X) :=
    (FreeCost.card_elimFamily_le E1 y).trans (sq1_mono hs1)
  have hF''c : F''.card ≤ sq1 (sq1 X) := card_image_le.trans hs2
  have hFX : F.card ≤ X := by omega
  have hk'K : k' ≤ ipK q X := by
    refine hk'.trans (hmono (nePoly_mono ?_))
    omega
  have hrc : ratCost (n' + 2) (F''.card + k') ≤ ratCost X (sq1 (sq1 X) + ipK q X) :=
    ratCost_mono₂ (by omega) (Nat.add_le_add hF''c hk'K)
  have hprod := Nat.mul_le_mul hk'K hrc
  have hc1 : F.card * F.card * 2 + F.card ≤ X * X * 2 + X := by gcongr
  have hc2 : E1.card * E1.card * 2 + E1.card ≤ sq1 X * sq1 X * 2 + sq1 X := by gcongr
  unfold ipBound
  omega

/-! ### Polynomial bounds, and the equivalence -/

theorem polyBound_const (c : ℕ) : PolyBound fun _ => c :=
  ⟨c, 0, fun _ => by simp⟩

theorem polyBound_id : PolyBound fun x => x :=
  ⟨1, 1, fun x => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f x + g x := by
  obtain ⟨C, k, hC⟩ := hf
  obtain ⟨D, l, hD⟩ := hg
  refine ⟨C + D, k + l, fun x => ?_⟩
  have h1 : (x + 1) ^ k ≤ (x + 1) ^ (k + l) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (x + 1) ^ l ≤ (x + 1) ^ (k + l) := Nat.pow_le_pow_right (by omega) (by omega)
  calc f x + g x ≤ C * (x + 1) ^ k + D * (x + 1) ^ l := Nat.add_le_add (hC x) (hD x)
    _ ≤ C * (x + 1) ^ (k + l) + D * (x + 1) ^ (k + l) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (C + D) * (x + 1) ^ (k + l) := by ring

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f x * g x := by
  obtain ⟨C, k, hC⟩ := hf
  obtain ⟨D, l, hD⟩ := hg
  refine ⟨C * D, k + l, fun x => ?_⟩
  calc f x * g x ≤ (C * (x + 1) ^ k) * (D * (x + 1) ^ l) := Nat.mul_le_mul (hC x) (hD x)
    _ = C * D * (x + 1) ^ (k + l) := by ring

theorem polyBound_comp {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f (g x) := by
  obtain ⟨C, k, hC⟩ := hf
  obtain ⟨D, l, hD⟩ := hg
  refine ⟨C * (D + 1) ^ k, l * k, fun x => ?_⟩
  have h1 : g x + 1 ≤ (D + 1) * (x + 1) ^ l := by
    have := hD x
    have hpos : 1 ≤ (x + 1) ^ l := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc f (g x) ≤ C * (g x + 1) ^ k := hC _
    _ ≤ C * ((D + 1) * (x + 1) ^ l) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k)
    _ = C * (D + 1) ^ k * (x + 1) ^ (l * k) := by rw [mul_pow, ← pow_mul, mul_assoc]

theorem polyBound_mono {f g : ℕ → ℕ} (hg : PolyBound g) (h : ∀ x, f x ≤ g x) : PolyBound f := by
  obtain ⟨C, k, hC⟩ := hg
  exact ⟨C, k, fun x => (h x).trans (hC x)⟩

theorem polyBound_sq1 : PolyBound sq1 :=
  polyBound_add polyBound_id (polyBound_mul polyBound_id polyBound_id)

theorem polyBound_nePoly : PolyBound nePoly := by
  have h1 : PolyBound fun x : ℕ => x + 1 := polyBound_add polyBound_id (polyBound_const 1)
  have h4 : PolyBound fun x : ℕ => (x + 1) ^ 4 := by
    refine polyBound_mono (polyBound_mul (polyBound_mul h1 h1) (polyBound_mul h1 h1))
      fun x => le_of_eq ?_
    ring
  exact polyBound_add (polyBound_add polyBound_id
    (polyBound_mul (polyBound_mul (polyBound_const 4) polyBound_id) polyBound_id))
    (polyBound_mul (polyBound_const 1000) h4)

theorem polyBound_ratCost {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => ratCost (f x) (g x) := by
  unfold ratCost
  have c := polyBound_const
  exact polyBound_add
    (polyBound_mul (polyBound_add hf (c 1))
      (polyBound_add (polyBound_add hg (polyBound_mul (c 3) hf)) (c 20)))
    (polyBound_add (polyBound_add (polyBound_add
      (polyBound_mul (polyBound_mul (polyBound_add hg (c 1))
        (polyBound_add (polyBound_mul (c 2) hf) (c 4))) (c 2))
      (polyBound_mul (c 4) hg)) hf) (c 24))

/-- **Polynomial bounds stay polynomial.** -/
theorem polyBound_ipBound {q : ℕ → ℕ} (hq : PolyBound q) : PolyBound (ipBound q) := by
  have c := polyBound_const
  have hs := polyBound_sq1
  have hss : PolyBound fun x => sq1 (sq1 x) := polyBound_comp hs hs
  have hK : PolyBound (ipK q) := by
    unfold ipK
    exact polyBound_comp hq (polyBound_comp polyBound_nePoly
      (polyBound_add (polyBound_add (polyBound_mul (c 2) polyBound_id)
        (polyBound_mul (c 3) hs)) (polyBound_mul (c 2) hss)))
  unfold ipBound
  exact polyBound_add (polyBound_add (polyBound_add (c 3)
    (polyBound_add (polyBound_mul (polyBound_mul polyBound_id polyBound_id) (c 2))
      polyBound_id))
    (polyBound_add (polyBound_mul (polyBound_mul hs hs) (c 2)) hs))
    (polyBound_mul hK (polyBound_ratCost polyBound_id (polyBound_add hss hK)))

/-! ### The sandwich for one formula -/

end InPlaceER

end Redundancy
