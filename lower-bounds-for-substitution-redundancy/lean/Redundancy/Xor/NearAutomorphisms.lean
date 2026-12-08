import Redundancy.Xor.InertSubstitutions
import Redundancy.Xor.PRMiddleWidth

/-!
# Near-automorphisms

Local freeness for any three far variables, and rigidity for every witness that is not inert outside
a small ball at the restriction. Used for Theorem 1.
-/

/-! ## Far blankets with a thin pull-back

Fix a relative expander `ρ` and a line `A` in the expansion family, and the
closure `G` of `supp ρ ∪ supp A`. Let `Fix = supp ρ ∪ supp A ∪ vars G` and let
`X = ball 42 Fix` (radius `6c`, `c = 7`): this is `nearSet T ρ A c R`.

* `relMem_extend_far_gen` (**local freeness for any `y` far variables**). A consistent setting
  `x` of at most `y` variables, all outside `ball (2cy) Fix`, extends `A` inside the expansion
  family, provided no nonempty set of fewer than `2cy` constraints has its whole boundary among
  the variables of `x`. (`relMem_extend_far` is `y = 2` for two variables of one
  constraint; the proof is the same peeling argument.)
* `onto_or_localCore`. If the pull-back of a blanket of `u` covers all three variables of a
  constraint `u'`, then either it contains a blanket of `u'` (`σ` maps `u` onto `u'` with the
  right charge), or `σ` has the local core `({u'}, vars u')` of size three (mischarged image).
* `NearInert T r X σ`: every system blanket whose pull-back avoids `X` is killed, or pulls back to
  a contradictory set, or onto (a superset of) a system blanket, or onto a set of at most three
  variables that contains the whole boundary of some set of `2 ≤ |K| < r` constraints (a
  *virtual* constraint). `Inert T σ → NearInert T r X σ` for all `r`, `X`.
* `relRigidConclusion_of_not_nearInert` (**the deterministic route**). At every relative
  expander and every line `A` of the expansion family (with `3|A| + 3 ≤ k`), every witness with
  no local core of size `≤ 3` that is **not** `NearInert` outside `nearSet` gives the rigidity
  conclusion. A far blanket that is not killed, not contradictory, not onto a blanket and not
  onto a virtual constraint has a pull-back of at most three variables with no small boundary
  inside it, and local freeness puts `A ∪ pull` in the family. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Local freeness for any few far variables -/

/-- **Local freeness for `y` far variables.** Let `G` be a closure for `supp ρ ∪ supp A` (as
`hGmax`), `Fix = supp ρ ∪ supp A ∪ vars G`. A consistent setting `x` of at most `y` variables
avoiding `ball (2cy) Fix`, such that no nonempty set of fewer than `2cy` constraints has its
boundary among the variables of `x`, extends `A` inside the expansion family. -/
theorem relMem_extend_far_gen {T : ParityBoard n ι} {ρ A : Pattern n} {R c k y : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A) {G : Finset ι}
    (hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + y) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card)
    (hGk : G.card + c * (A.width + y) ≤ c * k)
    {x : Finset (Fin n × Bool)} (hxy : (litVars x).card ≤ y)
    (hfar : Disjoint (litVars x)
      (ball T (2 * c * y) (ρ.support ∪ A.support ∪ G.biUnion (vars T))))
    (hY : ∀ K : Finset ι, K.Nonempty → K.card < 2 * c * y → ¬ bdry T K ⊆ litVars x)
    {v₀ : Vertex n} (hxv : ∀ ib ∈ x, v₀ ib.1 = ib.2) (hkx : A.width + y ≤ k) :
    ∃ β : Pattern n, RelMem T ρ c k β ∧ A.fixed ∪ x ⊆ β.fixed := by
  classical
  set Fix := ρ.support ∪ A.support ∪ G.biUnion (vars T) with hFix
  set Y := litVars x with hY'
  have hYb : Disjoint Y (ball T (2 * c * y) Fix) := hfar
  have hYF : Disjoint Y Fix := disjoint_of_subset_right (subset_ball T Fix _) hYb
  have hAF : A.support ⊆ Fix := fun i hi => mem_union_left _ (mem_union_right _ hi)
  have hρF : ρ.support ⊆ Fix := fun i hi => mem_union_left _ (mem_union_left _ hi)
  have hGF : G.biUnion (vars T) ⊆ Fix := subset_union_right
  have hmemY : ∀ ib ∈ x, ib.1 ∈ Y := fun ib hib => mem_image.mpr ⟨ib, hib, rfl⟩
  have hxc : x.card = Y.card := by
    refine (card_image_of_injOn ?_).symm
    rintro ⟨i, b⟩ hib ⟨j, b'⟩ hjb' (hij : i = j)
    subst hij
    have h1 := hxv _ hib
    have h2 := hxv _ hjb'
    simp only at h1 h2
    rw [h1] at h2
    rw [h2]
  have hcons : ∀ i : Fin n, ¬ ((i, true) ∈ A.fixed ∪ x ∧ (i, false) ∈ A.fixed ∪ x) := by
    rintro i ⟨h1, h2⟩
    rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
    · exact A.consistent i ⟨h1, h2⟩
    · exact disjoint_left.mp hYF (hmemY _ h2) (hAF ((Pattern.mem_support_iff _ _).mpr ⟨_, h1⟩))
    · exact disjoint_left.mp hYF (hmemY _ h1) (hAF ((Pattern.mem_support_iff _ _).mpr ⟨_, h2⟩))
    · have e1 := hxv _ h1
      have e2 := hxv _ h2
      simp only at e1 e2
      rw [e1] at e2
      exact Bool.noConfusion e2
  let β : Pattern n := ⟨A.fixed ∪ x, hcons⟩
  refine ⟨β, ⟨?_, fun E hE => ?_⟩, subset_rfl⟩
  · change (A.fixed ∪ x).card ≤ k
    have := card_union_le A.fixed x
    unfold Pattern.width at hkx
    omega
  by_contra hno
  change ¬ Sat T E ((A.fixed ∪ x) ∪ ρ.fixed) at hno
  obtain ⟨E', hE'E, hE', hE'c⟩ := small_core hR (hE.trans hk) subset_union_right hno
  have hE'w : E'.card ≤ c * (A.width + y) := by
    have := litVars_union_sdiff_card_le A ρ x
    rw [← hY'] at this
    exact hE'c.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨v, hv, hvE⟩ := hA.2 (E' ∪ G) ((card_union_le _ _).trans (by omega))
  set v₁ : Vertex n := fun p => if p ∈ Y then v₀ p else v p with hv₁
  set F := (E' \ G).filter fun u => ¬ Settled T ρ u with hFdef
  have hpeel : ∀ K ⊆ F, K.Nonempty → ∃ p ∈ bdry T K, p ∉ Fix ∪ Y := by
    intro K hKF hKne
    by_contra hall
    push Not at hall
    have hKs : ∀ u ∈ K, ¬ Settled T ρ u := fun u hu => (mem_filter.mp (hKF hu)).2
    have hKE : K ⊆ E' := hKF.trans ((filter_subset _ _).trans sdiff_subset)
    have hKG : Disjoint K G := disjoint_left.mpr fun u hu huG =>
      (mem_sdiff.mp (mem_filter.mp (hKF hu)).1).2 huG
    have hlt := hGmax K hKs hKG hKne ((card_le_card hKE).trans hE'w)
    have hsubY : bdry T K \ Fix ⊆ Y := by
      intro p hp
      rcases mem_union.mp (hall p (mem_sdiff.mp hp).1) with h | h
      · exact absurd h (mem_sdiff.mp hp).2
      · exact h
    have hKy : K.card < 2 * c * y := by
      have h1 := Nat.mul_le_mul_left (2 * c) ((card_le_card hsubY).trans hxy)
      omega
    obtain ⟨j, hj, hsplit⟩ := exists_ball_split T Fix K
    set K₁ := K.filter fun u => ¬ Disjoint (vars T u) (ball T j Fix)
    set K₂ := K.filter fun u => Disjoint (vars T u) (ball T j Fix)
    have hK12 : K₁ ∪ K₂ = K := by
      ext u
      simp only [K₁, K₂, mem_union, mem_filter]
      tauto
    rcases K₂.eq_empty_or_nonempty with h2 | h2
    · have hin : ∀ u ∈ K, vars T u ⊆ ball T (2 * c * y) Fix := by
        intro u hu
        have hu1 : ¬ Disjoint (vars T u) (ball T j Fix) := by
          intro hd
          have : u ∈ K₂ := mem_filter.mpr ⟨hu, hd⟩
          rw [h2] at this
          exact absurd this (notMem_empty _)
        exact (vars_subset_ballStep hu1).trans (ball_mono (i := j + 1) (by omega))
      have hnone : bdry T K \ Fix = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨u, hu, hpu⟩ := mem_biUnion.mp (bdry_subset_biUnion T K (mem_sdiff.mp hp).1)
        exact disjoint_left.mp hYb (hsubY hp) (hin u hu hpu)
      rw [hnone, card_empty, mul_zero] at hlt
      omega
    · have hd : ∀ u ∈ K₁, ∀ u' ∈ K₂, Disjoint (vars T u) (vars T u') := by
        intro u hu u' hu'
        exact hsplit u (mem_filter.mp hu).1 u' (mem_filter.mp hu').1 (mem_filter.mp hu).2
          (mem_filter.mp hu').2
      have hb2 : bdry T K₂ ⊆ Y := by
        intro p hp
        have hpK : p ∈ bdry T K := hK12 ▸ bdry_subset_of_varDisjoint hd hp
        obtain ⟨u', hu', hpu'⟩ := mem_biUnion.mp (bdry_subset_biUnion T K₂ hp)
        have hpF : p ∉ Fix := fun h => disjoint_left.mp (mem_filter.mp hu').2 hpu'
          (subset_ball T Fix j h)
        exact hsubY (mem_sdiff.mpr ⟨hpK, hpF⟩)
      exact hY K₂ h2 ((card_filter_le _ _).trans_lt hKy) hb2
  obtain ⟨v', hv'P, hv'F⟩ := exists_sat_of_peel T (Fix ∪ Y) v₁ F hpeel
  have hv'v : ∀ p ∈ Fix, v' p = v p := by
    intro p hp
    rw [hv'P p (mem_union_left _ hp), hv₁]
    simp only
    rw [if_neg (fun h => disjoint_left.mp hYF h hp)]
  have hv'ρ : ρ.Covers v' := fun ib hib => by
    rw [hv'v _ (hρF ((Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩))]
    exact hv ib (mem_union_right _ hib)
  apply hE'
  refine ⟨v', fun ib hib => ?_, fun u hu => ?_⟩
  · rcases mem_union.mp hib with h | h
    · rcases mem_union.mp h with h | h
      · rw [hv'v _ (hAF ((Pattern.mem_support_iff _ _).mpr ⟨_, h⟩))]
        exact hv ib (mem_union_left _ h)
      · rw [hv'P _ (mem_union_right _ (hmemY _ h)), hv₁]
        simp only
        rw [if_pos (hmemY _ h)]
        exact hxv ib h
    · exact hv'ρ ib h
  · by_cases huG : u ∈ G
    · rw [NearAutomorphism.violated_congr (fun p hp => hv'v p (hGF (mem_biUnion.mpr ⟨u, huG, hp⟩)))]
      exact hvE u (mem_union_right _ huG)
    · by_cases hS : Settled T ρ u
      · exact hS v' hv'ρ
      · exact hv'F u (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu, huG⟩, hS⟩)

/-! ### Pull-backs of a blanket -/

omit [Fintype ι] [DecidableEq ι] in
/-- The boundary of a single constraint is its three variables. -/
theorem bdry_singleton (T : ParityBoard n ι) (u : ι) : bdry T {u} = vars T u := by
  ext p
  simp only [bdry, mem_filter, mem_univ, true_and]
  rw [filter_singleton]
  split_ifs with h <;> simp [h]

/-- A set of settings that is not contradictory holds at some corner. -/
theorem exists_vertex_of_not_contra {s : Finset (Fin n × Bool)} (h : ¬ Contra s) :
    ∃ v₀ : Vertex n, ∀ ib ∈ s, v₀ ib.1 = ib.2 := by
  classical
  refine ⟨fun i => decide ((i, true) ∈ s), fun ib hib => ?_⟩
  obtain ⟨i, b⟩ := ib
  cases b
  · simp only [decide_eq_false_iff_not]
    exact fun ht => h ⟨i, ht, hib⟩
  · simpa using hib

/-- The variables of a pull-back are sources of the pulled variables. -/
theorem litVars_pull_subset (σ : LitSubst n) (s : Finset (Fin n × Bool)) :
    litVars (σ.pull s) ⊆ sources σ (litVars s) := by
  intro q hq
  obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hq
  obtain ⟨ib, hib, hlit⟩ := mem_biUnion.mp hjb
  exact mem_biUnion.mpr ⟨ib.1, mem_image.mpr ⟨ib, hib, rfl⟩, src_of_mem_litPull hlit⟩

omit [DecidableEq ι] in
/-- A system blanket sets three variables. -/
theorem card_fixed_le_three_of_board {T : ParityBoard n ι} {Q : Pattern n} (hQ : Q ∈ board T) :
    Q.fixed.card ≤ 3 := by
  obtain ⟨u, B, -, rfl⟩ := mem_board.mp hQ
  exact card_le_three

omit [DecidableEq ι] in
/-- **The pull-back of a system blanket reads at most three variables.** -/
theorem card_litVars_pull_le {T : ParityBoard n ι} {Q : Pattern n} (hQ : Q ∈ board T)
    (σ : LitSubst n) : (litVars (σ.pull Q.fixed)).card ≤ 3 := by
  classical
  refine (card_le_card (litVars_pull_subset σ Q.fixed)).trans ((card_sources_le _ _).trans ?_)
  exact card_image_le.trans (card_fixed_le_three_of_board hQ)

/-- The parity of three distinct points does not depend on their order. -/
theorem xor3_perm {α : Type*} [DecidableEq α] (g : α → Bool) {a b c a' b' c' : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a' ∈ ({a, b, c} : Finset α))
    (hb : b' ∈ ({a, b, c} : Finset α)) (hc : c' ∈ ({a, b, c} : Finset α)) (hab' : a' ≠ b')
    (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ((g a' ^^ g b') ^^ g c') = ((g a ^^ g b) ^^ g c) := by
  simp only [mem_insert, mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab' | exact absurd rfl hac' | exact absurd rfl hbc'
    | (cases g a' <;> cases g b' <;> cases g c' <;> rfl)

omit [DecidableEq ι] in
/-- **Onto a constraint, or a mischarged image.** If the pull-back of a blanket of `u` covers
the three variables of `u'`, either it contains a blanket of `u'`, or `({u'}, vars u')` is a local
core of `σ` (so `σ` has a local core of size three). -/
theorem onto_or_localCore {T : ParityBoard n ι} {σ : LitSubst n} {Q : Pattern n}
    (hQ : Q ∈ board T) {u' : ι} (hsub : vars T u' ⊆ litVars (σ.pull Q.fixed)) :
    (∃ Q' ∈ board T, Q'.fixed ⊆ σ.pull Q.fixed) ∨ LocalCoreAtMost T 3 σ := by
  classical
  obtain ⟨u, B, hB, rfl⟩ := mem_board.mp hQ
  obtain ⟨hBi, hBj, hBk, hBc⟩ := mem_group.mp hB
  have hlv : litVars B.toPattern.fixed = {B.i, B.j, B.k} := by
    simp [litVars, Blocker.toPattern, image_insert]
  have hsrc : vars T u' ⊆ srcVar (σ B.i) ∪ (srcVar (σ B.j) ∪ srcVar (σ B.k)) := by
    refine hsub.trans ((litVars_pull_subset σ _).trans ?_)
    rw [hlv]
    simp [sources, biUnion_insert]
  have h3 : 3 ≤ (srcVar (σ B.i) ∪ (srcVar (σ B.j) ∪ srcVar (σ B.k))).card := by
    have := card_le_card hsrc
    rwa [card_vars] at this
  have hle1 : ∀ e : Bool ⊕ (Fin n × Bool), (srcVar e).card ≤ 1 := by
    intro e; cases e <;> simp [srcVar]
  have hcu := card_union_le (srcVar (σ B.i)) (srcVar (σ B.j) ∪ srcVar (σ B.k))
  have hcu' := card_union_le (srcVar (σ B.j)) (srcVar (σ B.k))
  have hi1 := hle1 (σ B.i)
  have hj1 := hle1 (σ B.j)
  have hk1 := hle1 (σ B.k)
  have hall1 : (srcVar (σ B.i)).card = 1 ∧ (srcVar (σ B.j)).card = 1 ∧
      (srcVar (σ B.k)).card = 1 := by omega
  have hinr : ∀ e : Bool ⊕ (Fin n × Bool), (srcVar e).card = 1 → ∃ p, e = .inr p := by
    intro e; cases e <;> simp [srcVar]
  obtain ⟨⟨a, f₁⟩, h1⟩ := hinr _ hall1.1
  obtain ⟨⟨b, f₂⟩, h2⟩ := hinr _ hall1.2.1
  obtain ⟨⟨c, f₃⟩, h3'⟩ := hinr _ hall1.2.2
  rw [h1, h2, h3'] at hsrc h3
  simp only [srcVar] at hsrc h3
  have hab : a ≠ b := by
    rintro rfl
    have h4 := card_le_card (show ({a} ∪ ({a} ∪ {c}) : Finset (Fin n)) ⊆ {a, c} by
      intro x; simp only [mem_union, mem_singleton, mem_insert]; tauto)
    have := card_le_two (a := a) (b := c)
    omega
  have hac : a ≠ c := by
    rintro rfl
    have h4 := card_le_card (show ({a} ∪ ({b} ∪ {a}) : Finset (Fin n)) ⊆ {a, b} by
      intro x; simp only [mem_union, mem_singleton, mem_insert]; tauto)
    have := card_le_two (a := a) (b := b)
    omega
  have hbc : b ≠ c := by
    rintro rfl
    have h4 := card_le_card (show ({a} ∪ ({b} ∪ {b}) : Finset (Fin n)) ⊆ {a, b} by
      intro x; simp only [mem_union, mem_singleton, mem_insert]; tauto)
    have := card_le_two (a := a) (b := b)
    omega
  have habc : vars T u' ⊆ {a, b, c} := by
    intro q hq
    have := hsrc hq
    simp only [mem_union, mem_singleton] at this
    simp only [mem_insert, mem_singleton]
    tauto
  have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have heq : vars T u' = {a, b, c} :=
    eq_of_subset_of_card_le habc (by rw [hcard3, card_vars])
  have hiu : T.i u' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ i_mem_vars T u'
  have hju : T.j u' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ j_mem_vars T u'
  have hku : T.k u' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ k_mem_vars T u'
  set val : Fin n → Bool := fun x =>
    if x = a then (B.bi ^^ f₁) else if x = b then (B.bj ^^ f₂) else (B.bk ^^ f₃) with hval
  have hpa : (a, val a) ∈ σ.pull B.toPattern.fixed := by
    rw [hval]; simp only
    exact LitSubst.mem_pull (by simp [Blocker.toPattern]) h1
  have hpb : (b, val b) ∈ σ.pull B.toPattern.fixed := by
    rw [hval]; simp only [if_neg (Ne.symm hab)]
    exact LitSubst.mem_pull (by simp [Blocker.toPattern]) h2
  have hpc : (c, val c) ∈ σ.pull B.toPattern.fixed := by
    rw [hval]; simp only [if_neg (Ne.symm hac), if_neg (Ne.symm hbc)]
    exact LitSubst.mem_pull (by simp [Blocker.toPattern]) h3'
  have hpall : ∀ x ∈ ({a, b, c} : Finset (Fin n)), (x, val x) ∈ σ.pull B.toPattern.fixed := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hpa
    · exact hpb
    · exact hpc
  have hva : val a = (B.bi ^^ f₁) := by simp [hval]
  have hvb : val b = (B.bj ^^ f₂) := by simp [hval, Ne.symm hab]
  have hvc : val c = (B.bk ^^ f₃) := by simp [hval, Ne.symm hac, Ne.symm hbc]
  have hperm : ∀ g : Fin n → Bool,
      ((g (T.i u') ^^ g (T.j u')) ^^ g (T.k u')) = ((g a ^^ g b) ^^ g c) := fun g =>
    xor3_perm g hab hac hbc hiu hju hku (T.hij u') (T.hik u') (T.hjk u')
  by_cases hπ : ((val (T.i u') ^^ val (T.j u')) ^^ val (T.k u')) = T.charge u'
  · left
    let B' : Blocker n := ⟨T.i u', T.j u', T.k u', T.hij u', T.hik u', T.hjk u',
      val (T.i u'), val (T.j u'), val (T.k u')⟩
    have hB' : B' ∈ T.group u' := mem_group.mpr ⟨rfl, rfl, rfl, hπ⟩
    refine ⟨B'.toPattern, mem_board.mpr ⟨u', B', hB', rfl⟩, fun ib hib => ?_⟩
    simp only [Blocker.toPattern, B', mem_insert, mem_singleton] at hib
    rcases hib with rfl | rfl | rfl
    · exact hpall _ hiu
    · exact hpall _ hju
    · exact hpall _ hku
  · right
    refine ⟨{u'}, vars T u', ⟨by simp, fun v hv => ⟨u, ?_, fun p hp => ?_⟩⟩, by rw [card_vars]⟩
    · have hv' := hv u' (mem_singleton_self u')
      rw [mem_violated] at hv'
      rw [mem_violated, ← hBi, ← hBj, ← hBk]
      simp only [LitSubst.apply, h1, h2, h3', LitSubst.eval]
      rw [hperm v] at hv'
      rw [hperm val, hva, hvb, hvc] at hπ
      rw [← hBc]
      revert hv' hπ
      cases v a <;> cases v b <;> cases v c <;> cases f₁ <;> cases f₂ <;> cases f₃ <;>
        cases B.bi <;> cases B.bj <;> cases B.bk <;> cases T.charge u' <;> decide
    · rw [heq]
      rcases vars_cases hp with rfl | rfl | rfl
      · rw [← hBi, h1]; simp [srcVar]
      · rw [← hBj, h2]; simp [srcVar]
      · rw [← hBk, h3']; simp [srcVar]

/-! ### Inert outside a set, and the deterministic route -/

/-- **Inert outside `X`, up to virtual constraints.** Every system blanket whose pull-back avoids
`X` is killed, pulls back to a contradictory set, onto a superset of a system blanket, or onto a
set of variables containing the whole boundary of some set of `2 ≤ |K| < r` constraints. -/
def NearInert (T : ParityBoard n ι) (r : ℕ) (X : Finset (Fin n)) (σ : LitSubst n) : Prop :=
  ∀ Q ∈ board T, Disjoint (litVars (σ.pull Q.fixed)) X →
    σ.Kills Q.fixed ∨ Contra (σ.pull Q.fixed) ∨ (∃ Q' ∈ board T, Q'.fixed ⊆ σ.pull Q.fixed) ∨
      ∃ K : Finset ι, 2 ≤ K.card ∧ K.card < r ∧ bdry T K ⊆ litVars (σ.pull Q.fixed)

/-- A fixed largest candidate closure for `Z`. -/
noncomputable def closureOf (T : ParityBoard n ι) (ρ : Pattern n) (Z : Finset (Fin n))
    (c R : ℕ) : Finset ι :=
  Classical.choose (exists_closure T ρ Z c R)

omit [DecidableEq ι] in
theorem closureOf_spec (T : ParityBoard n ι) (ρ : Pattern n) (Z : Finset (Fin n)) (c R : ℕ) :
    IsClosureCand T ρ Z c R (closureOf T ρ Z c R) ∧
      ∀ G', IsClosureCand T ρ Z c R G' → G'.card ≤ (closureOf T ρ Z c R).card :=
  Classical.choose_spec (exists_closure T ρ Z c R)

/-- **The near set** of a line at a restriction: the ball of radius `6c` around
`supp ρ ∪ supp A ∪ vars G`, `G` the fixed closure of `supp ρ ∪ supp A`. -/
noncomputable def nearSet (T : ParityBoard n ι) (ρ A : Pattern n) (c R : ℕ) : Finset (Fin n) :=
  ball T (2 * c * 3)
    (ρ.support ∪ A.support ∪ (closureOf T ρ (ρ.support ∪ A.support) c R).biUnion (vars T))

/-- **The deterministic route for non-inert near-automorphisms.** At every relative expander
`ρ` and every line `A` in the expansion family (with `3|A| + 3 ≤ k` and
`2c|A| + c(|A| + 3) ≤ R`), every witness with no local core of size `≤ 3` that is not inert
outside `nearSet T ρ A c R` (up to virtual constraints of fewer than `6c` constraints) gives the
rigidity conclusion. -/
theorem relRigidConclusion_of_not_nearInert {T : ParityBoard n ι} {ρ A : Pattern n} {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A)
    (hkx : 3 * A.width + 3 ≤ k) (hRw : 2 * c * A.width + c * (A.width + 3) ≤ R)
    {σ : LitSubst n} (hLC : ¬ LocalCoreAtMost T 3 σ)
    (hN : ¬ NearInert T (2 * c * 3) (nearSet T ρ A c R) σ) :
    RelRigidConclusion T ρ c k A σ := by
  classical
  obtain ⟨hG, hmax⟩ := closureOf_spec T ρ (ρ.support ∪ A.support) c R
  set G := closureOf T ρ (ρ.support ∪ A.support) c R with hGdef
  have hGc : G.card ≤ 2 * c * A.support.card := hG.card_le hR le_rfl
  have hAs := A.support_card_le_width
  have hGw : G.card ≤ 2 * c * A.width := hGc.trans (Nat.mul_le_mul_left _ hAs)
  have hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + 3) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card :=
    fun K hKs hKG hKne hKc => closure_max_lt hG hmax hKs hKG hKne (by linarith)
  have hGk : G.card + c * (A.width + 3) ≤ c * k := by
    have : c * (3 * A.width + 3) ≤ c * k := Nat.mul_le_mul_left _ hkx
    nlinarith
  unfold NearInert at hN
  push Not at hN
  obtain ⟨Q, hQ, hfar, hK, hC, hQ', hvirt⟩ := hN
  have hY : ∀ K : Finset ι, K.Nonempty → K.card < 2 * c * 3 →
      ¬ bdry T K ⊆ litVars (σ.pull Q.fixed) := by
    intro K hKne hKc hsub
    by_cases h2 : 2 ≤ K.card
    · exact hvirt K h2 hKc hsub
    · obtain ⟨u', rfl⟩ : ∃ u', K = {u'} :=
        card_eq_one.mp (by have := hKne.card_pos; omega)
      rw [bdry_singleton] at hsub
      rcases onto_or_localCore hQ hsub with ⟨Q', hQ'b, hQ's⟩ | h
      · exact hQ' Q' hQ'b hQ's
      · exact hLC h
  obtain ⟨v₀, hv₀⟩ := exists_vertex_of_not_contra hC
  obtain ⟨β, hβ, hsub⟩ := relMem_extend_far_gen hR hk hA hGmax hGk (card_litVars_pull_le hQ σ)
    hfar hY hv₀ (by omega)
  exact ⟨Q, mem_insert_of_mem hQ, hK, β, hβ, hsub⟩

omit [DecidableEq ι] in
theorem LocalCoreAtMost.mono {T : ParityBoard n ι} {σ : LitSubst n} {r r' : ℕ}
    (h : LocalCoreAtMost T r σ) (hr : r ≤ r') : LocalCoreAtMost T r' σ := by
  obtain ⟨U, Y, hY, hYr⟩ := h
  exact ⟨U, Y, hY, hYr.trans hr⟩

open Classical in
/-- **The exact remainder.** For an indexed family of relative expanders, averaged rigidity of
the non-PR residual witnesses is **equivalent** to the same count restricted to the restrictions
at which the witness is inert outside the near set (up to virtual constraints). The other
restrictions never fail, by `relRigidConclusion_of_not_nearInert`. -/
theorem avgRigid_nonPR_iff_nearInert {T : ParityBoard n ι} {N R c k w b t : ℕ}
    {ρ : Fin N → Pattern n} (hexp : ∀ i, RelExpander T (ρ i) R c) (hk : c * k ≤ R)
    (hkw : 3 * w + 3 ≤ k) (hRw : 2 * c * w + c * (w + 3) ≤ R) (ht : 3 ≤ t) :
    AvgRigid T ρ c k w b (fun A σ => Residual T t A σ ∧ ¬ PRWidthAtMost n σ) ↔
      ∀ (A : Pattern n) (σ : LitSubst n), Residual T t A σ → ¬ PRWidthAtMost n σ →
        A.width ≤ w →
        2 ^ b * (univ.filter fun i => RelMem T (ρ i) c k A ∧
          NearInert T (2 * c * 3) (nearSet T (ρ i) A c R) σ ∧
          ¬ RelRigidConclusion T (ρ i) c k A σ).card ≤ N := by
  constructor
  · intro h A σ hres hpr hA
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_)) (h A σ ⟨hres, hpr⟩ hA)
    obtain ⟨-, h1, -, h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, h1, h3⟩
  · rintro h A σ ⟨hres, hpr⟩ hA
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_)) (h A σ hres hpr hA)
    obtain ⟨-, h1, h3⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _, h1, ?_, h3⟩
    by_contra hN
    have hAw : 3 * A.width + 3 ≤ k := by omega
    have hRA : 2 * c * A.width + c * (A.width + 3) ≤ R := by
      have e1 : 2 * c * A.width ≤ 2 * c * w := Nat.mul_le_mul_left _ hA
      have e2 : c * (A.width + 3) ≤ c * (w + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact h3 (relRigidConclusion_of_not_nearInert (hexp i) hk h1 hAw hRA
      (fun hl => hres.2 (hl.mono ht)) hN)

end XorRigidity

end Redundancy

/-! ## The non-inert half on the PR-safe systems

On the systems and restrictions, `srMinus_of_nearInert` states:

1. every near set `nearSet (ρ i) A` (radius `42`) has at most `n / 2^16` variables;
2. (**proved**) every residual witness of a narrow line in the expansion family that is not
   inert outside `nearSet (ρ i) A`, up to virtual constraints of `2 ≤ |K| < 42` constraints,
   gives the rigidity conclusion at `ρ i`, with no exceptional index;
3. (**proved**, `virtual_shape`) a virtual constraint (a set of `2 ≤ |K| < 42` constraints whose
   boundary lies among at most three variables) has exactly three boundary variables and
   `5 ≤ |K| ≤ 9`;
4. (**proved**) the open hypothesis of /is
   *equivalent* to the same count over only the restrictions at which the witness is inert
   outside the near set (`NearInertRemainder`);
5. so every full SR⁻ refutation has `2^{n / 2^3060} ≤ 2 |L|` as soon as `NearInertRemainder`
   holds . -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **Virtual constraints are rare and of fixed shape** on systems with local sparsity at four,
three boundary variables below `28` and `5/3` expansion up to `41`: a set of `2 ≤ |K| < 42`
constraints whose boundary lies in a set of at most three variables has exactly that boundary,
of three variables, and `5 ≤ |K| ≤ 9`. -/
theorem virtual_shape {T : ParityBoard n ι} (hLS : LocallySparse T 4)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ 41 → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    {K : Finset ι} {Y : Finset (Fin n)} (h2 : 2 ≤ K.card) (h42 : K.card < 42) (hY : Y.card ≤ 3)
    (hsub : bdry T K ⊆ Y) : bdry T K = Y ∧ 5 ≤ K.card ∧ K.card ≤ 9 := by
  classical
  have hne : K.Nonempty := card_pos.mp (by omega)
  have hb := card_le_card hsub
  have h2v := two_mul_card_biUnion_le T K
  have h5 := hG K hne (by omega)
  have h28 : K.card < 28 := by omega
  have h3 := hLB K hne h28
  refine ⟨eq_of_subset_of_card_le hsub (by omega), ?_, by omega⟩
  by_contra h4
  have := hLS K hne (by omega)
  omega

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

open Classical in
/-- **The remainder of the non-PR residual class** : for every residual non-PR witness of
a narrow line, the restrictions at which the line is in the expansion family, the witness is
inert outside the near set, and the rigidity conclusion fails, form at most a `2^{-b}`
fraction. -/
def NearInertRemainder {n m : ℕ} (T : ParityBoard n (Fin m)) {N : ℕ} (ρ : Fin N → Pattern n)
    (c k w b t R : ℕ) : Prop :=
  ∀ (A : Pattern n) (σ : LitSubst n), Residual T t A σ → ¬ PRWidthAtMost n σ → A.width ≤ w →
    2 ^ b * (univ.filter fun i => RelMem T (ρ i) c k A ∧
      NearInert T (2 * c * 3) (nearSet T (ρ i) A c R) σ ∧
      ¬ RelRigidConclusion T (ρ i) c k A σ).card ≤ N

end RandomXor

end Redundancy
