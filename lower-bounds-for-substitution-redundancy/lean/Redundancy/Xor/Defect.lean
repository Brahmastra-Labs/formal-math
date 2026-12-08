import Redundancy.Xor.ValueSensitiveAssemble

/-!
# Inert substitutions modulo a pattern

The normal form of a substitution that is inert modulo a locally consistent pattern. Used for
Theorem 1.
-/

/-! ## Case (b2): the normal form without blankets

Let `σ` be inert modulo `β` (`InertModV T r β σ`), with `β` locally
consistent at radius `2r` and no variable reading `supp β`.

* `viol_apply_flipOn`: flipping the corner on a set `S` of variables changes the violation of
  `u` at the image corner by the parity of the number of variables of `u` reading `S`.
* `SatBy.even_readers`: a constraint satisfied identically reads every source an even number
  of times (all constants, or one constant and two variables with the same source).
* `InertModV.cases_at_defect`: `cases_of_violated_at` keeping the odd defect.
* `InertModV.sources_near`: a constraint with a constant variable that is not satisfied
  identically has **all** its sources in `nearVars T r (supp β)`, the variables of the
  constraints touching the ball of radius `r` around `supp β` (gave one source). Proof:
  two corners differing on both sources give two clusters; if one source were far, their
  symmetric difference would have odd defect and odd boundary inside `supp β`.
* `InertModV.onto_viol`: a constraint without constant variable is sent onto a constraint, and
  the violation is transported (this carries the signs and the charges).
* `DefectFree T r ρ s t`: the remaining statement. It mentions no pattern, blanket or defect:
  a set `A` of at most `s` variables, and a substitution `σ` with a constant, reading no variable
  of `A`, such that (1) constraints without constant go onto constraints, with violations
  transported, (2) constraints with a constant read every source evenly or have all sources in
  `nearVars T r A`, (3) `ρ ≤ 6 · 19^r |A| + 6 · #sources`. Then `σ` moves at most `t` variables.
* `constInertRuinFreeV'_of_defectFree`: `DefectFree` gives `ConstInertRuinFreeV'` (for
  `2r ≤ ρ`), and `srMinus_lowerBound_of_defectFree` the size lower bound of full SR⁻. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset RandomXor

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Flipping sources -/

/-- The corner `v` with the variables of `S` flipped. -/
def flipOn (v : Vertex n) (S : Finset (Fin n)) : Vertex n := fun i => if i ∈ S then !v i else v i

theorem viol_of_mem {T : ParityBoard n ι} {v : Vertex n} {u : ι} (h : u ∈ T.violated v) :
    viol T v u = 1 := by simp [viol, h]

theorem viol_of_not_mem {T : ParityBoard n ι} {v : Vertex n} {u : ι} (h : u ∉ T.violated v) :
    viol T v u = 0 := by simp [viol, h]

theorem mem_of_viol_eq_one {T : ParityBoard n ι} {v : Vertex n} {u : ι} (h : viol T v u = 1) :
    u ∈ T.violated v := by
  by_contra hn
  rw [viol_of_not_mem hn] at h
  exact absurd h (by decide)

/-- **Flipping sources.** The violation of `u` at the image of the flipped corner changes by
the parity of the number of variables of `u` reading a flipped variable. -/
theorem viol_apply_flipOn (T : ParityBoard n ι) (σ : LitSubst n) (v : Vertex n)
    (S : Finset (Fin n)) (u : ι) :
    viol T (σ.apply (flipOn v S)) u = viol T (σ.apply v) u +
      (((vars T u).filter fun p => ¬ Disjoint (srcVar (σ p)) S).card : ZMod 2) := by
  classical
  rw [viol_eq, viol_eq]
  have hp : ∀ p, b2z (σ.apply (flipOn v S) p) =
      b2z (σ.apply v p) + if ¬ Disjoint (srcVar (σ p)) S then 1 else 0 := by
    intro p
    unfold LitSubst.apply
    cases hσ : σ p with
    | inl c => simp [LitSubst.eval, srcVar]
    | inr q =>
      by_cases hq : q.1 ∈ S
      · have e : b2z ((!v q.1) ^^ q.2) = b2z (v q.1 ^^ q.2) + 1 := by
          cases v q.1 <;> cases q.2 <;> decide
        have hd : ¬ Disjoint (srcVar (Sum.inr q : Bool ⊕ (Fin n × Bool))) S := by
          simp [srcVar, hq]
        have hf : flipOn v S q.1 = !v q.1 := by simp [flipOn, hq]
        rw [if_pos hd]
        show b2z (flipOn v S q.1 ^^ q.2) = b2z (v q.1 ^^ q.2) + 1
        rw [hf]
        exact e
      · simp [LitSubst.eval, srcVar, flipOn, hq]
  simp_rw [hp]
  rw [sum_add_distrib, Finset.sum_boole]
  ring

/-- If no variable reads `S`, the image corner does not depend on the values on `S`. -/
theorem apply_eq_of_xShadow {σ : LitSubst n} {S : Finset (Fin n)} (hx : xShadow σ S = ∅)
    {v v' : Vertex n} (h : ∀ i, i ∉ S → v i = v' i) : σ.apply v = σ.apply v' := by
  funext i
  have hi : i ∉ xShadow σ S := by rw [hx]; exact notMem_empty i
  rw [mem_xShadow, not_not] at hi
  unfold LitSubst.apply
  cases hσ : σ i with
  | inl c => rfl
  | inr p =>
    rw [hσ] at hi
    have hp : p.1 ∉ S := by simpa [srcVar] using hi
    simp [LitSubst.eval, h p.1 hp]

/-- **A constraint satisfied identically reads every source evenly.** -/
theorem SatBy.even_readers {T : ParityBoard n ι} {σ : LitSubst n} {u : ι} (h : SatBy T σ u)
    (y : Fin n) : Even ((vars T u).filter fun p => y ∈ srcVar (σ p)).card := by
  classical
  have hf : ((vars T u).filter fun p => y ∈ srcVar (σ p)) =
      (vars T u).filter fun p => ¬ Disjoint (srcVar (σ p)) {y} := by
    refine filter_congr fun p _ => ?_
    rw [disjoint_singleton_right, not_not]
  rw [hf]
  have e := viol_apply_flipOn T σ (fun _ => false) {y} u
  rw [viol_of_not_mem (h _), viol_of_not_mem (h _), zero_add] at e
  exact (ZMod.natCast_eq_zero_iff_even).mp e.symm

/-! ### All sources of a non-satisfied constant constraint are near -/

/-- The variables of the constraints touching the ball of radius `r` around `A`. -/
def nearVars (T : ParityBoard n ι) (r : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  (touch T (ball T r A)).biUnion (vars T)

omit [DecidableEq ι] in
theorem card_nearVars_le {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (r : ℕ) (A : Finset (Fin n)) :
    (nearVars T r A).card ≤ 18 * (19 ^ r * A.card) := by
  classical
  unfold nearVars
  refine card_biUnion_le.trans ?_
  have h1 := card_touch_le hdeg (ball T r A)
  have h2 := card_ball_le hdeg A r
  have h3 : ∑ u ∈ touch T (ball T r A), (vars T u).card = 3 * (touch T (ball T r A)).card := by
    rw [sum_congr rfl fun u _ => card_vars T u, sum_const, smul_eq_mul, mul_comm]
  rw [h3]
  omega

/-- **A violated image, at the constraint, with the defect.** As `cases_of_violated_at`
(), keeping the boundary and the odd defect of the cluster. -/
theorem InertModV.cases_at_defect {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} (h : InertModV T r β σ) {v : Vertex n} {u : ι}
    (hu : u ∈ T.violated (σ.apply v)) :
    (∃ u', vars T u' ⊆ sources σ (vars T u) ∧ u' ∈ T.violated v) ∨
      ((∃ x ∈ vars T u, ∃ c, σ x = .inl c) ∧ ∃ K : Finset ι, K.Nonempty ∧ K.card < r ∧
        oddBdry T K ⊆ β.support ∪ sources σ (vars T u) ∧
        (oddBdry T K \ β.support).card ≤ 2 ∧
        ¬ Disjoint (oddBdry T K) (sources σ (vars T u)) ∧
        (β.Covers v → defect T K v ≠ 0)) := by
  classical
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hu
  have hQ : B.toPattern ∈ board T := mem_board.mpr ⟨u, B, hB, rfl⟩
  have hcv : ∀ ib ∈ B.toPattern.fixed, σ.apply v ib.1 = ib.2 :=
    (Blocker.toPattern_covers_iff B _).mpr hBc
  obtain ⟨hK, hpull⟩ := LitSubst.holds_pull hcv
  have hsrc := litVars_pull_subset_sources_vars σ hB
  rcases h _ hQ with hk | ⟨i, h1, h2⟩ | ⟨Q', hQ', hsub⟩ |
    ⟨⟨ib, hib, c, hc⟩, h2, -, K, hKne, hKr, hKs, hKm, hKd⟩
  · exact absurd hk hK
  · have e1 := hpull _ h1
    have e2 := hpull _ h2
    simp only at e1 e2
    rw [e1] at e2
    exact absurd e2 (by decide)
  · left
    obtain ⟨u', B', hB', rfl⟩ := mem_board.mp hQ'
    exact ⟨u', (vars_subset_litVars_of_group hB' hsub).trans hsrc,
      (T.mem_violated_iff _ u').mpr ⟨B', hB',
        (Blocker.toPattern_covers_iff B' v).mp fun ib hib => hpull ib (hsub hib)⟩⟩
  · right
    refine ⟨⟨ib.1, mem_vars_of_blocker hB hib, c, hc⟩, K, hKne, hKr,
      hKs.trans (union_subset_union (Subset.refl _) hsrc), ?_,
      fun hd => hKm (disjoint_of_subset_right hsrc hd), fun hv => hKd v hv hpull⟩
    refine (card_le_card fun p hp => ?_).trans h2
    rcases mem_union.mp (hKs (mem_sdiff.mp hp).1) with h' | h'
    · exact absurd h' (mem_sdiff.mp hp).2
    · exact h'

/-- **All sources are near.** Let `σ` be inert modulo `β`, with `β` locally consistent at
radius `2r` and no variable reading `supp β`. A constraint with a constant variable that is not
satisfied identically has all its sources among the variables of the constraints touching the
ball of radius `r` around `supp β`. -/
theorem InertModV.sources_near {T : ParityBoard n ι} {r : ℕ} {β : Pattern n} {σ : LitSubst n}
    (h : InertModV T r β σ) (hloc : LocConsistent T (2 * r) β)
    (hx0 : xShadow σ β.support = ∅)
    (hLB : ∀ J : Finset ι, J.Nonempty → J.card < r → 3 ≤ (bdry T J).card) {u : ι} {x : Fin n}
    (hx : x ∈ vars T u) {c : Bool} (hc : σ x = .inl c) (hS : ¬ SatBy T σ u) :
    sources σ (vars T u) ⊆ nearVars T r β.support := by
  classical
  intro y hy
  by_contra hyn
  set S := sources σ (vars T u) with hSdef
  have hSβ : ∀ p ∈ S, p ∉ β.support := by
    intro p hp hpβ
    obtain ⟨z, -, hz⟩ := mem_biUnion.mp hp
    have hz' : z ∈ xShadow σ β.support := mem_xShadow.mpr (not_disjoint_iff.mpr ⟨p, hz, hpβ⟩)
    rw [hx0] at hz'
    exact absurd hz' (notMem_empty _)
  have hS2 : S.card ≤ 2 := by
    have hs : S ⊆ sources σ ((vars T u).erase x) := by
      intro p hp
      obtain ⟨z, hz, hpz⟩ := mem_biUnion.mp hp
      refine mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨fun he => ?_, hz⟩, hpz⟩
      rw [he, hc] at hpz
      simp [srcVar] at hpz
    have h2 := card_sources_le σ ((vars T u).erase x)
    rw [card_erase_of_mem hx, card_vars] at h2
    exact (card_le_card hs).trans h2
  have hthree : ∀ a b d : Fin n, a ∈ S → b ∈ S → d ∈ S → a ≠ b → a ≠ d → b ≠ d → False := by
    intro a b d ha hb hd hab had hbd
    have h3 : ({a, b, d} : Finset (Fin n)) ⊆ S := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, d} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, had]), card_insert_of_notMem (by simp [hbd]),
        card_singleton]
    have := card_le_card h3
    omega
  have key : ∀ v : Vertex n, β.Covers v → u ∈ T.violated (σ.apply v) →
      ∃ K : Finset ι, K.card < r ∧ ∃ y' ∈ S, y' ≠ y ∧ y' ∈ oddBdry T K ∧
        oddBdry T K ⊆ β.support ∪ {y'} ∧ defect T K v ≠ 0 := by
    intro v hv hviol
    rcases h.cases_at_defect hviol with ⟨u', hsub, -⟩ | ⟨-, K, -, hKr, hKs, hK2, hKm, hKd⟩
    · exfalso
      have h3 : 3 ≤ S.card := by
        have := card_le_card hsub
        rwa [card_vars] at this
      omega
    · have hKnear : oddBdry T K ⊆ nearVars T r β.support := by
        intro p hp
        rw [mem_oddBdry] at hp
        obtain ⟨w, hw⟩ := card_pos.mp hp.pos
        obtain ⟨hwK, hpw⟩ := mem_filter.mp hw
        exact mem_biUnion.mpr ⟨w, subset_touch_ball hLB hKr hK2 hwK, hpw⟩
      obtain ⟨y', hy'K, hy'S⟩ := not_disjoint_iff.mp hKm
      have hne : y' ≠ y := fun he => hyn (he ▸ hKnear hy'K)
      refine ⟨K, hKr, y', hy'S, hne, hy'K, fun p hp => ?_, hKd hv⟩
      rcases mem_union.mp (hKs hp) with hpβ | hpS
      · exact mem_union_left _ hpβ
      · refine mem_union_right _ (mem_singleton.mpr ?_)
        by_contra hpy'
        have hpy : p ≠ y := fun he => hyn (he ▸ hKnear hp)
        exact hthree y y' p hy hy'S hpS (Ne.symm hne) (Ne.symm hpy) (Ne.symm hpy')
  unfold SatBy at hS
  push Not at hS
  obtain ⟨v₀, hv₀⟩ := hS
  set v : Vertex n := fun i => if i ∈ β.support then vtx β i else v₀ i with hvdef
  have hvβ : β.Covers v := by
    intro ib hib
    have hs : ib.1 ∈ β.support := (Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩
    simp only [hvdef, hs, if_true]
    exact covers_vtx β ib hib
  have hvv : σ.apply v = σ.apply v₀ :=
    apply_eq_of_xShadow hx0 fun i hi => by simp [hvdef, hi]
  have hviol : u ∈ T.violated (σ.apply v) := by rw [hvv]; exact hv₀
  obtain ⟨K, hKr, y', hy'S, hne, hy'K, hKs, hKd⟩ := key v hvβ hviol
  have hv₂β : β.Covers (flipOn v S) := by
    intro ib hib
    have hs : ib.1 ∈ β.support := (Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩
    have hnS : ib.1 ∉ S := fun hS' => hSβ _ hS' hs
    simp only [flipOn, hnS, if_false]
    exact hvβ ib hib
  have hcount : (((vars T u).filter fun p => ¬ Disjoint (srcVar (σ p)) S).card : ZMod 2) = 0 := by
    set F := (vars T u).filter fun p => ¬ Disjoint (srcVar (σ p)) S with hF
    have hF1 : F ⊆ (vars T u).erase x := by
      intro p hp
      obtain ⟨hpu, hpd⟩ := mem_filter.mp hp
      refine mem_erase.mpr ⟨fun he => hpd ?_, hpu⟩
      rw [he, hc]
      simp [srcVar]
    have hF2 : S ⊆ sources σ F := by
      intro p hp
      obtain ⟨z, hz, hpz⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz, not_disjoint_iff.mpr ⟨p, hpz, hp⟩⟩, hpz⟩
    have h1 := card_le_card hF1
    rw [card_erase_of_mem hx, card_vars] at h1
    have h2 := (card_le_card hF2).trans (card_sources_le σ F)
    have h3 : 2 ≤ S.card := by
      have hsub : ({y, y'} : Finset (Fin n)) ⊆ S := by
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have := card_le_card hsub
      rwa [card_pair (Ne.symm hne)] at this
    have h4 : F.card = 2 := by omega
    rw [h4]
    decide
  have hviol₂ : u ∈ T.violated (σ.apply (flipOn v S)) := by
    have e := viol_apply_flipOn T σ v S u
    rw [hcount, add_zero, viol_of_mem hviol] at e
    exact mem_of_viol_eq_one e
  obtain ⟨K₂, hK₂r, y'', hy''S, hne'', hy''K, hK₂s, hK₂d⟩ := key _ hv₂β hviol₂
  have hyy : y'' = y' := by
    by_contra hd
    exact hthree y y' y'' hy hy'S hy''S (Ne.symm hne) (Ne.symm hne'') (Ne.symm hd)
  subst hyy
  have hcard : (symmDiff K K₂).card < 2 * r := by
    have h1 := card_le_card (symmDiff_le_sup (a := K) (b := K₂))
    have h2 := card_union_le K K₂
    rw [sup_eq_union] at h1
    omega
  have hbd : oddBdry T (symmDiff K K₂) ⊆ β.support := by
    intro p hp
    have hp' := mem_oddBdry_symmDiff.mp hp
    rcases mem_union.mp (oddBdry_symmDiff_subset T K K₂ hp) with h1 | h1
    · rcases mem_union.mp (hKs h1) with h2 | h2
      · exact h2
      · rw [mem_singleton] at h2
        subst h2
        exact absurd hy''K (hp'.mp hy'K)
    · rcases mem_union.mp (hK₂s h1) with h2 | h2
      · exact h2
      · rw [mem_singleton] at h2
        subst h2
        exact absurd hy''K (hp'.mp hy'K)
  have h0 := hloc _ hcard hbd v hvβ
  rw [defect_symmDiff] at h0
  have d1 := zmod2_eq_one_of_ne_zero hKd
  have d2 := zmod2_eq_one_of_ne_zero hK₂d
  have hflip : defect T K₂ (flipOn v S) = defect T K₂ v + 1 := by
    have e1 := defect_flip T K₂ (v := v) (v' := Function.update v y'' (!v y'')) hy''K (by simp)
      (fun p hp => by rw [Function.update_of_ne hp])
    have e2 : defect T K₂ (flipOn v S) = defect T K₂ (Function.update v y'' (!v y'')) :=
      defect_congr T K₂ fun p hp => by
        rcases mem_union.mp (hK₂s hp) with h2 | h2
        · have hpS : p ∉ S := fun hS' => hSβ _ hS' h2
          have hpy : p ≠ y'' := fun he => hpS (he ▸ hy''S)
          simp [flipOn, hpS, Function.update_of_ne hpy]
        · rw [mem_singleton] at h2
          subst h2
          simp [flipOn, hy''S]
    rw [e2, e1]
  rw [hflip] at d2
  have d3 : defect T K₂ v = 0 := by linear_combination d2
  rw [d1, d3] at h0
  exact absurd h0 (by decide)

/-! ### Constraints without constant: violations are transported -/

omit [Fintype ι] in
/-- Under local sparsity, a constraint is determined by its variables. -/
theorem eq_of_vars_eq {T : ParityBoard n ι} (hLS : LocallySparse T 2) {u u' : ι}
    (h : vars T u = vars T u') : u = u' := by
  classical
  by_contra hne
  have h1 := hLS {u, u'} (by simp) (by rw [card_pair hne])
  rw [card_pair hne] at h1
  have h2 : ({u, u'} : Finset ι).biUnion (vars T) = vars T u' := by
    ext p
    simp [h]
  rw [h2, card_vars] at h1
  omega

/-- **A constraint without constant variable is sent onto a constraint, and violations are
transported**: if the image corner violates `u`, the corner violates the image constraint. -/
theorem InertModV.onto_viol {T : ParityBoard n ι} {r : ℕ} {β : Pattern n} {σ : LitSubst n}
    (h : InertModV T r β σ) (hLS : LocallySparse T 2) {u : ι}
    (hu : ∀ x ∈ vars T u, ∃ q, σ x = .inr q) :
    ∃ u', vars T u' = sources σ (vars T u) ∧
      ∀ v : Vertex n, u ∈ T.violated (σ.apply v) → u' ∈ T.violated v := by
  classical
  obtain ⟨u', hu'⟩ := h.onto_of_nonConst hu
  refine ⟨u', hu', fun v hv => ?_⟩
  rcases h.cases_of_violated_at hv with ⟨u'', hsub, hviol⟩ | ⟨⟨x, hx, c, hc⟩, -⟩
  · have hcard := card_sources_le σ (vars T u)
    rw [card_vars] at hcard
    have hv'' : vars T u'' = vars T u' := by
      rw [hu']
      exact eq_of_subset_of_card_le hsub (by rw [card_vars]; exact hcard)
    rw [← eq_of_vars_eq hLS hv'']
    exact hviol
  · obtain ⟨q, hq⟩ := hu x hx
    rw [hq] at hc
    exact absurd hc (by simp)

/-! ### The remaining statement and the reduction -/

/-- **The remaining statement of case (b2)**, free of patterns, blankets and defects. Let `A`
be a set of at most `s` variables and `σ` a substitution with a constant, reading no variable of
`A`, such that

1. every constraint without constant variable is sent onto a constraint, with violations
   transported;
2. every constraint with a constant variable reads each source an even number of times, or has
   all its sources in `nearVars T r A`;
3. `ρ ≤ 6 · 19^r |A| + 6 · #sources`.

Then `σ` moves at most `t` variables. -/
def DefectFree (T : ParityBoard n ι) (r ρ s t : ℕ) : Prop :=
  ∀ (A : Finset (Fin n)) (σ : LitSubst n), A.card ≤ s → ¬ (∀ x, ∃ q, σ x = .inr q) →
    Disjoint (sources σ univ) A →
    (∀ u, (∀ x ∈ vars T u, ∃ q, σ x = .inr q) → ∃ u', vars T u' = sources σ (vars T u) ∧
      ∀ v : Vertex n, u ∈ T.violated (σ.apply v) → u' ∈ T.violated v) →
    (∀ u, (∃ x ∈ vars T u, ∃ c, σ x = .inl c) →
      (∀ y, Even ((vars T u).filter fun p => y ∈ srcVar (σ p)).card) ∨
        sources σ (vars T u) ⊆ nearVars T r A) →
    ρ ≤ 6 * (19 ^ r * A.card) + 6 * (sources σ univ).card → MovesAtMost t σ

/-- **Case (b2) from the blanket-free statement.** -/
theorem constInertRuinFreeV'_of_defectFree {T : ParityBoard n ι} {D : Finset ι}
    (hD : OddDependency T D) (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLS : LocallySparse T 2) {r ρ s t : ℕ}
    (hLB : ∀ J : Finset ι, J.Nonempty → J.card < r → 3 ≤ (bdry T J).card) (hρ : 2 * r ≤ ρ)
    (h : DefectFree T r ρ s t) : ConstInertRuinFreeV' T r ρ s t := by
  classical
  intro β hβ hloc σ hσ hx hI
  refine h β.support σ hβ hσ ?_ (fun u hu => hI.onto_viol hLS hu) (fun u hu => ?_)
    (hI.le_sources (violated_nonempty_of_oddDependency hD) hdeg hLB hloc)
  · rw [disjoint_left]
    intro p hp hpβ
    obtain ⟨z, -, hz⟩ := mem_biUnion.mp hp
    have hz' : z ∈ xShadow σ β.support := mem_xShadow.mpr (not_disjoint_iff.mpr ⟨p, hz, hpβ⟩)
    rw [hx] at hz'
    exact absurd hz' (notMem_empty _)
  · obtain ⟨x, hx', c, hc⟩ := hu
    by_cases hS : SatBy T σ u
    · exact Or.inl hS.even_readers
    · exact Or.inr (hI.sources_near (hloc.mono hρ) hx hLB hx' hc hS)

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

/-- **Full SR⁻ from the blanket-free statement of case (b2).** -/
theorem srMinus_lowerBound_of_defectFree {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hR : NoLargeRetr T (n / 128))
    (hc : DefectFree T 28 (7 * (3 * (n / tkA) + 8) + 1) (n / 2 ^ K) (n / tkA)) :
    ∀ L : List (Pattern n), LineCheckedBy (fun _ _ => True) (board T) L →
      RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  have hP' := hP
  obtain ⟨hD, -, -, -, hdeg, -, hLS, -, hLB, -, -, -, -⟩ := hP'
  exact srMinus_lowerBound_of_constV' K hK hn hP hR
    (constInertRuinFreeV'_of_defectFree hD hdeg (hLS.mono (by norm_num)) hLB (by omega) hc)

end RandomXor

end Redundancy
