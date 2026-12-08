import Redundancy.Xor.FixedValuesStep
import Redundancy.Xor.NearFree
import Redundancy.Xor.VirtualSystems

/-!
# The value-sensitive statement

The value-sensitive statement on inert substitutions, its reduction, and the lower bound on the
number of image constraints. Used for Theorem 1.
-/

/-! ## The constants case of the value-sensitive target, deterministic part

* **The full-radius target** (`NoNormInertRuinV'`). `NoNormInertRuinV` asks the
  pattern `β` to be locally consistent only at radius `2r`. That is refuted by a pattern that
  is inconsistent with a cluster of fewer than `3r` constraints (three bound clusters, two
  sources). `NoNormInertRuinV' T r ρ s t` takes the radius `ρ` as a parameter. It is implied by
  `NoNormInertRuinV` when `2r ≤ ρ`, and the reduction to `InertOutsideRemainder` holds for every
  `ρ ≤ c k + 1` (`inertOutsideRemainder_of_noNormInertRuinV'`): the closed member is consistent
  with every set of at most `c k` constraints.
* **What a violated image means** (`InertModV.cases_of_violated`). If `σ(v)` violates a
  constraint, then `v` violates an *image constraint* of `σ` (`imgCons`: a constraint one of
  whose blankets lies inside the pull-back of a blanket), or some cluster of fewer than `r`
  constraints, with at most two odd-boundary variables outside `supp β`, all of them sources of
  `σ`, has odd defect at `v`.
* **Many image constraints** (`InertModV.le_card_image`). Let `N` contain every cluster
  of fewer than `r` constraints with at most two odd-boundary variables outside `supp β`. On an
  unsatisfiable system, if `β` is locally consistent at radius `ρ`, an `InertModV` substitution
  has `ρ ≤ |N ∪ imgCons|`. Proof: the 𝔽₂ alternative on `N ∪ imgCons`; a corner
  covering `β` and satisfying it would have a satisfying image. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The full-radius target -/

/-- **The value-sensitive normalised `NoInertRuin` at local-consistency radius `ρ`.** -/
def NoNormInertRuinV' (T : ParityBoard n ι) (r ρ s t : ℕ) : Prop :=
  ∀ β : Pattern n, β.support.card ≤ s → LocConsistent T ρ β → ∀ σ : LitSubst n,
    xShadow σ β.support = ∅ → InertModV T r β σ → MovesAtMost t σ

theorem LocConsistent.mono {T : ParityBoard n ι} {r r' : ℕ} {β : Pattern n}
    (h : LocConsistent T r β) (hr : r' ≤ r) : LocConsistent T r' β :=
  fun K hK => h K (by omega)

/-! ### Eliminating sources -/

/-! ### What a violated image means -/

open Classical in
/-- **The image constraints** of `σ`: the constraints one of whose blankets lies inside the
pull-back of a system blanket. -/
noncomputable def imgCons (T : ParityBoard n ι) (σ : LitSubst n) : Finset ι :=
  univ.filter fun u' => ∃ Q ∈ board T, ∃ B' ∈ T.group u', B'.toPattern.fixed ⊆ σ.pull Q.fixed

theorem litVars_pull_subset_sources (σ : LitSubst n) (s : Finset (Fin n × Bool)) :
    litVars (σ.pull s) ⊆ sources σ univ := by
  intro p hp
  obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hp
  obtain ⟨ib, -, hlit⟩ := mem_biUnion.mp hjb
  exact mem_biUnion.mpr ⟨ib.1, mem_univ _, src_of_mem_litPull hlit⟩

omit [Fintype ι] [DecidableEq ι] in
theorem vars_subset_litVars_of_group {T : ParityBoard n ι} {u' : ι} {B' : Blocker n}
    (hB' : B' ∈ T.group u') {s : Finset (Fin n × Bool)} (hsub : B'.toPattern.fixed ⊆ s) :
    vars T u' ⊆ litVars s := by
  obtain ⟨hi, hj, hk, -⟩ := mem_group.mp hB'
  intro p hp
  simp only [vars, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact mem_image.mpr ⟨(B'.i, B'.bi), hsub (by simp [Blocker.toPattern]), hi⟩
  · exact mem_image.mpr ⟨(B'.j, B'.bj), hsub (by simp [Blocker.toPattern]), hj⟩
  · exact mem_image.mpr ⟨(B'.k, B'.bk), hsub (by simp [Blocker.toPattern]), hk⟩

omit [DecidableEq ι] in
/-- The image constraints read only sources of `σ`. -/
theorem vars_subset_sources_of_mem_imgCons {T : ParityBoard n ι} {σ : LitSubst n} {u' : ι}
    (h : u' ∈ imgCons T σ) : vars T u' ⊆ sources σ univ := by
  classical
  obtain ⟨Q, -, B', hB', hsub⟩ := (mem_filter.mp h).2
  exact (vars_subset_litVars_of_group hB' hsub).trans (litVars_pull_subset_sources σ _)

/-- With at most six readers, there are at most `6 · #sources` image constraints. -/
theorem card_imgCons_le {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (σ : LitSubst n) :
    (imgCons T σ).card ≤ 6 * (sources σ univ).card := by
  classical
  have hsub : imgCons T σ ⊆ (sources σ univ).biUnion fun p => univ.filter fun u => p ∈ vars T u :=
      by
    intro u hu
    have hi : T.i u ∈ vars T u := by simp [vars]
    exact mem_biUnion.mpr ⟨T.i u, vars_subset_sources_of_mem_imgCons hu hi,
      mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ p ∈ sources σ univ, (univ.filter fun u => p ∈ vars T u).card
      ≤ ∑ _p ∈ sources σ univ, 6 := sum_le_sum fun p _ => hdeg p
    _ = 6 * (sources σ univ).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **What a violated image means.** If `σ(v)` violates a constraint, then `v` violates an image
constraint, or a cluster of fewer than `r` constraints, with at most two odd-boundary variables
outside `supp β`, all sources of `σ`, has odd defect at `v` (if `v` covers `β`). -/
theorem InertModV.cases_of_violated {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} (h : InertModV T r β σ) {v : Vertex n} {u : ι}
    (hu : u ∈ T.violated (σ.apply v)) :
    (∃ u' ∈ imgCons T σ, u' ∈ T.violated v) ∨
      ∃ K : Finset ι, K.Nonempty ∧ K.card < r ∧
        (∃ P : Finset (Fin n), P.card ≤ 2 ∧ P ⊆ sources σ univ ∧ Disjoint P β.support ∧
          oddBdry T K ⊆ β.support ∪ P ∧ ¬ Disjoint (oddBdry T K) P) ∧
        (β.Covers v → defect T K v ≠ 0) := by
  classical
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hu
  have hQ : B.toPattern ∈ board T := mem_board.mpr ⟨u, B, hB, rfl⟩
  have hcv : ∀ ib ∈ B.toPattern.fixed, σ.apply v ib.1 = ib.2 :=
    (Blocker.toPattern_covers_iff B _).mpr hBc
  obtain ⟨hK, hpull⟩ := LitSubst.holds_pull hcv
  rcases h _ hQ with hk | ⟨i, h1, h2⟩ | ⟨Q', hQ', hsub⟩ |
    ⟨-, h2, hdisj, K, hKne, hKr, hKs, hKm, hKd⟩
  · exact absurd hk hK
  · have e1 := hpull _ h1
    have e2 := hpull _ h2
    simp only at e1 e2
    rw [e1] at e2
    exact absurd e2 (by decide)
  · left
    obtain ⟨u', B', hB', rfl⟩ := mem_board.mp hQ'
    exact ⟨u', mem_filter.mpr ⟨mem_univ _, _, hQ, B', hB', hsub⟩,
      (T.mem_violated_iff _ u').mpr ⟨B', hB',
        (Blocker.toPattern_covers_iff B' v).mp fun ib hib => hpull ib (hsub hib)⟩⟩
  · right
    exact ⟨K, hKne, hKr, ⟨_, h2, litVars_pull_subset_sources σ _, hdisj, hKs, hKm⟩,
      fun hv => hKd v hv hpull⟩

/-! ### Collapses onto few sources are excluded -/

/-! ### Many image constraints -/

/-- **An inert substitution has many image constraints.** `N` contains every cluster of fewer
than `r` constraints with at most two odd-boundary variables outside `supp β`. -/
theorem InertModV.le_card_image {T : ParityBoard n ι} {r ρ : ℕ} {β : Pattern n}
    {σ : LitSubst n} (h : InertModV T r β σ) (hunsat : ∀ v : Vertex n, (T.violated v).Nonempty)
    (hloc : LocConsistent T ρ β) {N : Finset ι}
    (hN : ∀ K : Finset ι, K.Nonempty → K.card < r → (oddBdry T K \ β.support).card ≤ 2 →
      K ⊆ N) :
    ρ ≤ (N ∪ imgCons T σ).card := by
  classical
  rcases exists_sat_or_defect T (N ∪ imgCons T σ) β.support (vtx β) with
    ⟨v, hvβ, hvF⟩ | ⟨K, hKF, hKs, hKd⟩
  · exfalso
    have hv : β.Covers v := fun ib hib => by
      rw [hvβ _ ((Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩)]
      exact covers_vtx β ib hib
    obtain ⟨u, hu⟩ := hunsat (σ.apply v)
    rcases h.cases_of_violated hu with ⟨u', hu', huv⟩ |
      ⟨K, hKne, hKr, ⟨P, hP2, -, -, hKs, -⟩, hKd⟩
    · exact hvF u' (mem_union_right _ hu') huv
    · have hsd : oddBdry T K \ β.support ⊆ P := by
        intro p hp
        rcases mem_union.mp (hKs (mem_sdiff.mp hp).1) with h' | h'
        · exact absurd h' (mem_sdiff.mp hp).2
        · exact h'
      have hsub : K ⊆ N := hN K hKne hKr ((card_le_card hsd).trans hP2)
      exact hKd hv (defect_eq_zero_of_sat T fun w hw => hvF w (mem_union_left _ (hsub hw)))
  · by_contra hlt
    push Not at hlt
    exact hKd (hloc K ((card_le_card hKF).trans_lt hlt) hKs _ (covers_vtx β))

/-! ### The clusters near `β` -/

/-- The constraints reading a variable of `X`. -/
def touch (T : ParityBoard n ι) (X : Finset (Fin n)) : Finset ι :=
  univ.filter fun u => ¬ Disjoint (vars T u) X

omit [DecidableEq ι] in
theorem card_touch_le {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (X : Finset (Fin n)) :
    (touch T X).card ≤ 6 * X.card := by
  classical
  have hsub : touch T X ⊆ X.biUnion fun p => univ.filter fun u => p ∈ vars T u := by
    intro u hu
    obtain ⟨p, hp1, hp2⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨p, hp2, mem_filter.mpr ⟨mem_univ _, hp1⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ p ∈ X, (univ.filter fun u => p ∈ vars T u).card ≤ ∑ _p ∈ X, 6 :=
        sum_le_sum fun p _ => hdeg p
    _ = 6 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Small clusters with at most two free odd-boundary variables sit near `A`.** -/
theorem subset_touch_ball {T : ParityBoard n ι} {r : ℕ} {A : Finset (Fin n)}
    (hLB : ∀ J : Finset ι, J.Nonempty → J.card < r → 3 ≤ (bdry T J).card)
    {K : Finset ι} (hKr : K.card < r) (hK2 : (oddBdry T K \ A).card ≤ 2) :
    K ⊆ touch T (ball T r A) := by
  classical
  set Kj : ℕ → Finset ι := fun j => K.filter fun u => ¬ Disjoint (vars T u) (ball T j A)
    with hKj
  have hmono : ∀ j, Kj j ⊆ Kj (j + 1) := by
    intro j u hu
    obtain ⟨huK, hd⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huK, fun hdis =>
      hd (disjoint_of_subset_right (ball_mono (Nat.le_succ j)) hdis)⟩
  have hstep : ∀ j, Kj j = K ∨ (Kj j).card < (Kj (j + 1)).card := by
    intro j
    by_contra hno
    push Not at hno
    obtain ⟨hne, hle⟩ := hno
    have heq : Kj (j + 1) = Kj j := (eq_of_subset_of_card_le (hmono j) hle).symm
    set J := K \ Kj (j + 1) with hJ
    have hJne : J.Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset, heq]
      exact fun h => hne (subset_antisymm (filter_subset _ _) h)
    have hJc : J.card < r := (card_le_card sdiff_subset).trans_lt hKr
    have h3 := hLB J hJne hJc
    have hsub : bdry T J ⊆ oddBdry T K \ A := by
      intro p hp
      have hpo := bdry_subset_oddBdry T J hp
      rw [mem_oddBdry] at hpo
      obtain ⟨u, hu⟩ := card_pos.mp hpo.pos
      obtain ⟨huJ, hpu⟩ := mem_filter.mp hu
      obtain ⟨huK, huN⟩ := mem_sdiff.mp huJ
      have hpball : p ∉ ball T (j + 1) A := fun hpb =>
        huN (mem_filter.mpr ⟨huK, not_disjoint_iff.mpr ⟨p, hpu, hpb⟩⟩)
      have hfe : (K.filter fun u => p ∈ vars T u) = J.filter fun u => p ∈ vars T u := by
        ext w
        simp only [mem_filter, hJ, mem_sdiff]
        constructor
        · rintro ⟨hwK, hpw⟩
          refine ⟨⟨hwK, fun hwN => hpball ?_⟩, hpw⟩
          rw [heq] at hwN
          exact vars_subset_ballStep (mem_filter.mp hwN).2 hpw
        · rintro ⟨⟨hwK, -⟩, hpw⟩
          exact ⟨hwK, hpw⟩
      refine mem_sdiff.mpr ⟨?_, fun hpA => hpball (subset_ball T A _ hpA)⟩
      rw [mem_oddBdry, hfe]
      exact hpo
    have := card_le_card hsub
    omega
  have hall : ∀ j, Kj j = K ∨ j ≤ (Kj j).card := by
    intro j
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      rcases hstep j with h | h
      · exact Or.inl (subset_antisymm (filter_subset _ _) (fun u hu => hmono j (h ▸ hu)))
      · rcases ih with h' | h'
        · exact Or.inl (subset_antisymm (filter_subset _ _) (fun u hu => hmono j (h' ▸ hu)))
        · exact Or.inr (by omega)
  rcases hall r with h | h
  · intro u hu
    rw [← h] at hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
  · have : (Kj r).card ≤ K.card := card_le_card (filter_subset _ _)
    omega

/-- **An inert substitution reads many variables.** With at most six readers and three boundary
variables for clusters of fewer than `r` constraints, on an unsatisfiable system, if `β` is locally
consistent at radius `ρ`, then `ρ ≤ 6 · 19^r |supp β| + 6 · #sources`. -/
theorem InertModV.le_sources {T : ParityBoard n ι} {r ρ : ℕ} {β : Pattern n} {σ : LitSubst n}
    (h : InertModV T r β σ) (hunsat : ∀ v : Vertex n, (T.violated v).Nonempty)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ J : Finset ι, J.Nonempty → J.card < r → 3 ≤ (bdry T J).card)
    (hloc : LocConsistent T ρ β) :
    ρ ≤ 6 * (19 ^ r * β.support.card) + 6 * (sources σ univ).card := by
  classical
  have h1 := h.le_card_image hunsat hloc (N := touch T (ball T r β.support))
    fun K _ hKr hK2 => subset_touch_ball hLB hKr hK2
  have h2 := card_union_le (touch T (ball T r β.support)) (imgCons T σ)
  have h3 := card_touch_le hdeg (ball T r β.support)
  have h4 := card_ball_le hdeg β.support r
  have h5 := card_imgCons_le hdeg σ
  omega

/-! ### The normal form, constraint by constraint -/

omit [Fintype ι] [DecidableEq ι] in
theorem litVars_pull_subset_sources_vars {T : ParityBoard n ι} (σ : LitSubst n) {u : ι}
    {B : Blocker n} (hB : B ∈ T.group u) :
    litVars (σ.pull B.toPattern.fixed) ⊆ sources σ (vars T u) := by
  classical
  intro p hp
  obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hp
  obtain ⟨ib, hib, hlit⟩ := mem_biUnion.mp hjb
  exact mem_biUnion.mpr ⟨ib.1, mem_vars_of_blocker hB hib, src_of_mem_litPull hlit⟩

/-- **A violated image, at the constraint.** If `σ(v)` violates `u`, then `v` violates a
constraint reading only sources of `u`, or `u` has a constant variable and a cluster of fewer
than `r` constraints, with at most two odd-boundary variables outside `supp β`, has a source of
`u` on its odd boundary. -/
theorem InertModV.cases_of_violated_at {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} (h : InertModV T r β σ) {v : Vertex n} {u : ι}
    (hu : u ∈ T.violated (σ.apply v)) :
    (∃ u', vars T u' ⊆ sources σ (vars T u) ∧ u' ∈ T.violated v) ∨
      ((∃ x ∈ vars T u, ∃ c, σ x = .inl c) ∧ ∃ K : Finset ι, K.Nonempty ∧ K.card < r ∧
        (oddBdry T K \ β.support).card ≤ 2 ∧
        ¬ Disjoint (oddBdry T K) (sources σ (vars T u))) := by
  classical
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hu
  have hQ : B.toPattern ∈ board T := mem_board.mpr ⟨u, B, hB, rfl⟩
  have hcv : ∀ ib ∈ B.toPattern.fixed, σ.apply v ib.1 = ib.2 :=
    (Blocker.toPattern_covers_iff B _).mpr hBc
  obtain ⟨hK, hpull⟩ := LitSubst.holds_pull hcv
  rcases h _ hQ with hk | ⟨i, h1, h2⟩ | ⟨Q', hQ', hsub⟩ |
    ⟨⟨ib, hib, c, hc⟩, h2, -, K, hKne, hKr, hKs, hKm, -⟩
  · exact absurd hk hK
  · have e1 := hpull _ h1
    have e2 := hpull _ h2
    simp only at e1 e2
    rw [e1] at e2
    exact absurd e2 (by decide)
  · left
    obtain ⟨u', B', hB', rfl⟩ := mem_board.mp hQ'
    exact ⟨u', (vars_subset_litVars_of_group hB' hsub).trans
        (litVars_pull_subset_sources_vars σ hB),
      (T.mem_violated_iff _ u').mpr ⟨B', hB',
        (Blocker.toPattern_covers_iff B' v).mp fun ib hib => hpull ib (hsub hib)⟩⟩
  · right
    refine ⟨⟨ib.1, mem_vars_of_blocker hB hib, c, hc⟩, K, hKne, hKr, ?_, fun hd =>
      hKm (disjoint_of_subset_right (litVars_pull_subset_sources_vars σ hB) hd)⟩
    refine (card_le_card fun p hp => ?_).trans h2
    rcases mem_union.mp (hKs (mem_sdiff.mp hp).1) with h' | h'
    · exact absurd h' (mem_sdiff.mp hp).2
    · exact h'

/-- **Constraints without a constant variable are sent onto constraints**: `σ` is a partial
endomorphism on its non-constant variables. -/
theorem InertModV.onto_of_nonConst {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} (h : InertModV T r β σ) {u : ι}
    (hu : ∀ x ∈ vars T u, ∃ q, σ x = .inr q) : ∃ u', vars T u' = sources σ (vars T u) := by
  classical
  obtain ⟨v, hv⟩ := exists_violated_of_noConst (T := T) (σ := σ) (u := u) hu
  rcases h.cases_of_violated_at hv with ⟨u', hsub, -⟩ | ⟨⟨x, hx, c, hc⟩, -⟩
  · have hcard := card_sources_le σ (vars T u)
    rw [card_vars] at hcard
    exact ⟨u', eq_of_subset_of_card_le hsub (by rw [card_vars]; exact hcard)⟩
  · obtain ⟨q, hq⟩ := hu x hx
    rw [hq] at hc
    exact absurd hc (by simp)

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

/-! ### The reduction at full radius -/

open Classical in
/-- **`InertOutsideRemainder` from `NoNormInertRuinV'`**, at every local-consistency radius
`ρ ≤ c k + 1`. Same other hypotheses as `inertOutsideRemainder_of_noNormInertRuin`. -/
theorem inertOutsideRemainder_of_noNormInertRuinV' {n m : ℕ} {T : ParityBoard n (Fin m)} {N : ℕ}
    {ρ : Fin N → Pattern n} {c k w b t R s₀ w₀ s ρ' : ℕ} (hc0 : 0 < c)
    (hexp : ∀ i, RelExpander T (ρ i) R c)
    (hk2 : 2 * (c * k) ≤ R) (hsupp : ∀ i, (ρ i).support.card ≤ w₀)
    (hnear : ∀ i (A : Pattern n), A.width ≤ w → (nearSet T (ρ i) A c R).card ≤ s₀)
    (hsize : 2 * c * s₀ + c * (w₀ + (6 * c + 1) * s₀ + 2) ≤ c * k)
    (hs : w₀ + (6 * c + 1) * s₀ ≤ s) (hρ' : ρ' ≤ c * k + 1)
    (hno : NoNormInertRuinV' T (2 * c * 2) ρ' s t) :
    InertOutsideRemainder T ρ c k w b t R := by
  intro A σ hres _ hA
  rw [filter_false_of_mem fun i _ hi => ?_]
  · simp
  obtain ⟨hmem, hIO, hnc⟩ := hi
  set X := nearSet T (ρ i) A c R with hXdef
  set Z := (ρ i).support ∪ X with hZdef
  obtain ⟨hG, hmax⟩ := closureOf_spec T (ρ i) Z c R
  set G := closureOf T (ρ i) Z c R
  have hXs := hnear i A hA
  have hGc : G.card ≤ 2 * c * X.card := hG.card_le (hexp i) le_rfl
  have hGs : G.card ≤ 2 * c * s₀ := hGc.trans (Nat.mul_le_mul_left _ hXs)
  have hFc : (Z ∪ G.biUnion (vars T)).card ≤ w₀ + (6 * c + 1) * s₀ := by
    have h1 := card_union_le Z (G.biUnion (vars T))
    have h2 := card_union_le (ρ i).support X
    have h3 : (G.biUnion (vars T)).card ≤ 3 * G.card := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun u _ => card_vars T u, sum_const, smul_eq_mul, mul_comm]
    have := hsupp i
    nlinarith
  have hBk : w₀ + (6 * c + 1) * s₀ + 2 ≤ k := by
    have : c * (w₀ + (6 * c + 1) * s₀ + 2) ≤ c * k := by omega
    exact Nat.le_of_mul_le_mul_left this hc0
  have hGck : G.card ≤ c * k := by
    have : c * (w₀ + (6 * c + 1) * s₀ + 2) ≤ c * k := by omega
    omega
  have hAX : A.support ⊆ X := fun x hx =>
      subset_ball T _ _ (mem_union_left _ (mem_union_right _ hx))
  have hZ : (ρ i).support ∪ A.support ⊆ Z := union_subset_union subset_rfl hAX
  obtain ⟨β, hβ, hAβ, hρβ, hβs⟩ := exists_closed_member hmem hZ hG hmax hGck (by omega)
    (by omega)
  have hβw : β.width ≤ w₀ + (6 * c + 1) * s₀ := by
    rw [width_eq_card_support, hβs]
    exact hFc
  have hGk : G.card + c * (β.width + 2) ≤ c * k := by
    have : c * (β.width + 2) ≤ c * (w₀ + (6 * c + 1) * s₀ + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hGv : G.biUnion (vars T) ⊆ β.support := hβs ▸ subset_union_right
  have hGmax : ∀ K : Finset (Fin m), (∀ u ∈ K, ¬ Settled T (ρ i) u) → Disjoint K G →
      K.Nonempty → K.card ≤ c * (β.width + 2) →
        K.card < 2 * c * (bdry T K \ β.support).card := by
    intro K hKs hKG hKne hKc
    rw [hβs]
    exact closure_max_lt hG hmax hKs hKG hKne (by omega)
  have hXβ : X ⊆ β.support := hβs ▸ (subset_union_right.trans subset_union_left)
  have hmod := inertModV_fake_of_not_conclusion (hexp i) (by omega) hβ hAβ hρβ hGv hGmax hGk
    (by omega) hXβ hIO hnc
  have hloc : LocConsistent T ρ' β := locConsistent_of_relMem hβ hρ'
  have hmv := hno β (by rw [← width_eq_card_support]; omega) hloc _
    (xShadow_fake_eq_empty σ β) hmod
  exact hres.1 ((card_le_card (moved_subset_moved_fake σ β.fixed)).trans hmv)

end RandomXor

end Redundancy
