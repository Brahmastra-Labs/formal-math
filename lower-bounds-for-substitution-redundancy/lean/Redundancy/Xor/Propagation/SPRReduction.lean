import Mathlib
import Redundancy.Xor.Expansion

/-!
# SPR⁻ on expanding 3-XOR systems

A resolution width lower bound for boundary-expanding 3-XOR systems, and the reduction of SPR⁻ size
lower bounds to safe random restrictions. Used for Theorem 1.
-/

/-! ## SPR⁻ on 3-XOR: a linear width lower bound, and size from safe restrictions

reduced linear SR⁻ width lower bounds (witnesses moving few variables, so in
particular narrow SPR⁻, RAT⁻, BC⁻) to a hypothesis `LinearXorFamily`: 3-XOR systems with linear
unique-neighbour expansion *and* linear resolution width. This section proves that hypothesis,
and then reduces the Buss–Thapen (LMCS 2021) size question for SPR⁻ on 3-XOR to one
combinatorial statement about random restrictions, which stays open.

- is stated for `LineCheckedBy` with SPR-type witnesses (`SPRWitness`: the witness fixes
  at most as many variables as its line). It does **not** cover PR⁻ with wide witnesses on
  narrow lines, so it does not give a size lower bound by itself (stated with
  `PRWidthAtMost n`, i.e. PR⁻).
- Nothing here bounds systems with new variables. Parity systems have polynomial ER refutations
 . Nothing here decides NP versus coNP.

Contents: expansion family; counting; the family; restricted invariant;
size from restrictions. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Boundaries, small cores, and the expansion family -/

/-- **The boundary** of a set `E` of constraints: the variables read by exactly one constraint
of `E`. -/
def bdry (T : ParityBoard n ι) (E : Finset ι) : Finset (Fin n) :=
  univ.filter fun p => (E.filter fun u => p ∈ vars T u).card = 1

/-- The constraints `E` and the settings `s` hold together at some corner. -/
def Sat (T : ParityBoard n ι) (E : Finset ι) (s : Finset (Fin n × Bool)) : Prop :=
  ∃ v : Vertex n, (∀ ib ∈ s, v ib.1 = ib.2) ∧ ∀ u ∈ E, u ∉ T.violated v

omit [DecidableEq ι] in
theorem Sat.mono {T : ParityBoard n ι} {E E' : Finset ι} {s s' : Finset (Fin n × Bool)}
    (h : Sat T E s) (hE : E' ⊆ E) (hs : s' ⊆ s) : Sat T E' s' := by
  obtain ⟨v, hv, hvE⟩ := h
  exact ⟨v, fun ib hib => hv ib (hs hib), fun u hu => hvE u (hE hu)⟩

/-- The variables that a set of settings mentions. -/
def litVars (s : Finset (Fin n × Bool)) : Finset (Fin n) := s.image Prod.fst

/-- **A minimal unsatisfiable core has its boundary inside the settings.** If `E` with `s` has
no corner, but every `E` minus one constraint does, then every boundary variable of `E` is set by
`s`: otherwise flipping it repairs the one constraint that reads it. -/
theorem bdry_subset_of_minimal {T : ParityBoard n ι} {E : Finset ι}
    {s : Finset (Fin n × Bool)} (hE : ¬ Sat T E s) (hmin : ∀ u ∈ E, Sat T (E.erase u) s) :
    bdry T E ⊆ litVars s := by
  intro p hp
  by_contra hps
  have hp1 := (mem_filter.mp hp).2
  obtain ⟨u, hu⟩ := card_eq_one.mp hp1
  have huE : u ∈ E ∧ p ∈ vars T u := by
    have : u ∈ E.filter fun u => p ∈ vars T u := by rw [hu]; exact mem_singleton_self u
    exact mem_filter.mp this
  have hother : ∀ u' ∈ E, u' ≠ u → p ∉ vars T u' := by
    intro u' hu' hne hp'
    have : u' ∈ E.filter fun u => p ∈ vars T u := mem_filter.mpr ⟨hu', hp'⟩
    rw [hu] at this
    exact hne (mem_singleton.mp this)
  obtain ⟨v, hvs, hvE⟩ := hmin u huE.1
  by_cases hvu : u ∈ T.violated v
  · apply hE
    refine ⟨flipVertex v p, fun ib hib => ?_, fun u' hu' => ?_⟩
    · have hne : ib.1 ≠ p := fun h => hps (mem_image.mpr ⟨ib, hib, h⟩)
      rw [flipVertex_ne _ hne]
      exact hvs ib hib
    · by_cases h : u' = u
      · subst h
        rw [violated_flip_of_mem huE.2]
        exact not_not.mpr hvu
      · rw [violated_flip_of_not_mem (hother u' hu' h)]
        exact hvE u' (mem_erase.mpr ⟨h, hu'⟩)
  · apply hE
    refine ⟨v, hvs, fun u' hu' => ?_⟩
    by_cases h : u' = u
    · subst h
      exact hvu
    · exact hvE u' (mem_erase.mpr ⟨h, hu'⟩)

/-- Every unsatisfiable set of constraints contains a minimal unsatisfiable one. -/
theorem exists_minimal_unsat {T : ParityBoard n ι} {E : Finset ι}
    {s : Finset (Fin n × Bool)} (hE : ¬ Sat T E s) :
    ∃ E' ⊆ E, ¬ Sat T E' s ∧ ∀ u ∈ E', Sat T (E'.erase u) s := by
  classical
  obtain ⟨E', hE', hmin⟩ := (E.powerset.filter fun E' => ¬ Sat T E' s).exists_min_image card
    ⟨E, mem_filter.mpr ⟨mem_powerset_self E, hE⟩⟩
  rw [mem_filter, mem_powerset] at hE'
  refine ⟨E', hE'.1, hE'.2, fun u hu => ?_⟩
  by_contra h
  have h1 := hmin (E'.erase u)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hE'.1), h⟩)
  have h2 := card_erase_lt_of_mem hu
  omega

/-- The constraint `u` holds at every corner of the face `ρ`. -/
def Settled (T : ParityBoard n ι) (ρ : Pattern n) (u : ι) : Prop :=
  ∀ v, ρ.Covers v → u ∉ T.violated v

/-- **Boundary expansion relative to a restriction `ρ`.** Every nonempty set `E` of at most `R`
constraints, none of them settled by `ρ`, has at least `|E| / c` boundary variables that `ρ`
leaves free. At `ρ = ∅` this is ordinary boundary expansion. -/
def RelExpander (T : ParityBoard n ι) (ρ : Pattern n) (R c : ℕ) : Prop :=
  ∀ E : Finset ι, E.Nonempty → E.card ≤ R → (∀ u ∈ E, ¬ Settled T ρ u) →
    E.card ≤ c * (bdry T E \ ρ.support).card

/-- **Small cores.** Under relative expansion, if `E` (at most `R` constraints) has no corner
together with settings `s ⊇ ρ`, then some `E' ⊆ E` already has none, with
`|E'| ≤ c · #(switches of s outside ρ)`. -/
theorem small_core {T : ParityBoard n ι} {ρ : Pattern n} {R c : ℕ} (hR : RelExpander T ρ R c)
    {E : Finset ι} (hER : E.card ≤ R) {s : Finset (Fin n × Bool)} (hρs : ρ.fixed ⊆ s)
    (hE : ¬ Sat T E s) :
    ∃ E' ⊆ E, ¬ Sat T E' s ∧ E'.card ≤ c * (litVars s \ ρ.support).card := by
  obtain ⟨E', hE'E, hE', hmin⟩ := exists_minimal_unsat hE
  refine ⟨E', hE'E, hE', ?_⟩
  rcases E'.eq_empty_or_nonempty with h | hne
  · simp [h]
  have hset : ∀ u ∈ E', ¬ Settled T ρ u := by
    intro u hu hsu
    obtain ⟨v, hvs, hvE⟩ := hmin u hu
    apply hE'
    refine ⟨v, hvs, fun u' hu' => ?_⟩
    by_cases h : u' = u
    · subst h
      exact hsu v fun ib hib => hvs ib (hρs hib)
    · exact hvE u' (mem_erase.mpr ⟨h, hu'⟩)
  refine (hR E' hne ((card_le_card hE'E).trans hER) hset).trans (Nat.mul_le_mul_left _ ?_)
  exact card_le_card (sdiff_subset_sdiff (bdry_subset_of_minimal hE' hmin) le_rfl)

theorem litVars_sdiff_card_le (β ρ : Pattern n) :
    (litVars (β.fixed ∪ ρ.fixed) \ ρ.support).card ≤ β.width := by
  refine (card_le_card ?_).trans β.support_card_le_width
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
  obtain ⟨ib, hib, rfl⟩ := mem_image.mp hi1
  rcases mem_union.mp hib with h | h
  · exact (Pattern.mem_support_iff _ _).mpr ⟨ib.2, h⟩
  · exact absurd ((Pattern.mem_support_iff _ _).mpr ⟨ib.2, h⟩) hi2

/-- **The expansion family.** Faces `β` of width `≤ k` such that every set of at most `c k`
constraints has a corner in `β ∩ ρ`. Under relative expansion up to `R ≥ 2 c k` it is a
`k`-consistency family for the system (and it rejects every face that clashes with `ρ`,
`relFamily_clash`). -/
def relFamily (T : ParityBoard n ι) (ρ : Pattern n) {R c k : ℕ} (hR : RelExpander T ρ R c)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) : ConsistencyFamily (board T) k where
  mem β := β.width ≤ k ∧ ∀ E : Finset ι, E.card ≤ c * k → Sat T E (β.fixed ∪ ρ.fixed)
  empty_mem := by
    refine ⟨by simp [Pattern.width, Pattern.empty], fun E hE => ?_⟩
    by_contra hno
    obtain ⟨E', -, hE', hc⟩ := small_core hR (by omega) subset_union_right hno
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
    have hunsat : ¬ Sat T (E0 ∪ E1) (β.fixed ∪ ρ.fixed) := by
      rintro ⟨v, hv, hvE⟩
      have key : ∀ b, v i = b → Sat T (if b then E1 else E0)
          ((β.assign i b hi).fixed ∪ ρ.fixed) := by
        intro b hb
        refine ⟨v, fun ib hib => ?_, fun u hu => hvE u ?_⟩
        · rcases mem_union.mp hib with h | h
          · rcases mem_insert.mp h with rfl | h'
            · exact hb
            · exact hv ib (mem_union_left _ h')
          · exact hv ib (mem_union_right _ h)
        · cases b
          · exact mem_union_left _ hu
          · exact mem_union_right _ hu
      cases hvi : v i
      · exact hn0 (by simpa using key false hvi)
      · exact hn1 (by simpa using key true hvi)
    obtain ⟨E', hE'sub, hE', hc⟩ := small_core hR
      ((card_union_le _ _).trans (by omega)) subset_union_right hunsat
    have h0 := litVars_sdiff_card_le β ρ
    exact hE' (hs E' (hc.trans (Nat.mul_le_mul_left _ (h0.trans hw.le))))
  avoids := by
    rintro P hP ⟨-, hs⟩
    obtain ⟨u, B, hB, rfl⟩ := mem_board.mp hP
    obtain ⟨v, hv, hvE⟩ := hs {u} (by simpa using hck)
    apply hvE u (mem_singleton_self u)
    refine (T.mem_violated_iff v u).mpr ⟨B, hB, ?_⟩
    exact (Blocker.toPattern_covers_iff B v).mp fun ib hib => hv ib (mem_union_left _ hib)

/-- The expansion family rejects every face that clashes with `ρ`. -/
theorem relFamily_clash (T : ParityBoard n ι) (ρ : Pattern n) {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) {P : Pattern n}
    {j : Fin n} {b : Bool} (hP : (j, b) ∈ P.fixed) (hρ : (j, !b) ∈ ρ.fixed) :
    ¬ (relFamily T ρ hR hk hck).mem P := by
  rintro ⟨-, hs⟩
  obtain ⟨v, hv, -⟩ := hs ∅ (by simp)
  have h1 := hv _ (mem_union_left _ hP)
  have h2 := hv _ (mem_union_right _ hρ)
  simp only at h1 h2
  rw [h1] at h2
  cases b <;> simp at h2

omit [Fintype ι] [DecidableEq ι] in
/-- **Double counting.** Twice the variables read by `E` are at most three times `|E|` plus the
boundary. -/
theorem two_mul_card_biUnion_le (T : ParityBoard n ι) (E : Finset ι) :
    2 * (E.biUnion (vars T)).card ≤ 3 * E.card + (bdry T E).card := by
  set V := E.biUnion (vars T) with hV
  have hsub : bdry T E ⊆ V := by
    intro p hp
    obtain ⟨u, hu⟩ := card_eq_one.mp (mem_filter.mp hp).2
    have : u ∈ E.filter fun u => p ∈ vars T u := by rw [hu]; exact mem_singleton_self u
    exact mem_biUnion.mpr ⟨u, (mem_filter.mp this).1, (mem_filter.mp this).2⟩
  have h1 : ∑ p ∈ V, (2 : ℕ) ≤ ∑ p ∈ V, ((E.filter fun u => p ∈ vars T u).card +
      if p ∈ bdry T E then 1 else 0) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨u, hu, hpu⟩ := mem_biUnion.mp hp
    have hpos : 0 < (E.filter fun u => p ∈ vars T u).card :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hpu⟩⟩
    by_cases hb : p ∈ bdry T E
    · rw [if_pos hb]
      omega
    · rw [if_neg hb]
      have : (E.filter fun u => p ∈ vars T u).card ≠ 1 := fun h =>
        hb (mem_filter.mpr ⟨mem_univ _, h⟩)
      omega
  have h2 : ∑ p ∈ V, (if p ∈ bdry T E then 1 else 0) = (bdry T E).card := by
    rw [sum_ite_mem, inter_eq_right.mpr hsub, card_eq_sum_ones]
  have h3 : ∑ p ∈ V, (E.filter fun u => p ∈ vars T u).card = 3 * E.card := by
    have : ∀ p, (E.filter fun u => p ∈ vars T u).card = ∑ u ∈ E, if p ∈ vars T u then 1 else 0 :=
      fun p => by rw [card_filter]
    simp_rw [this]
    rw [sum_comm]
    have h4 : ∀ u ∈ E, (∑ p ∈ V, if p ∈ vars T u then 1 else 0) = 3 := by
      intro u hu
      rw [← card_filter, ← card_vars T u]
      congr 1
      ext p
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hp => mem_biUnion.mpr ⟨u, hu, hp⟩
    rw [sum_congr rfl h4, sum_const, smul_eq_mul, mul_comm]
  rw [sum_add_distrib, h2, h3] at h1
  simp only [sum_const, smul_eq_mul] at h1
  omega

end XorRigidity

/-! ### Constraint-side expansion of the rigid systems, by counting -/

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

/-! ### The linear 3-XOR family -/

/-! ### The invariant relative to a restriction -/

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The face `A` does not clash with the restriction `ρ`: no setting of `A` is the opposite of
a setting of `ρ`. (In clause terms: `ρ` does not satisfy the clause.) -/
def Compat (ρ A : Pattern n) : Prop := ∀ ib ∈ A.fixed, (ib.1, !ib.2) ∉ ρ.fixed

instance (ρ : Pattern n) : DecidablePred (Compat ρ) := fun A => by
  unfold Compat
  infer_instance

/-- **A checked derivation whose witnesses may depend on the line.** The same rules as
`RedundancyCheckedBy`, but the witness class `S A σ` sees the line `A` it justifies. -/
inductive LineCheckedBy (S : Pattern n → LitSubst n → Prop) (base : Finset (Pattern n)) :
    List (Pattern n) → Prop where
  | nil : LineCheckedBy S base []
  | sieve {A : Pattern n} {L : List (Pattern n)} : LineCheckedBy S base L →
      FamilySieveStep (base ∪ L.toFinset) A → LineCheckedBy S base (A :: L)
  | subst {A : Pattern n} {L : List (Pattern n)} (σ : LitSubst n) : S A σ →
      LineCheckedBy S base L → SRCheck (base ∪ L.toFinset) A σ → LineCheckedBy S base (A :: L)

/-- **SPR-type witnesses** (covering SPR, RAT and BC): a partial assignment fixing no more
variables than the line. An SPR witness has the same domain as the line. -/
def SPRWitness (A : Pattern n) (σ : LitSubst n) : Prop :=
  ∃ ω : Pattern n, ω.width ≤ A.width ∧ σ = LitSubst.ofPattern ω

/-- The part of `B` outside `ρ`. -/
def offPat (ρ B : Pattern n) : Pattern n := subPat B (B.fixed \ ρ.fixed) sdiff_subset

/-- The unit face of the opposite of a setting (the unit clause of a setting of `ρ`). -/
def negUnit (ib : Fin n × Bool) : Pattern n where
  fixed := {(ib.1, !ib.2)}
  consistent := by
    intro i h
    simp only [mem_singleton, Prod.mk.injEq] at h
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := h
    rw [← h1] at h2
    exact Bool.noConfusion h2

/-- **The family restricted by `ρ`.** The parts outside `ρ` of the faces that do not clash with
`ρ`, together with the unit faces of `ρ`. -/
def restrictFam (ρ : Pattern n) (G : Finset (Pattern n)) : Finset (Pattern n) :=
  (G.filter (Compat ρ)).image (offPat ρ) ∪ ρ.fixed.image negUnit

/-- The settings of `ρ` can be added to a unit refutation from the restricted family. -/
theorem unitRefutable_of_union {ρ : Pattern n} {G : Finset (Pattern n)}
    {s : Finset (Fin n × Bool)} (h : UnitRefutable (restrictFam ρ G) (s ∪ ρ.fixed)) :
    UnitRefutable (restrictFam ρ G) s := by
  suffices ∀ t ⊆ ρ.fixed, UnitRefutable (restrictFam ρ G) (s ∪ t) →
      UnitRefutable (restrictFam ρ G) s from this _ subset_rfl h
  intro t
  induction t using Finset.induction_on with
  | empty => intro _ h; simpa using h
  | @insert l t hl ih =>
    intro ht h
    refine ih ((subset_insert _ _).trans ht) ?_
    obtain ⟨i, b⟩ := l
    have hB : negUnit (i, b) ∈ restrictFam ρ G :=
      mem_union_right _ (mem_image.mpr ⟨_, ht (mem_insert_self _ _), rfl⟩)
    refine .unit i (!b) hB (by simp [negUnit]) ?_
    rw [Bool.not_not, ← union_insert]
    exact h

/-- **Unit propagation survives the restriction.** A face that unit propagation refutes from
`G` is refuted, together with `ρ`, from the restricted family: a face of `G` that clashes with
`ρ` can never fire once the settings of `ρ` are on the trail. -/
theorem unitRefutable_restrict {ρ : Pattern n} {G : Finset (Pattern n)}
    {s : Finset (Fin n × Bool)} (h : UnitRefutable G s) :
    UnitRefutable (restrictFam ρ G) (s ∪ ρ.fixed) := by
  induction h with
  | @conflict s B hB hsub =>
    by_cases hc : Compat ρ B
    · refine .conflict (B := offPat ρ B)
        (mem_union_left _ (mem_image.mpr ⟨B, mem_filter.mpr ⟨hB, hc⟩, rfl⟩)) ?_
      exact sdiff_subset.trans (hsub.trans subset_union_left)
    · unfold Compat at hc
      push Not at hc
      obtain ⟨⟨i, b⟩, hib, hρ⟩ := hc
      have h1 : (i, b) ∈ s ∪ ρ.fixed := mem_union_left _ (hsub hib)
      have h2 : (i, !b) ∈ s ∪ ρ.fixed := mem_union_right _ hρ
      cases b
      · exact .clash i h2 h1
      · exact .clash i h1 h2
  | clash i ht hf => exact .clash i (mem_union_left _ ht) (mem_union_left _ hf)
  | @unit s B i b hB hsub _ ih =>
    rw [insert_union] at ih
    by_cases hc : Compat ρ B
    · refine .unit i b (B := offPat ρ B)
        (mem_union_left _ (mem_image.mpr ⟨B, mem_filter.mpr ⟨hB, hc⟩, rfl⟩)) ?_ ih
      intro ib hib
      rcases mem_insert.mp (hsub (mem_sdiff.mp hib).1) with h | h
      · exact h ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ h)
    · unfold Compat at hc
      push Not at hc
      obtain ⟨⟨j, c⟩, hjc, hρ⟩ := hc
      rcases mem_insert.mp (hsub hjc) with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rwa [insert_eq_of_mem (mem_union_right _ hρ)] at ih
      · have h1 : (j, c) ∈ s ∪ ρ.fixed := mem_union_left _ h
        have h2 : (j, !c) ∈ s ∪ ρ.fixed := mem_union_right _ hρ
        cases c
        · exact .clash j h2 h1
        · exact .clash j h1 h2

/-! ### Size from restrictions -/

end XorRigidity

end Redundancy
