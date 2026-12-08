import Redundancy.Systems.SubstitutionRedundancy

/-!
# Consistency families and expansion

Consistency families as the invariant of SR⁻ width lower bounds, and an expansion-based rigidity
lemma for witnesses that move few variables. Used for Theorems 1 and 2.
-/

/-! ## SR⁻ width lower bounds from consistency families and unique-neighbour expansion

proved: if every narrow SR⁻ line is RUP (`SRMinusBlocking`), narrow SR⁻
collapses to narrow resolution. proved blocking at widths `1, 2, 3` on rigid systems by
local sparsity (`LS_k`), which reaches only width `O(log n)`. This section replaces the RUP target
with a weaker target that is all a width lower bound needs. It also proves that target for a natural
class of witnesses using expansion only, with no local sparsity.

* **Consistency families** (`ConsistencyFamily F k`). A family `H` of faces has these properties:
  - it contains the whole cube;
  - it is closed under coarsening;
  - it can always be extended by one more variable below width `k`;
  - it contains no blanket of `F`.

  These are Atserias–Dalmau's Duplicator strategies for the `k`-pebble game. Every face that the
  sieve derives within width `< k` lies outside `H`
  (`ConsistencyFamily.not_mem_of_narrowDerivable`).
  The same holds for every RUP face of a family of faces outside `H`
  (`ConsistencyFamily.not_mem_of_unitRefutable`).
  The canonical family is "the faces of width `≤ k` that the sieve does not derive within width `k`"
  (`resolutionFamily`). It exists exactly when there is no width-`k` sieve refutation.
* **The SR step keeps the invariant under rigidity** (`FamilyRigid S H w`). This is a property of
  the system alone, with no derivation quantified. For every face `C ∈ H` of width `≤ w` and every
  witness `σ` in the class `S`, some `P ∈ F ∪ {C}` has the following properties:
  - `σ` reaches `P`;
  - the face "`C` and `σ` lands in `P`" extends to a member of `H`.

  Under this, every line of an SR⁻ derivation with witnesses in `S` and lines of width `≤ w` lies
  outside `H` (`RedundancyCheckedBy.not_mem_of_familyRigid`). So there is no such refutation
  (`RedundancyCheckedBy.not_refutes_of_familyRigid`).
* **Expansion gives rigidity for witnesses that move few variables**
  (`familyRigid_movesAtMost`). Take a parity system in which every nonempty set of at most `s`
  variables
  has a unique-neighbour constraint (`HasUniqueNbr T s`). There `FamilyRigid (MovesAtMost s) H w`
  holds for every consistency family `H` of width `k ≥ w + 2s + 3`.

  The proof is the Ben-Sasson–Wigderson flip argument:
  - extend `C` to a locally consistent `β` on the moved variables and their sources;
  - either `σ(β)` stays in `C`;
  - or `σ` changes `β` exactly on a nonempty set `D` of at most `s` moved variables;
  - a unique neighbour of `D` is then violated by `σ(β)`, and is satisfied by every member of `H`
    that sees it.

  PR witnesses `ω` move only `ω`'s variables (`movesAtMost_ofPattern`), and an SPR⁻ (hence RAT⁻,
  BC⁻)
  line of width `≤ w` has a witness of width `≤ w`. So `s = w` covers narrow SPR⁻.
* **Assembly.**

- These are *width* lower bounds for SR⁻ restricted to witnesses that move few variables. They are
  not size lower bounds; the size lower bounds come from the counting over restrictions of
  Section 4.

Contents: families; the SR step; expansion rigidity; assembly. -/

namespace Redundancy

namespace XorExpansion

open NearAutomorphism

variable {n : ℕ}

/-! ### Consistency families -/

/-- **A `k`-consistency family for the blankets `F`** (a Duplicator strategy for the existential
`k`-pebble game, Atserias–Dalmau 2008). It has four properties:
- it contains the whole cube;
- it is closed under coarsening;
- it is extendable by one variable below width `k`;
- it never contains a blanket of `F`.

Members are "locally consistent partial assignments". -/
structure ConsistencyFamily (F : Finset (Pattern n)) (k : ℕ) where
  /-- Membership. -/
  mem : Pattern n → Prop
  empty_mem : mem (Pattern.empty n)
  down : ∀ {R β : Pattern n}, mem β → R.Le β → mem R
  extend : ∀ {β : Pattern n}, mem β → β.width < k → ∀ (i : Fin n) (hi : β.Free i),
    ∃ b, mem (β.assign i b hi)
  avoids : ∀ P ∈ F, ¬ mem P

/-- If every corner of the face `R` lies in `P`, then `P` fixes a subset of what `R` fixes. -/
theorem le_of_covers {R P : Pattern n} (h : ∀ v, R.Covers v → P.Covers v) : P.Le R := by
  rintro ⟨j, c⟩ hjc
  by_contra hn
  set v : Vertex n := fun i => if i = j then !c else decide ((i, true) ∈ R.fixed) with hv
  have hRv : R.Covers v := by
    rintro ⟨i, b⟩ hib
    by_cases hij : i = j
    · subst hij
      have hbc : b ≠ c := fun hbc => hn (hbc ▸ hib)
      simp only [hv, if_pos rfl]
      cases b <;> cases c <;> simp_all
    · simp only [hv, if_neg hij]
      cases b
      · simpa using fun ht => R.consistent i ⟨ht, hib⟩
      · simpa using hib
  have := h v hRv _ hjc
  simp [hv] at this

/-- The corner of a face that sets every free variable to `false`. -/
def vtx (β : Pattern n) : Vertex n := fun i => decide ((i, true) ∈ β.fixed)

theorem covers_vtx (β : Pattern n) : β.Covers (vtx β) := by
  rintro ⟨i, b⟩ h
  cases b
  · simpa [vtx] using fun ht => β.consistent i ⟨ht, h⟩
  · simpa [vtx] using h

theorem mem_fixed_vtx {β : Pattern n} {i : Fin n} (hi : i ∈ β.support) :
    (i, vtx β i) ∈ β.fixed := by
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff β i).mp hi
  have := covers_vtx β _ hb
  simp only at this
  rw [this]
  exact hb

theorem support_mono {β β' : Pattern n} (h : β.Le β') : β.support ⊆ β'.support := by
  intro i hi
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff β i).mp hi
  exact (Pattern.mem_support_iff β' i).mpr ⟨b, h hb⟩

theorem vtx_eq_of_le {β β' : Pattern n} (h : β.Le β') {i : Fin n} (hi : i ∈ β.support) :
    vtx β' i = vtx β i :=
  covers_vtx β' _ (h (mem_fixed_vtx hi))

/-- The face whose settings are a subset `s` of the settings of `β`. -/
def subPat (β : Pattern n) (s : Finset (Fin n × Bool)) (hs : s ⊆ β.fixed) : Pattern n where
  fixed := s
  consistent i h := β.consistent i ⟨hs h.1, hs h.2⟩

theorem subPat_le (β : Pattern n) (s : Finset (Fin n × Bool)) (hs : s ⊆ β.fixed) :
    (subPat β s hs).Le β := hs

namespace ConsistencyFamily

variable {F : Finset (Pattern n)} {k : ℕ}

/-- A member of width `< k` extends to a member that fixes the variable `i`, at the price of at most
one setting. -/
theorem exists_fixing (H : ConsistencyFamily F k) {β : Pattern n} (hβ : H.mem β)
    (hw : β.width < k) (i : Fin n) :
    ∃ β', H.mem β' ∧ β.Le β' ∧ β'.width ≤ β.width + 1 ∧ i ∈ β'.support := by
  by_cases hi : β.Free i
  · obtain ⟨b, hb⟩ := H.extend hβ hw i hi
    refine ⟨_, hb, Pattern.le_assign β i b hi, ?_, ?_⟩
    · unfold Pattern.width Pattern.assign
      exact Finset.card_insert_le _ _
    · exact (Pattern.mem_support_iff _ i).mpr ⟨b, Finset.mem_insert_self _ _⟩
  · refine ⟨β, hβ, fun _ h => h, by omega, ?_⟩
    rw [Pattern.mem_support_iff]
    unfold Pattern.Free at hi
    by_cases ht : (i, true) ∈ β.fixed
    · exact ⟨true, ht⟩
    · exact ⟨false, by tauto⟩

/-- A member extends to a member fixing every variable of `X`, at the price of `|X|` settings. -/
theorem extend_to (H : ConsistencyFamily F k) (X : Finset (Fin n)) {β : Pattern n}
    (hβ : H.mem β) (hw : β.width + X.card ≤ k) :
    ∃ β', H.mem β' ∧ β.Le β' ∧ β'.width ≤ β.width + X.card ∧ X ⊆ β'.support := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨β, hβ, fun _ h => h, by simp, by simp⟩
  | @insert a X ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hw ⊢
    obtain ⟨β1, h1, hle1, hw1, hX1⟩ := ih (by omega)
    obtain ⟨β2, h2, hle2, hw2, ha2⟩ := H.exists_fixing h1 (by omega) a
    refine ⟨β2, h2, fun _ h => hle2 (hle1 h), by omega, ?_⟩
    exact Finset.insert_subset ha2 (hX1.trans (support_mono hle2))

/-- **The invariant: derived faces lie outside the family.** If no face of `base` is in `H`, every
face derived by the sieve within width `k' < k` is outside `H`. (This is the Atserias–Dalmau
direction "Duplicator wins ⇒ no narrow resolution refutation".) -/
theorem not_mem_of_narrowDerivable (H : ConsistencyFamily F k) {base : List (Pattern n)}
    {k' : ℕ} (hbase : ∀ P ∈ base, ¬ H.mem P) (hk : k' < k) {R : Pattern n}
    (h : NarrowDerivable base k' (Pattern.empty n) R) : ¬ H.mem R := by
  induction h with
  | hyp hP _ _ hcov => exact fun hR => hbase _ hP (H.down hR (le_of_covers hcov))
  | refine _ _ _ hcov ih => exact fun hR => ih (H.down hR (le_of_covers hcov))
  | @merge R P0 P1 i b _ _ _ hc hc0 hc1 ih0 ih1 =>
    intro hR
    rw [Pattern.card_sdiff_empty] at hc
    obtain ⟨β, hβ, hle, -, hi⟩ := H.exists_fixing hR (by omega) i
    obtain ⟨c, hc'⟩ := (Pattern.mem_support_iff β i).mp hi
    have hcov : ∀ v, β.Covers v → R.Covers v ∧ v i = c := fun v hv =>
      ⟨Pattern.covers_of_le hle v hv, hv _ hc'⟩
    by_cases hcb : c = b
    · subst hcb
      exact ih0 (H.down hβ (le_of_covers fun v hv => hc0 v (hcov v hv).1 (hcov v hv).2))
    · have hcb' : c = !b := by cases b <;> cases c <;> simp_all
      subst hcb'
      exact ih1 (H.down hβ (le_of_covers fun v hv => hc1 v (hcov v hv).1 (hcov v hv).2))

/-- **RUP faces lie outside the family.** If every face of `G` is outside `H` and fixes at most `m`
variables, a face `C` refuted by unit propagation from `G` is outside `H` once
`|C| + m + 1 < k`. -/
theorem not_mem_of_unitRefutable (H : ConsistencyFamily F k) {G : Finset (Pattern n)}
    (hG : ∀ P ∈ G, ¬ H.mem P) {m : ℕ} (hGw : ∀ P ∈ G, P.width ≤ m) {C : Pattern n}
    (hC : UnitRefutable G C.fixed) (hk : C.width + m + 1 < k) : ¬ H.mem C := by
  have hG' : ∀ P ∈ G, NarrowDerivable G.toList (C.width + m + 1) (Pattern.empty n) P :=
    fun P hP => .hyp (Finset.mem_toList.mpr hP) (Pattern.empty_le P)
      (by rw [Pattern.card_sdiff_empty]; have := hGw P hP; omega) fun _ h => h
  exact H.not_mem_of_narrowDerivable (fun P hP => hG P (Finset.mem_toList.mp hP)) hk
    (hC.narrowDerivable hG' hGw le_rfl)

end ConsistencyFamily

/-! ### The SR step keeps the invariant under rigidity -/

theorem card_pull_le (σ : LitSubst n) (s : Finset (Fin n × Bool)) :
    (σ.pull s).card ≤ s.card := by
  unfold LitSubst.pull
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ ib ∈ s, (LitSubst.litPull (σ ib.1) ib.2).card ≤ ∑ _ib ∈ s, 1 :=
        Finset.sum_le_sum fun ib _ => by cases σ ib.1 <;> simp [LitSubst.litPull]
    _ = s.card := by simp

/-- **Rigidity of the system relative to a consistency family** (for witnesses in the class `S`, at
width `w`). For every face `C` of width `≤ w` in `H` and every witness `σ` in `S`, some `P` among
the blankets of `F` and `C` itself has two properties:
- `σ` reaches `P` (does not kill it);
- "inside `C`, and sent into `P` by `σ`" extends to a member of `H`.

In words: `σ` cannot carry every locally consistent corner of `C` to a locally consistent corner
outside `C`. This is a property of the system alone; no derivation is quantified. -/
def FamilyRigid {F : Finset (Pattern n)} {k : ℕ} (S : LitSubst n → Prop)
    (H : ConsistencyFamily F k) (w : ℕ) : Prop :=
  ∀ (C : Pattern n) (σ : LitSubst n), C.width ≤ w → H.mem C → S σ →
    ∃ P ∈ insert C F, ¬ σ.Kills P.fixed ∧
      ∃ β, H.mem β ∧ C.fixed ∪ σ.pull P.fixed ⊆ β.fixed

/-! ### Expansion gives rigidity for witnesses that move few variables -/

/-- The variables a substitution moves: those not sent to themselves unnegated. -/
def moved (σ : LitSubst n) : Finset (Fin n) :=
  Finset.univ.filter fun i => σ i ≠ .inr (i, false)

/-- **The witness moves at most `s` variables.** -/
def MovesAtMost (s : ℕ) (σ : LitSubst n) : Prop := (moved σ).card ≤ s

/-- The variable a substituted value reads, if any. -/
def srcVar : Bool ⊕ (Fin n × Bool) → Finset (Fin n)
  | .inl _ => ∅
  | .inr p => {p.1}

/-- The variables read by the values of `σ` on `M`. -/
def sources (σ : LitSubst n) (M : Finset (Fin n)) : Finset (Fin n) :=
  M.biUnion fun i => srcVar (σ i)

theorem card_sources_le (σ : LitSubst n) (M : Finset (Fin n)) : (sources σ M).card ≤ M.card := by
  unfold sources
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ i ∈ M, (srcVar (σ i)).card ≤ ∑ _i ∈ M, 1 :=
        Finset.sum_le_sum fun i _ => by cases σ i <;> simp [srcVar]
    _ = M.card := by simp

theorem eq_of_not_mem_moved {σ : LitSubst n} {i : Fin n} (h : i ∉ moved σ) :
    σ i = .inr (i, false) := by
  simpa [moved] using h

/-- A PR witness moves only the variables it fixes. -/
theorem movesAtMost_ofPattern (ω : Pattern n) : MovesAtMost ω.width (LitSubst.ofPattern ω) := by
  refine (Finset.card_le_card ?_).trans ω.support_card_le_width
  intro i hi
  rw [Pattern.mem_support_iff]
  by_contra hno
  push Not at hno
  have : LitSubst.ofPattern ω i = .inr (i, false) := by
    simp [LitSubst.ofPattern, hno true, hno false]
  exact (Finset.mem_filter.mp hi).2 this

/-- **PR witnesses of width at most `s`** (for SPR⁻ lines of width `≤ s`, hence RAT⁻ and BC⁻ lines:
the witness fixes only variables of the line). -/
def PRWidthAtMost (s : ℕ) (σ : LitSubst n) : Prop :=
  ∃ ω : Pattern n, ω.width ≤ s ∧ σ = LitSubst.ofPattern ω

/-- If the face `P` holds at the image of the corner `vtx β`, and every variable that `σ` reads on
`P` is fixed by `β`, then `σ` reaches `P` and its pull-back lies in `β`. -/
theorem pull_subset (β : Pattern n) (σ : LitSubst n) (P : Pattern n)
    (hcov : P.Covers (σ.apply (vtx β)))
    (hsrc : ∀ ib ∈ P.fixed, srcVar (σ ib.1) ⊆ β.support) :
    ¬ σ.Kills P.fixed ∧ σ.pull P.fixed ⊆ β.fixed := by
  obtain ⟨hk, hp⟩ := LitSubst.holds_pull (σ := σ) (s := P.fixed) (v := vtx β)
    (fun ib hib => hcov ib hib)
  refine ⟨hk, fun jb hjb => ?_⟩
  obtain ⟨ib, hib, hmem⟩ := Finset.mem_biUnion.mp hjb
  have hsrc' := hsrc ib hib
  cases hσ : σ ib.1 with
  | inl c => simp [hσ, LitSubst.litPull] at hmem
  | inr p =>
    rw [hσ] at hmem hsrc'
    simp only [LitSubst.litPull, Finset.mem_singleton] at hmem
    have hps : p.1 ∈ β.support := hsrc' (by simp [srcVar])
    subst hmem
    have hv := hp _ hjb
    simp only at hv
    rw [← hv]
    exact mem_fixed_vtx hps

variable {ι : Type*} [Fintype ι]

/-- **Unique neighbours up to `s`.** Every nonempty set of at most `s` variables meets some
constraint in exactly one variable. (On a Tseitin formula: the graph has girth `> s`.) -/
def HasUniqueNbr (T : ParityBoard n ι) (s : ℕ) : Prop :=
  ∀ D : Finset (Fin n), D.Nonempty → D.card ≤ s → ∃ u, (vars T u ∩ D).card = 1

/-- Flipping an odd number of the three variables of a satisfied constraint violates it. -/
theorem xor_flip_one (a1 a2 a3 d1 d2 d3 ch : Bool) (h1 : ¬ ((a1 ^^ a2) ^^ a3) = ch)
    (h2 : ((d1 ^^ d2) ^^ d3) = true) : (((a1 ^^ d1) ^^ (a2 ^^ d2)) ^^ (a3 ^^ d3)) = ch := by
  revert a1 a2 a3 d1 d2 d3 ch
  decide

/-- A member of a consistency family of the system that fixes every variable of a constraint
satisfies that constraint. -/
theorem not_violated_of_mem {T : ParityBoard n ι} {k : ℕ} (H : ConsistencyFamily (board T) k)
    {β : Pattern n} (hβ : H.mem β) {u : ι} (hu : vars T u ⊆ β.support) :
    u ∉ T.violated (vtx β) := by
  intro hv
  obtain ⟨B, hB, hBv⟩ := (T.mem_violated_iff _ u).mp hv
  have hBu := mem_group.mp hB
  have hle : B.toPattern.Le β := by
    intro ib hib
    have hcov := (Blocker.toPattern_covers_iff B (vtx β)).mpr hBv ib hib
    have hvar : ib.1 ∈ vars T u := by
      simp only [Blocker.toPattern, Finset.mem_insert, Finset.mem_singleton] at hib
      rcases hib with rfl | rfl | rfl <;> simp [vars, hBu.1, hBu.2.1, hBu.2.2.1]
    have := mem_fixed_vtx (hu hvar)
    rw [hcov] at this
    exact this
  exact H.avoids _ (mem_board.mpr ⟨u, B, hB, rfl⟩) (H.down hβ hle)

/-- **Expansion rigidity for witnesses that move few variables.** On a parity system with unique
neighbours up to `s`, every `k`-consistency family with `w + 2s + 3 ≤ k` is rigid at width `w` for
witnesses moving at most `s` variables. No local sparsity is used. -/
theorem familyRigid_movesAtMost (T : ParityBoard n ι) {k w s : ℕ}
    (H : ConsistencyFamily (board T) k) (hU : HasUniqueNbr T s) (hk : w + 2 * s + 3 ≤ k) :
    FamilyRigid (MovesAtMost s) H w := by
  intro C σ hCw hC hσ
  set X := moved σ ∪ sources σ (moved σ) with hX
  have hXc : X.card ≤ 2 * s := by
    rw [hX]
    have := Finset.card_union_le (moved σ) (sources σ (moved σ))
    have := card_sources_le σ (moved σ)
    have : (moved σ).card ≤ s := hσ
    omega
  have hCw' : C.width ≤ w := hCw
  obtain ⟨β, hβ, hCβ, hβw, hXβ⟩ := H.extend_to X hC (by omega)
  have hsrc : ∀ i ∈ moved σ, srcVar (σ i) ⊆ β.support := fun i hi =>
    (Finset.subset_biUnion_of_mem (fun i => srcVar (σ i)) hi).trans
      (Finset.subset_union_right.trans hXβ)
  have hmovβ : moved σ ⊆ β.support := Finset.subset_union_left.trans hXβ
  have hCsupp : C.support ⊆ β.support := support_mono hCβ
  set v := vtx β with hv
  set y := σ.apply v with hy
  by_cases hyC : C.Covers y
  · -- `σ` keeps the corner in `C`: take `P = C`.
    have hsrcC : ∀ ib ∈ C.fixed, srcVar (σ ib.1) ⊆ β.support := by
      intro ib hib
      by_cases hm : ib.1 ∈ moved σ
      · exact hsrc _ hm
      · rw [eq_of_not_mem_moved hm]
        simpa [srcVar] using hCsupp ((Pattern.mem_support_iff C ib.1).mpr ⟨ib.2, hib⟩)
    obtain ⟨hkill, hpull⟩ := pull_subset β σ C hyC hsrcC
    exact ⟨C, Finset.mem_insert_self _ _, hkill, β, hβ, Finset.union_subset hCβ hpull⟩
  · -- `σ` changes the corner on a nonempty set `D` of moved variables.
    set D := (moved σ).filter fun i => y i ≠ v i with hD
    have hDne : D.Nonempty := by
      have : ∃ ib ∈ C.fixed, y ib.1 ≠ ib.2 := by
        by_contra hno
        push Not at hno
        exact hyC hno
      obtain ⟨⟨i, b⟩, hib, hyi⟩ := this
      have hvi : v i = b := covers_vtx β _ (hCβ hib)
      have hm : i ∈ moved σ := by
        by_contra hm
        apply hyi
        simp only [hy, LitSubst.apply, eq_of_not_mem_moved hm, LitSubst.eval, Bool.xor_false]
        exact hvi
      exact ⟨i, Finset.mem_filter.mpr ⟨hm, by rw [hvi]; exact hyi⟩⟩
    have hDs : D.card ≤ s := (Finset.card_filter_le _ _).trans hσ
    obtain ⟨u, hu⟩ := hU D hDne hDs
    obtain ⟨β', hβ', hle, hβ'w, hu'⟩ := H.extend_to (vars T u) hβ
      (by rw [card_vars]; omega)
    set v' := vtx β' with hv'
    set y' := σ.apply v' with hy'
    have hagree : ∀ i ∈ β.support, v' i = v i := fun i hi => vtx_eq_of_le hle hi
    have hflip : ∀ p, y' p = (v' p ^^ decide (p ∈ D)) := by
      intro p
      by_cases hm : p ∈ moved σ
      · have hyy : y' p = y p := by
          simp only [hy', hy, LitSubst.apply]
          have hs := hsrc p hm
          cases hσp : σ p with
          | inl c => rfl
          | inr q =>
            rw [hσp] at hs
            simp only [LitSubst.eval]
            rw [hagree q.1 (hs (by simp [srcVar]))]
        rw [hyy, hagree p (hmovβ hm)]
        by_cases hpD : p ∈ D
        · have hne := (Finset.mem_filter.mp hpD).2
          rw [decide_eq_true hpD]
          cases hyp : y p <;> cases hvp : v p <;> simp_all
        · have heq : y p = v p := by
            by_contra hne
            exact hpD (Finset.mem_filter.mpr ⟨hm, hne⟩)
          rw [decide_eq_false hpD, heq, Bool.xor_false]
      · have hpD : p ∉ D := fun h => hm (Finset.mem_filter.mp h).1
        simp only [hy', LitSubst.apply, eq_of_not_mem_moved hm, LitSubst.eval, Bool.xor_false,
          decide_eq_false hpD]
    have hsat := not_violated_of_mem H hβ' hu'
    have hodd := (odd_iff_xor T u D).mp (by rw [hu]; exact odd_one)
    have hviol : u ∈ T.violated y' := by
      rw [mem_violated] at hsat ⊢
      rw [hflip, hflip, hflip]
      exact xor_flip_one _ _ _ _ _ _ _ hsat hodd
    obtain ⟨B, hB, hBy⟩ := (T.mem_violated_iff _ u).mp hviol
    have hBu := mem_group.mp hB
    have hsrcB : ∀ ib ∈ B.toPattern.fixed, srcVar (σ ib.1) ⊆ β'.support := by
      intro ib hib
      have hvar : ib.1 ∈ vars T u := by
        simp only [Blocker.toPattern, Finset.mem_insert, Finset.mem_singleton] at hib
        rcases hib with rfl | rfl | rfl <;> simp [vars, hBu.1, hBu.2.1, hBu.2.2.1]
      by_cases hm : ib.1 ∈ moved σ
      · exact (hsrc _ hm).trans (support_mono hle)
      · rw [eq_of_not_mem_moved hm]
        simpa [srcVar] using hu' hvar
    obtain ⟨hkill, hpull⟩ := pull_subset β' σ B.toPattern
      ((Blocker.toPattern_covers_iff B _).mpr hBy) hsrcB
    exact ⟨B.toPattern, Finset.mem_insert_of_mem (mem_board.mpr ⟨u, B, hB, rfl⟩), hkill, β',
      hβ', Finset.union_subset (fun _ h => hle (hCβ h)) hpull⟩

/-! ### Assembly -/

theorem board_width_le (T : ParityBoard n ι) : ∀ P ∈ board T, P.width ≤ 3 := by
  intro P hP
  obtain ⟨u, B, -, rfl⟩ := mem_board.mp hP
  exact B.toPattern_width.le

end XorExpansion

end Redundancy
