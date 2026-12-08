import Redundancy.Foundations.Resolution

/-!
# Faces and substitutions on a subcube

Faces, substitutions and checked steps read back from a larger cube to a subcube. Used for the
simulations with spare variables (Theorem 9, Proposition 17).
-/

open Computability Turing

universe u

namespace Redundancy

section UntwistBridge

variable {N : ℕ}

/-! ### The checker, sound and complete -/

/-- Whether a substitution never lands in a face can be checked setting by setting. -/
instance LitSubst.decidableKills (σ : LitSubst N) (s : Finset (Fin N × Bool)) :
    Decidable (σ.Kills s) := by
  unfold LitSubst.Kills; infer_instance

/-- **Half a face lies inside a blanket**, checked on the settings: the half of `A` with variable
`i` at `b` is empty (because `A` sets `i` to `!b`), or every setting of `P` is a setting of
that half. -/
def halfInB (P A : Pattern N) (i : Fin N) (b : Bool) : Bool :=
  decide ((i, !b) ∈ A.fixed) || decide (P.fixed ⊆ insert (i, b) A.fixed)

/-- The check on settings is exactly the statement about corners. -/
theorem halfInB_iff {P A : Pattern N} {i : Fin N} {b : Bool} :
    halfInB P A i b = true ↔ ∀ v : Vertex N, A.Covers v ∧ v i = b → P.Covers v := by
  simp only [halfInB, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hA | hsub) v ⟨hAv, hvi⟩
    · have := hAv _ hA
      simp only at this
      rw [hvi] at this
      cases b <;> simp at this
    · intro ib hib
      rcases Finset.mem_insert.mp (hsub hib) with rfl | h
      · exact hvi
      · exact hAv ib h
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hA, hsub⟩ := hcon
    obtain ⟨⟨j, c⟩, hjP, hjA⟩ := Finset.not_subset.mp hsub
    let v : Vertex N := fun x => if x = j then !c else if x = i then b
      else decide ((x, true) ∈ A.fixed)
    have hAv : A.Covers v := by
      rintro ⟨x, d⟩ hxd
      simp only [v]
      by_cases hxj : x = j
      · subst hxj
        simp only [if_true]
        have : d ≠ c := fun hdc => hjA (Finset.mem_insert_of_mem (hdc ▸ hxd))
        cases c <;> cases d <;> simp_all
      · simp only [hxj, if_false]
        by_cases hxi : x = i
        · subst hxi
          simp only [if_true]
          cases b <;> cases d <;> simp_all
        · simp only [hxi, if_false]
          cases d
          · have := A.consistent x
            simp only [decide_eq_false_iff_not]
            exact fun ht => this ⟨ht, hxd⟩
          · simpa using hxd
    have hvi : v i = b := by
      simp only [v]
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        have : c ≠ b := fun hcb => hjA (by rw [hcb]; exact Finset.mem_insert_self _ _)
        cases b <;> cases c <;> simp_all
      · simp [hij]
    have := h v ⟨hAv, hvi⟩ _ hjP
    simp [v] at this

/-! ### The cost -/

end UntwistBridge

/-! ### Bits -/

/-! ### The verifier -/

end Redundancy

namespace Redundancy

/-! ### Variable pruning -/

section SwitchPruning

variable {n m : ℕ}

/-- Placing a setting of the small cube on the large cube along `e`. -/
def litLift (e : Fin n ↪ Fin m) (x : Fin n × Bool) : Fin m × Bool := (e x.1, x.2)

theorem litLift_injective (e : Fin n ↪ Fin m) : Function.Injective (litLift e) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [litLift, Prod.mk.injEq] at h
  rw [e.injective h.1, h.2]

/-- The settings of `S` on variables in the range of `e`, read on the small cube. -/
def restrSettings (e : Fin n ↪ Fin m) (S : Finset (Fin m × Bool)) : Finset (Fin n × Bool) :=
  Finset.univ.filter fun x => litLift e x ∈ S

@[simp] theorem mem_restrSettings {e : Fin n ↪ Fin m} {S : Finset (Fin m × Bool)}
    {x : Fin n × Bool} : x ∈ restrSettings e S ↔ litLift e x ∈ S := by
  simp [restrSettings]

theorem Pattern.lift_fixed (e : Fin n ↪ Fin m) (P : Pattern n) :
    (P.lift e).fixed = P.fixed.image (litLift e) := rfl

theorem restrSettings_image (e : Fin n ↪ Fin m) (s : Finset (Fin n × Bool)) :
    restrSettings e (s.image (litLift e)) = s := by
  ext x
  simp [(litLift_injective e).mem_finset_image]

theorem restrSettings_union (e : Fin n ↪ Fin m) (S T : Finset (Fin m × Bool)) :
    restrSettings e (S ∪ T) = restrSettings e S ∪ restrSettings e T := by
  ext x
  simp

theorem restrSettings_insert_lift (e : Fin n ↪ Fin m) (S : Finset (Fin m × Bool)) (i : Fin n)
    (b : Bool) : restrSettings e (insert (e i, b) S) = insert (i, b) (restrSettings e S) := by
  ext ⟨j, c⟩
  simp [litLift]

theorem restrSettings_insert_of_notMem_range (e : Fin n ↪ Fin m) (S : Finset (Fin m × Bool))
    {i : Fin m} (hi : i ∉ Set.range e) (b : Bool) :
    restrSettings e (insert (i, b) S) = restrSettings e S := by
  ext ⟨j, c⟩
  simp only [mem_restrSettings, Finset.mem_insert, litLift, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · exact absurd ⟨j, rfl⟩ hi
    · exact h
  · exact Or.inr

theorem image_litLift_subset_iff {e : Fin n ↪ Fin m} {T : Finset (Fin n × Bool)}
    {S : Finset (Fin m × Bool)} : T.image (litLift e) ⊆ S ↔ T ⊆ restrSettings e S := by
  constructor
  · intro h x hx
    exact mem_restrSettings.mpr (h (Finset.mem_image_of_mem _ hx))
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact mem_restrSettings.mp (h hx)

/-- A face of the large cube that sets only variables in the range of `e`. -/
def Pattern.InRange (e : Fin n ↪ Fin m) (P : Pattern m) : Prop :=
  ∀ x ∈ P.fixed, x.1 ∈ Set.range e

theorem Pattern.lift_inRange (e : Fin n ↪ Fin m) (P : Pattern n) : (P.lift e).InRange e := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨y.1, rfl⟩

theorem Pattern.lift_lift {k : ℕ} (e : Fin n ↪ Fin m) (e' : Fin m ↪ Fin k) (P : Pattern n) :
    (P.lift e).lift e' = P.lift (e.trans e') := by
  apply Pattern.eq_of_fixed_eq
  simp only [Pattern.lift_fixed, Finset.image_image]
  rfl

/-- **Unit propagation reflects to the small cube.** A unit-propagation refutation from lifted
blankets, of a face that sets no variable outside the range of `e` both ways, restricts to a
refutation on the small cube. -/
theorem UnitRefutable.reflect {e : Fin n ↪ Fin m} {G : Finset (Pattern n)}
    {S : Finset (Fin m × Bool)} (h : UnitRefutable (G.image (Pattern.lift e)) S)
    (hS : ∀ j, j ∉ Set.range e → ¬ ((j, true) ∈ S ∧ (j, false) ∈ S)) :
    UnitRefutable G (restrSettings e S) := by
  induction h with
  | conflict hB hsub =>
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    exact .conflict hB' (image_litLift_subset_iff.mp hsub)
  | @clash S i ht hf =>
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i', rfl⟩ := hi
      exact .clash i' (mem_restrSettings.mpr ht) (mem_restrSettings.mpr hf)
    · exact absurd ⟨ht, hf⟩ (hS i hi)
  | @unit S B i b hB hsub _ ih =>
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i', rfl⟩ := hi
      refine .unit i' b hB' ?_ ?_
      · have := image_litLift_subset_iff.mp hsub
        rwa [restrSettings_insert_lift] at this
      · have := ih fun j hj hc => hS j hj ⟨?_, ?_⟩
        · rwa [restrSettings_insert_lift] at this
        · rcases Finset.mem_insert.mp hc.1 with h | h
          · exact absurd ⟨i', (Prod.mk.inj h).1.symm⟩ hj
          · exact h
        · rcases Finset.mem_insert.mp hc.2 with h | h
          · exact absurd ⟨i', (Prod.mk.inj h).1.symm⟩ hj
          · exact h
    · refine .conflict hB' fun x hx => ?_
      have := hsub (Finset.mem_image_of_mem (litLift e) hx)
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd ⟨x.1, (Prod.mk.inj h).1⟩ hi
      · exact mem_restrSettings.mpr h

open Classical in
/-- **Reading a substitution on the small cube.** A variable of the small cube keeps its constant,
or its renaming when the target variable is in the range of `e`. A renaming to a variable outside
the range (a variable no blanket mentions) becomes the constant that variable would give if it were
off. -/
noncomputable def LitSubst.restrict (e : Fin n ↪ Fin m) (σ : LitSubst m) : LitSubst n := fun x =>
  match σ (e x) with
  | .inl c => .inl c
  | .inr (j, f) => if h : j ∈ Set.range e then .inr (h.choose, f) else .inl f

theorem LitSubst.restrict_of_inl {e : Fin n ↪ Fin m} {σ : LitSubst m} {x : Fin n} {c : Bool}
    (h : σ (e x) = .inl c) : σ.restrict e x = .inl c := by
  simp [LitSubst.restrict, h]

theorem LitSubst.restrict_of_inr_mem {e : Fin n ↪ Fin m} {σ : LitSubst m} {x j : Fin n}
    {f : Bool} (h : σ (e x) = .inr (e j, f)) : σ.restrict e x = .inr (j, f) := by
  have hm : e j ∈ Set.range e := ⟨j, rfl⟩
  have : hm.choose = j := e.injective hm.choose_spec
  simp only [LitSubst.restrict, h, dif_pos hm, this]

theorem LitSubst.restrict_of_inr_notMem {e : Fin n ↪ Fin m} {σ : LitSubst m} {x : Fin n}
    {j : Fin m} {f : Bool} (h : σ (e x) = .inr (j, f)) (hj : j ∉ Set.range e) :
    σ.restrict e x = .inl f := by
  simp only [LitSubst.restrict, h, dif_neg hj]

theorem LitSubst.kills_restrict {e : Fin n ↪ Fin m} {σ : LitSubst m} {P : Pattern n}
    (h : σ.Kills (P.lift e).fixed) : (σ.restrict e).Kills P.fixed := by
  obtain ⟨ib, hib, hk⟩ := h
  obtain ⟨⟨x, b⟩, hx, rfl⟩ := Finset.mem_image.mp hib
  exact ⟨(x, b), hx, LitSubst.restrict_of_inl hk⟩

/-- If the read substitution kills nothing of `P`, then the pull-back of the lifted `P` sets no
variable outside the range to `true`. -/
theorem LitSubst.pull_lift_offRange {e : Fin n ↪ Fin m} {σ : LitSubst m} {P : Pattern n}
    (hk : ¬ (σ.restrict e).Kills P.fixed) {j : Fin m} (hj : j ∉ Set.range e) :
    (j, true) ∉ σ.pull (P.lift e).fixed := by
  intro hmem
  obtain ⟨ib, hib, hpb⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨⟨y, b⟩, hy, rfl⟩ := Finset.mem_image.mp hib
  cases hσ : σ (e y) with
  | inl c => simp [hσ, LitSubst.litPull] at hpb
  | inr p =>
    obtain ⟨j', f⟩ := p
    rw [hσ] at hpb
    simp only [LitSubst.litPull, Finset.mem_singleton, Prod.mk.injEq] at hpb
    obtain ⟨rfl, hbf⟩ := hpb
    refine hk ⟨(y, b), hy, ?_⟩
    rw [LitSubst.restrict_of_inr_notMem hσ hj]
    show Sum.inl f = Sum.inl (!b)
    cases b <;> cases f <;> simp at hbf ⊢

theorem LitSubst.restrSettings_pull_lift (e : Fin n ↪ Fin m) (σ : LitSubst m) (P : Pattern n) :
    restrSettings e (σ.pull (P.lift e).fixed) = (σ.restrict e).pull P.fixed := by
  ext ⟨x, c⟩
  simp only [mem_restrSettings, LitSubst.pull, Finset.mem_biUnion, Pattern.lift_fixed,
    Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨y, b⟩, hy, rfl⟩, hpb⟩
    refine ⟨(y, b), hy, ?_⟩
    simp only [litLift] at hpb ⊢
    cases hσ : σ (e y) with
    | inl c' => simp [hσ, LitSubst.litPull] at hpb
    | inr p =>
      obtain ⟨j', f⟩ := p
      rw [hσ] at hpb
      simp only [LitSubst.litPull, Finset.mem_singleton, Prod.mk.injEq] at hpb
      obtain ⟨hj, rfl⟩ := hpb
      rw [← hj] at hσ
      rw [LitSubst.restrict_of_inr_mem hσ]
      simp [LitSubst.litPull]
  · rintro ⟨⟨y, b⟩, hy, hpb⟩
    refine ⟨_, ⟨(y, b), hy, rfl⟩, ?_⟩
    simp only [litLift]
    cases hσ : σ (e y) with
    | inl c' =>
      rw [LitSubst.restrict_of_inl hσ] at hpb
      simp [LitSubst.litPull] at hpb
    | inr p =>
      obtain ⟨j', f⟩ := p
      by_cases hj : j' ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hj
        rw [LitSubst.restrict_of_inr_mem hσ] at hpb
        simp only [LitSubst.litPull, Finset.mem_singleton, Prod.mk.injEq] at hpb ⊢
        obtain ⟨rfl, rfl⟩ := hpb
        exact ⟨rfl, rfl⟩
      · rw [LitSubst.restrict_of_inr_notMem hσ hj] at hpb
        simp [LitSubst.litPull] at hpb

/-- **The check of a redundant blanket reflects to the small cube**, with the read
substitution. -/
theorem SRCheck.reflect {e : Fin n ↪ Fin m} {G : Finset (Pattern n)} {C : Pattern n}
    {σ : LitSubst m} (h : SRCheck (G.image (Pattern.lift e)) (C.lift e) σ) :
    SRCheck G C (σ.restrict e) := by
  intro P hP
  have hP' : P.lift e ∈ insert (C.lift e) (G.image (Pattern.lift e)) := by
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)
  by_cases hk : (σ.restrict e).Kills P.fixed
  · exact Or.inl hk
  rcases h _ hP' with hk' | hu
  · exact absurd (LitSubst.kills_restrict hk') hk
  · right
    have := hu.reflect fun j hj hc => by
      rcases Finset.mem_union.mp hc.1 with h1 | h1
      · exact hj (Pattern.lift_inRange e C _ h1)
      · exact LitSubst.pull_lift_offRange hk hj h1
    rwa [restrSettings_union, Pattern.lift_fixed, restrSettings_image,
      LitSubst.restrSettings_pull_lift] at this

/-- Half a lifted face inside a lifted blanket: along a variable of the small cube, or else the
blanket already contains the whole face. -/
theorem halfInB_lift {e : Fin n ↪ Fin m} {P A : Pattern n} {i : Fin m} {b : Bool}
    (h : halfInB (P.lift e) (A.lift e) i b = true) :
    (∃ i', e i' = i ∧ halfInB P A i' b = true) ∨ P.fixed ⊆ A.fixed := by
  simp only [halfInB, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i', rfl⟩ := hi
    left
    refine ⟨i', rfl, ?_⟩
    rcases h with h | h
    · left
      have : (i', !b) ∈ restrSettings e (A.lift e).fixed := mem_restrSettings.mpr h
      rwa [Pattern.lift_fixed, restrSettings_image] at this
    · right
      rw [Pattern.lift_fixed, Pattern.lift_fixed, image_litLift_subset_iff,
        restrSettings_insert_lift, restrSettings_image] at h
      exact h
  · right
    rcases h with h | h
    · exact absurd (Pattern.lift_inRange e A _ h) hi
    · rw [Pattern.lift_fixed, Pattern.lift_fixed, image_litLift_subset_iff,
        restrSettings_insert_of_notMem_range e _ hi, restrSettings_image] at h
      exact h

/-- **A sieve step reflects to the small cube.** -/
theorem FamilySieveStep.reflect {e : Fin n ↪ Fin m} {G : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep (G.image (Pattern.lift e)) (A.lift e)) : FamilySieveStep G A := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    refine Or.inl ⟨P', hP', ?_⟩
    have : (P'.lift e).fixed ⊆ (A.lift e).fixed := hle
    rwa [Pattern.lift_fixed, Pattern.lift_fixed,
      Finset.image_subset_image_iff (litLift_injective e)] at this
  · obtain ⟨P0', hP0', rfl⟩ := Finset.mem_image.mp hP0
    obtain ⟨P1', hP1', rfl⟩ := Finset.mem_image.mp hP1
    have g0 := halfInB_lift (halfInB_iff.mpr h0)
    have g1 := halfInB_lift (halfInB_iff.mpr h1)
    rcases g0 with ⟨i0, hi0, g0⟩ | g0
    · rcases g1 with ⟨i1, hi1, g1⟩ | g1
      · have : i0 = i1 := e.injective (hi0.trans hi1.symm)
        subst this
        exact Or.inr ⟨i0, P0', hP0', P1', hP1', halfInB_iff.mp g0, halfInB_iff.mp g1⟩
      · exact Or.inl ⟨P1', hP1', g1⟩
    · exact Or.inl ⟨P0', hP0', g0⟩

end SwitchPruning

end Redundancy
