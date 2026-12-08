import Redundancy.Foundations.Pigeonhole

/-!
# Extended resolution simulates SR with definitions

A redundant face may cover unsatisfied corners as long as a substitution moves each of them to a
covered corner; extended resolution simulates such steps with definitions. Used for Theorem 7 and
Corollary 8.
-/

namespace Redundancy

section ERSimulatesSRSection

variable {n N : ℕ}

/-! ### Tools: lifting sieve steps and unit propagation, trimming faces -/

@[simp] theorem Pattern.lift_empty {m : ℕ} (e : Fin n ↪ Fin m) :
    (Pattern.empty n).lift e = Pattern.empty m :=
  Pattern.eq_of_fixed_eq (by simp [Pattern.lift, Pattern.empty])

/-- A sieve step on the small cube is a sieve step on the large cube, after placing the cube
inside the large one. -/
theorem FamilySieveStep.lift {G : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep G A) (e : Fin n ↪ Fin N) :
    FamilySieveStep (G.image (Pattern.lift e)) (A.lift e) := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P.lift e, Finset.mem_image_of_mem _ hP, Finset.image_subset_image hle⟩
  · refine Or.inr ⟨e i, P0.lift e, Finset.mem_image_of_mem _ hP0, P1.lift e,
      Finset.mem_image_of_mem _ hP1, fun w hw => ?_, fun w hw => ?_⟩
    · exact (Pattern.lift_covers _ _ _).mpr
        (h0 _ ⟨(Pattern.lift_covers _ _ _).mp hw.1, hw.2⟩)
    · exact (Pattern.lift_covers _ _ _).mpr
        (h1 _ ⟨(Pattern.lift_covers _ _ _).mp hw.1, hw.2⟩)

/-- Unit propagation refutes every larger set of settings. -/
theorem UnitRefutable.mono_settings {H : Finset (Pattern N)} {s : Finset (Fin N × Bool)}
    (h : UnitRefutable H s) : ∀ {t : Finset (Fin N × Bool)}, s ⊆ t → UnitRefutable H t := by
  induction h with
  | conflict hB hsub => exact fun hst => .conflict hB (hsub.trans hst)
  | clash i ht hf => exact fun hst => .clash i (hst ht) (hst hf)
  | unit i b hB hsub _ ih =>
    exact fun hst => .unit i b hB (hsub.trans (Finset.insert_subset_insert _ hst))
      (ih (Finset.insert_subset_insert _ hst))

/-- Unit propagation on the small cube, read on the large cube. -/
theorem UnitRefutable.lift {G : Finset (Pattern n)} {s : Finset (Fin n × Bool)}
    (h : UnitRefutable G s) (e : Fin n ↪ Fin N) :
    UnitRefutable (G.image (Pattern.lift e)) (s.image fun ib => (e ib.1, ib.2)) := by
  induction h with
  | conflict hB hsub =>
    exact .conflict (Finset.mem_image_of_mem _ hB) (Finset.image_subset_image hsub)
  | clash i ht hf =>
    exact .clash (e i) (Finset.mem_image_of_mem (fun ib => (e ib.1, ib.2)) ht)
      (Finset.mem_image_of_mem (fun ib => (e ib.1, ib.2)) hf)
  | @unit s B i b hB hsub _ ih =>
    refine .unit (e i) b (Finset.mem_image_of_mem _ hB) ?_ ?_
    · have := Finset.image_subset_image (f := fun ib : Fin n × Bool => (e ib.1, ib.2)) hsub
      rwa [Finset.image_insert] at this
    · rwa [Finset.image_insert] at ih

/-- One unit step, stated with the derived setting in front. -/
theorem UnitRefutable.unit' {H : Finset (Pattern N)} {s : Finset (Fin N × Bool)} {B : Pattern N}
    (i : Fin N) (b : Bool) (hB : B ∈ H) (hsub : B.fixed ⊆ insert (i, !b) s)
    (h : UnitRefutable H (insert (i, b) s)) : UnitRefutable H s :=
  .unit i (!b) hB hsub (by rwa [Bool.not_not])

/-- Several unit steps, each justified by the starting settings alone. -/
theorem UnitRefutable.of_units {H : Finset (Pattern N)} {s : Finset (Fin N × Bool)} :
    ∀ T : Finset (Fin N × Bool), (∀ l ∈ T, ∃ B ∈ H, B.fixed ⊆ insert (l.1, !l.2) s) →
      UnitRefutable H (s ∪ T) → UnitRefutable H s := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ h; simpa using h
  | insert l T _ ih =>
    intro hT h
    refine ih (fun l' hl' => hT l' (Finset.mem_insert_of_mem hl')) ?_
    obtain ⟨B, hB, hsub⟩ := hT l (Finset.mem_insert_self _ _)
    refine UnitRefutable.unit' l.1 l.2 hB
      (hsub.trans (Finset.insert_subset_insert _ Finset.subset_union_left)) ?_
    rw [Finset.union_insert] at h
    simpa using h

/-! Trimming faces to the first `f` variables. -/

/-- All faces of a family use only the first `f` variables. -/
def FamBounded (f : ℕ) (H : Finset (Pattern N)) : Prop := ∀ P ∈ H, ∀ i ∈ P.support, i.val < f

/-- A face trimmed to the first `f` variables: its settings on the other variables are dropped. -/
def Pattern.trim (f : ℕ) (P : Pattern N) : Pattern N where
  fixed := P.fixed.filter fun ib => ib.1.val < f
  consistent := fun i h => P.consistent i ⟨(Finset.mem_filter.mp h.1).1,
    (Finset.mem_filter.mp h.2).1⟩

theorem Pattern.trim_eq {f : ℕ} {P : Pattern N} (h : ∀ i ∈ P.support, i.val < f) :
    P.trim f = P :=
  Pattern.eq_of_fixed_eq (Finset.filter_true_of_mem fun ib hib =>
    h ib.1 ((P.mem_support_iff _).mpr ⟨ib.2, hib⟩))

theorem Pattern.trim_support (f : ℕ) (P : Pattern N) : ∀ i ∈ (P.trim f).support, i.val < f := by
  intro i hi
  obtain ⟨b, hb⟩ := ((P.trim f).mem_support_iff i).mp hi
  exact (Finset.mem_filter.mp hb).2

/-- **Trimming keeps sieve steps.** Trimming every face of the family, and the new face, to
the first `f` variables keeps a sieve step a sieve step. -/
theorem FamilySieveStep.trim {G : Finset (Pattern N)} {A : Pattern N} (f : ℕ)
    (h : FamilySieveStep G A) : FamilySieveStep (G.image (Pattern.trim f)) (A.trim f) := by
  classical
  have trim_cov : ∀ (P : Pattern N) (v v' : Vertex N), P.Covers v' →
      (∀ k : Fin N, k.val < f → v' k = v k) → (P.trim f).Covers v := by
    intro P v v' hP hvv ib hib
    obtain ⟨hib, hlt⟩ := Finset.mem_filter.mp hib
    rw [← hvv _ hlt]
    exact hP ib hib
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P.trim f, Finset.mem_image_of_mem _ hP, Finset.filter_subset_filter _ hle⟩
  · by_cases hfix : ∃ c, (i, c) ∈ A.fixed
    · obtain ⟨c, hc⟩ := hfix
      have hle : ∀ v, A.Covers v → (if c then P1 else P0).Covers v := by
        intro v hv
        cases c
        · exact h0 v ⟨hv, hv _ hc⟩
        · exact h1 v ⟨hv, hv _ hc⟩
      refine Or.inl ⟨(if c then P1 else P0).trim f, Finset.mem_image_of_mem _ ?_,
        Finset.filter_subset_filter _ (Pattern.le_of_forall_covers hle)⟩
      cases c
      · exact hP0
      · exact hP1
    · push Not at hfix
      have hA : ∀ v, (A.trim f).Covers v →
          A.Covers (fun k => if k.val < f ∨ k = i then v k else A.cornerWith v k) := by
        intro v hv ib hib
        dsimp only
        split_ifs with hk
        · rcases hk with hk | hk
          · exact hv ib (Finset.mem_filter.mpr ⟨hib, hk⟩)
          · exact absurd (hk ▸ hib) (hfix ib.2)
        · exact A.cornerWith_covers v ib hib
      refine Or.inr ⟨i, P0.trim f, Finset.mem_image_of_mem _ hP0, P1.trim f,
        Finset.mem_image_of_mem _ hP1, fun v hv => ?_, fun v hv => ?_⟩
      · refine trim_cov P0 v _ (h0 _ ⟨hA v hv.1, ?_⟩) fun k hk => by simp [hk]
        simp [hv.2]
      · refine trim_cov P1 v _ (h1 _ ⟨hA v hv.1, ?_⟩) fun k hk => by simp [hk]
        simp [hv.2]

theorem FamilySieveChecked.trim {base : Finset (Pattern N)} {f : ℕ} (hb : FamBounded f base) :
    ∀ {L : List (Pattern N)}, FamilySieveChecked base L →
      FamilySieveChecked base (L.map (Pattern.trim f)) := by
  intro L h
  induction h with
  | nil => exact .nil
  | @cons A L _ hstep ih =>
    refine .cons ih ((hstep.trim f).mono ?_)
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    rcases Finset.mem_union.mp hP with hP | hP
    · rw [Pattern.trim_eq (hb P hP)]
      exact Finset.mem_union_left _ hP
    · exact Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hP)))

/-- **Trimming a sieve run.** A run without definitions from a family on the first `f`
variables can be replaced by a run of the same length that writes only faces on the first `f`
variables and still writes every such face the old run wrote. -/
theorem ERReach.trim {H H' : Finset (Pattern N)} {s f : ℕ} (hH : FamBounded f H)
    (h : ERReach H 0 s H') :
    ∃ H'', ERReach H 0 s H'' ∧ FamBounded f H'' ∧
      ∀ A ∈ H', (∀ i ∈ A.support, i.val < f) → A ∈ H'' := by
  obtain ⟨L, hc, rfl, hk, hs⟩ := h
  obtain ⟨L', hL', hfam, hlen⟩ := exists_familySieveChecked_of_erChecked L H hc hk
  obtain ⟨c1, c2, c3, c4⟩ := (hL'.trim hH).erChecked
  refine ⟨H ∪ (L'.map (Pattern.trim f)).toFinset, ⟨_, c1, c2, c4, ?_⟩, ?_, ?_⟩
  · rw [c3, List.length_map, hlen]
    exact hs
  · intro P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · exact hH P hP
    · obtain ⟨Q, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP)
      exact Pattern.trim_support f Q
  · intro A hA hAf
    rw [← hfam] at hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact Finset.mem_union_left _ hA
    · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
      rw [← Pattern.trim_eq hAf]
      exact List.mem_map_of_mem (List.mem_toFinset.mp hA)

/-- **A RUP line costs at most `N + 1` sieve lines.** -/
theorem ERReach.ofUnit {H : Finset (Pattern N)} {A : Pattern N} (h : UnitRefutable H A.fixed) :
    ∃ H', ERReach H 0 (N + 1) H' ∧ A ∈ H' := by
  obtain ⟨L, hL, hmem, hlen⟩ := h.exists_familySieveChecked A le_rfl
  obtain ⟨c1, c2, c3, c4⟩ := hL.erChecked
  exact ⟨H ∪ L.toFinset, ⟨_, c1, c2, c4, by rw [c3]; omega⟩, hmem⟩

/-- A merge along a free variable. -/
theorem ERReach.merge {H : Finset (Pattern N)} {A : Pattern N} (z : Fin N) (hfree : A.Free z)
    (h0 : A.assign z false hfree ∈ H) (h1 : A.assign z true hfree ∈ H) :
    ERReach H 0 1 (insert A H) :=
  ERReach.sieve (Or.inr ⟨z, _, h0, _, h1,
    fun v hv => (A.assign_covers_iff z false hfree v).mpr hv,
    fun v hv => (A.assign_covers_iff z true hfree v).mpr hv⟩)

/-- **A face whose two halves along a free variable are refuted by unit propagation** is
written down in at most `2 N + 3` lines. -/
theorem ERReach.ofUnitHalves {H : Finset (Pattern N)} {A : Pattern N} (z : Fin N)
    (hfree : A.Free z) (h0 : UnitRefutable H (insert (z, false) A.fixed))
    (h1 : UnitRefutable H (insert (z, true) A.fixed)) :
    ∃ H', ERReach H 0 (2 * N + 3) H' ∧ A ∈ H' := by
  obtain ⟨H₁, hr₁, hm₁⟩ := ERReach.ofUnit (A := A.assign z false hfree) h0
  obtain ⟨H₂, hr₂, hm₂⟩ := ERReach.ofUnit (A := A.assign z true hfree)
    (h1.mono hr₁.subset)
  refine ⟨insert A H₂, ((hr₁.trans hr₂).trans (ERReach.merge z hfree (hr₂.subset hm₁) hm₂)).mono
    (by omega), Finset.mem_insert_self _ _⟩

/-- **Local completeness on six variables**: at most `127` lines. -/
theorem ERReach.local6 {H : Finset (Pattern N)} (A : Pattern N) (W : Finset (Fin N))
    (hW : W.card ≤ 6) (hA : A.support ⊆ W)
    (hsem : ∀ v, A.Covers v → ∃ P ∈ H, P.support ⊆ W ∧ P.Covers v) :
    ∃ H', ERReach H 0 127 H' ∧ A ∈ H' :=
  ERReach.local 6 H A ((Finset.card_le_card Finset.sdiff_subset).trans hW) hA hsem

/-- A corner of the window that breaks no definition in the window satisfies each of them. -/
theorem gate_holds {H : Finset (Pattern N)} {W : Finset (Fin N)} {v : Vertex N}
    (hno : ¬ ∃ P ∈ H, P.support ⊆ W ∧ P.Covers v) {z a b : Fin N} {g : Bool → Bool → Bool}
    (hD : defBlankets z a b g ⊆ H) (hW : {z, a, b} ⊆ W) : v z = g (v a) (v b) := by
  by_contra hne
  exact hno (exists_covers_of_defBlankets_subset hD hW hne)

/-! Faces with two or three settings. -/

/-- The face with two settings on two distinct variables (the whole cube otherwise). -/
def Pattern.mk2 (a b : Fin N) (α β : Bool) : Pattern N :=
  if h : a ≠ b then
    { fixed := {(a, α), (b, β)}
      consistent := by
        intro i ⟨h1, h2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          simp_all }
  else Pattern.empty N

/-- The face with three settings on three distinct variables (the whole cube otherwise). -/
def Pattern.mk3 (a b c : Fin N) (α β γ : Bool) : Pattern N :=
  if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then
    { fixed := {(a, α), (b, β), (c, γ)}
      consistent := by
        intro i ⟨h1, h2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all }
  else Pattern.empty N

theorem Pattern.mk2_fixed {a b : Fin N} (α β : Bool) (h : a ≠ b) :
    (Pattern.mk2 a b α β).fixed = {(a, α), (b, β)} := by
  simp [Pattern.mk2, h]

theorem Pattern.mk3_fixed {a b c : Fin N} (α β γ : Bool) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (Pattern.mk3 a b c α β γ).fixed = {(a, α), (b, β), (c, γ)} := by
  simp [Pattern.mk3, h]

theorem Pattern.mk2_support {a b : Fin N} (α β : Bool) (h : a ≠ b) :
    (Pattern.mk2 a b α β).support = {a, b} := by
  simp [Pattern.support, Pattern.mk2_fixed α β h, Finset.image_insert]

theorem Pattern.mk3_support {a b c : Fin N} (α β γ : Bool) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (Pattern.mk3 a b c α β γ).support = {a, b, c} := by
  simp [Pattern.support, Pattern.mk3_fixed α β γ h, Finset.image_insert]

theorem Pattern.mk2_covers {a b : Fin N} {α β : Bool} (h : a ≠ b) {v : Vertex N} :
    (Pattern.mk2 a b α β).Covers v ↔ v a = α ∧ v b = β := by
  simp [Pattern.Covers, Pattern.mk2_fixed α β h]

theorem Pattern.mk3_covers {a b c : Fin N} {α β γ : Bool} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {v : Vertex N} :
    (Pattern.mk3 a b c α β γ).Covers v ↔ v a = α ∧ v b = β ∧ v c = γ := by
  simp [Pattern.Covers, Pattern.mk3_fixed α β γ h]

/-! ### The gadget of one redundant blanket -/

/-- The variable that the new copy of variable `i` reads when the corner is moved by `σ`. -/
def litSrc (σ : LitSubst n) (i : Fin n) : Fin n :=
  match σ i with
  | .inl _ => i
  | .inr p => p.1

/-- The gate "the corner lies in `C`, and the moved corner has variable `i` on", read from the
indicator of `C` and the variable `litSrc σ i`. -/
def litGate (σ : LitSubst n) (i : Fin n) : Bool → Bool → Bool := fun α β =>
  α && match σ i with
  | .inl c => c
  | .inr p => β ^^ p.2

/-- **The helper variables for one redundant blanket `C` with witness `σ`.** The old copy of the
`n`-cube sits on the variables `x`, the new copy on `y`. The variables `u 0, …, u (w - 1)` read
the settings `ℓ 0, …, ℓ (w - 1)` of `C` one by one, so `U = u (w - 1)` says "the corner `x`
lies in `C`". Then `t i = U ∧ (σ x) i`, `s i = ¬ U ∧ x i` and `y i = t i ∨ s i`: the new
corner is `σ x` if the old corner lies in `C`, and `x` otherwise. -/
structure SRGadget (n N : ℕ) (C : Pattern n) (σ : LitSubst n) where
  x : Fin n ↪ Fin N
  y : Fin n ↪ Fin N
  t : Fin n → Fin N
  s : Fin n → Fin N
  u : ℕ → Fin N
  w : ℕ
  ℓ : ℕ → Fin n × Bool
  hw : 0 < w
  hℓC : ∀ j < w, ℓ j ∈ C.fixed
  hCℓ : ∀ l ∈ C.fixed, ∃ j < w, ℓ j = l
  hUy : ∀ i, u (w - 1) ≠ y i
  hUx : ∀ i, u (w - 1) ≠ x i
  hxy : ∀ i j, x i ≠ y j
  hux : ∀ j < w, ∀ i, u j ≠ x i
  huu : ∀ j, 0 < j → j < w → u j ≠ u (j - 1)

namespace SRGadget

variable {C : Pattern n} {σ : LitSubst n} (g : SRGadget n N C σ)

/-- The indicator "the old corner lies in `C`". -/
def U : Fin N := g.u (g.w - 1)

/-- The first input of the `j`-th indicator gate. -/
def chainA (j : ℕ) : Fin N := if j = 0 then g.x (g.ℓ 0).1 else g.u (j - 1)

/-- The `j`-th indicator gate. -/
def chainG (j : ℕ) : Bool → Bool → Bool :=
  if j = 0 then erAnd (g.ℓ 0).2 (g.ℓ 0).2 else erAnd true (g.ℓ j).2

/-- All helper variables are defined in the family `H`. -/
def Defined (H : Finset (Pattern N)) : Prop :=
  (∀ j < g.w, defBlankets (g.u j) (g.chainA j) (g.x (g.ℓ j).1) (g.chainG j) ⊆ H) ∧
  (∀ i, defBlankets (g.t i) g.U (g.x (litSrc σ i)) (litGate σ i) ⊆ H) ∧
  (∀ i, defBlankets (g.s i) g.U (g.x i) (fun α β => !α && β) ⊆ H) ∧
  (∀ i, defBlankets (g.y i) (g.t i) (g.s i) (fun α β => α || β) ⊆ H)

/-- Rule: if the old corner is not in `C`, the new copy of variable `i` equals the old one. -/
def R0 (i : Fin n) (β : Bool) : Pattern N := Pattern.mk3 g.U (g.y i) (g.x i) false β (!β)

/-- Rule: if the old corner is in `C`, the new copy of variable `i` is read through `σ`. -/
def R1 (i : Fin n) (β : Bool) : Pattern N :=
  match σ i with
  | .inl c => Pattern.mk2 g.U (g.y i) true (!c)
  | .inr p => Pattern.mk3 g.U (g.y i) (g.x p.1) true β (!(β ^^ p.2))

/-- Rule: the indicator chain goes up. -/
def Cf (j : ℕ) : Pattern N :=
  if j = 0 then Pattern.mk2 (g.u 0) (g.x (g.ℓ 0).1) false (g.ℓ 0).2
  else Pattern.mk3 (g.u j) (g.u (j - 1)) (g.x (g.ℓ j).1) false true (g.ℓ j).2

/-- Rule: an indicator that is on has its setting of `C`. -/
def Cb2 (j : ℕ) : Pattern N := Pattern.mk2 (g.u j) (g.x (g.ℓ j).1) true (!(g.ℓ j).2)

/-- Rule: an indicator that is on has the previous indicator on. -/
def Cb1 (j : ℕ) : Pattern N := Pattern.mk2 (g.u j) (g.u (j - 1)) true false

/-- All rules are present in the family `H`. -/
def RulesIn (H : Finset (Pattern N)) : Prop :=
  (∀ i β, g.R0 i β ∈ H) ∧ (∀ i β, g.R1 i β ∈ H) ∧ (∀ j < g.w, g.Cf j ∈ H) ∧
  (∀ j < g.w, g.Cb2 j ∈ H) ∧ (∀ j, 0 < j → j < g.w → g.Cb1 j ∈ H)

end SRGadget

namespace SRGadget

variable {C : Pattern n} {σ : LitSubst n} (g : SRGadget n N C σ)

theorem Defined.mono {g : SRGadget n N C σ} {H H' : Finset (Pattern N)} (h : g.Defined H)
    (hH : H ⊆ H') : g.Defined H' :=
  ⟨fun j hj => (h.1 j hj).trans hH, fun i => (h.2.1 i).trans hH,
    fun i => (h.2.2.1 i).trans hH, fun i => (h.2.2.2 i).trans hH⟩

theorem U_ne_y (i : Fin n) : g.U ≠ g.y i := g.hUy i
theorem U_ne_x (i : Fin n) : g.U ≠ g.x i := g.hUx i

/-- The window of the three gates of variable `i`. -/
def win (i : Fin n) : Finset (Fin N) := {g.U, g.x (litSrc σ i), g.x i, g.t i, g.s i, g.y i}

theorem win_card (i : Fin n) : (g.win i).card ≤ 6 := Finset.card_le_six

theorem sub_win_t (i : Fin n) : {g.t i, g.U, g.x (litSrc σ i)} ⊆ g.win i := by
  intro k hk; simp only [win, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
theorem sub_win_s (i : Fin n) : {g.s i, g.U, g.x i} ⊆ g.win i := by
  intro k hk; simp only [win, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
theorem sub_win_y (i : Fin n) : {g.y i, g.t i, g.s i} ⊆ g.win i := by
  intro k hk; simp only [win, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto

theorem R0_derive {H : Finset (Pattern N)} (hD : g.Defined H) (i : Fin n) (β : Bool) :
    ∃ H', ERReach H 0 127 H' ∧ g.R0 i β ∈ H' := by
  have hd : g.U ≠ g.y i ∧ g.U ≠ g.x i ∧ g.y i ≠ g.x i := ⟨g.U_ne_y i, g.U_ne_x i,
    fun h => g.hxy i i h.symm⟩
  refine ERReach.local6 _ (g.win i) (g.win_card i) ?_ ?_
  · rw [R0, Pattern.mk3_support _ _ _ hd]
    intro k hk; simp only [win, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
  · intro v hv
    rw [R0, Pattern.mk3_covers hd] at hv
    obtain ⟨hU, hy, hx⟩ := hv
    by_contra hno
    have ht := gate_holds hno (hD.2.1 i) (g.sub_win_t i)
    have hs := gate_holds hno (hD.2.2.1 i) (g.sub_win_s i)
    have hyy := gate_holds hno (hD.2.2.2 i) (g.sub_win_y i)
    rw [hU] at ht hs
    rw [hx] at hs
    simp only [litGate, Bool.false_and] at ht
    rw [ht, hs, hy] at hyy
    cases β <;> simp at hyy

theorem R1_derive {H : Finset (Pattern N)} (hD : g.Defined H) (i : Fin n) (β : Bool) :
    ∃ H', ERReach H 0 127 H' ∧ g.R1 i β ∈ H' := by
  unfold R1
  split
  · next c hσ =>
    have hd : g.U ≠ g.y i := g.U_ne_y i
    refine ERReach.local6 _ (g.win i) (g.win_card i) ?_ ?_
    · rw [Pattern.mk2_support _ _ hd]
      intro k hk; simp only [win, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
    · intro v hv
      rw [Pattern.mk2_covers hd] at hv
      obtain ⟨hU, hy⟩ := hv
      by_contra hno
      have ht := gate_holds hno (hD.2.1 i) (g.sub_win_t i)
      have hs := gate_holds hno (hD.2.2.1 i) (g.sub_win_s i)
      have hyy := gate_holds hno (hD.2.2.2 i) (g.sub_win_y i)
      rw [hU] at ht hs
      simp only [litGate, hσ, Bool.true_and] at ht
      simp only [Bool.not_true, Bool.false_and] at hs
      rw [ht, hs, hy] at hyy
      cases c <;> simp at hyy
  · next p hσ =>
    have hsrc : litSrc σ i = p.1 := by simp [litSrc, hσ]
    have hd : g.U ≠ g.y i ∧ g.U ≠ g.x p.1 ∧ g.y i ≠ g.x p.1 := ⟨g.U_ne_y i, g.U_ne_x p.1,
      fun h => g.hxy p.1 i h.symm⟩
    refine ERReach.local6 _ (g.win i) (g.win_card i) ?_ ?_
    · rw [Pattern.mk3_support _ _ _ hd, ← hsrc]
      intro k hk; simp only [win, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
    · intro v hv
      rw [Pattern.mk3_covers hd] at hv
      obtain ⟨hU, hy, hx⟩ := hv
      by_contra hno
      have ht := gate_holds hno (hD.2.1 i) (g.sub_win_t i)
      have hs := gate_holds hno (hD.2.2.1 i) (g.sub_win_s i)
      have hyy := gate_holds hno (hD.2.2.2 i) (g.sub_win_y i)
      rw [hU] at ht hs
      rw [hsrc, hx] at ht
      simp only [litGate, hσ, Bool.true_and] at ht
      simp only [Bool.not_true, Bool.false_and] at hs
      rw [ht, hs, hy] at hyy
      cases β <;> cases p.2 <;> simp at hyy

/-- The window of the `j`-th indicator gate. -/
def cwin (j : ℕ) : Finset (Fin N) := {g.u j, g.chainA j, g.x (g.ℓ j).1}

theorem cwin_card (j : ℕ) : (g.cwin j).card ≤ 6 := Finset.card_le_three.trans (by norm_num)

theorem Cf_derive {H : Finset (Pattern N)} (hD : g.Defined H) {j : ℕ} (hj : j < g.w) :
    ∃ H', ERReach H 0 127 H' ∧ g.Cf j ∈ H' := by
  have hgate := hD.1 j hj
  unfold Cf
  split_ifs with h0
  · subst h0
    have hd : g.u 0 ≠ g.x (g.ℓ 0).1 := g.hux 0 hj _
    refine ERReach.local6 _ (g.cwin 0) (g.cwin_card 0) ?_ ?_
    · rw [Pattern.mk2_support _ _ hd]
      intro k hk; simp only [cwin, chainA, if_true, Finset.mem_insert,
        Finset.mem_singleton] at hk ⊢; tauto
    · intro v hv
      rw [Pattern.mk2_covers hd] at hv
      by_contra hno
      have h := gate_holds hno hgate le_rfl
      simp only [chainA, chainG, if_true, erAnd, hv.1, hv.2, beq_self_eq_true,
        Bool.and_self] at h
      exact Bool.false_ne_true h
  · have hd : g.u j ≠ g.u (j - 1) ∧ g.u j ≠ g.x (g.ℓ j).1 ∧ g.u (j - 1) ≠ g.x (g.ℓ j).1 :=
      ⟨g.huu j (by omega) hj, g.hux j hj _, g.hux (j - 1) (by omega) _⟩
    refine ERReach.local6 _ (g.cwin j) (g.cwin_card j) ?_ ?_
    · rw [Pattern.mk3_support _ _ _ hd]
      intro k hk; simp only [cwin, chainA, h0, if_false, Finset.mem_insert,
        Finset.mem_singleton] at hk ⊢; tauto
    · intro v hv
      rw [Pattern.mk3_covers hd] at hv
      by_contra hno
      have h := gate_holds hno hgate le_rfl
      simp only [chainA, chainG, h0, if_false, erAnd, hv.1, hv.2.1, hv.2.2,
        beq_self_eq_true, Bool.and_self] at h
      exact Bool.false_ne_true h

theorem Cb2_derive {H : Finset (Pattern N)} (hD : g.Defined H) {j : ℕ} (hj : j < g.w) :
    ∃ H', ERReach H 0 127 H' ∧ g.Cb2 j ∈ H' := by
  have hgate := hD.1 j hj
  have hd : g.u j ≠ g.x (g.ℓ j).1 := g.hux j hj _
  refine ERReach.local6 _ (g.cwin j) (g.cwin_card j) ?_ ?_
  · rw [Cb2, Pattern.mk2_support _ _ hd]
    intro k hk; simp only [cwin, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
  · intro v hv
    rw [Cb2, Pattern.mk2_covers hd] at hv
    by_contra hno
    have h := gate_holds hno hgate le_rfl
    rw [hv.1, hv.2] at h
    by_cases h0 : j = 0
    · subst h0
      simp only [chainA, chainG, if_true, erAnd] at h
      cases hc : (g.ℓ 0).2 <;> simp [hc] at h
    · simp only [chainG, h0, if_false, erAnd] at h
      cases hc : (g.ℓ j).2 <;> simp [hc] at h

theorem Cb1_derive {H : Finset (Pattern N)} (hD : g.Defined H) {j : ℕ} (hj0 : 0 < j)
    (hj : j < g.w) : ∃ H', ERReach H 0 127 H' ∧ g.Cb1 j ∈ H' := by
  have hgate := hD.1 j hj
  have h0 : j ≠ 0 := by omega
  have hd : g.u j ≠ g.u (j - 1) := g.huu j hj0 hj
  refine ERReach.local6 _ (g.cwin j) (g.cwin_card j) ?_ ?_
  · rw [Cb1, Pattern.mk2_support _ _ hd]
    intro k hk; simp only [cwin, chainA, h0, if_false, Finset.mem_insert,
      Finset.mem_singleton] at hk ⊢; tauto
  · intro v hv
    rw [Cb1, Pattern.mk2_covers hd] at hv
    by_contra hno
    have h := gate_holds hno hgate le_rfl
    simp only [chainA, chainG, h0, if_false, erAnd, hv.1, hv.2] at h
    simp at h

/-- **All rules in `127 (4 n + 3 w)` lines.** -/
theorem rules {H : Finset (Pattern N)} (hD : g.Defined H) :
    ∃ H', ERReach H 0 (127 * (4 * n + 3 * g.w)) H' ∧ g.RulesIn H' := by
  classical
  obtain ⟨H₁, hr₁, h₁⟩ := ERReach.cookBatch H (fun p : Fin n × Bool => g.R0 p.1 p.2) 127
    Finset.univ fun p _ G' hG' => g.R0_derive (hD.mono hG') p.1 p.2
  obtain ⟨H₂, hr₂, h₂⟩ := ERReach.cookBatch H₁ (fun p : Fin n × Bool => g.R1 p.1 p.2) 127
    Finset.univ fun p _ G' hG' => g.R1_derive (hD.mono (hr₁.subset.trans hG')) p.1 p.2
  obtain ⟨H₃, hr₃, h₃⟩ := ERReach.cookBatch H₂ g.Cf 127 (Finset.range g.w)
    fun j hj G' hG' => g.Cf_derive (hD.mono ((hr₁.trans hr₂).subset.trans hG'))
      (Finset.mem_range.mp hj)
  obtain ⟨H₄, hr₄, h₄⟩ := ERReach.cookBatch H₃ g.Cb2 127 (Finset.range g.w)
    fun j hj G' hG' => g.Cb2_derive (hD.mono (((hr₁.trans hr₂).trans hr₃).subset.trans hG'))
      (Finset.mem_range.mp hj)
  obtain ⟨H₅, hr₅, h₅⟩ := ERReach.cookBatch H₄ g.Cb1 127 (Finset.Ico 1 g.w)
    fun j hj G' hG' => g.Cb1_derive
      (hD.mono ((((hr₁.trans hr₂).trans hr₃).trans hr₄).subset.trans hG'))
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  refine ⟨H₅, ((((hr₁.trans hr₂).trans hr₃).trans hr₄).trans hr₅).mono ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Finset.card_range, Nat.card_Ico]
    have : g.w - 1 ≤ g.w := Nat.sub_le _ _
    nlinarith
  · intro i β
    exact (hr₂.trans (hr₃.trans (hr₄.trans hr₅))).subset (h₁ (i, β) (Finset.mem_univ _))
  · intro i β
    exact (hr₃.trans (hr₄.trans hr₅)).subset (h₂ (i, β) (Finset.mem_univ _))
  · intro j hj
    exact (hr₄.trans hr₅).subset (h₃ j (Finset.mem_range.mpr hj))
  · intro j hj
    exact hr₅.subset (h₄ j (Finset.mem_range.mpr hj))
  · intro j hj0 hj
    exact h₅ j (Finset.mem_Ico.mpr ⟨hj0, hj⟩)

end SRGadget

namespace SRGadget

variable {C : Pattern n} {σ : LitSubst n} (g : SRGadget n N C σ)

theorem mem_lift_fixed {m : ℕ} (e : Fin n ↪ Fin m) {P : Pattern n} {i : Fin n} {β : Bool}
    (h : (i, β) ∈ P.fixed) : (e i, β) ∈ (P.lift e).fixed :=
  Finset.mem_image_of_mem (fun ib : Fin n × Bool => (e ib.1, ib.2)) h

/-- **The indicator chain, forward.** If the old corner has every setting of `C` and the
indicator is off, unit propagation finds a clash. -/
theorem chain_fwd {H : Finset (Pattern N)} (hR : g.RulesIn H) {s : Finset (Fin N × Bool)}
    (hC : ∀ j < g.w, (g.x (g.ℓ j).1, (g.ℓ j).2) ∈ s) (hU : (g.U, false) ∈ s) :
    UnitRefutable H s := by
  have Q : ∀ k j, j + k = g.w - 1 → ∀ s', s ⊆ s' → (g.u j, true) ∈ s' →
      UnitRefutable H s' := by
    intro k
    induction k with
    | zero =>
      intro j hj s' hs' hu
      have : j = g.w - 1 := by omega
      subst this
      exact .clash g.U hu (hs' hU)
    | succ k ih =>
      intro j hj s' hs' hu
      have hj1 : j + 1 < g.w := by have := g.hw; omega
      have hd : g.u (j + 1) ≠ g.u j ∧ g.u (j + 1) ≠ g.x (g.ℓ (j + 1)).1 ∧
          g.u j ≠ g.x (g.ℓ (j + 1)).1 :=
        ⟨by simpa using g.huu (j + 1) (by omega) hj1, g.hux _ hj1 _, g.hux j (by omega) _⟩
      have hCf : g.Cf (j + 1) = Pattern.mk3 (g.u (j + 1)) (g.u j) (g.x (g.ℓ (j + 1)).1)
          false true (g.ℓ (j + 1)).2 := by simp [Cf]
      refine UnitRefutable.unit' (g.u (j + 1)) true (B := g.Cf (j + 1)) (hR.2.2.1 _ hj1) ?_
        (ih (j + 1) (by omega) _ (hs'.trans (Finset.subset_insert _ _))
          (Finset.mem_insert_self _ _))
      rw [hCf, Pattern.mk3_fixed _ _ _ hd]
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · simp
      · exact Finset.mem_insert_of_mem hu
      · exact Finset.mem_insert_of_mem (hs' (hC _ hj1))
  have hw := g.hw
  have hd : g.u 0 ≠ g.x (g.ℓ 0).1 := g.hux 0 hw _
  refine UnitRefutable.unit' (g.u 0) true (B := g.Cf 0) (hR.2.2.1 0 hw) ?_
    (Q (g.w - 1) 0 (by omega) _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  rw [Cf, if_pos rfl, Pattern.mk2_fixed _ _ hd]
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · simp
  · exact Finset.mem_insert_of_mem (hC 0 hw)

/-- **The indicator chain, backward.** If the indicator `u j` is on, unit propagation sets the
old corner to the first `j + 1` settings of `C`. -/
theorem chain_bwd {H : Finset (Pattern N)} (hR : g.RulesIn H) : ∀ j < g.w,
    ∀ s : Finset (Fin N × Bool), (g.u j, true) ∈ s →
      (∀ s', s ⊆ s' → (∀ k ≤ j, (g.x (g.ℓ k).1, (g.ℓ k).2) ∈ s') → UnitRefutable H s') →
      UnitRefutable H s := by
  intro j
  induction j with
  | zero =>
    intro hj s hu hcont
    have hd : g.u 0 ≠ g.x (g.ℓ 0).1 := g.hux 0 hj _
    refine UnitRefutable.unit' (g.x (g.ℓ 0).1) (g.ℓ 0).2 (B := g.Cb2 0) (hR.2.2.2.1 0 hj) ?_
      (hcont _ (Finset.subset_insert _ _) fun k hk => by
        obtain rfl : k = 0 := by omega
        exact Finset.mem_insert_self _ _)
    rw [Cb2, Pattern.mk2_fixed _ _ hd]
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Finset.mem_insert_of_mem hu
    · simp
  | succ j ih =>
    intro hj s hu hcont
    have hd1 : g.u (j + 1) ≠ g.u j := by simpa using g.huu (j + 1) (by omega) hj
    have hd2 : g.u (j + 1) ≠ g.x (g.ℓ (j + 1)).1 := g.hux _ hj _
    have hCb1 : g.Cb1 (j + 1) = Pattern.mk2 (g.u (j + 1)) (g.u j) true false := by simp [Cb1]
    refine UnitRefutable.unit' (g.u j) true (B := g.Cb1 (j + 1)) (hR.2.2.2.2 _ (by omega) hj)
      ?_ ?_
    · rw [hCb1, Pattern.mk2_fixed _ _ hd1]
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_insert_of_mem hu
      · simp
    refine UnitRefutable.unit' (g.x (g.ℓ (j + 1)).1) (g.ℓ (j + 1)).2 (B := g.Cb2 (j + 1))
      (hR.2.2.2.1 _ hj) ?_ ?_
    · rw [Cb2, Pattern.mk2_fixed _ _ hd2]
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
      · simp
    refine ih (by omega) _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      fun s' hs' hk => hcont s' ((Finset.subset_insert _ _).trans
        ((Finset.subset_insert _ _).trans hs')) fun k hkj => ?_
    rcases Nat.lt_or_ge k (j + 1) with hlt | hge
    · exact hk k (by omega)
    · obtain rfl : k = j + 1 := by omega
      exact hs' (Finset.mem_insert_self _ _)

/-- **The half "old corner outside `C`".** -/
theorem up_false {H : Finset (Pattern N)} {G : Finset (Pattern n)} (hR : g.RulesIn H)
    (hG : G.image (Pattern.lift g.x) ⊆ H) :
    ∀ P ∈ insert C G, UnitRefutable H (insert (g.U, false) (P.lift g.y).fixed) := by
  intro P hP
  refine UnitRefutable.of_units (P.lift g.x).fixed ?_ ?_
  · intro l hl
    obtain ⟨⟨i, β⟩, hib, rfl⟩ := Finset.mem_image.mp hl
    have hd : g.U ≠ g.y i ∧ g.U ≠ g.x i ∧ g.y i ≠ g.x i := ⟨g.U_ne_y i, g.U_ne_x i,
      fun h => g.hxy i i h.symm⟩
    refine ⟨g.R0 i β, hR.1 i β, ?_⟩
    rw [R0, Pattern.mk3_fixed _ _ _ hd]
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_lift_fixed g.y hib))
    · simp
  · rcases Finset.mem_insert.mp hP with rfl | hPG
    · refine g.chain_fwd hR (fun j hj => ?_) (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      exact Finset.mem_union_right _ (mem_lift_fixed g.x (g.hℓC j hj))
    · exact .conflict (hG (Finset.mem_image_of_mem _ hPG)) Finset.subset_union_right

/-- **The half "old corner inside `C`"**: here the redundancy check of `C` is used. -/
theorem up_true {H : Finset (Pattern N)} {G : Finset (Pattern n)} (hSR : SRCheck G C σ)
    (hR : g.RulesIn H) (hG : G.image (Pattern.lift g.x) ⊆ H) :
    ∀ P ∈ insert C G, UnitRefutable H (insert (g.U, true) (P.lift g.y).fixed) := by
  intro P hP
  have hw := g.hw
  refine g.chain_bwd hR (g.w - 1) (by omega) _ (Finset.mem_insert_self _ _) ?_
  intro s' hs' hCs'
  have hCx : ∀ l ∈ C.fixed, (g.x l.1, l.2) ∈ s' := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := g.hCℓ l hl
    exact hCs' j (by omega)
  have hUs : (g.U, true) ∈ s' := hs' (Finset.mem_insert_self _ _)
  have hys : ∀ {i : Fin n} {β : Bool}, (i, β) ∈ P.fixed → (g.y i, β) ∈ s' := fun h =>
    hs' (Finset.mem_insert_of_mem (mem_lift_fixed g.y h))
  rcases hSR P hP with ⟨⟨i, β⟩, hib, hk⟩ | hur
  · have hR1 : g.R1 i β = Pattern.mk2 g.U (g.y i) true (!!β) := by
      simp only at hk
      simp [R1, hk]
    refine .conflict (hR.2.1 i β) ?_
    rw [hR1, Pattern.mk2_fixed _ _ (g.U_ne_y i)]
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hUs
    · simpa using hys hib
  · refine UnitRefutable.of_units ((σ.pull P.fixed).image fun ib => (g.x ib.1, ib.2)) ?_ ?_
    · intro l hl
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨⟨i, β⟩, hib, hm'⟩ := Finset.mem_biUnion.mp hm
      cases hσ : σ i with
      | inl c => simp [LitSubst.litPull, hσ] at hm'
      | inr p =>
        simp only [hσ, LitSubst.litPull, Finset.mem_singleton] at hm'
        subst hm'
        have hd : g.U ≠ g.y i ∧ g.U ≠ g.x p.1 ∧ g.y i ≠ g.x p.1 := ⟨g.U_ne_y i, g.U_ne_x p.1,
          fun h => g.hxy p.1 i h.symm⟩
        have hR1 : g.R1 i β = Pattern.mk3 g.U (g.y i) (g.x p.1) true β (!(β ^^ p.2)) := by
          simp [R1, hσ]
        refine ⟨g.R1 i β, hR.2.1 i β, ?_⟩
        rw [hR1, Pattern.mk3_fixed _ _ _ hd]
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem hUs
        · exact Finset.mem_insert_of_mem (hys hib)
        · simp
    · refine ((hur.lift g.x).mono hG).mono_settings ?_
      rw [Finset.image_union]
      refine Finset.union_subset_union ?_ le_rfl
      intro l hl
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
      exact hCx m hm

end SRGadget

namespace SRGadget

variable {C : Pattern n} {σ : LitSubst n} (g : SRGadget n N C σ)

theorem lift_free_U (P : Pattern n) : (P.lift g.y).Free g.U := by
  constructor <;>
  · intro h
    obtain ⟨⟨i, β⟩, -, he⟩ := Finset.mem_image.mp h
    exact g.U_ne_y i (congrArg Prod.fst he).symm

/-- **One redundant blanket, simulated.** Once the helper variables are defined, the family on
the new copy `y` — every old blanket and the new blanket `C` — is written down in at most
`127 (4 n + 3 w) + (|G| + 1) (2 N + 3)` lines, and the run can be trimmed to the first `f`
variables. -/
theorem step {G : Finset (Pattern n)} (hSR : SRCheck G C σ) {H : Finset (Pattern N)}
    (hD : g.Defined H) (hG : G.image (Pattern.lift g.x) ⊆ H) {f : ℕ} (hB : FamBounded f H)
    (hyf : ∀ i, (g.y i).val < f) :
    ∃ H', ERReach H 0 (127 * (4 * n + 3 * g.w) + (G.card + 1) * (2 * N + 3)) H' ∧
      FamBounded f H' ∧ (insert C G).image (Pattern.lift g.y) ⊆ H' := by
  classical
  obtain ⟨H₂, hr₂, hR⟩ := g.rules hD
  have hG₂ : G.image (Pattern.lift g.x) ⊆ H₂ := hG.trans hr₂.subset
  obtain ⟨H₃, hr₃, hP⟩ := ERReach.cookBatch H₂ (fun P => P.lift g.y) (2 * N + 3) (insert C G)
    fun P hP G' hG' => ERReach.ofUnitHalves g.U (g.lift_free_U P)
      ((g.up_false hR hG₂ P hP).mono hG') ((g.up_true hSR hR hG₂ P hP).mono hG')
  have hr : ERReach H 0 (127 * (4 * n + 3 * g.w) + (G.card + 1) * (2 * N + 3)) H₃ :=
    (hr₂.trans hr₃).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Finset.card_insert_le _ _)) _)
  obtain ⟨H₄, hr₄, hB₄, hmem⟩ := ERReach.trim hB hr
  refine ⟨H₄, hr₄, hB₄, fun Q hQ => ?_⟩
  obtain ⟨P, hP', rfl⟩ := Finset.mem_image.mp hQ
  refine hmem _ (hP P hP') fun i hi => ?_
  obtain ⟨j, -, rfl⟩ := Pattern.exists_of_mem_support_lift hi
  exact hyf j

end SRGadget

/-! ### Placing the helper variables -/

/-- The block of `n` variables starting at variable `b` of the `N`-cube. -/
def blockEmb (b : ℕ) (hb : b + n ≤ N) : Fin n ↪ Fin N :=
  ⟨fun i => ⟨b + i, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem blockEmb_val (b : ℕ) (hb : b + n ≤ N) (i : Fin n) :
    (blockEmb b hb i).val = b + i := rfl

theorem blockEmb_zero (h : n ≤ N) : blockEmb 0 (by omega) = cubeEmb h :=
  Function.Embedding.ext fun i => Fin.ext (by simp [cubeEmb])

namespace SRGadget

variable {C : Pattern n} {σ : LitSubst n} (g : SRGadget n N C σ)

/-- The gates of the helper variables, in the order they are defined: the indicator chain,
then the variables `t`, `s` and `y`. -/
def gate (m : ℕ) : Fin N × Fin N × (Bool → Bool → Bool) :=
  if h1 : m < g.w then (g.chainA m, g.x (g.ℓ m).1, g.chainG m)
  else if h2 : m < g.w + n then
    (g.U, g.x (litSrc σ ⟨m - g.w, by omega⟩), litGate σ ⟨m - g.w, by omega⟩)
  else if h3 : m < g.w + 2 * n then (g.U, g.x ⟨m - g.w - n, by omega⟩, fun α β => !α && β)
  else if h4 : m < g.w + 3 * n then
    (g.t ⟨m - g.w - 2 * n, by omega⟩, g.s ⟨m - g.w - 2 * n, by omega⟩, fun α β => α || β)
  else (g.U, g.U, fun _ _ => false)

theorem gate_u {m : ℕ} (hm : m < g.w) : g.gate m = (g.chainA m, g.x (g.ℓ m).1, g.chainG m) := by
  simp [gate, hm]

theorem gate_t (i : Fin n) :
    g.gate (g.w + i) = (g.U, g.x (litSrc σ i), litGate σ i) := by
  have h1 : ¬ g.w + i < g.w := by omega
  have h2 : g.w + i < g.w + n := by omega
  have hi : (⟨g.w + i - g.w, by omega⟩ : Fin n) = i := Fin.ext (by simp)
  simp only [gate, h1, h2, dite_false, dite_true, hi]

theorem gate_s (i : Fin n) :
    g.gate (g.w + n + i) = (g.U, g.x i, fun α β => !α && β) := by
  have h1 : ¬ g.w + n + i < g.w := by omega
  have h2 : ¬ g.w + n + i < g.w + n := by omega
  have h3 : g.w + n + i < g.w + 2 * n := by omega
  have hi : (⟨g.w + n + i - g.w - n, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
  simp only [gate, h1, h2, h3, dite_false, dite_true, hi]

theorem gate_y (i : Fin n) :
    g.gate (g.w + 2 * n + i) = (g.t i, g.s i, fun α β => α || β) := by
  have h1 : ¬ g.w + 2 * n + i < g.w := by omega
  have h2 : ¬ g.w + 2 * n + i < g.w + n := by omega
  have h3 : ¬ g.w + 2 * n + i < g.w + 2 * n := by omega
  have h4 : g.w + 2 * n + i < g.w + 3 * n := by omega
  have hi : (⟨g.w + 2 * n + i - g.w - 2 * n, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
  simp only [gate, h1, h2, h3, h4, dite_false, dite_true, hi]

end SRGadget

theorem pos_of_fixed_nonempty {C : Pattern n} (hC : C.fixed.Nonempty) : 0 < n :=
  Fin.pos hC.choose.1

theorem card_fixed_le (C : Pattern n) : C.fixed.card ≤ n := C.width_le

/-- **The layout of the helper variables of one redundant blanket.** The old copy is the block
at `b`; then come `w = |C|` indicator variables, the `n` variables `t`, the `n` variables `s`,
and the new copy `y`, so the new copy ends at most `4 n` variables after the old one. -/
noncomputable def SRGadget.layout (C : Pattern n) (σ : LitSubst n) (b : ℕ) (hroom : b + 5 * n ≤ N)
    (hC : C.fixed.Nonempty) : SRGadget n N C σ where
  x := blockEmb b (by omega)
  y := blockEmb (b + n + C.fixed.card + 2 * n) (by have := card_fixed_le C; omega)
  t i := ⟨b + n + C.fixed.card + i, by have := card_fixed_le C; omega⟩
  s i := ⟨b + n + C.fixed.card + n + i, by have := card_fixed_le C; omega⟩
  u j := ⟨(b + n + j) % N, Nat.mod_lt _ (by have := pos_of_fixed_nonempty hC; omega)⟩
  w := C.fixed.card
  ℓ j := C.fixed.toList.getD j hC.choose
  hw := Finset.card_pos.mpr hC
  hℓC j hj := by
    rw [List.getD_eq_getElem _ _ (by rwa [Finset.length_toList])]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  hCℓ l hl := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hl)
    exact ⟨j, by rwa [Finset.length_toList] at hj, by rw [List.getD_eq_getElem _ _ hj, he]⟩
  hUy i h := by
    have h' := congrArg Fin.val h
    have := card_fixed_le C
    have := Finset.card_pos.mpr hC
    simp only [blockEmb_val] at h'
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  hUx i h := by
    have h' := congrArg Fin.val h
    have := card_fixed_le C
    have := Finset.card_pos.mpr hC
    simp only [blockEmb_val] at h'
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  hxy i j h := by
    have h' := congrArg Fin.val h
    simp only [blockEmb_val] at h'
    omega
  hux j hj i h := by
    have h' := congrArg Fin.val h
    have := card_fixed_le C
    simp only [blockEmb_val] at h'
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  huu j hj0 hj h := by
    have h' := congrArg Fin.val h
    have := card_fixed_le C
    simp only at h'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    omega

/-- **One redundant blanket, simulated by extended resolution.** The system `G` on the old copy
(the block at `b`) is present, and `C` passes the redundancy check with witness `σ`. Then at
most `905 n + (|G| + 1)(2 N + 3)` lines, with fresh helper variables after the old copy, write
down `G` together with `C` on a new copy at most `4 n` variables further on. -/
theorem srStep_simulate {G : Finset (Pattern n)} {C : Pattern n} {σ : LitSubst n}
    (hSR : SRCheck G C σ) {H : Finset (Pattern N)} {b : ℕ} (hroom : b + 5 * n ≤ N)
    (hB : FamBounded (b + n) H) (hG : G.image (Pattern.lift (blockEmb b (by omega))) ⊆ H) :
    ∃ (b' : ℕ) (hb' : b' + n ≤ N), b' ≤ b + 4 * n ∧ ∃ k H',
      ERReach H k (905 * n + (G.card + 1) * (2 * N + 3)) H' ∧ FamBounded (b' + n) H' ∧
        (insert C G).image (Pattern.lift (blockEmb b' hb')) ⊆ H' := by
  classical
  by_cases hC : C.fixed.Nonempty
  · set g : SRGadget n N C σ := SRGadget.layout C σ b hroom hC with hg
    have hwc : g.w = C.fixed.card := rfl
    have hwn : g.w ≤ n := card_fixed_le C
    have hw0 : 0 < g.w := g.hw
    have hn0 : 0 < n := pos_of_fixed_nonempty hC
    have hU : g.U.val = b + n + (g.w - 1) := by
      show (b + n + (g.w - 1)) % N = _
      exact Nat.mod_eq_of_lt (by omega)
    have hu : ∀ j (hj : j < g.w), g.u j = ⟨b + n + j, by omega⟩ := fun j hj =>
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hx : ∀ i : Fin n, (g.x i).val = b + i := fun i => rfl
    have ht : ∀ i : Fin n, (g.t i).val = b + n + g.w + i := fun i => rfl
    have hs : ∀ i : Fin n, (g.s i).val = b + n + g.w + n + i := fun i => rfl
    have hy : ∀ i : Fin n, (g.y i).val = b + n + g.w + 2 * n + i := fun i => rfl
    obtain ⟨H₁, hr₁, hB₁, hdefs⟩ := ERReach.define_many (G := H) (b + n) g.gate hB
      (g.w + 3 * n) (by omega) (by
        intro m hm
        by_cases h1 : m < g.w
        · rw [g.gate_u h1]
          refine ⟨?_, by rw [hx]; omega⟩
          unfold SRGadget.chainA
          split_ifs with h0
          · rw [hx]; omega
          · rw [hu (m - 1) (by omega)]; simp only; omega
        by_cases h2 : m < g.w + n
        · obtain ⟨i, rfl⟩ : ∃ i : Fin n, m = g.w + i := ⟨⟨m - g.w, by omega⟩, by simp; omega⟩
          rw [g.gate_t]
          exact ⟨by rw [hU]; omega, by rw [hx]; omega⟩
        by_cases h3 : m < g.w + 2 * n
        · obtain ⟨i, rfl⟩ : ∃ i : Fin n, m = g.w + n + i :=
            ⟨⟨m - g.w - n, by omega⟩, by simp; omega⟩
          rw [g.gate_s]
          exact ⟨by rw [hU]; omega, by rw [hx]; omega⟩
        · obtain ⟨i, rfl⟩ : ∃ i : Fin n, m = g.w + 2 * n + i :=
            ⟨⟨m - g.w - 2 * n, by omega⟩, by simp; omega⟩
          rw [g.gate_y]
          exact ⟨by rw [ht]; omega, by rw [hs]; omega⟩)
    have hD : g.Defined H₁ := by
      refine ⟨fun j hj => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have h := hdefs j (by omega)
        rw [g.gate_u hj] at h
        rw [hu j hj]
        exact h
      · have h := hdefs (g.w + i) (by omega)
        rw [g.gate_t] at h
        have e : g.t i = ⟨b + n + (g.w + i), by omega⟩ := Fin.ext (by simp only [ht]; omega)
        rw [e]
        exact h
      · have h := hdefs (g.w + n + i) (by omega)
        rw [g.gate_s] at h
        have e : g.s i = ⟨b + n + (g.w + n + i), by omega⟩ := Fin.ext (by simp only [hs]; omega)
        rw [e]
        exact h
      · have h := hdefs (g.w + 2 * n + i) (by omega)
        rw [g.gate_y] at h
        have e : g.y i = ⟨b + n + (g.w + 2 * n + i), by omega⟩ := Fin.ext (by simp only [hy]; omega)
        rw [e]
        exact h
    obtain ⟨H₂, hr₂, hB₂, hsub⟩ := g.step hSR hD (hG.trans hr₁.subset) hB₁
      (fun i => by rw [hy]; omega)
    refine ⟨b + n + C.fixed.card + 2 * n, by omega, by omega, g.w + 3 * n, H₂,
      (hr₁.trans hr₂).mono ?_, fun P hP i hi => by have := hB₂ P hP i hi; omega, hsub⟩
    generalize (G.card + 1) * (2 * N + 3) = K
    omega
  · have hC0 : C.fixed = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    have hCe : C = Pattern.empty n := Pattern.eq_of_fixed_eq hC0
    have hur : UnitRefutable G ∅ := by
      rcases hSR C (Finset.mem_insert_self _ _) with ⟨ib, hib, -⟩ | hur
      · rw [hC0] at hib
        simp at hib
      · simpa [hC0, LitSubst.pull] using hur
    have hu : UnitRefutable H (Pattern.empty N).fixed := by
      have := (hur.lift (blockEmb b (by omega))).mono hG
      simpa [Pattern.empty] using this
    obtain ⟨H₁, hr₁, hmem⟩ := ERReach.ofUnit hu
    obtain ⟨H₂, hr₂, hB₂, hmem₂⟩ := ERReach.trim hB hr₁
    refine ⟨b, by omega, by omega, 0, H₂, hr₂.mono (by nlinarith), hB₂, ?_⟩
    rw [Finset.image_insert, hCe, Pattern.lift_empty]
    refine Finset.insert_subset (hmem₂ _ hmem (by simp [Pattern.support, Pattern.empty])) ?_
    intro Q hQ
    exact hmem₂ Q (hr₁.subset (hG hQ)) (hB Q (hG hQ))

/-! ### The whole refutation -/

theorem erSimulatesSR_bound (n f m : ℕ) :
    m * (905 * n + (f + m + 1) * (2 * (n + 4 * n * m) + 3)) ≤ 1000 * (n + f + m + 1) ^ 4 := by
  set S := n + f + m + 1 with hS
  have h1 : n ≤ S := by omega
  have h2 : m ≤ S := by omega
  have h3 : f + m + 1 ≤ S := by omega
  have h4 : 1 ≤ S := by omega
  have hA : 2 * (n + 4 * n * m) + 3 ≤ 13 * S ^ 2 := by
    have : n * m ≤ S * S := Nat.mul_le_mul h1 h2
    nlinarith
  have hB : 905 * n + (f + m + 1) * (2 * (n + 4 * n * m) + 3) ≤ 918 * S ^ 3 := by
    have e1 : (f + m + 1) * (2 * (n + 4 * n * m) + 3) ≤ S * (13 * S ^ 2) := Nat.mul_le_mul h3 hA
    have e2 : n ≤ S ^ 3 := h1.trans (by nlinarith)
    nlinarith
  calc m * (905 * n + (f + m + 1) * (2 * (n + 4 * n * m) + 3)) ≤ S * (918 * S ^ 3) :=
        Nat.mul_le_mul h2 hB
    _ ≤ 1000 * S ^ 4 := by nlinarith

/-! ### Compressing an ER refutation onto the variables it uses -/

section Compress

variable {M : ℕ}

/-- **A face read on a smaller cube** placed inside the large one by `ι`: the settings on
variables outside the image of `ι` are dropped. -/
def Pattern.pullAlong (ι : Fin M ↪ Fin N) (P : Pattern N) : Pattern M where
  fixed := Finset.univ.filter fun kb : Fin M × Bool => (ι kb.1, kb.2) ∈ P.fixed
  consistent := fun k h => P.consistent (ι k)
    ⟨(Finset.mem_filter.mp h.1).2, (Finset.mem_filter.mp h.2).2⟩

theorem Pattern.mem_pullAlong_fixed (ι : Fin M ↪ Fin N) (P : Pattern N) (k : Fin M) (b : Bool) :
    (k, b) ∈ (P.pullAlong ι).fixed ↔ (ι k, b) ∈ P.fixed := by
  simp [Pattern.pullAlong]

theorem Pattern.pullAlong_lift (ι : Fin M ↪ Fin N) {e : Fin n ↪ Fin N} {e' : Fin n ↪ Fin M}
    (he : ∀ i, ι (e' i) = e i) (P : Pattern n) : (P.lift e).pullAlong ι = P.lift e' := by
  apply Pattern.eq_of_fixed_eq
  ext ⟨k, b⟩
  rw [Pattern.mem_pullAlong_fixed]
  simp only [Pattern.lift, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨i, c, hic, hi, rfl⟩
    exact ⟨i, c, hic, ι.injective ((he i).trans hi), rfl⟩
  · rintro ⟨i, c, hic, rfl, rfl⟩
    exact ⟨i, c, hic, (he i).symm, rfl⟩

end Compress

/-! ### Polynomial boundedness: ER, SR with helper variables, and untwisting -/

section Frontier

theorem Pattern.lift_trans_emb {m k : ℕ} (e₁ : Fin n ↪ Fin m) (e₂ : Fin m ↪ Fin k) (P : Pattern n) :
    (P.lift e₁).lift e₂ = P.lift (e₁.trans e₂) :=
  Pattern.eq_of_fixed_eq (by simp [Pattern.lift, Finset.image_image, Function.comp_def])

theorem cubeEmb_trans {m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    (cubeEmb h₁).trans (cubeEmb h₂) = cubeEmb (h₁.trans h₂) :=
  Function.Embedding.ext fun i => Fin.ext (by simp [cubeEmb])

theorem image_lift_lift {m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) (F : Finset (Pattern n)) :
    (F.image (Pattern.lift (cubeEmb h₁))).image (Pattern.lift (cubeEmb h₂)) =
      F.image (Pattern.lift (cubeEmb (h₁.trans h₂))) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun P _ => by
    simp only [Function.comp_apply, Pattern.lift_trans_emb, cubeEmb_trans]

end Frontier

end ERSimulatesSRSection

end Redundancy
