import Redundancy.Bridge.BoundedDefinitions

/-!
# Corollary 12, mixed definitions

`RandomRegular3CnfInPlaceMixedLowerBound` of `Statement.lean`. Every definition that depends on
at most `s` coordinates, has real (multilinear) degree `≤ s`, or is a threshold function of
total weight `≤ s`, has `𝔽₂`-degree `≤ s`; so the bounded-degree form of Corollary 12 applies
unchanged, and the classes may be mixed freely inside one refutation.

A Boolean function `f` read in a field `K` (`boolK K f v = 1` if `f v`, else `0`) has a degree
`DegLE K d` (the `K`-span of products of `≤ d` literals).

* `mob S g = ∑_{T ⊆ S} (-1)^|T| g(1_T)`: the Möbius coefficient (up to the sign `(-1)^|S|`).
* `mob_lits_eq_zero`: `mob S` kills every product of fewer than `|S|` literals, hence
  (`mob_eq_zero_of_degLE`) every `g` of degree `< |S|`.
* `eq_sum_mob`: Möbius inversion, `g = ∑_S (-1)^|S| mob S g · x_S`.
* `degLE_iff_mob`: `DegLE K d g ↔ ∀ S, d < |S| → mob S g = 0`.
* `degLE_of_charZero`: for a Boolean `f`, degree `≤ d` over a field of characteristic `0`
  gives degree `≤ d` over every field, in particular `𝔽₂`.
* `degLE_of_dependsOnly`, `degLE_threshold`: semantic support and bounded-weight thresholds.
-/

namespace Redundancy

namespace MixedDefinitions

open Finset DRATNonlin

variable {n : ℕ}

/-- The point `1_T` of the cube. -/
def pt (T : Finset (Fin n)) : Vertex n := fun i => decide (i ∈ T)

/-- The Möbius coefficient of `g` at `S`, up to the sign `(-1)^|S|`. -/
def mob {R : Type*} [CommRing R] (S : Finset (Fin n)) (g : Vertex n → R) : R :=
  ∑ T ∈ S.powerset, (-1 : R) ^ T.card * g (pt T)

theorem pt_insert (a : Fin n) (T : Finset (Fin n)) :
    pt (insert a T) = Function.update (pt T) a true := by
  funext i
  by_cases h : i = a
  · subst h; simp [pt]
  · simp [pt, h]

/-- Peeling one element off `S`. -/
theorem mob_insert {R : Type*} [CommRing R] {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    (g : Vertex n → R) :
    mob (insert a S) g = mob S g - mob S (fun v => g (Function.update v a true)) := by
  unfold mob
  rw [sum_powerset_insert ha, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
  rw [card_insert_of_notMem haT, pt_insert, pow_succ]
  ring

/-- **`mob S` kills a function that ignores some coordinate of `S`.** -/
theorem mob_eq_zero_of_ignores {R : Type*} [CommRing R] {S : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ S) (g : Vertex n → R) (hg : ∀ v, g (Function.update v a true) = g v) :
    mob S g = 0 := by
  have hS : S = insert a (S.erase a) := (insert_erase ha).symm
  rw [hS, mob_insert (notMem_erase a S)]
  have : (fun v => g (Function.update v a true)) = g := funext hg
  rw [this, sub_self]

/-- **Möbius inversion** at the points `1_U`. -/
theorem eval_pt_eq_sum {R : Type*} [CommRing R] (U : Finset (Fin n)) :
    ∀ g : Vertex n → R, g (pt U) = ∑ S ∈ U.powerset, (-1 : R) ^ S.card * mob S g := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro g
    simp [mob]
  | insert a U ha ih =>
    intro g
    rw [sum_powerset_insert ha]
    have h2 : ∀ S ∈ U.powerset, (-1 : R) ^ (insert a S).card * mob (insert a S) g =
        -((-1 : R) ^ S.card * mob S g) +
          (-1 : R) ^ S.card * mob S (fun v => g (Function.update v a true)) := by
      intro S hS
      have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
      rw [card_insert_of_notMem haS, mob_insert haS, pow_succ]
      ring
    rw [sum_congr rfl h2, sum_add_distrib, sum_neg_distrib, ← ih, add_neg_cancel_left,
      pt_insert]
    exact ih (fun v => g (Function.update v a true))

/-- The monomial `x_S` as a product of positive literals. -/
def posLits (S : Finset (Fin n)) : Finset (Fin n × Bool) := S.image fun i => (i, true)

theorem card_posLits (S : Finset (Fin n)) : (posLits S).card = S.card :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

theorem lits_posLits {K : Type*} [Field K] (S : Finset (Fin n)) (v : Vertex n) :
    lits K (posLits S) v = if S ⊆ univ.filter (fun i => v i = true) then 1 else 0 := by
  unfold lits posLits
  refine if_congr ⟨fun h i hi => ?_, fun h ib hib => ?_⟩ rfl rfl
  · exact mem_filter.mpr ⟨mem_univ _, h (i, true) (mem_image_of_mem _ hi)⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hib
    exact (mem_filter.mp (h hi)).2

theorem pt_filter (v : Vertex n) : pt (univ.filter fun i => v i = true) = v := by
  funext i; cases h : v i <;> simp [pt, h]

/-- **Möbius inversion**, as functions: `g = ∑_S (-1)^|S| mob S g · x_S`. -/
theorem eq_sum_mob {K : Type*} [Field K] (g : Vertex n → K) :
    g = ∑ S : Finset (Fin n), ((-1 : K) ^ S.card * mob S g) • lits K (posLits S) := by
  funext v
  have hv := eval_pt_eq_sum (univ.filter fun i => v i = true) g
  rw [pt_filter] at hv
  rw [hv, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, lits_posLits, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext S; simp

/-- `mob S` as a linear map. -/
def mobL (K : Type*) [Field K] (S : Finset (Fin n)) : (Vertex n → K) →ₗ[K] K where
  toFun := mob S
  map_add' f g := by
    unfold mob
    rw [← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    simp [mul_add]
  map_smul' c f := by
    unfold mob
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **`mob S` kills every product of fewer than `|S|` literals.** -/
theorem mob_lits_eq_zero {K : Type*} [Field K] {S : Finset (Fin n)}
    {s : Finset (Fin n × Bool)} (hs : s.card < S.card) : mob S (lits K s) = 0 := by
  classical
  have : ¬ S ⊆ s.image Prod.fst := fun h =>
    absurd ((card_le_card h).trans card_image_le) (not_le.mpr hs)
  obtain ⟨a, haS, hav⟩ := not_subset.mp this
  refine mob_eq_zero_of_ignores haS _ fun v => ?_
  unfold lits
  refine if_congr ⟨fun h ib hib => ?_, fun h ib hib => ?_⟩ rfl rfl
  · have hne : ib.1 ≠ a := fun e => hav (mem_image.mpr ⟨ib, hib, e⟩)
    have := h ib hib
    rwa [Function.update_of_ne hne] at this
  · have hne : ib.1 ≠ a := fun e => hav (mem_image.mpr ⟨ib, hib, e⟩)
    rw [Function.update_of_ne hne]
    exact h ib hib

/-- **Degree `≤ d` kills the Möbius coefficients above `d`.** -/
theorem mob_eq_zero_of_degLE {K : Type*} [Field K] {d : ℕ} {g : Vertex n → K}
    (hg : DegLE K d g) {S : Finset (Fin n)} (hS : d < S.card) : mob S g = 0 := by
  have hle : Submodule.span K {g : Vertex n → K | ∃ s : Finset (Fin n × Bool), s.card ≤ d ∧
      g = lits K s} ≤ LinearMap.ker (mobL K S) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact mob_lits_eq_zero (lt_of_le_of_lt hs hS)
  exact hle hg

/-- **The degree is read off the Möbius coefficients.** -/
theorem degLE_iff_mob {K : Type*} [Field K] (d : ℕ) (g : Vertex n → K) :
    DegLE K d g ↔ ∀ S : Finset (Fin n), d < S.card → mob S g = 0 := by
  refine ⟨fun hg S hS => mob_eq_zero_of_degLE hg hS, fun h => ?_⟩
  rw [eq_sum_mob g]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases hS : d < S.card
  · rw [h S hS, mul_zero, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (degLE_lits ((card_posLits S).le.trans (not_lt.mp hS)))

/-- A Boolean function read in a ring. -/
def boolK (R : Type*) [CommRing R] (f : Vertex n → Bool) : Vertex n → R :=
  fun v => if f v then 1 else 0

/-- The Möbius coefficients of a Boolean function are images of integers. -/
theorem mob_boolK (R : Type*) [CommRing R] (S : Finset (Fin n)) (f : Vertex n → Bool) :
    mob S (boolK R f) = ((mob S (boolK ℤ f) : ℤ) : R) := by
  unfold mob boolK
  push_cast
  refine sum_congr rfl fun T _ => ?_
  split_ifs <;> simp

/-- **Degree over a field of characteristic `0` bounds the degree over every field.** For a
Boolean `f`: real (multilinear) degree `≤ d` implies `𝔽_p`-degree `≤ d` for every prime `p`, and
in particular `𝔽₂`-degree `≤ d`. -/
theorem degLE_of_charZero {K L : Type*} [Field K] [CharZero K] [Field L] {d : ℕ}
    {f : Vertex n → Bool} (h : DegLE K d (boolK K f)) : DegLE L d (boolK L f) := by
  rw [degLE_iff_mob] at h ⊢
  intro S hS
  have hK := h S hS
  rw [mob_boolK] at hK ⊢
  have : mob S (boolK ℤ f) = 0 := by exact_mod_cast hK
  rw [this, Int.cast_zero]

/-- **The `𝔽₂` form**, as used in `Statement.lean` (`F2DegreeLE`). -/
theorem f2DegreeLE_of_realDegree {d : ℕ} {f : Vertex n → Bool}
    (h : DegLE ℝ d (boolK ℝ f)) : F2DegreeLE d (fun v => if f v then 1 else 0) :=
  degLE_of_charZero (L := ZMod 2) h

/-- `f` depends only on the coordinates in `S`. -/
def DependsOnly (S : Finset (Fin n)) (f : Vertex n → Bool) : Prop :=
  ∀ u v : Vertex n, (∀ i ∈ S, u i = v i) → f u = f v

/-- **Semantic support `≤ s` gives degree `≤ s` over every field.** -/
theorem degLE_of_dependsOnly {K : Type*} [Field K] {S : Finset (Fin n)} {f : Vertex n → Bool}
    (h : DependsOnly S f) : DegLE K S.card (boolK K f) := by
  classical
  rw [degLE_iff_mob]
  intro T hT
  have : ¬ T ⊆ S := fun hs => absurd (card_le_card hs) (not_le.mpr hT)
  obtain ⟨a, haT, haS⟩ := not_subset.mp this
  refine mob_eq_zero_of_ignores haT _ fun v => ?_
  unfold boolK
  rw [h (Function.update v a true) v fun i hi => ?_]
  have hia : i ≠ a := fun e => haS (by rw [← e]; exact hi)
  rw [Function.update_of_ne hia]

/-- A threshold function `[θ ≤ ∑ w_i x_i]` with integer weights. -/
def threshold (w : Fin n → ℤ) (θ : ℤ) : Vertex n → Bool :=
  fun v => decide (θ ≤ ∑ i, w i * (if v i then 1 else 0))

/-- The weight `∑ |w_i|`. -/
def totalWeight (w : Fin n → ℤ) : ℤ := ∑ i, |w i|

theorem threshold_dependsOnly (w : Fin n → ℤ) (θ : ℤ) :
    DependsOnly (univ.filter fun i => w i ≠ 0) (threshold w θ) := by
  intro u v h
  unfold threshold
  congr 2
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · rw [h i (mem_filter.mpr ⟨mem_univ _, hi⟩)]

theorem card_support_le_totalWeight (w : Fin n → ℤ) :
    ((univ.filter fun i => w i ≠ 0).card : ℤ) ≤ totalWeight w := by
  unfold totalWeight
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · have := abs_pos.mpr hi; push_cast; omega
  · exact abs_nonneg _

/-- **Threshold gates of total weight `≤ s` have degree `≤ s` over every field.** -/
theorem degLE_threshold {K : Type*} [Field K] {w : Fin n → ℤ} {θ : ℤ} {s : ℕ}
    (hw : totalWeight w ≤ s) : DegLE K s (boolK K (threshold w θ)) := by
  refine DegLE.mono (degLE_of_dependsOnly (threshold_dependsOnly w θ)) ?_
  have := card_support_le_totalWeight w
  omega

/-- **A definition is `s`-bounded** if it has semantic support `≤ s`, or `𝔽₂`-degree `≤ s`, or
real degree `≤ s`, or is a threshold function of total weight `≤ s`. -/
def BoundedDef (s : ℕ) (f : Vertex n → Bool) : Prop :=
  (∃ S : Finset (Fin n), S.card ≤ s ∧ DependsOnly S f) ∨
  F2DegreeLE s (fun v => if f v then 1 else 0) ∨
  DegLE ℝ s (boolK ℝ f) ∨
  (∃ (w : Fin n → ℤ) (θ : ℤ), totalWeight w ≤ s ∧ f = threshold w θ)

theorem f2_of_boundedDef {s : ℕ} {f : Vertex n → Bool} (h : BoundedDef s f) :
    F2DegreeLE s (fun v => if f v then 1 else 0) := by
  rcases h with ⟨S, hS, hd⟩ | h | h | ⟨w, θ, hw, rfl⟩
  · exact DegLE.mono (degLE_of_dependsOnly (K := ZMod 2) hd) hS
  · exact h
  · exact f2DegreeLE_of_realDegree h
  · exact degLE_threshold (K := ZMod 2) hw

/-! ### In-place extended resolution (Corollary 12) -/

/-- Weakening the admissibility predicate of a labelled run. -/
theorem labelled_weaken {α : Type} {ι : Fin n → α} {κ : (Bool → Bool → Bool) → α → α → α}
    {ok ok' : α → Prop} (hok : ∀ a, ok a → ok' a) {X : Finset (Fin n)} {F Γ : CNF n}
    {lab : Fin n → α} {k : ℕ} (h : InPlaceERLabelled ι κ ok X F Γ lab k) :
    InPlaceERLabelled ι κ ok' X F Γ lab k := by
  induction h with
  | start => exact .start
  | res _ hs ih => exact .res ih hs
  | del C _ hC ih => exact .del C ih hC
  | define z a b g _ hz ha hb hzΓ hg ih => exact .define z a b g ih hz ha hb hzΓ (hok _ hg)

/-- **Every definition is `s`-bounded** (`BoundedDef`), as a function of the starting names;
different definitions may use different clauses of `BoundedDef`. -/
def InPlaceERBoundedDefAtMost (s : ℕ) (X : Finset (Fin n)) (F Γ : CNF n) (k : ℕ) : Prop :=
  ∃ φ, InPlaceERLabelled (fun x v => v x) (fun g f₁ f₂ v => g (f₁ v) (f₂ v))
    (fun f => BoundedDef s f) X F Γ φ k

theorem InPlaceERBoundedDefAtMost.toDegree {s : ℕ} {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ}
    (h : InPlaceERBoundedDefAtMost s X F Γ k) : InPlaceERDegreeAtMost s X F Γ k := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, labelled_weaken (fun f hf => f2_of_boundedDef hf) h⟩

/-- The lower bound for the mixed class (the bound of `LowerBoundInPlaceBoundedDefinitions`). -/
def LowerBoundInPlaceMixed (P N : ℕ) (F : CNF (N * 3)) : Prop :=
  ∀ (t s : ℕ) (X : Finset (Fin (N * 3 + t))) (Γ : CNF (N * 3 + t)) (k : ℕ),
    1 ≤ s → 8 * s ≤ boundedERDegree P N → (∅ : Clause (N * 3 + t)) ∈ Γ →
    InPlaceERBoundedDefAtMost s X (embed (Nat.le_add_right (N * 3) t) F) Γ k →
    Real.exp (((boundedERDegree P N / (4 * s) : ℕ) : ℝ) / (2 * ((boundedERBase P : ℕ) : ℝ) ^ s)) ≤
      ((2 * F.card + k : ℕ) : ℝ)

open Classical in
/-- **Corollary 12 for the mixed class**: semantic support, `𝔽₂`-degree, real degree and
bounded-weight threshold definitions, mixed freely. -/
def RandomRegular3CnfInPlaceMixedLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        LowerBoundInPlaceMixed P N F).card : ℝ)

theorem lowerBoundInPlaceMixed_of {P N : ℕ} {F : CNF (N * 3)}
    (h : LowerBoundInPlaceBoundedDefinitions P N F) : LowerBoundInPlaceMixed P N F :=
  fun t s X Γ k hs h8 hΓ hrun => h t s X Γ k hs h8 hΓ (Or.inr (Or.inl hrun.toDegree))

open Classical in
theorem randomRegular3Cnf_inPlaceMixedLowerBound : RandomRegular3CnfInPlaceMixedLowerBound := by
  intro P hP ε hε
  filter_upwards [Bridge.randomRegular3Cnf_inPlaceBoundedLowerBound P hP ε hε] with N hN
  obtain ⟨h1, h2⟩ := hN
  refine ⟨h1, h2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    have hF' := (mem_filter.mp hF).2
    exact mem_filter.mpr ⟨mem_univ _, hF'.1, hF'.2.1, lowerBoundInPlaceMixed_of hF'.2.2⟩

end MixedDefinitions

/-- **Corollary 12, mixed definitions** (`MixedDefinitions.randomRegular3Cnf_inPlaceMixedLowerBound`;
the definitions of `PaperDefinitions.lean` are those of the library, unfolded). -/
theorem Bridge.randomRegular3Cnf_inPlaceMixedLowerBound :
    RandomRegular3CnfInPlaceMixedLowerBound :=
  MixedDefinitions.randomRegular3Cnf_inPlaceMixedLowerBound

end Redundancy
