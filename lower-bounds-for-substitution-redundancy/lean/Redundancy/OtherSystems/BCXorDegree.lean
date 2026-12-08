import Redundancy.OtherSystems.PCDegreeLowerBound

/-!
# A degree lower bound with criticality constraints

A polynomial calculus degree lower bound over every field for the formula with its criticality
constraints, from expansion of the two-sorted system. Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## The degree lower bound for `F'` from two-sorted peeling

* **The signed repair** (`pairOp`): at `x = ¬s` take the three repairs `(1,0)`, `(0,1)`,
  `(1,1)` (in literal values) with signs `+, +, −`. Every corner used satisfies the
  constraints, the signs sum to `1`, and the first moments of `a` and of `b` are those of the
  repair at `x = s`. So the operator fixes the monomials off `{a, b}` and sends every other
  monomial to *strictly smaller degree* (`pairOp_mono_fix`, `pairOp_mono_low`). Over `𝔽₂` it
  is the sum of the three repairs.
* **The abstract lower bound** (`PeelSys.not_cornerRefutes`): a system of local constraints with a
  peeling relation that is antitone, absorbed by stuck sets, never applies inside the window,
  transports reducibility, and expands (`|Γ| ≤ k |S|` for `Γ` stuck relative to `S`), has no
  refutation of degree `D` from generators that each lie in the ideal of one constraint.
  This is with "boundary inside `S`" replaced by "stuck relative to `S`".
* **Result** (`critBoard_not_pcRefutes`): if the two-sorted system expands (`CritExp`) then
  `F ∪ critBoard F` has no polynomial calculus refutation of degree `D`, over any field; and
  `bcXor_size_lowerBound_of_critExp`: under `PangDegreeSize`, every refutation in BC⁻ / RAT⁻ over
  Res(⊕) has `2^{D²/(c n)} ≤ 3 · 2^M · S`. -/

namespace Redundancy

namespace BCXor

open MvPolynomial Finset Functional PolyCalc DRATNonlin ARLowerBound Cnf XorRigidity

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Reduction in a degree order -/

/-- The key of the order on monomials: degree first, then colexicographic. -/
def dkey (S : Finset (Fin n)) : ℕ ×ₗ Colex (Finset (Fin n)) := toLex (S.card, toColex S)

theorem dkey_lt_iff {T S : Finset (Fin n)} :
    dkey T < dkey S ↔ T.card < S.card ∨ (T.card = S.card ∧ toColex T < toColex S) :=
  Prod.Lex.toLex_lt_toLex

theorem dkey_lt_of_card_lt {T S : Finset (Fin n)} (h : T.card < S.card) : dkey T < dkey S :=
  dkey_lt_iff.mpr (Or.inl h)

theorem dkey_injective : Function.Injective (dkey : Finset (Fin n) → _) := by
  intro S T h
  have h2 : (ofLex (dkey S)).2 = (ofLex (dkey T)).2 := by rw [h]
  exact toColex_inj.mp h2

theorem dkey_le_of_subset {T S : Finset (Fin n)} (h : T ⊆ S) : dkey T ≤ dkey S := by
  by_cases hTS : T = S
  · rw [hTS]
  · exact (dkey_lt_of_card_lt (card_lt_card (ssubset_of_subset_of_ne h hTS))).le

/-- The monomials before `S`. -/
def dbelow (K : Type*) [Field K] (S : Finset (Fin n)) : Submodule K (Vertex n → K) :=
  monoSpan K (fun T => dkey T < dkey S)

/-- `x_S` is reducible modulo `I` in the degree order. -/
def dRed (I : Submodule K (Vertex n → K)) (S : Finset (Fin n)) : Prop :=
  mono K S ∈ I ⊔ dbelow K S

theorem dRed.mono {I J : Submodule K (Vertex n → K)} (h : I ≤ J) {S : Finset (Fin n)}
    (hS : dRed I S) : dRed J S := sup_le_sup_right h _ hS

/-- The span of the irreducible monomials. -/
def dirr (I : Submodule K (Vertex n → K)) : Submodule K (Vertex n → K) :=
  monoSpan K (fun S => ¬ dRed I S)

theorem mono_mem_sup_dirr (I : Submodule K (Vertex n → K)) (S : Finset (Fin n)) :
    mono K S ∈ I ⊔ dirr I := by
  have : Finite (Colex (Finset (Fin n))) := Finite.of_equiv _ toColex
  suffices h : ∀ c : ℕ ×ₗ Colex (Finset (Fin n)), ∀ S : Finset (Fin n), dkey S = c →
      mono K S ∈ I ⊔ dirr I from h _ S rfl
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro S hS
    by_cases hr : dRed I S
    · have hb : dbelow K S ≤ I ⊔ dirr I := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨T, hT, rfl⟩
        exact ih (dkey T) (hS ▸ hT) T rfl
      exact (sup_le le_sup_left hb) hr
    · exact (le_sup_right : dirr I ≤ I ⊔ dirr I) (mono_mem_monoSpan hr)

theorem sup_dirr (I : Submodule K (Vertex n → K)) : I ⊔ dirr I = ⊤ := by
  rw [eq_top_iff, ← monoSpan_true]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, -, rfl⟩
  exact mono_mem_sup_dirr I T

theorem inf_dirr (I : Submodule K (Vertex n → K)) : I ⊓ dirr I = ⊥ := by
  classical
  have key : ∀ A : Finset (Finset (Fin n)), (∀ S ∈ A, ¬ dRed I S) →
      ∀ g ∈ I, g ∈ Submodule.span K (mono K '' (A : Set (Finset (Fin n)))) → g = 0 := by
    intro A
    induction A using Finset.induction_on_max_value (fun S : Finset (Fin n) => dkey S) with
    | empty =>
      intro _ g _ hg
      simpa using hg
    | insert a s ha hmax ih =>
      intro hirr g hgI hg
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_span_insert] at hg
      obtain ⟨c, z, hz, rfl⟩ := hg
      have hzb : z ∈ dbelow K a := by
        refine Submodule.span_mono ?_ hz
        rintro _ ⟨T, hT, rfl⟩
        refine ⟨T, ?_, rfl⟩
        have hTa : T ≠ a := fun h => ha (h ▸ hT)
        exact lt_of_le_of_ne (hmax T hT) fun h => hTa (dkey_injective h)
      by_cases hc : c = 0
      · subst hc
        rw [zero_smul, zero_add] at hgI ⊢
        exact ih (fun S hS => hirr S (Finset.mem_insert_of_mem hS)) z hgI hz
      · exfalso
        apply hirr a (Finset.mem_insert_self a s)
        have e : mono K a = c⁻¹ • (c • mono K a + z) + (-(c⁻¹ • z)) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
          abel
        unfold dRed
        rw [e]
        exact Submodule.add_mem_sup (I.smul_mem _ hgI)
          ((dbelow K a).neg_mem ((dbelow K a).smul_mem _ hzb))
  rw [eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  refine key (Finset.univ.filter fun S => ¬ dRed I S) (fun S hS => (Finset.mem_filter.mp hS).2)
    g hg.1 ?_
  have : (mono K '' ((Finset.univ.filter fun S => ¬ dRed I S : Finset (Finset (Fin n))) :
      Set (Finset (Fin n)))) = mono K '' {S | ¬ dRed I S} := by
    congr 1
    ext S
    simp
  rw [this]
  exact hg.2

theorem isCompl_dirr (I : Submodule K (Vertex n → K)) : IsCompl (dirr I) I :=
  ⟨disjoint_iff.mpr (by rw [inf_comm]; exact inf_dirr I),
    codisjoint_iff.mpr (by rw [sup_comm]; exact sup_dirr I)⟩

/-- **The normal form modulo `I`** in the degree order. -/
noncomputable def dred (I : Submodule K (Vertex n → K)) :
    (Vertex n → K) →ₗ[K] (Vertex n → K) :=
  (dirr I).projection I (isCompl_dirr I)

theorem dred_mem (I : Submodule K (Vertex n → K)) (f : Vertex n → K) : dred I f ∈ dirr I :=
  Submodule.projection_apply_mem _ f

theorem sub_dred_mem (I : Submodule K (Vertex n → K)) (f : Vertex n → K) : f - dred I f ∈ I :=
  Submodule.sub_projection_mem _ f

theorem dred_eq_zero {I : Submodule K (Vertex n → K)} {f : Vertex n → K} (hf : f ∈ I) :
    dred I f = 0 :=
  Submodule.projection_apply_of_mem_right _ hf

theorem dred_unique {I : Submodule K (Vertex n → K)} {f g : Vertex n → K} (hg : g ∈ dirr I)
    (hfg : f - g ∈ I) : dred I f = g := by
  have h1 : dred I (f - g) = 0 := dred_eq_zero hfg
  have h2 : dred I g = g := Submodule.projection_apply_of_mem_left _ hg
  rw [map_sub, h2, sub_eq_zero] at h1
  exact h1

theorem dred_congr {I : Submodule K (Vertex n → K)} {f g : Vertex n → K} (hfg : f - g ∈ I) :
    dred I f = dred I g := by
  have h1 : dred I (f - g) = 0 := dred_eq_zero hfg
  rwa [map_sub, sub_eq_zero] at h1

/-- **An operator lowers** if it sends each monomial to itself or to smaller degree. -/
def Lowers (Φ : (Vertex n → K) →ₗ[K] (Vertex n → K)) : Prop :=
  ∀ T, Φ (mono K T) ∈ monoSpan K (fun T' => T' = T ∨ T'.card < T.card)

theorem Lowers.below {Φ : (Vertex n → K) →ₗ[K] (Vertex n → K)} (h : Lowers Φ)
    {S : Finset (Fin n)} {z : Vertex n → K} (hz : z ∈ dbelow K S) : Φ z ∈ dbelow K S := by
  refine map_mem_monoSpan Φ (fun T hT => monoSpan_mono (fun T' hT' => ?_) (h T)) hz
  rcases hT' with rfl | hlt
  · exact hT
  · exact (dkey_lt_of_card_lt hlt).trans hT

/-- **Reducibility is transported** by lowering operators that map the ideal and fix `x_S`. -/
theorem dRed.of_op {I J : Submodule K (Vertex n → K)} (Φ : (Vertex n → K) →ₗ[K] (Vertex n → K))
    (hI : ∀ f ∈ I, Φ f ∈ J) {S : Finset (Fin n)} (hS : Φ (ARLowerBound.mono
      K S) = ARLowerBound.mono K S)
    (hlow : ∀ z ∈ dbelow K S, Φ z ∈ dbelow K S) (h : dRed I S) : dRed J S := by
  obtain ⟨g, hg, z, hz, hgz⟩ := Submodule.mem_sup.mp h
  unfold dRed
  rw [← hS, ← hgz, map_add]
  exact Submodule.add_mem_sup (hI g hg) (hlow z hz)

/-! ### Local constraint systems and the abstract lower bound -/

/-- **A system of local constraints** on the cube. -/
structure CSys (n : ℕ) (ι : Type) where
  /-- the constraint holds at the corner -/
  holds : ι → Vertex n → Prop
  /-- the variables it reads -/
  cv : ι → Finset (Fin n)
  loc : ∀ c v w, (∀ i ∈ cv c, w i = v i) → holds c v → holds c w

namespace CSys

variable {ι : Type} (𝒞 : CSys n ι)

/-- The functions vanishing where all constraints of `Γ` hold. -/
def ideal (K : Type*) [Field K] (Γ : Finset ι) : Submodule K (Vertex n → K) where
  carrier := {f | ∀ v, (∀ c ∈ Γ, 𝒞.holds c v) → f v = 0}
  add_mem' := fun hf hg v hv => by rw [Pi.add_apply, hf v hv, hg v hv, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf v hv => by rw [Pi.smul_apply, hf v hv, smul_zero]

theorem ideal_mono {Γ Δ : Finset ι} (h : Γ ⊆ Δ) : 𝒞.ideal K Γ ≤ 𝒞.ideal K Δ :=
  fun _ hf v hv => hf v fun c hc => hv c (h hc)

theorem mul_mem_ideal {Γ : Finset ι} (g : Vertex n → K) {f : Vertex n → K}
    (hf : f ∈ 𝒞.ideal K Γ) : g * f ∈ 𝒞.ideal K Γ := fun v hv => by
  rw [Pi.mul_apply, hf v hv, mul_zero]

theorem ideal_empty : 𝒞.ideal K (∅ : Finset ι) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext v
  exact hf v fun c hc => absurd hc (Finset.notMem_empty c)

/-- The variables read by `Γ`. -/
def vars (Γ : Finset ι) : Finset (Fin n) := Γ.biUnion 𝒞.cv

theorem vars_mono {Γ Δ : Finset ι} (h : Γ ⊆ Δ) : 𝒞.vars Γ ⊆ 𝒞.vars Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem pre_zeroOut_mem_ideal {Γ : Finset ι} {W : Finset (Fin n)} (hW : 𝒞.vars Γ ⊆ W)
    {f : Vertex n → K} (hf : f ∈ 𝒞.ideal K Γ) : pre K (zeroOut W) f ∈ 𝒞.ideal K Γ := by
  intro v hv
  rw [pre_apply]
  refine hf _ fun c hc => 𝒞.loc c v _ (fun i hi => ?_) (hv c hc)
  unfold zeroOut
  rw [if_pos (hW (mem_biUnion.mpr ⟨c, hc, hi⟩))]

/-- The normal form of a function on `W ⊇ vars Γ` stays on `W`. -/
theorem dred_mem_of_vars {Γ : Finset ι} {W : Finset (Fin n)} (hW : 𝒞.vars Γ ⊆ W)
    {f : Vertex n → K} (hf : f ∈ monoSpan K (fun T => T ⊆ W)) :
    dred (𝒞.ideal K Γ) f ∈ monoSpan K (fun T => ¬ dRed (𝒞.ideal K Γ) T ∧ T ⊆ W) := by
  set g := dred (𝒞.ideal K Γ) f with hg
  have h1 : pre K (zeroOut W) g ∈ monoSpan K (fun T => ¬ dRed (𝒞.ideal K Γ) T ∧ T ⊆ W) := by
    refine map_mem_monoSpan (pre K (zeroOut W)) (p := fun T => ¬ dRed (𝒞.ideal K Γ) T)
      (fun T hT => ?_) (dred_mem _ f)
    rw [pre_zeroOut_mono]
    split_ifs with h
    · exact mono_mem_monoSpan ⟨hT, h⟩
    · exact Submodule.zero_mem _
  have h2 : f - pre K (zeroOut W) g ∈ 𝒞.ideal K Γ := by
    have := 𝒞.pre_zeroOut_mem_ideal hW (sub_dred_mem (𝒞.ideal K Γ) f)
    rwa [map_sub, pre_zeroOut_eq_self hf] at this
  have h3 : dred (𝒞.ideal K Γ) f = pre K (zeroOut W) g :=
    dred_unique (monoSpan_mono (fun T hT => hT.1) h1) h2
  rw [hg, h3]
  exact h1

end CSys

section Abstract

open Classical

variable {ι : Type} [DecidableEq ι] {𝒞 : CSys n ι}
  {Peel : Finset ι → ι → Finset (Fin n) → Prop} {U : Finset ι} {s k m w D : ℕ}

/-- No constraint of `Γ` peels relative to the window `S`. -/
def Stuck (Peel : Finset ι → ι → Finset (Fin n) → Prop) (Γ : Finset ι) (S : Finset (Fin n)) :
    Prop := ∀ a ∈ Γ, ¬ Peel Γ a S

/-- **A peeling system with expansion**: the hypotheses of the abstract degree lower bound. -/
structure PeelSys (K : Type*) [Field K] (𝒞 : CSys n ι)
    (Peel : Finset ι → ι → Finset (Fin n) → Prop) (U : Finset ι) (s k m w D : ℕ) : Prop where
  anti : ∀ {Γ Γ' : Finset ι} {a : ι} {S S' : Finset (Fin n)}, Peel Γ a S → Γ' ⊆ Γ → S' ⊆ S →
    Peel Γ' a S'
  abs : ∀ {Γ Δ : Finset ι} {a : ι} {S : Finset (Fin n)}, Peel (Γ ∪ Δ) a S → a ∈ Γ → a ∉ Δ →
    Stuck Peel Δ S → Peel Γ a (S ∪ 𝒞.vars Δ)
  self : ∀ {Γ : Finset ι} {a : ι} {S : Finset (Fin n)}, 𝒞.cv a ⊆ S → ¬ Peel Γ a S
  red : ∀ {Γ : Finset ι} {a : ι} {S : Finset (Fin n)}, a ∈ Γ → Γ ⊆ U → Peel Γ a S →
    dRed (𝒞.ideal K Γ) S → dRed (𝒞.ideal K (Γ.erase a)) S
  exp : ∀ Γ ⊆ U, Γ.card ≤ s → ∀ S : Finset (Fin n), Stuck Peel Γ S → Γ.card ≤ k * S.card
  hs : 2 * (k * m) ≤ s
  hs1 : 1 ≤ s
  hw : ∀ c ∈ U, (𝒞.cv c).card ≤ w
  hm : D + w * (k * D) ≤ m

/-- `Γ` is supported on `S`. -/
def Supd (Peel : Finset ι → ι → Finset (Fin n) → Prop) (U : Finset ι) (s : ℕ)
    (S : Finset (Fin n)) (Γ : Finset ι) : Prop :=
  Γ ⊆ U ∧ Γ.card ≤ s ∧ Stuck Peel Γ S

/-- **The support of `S`**: the union of the sets supported on `S`. -/
noncomputable def Sup (Peel : Finset ι → ι → Finset (Fin n) → Prop) (U : Finset ι) (s : ℕ)
    (S : Finset (Fin n)) : Finset ι :=
  (U.powerset.filter fun Γ => Γ.card ≤ s ∧ Stuck Peel Γ S).biUnion id

theorem Supd.subset_Sup {S : Finset (Fin n)} {Γ : Finset ι} (h : Supd Peel U s S Γ) :
    Γ ⊆ Sup Peel U s S :=
  Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h.2⟩)

namespace PeelSys

variable (h : PeelSys K 𝒞 Peel U s k m w D)
include h

theorem stuck_mono {Γ : Finset ι} {S S' : Finset (Fin n)} (hS : S ⊆ S') (hΓ : Stuck Peel Γ S) :
    Stuck Peel Γ S' := fun a ha hp => hΓ a ha (h.anti hp (Finset.Subset.refl _) hS)

theorem Sup_mono {S S' : Finset (Fin n)} (hS : S ⊆ S') : Sup Peel U s S ⊆ Sup Peel U s S' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ fun Γ hΓ => by
    rw [Finset.mem_filter] at hΓ ⊢
    exact ⟨hΓ.1, hΓ.2.1, h.stuck_mono hS hΓ.2.2⟩

theorem stuck_union {A B : Finset ι} {S : Finset (Fin n)} (hA : Stuck Peel A S)
    (hB : Stuck Peel B S) : Stuck Peel (A ∪ B) S := by
  intro a ha hp
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hA a ha (h.anti hp Finset.subset_union_left (Finset.Subset.refl _))
  · exact hB a ha (h.anti hp Finset.subset_union_right (Finset.Subset.refl _))

theorem supd_card {S : Finset (Fin n)} {Γ : Finset ι} (hΓ : Supd Peel U s S Γ) :
    Γ.card ≤ k * S.card := h.exp Γ hΓ.1 hΓ.2.1 S hΓ.2.2

theorem supd_union {S : Finset (Fin n)} (hS : S.card ≤ m) {A B : Finset ι}
    (hA : Supd Peel U s S A) (hB : Supd Peel U s S B) : Supd Peel U s S (A ∪ B) := by
  refine ⟨Finset.union_subset hA.1 hB.1, ?_, h.stuck_union hA.2.2 hB.2.2⟩
  have h1 := h.supd_card hA
  have h2 := h.supd_card hB
  have h3 : k * S.card ≤ k * m := Nat.mul_le_mul_left k hS
  have h4 := Finset.card_union_le A B
  have h5 := h.hs
  omega

theorem supd_Sup {S : Finset (Fin n)} (hS : S.card ≤ m) :
    Supd Peel U s S (Sup Peel U s S) := by
  have key : ∀ 𝒜 : Finset (Finset ι), (∀ Γ ∈ 𝒜, Supd Peel U s S Γ) →
      Supd Peel U s S (𝒜.biUnion id) := by
    intro 𝒜
    induction 𝒜 using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.biUnion_empty]
      exact ⟨Finset.empty_subset _, by simp, fun a ha => absurd ha (Finset.notMem_empty a)⟩
    | insert a 𝒜 ha ih =>
      intro hall
      rw [Finset.biUnion_insert]
      exact h.supd_union hS (hall a (Finset.mem_insert_self a 𝒜))
        (ih fun Γ hΓ => hall Γ (Finset.mem_insert_of_mem hΓ))
  exact key _ fun Γ hΓ =>
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1, (Finset.mem_filter.mp hΓ).2⟩

/-- A small set stuck relative to `S' ⊆ S ∪ vars (Sup S)` is inside `Sup S`. -/
theorem subset_Sup_of {S S' : Finset (Fin n)} (hS : S.card ≤ m)
    (hS' : S' ⊆ S ∪ 𝒞.vars (Sup Peel U s S)) {Γ' : Finset ι} (hΓ' : Γ' ⊆ U)
    (hb : Stuck Peel Γ' S') (hc : Γ'.card ≤ k * m) : Γ' ⊆ Sup Peel U s S := by
  have hSup := h.supd_Sup hS
  have hU : Supd Peel U s S (Γ' ∪ Sup Peel U s S) := by
    refine ⟨Finset.union_subset hΓ' hSup.1, ?_, fun a ha hp => ?_⟩
    · have h1 := h.supd_card hSup
      have h3 : k * S.card ≤ k * m := Nat.mul_le_mul_left k hS
      have h4 := Finset.card_union_le Γ' (Sup Peel U s S)
      have h5 := h.hs
      omega
    · by_cases haS : a ∈ Sup Peel U s S
      · exact hSup.2.2 a haS (h.anti hp Finset.subset_union_right (Finset.Subset.refl _))
      · have haΓ : a ∈ Γ' := (Finset.mem_union.mp ha).resolve_right haS
        exact hb a haΓ (h.anti (h.abs hp haΓ haS hSup.2.2) (Finset.Subset.refl _) hS')
  exact Finset.subset_union_left.trans hU.subset_Sup

/-- **Peeling to a stuck set.** -/
theorem red_peel_all (Γ : Finset ι) (hΓ : Γ ⊆ U) {S : Finset (Fin n)}
    (hr : dRed (𝒞.ideal K Γ) S) : ∃ Γ' ⊆ Γ, Stuck Peel Γ' S ∧ dRed (𝒞.ideal K Γ') S := by
  induction Γ using Finset.strongInduction with
  | H Γ ih =>
    by_cases hb : Stuck Peel Γ S
    · exact ⟨Γ, Finset.Subset.refl _, hb, hr⟩
    · unfold Stuck at hb
      push Not at hb
      obtain ⟨a, ha, hp⟩ := hb
      obtain ⟨Γ', hΓ'sub, hb', hr'⟩ := ih (Γ.erase a) (Finset.erase_ssubset ha)
        ((Finset.erase_subset _ _).trans hΓ) (h.red ha hΓ hp hr)
      exact ⟨Γ', hΓ'sub.trans (Finset.erase_subset _ _), hb', hr'⟩

end PeelSys

/-- **The operator**: `x_S` goes to its normal form modulo the constraints of its support. -/
noncomputable def arD (K : Type*) [Field K] (𝒞 : CSys n ι)
    (Peel : Finset ι → ι → Finset (Fin n) → Prop) (U : Finset ι) (s : ℕ) :
    (Vertex n → K) →ₗ[K] (Vertex n → K) :=
  (monoBasis n K).constr K fun S => dred (𝒞.ideal K (Sup Peel U s S)) (mono K S)

theorem arD_mono (S : Finset (Fin n)) :
    arD K 𝒞 Peel U s (mono K S) = dred (𝒞.ideal K (Sup Peel U s S)) (mono K S) := by
  have := (monoBasis n K).constr_basis K
    (fun S => dred (𝒞.ideal K (Sup Peel U s S)) (mono K S)) S
  rwa [monoBasis_apply] at this

omit [DecidableEq ι] in
theorem card_vars_le' {Γ : Finset ι} (hw : ∀ c ∈ Γ, (𝒞.cv c).card ≤ w) :
    (𝒞.vars Γ).card ≤ w * Γ.card := by
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul Γ 𝒞.cv w hw

theorem PeelSys.arD_eq_dred (h : PeelSys K 𝒞 Peel U s k m w D) {B : Finset (Fin n)}
    (hB : B.card ≤ D)
    {f : Vertex n → K} (hf : f ∈ monoSpan K (fun T => T ⊆ B ∪ 𝒞.vars (Sup Peel U s B))) :
    arD K 𝒞 Peel U s f = dred (𝒞.ideal K (Sup Peel U s B)) f := by
  refine eq_on_monoSpan _ _ (fun T hT => ?_) hf
  have hDm : D ≤ m := le_trans (Nat.le_add_right _ _) h.hm
  have hBm : B.card ≤ m := hB.trans hDm
  have hΔ := h.supd_Sup hBm
  have hΔc : (Sup Peel U s B).card ≤ k * D :=
    (h.supd_card hΔ).trans (Nat.mul_le_mul_left k hB)
  have hvars : (𝒞.vars (Sup Peel U s B)).card ≤ w * (k * D) :=
    (card_vars_le' fun c hc => h.hw c (hΔ.1 hc)).trans (Nat.mul_le_mul_left w hΔc)
  have hTm : T.card ≤ m := by
    have h1 := Finset.card_le_card hT
    have h2 := Finset.card_union_le B (𝒞.vars (Sup Peel U s B))
    have h3 := h.hm
    omega
  have hkDm : k * D ≤ k * m := Nat.mul_le_mul_left k hDm
  have hST := h.supd_Sup hTm
  have hsub : Sup Peel U s T ⊆ Sup Peel U s B :=
    h.subset_Sup_of hBm hT hST.1 hST.2.2
      ((h.supd_card hST).trans (Nat.mul_le_mul_left k hTm))
  rw [arD_mono]
  symm
  refine dred_unique ?_ (𝒞.ideal_mono hsub (sub_dred_mem _ _))
  have hg := 𝒞.dred_mem_of_vars (K := K) (Γ := Sup Peel U s T)
    (W := T ∪ 𝒞.vars (Sup Peel U s T)) Finset.subset_union_right
    (mono_mem_monoSpan Finset.subset_union_left)
  refine monoSpan_mono (fun V hV hred => hV.1 ?_) hg
  obtain ⟨Δ', hΔ', hb', hr⟩ := h.red_peel_all _ hΔ.1 hred
  have hsub' : Δ' ⊆ Sup Peel U s T :=
    h.subset_Sup_of hTm hV.2 (hΔ'.trans hΔ.1) hb'
      ((Finset.card_le_card hΔ').trans (hΔc.trans hkDm))
  exact hr.mono (𝒞.ideal_mono hsub')

/-- **The abstract degree lower bound.** Generators that each vanish where one constraint of `U`
holds, and read only its variables, have no refutation of degree `D ≥ w`. -/
theorem PeelSys.not_cornerRefutes (h : PeelSys K 𝒞 Peel U s k m w D) (hwD : w ≤ D)
    {κ : Type*} (P : κ → MvPolynomial (Fin n) K)
    (hP : ∀ j, ∃ c ∈ U, cornerFn (P j) ∈ 𝒞.ideal K {c} ∧
      ∀ v, cornerFn (P j) (zeroOut (𝒞.cv c) v) = cornerFn (P j) v) :
    ¬ CornerRefutes P D := by
  refine not_cornerRefutes_of_razborov (arD K 𝒞 Peel U s) ?_ ?_ ?_
  · rw [← mono_empty, arD_mono]
    have hS := h.supd_Sup (S := ∅) (by simp)
    have h0 : Sup Peel U s ∅ = ∅ := by
      have := h.supd_card hS
      rw [Finset.card_empty, mul_zero] at this
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp this)
    rw [h0, 𝒞.ideal_empty]
    have hsub := sub_dred_mem (⊥ : Submodule K (Vertex n → K)) (mono K ∅)
    rw [Submodule.mem_bot, sub_eq_zero] at hsub
    rw [← hsub, mono_empty]
    intro h1
    have := congrFun h1 (fun _ => false)
    simp at this
  · intro j _
    obtain ⟨c, hcU, hid, hloc⟩ := hP j
    have hcc : (𝒞.cv c).card ≤ D := (h.hw c hcU).trans hwD
    have hmem : cornerFn (P j) ∈ monoSpan K (fun T => T ⊆ 𝒞.cv c) :=
      mem_monoSpan_of_zeroOut hloc
    rw [h.arD_eq_dred hcc
      (monoSpan_mono (fun T hT => hT.trans Finset.subset_union_left) hmem)]
    have hsupd : Supd Peel U s (𝒞.cv c) {c} := by
      refine ⟨Finset.singleton_subset_iff.mpr hcU, by simpa using h.hs1, fun a _ => ?_⟩
      exact fun hp => h.self (a := a) (Γ := {c}) (by
        rename_i ha
        rw [Finset.mem_singleton.mp ha]) hp
    exact dred_eq_zero (𝒞.ideal_mono
      (Finset.singleton_subset_iff.mpr (hsupd.subset_Sup (Finset.mem_singleton_self c))) hid)
  · intro i p hp
    have hpm := cornerFn_mem_monoSpan (K := K) (d := D - 1) (p := p) (by omega)
    set xi : Vertex n → K := fun v => cubePoint K v i with hxi
    have key : ∀ S : Finset (Fin n), S.card ≤ D - 1 →
        arD K 𝒞 Peel U s (xi * mono K S) =
          arD K 𝒞 Peel U s (xi * arD K 𝒞 Peel U s (mono K S)) := by
      intro S hS
      have e1 : ∀ T : Finset (Fin n), xi * mono K T = mono K (insert i T) :=
        fun T => mono_insert i T
      have hBc : (insert i S).card ≤ D := by
        have := Finset.card_insert_le i S
        omega
      have hmono : Sup Peel U s S ⊆ Sup Peel U s (insert i S) :=
        h.Sup_mono (Finset.subset_insert i S)
      have hg : arD K 𝒞 Peel U s (mono K S) ∈
          monoSpan K (fun T => T ⊆ S ∪ 𝒞.vars (Sup Peel U s S)) := by
        rw [arD_mono]
        exact monoSpan_mono (fun T hT => hT.2) (𝒞.dred_mem_of_vars (K := K)
          (Γ := Sup Peel U s S) (W := S ∪ 𝒞.vars (Sup Peel U s S)) Finset.subset_union_right
          (mono_mem_monoSpan Finset.subset_union_left))
      have hxg : xi * arD K 𝒞 Peel U s (mono K S) ∈
          monoSpan K (fun T => T ⊆ insert i S ∪ 𝒞.vars (Sup Peel U s (insert i S))) := by
        refine map_mem_monoSpan (LinearMap.mulLeft K xi) (fun T hT => ?_) hg
        rw [LinearMap.mulLeft_apply, e1]
        exact mono_mem_monoSpan (Finset.insert_subset
          (Finset.mem_union_left _ (Finset.mem_insert_self i S))
          (hT.trans (Finset.union_subset_union (Finset.subset_insert i S)
            (𝒞.vars_mono hmono))))
      have hdiff : xi * mono K S - xi * arD K 𝒞 Peel U s (mono K S) ∈
          𝒞.ideal K (Sup Peel U s (insert i S)) := by
        rw [← mul_sub, arD_mono]
        exact 𝒞.mul_mem_ideal xi (𝒞.ideal_mono hmono (sub_dred_mem _ _))
      rw [h.arD_eq_dred hBc hxg, ← dred_congr hdiff, e1, arD_mono]
    exact eq_on_monoSpan ((arD K 𝒞 Peel U s).comp (LinearMap.mulLeft K xi))
      (((arD K 𝒞 Peel U s).comp (LinearMap.mulLeft K xi)).comp (arD K 𝒞 Peel U s))
      (fun S hS => key S hS) hpm

end Abstract

end BCXor

end Redundancy
