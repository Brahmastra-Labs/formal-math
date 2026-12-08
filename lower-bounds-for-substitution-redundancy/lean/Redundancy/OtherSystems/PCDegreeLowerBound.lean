import Redundancy.Deletion.DRATRepairTseitin

/-!
# The Alekhnovich–Razborov degree lower bound

Boundary expansion of the clause–variable graph gives a pseudo-reduction, hence a polynomial
calculus degree lower bound, over every field. Serves Proposition 11(b) and
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Polynomial calculus degree from boundary expansion, over every field

Let `F` be a family of faces (a CNF), each on at most `w` variables, such
that every `Γ ⊆ F` of at most `s` faces has `|Γ| ≤ k |∂Γ|`, where the boundary `∂Γ` is the set
of variables read by exactly one face of `Γ`. Then `F` has no polynomial calculus refutation of
degree `D` over any field as soon as `w ≤ D` and `2 k D (1 + w k) ≤ s`
(`Params.not_cornerRefutes`, `Params.not_pcRefutes`, and in the `Refutes` form of
`Params.not_refutes`). This is the theorem of Alekhnovich and Razborov ("Lower bounds for
polynomial calculus: non-binomial case", 2001/2003); it does not need `2 ≠ 0`, unlike the
Tseitin lower bounds .

The proof is the pseudo-reduction, on functions:

* : `Sup S` is the union of all `Γ` of at most `s` faces with `∂Γ ⊆ S`; for small `S` it
  is itself such a set (`Params.supd_Sup`) and absorbs every small set with boundary in
  `S ∪ vars (Sup S)` (`Params.subset_Sup_of`).

No order compatible with degree is needed: only that removing a variable from a monomial does
not move it later, which the colexicographic order has.

**Not claimed.** The constants are not optimised (`s ≥ 2 k D (1 + w k)`), and the expansion is
boundary expansion, not the weaker immunity conditions of Alekhnovich–Razborov or
Mikša–Nordström. -/

namespace Redundancy

namespace ARLowerBound

open MvPolynomial Finset Functional PolyCalc DRATNonlin

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Monomials on the cube -/

/-- **The monomial `∏_{i ∈ S} xᵢ`** as a function on the cube. -/
def mono (K : Type*) [Field K] (S : Finset (Fin n)) : Vertex n → K :=
  fun v => if ∀ i ∈ S, v i = true then 1 else 0

theorem mono_indicator (S T : Finset (Fin n)) :
    mono K T (fun i => decide (i ∈ S)) = if T ⊆ S then 1 else 0 := by
  unfold mono
  simp [Finset.subset_iff]

theorem mono_empty : mono K (∅ : Finset (Fin n)) = fun _ => 1 := by
  funext v
  simp [mono]

theorem mono_insert (i : Fin n) (S : Finset (Fin n)) :
    (fun v => cubePoint K v i * mono K S v) = mono K (insert i S) := by
  funext v
  unfold mono cubePoint
  by_cases hi : v i = true
  · simp [hi]
  · simp [hi]

theorem linearIndependent_mono :
    LinearIndependent K (mono K : Finset (Fin n) → Vertex n → K) := by
  classical
  rw [linearIndependent_iff']
  intro U g hg
  have key : ∀ S : Finset (Fin n), S ∈ U → g S = 0 := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      have h := congrFun hg (fun i => decide (i ∈ S))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mono_indicator,
        Pi.zero_apply] at h
      rw [Finset.sum_eq_single S] at h
      · simpa using h
      · intro T hT hne
        by_cases hTS : T ⊆ S
        · rw [ih T (hTS.ssubset_of_ne hne) hT]; simp
        · simp [hTS]
      · intro h'; exact absurd hS h'
  exact key

/-- The monomials are a basis of the functions on the cube. -/
noncomputable def monoBasis (n : ℕ) (K : Type*) [Field K] :
    Module.Basis (Finset (Fin n)) K (Vertex n → K) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_mono (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin])

theorem monoBasis_apply (S : Finset (Fin n)) : monoBasis n K S = mono K S := by
  unfold monoBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The span of the monomials with a property. -/
def monoSpan (K : Type*) [Field K] (p : Finset (Fin n) → Prop) : Submodule K (Vertex n → K) :=
  Submodule.span K (mono K '' {T | p T})

theorem mono_mem_monoSpan {p : Finset (Fin n) → Prop} {T : Finset (Fin n)} (h : p T) :
    mono K T ∈ monoSpan K p := Submodule.subset_span ⟨T, h, rfl⟩

theorem monoSpan_mono {p q : Finset (Fin n) → Prop} (h : ∀ T, p T → q T) :
    monoSpan K p ≤ monoSpan K q :=
  Submodule.span_mono (Set.image_mono fun T hT => h T hT)

theorem monoSpan_true : monoSpan K (fun _ : Finset (Fin n) => True) = ⊤ := by
  have h := (monoBasis n K).span_eq
  have e : mono K '' {T : Finset (Fin n) | True} = Set.range (monoBasis n K) := by
    ext f
    simp [monoBasis_apply]
  unfold monoSpan
  rw [e, h]

/-- A linear map sending the monomials with `p` into `monoSpan q` sends `monoSpan p` there. -/
theorem map_mem_monoSpan (L : (Vertex n → K) →ₗ[K] (Vertex n → K))
    {p q : Finset (Fin n) → Prop} (h : ∀ T, p T → L (mono K T) ∈ monoSpan K q)
    {f : Vertex n → K} (hf : f ∈ monoSpan K p) : L f ∈ monoSpan K q := by
  have : monoSpan K p ≤ (monoSpan K q).comap L :=
    Submodule.span_le.2 (by rintro _ ⟨T, hT, rfl⟩; exact h T hT)
  exact this hf

/-- Two linear maps that agree on the monomials with `p` agree on `monoSpan p`. -/
theorem eq_on_monoSpan {M : Type*} [AddCommGroup M] [Module K M]
    (L L' : (Vertex n → K) →ₗ[K] M)
    {p : Finset (Fin n) → Prop} (h : ∀ T, p T → L (mono K T) = L' (mono K T))
    {f : Vertex n → K} (hf : f ∈ monoSpan K p) : L f = L' f := by
  refine LinearMap.eqOn_span (s := mono K '' {T | p T}) ?_ hf
  rintro _ ⟨T, hT, rfl⟩
  exact h T hT

/-- The function left by a polynomial of degree `≤ d` is a combination of monomials of size
`≤ d`. -/
theorem cornerFn_mem_monoSpan {d : ℕ} {p : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ d) :
    cornerFn p ∈ monoSpan K (fun T => T.card ≤ d) := by
  have e : cornerFn p = ∑ m ∈ p.support, coeff m p • mono K m.support := by
    funext v
    unfold cornerFn
    rw [MvPolynomial.eval_eq, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    congr 1
    unfold mono
    by_cases h : ∀ i ∈ m.support, v i = true
    · rw [if_pos h]
      exact Finset.prod_eq_one fun i hi => by simp [cubePoint, h i hi]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, hvi⟩ := h
      refine Finset.prod_eq_zero hi ?_
      have : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      simp [cubePoint, hvi, this]
  rw [e]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (mono_mem_monoSpan ?_)
  have h1 := le_totalDegree hm
  have h2 : m.support.card ≤ m.sum fun _ e => e := by
    rw [Finsupp.sum, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  omega

/-! ### Restrictions -/

/-- Set the variables outside `W` to `false`. -/
def zeroOut (W : Finset (Fin n)) (v : Vertex n) : Vertex n := fun i => if i ∈ W then v i else false

/-- Precomposition, as a linear map. -/
def pre (K : Type*) [Field K] (φ : Vertex n → Vertex n) :
    (Vertex n → K) →ₗ[K] (Vertex n → K) := LinearMap.funLeft K K φ

theorem pre_apply (φ : Vertex n → Vertex n) (f : Vertex n → K) (v : Vertex n) :
    pre K φ f v = f (φ v) := rfl

theorem pre_zeroOut_mono (W T : Finset (Fin n)) :
    pre K (zeroOut W) (mono K T) = if T ⊆ W then mono K T else 0 := by
  funext v
  rw [pre_apply]
  by_cases h : T ⊆ W
  · rw [if_pos h]
    unfold mono zeroOut
    have : (∀ i ∈ T, (if i ∈ W then v i else false) = true) ↔ ∀ i ∈ T, v i = true :=
      forall₂_congr fun i hi => by rw [if_pos (h hi)]
    rw [if_congr this rfl rfl]
  · rw [if_neg h]
    obtain ⟨i, hi, hiW⟩ := Finset.not_subset.mp h
    unfold mono zeroOut
    rw [if_neg, Pi.zero_apply]
    intro hall
    have := hall i hi
    rw [if_neg hiW] at this
    exact Bool.false_ne_true this

theorem pre_update_mono (x : Fin n) (b : Bool) (T : Finset (Fin n)) :
    ∃ c : K, pre K (fun v => Function.update v x b) (mono K T) = c • mono K (T.erase x) := by
  by_cases hx : x ∈ T
  · cases b
    · refine ⟨0, ?_⟩
      funext v
      rw [pre_apply, zero_smul, Pi.zero_apply]
      unfold mono
      rw [if_neg]
      intro hall
      have := hall x hx
      rw [Function.update_self] at this
      exact Bool.false_ne_true this
    · refine ⟨1, ?_⟩
      funext v
      rw [pre_apply, one_smul]
      unfold mono
      refine if_congr ?_ rfl rfl
      constructor
      · intro h i hi
        have := h i (Finset.mem_of_mem_erase hi)
        rwa [Function.update_of_ne (Finset.ne_of_mem_erase hi)] at this
      · intro h i hi
        by_cases hix : i = x
        · subst hix; rw [Function.update_self]
        · rw [Function.update_of_ne hix]
          exact h i (Finset.mem_erase.mpr ⟨hix, hi⟩)
  · refine ⟨1, ?_⟩
    funext v
    rw [pre_apply, one_smul, Finset.erase_eq_of_notMem hx]
    unfold mono
    refine if_congr (forall₂_congr fun i hi => ?_) rfl rfl
    rw [Function.update_of_ne (fun h : i = x => hx (h ▸ hi))]

/-- A function that does not read the variables outside `W` is a combination of the monomials
inside `W`. -/
theorem mem_monoSpan_of_zeroOut {W : Finset (Fin n)} {f : Vertex n → K}
    (hf : ∀ v, f (zeroOut W v) = f v) : f ∈ monoSpan K (fun T => T ⊆ W) := by
  have h1 : f ∈ monoSpan K (fun _ : Finset (Fin n) => True) := by
    rw [monoSpan_true]; exact Submodule.mem_top
  have h2 := map_mem_monoSpan (pre K (zeroOut W)) (q := fun T => T ⊆ W) (fun T _ => by
    rw [pre_zeroOut_mono]
    split_ifs with h
    · exact mono_mem_monoSpan h
    · exact Submodule.zero_mem _) h1
  have e : pre K (zeroOut W) f = f := by
    funext v
    rw [pre_apply, hf]
  rwa [e] at h2

theorem pre_zeroOut_eq_self {W : Finset (Fin n)} {f : Vertex n → K}
    (hf : f ∈ monoSpan K (fun T => T ⊆ W)) : pre K (zeroOut W) f = f := by
  refine eq_on_monoSpan (pre K (zeroOut W)) LinearMap.id (fun T hT => ?_) hf
  rw [pre_zeroOut_mono, if_pos hT, LinearMap.id_apply]

/-! ### Reduction modulo a subspace -/

open Finset.Colex in
/-- The monomials before `S` in the colexicographic order. -/
def below (K : Type*) [Field K] (S : Finset (Fin n)) : Submodule K (Vertex n → K) :=
  monoSpan K (fun T => toColex T < toColex S)

/-- **`x_S` is reducible modulo `I`**: it is in `I` plus the span of the earlier monomials. -/
def Red (I : Submodule K (Vertex n → K)) (S : Finset (Fin n)) : Prop :=
  mono K S ∈ I ⊔ below K S

theorem Red.mono {I J : Submodule K (Vertex n → K)} (h : I ≤ J) {S : Finset (Fin n)}
    (hS : Red I S) : Red J S := sup_le_sup_right h _ hS

/-- The span of the irreducible monomials. -/
def irrSpan (I : Submodule K (Vertex n → K)) : Submodule K (Vertex n → K) :=
  monoSpan K (fun S => ¬ Red I S)

theorem mono_mem_sup_irrSpan (I : Submodule K (Vertex n → K)) (S : Finset (Fin n)) :
    mono K S ∈ I ⊔ irrSpan I := by
  suffices h : ∀ c : Colex (Finset (Fin n)), mono K (ofColex c) ∈ I ⊔ irrSpan I from
    h (toColex S)
  have : Finite (Colex (Finset (Fin n))) := Finite.of_equiv _ toColex
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    by_cases hr : Red I (ofColex c)
    · have hb : below K (ofColex c) ≤ I ⊔ irrSpan I := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨T, hT, rfl⟩
        exact ih (toColex T) hT
      exact (sup_le le_sup_left hb) hr
    · exact (le_sup_right : irrSpan I ≤ I ⊔ irrSpan I) (mono_mem_monoSpan hr)

theorem sup_irrSpan (I : Submodule K (Vertex n → K)) : I ⊔ irrSpan I = ⊤ := by
  rw [eq_top_iff, ← monoSpan_true]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, -, rfl⟩
  exact mono_mem_sup_irrSpan I T

theorem inf_irrSpan (I : Submodule K (Vertex n → K)) : I ⊓ irrSpan I = ⊥ := by
  classical
  have key : ∀ A : Finset (Finset (Fin n)), (∀ S ∈ A, ¬ Red I S) →
      ∀ g ∈ I, g ∈ Submodule.span K (mono K '' (A : Set (Finset (Fin n)))) → g = 0 := by
    intro A
    induction A using Finset.induction_on_max_value (fun S : Finset (Fin n) => toColex S) with
    | empty =>
      intro _ g _ hg
      simpa using hg
    | insert a s ha hmax ih =>
      intro hirr g hgI hg
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_span_insert] at hg
      obtain ⟨c, z, hz, rfl⟩ := hg
      have hzb : z ∈ below K a := by
        refine Submodule.span_mono ?_ hz
        rintro _ ⟨T, hT, rfl⟩
        refine ⟨T, ?_, rfl⟩
        have hTa : T ≠ a := fun h => ha (h ▸ hT)
        exact lt_of_le_of_ne (hmax T hT) fun h => hTa (toColex_inj.mp h)
      by_cases hc : c = 0
      · subst hc
        rw [zero_smul, zero_add] at hgI ⊢
        exact ih (fun S hS => hirr S (Finset.mem_insert_of_mem hS)) z hgI hz
      · exfalso
        apply hirr a (Finset.mem_insert_self a s)
        have e : mono K a = c⁻¹ • (c • mono K a + z) + (-(c⁻¹ • z)) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
          abel
        unfold Red
        rw [e]
        exact Submodule.add_mem_sup (I.smul_mem _ hgI)
          ((below K a).neg_mem ((below K a).smul_mem _ hzb))
  rw [eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  refine key (Finset.univ.filter fun S => ¬ Red I S) (fun S hS => (Finset.mem_filter.mp hS).2)
    g hg.1 ?_
  have : (mono K '' ((Finset.univ.filter fun S => ¬ Red I S : Finset (Finset (Fin n))) :
      Set (Finset (Fin n)))) = mono K '' {S | ¬ Red I S} := by
    congr 1
    ext S
    simp
  rw [this]
  exact hg.2

theorem isCompl_irrSpan (I : Submodule K (Vertex n → K)) : IsCompl (irrSpan I) I :=
  ⟨disjoint_iff.mpr (by rw [inf_comm]; exact inf_irrSpan I),
    codisjoint_iff.mpr (by rw [sup_comm]; exact sup_irrSpan I)⟩

/-- **The normal form modulo `I`**: the projection onto the irreducible monomials along `I`. -/
noncomputable def red (I : Submodule K (Vertex n → K)) :
    (Vertex n → K) →ₗ[K] (Vertex n → K) :=
  (irrSpan I).projection I (isCompl_irrSpan I)

theorem red_mem (I : Submodule K (Vertex n → K)) (f : Vertex n → K) : red I f ∈ irrSpan I :=
  Submodule.projection_apply_mem _ f

theorem sub_red_mem (I : Submodule K (Vertex n → K)) (f : Vertex n → K) : f - red I f ∈ I :=
  Submodule.sub_projection_mem _ f

theorem red_eq_zero {I : Submodule K (Vertex n → K)} {f : Vertex n → K} (hf : f ∈ I) :
    red I f = 0 :=
  Submodule.projection_apply_of_mem_right _ hf

theorem red_unique {I : Submodule K (Vertex n → K)} {f g : Vertex n → K} (hg : g ∈ irrSpan I)
    (hfg : f - g ∈ I) : red I f = g := by
  have h1 : red I (f - g) = 0 := red_eq_zero hfg
  have h2 : red I g = g := Submodule.projection_apply_of_mem_left _ hg
  rw [map_sub, h2, sub_eq_zero] at h1
  exact h1

theorem red_congr {I : Submodule K (Vertex n → K)} {f g : Vertex n → K} (hfg : f - g ∈ I) :
    red I f = red I g := by
  have h1 : red I (f - g) = 0 := red_eq_zero hfg
  rwa [map_sub, sub_eq_zero] at h1

/-! ### The ideal of a set of clauses -/

/-- **The ideal of `Γ`**: the functions that vanish wherever no face of `Γ` covers. -/
def ideal (K : Type*) [Field K] (Γ : Finset (Pattern n)) : Submodule K (Vertex n → K) where
  carrier := {f | ∀ v, (∀ Q ∈ Γ, ¬ Q.Covers v) → f v = 0}
  add_mem' := fun hf hg v hv => by rw [Pi.add_apply, hf v hv, hg v hv, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf v hv => by rw [Pi.smul_apply, hf v hv, smul_zero]

theorem ideal_mono {Γ Δ : Finset (Pattern n)} (h : Γ ⊆ Δ) : ideal K Γ ≤ ideal K Δ :=
  fun _ hf v hv => hf v fun Q hQ => hv Q (h hQ)

theorem mul_mem_ideal {Γ : Finset (Pattern n)} (g : Vertex n → K) {f : Vertex n → K}
    (hf : f ∈ ideal K Γ) : g * f ∈ ideal K Γ := fun v hv => by
  rw [Pi.mul_apply, hf v hv, mul_zero]

theorem lits_mem_ideal {Γ : Finset (Pattern n)} {Q : Pattern n} (hQ : Q ∈ Γ) :
    lits K Q.fixed ∈ ideal K Γ := fun _ hv => lits_of_neg (hv Q hQ)

theorem ideal_empty : ideal K (∅ : Finset (Pattern n)) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext v
  exact hf v fun Q hQ => absurd hQ (Finset.notMem_empty Q)

/-- The variables read by `Γ`. -/
def vars (Γ : Finset (Pattern n)) : Finset (Fin n) := Γ.biUnion Pattern.support

theorem vars_mono {Γ Δ : Finset (Pattern n)} (h : Γ ⊆ Δ) : vars Γ ⊆ vars Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem covers_zeroOut {Q : Pattern n} {W : Finset (Fin n)} (h : Q.support ⊆ W)
    (v : Vertex n) : Q.Covers (zeroOut W v) ↔ Q.Covers v := by
  unfold Pattern.Covers zeroOut
  refine forall₂_congr fun ib hib => ?_
  have : ib.1 ∈ W := h ((Q.mem_support_iff ib.1).mpr ⟨ib.2, hib⟩)
  rw [if_pos this]

theorem pre_zeroOut_mem_ideal {Γ : Finset (Pattern n)} {W : Finset (Fin n)} (hW : vars Γ ⊆ W)
    {f : Vertex n → K} (hf : f ∈ ideal K Γ) : pre K (zeroOut W) f ∈ ideal K Γ := by
  intro v hv
  rw [pre_apply]
  refine hf _ fun Q hQ hc => hv Q hQ ?_
  exact (covers_zeroOut ((Finset.subset_biUnion_of_mem Pattern.support hQ).trans hW) v).mp hc

/-- **The normal form of a function on `W ⊇ vars Γ` stays on `W`.** -/
theorem red_mem_of_vars {Γ : Finset (Pattern n)} {W : Finset (Fin n)} (hW : vars Γ ⊆ W)
    {f : Vertex n → K} (hf : f ∈ monoSpan K (fun T => T ⊆ W)) :
    red (ideal K Γ) f ∈ monoSpan K (fun T => ¬ Red (ideal K Γ) T ∧ T ⊆ W) := by
  set g := red (ideal K Γ) f with hg
  have h1 : pre K (zeroOut W) g ∈ monoSpan K (fun T => ¬ Red (ideal K Γ) T ∧ T ⊆ W) := by
    refine map_mem_monoSpan (pre K (zeroOut W)) (p := fun T => ¬ Red (ideal K Γ) T)
      (fun T hT => ?_) (red_mem _ f)
    rw [pre_zeroOut_mono]
    split_ifs with h
    · exact mono_mem_monoSpan ⟨hT, h⟩
    · exact Submodule.zero_mem _
  have h2 : f - pre K (zeroOut W) g ∈ ideal K Γ := by
    have := pre_zeroOut_mem_ideal hW (sub_red_mem (ideal K Γ) f)
    rwa [map_sub, pre_zeroOut_eq_self hf] at this
  have h3 : red (ideal K Γ) f = pre K (zeroOut W) g :=
    red_unique (monoSpan_mono (fun T hT => hT.1) h1) h2
  rw [hg, h3]
  exact h1

/-- **Peeling a clause.** If `a ∈ Γ` reads a variable `x` that no other clause of `Γ` reads and
`x ∉ S`, a reduction of `x_S` modulo `Γ` restricts to one modulo `Γ ∖ {a}`. -/
theorem red_peel [DecidableEq (Pattern n)] {Γ : Finset (Pattern n)} {a : Pattern n} {x : Fin n}
    (hxa : x ∈ a.support) (hx : ∀ Q ∈ Γ, x ∈ Q.support → Q = a) {S : Finset (Fin n)}
    (hxS : x ∉ S) (h : Red (ideal K Γ) S) : Red (ideal K (Γ.erase a)) S := by
  obtain ⟨b, hb⟩ := (a.mem_support_iff x).mp hxa
  obtain ⟨g, hg, z, hz, hgz⟩ := Submodule.mem_sup.mp h
  set σ := pre K (fun v : Vertex n => Function.update v x (!b)) with hσ
  have h1 : σ (mono K S) = mono K S := by
    funext v
    rw [hσ, pre_apply]
    unfold mono
    refine if_congr (forall₂_congr fun i hi => ?_) rfl rfl
    rw [Function.update_of_ne (fun h : i = x => hxS (h ▸ hi))]
  have h2 : σ g ∈ ideal K (Γ.erase a) := by
    intro v hv
    rw [hσ, pre_apply]
    refine hg _ fun Q hQ hc => ?_
    by_cases hQa : Q = a
    · subst hQa
      have := hc (x, b) hb
      rw [Function.update_self] at this
      cases b <;> simp at this
    · refine hv Q (Finset.mem_erase.mpr ⟨hQa, hQ⟩) fun ib hib => ?_
      have hne : ib.1 ≠ x := fun h =>
        hQa (hx Q hQ ((Q.mem_support_iff x).mpr ⟨ib.2, by rw [← h]; exact hib⟩))
      have := hc ib hib
      rwa [Function.update_of_ne hne] at this
  have h3 : σ z ∈ below K S := by
    refine map_mem_monoSpan σ (fun T hT => ?_) hz
    obtain ⟨c, hc⟩ := pre_update_mono (K := K) x (!b) T
    rw [hσ, hc]
    exact Submodule.smul_mem _ _ (mono_mem_monoSpan
      (lt_of_le_of_lt (Finset.Colex.toColex_le_toColex_of_subset (Finset.erase_subset x T)) hT))
  unfold Red
  rw [← h1, ← hgz, map_add]
  exact Submodule.add_mem_sup h2 h3

/-- **The boundary** of `Γ`: the variables read by exactly one clause of `Γ`. -/
noncomputable def bdry (Γ : Finset (Pattern n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ∃ a ∈ Γ, x ∈ a.support ∧ ∀ Q ∈ Γ, x ∈ Q.support → Q = a

theorem mem_bdry {Γ : Finset (Pattern n)} {x : Fin n} :
    x ∈ bdry Γ ↔ ∃ a ∈ Γ, x ∈ a.support ∧ ∀ Q ∈ Γ, x ∈ Q.support → Q = a := by
  unfold bdry
  simp

theorem bdry_empty : bdry (∅ : Finset (Pattern n)) = ∅ := by
  ext x
  simp [mem_bdry]

theorem mem_bdry_union [DecidableEq (Pattern n)] {A B : Finset (Pattern n)} {x : Fin n}
    (h : x ∈ bdry (A ∪ B)) : x ∈ bdry B ∨ (x ∈ bdry A ∧ x ∉ vars B) := by
  obtain ⟨a, ha, hxa, huniq⟩ := mem_bdry.mp h
  by_cases haB : a ∈ B
  · exact Or.inl (mem_bdry.mpr ⟨a, haB, hxa, fun Q hQ => huniq Q (Finset.mem_union_right _ hQ)⟩)
  · have haA : a ∈ A := (Finset.mem_union.mp ha).resolve_right haB
    refine Or.inr ⟨mem_bdry.mpr ⟨a, haA, hxa, fun Q hQ => huniq Q (Finset.mem_union_left _ hQ)⟩,
      fun hxB => ?_⟩
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hxB
    exact haB (huniq Q (Finset.mem_union_right _ hQ) hxQ ▸ hQ)

theorem bdry_union_subset [DecidableEq (Pattern n)] {A B : Finset (Pattern n)}
    {S : Finset (Fin n)} (hA : bdry A ⊆ S) (hB : bdry B ⊆ S) : bdry (A ∪ B) ⊆ S := by
  intro x hx
  rcases mem_bdry_union hx with h | h
  · exact hB h
  · exact hA h.1

/-- **Peeling to a supported set**: a reduction of `x_S` modulo `Γ` restricts to one modulo
some `Γ' ⊆ Γ` whose boundary is inside `S`. -/
theorem red_peel_all [DecidableEq (Pattern n)] (Γ : Finset (Pattern n)) {S : Finset (Fin n)}
    (h : Red (ideal K Γ) S) : ∃ Γ' ⊆ Γ, bdry Γ' ⊆ S ∧ Red (ideal K Γ') S := by
  induction Γ using Finset.strongInduction with
  | H Γ ih =>
    by_cases hb : bdry Γ ⊆ S
    · exact ⟨Γ, Finset.Subset.refl _, hb, h⟩
    · obtain ⟨x, hx, hxS⟩ := Finset.not_subset.mp hb
      obtain ⟨a, ha, hxa, huniq⟩ := mem_bdry.mp hx
      obtain ⟨Γ', hΓ', hb', hr⟩ := ih (Γ.erase a) (Finset.erase_ssubset ha)
        (red_peel hxa huniq hxS h)
      exact ⟨Γ', hΓ'.trans (Finset.erase_subset _ _), hb', hr⟩

/-! ### Supports -/

section Support

open Classical

variable {F : Finset (Pattern n)} {s k m w D : ℕ}

/-- `Γ` is **supported** on `S`: at most `s` clauses of `F` whose boundary is inside `S`. -/
def Supd (F : Finset (Pattern n)) (s : ℕ) (S : Finset (Fin n)) (Γ : Finset (Pattern n)) : Prop :=
  Γ ⊆ F ∧ Γ.card ≤ s ∧ bdry Γ ⊆ S

/-- **The support of `S`** (Alekhnovich–Razborov): the union of the sets supported on `S`. -/
noncomputable def Sup (F : Finset (Pattern n)) (s : ℕ) (S : Finset (Fin n)) :
    Finset (Pattern n) :=
  (F.powerset.filter fun Γ => Γ.card ≤ s ∧ bdry Γ ⊆ S).biUnion id

theorem Supd.subset_Sup {S : Finset (Fin n)} {Γ : Finset (Pattern n)} (h : Supd F s S Γ) :
    Γ ⊆ Sup F s S :=
  Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h.2⟩)

theorem Sup_mono {S S' : Finset (Fin n)} (h : S ⊆ S') : Sup F s S ⊆ Sup F s S' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ fun Γ hΓ => by
    rw [Finset.mem_filter] at hΓ ⊢
    exact ⟨hΓ.1, hΓ.2.1, hΓ.2.2.trans h⟩

theorem card_vars_le {Γ : Finset (Pattern n)} (hw : ∀ Q ∈ Γ, Q.support.card ≤ w) :
    (vars Γ).card ≤ w * Γ.card := by
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul Γ Pattern.support w hw

/-- **The hypotheses of the degree lower bound.** Boundary expansion `|Γ| ≤ k |∂Γ|` up to `s`
clauses,
clauses on at most `w` variables, and `2 k m ≤ s` with `m = D (1 + w k)`. -/
structure Params (F : Finset (Pattern n)) (s k m w D : ℕ) : Prop where
  exp : ∀ Γ ⊆ F, Γ.card ≤ s → Γ.card ≤ k * (bdry Γ).card
  hs : 2 * (k * m) ≤ s
  hs1 : 1 ≤ s
  hw : ∀ Q ∈ F, Q.support.card ≤ w
  hm : D + w * (k * D) ≤ m

namespace Params

theorem supd_card (h : Params F s k m w D) {S : Finset (Fin n)} {Γ : Finset (Pattern n)}
    (hΓ : Supd F s S Γ) : Γ.card ≤ k * S.card :=
  (h.exp Γ hΓ.1 hΓ.2.1).trans (Nat.mul_le_mul_left k (Finset.card_le_card hΓ.2.2))

theorem supd_union (h : Params F s k m w D) {S : Finset (Fin n)} (hS : S.card ≤ m)
    {A B : Finset (Pattern n)} (hA : Supd F s S A) (hB : Supd F s S B) :
    Supd F s S (A ∪ B) := by
  refine ⟨Finset.union_subset hA.1 hB.1, ?_, bdry_union_subset hA.2.2 hB.2.2⟩
  have h1 := h.supd_card hA
  have h2 := h.supd_card hB
  have h3 : k * S.card ≤ k * m := Nat.mul_le_mul_left k hS
  have h4 := Finset.card_union_le A B
  have h5 := h.hs
  omega

/-- **The support of a small set is supported.** -/
theorem supd_Sup (h : Params F s k m w D) {S : Finset (Fin n)} (hS : S.card ≤ m) :
    Supd F s S (Sup F s S) := by
  have key : ∀ 𝒜 : Finset (Finset (Pattern n)), (∀ Γ ∈ 𝒜, Supd F s S Γ) →
      Supd F s S (𝒜.biUnion id) := by
    intro 𝒜
    induction 𝒜 using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.biUnion_empty]
      exact ⟨Finset.empty_subset _, by simp, by rw [bdry_empty]; exact Finset.empty_subset _⟩
    | insert a 𝒜 ha ih =>
      intro hall
      rw [Finset.biUnion_insert]
      exact h.supd_union hS (hall a (Finset.mem_insert_self a 𝒜))
        (ih fun Γ hΓ => hall Γ (Finset.mem_insert_of_mem hΓ))
  exact key _ fun Γ hΓ =>
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1, (Finset.mem_filter.mp hΓ).2⟩

/-- A small set of clauses whose boundary is inside `S ∪ vars (Sup S)` is inside `Sup S`. -/
theorem subset_Sup_of (h : Params F s k m w D) {S S' : Finset (Fin n)} (hS : S.card ≤ m)
    (hS' : S' ⊆ S ∪ vars (Sup F s S)) {Γ' : Finset (Pattern n)} (hΓ' : Γ' ⊆ F)
    (hb : bdry Γ' ⊆ S') (hc : Γ'.card ≤ k * m) : Γ' ⊆ Sup F s S := by
  have hSup := h.supd_Sup hS
  have hU : Supd F s S (Γ' ∪ Sup F s S) := by
    refine ⟨Finset.union_subset hΓ' hSup.1, ?_, fun x hx => ?_⟩
    · have h1 := h.supd_card hSup
      have h3 : k * S.card ≤ k * m := Nat.mul_le_mul_left k hS
      have h4 := Finset.card_union_le Γ' (Sup F s S)
      have h5 := h.hs
      omega
    · rcases mem_bdry_union hx with h1 | ⟨h1, h2⟩
      · exact hSup.2.2 h1
      · exact (Finset.mem_union.mp (hS' (hb h1))).resolve_right h2
  exact Finset.subset_union_left.trans hU.subset_Sup

end Params

/-! ### The pseudo-reduction -/

/-- **The Alekhnovich–Razborov operator**: `x_S` goes to its normal form modulo the clauses of
its support. -/
noncomputable def arR (K : Type*) [Field K] (F : Finset (Pattern n)) (s : ℕ) :
    (Vertex n → K) →ₗ[K] (Vertex n → K) :=
  (monoBasis n K).constr K fun S => red (ideal K (Sup F s S)) (mono K S)

theorem arR_mono (S : Finset (Fin n)) :
    arR K F s (mono K S) = red (ideal K (Sup F s S)) (mono K S) := by
  have := (monoBasis n K).constr_basis K
    (fun S => red (ideal K (Sup F s S)) (mono K S)) S
  rwa [monoBasis_apply] at this

/-- **On the functions of `B ∪ vars (Sup B)` the operator is the normal form modulo `Sup B`.** -/
theorem Params.arR_eq_red (h : Params F s k m w D) {B : Finset (Fin n)} (hB : B.card ≤ D)
    {f : Vertex n → K} (hf : f ∈ monoSpan K (fun T => T ⊆ B ∪ vars (Sup F s B))) :
    arR K F s f = red (ideal K (Sup F s B)) f := by
  refine eq_on_monoSpan _ _ (fun T hT => ?_) hf
  have hDm : D ≤ m := le_trans (Nat.le_add_right _ _) h.hm
  have hBm : B.card ≤ m := hB.trans hDm
  have hΔ := h.supd_Sup hBm
  have hΔc : (Sup F s B).card ≤ k * D := (h.supd_card hΔ).trans (Nat.mul_le_mul_left k hB)
  have hvars : (vars (Sup F s B)).card ≤ w * (k * D) :=
    (card_vars_le fun Q hQ => h.hw Q (hΔ.1 hQ)).trans (Nat.mul_le_mul_left w hΔc)
  have hTm : T.card ≤ m := by
    have h1 := Finset.card_le_card hT
    have h2 := Finset.card_union_le B (vars (Sup F s B))
    have h3 := h.hm
    omega
  have hkDm : k * D ≤ k * m := Nat.mul_le_mul_left k hDm
  have hST := h.supd_Sup hTm
  have hsub : Sup F s T ⊆ Sup F s B :=
    h.subset_Sup_of hBm hT hST.1 hST.2.2
      ((h.supd_card hST).trans (Nat.mul_le_mul_left k hTm))
  rw [arR_mono]
  symm
  refine red_unique ?_ (ideal_mono hsub (sub_red_mem _ _))
  have hg := red_mem_of_vars (K := K) (Γ := Sup F s T) (W := T ∪ vars (Sup F s T))
    Finset.subset_union_right (mono_mem_monoSpan Finset.subset_union_left)
  refine monoSpan_mono (fun U hU hred => hU.1 ?_) hg
  obtain ⟨Δ', hΔ', hb', hr⟩ := red_peel_all _ hred
  have hsub' : Δ' ⊆ Sup F s T :=
    h.subset_Sup_of hTm hU.2 (hΔ'.trans hΔ.1) hb'
      ((Finset.card_le_card hΔ').trans (hΔc.trans hkDm))
  exact hr.mono (ideal_mono hsub')

/-- **The Alekhnovich–Razborov degree lower bound.** A family of faces on at most `w ≤ D` variables
with boundary expansion `|Γ| ≤ k |∂Γ|` up to `s ≥ 2 k D (1 + w k)` faces has no polynomial
calculus refutation of degree `D`, over any field. -/
theorem Params.not_cornerRefutes (h : Params F s k m w D) (hwD : w ≤ D) :
    ¬ CornerRefutes (fun Q : F => litsPoly K Q.1.fixed) D := by
  refine not_cornerRefutes_of_razborov (arR K F s) ?_ ?_ ?_
  · rw [← mono_empty, arR_mono]
    have hS := h.supd_Sup (S := ∅) (by simp)
    have h0 : Sup F s ∅ = ∅ := by
      have := h.supd_card hS
      rw [Finset.card_empty, mul_zero] at this
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp this)
    rw [h0, ideal_empty]
    have hsub := sub_red_mem (⊥ : Submodule K (Vertex n → K)) (mono K ∅)
    rw [Submodule.mem_bot, sub_eq_zero] at hsub
    rw [← hsub, mono_empty]
    intro h1
    have := congrFun h1 (fun _ => false)
    simp at this
  · rintro ⟨Q, hQ⟩ -
    rw [cornerFn_litsPoly]
    have hQc : Q.support.card ≤ D := (h.hw Q hQ).trans hwD
    have hmem : lits K Q.fixed ∈ monoSpan K (fun T => T ⊆ Q.support) :=
      mem_monoSpan_of_zeroOut fun v => by
        unfold lits
        exact if_congr (covers_zeroOut (Finset.Subset.refl _) v) rfl rfl
    rw [h.arR_eq_red hQc
      (monoSpan_mono (fun T hT => hT.trans Finset.subset_union_left) hmem)]
    have hsupd : Supd F s Q.support {Q} := by
      refine ⟨Finset.singleton_subset_iff.mpr hQ, by simpa using h.hs1, fun x hx => ?_⟩
      obtain ⟨a, ha, hxa, -⟩ := mem_bdry.mp hx
      rwa [Finset.mem_singleton.mp ha] at hxa
    exact red_eq_zero (lits_mem_ideal (hsupd.subset_Sup (Finset.mem_singleton_self Q)))
  · intro i p hp
    have hpm := cornerFn_mem_monoSpan (K := K) (d := D - 1) (p := p) (by omega)
    set xi : Vertex n → K := fun v => cubePoint K v i with hxi
    have key : ∀ S : Finset (Fin n), S.card ≤ D - 1 →
        arR K F s (xi * mono K S) = arR K F s (xi * arR K F s (mono K S)) := by
      intro S hS
      have e1 : ∀ T : Finset (Fin n), xi * mono K T = mono K (insert i T) :=
        fun T => mono_insert i T
      have hBc : (insert i S).card ≤ D := by
        have := Finset.card_insert_le i S
        omega
      have hmono : Sup F s S ⊆ Sup F s (insert i S) := Sup_mono (Finset.subset_insert i S)
      have hg : arR K F s (mono K S) ∈ monoSpan K (fun T => T ⊆ S ∪ vars (Sup F s S)) := by
        rw [arR_mono]
        exact monoSpan_mono (fun T hT => hT.2) (red_mem_of_vars (K := K) (Γ := Sup F s S)
          (W := S ∪ vars (Sup F s S)) Finset.subset_union_right
          (mono_mem_monoSpan Finset.subset_union_left))
      have hxg : xi * arR K F s (mono K S) ∈
          monoSpan K (fun T => T ⊆ insert i S ∪ vars (Sup F s (insert i S))) := by
        refine map_mem_monoSpan (LinearMap.mulLeft K xi) (fun T hT => ?_) hg
        rw [LinearMap.mulLeft_apply, e1]
        exact mono_mem_monoSpan (Finset.insert_subset
          (Finset.mem_union_left _ (Finset.mem_insert_self i S))
          (hT.trans (Finset.union_subset_union (Finset.subset_insert i S) (vars_mono hmono))))
      have hdiff : xi * mono K S - xi * arR K F s (mono K S) ∈
          ideal K (Sup F s (insert i S)) := by
        rw [← mul_sub, arR_mono]
        exact mul_mem_ideal xi (ideal_mono hmono (sub_red_mem _ _))
      rw [h.arR_eq_red hBc hxg, ← red_congr hdiff, e1, arR_mono]
    exact eq_on_monoSpan ((arR K F s).comp (LinearMap.mulLeft K xi))
      (((arR K F s).comp (LinearMap.mulLeft K xi)).comp (arR K F s))
      (fun S hS => key S hS) hpm

/-- **The lower bound in the calculus on functions of ** (`Refutes`). -/
theorem Params.not_refutes (h : Params F s k m w D) (hwD : w ≤ D) : ¬ Refutes K F D := by
  intro href
  refine h.not_cornerRefutes (K := K) hwD ?_
  refine PCF.cornerLine (P := fun Q : F => litsPoly K Q.1.fixed) (fun f hf => ?_) href
  obtain ⟨Q, hQ, rfl⟩ := hf
  refine ⟨⟨Q, hQ⟩, (totalDegree_litsPoly_le _).trans ?_, cornerFn_litsPoly _⟩
  have := Q.card_support_eq_width
  unfold Pattern.width at this
  rw [← this]
  exact (h.hw Q hQ).trans hwD

/-- **Boundary from neighbourhood**: `2 |vars Γ| ≤ |∂Γ| + Σ_Q |supp Q|`. -/
theorem two_mul_card_vars_le (Γ : Finset (Pattern n)) :
    2 * (vars Γ).card ≤ (bdry Γ).card + ∑ Q ∈ Γ, Q.support.card := by
  have hdc : ∑ Q ∈ Γ, Q.support.card =
      ∑ x ∈ vars Γ, (Γ.filter fun Q => x ∈ Q.support).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Γ) (t := vars Γ)
      (r := fun Q x => x ∈ Q.support)
    have e1 : ∀ Q ∈ Γ, (vars Γ).bipartiteAbove (fun Q x => x ∈ Q.support) Q = Q.support := by
      intro Q hQ
      ext x
      rw [Finset.mem_bipartiteAbove]
      exact ⟨And.right, fun hx => ⟨Finset.mem_biUnion.mpr ⟨Q, hQ, hx⟩, hx⟩⟩
    rw [Finset.sum_congr rfl fun Q hQ => by rw [e1 Q hQ]] at h
    exact h
  have hx : ∀ x ∈ vars Γ,
      2 ≤ (Γ.filter fun Q => x ∈ Q.support).card + (if x ∈ bdry Γ then 1 else 0) := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx
    have hpos : 0 < (Γ.filter fun Q => x ∈ Q.support).card :=
      Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hxQ⟩⟩
    by_cases hb : x ∈ bdry Γ
    · rw [if_pos hb]; omega
    · rw [if_neg hb, add_zero]
      by_contra hlt
      have h1 : (Γ.filter fun Q => x ∈ Q.support).card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      refine hb (mem_bdry.mpr ⟨Q, hQ, hxQ, fun Q' hQ' hxQ' => ?_⟩)
      have m1 : Q ∈ Γ.filter fun Q => x ∈ Q.support := Finset.mem_filter.mpr ⟨hQ, hxQ⟩
      have m2 : Q' ∈ Γ.filter fun Q => x ∈ Q.support := Finset.mem_filter.mpr ⟨hQ', hxQ'⟩
      rw [ha, Finset.mem_singleton] at m1 m2
      rw [m1, m2]
  have hsum := Finset.sum_le_sum hx
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← hdc, ← Finset.card_filter] at hsum
  have hle : ((vars Γ).filter fun x => x ∈ bdry Γ).card ≤ (bdry Γ).card :=
    Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  omega

end Support

end ARLowerBound

end Redundancy
