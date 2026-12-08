import Redundancy.Xor.Propagation.PseudoReductionRank
import Redundancy.OtherSystems.ResLinSimulation

/-!
# Semantic depth-three polynomial calculus

Semantic `ΣΠΣ` polynomial calculus over `𝔽₂`: the size bound from the rank of a pseudo-reduction
operator (after Alekhnovich, Gaysin, Impagliazzo, Pang, Razborov and Takacs). Serves the
supporting lower bounds (not in the paper).
-/

/-! ## Semantic `ΣΠΣ`-PC: size from the rank of a pseudo-reduction operator

Alekseev, Gryaznov, Itsykson, Pitassi, Robere, Tzameret, "Hard instances for
strong semantic proof systems" (ECCC TR26-316). A line of `ΣΠΣ`-PC over `𝔽₂` is a sum of products
of affine forms. A product of affine forms is the indicator of the solutions of a system of
parity equations, so a product term is an `XorLine` and a line is a list of them
(`SPSLine`, `termFn`, `lineFn`). The system is *semantic*: a line may be written down when it
is an axiom, or when it vanishes wherever two earlier lines vanish (`SemStep`). The size of a
derivation is the number of distinct nonzero product terms in it, as functions (`size`).

* : a system of parity equations is unsatisfiable or its solutions are the fixed points of
  an affine retraction `φ` that does not read a set `P` of pivots (`exists_retract`).
* : for such a term `T`, `deg T ≤ |P|` and the multipliers `f` of degree `≤ k`
  with `f T = 0` have codimension at most `hsum (n - |P|) k = Σ_{i ≤ k} C(n - |P|, i)` in
  degree `≤ k` (`term_cases`).
* : **`size_bound`**: if `ρ` is a degree-`B` pseudo-reduction operator for
  axioms of degree `≤ d₀`, `3 (k + r) ≤ B` and `k + d₀ ≤ B`, then every semantic `ΣΠΣ`-PC
  refutation `π` has `rank ρ k ≤ size π · hsum (n - r) k`; **`size_bound_choose`**:
  `rank ρ k ≤ 2 · size π · C(n - r, k)` when `3 k ≤ n - r`.

**Not claimed.** Only `𝔽₂`, no background axioms, depth three: the `ΣΠΣΠ[w]` bound (their
Theorem 4.5) is not formalized. The inference has arity two. -/

namespace Redundancy

namespace PRRank

open Finset ARLowerBound DRATNonlin Module DegreeSize

variable {n : ℕ}

/-! ### The kernel of a pseudo-reduction operator -/

section Kernel

variable {K : Type*} [Field K] {gens : Set (Vertex n → K)} {B : ℕ} {W : Type*}
  [AddCommGroup W] [Module K W]

theorem degLE_mono' (S : Finset (Fin n)) : DegLE K S.card (mono K S) :=
  degLE_iff_mem_degSub.mpr (mono_mem_degSub le_rfl)

/-- The kernel is closed under multiplication by a monomial within the degree. -/
theorem PseudoRed.mul_mono (ρ : PseudoRed K gens B W) (S : Finset (Fin n)) :
    ∀ {f : Vertex n → K} {a : ℕ}, DegLE K a f → a + S.card ≤ B → ρ.R f = 0 →
      ρ.R (mono K S * f) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro f a _ _ h0
    have e : mono K (∅ : Finset (Fin n)) * f = f := by
      rw [mono_empty]
      funext v
      simp
    rw [e]
    exact h0
  | insert i S hi ih =>
    intro f a hf hB h0
    rw [Finset.card_insert_of_notMem hi] at hB
    have e : mono K (insert i S) * f =
        (fun v : Vertex n => cubePoint K v i) * (mono K S * f) := by
      funext v
      have := congrFun (mono_insert (K := K) i S) v
      simp only [Pi.mul_apply]
      rw [← this, mul_assoc]
    rw [e]
    exact ρ.mul i _ (S.card + a) ((degLE_mono' S).mul hf) (by omega) (ih hf (by omega) h0)

/-- **The kernel absorbs multiplication within the degree.** -/
theorem PseudoRed.mul_degLE (ρ : PseudoRed K gens B W) {f g : Vertex n → K} {a b : ℕ}
    (hf : DegLE K a f) (hg : DegLE K b g) (hab : a + b ≤ B) (h0 : ρ.R f = 0) :
    ρ.R (g * f) = 0 := by
  have h := eq_on_monoSpan (ρ.R.comp (LinearMap.mulRight K f)) (0 : (Vertex n → K) →ₗ[K] W)
    (p := fun T => T.card ≤ b) (fun T hT => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
      exact ρ.mul_mono T hf (by omega) h0) (degLE_iff_mem_degSub.mp hg)
  simpa using h

end Kernel

/-- Over `𝔽₂`, a semantic consequence of two functions is `g f₁ + g f₂ + f₂ (g f₁)`. -/
theorem sem_identity {f₁ f₂ g : Vertex n → ZMod 2}
    (h : ∀ v, f₁ v = 0 → f₂ v = 0 → g v = 0) : g = g * f₁ + g * f₂ + f₂ * (g * f₁) := by
  funext v
  have hv := h v
  simp only [Pi.add_apply, Pi.mul_apply]
  generalize f₁ v = a at *
  generalize f₂ v = b at *
  generalize g v = c at *
  revert a b c
  decide

/-- **The kernel is closed under semantic inference** between functions of degree `≤ d`,
`3 d ≤ B`. -/
theorem PseudoRed.sem {gens : Set (Vertex n → ZMod 2)} {B : ℕ} {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] (ρ : PseudoRed (ZMod 2) gens B W) {f₁ f₂ g : Vertex n → ZMod 2} {d : ℕ}
    (d1 : DegLE (ZMod 2) d f₁) (d2 : DegLE (ZMod 2) d f₂) (dg : DegLE (ZMod 2) d g)
    (hB : 3 * d ≤ B) (h : ∀ v, f₁ v = 0 → f₂ v = 0 → g v = 0) (r1 : ρ.R f₁ = 0)
    (r2 : ρ.R f₂ = 0) : ρ.R g = 0 := by
  rw [sem_identity h]
  have hg1 : ρ.R (g * f₁) = 0 := ρ.mul_degLE d1 dg (by omega) r1
  have hg2 : ρ.R (g * f₂) = 0 := ρ.mul_degLE d2 dg (by omega) r2
  have hg3 : ρ.R (f₂ * (g * f₁)) = 0 := ρ.mul_degLE (dg.mul d1) d2 (by omega) hg1
  rw [map_add, map_add, hg1, hg2, hg3]
  simp

end PRRank

namespace DepthThreePC

open Finset ARLowerBound DRATNonlin Module DegreeSize PRRank SolverCertificates

variable {n : ℕ}

/-! ### Affine retractions -/

theorem affMap_apply (c : Fin n → ZMod 2) (r : ZMod 2) (v : Vertex n) :
    affMap n (c, r) v = ∑ i, c i * bitVal (v i) + r := rfl

/-- **An affine function that does not read `P`.** -/
def AffOff (P : Finset (Fin n)) (g : Vertex n → ZMod 2) : Prop :=
  ∃ c : Fin n → ZMod 2, ∃ r : ZMod 2, (∀ j ∈ P, c j = 0) ∧ g = affMap n (c, r)

theorem affOff_zero (P : Finset (Fin n)) : AffOff P 0 :=
  ⟨0, 0, fun _ _ => rfl, (map_zero (affMap n)).symm⟩

theorem affOff_one (P : Finset (Fin n)) : AffOff P 1 :=
  ⟨0, 1, fun _ _ => rfl, by funext v; simp [affMap_apply]⟩

theorem AffOff.add {P : Finset (Fin n)} {g h : Vertex n → ZMod 2} (hg : AffOff P g)
    (hh : AffOff P h) : AffOff P (g + h) := by
  obtain ⟨c, r, hc, rfl⟩ := hg
  obtain ⟨c', r', hc', rfl⟩ := hh
  refine ⟨c + c', r + r', fun j hj => ?_, ?_⟩
  · rw [Pi.add_apply, hc j hj, hc' j hj, add_zero]
  · rw [← map_add]
    rfl

theorem AffOff.smul {P : Finset (Fin n)} {g : Vertex n → ZMod 2} (a : ZMod 2)
    (hg : AffOff P g) : AffOff P (a • g) := by
  obtain ⟨c, r, hc, rfl⟩ := hg
  refine ⟨a • c, a • r, fun j hj => ?_, ?_⟩
  · rw [Pi.smul_apply, hc j hj, smul_zero]
  · rw [← map_smul]
    rfl

theorem AffOff.sum {P : Finset (Fin n)} {ι : Type*} (s : Finset ι) (F : ι → Vertex n → ZMod 2)
    (h : ∀ i ∈ s, AffOff P (F i)) : AffOff P (∑ i ∈ s, F i) :=
  Finset.sum_induction F (AffOff P) (fun _ _ => AffOff.add) (affOff_zero P) h

theorem affOff_coord (P : Finset (Fin n)) {i : Fin n} (hi : i ∉ P) :
    AffOff P (fun v => bitVal (v i)) := by
  refine ⟨Pi.single i 1, 0, fun j hj => ?_, ?_⟩
  · rw [Pi.single_apply, if_neg]
    rintro rfl
    exact hi hj
  · funext v
    rw [affMap_apply, sum_single_mul_bitVal, add_zero]

theorem AffOff.degLE {P : Finset (Fin n)} {g : Vertex n → ZMod 2} (hg : AffOff P g) :
    DegLE (ZMod 2) 1 g := by
  obtain ⟨c, r, -, rfl⟩ := hg
  exact degLE_hfun ⟨c, r⟩

theorem AffOff.congr {P : Finset (Fin n)} {g : Vertex n → ZMod 2} (hg : AffOff P g)
    {v w : Vertex n} (h : ∀ i, i ∉ P → v i = w i) : g v = g w := by
  obtain ⟨c, r, hc, rfl⟩ := hg
  rw [affMap_apply, affMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ P
  · rw [hc i hi, zero_mul, zero_mul]
  · rw [h i hi]

/-- Flip variable `j`. -/
def flipAt (j : Fin n) (v : Vertex n) : Vertex n := Function.update v j (!v j)

theorem affMap_flipAt (c : Fin n → ZMod 2) (r : ZMod 2) (j : Fin n) (v : Vertex n) :
    affMap n (c, r) (flipAt j v) = affMap n (c, r) v + c j := by
  rw [affMap_apply, affMap_apply]
  have key : ∀ i, c i * bitVal (flipAt j v i) =
      c i * bitVal (v i) + if i = j then c j else 0 := by
    intro i
    by_cases h : i = j
    · subst h
      unfold flipAt
      rw [Function.update_self, if_pos rfl]
      generalize c i = a
      generalize v i = b
      revert a b
      decide
    · unfold flipAt
      rw [Function.update_of_ne h, if_neg h, add_zero]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

/-- **An affine retraction with pivots `P`**: it fixes the variables outside `P`, and every
coordinate is an affine function that does not read `P`. -/
structure IsRetract (P : Finset (Fin n)) (φ : Vertex n → Vertex n) : Prop where
  out : ∀ v i, i ∉ P → φ v i = v i
  aff : ∀ i, AffOff P (fun v => bitVal (φ v i))

theorem isRetract_id : IsRetract (∅ : Finset (Fin n)) id :=
  ⟨fun _ _ _ => rfl, fun i => affOff_coord ∅ (Finset.notMem_empty i)⟩

theorem IsRetract.congr {P : Finset (Fin n)} {φ : Vertex n → Vertex n} (h : IsRetract P φ)
    {v w : Vertex n} (hvw : ∀ i, i ∉ P → v i = w i) : φ v = φ w := by
  funext i
  exact bitVal_inj.mp ((h.aff i).congr hvw)

theorem IsRetract.idem {P : Finset (Fin n)} {φ : Vertex n → Vertex n} (h : IsRetract P φ)
    (v : Vertex n) : φ (φ v) = φ v := h.congr fun i hi => h.out v i hi

theorem IsRetract.comp_hfun {P : Finset (Fin n)} {φ : Vertex n → Vertex n}
    (h : IsRetract P φ) (e : XorEq n) : AffOff P (fun v => hfun e (φ v)) := by
  have e1 : (fun v => hfun e (φ v)) =
      ∑ i, e.coef i • (fun v : Vertex n => bitVal (φ v i)) + e.rhs • (1 : Vertex n → ZMod 2) := by
    funext v
    simp only [hfun, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      mul_one]
  rw [e1]
  exact (AffOff.sum _ _ fun i _ => (h.aff i).smul _).add ((affOff_one P).smul _)

/-- **One more equation.** An affine function off `P` is `0`, is `1`, or reads a variable `j`
outside `P`; then the retraction moves to pivots `P ∪ {j}` and lands where it vanishes. -/
theorem IsRetract.step {P : Finset (Fin n)} {φ : Vertex n → Vertex n} (h : IsRetract P φ)
    {g : Vertex n → ZMod 2} (hg : AffOff P g) :
    g = 0 ∨ g = 1 ∨ ∃ j, ∃ σ : Vertex n → Vertex n, j ∉ P ∧ IsRetract (insert j P) (φ ∘ σ) ∧
      (∀ v, g (σ v) = 0) ∧ ∀ v, g v = 0 → σ v = v := by
  classical
  obtain ⟨c, r, hc, rfl⟩ := hg
  by_cases hall : ∀ j, c j = 0
  · have hconst : ∀ v, affMap n (c, r) v = r := fun v => by
      rw [affMap_apply, Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul], zero_add]
    by_cases hr : r = 0
    · left
      funext v
      rw [hconst, hr, Pi.zero_apply]
    · right
      left
      funext v
      rw [hconst, zmod2_eq_one_of_ne_zero r hr, Pi.one_apply]
  · right
    right
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hj1 : c j = 1 := zmod2_eq_one_of_ne_zero _ hj
    have hjP : j ∉ P := fun hjP => hj (hc j hjP)
    set g := affMap n (c, r) with hgdef
    set σ : Vertex n → Vertex n := fun v => if g v = 0 then v else flipAt j v with hσ
    have hσ0 : ∀ v, g v = 0 → σ v = v := fun v hv => if_pos hv
    have hσ1 : ∀ v, g v ≠ 0 → σ v = flipAt j v := fun v hv => if_neg hv
    refine ⟨j, σ, hjP, ⟨fun v i hi => ?_, fun i => ?_⟩, fun v => ?_, hσ0⟩
    · have hiP : i ∉ P := fun hiP => hi (Finset.mem_insert_of_mem hiP)
      have hij : i ≠ j := fun hij => hi (hij ▸ Finset.mem_insert_self j P)
      rw [Function.comp_apply, h.out _ i hiP]
      by_cases hv : g v = 0
      · rw [hσ0 v hv]
      · rw [hσ1 v hv]
        unfold flipAt
        rw [Function.update_of_ne hij]
    · obtain ⟨c', r', hc', he⟩ := h.aff i
      refine ⟨c' + c' j • c, r' + c' j * r, fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxP
        · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj1]
          generalize c' x = a
          revert a
          decide
        · rw [Pi.add_apply, Pi.smul_apply, hc' x hxP, hc x hxP, smul_zero, add_zero]
      · have hlin : ∀ v, affMap n (c' + c' j • c, r' + c' j * r) v =
            affMap n (c', r') v + c' j * g v := by
          intro v
          have e2 : ((c' + c' j • c, r' + c' j * r) : (Fin n → ZMod 2) × ZMod 2) =
              (c', r') + c' j • (c, r) := rfl
          rw [e2, map_add, map_smul]
          rfl
        funext v
        have hev := congrFun he (σ v)
        simp only [Function.comp_apply] at hev ⊢
        rw [hev, hlin]
        by_cases hv : g v = 0
        · rw [hσ0 v hv, hv, mul_zero, add_zero]
        · rw [hσ1 v hv, affMap_flipAt, zmod2_eq_one_of_ne_zero _ hv, mul_one]
    · by_cases hv : g v = 0
      · rw [hσ0 v hv, hv]
      · rw [hσ1 v hv, hgdef, affMap_flipAt, ← hgdef, zmod2_eq_one_of_ne_zero _ hv, hj1]
        decide

/-- **Echelon form.** A system of parity equations has no solution, or its solutions are the
fixed points of an affine retraction. -/
theorem exists_retract (A : XorLine n) :
    (∀ v, ¬ A.Sol v) ∨
      ∃ (P : Finset (Fin n)) (φ : Vertex n → Vertex n), IsRetract P φ ∧ ∀ v, A.Sol v ↔ φ v = v := by
  induction A with
  | nil => exact Or.inr ⟨∅, id, isRetract_id, fun v => by simp⟩
  | cons e A ih =>
    rcases ih with h | ⟨P, φ, hφ, hsol⟩
    · exact Or.inl fun v hv => h v ((XorLine.sol_cons e A v).mp hv).2
    · rcases hφ.step (hφ.comp_hfun e) with h0 | h1 | ⟨j, σ, -, hσ, hz, hfix⟩
      · refine Or.inr ⟨P, φ, hφ, fun v => ?_⟩
        rw [XorLine.sol_cons, hsol]
        refine ⟨And.right, fun hv => ⟨(hfun_eq_zero_iff e v).mp ?_, hv⟩⟩
        have := congrFun h0 v
        simp only [Pi.zero_apply] at this
        rwa [hv] at this
      · refine Or.inl fun v hv => ?_
        rw [XorLine.sol_cons, hsol] at hv
        have := congrFun h1 v
        simp only [Pi.one_apply] at this
        rw [hv.2, (hfun_eq_zero_iff e v).mpr hv.1] at this
        exact zero_ne_one this
      · refine Or.inr ⟨insert j P, φ ∘ σ, hσ, fun v => ?_⟩
        rw [XorLine.sol_cons, hsol, Function.comp_apply]
        constructor
        · rintro ⟨he, hv⟩
          have h0 : hfun e (φ v) = 0 := by
            rw [hv]
            exact (hfun_eq_zero_iff e v).mpr he
          rw [hfix v h0, hv]
        · intro hv
          have hφv : φ v = v := by
            have := hφ.idem (σ v)
            rwa [hv] at this
          have h0 := hz v
          rw [hv] at h0
          exact ⟨(hfun_eq_zero_iff e v).mp h0, hφv⟩

/-! ### Degree and codimension of a term (Lemma 4.7) -/

theorem degLE_prod {ι : Type*} (s : Finset ι) (F : ι → Vertex n → ZMod 2)
    (h : ∀ i ∈ s, DegLE (ZMod 2) 1 (F i)) : DegLE (ZMod 2) s.card (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact degLE_one 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_ind_of_all {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q]
    (h : ∀ i ∈ s, q i) : (∏ i ∈ s, if q i then (1 : ZMod 2) else 0) = 1 :=
  Finset.prod_eq_one fun i hi => if_pos (h i hi)

theorem prod_ind_of_not {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q]
    (h : ¬ ∀ i ∈ s, q i) : (∏ i ∈ s, if q i then (1 : ZMod 2) else 0) = 0 := by
  push Not at h
  obtain ⟨i, hi, hq⟩ := h
  exact Finset.prod_eq_zero hi (if_neg hq)

open Classical in
/-- The indicator of the fixed points. -/
noncomputable def fixFn (φ : Vertex n → Vertex n) : Vertex n → ZMod 2 :=
  fun v => if φ v = v then 1 else 0

theorem degLE_bitVal (i : Fin n) : DegLE (ZMod 2) 1 (fun v : Vertex n => bitVal (v i)) :=
  degLE_xfn i

/-- **The indicator of the fixed points has degree at most the number of pivots.** -/
theorem IsRetract.degLE_fixFn {P : Finset (Fin n)} {φ : Vertex n → Vertex n}
    (h : IsRetract P φ) : DegLE (ZMod 2) P.card (fixFn φ) := by
  classical
  have e : fixFn φ = ∏ p ∈ P, ((1 : Vertex n → ZMod 2) + (fun v : Vertex n => bitVal (v p)) +
      fun v : Vertex n => bitVal (φ v p)) := by
    funext v
    rw [Finset.prod_apply]
    have hf : ∀ p ∈ P, ((1 : Vertex n → ZMod 2) + (fun v : Vertex n => bitVal (v p)) +
        fun v : Vertex n => bitVal (φ v p)) v = if φ v p = v p then 1 else 0 := by
      intro p _
      simp only [Pi.add_apply, Pi.one_apply]
      generalize φ v p = a
      generalize v p = b
      revert a b
      decide
    rw [Finset.prod_congr rfl hf]
    unfold fixFn
    by_cases hv : φ v = v
    · rw [if_pos hv, prod_ind_of_all P _ fun p _ => by rw [hv]]
    · rw [if_neg hv, prod_ind_of_not P _ fun hall => hv ?_]
      funext i
      by_cases hi : i ∈ P
      · exact hall i hi
      · exact h.out v i hi
  rw [e]
  exact degLE_prod P _ fun p _ => ((degLE_one 1).add (degLE_bitVal p)).add (h.aff p).degLE

/-- The multipliers that kill `T`. -/
def annSub (T : Vertex n → ZMod 2) : Submodule (ZMod 2) (Vertex n → ZMod 2) :=
  LinearMap.ker (LinearMap.mulRight (ZMod 2) T)

theorem mem_annSub {T f : Vertex n → ZMod 2} : f ∈ annSub T ↔ f * T = 0 := by
  unfold annSub
  rw [LinearMap.mem_ker, LinearMap.mulRight_apply]

/-- **`Σ_{i ≤ k} C(m, i)`**: the number of multilinear monomials of degree `≤ k` on `m`
variables (`H_m(k)` in TR26-316). -/
def hsum (m k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), m.choose i

theorem hsum_mono {m m' : ℕ} (h : m ≤ m') (k : ℕ) : hsum m k ≤ hsum m' k :=
  Finset.sum_le_sum fun i _ => Nat.choose_le_choose i h

/-- `Σ_{i ≤ k} C(m, i) ≤ 2 C(m, k)` when `3 k ≤ m + 1`. -/
theorem hsum_le_two_mul_choose {m : ℕ} : ∀ {k : ℕ}, 3 * k ≤ m + 1 → hsum m k ≤ 2 * m.choose k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [hsum]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := Nat.choose_succ_right_eq m k
    have h3 : 2 * m.choose k ≤ m.choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
      rw [h2]
      calc 2 * m.choose k * (k + 1) = m.choose k * (2 * (k + 1)) := by ring
        _ ≤ m.choose k * (m - k) := Nat.mul_le_mul_left _ (by omega)
    have h4 : hsum m (k + 1) = hsum m k + m.choose (k + 1) := by
      unfold hsum
      rw [Finset.sum_range_succ]
    omega

theorem card_filter_powerset (W : Finset (Fin n)) (k : ℕ) :
    (W.powerset.filter fun T => T.card ≤ k).card = hsum W.card k := by
  classical
  have e : W.powerset.filter (fun T => T.card ≤ k) =
      (Finset.range (k + 1)).biUnion fun i => Finset.powersetCard i W := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hT, hk⟩
      exact ⟨T.card, by omega, hT, rfl⟩
    · rintro ⟨i, hi, hT, rfl⟩
      exact ⟨hT, by omega⟩
  rw [e, Finset.card_biUnion fun i _ j _ hij => Finset.pairwise_disjoint_powersetCard W hij]
  unfold hsum
  exact Finset.sum_congr rfl fun i _ => Finset.card_powersetCard i W

theorem finrank_monoSpan_inside (W : Finset (Fin n)) (k : ℕ) :
    finrank (ZMod 2) (monoSpan (ZMod 2) fun T : Finset (Fin n) => T ⊆ W ∧ T.card ≤ k) =
      hsum W.card k := by
  classical
  have e : {T : Finset (Fin n) | T ⊆ W ∧ T.card ≤ k} =
      ((W.powerset.filter fun T => T.card ≤ k : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := by
    ext T
    simp
  unfold monoSpan
  rw [e, finrank_span_mono, card_filter_powerset]

/-- Precomposition with a retraction sends degree `≤ k` to the monomials of degree `≤ k` off
the pivots. -/
theorem IsRetract.pre_mem {P : Finset (Fin n)} {φ : Vertex n → Vertex n} (h : IsRetract P φ)
    {f : Vertex n → ZMod 2} {k : ℕ} (hf : f ∈ degSub (ZMod 2) n k) :
    pre (ZMod 2) φ f ∈ monoSpan (ZMod 2) (fun T : Finset (Fin n) => T ⊆ Pᶜ ∧ T.card ≤ k) := by
  classical
  have h1 : pre (ZMod 2) φ f ∈ monoSpan (ZMod 2) (fun T : Finset (Fin n) => T.card ≤ k) := by
    refine map_mem_monoSpan (pre (ZMod 2) φ) (fun T hT => ?_) hf
    have e : pre (ZMod 2) φ (mono (ZMod 2) T) = ∏ i ∈ T, fun v => bitVal (φ v i) := by
      funext v
      rw [pre_apply, Finset.prod_apply]
      unfold mono bitVal
      by_cases hall : ∀ i ∈ T, φ v i = true
      · rw [if_pos hall, prod_ind_of_all T _ hall]
      · rw [if_neg hall, prod_ind_of_not T _ hall]
    rw [e]
    exact degLE_iff_mem_degSub.mp
      ((degLE_prod T _ fun i _ => (h.aff i).degLE).mono hT)
  have h2 : pre (ZMod 2) (zeroOut Pᶜ) (pre (ZMod 2) φ f) = pre (ZMod 2) φ f := by
    funext v
    rw [pre_apply, pre_apply, pre_apply]
    congr 1
    refine h.congr fun i hi => ?_
    unfold zeroOut
    rw [if_pos (Finset.mem_compl.mpr hi)]
  rw [← h2]
  refine map_mem_monoSpan (pre (ZMod 2) (zeroOut Pᶜ)) (fun T hT => ?_) h1
  rw [pre_zeroOut_mono]
  split_ifs with hTW
  · exact mono_mem_monoSpan ⟨hTW, hT⟩
  · exact Submodule.zero_mem _

/-- **The cost of a term** (TR26-316, Lemma 4.7, one term): the multipliers of degree `≤ k`
that kill the indicator of the fixed points have codimension at most `hsum (n - |P|) k`. -/
theorem IsRetract.cost {P : Finset (Fin n)} {φ : Vertex n → Vertex n} (h : IsRetract P φ)
    (k : ℕ) :
    finrank (ZMod 2) (degSub (ZMod 2) n k) ≤
      finrank (ZMod 2) ↥(annSub (fixFn φ) ⊓ degSub (ZMod 2) n k) + hsum (n - P.card) k := by
  have h1 := finrank_map_add_finrank_inf_ker (pre (ZMod 2) φ) (degSub (ZMod 2) n k)
  have h2 : finrank (ZMod 2) ↥((degSub (ZMod 2) n k).map (pre (ZMod 2) φ)) ≤
      hsum (n - P.card) k := by
    have hle : (degSub (ZMod 2) n k).map (pre (ZMod 2) φ) ≤
        monoSpan (ZMod 2) (fun T : Finset (Fin n) => T ⊆ Pᶜ ∧ T.card ≤ k) := by
      rintro _ ⟨f, hf, rfl⟩
      exact h.pre_mem hf
    have := Submodule.finrank_mono hle
    rwa [finrank_monoSpan_inside, Finset.card_compl, Fintype.card_fin] at this
  have h3 : finrank (ZMod 2) ↥(degSub (ZMod 2) n k ⊓ LinearMap.ker (pre (ZMod 2) φ)) ≤
      finrank (ZMod 2) ↥(annSub (fixFn φ) ⊓ degSub (ZMod 2) n k) := by
    refine Submodule.finrank_mono ?_
    rintro f ⟨hf, hker⟩
    refine ⟨mem_annSub.mpr ?_, hf⟩
    funext v
    rw [Pi.mul_apply, Pi.zero_apply]
    unfold fixFn
    by_cases hv : φ v = v
    · rw [if_pos hv, mul_one]
      have := congrFun (LinearMap.mem_ker.mp hker) v
      rwa [pre_apply, hv] at this
    · rw [if_neg hv, mul_zero]
  omega

/-! ### Semantic `ΣΠΣ`-PC and the size bound (Theorem 4.4) -/

/-- **A product of affine forms**: the term of a list of parity equations, `∏ (1 + h_e)`. It is
the indicator of the solutions (`termFn_apply`). -/
def termFn (A : XorLine n) : Vertex n → ZMod 2 := (A.map fun e => 1 + hfun e).prod

open Classical in
theorem termFn_apply (A : XorLine n) (v : Vertex n) :
    termFn A v = if A.Sol v then 1 else 0 := prod_one_add_hfun A v

/-- **A `ΣΠΣ` line**: a list of product terms, read as their sum. -/
abbrev SPSLine (n : ℕ) := List (XorLine n)

/-- The function of a line: the sum of its terms. -/
def lineFn (P : SPSLine n) : Vertex n → ZMod 2 := (P.map termFn).sum

/-- **One semantic step**: an axiom, or a line that vanishes wherever two earlier lines
vanish. -/
def SemStep (Ax : Set (Vertex n → ZMod 2)) (earlier : List (SPSLine n)) (P : SPSLine n) : Prop :=
  lineFn P ∈ Ax ∨ ∃ P₀ ∈ earlier, ∃ P₁ ∈ earlier,
    ∀ v, lineFn P₀ v = 0 → lineFn P₁ v = 0 → lineFn P v = 0

/-- **A checked list of `ΣΠΣ` lines**, newest first. -/
inductive SPSChecked (Ax : Set (Vertex n → ZMod 2)) : List (SPSLine n) → Prop where
  | nil : SPSChecked Ax []
  | cons {P : SPSLine n} {π : List (SPSLine n)} : SemStep Ax π P → SPSChecked Ax π →
      SPSChecked Ax (P :: π)

/-- **A semantic `ΣΠΣ`-PC refutation** of the axioms `Ax`: a checked list with a line equal
to `1`. -/
def SPSRefutation (Ax : Set (Vertex n → ZMod 2)) (π : List (SPSLine n)) : Prop :=
  SPSChecked Ax π ∧ ∃ P ∈ π, lineFn P = 1

/-- The distinct nonzero product terms of a derivation, as functions. -/
def terms (π : List (SPSLine n)) : Finset (Vertex n → ZMod 2) :=
  ((π.flatten.map termFn).toFinset).erase 0

/-- **The size** `S(π)`: the number of distinct nonzero product terms. -/
def size (π : List (SPSLine n)) : ℕ := (terms π).card

theorem mem_terms {π : List (SPSLine n)} {P : SPSLine n} {A : XorLine n} (hP : P ∈ π)
    (hA : A ∈ P) (h0 : termFn A ≠ 0) : termFn A ∈ terms π :=
  Finset.mem_erase.mpr ⟨h0, List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨A, List.mem_flatten.mpr ⟨P, hP, hA⟩, rfl⟩)⟩

/-- **A term is zero, or has a rank `ρ`**: degree `≤ ρ` and annihilator of codimension at most
`hsum (n - ρ) k` in degree `≤ k`. -/
theorem term_cases (A : XorLine n) (k : ℕ) :
    termFn A = 0 ∨ ∃ ρ : ℕ, DegLE (ZMod 2) ρ (termFn A) ∧
      finrank (ZMod 2) (degSub (ZMod 2) n k) ≤
        finrank (ZMod 2) ↥(annSub (termFn A) ⊓ degSub (ZMod 2) n k) + hsum (n - ρ) k := by
  classical
  rcases exists_retract A with h | ⟨P, φ, hφ, hsol⟩
  · left
    funext v
    rw [termFn_apply, if_neg (h v), Pi.zero_apply]
  · right
    have e : termFn A = fixFn φ := by
      funext v
      rw [termFn_apply]
      unfold fixFn
      exact if_congr (hsol v) rfl rfl
    rw [e]
    exact ⟨P.card, hφ.degLE_fixFn, hφ.cost k⟩

theorem degLE_lineFn_mul {f : Vertex n → ZMod 2} {D : ℕ} (P : SPSLine n)
    (h : ∀ A ∈ P, DegLE (ZMod 2) D (f * termFn A)) : DegLE (ZMod 2) D (f * lineFn P) := by
  unfold lineFn
  induction P with
  | nil =>
    rw [List.map_nil, List.sum_nil, mul_zero]
    exact DegLE.zero _
  | cons A P ih =>
    rw [List.map_cons, List.sum_cons, mul_add]
    exact (h A List.mem_cons_self).add (ih fun A' hA' => h A' (List.mem_cons_of_mem _ hA'))

/-- **Multiplying a derivation by `f` stays in the kernel**, when the products have degree
`≤ D`, `3 D ≤ B`. -/
theorem SPSChecked.ker {gens : Set (Vertex n → ZMod 2)} {B d₀ k D : ℕ} {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] (ρ : PseudoRed (ZMod 2) gens B W)
    (hd₀ : ∀ g ∈ gens, DegLE (ZMod 2) d₀ g) (hB : 3 * D ≤ B) (hB0 : k + d₀ ≤ B)
    {f : Vertex n → ZMod 2} (hf : DegLE (ZMod 2) k f) {π : List (SPSLine n)}
    (h : SPSChecked gens π) (hdeg : ∀ P ∈ π, DegLE (ZMod 2) D (f * lineFn P)) :
    ∀ P ∈ π, ρ.R (f * lineFn P) = 0 := by
  induction h with
  | nil => intro P hP; simp at hP
  | @cons P π hstep _ ih =>
    have ih' := ih fun Q hQ => hdeg Q (List.mem_cons_of_mem _ hQ)
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · rcases hstep with hax | ⟨P₀, hP₀, P₁, hP₁, hsem⟩
      · have hd := hd₀ _ hax
        exact ρ.mul_degLE hd hf (by omega) (ρ.gen _ hax (hd.mono (by omega)))
      · refine ρ.sem (hdeg P₀ (List.mem_cons_of_mem _ hP₀)) (hdeg P₁ (List.mem_cons_of_mem _ hP₁))
          (hdeg Q List.mem_cons_self) hB (fun v h0 h1 => ?_) (ih' P₀ hP₀) (ih' P₁ hP₁)
        rw [Pi.mul_apply] at h0 h1 ⊢
        rcases mul_eq_zero.mp h0 with hfv | h0'
        · rw [hfv, zero_mul]
        · rcases mul_eq_zero.mp h1 with hfv | h1'
          · rw [hfv, zero_mul]
          · rw [hsem v h0' h1', mul_zero]
    · exact ih' Q hQ

/-- **The size bound for semantic `ΣΠΣ`-PC from a pseudo-reduction operator**
(TR26-316, Theorem 4.4). If `ρ` is a degree-`B` pseudo-reduction operator for axioms of degree
`≤ d₀`, with `3 (k + r) ≤ B` and `k + d₀ ≤ B`, then every semantic `ΣΠΣ`-PC refutation `π` has
`rank ρ k ≤ S(π) · Σ_{i ≤ k} C(n - r, i)`. -/
theorem size_bound {gens : Set (Vertex n → ZMod 2)} {B d₀ k r : ℕ} {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] (ρ : PseudoRed (ZMod 2) gens B W)
    (hd₀ : ∀ g ∈ gens, DegLE (ZMod 2) d₀ g) (hB : 3 * (k + r) ≤ B) (hB0 : k + d₀ ≤ B)
    {π : List (SPSLine n)} (hπ : SPSRefutation gens π) :
    ρ.rank k ≤ size π * hsum (n - r) k := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨Z, hZdef⟩ : ∃ Z : (Vertex n → ZMod 2) → Submodule (ZMod 2) (Vertex n → ZMod 2),
      Z = fun T => if (∃ A : XorLine n, T = termFn A) ∧ ¬ DegLE (ZMod 2) r T then annSub T
        else ⊤ := ⟨_, rfl⟩
  have hZ : ∀ T, finrank (ZMod 2) (degSub (ZMod 2) n k) ≤
      finrank (ZMod 2) ↥(Z T ⊓ degSub (ZMod 2) n k) + hsum (n - r) k := by
    intro T
    by_cases hT : (∃ A : XorLine n, T = termFn A) ∧ ¬ DegLE (ZMod 2) r T
    · have hZT : Z T = annSub T := by
        rw [hZdef]
        exact if_pos hT
      rw [hZT]
      obtain ⟨⟨A, rfl⟩, hdeg⟩ := hT
      rcases term_cases A k with h0 | ⟨ρ', hρ', hcost⟩
      · exact absurd (h0 ▸ DegLE.zero r) hdeg
      · have hr : r ≤ ρ' := by
          by_contra hlt'
          exact hdeg (hρ'.mono (by omega))
        exact hcost.trans (Nat.add_le_add_left (hsum_mono (by omega) k) _)
    · have hZT : Z T = ⊤ := by
        rw [hZdef]
        exact if_neg hT
      rw [hZT, top_inf_eq]
      omega
  have hsum' : (((terms π).toList).map fun _ => hsum (n - r) k).sum < ρ.rank k := by
    rw [List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul]
    exact hlt
  obtain ⟨f, hf, hRf, hfZ⟩ := ρ.exists_annihilator k Z (fun _ => hsum (n - r) k) hZ
    (terms π).toList hsum'
  have hterm : ∀ P ∈ π, ∀ A ∈ P, DegLE (ZMod 2) (k + r) (f * termFn A) := by
    intro P hP A hA
    by_cases hdeg : DegLE (ZMod 2) r (termFn A)
    · exact hf.mul hdeg
    · have h0 : termFn A ≠ 0 := fun h0 => hdeg (h0 ▸ DegLE.zero r)
      have hmem := hfZ _ (Finset.mem_toList.mpr (mem_terms hP hA h0))
      have hZT : Z (termFn A) = annSub (termFn A) := by
        rw [hZdef]
        exact if_pos ⟨⟨A, rfl⟩, hdeg⟩
      rw [hZT] at hmem
      rw [mem_annSub.mp hmem]
      exact DegLE.zero _
  have hker := SPSChecked.ker ρ hd₀ hB hB0 hf hπ.1
    (fun P hP => degLE_lineFn_mul P (hterm P hP))
  obtain ⟨P, hP, h1⟩ := hπ.2
  have := hker P hP
  rw [h1, mul_one] at this
  exact hRf this

/-- **Theorem 4.4 in the form `S(π) ≥ rank / (2 C(n - r, k))`**, when `3 k ≤ n - r`. -/
theorem size_bound_choose {gens : Set (Vertex n → ZMod 2)} {B d₀ k r : ℕ} {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] (ρ : PseudoRed (ZMod 2) gens B W)
    (hd₀ : ∀ g ∈ gens, DegLE (ZMod 2) d₀ g) (hB : 3 * (k + r) ≤ B) (hB0 : k + d₀ ≤ B)
    (hk : 3 * k ≤ n - r) {π : List (SPSLine n)} (hπ : SPSRefutation gens π) :
    ρ.rank k ≤ 2 * size π * (n - r).choose k := by
  have h1 := size_bound ρ hd₀ hB hB0 hπ
  have h2 : hsum (n - r) k ≤ 2 * (n - r).choose k := hsum_le_two_mul_choose (by omega)
  calc ρ.rank k ≤ size π * hsum (n - r) k := h1
    _ ≤ size π * (2 * (n - r).choose k) := Nat.mul_le_mul_left _ h2
    _ = 2 * size π * (n - r).choose k := by ring

/-! ### Res(⊕) is a subsystem (Theorem 2.3) -/

end DepthThreePC

end Redundancy
