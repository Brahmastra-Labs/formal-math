import Redundancy.OtherSystems.DegreeSizeKernel
import Redundancy.OtherSystems.ResLin

/-!
# Res(⊕) in the polynomial calculus

Res(⊕) lines as polynomials and the simulation of a refutation in the polynomial calculus (Pang,
Proposition 5.1), with semantic weakening. Serves Proposition 11(b) and
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## The simulation of a Res(⊕) refutation

A parity equation `e` has the failure indicator `hfun e = ∑ aᵢ xᵢ + c`, of
degree `≤ 1`; a line `A` (a list of equations, falsified exactly on its solutions) has the
falsity indicator `∏ (1 + hfun e)`.

* `one_mem_span_of_unsat`, **`mem_span_of_implied`**: if every solution of `A` satisfies `e₀`,
  then `hfun e₀`, or the constant `1`, is an `𝔽₂`-combination of the `hfun e`, `e ∈ A`
  (duality for affine systems). This is what makes the *semantic* weakening of `XorStep` free:
  Pang's rules are syntactic and his footnote charges a polynomial factor; here there is none.
* `one_add_prod_mem_errSpan`, `prod_toXorLine`: the indicator of a face is `1` plus a
  combination of its unit failure indicators.
* **`sim`**: given approximators `P A` of degree `≤ t` with `1 + P A ∈ errSpan`, and `f` of
  degree `≤ K` with `P A · g · f ∈ C` for the lines of a checked list, every line has
  `f · P A ∈ C`, when `K + 2t + 2 ≤ D` and `K + t + w + 1 ≤ D`. Axioms, semantic weakening and
  linear resolution are the three cases; the empty line gives `f ∈ C`. -/

namespace Redundancy

namespace DegreeSize

open Finset ARLowerBound DRATNonlin Module SolverCertificates

variable {n : ℕ}

/-! ### Equations as functions -/

/-- **The failure indicator of a parity equation**: `∑ aᵢ xᵢ + c`, which is `0` exactly where
the equation holds. -/
def hfun (e : XorEq n) : Vertex n → ZMod 2 := fun v => ∑ i, e.coef i * bitVal (v i) + e.rhs

theorem hfun_eq_zero_iff (e : XorEq n) (v : Vertex n) : hfun e v = 0 ↔ e.Holds v := by
  unfold hfun XorEq.Holds
  generalize ∑ i, e.coef i * bitVal (v i) = s
  generalize e.rhs = r
  revert s r
  decide

theorem hfun_flip (e : XorEq n) : hfun e.flip = 1 + hfun e := by
  funext v
  unfold hfun XorEq.flip
  simp only [Pi.add_apply, Pi.one_apply]
  ring

theorem zmod2_eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem zmod2_cancel : ∀ a b : ZMod 2, 1 = 1 + a + b → a = b := by decide

theorem bitVal_decide : ∀ a : ZMod 2, bitVal (decide (a = 1)) = a := by decide

theorem degLE_hfun (e : XorEq n) : DegLE (ZMod 2) 1 (hfun e) := by
  have e1 : hfun e = ∑ i, e.coef i • (fun v : Vertex n => cubePoint (ZMod 2) v i) +
      e.rhs • (1 : Vertex n → ZMod 2) := by
    funext v
    simp only [hfun, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      mul_one]
    rfl
  rw [e1]
  refine DegLE.add ?_ ((degLE_one 1).smul _)
  unfold DegLE
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (degLE_xfn i)

/-- The affine function with coefficients `c` and constant `r`. -/
def affMap (n : ℕ) : ((Fin n → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (Vertex n → ZMod 2) where
  toFun x := fun v => ∑ i, x.1 i * bitVal (v i) + x.2
  map_add' x y := by
    funext v
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext v
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

/-- **A parity system without solutions has `1` in the span of its failure indicators.** -/
theorem one_mem_span_of_unsat (A : List (XorEq n)) (h : ∀ v, ¬ XorLine.Sol A v) :
    (1 : Vertex n → ZMod 2) ∈ Submodule.span (ZMod 2) {g | g ∈ A.map hfun} := by
  set W : Submodule (ZMod 2) ((Fin n → ZMod 2) × ZMod 2) :=
    Submodule.span (ZMod 2) {x | ∃ e ∈ A, x = (e.coef, e.rhs)} with hW
  have key : ((0 : Fin n → ZMod 2), (1 : ZMod 2)) ∈ W := by
    by_contra hnot
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hφ1 : φ ((0 : Fin n → ZMod 2), (1 : ZMod 2)) = 1 := zmod2_eq_one_of_ne_zero _ hφ
    set v : Vertex n := fun i =>
      decide (φ ((fun j => if i = j then (1 : ZMod 2) else 0), (0 : ZMod 2)) = 1) with hv
    apply h v
    intro e he
    have hmem : (e.coef, e.rhs) ∈ W := Submodule.subset_span ⟨e, he, rfl⟩
    have h0 : φ (e.coef, e.rhs) = 0 := LinearMap.mem_ker.mp (hker hmem)
    have hsplit : (e.coef, e.rhs) = LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (ZMod 2) e.coef +
        e.rhs • ((0 : Fin n → ZMod 2), (1 : ZMod 2)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hφ1] at h0
    have h1 := LinearMap.pi_apply_eq_sum_univ
      (φ ∘ₗ LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (ZMod 2)) e.coef
    rw [LinearMap.comp_apply] at h1
    rw [h1] at h0
    rw [← hfun_eq_zero_iff]
    unfold hfun
    have h2 : ∀ i, bitVal (v i) =
        (φ ∘ₗ LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (ZMod 2))
          (fun j => if i = j then (1 : ZMod 2) else 0) := fun i => by
      rw [hv]
      exact bitVal_decide _
    simp only [h2]
    simpa [smul_eq_mul] using h0
  have hmap : affMap n ((0 : Fin n → ZMod 2), (1 : ZMod 2)) ∈ W.map (affMap n) :=
    Submodule.mem_map_of_mem key
  have hone : affMap n ((0 : Fin n → ZMod 2), (1 : ZMod 2)) = 1 := by
    funext v
    simp [affMap]
  rw [hone, hW, Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨x, ⟨e, he, rfl⟩, rfl⟩
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- **Semantic implication is linear**: if every solution of `A` satisfies `e₀`, then either
`A` has `1` in the span of its failure indicators or the indicator of `e₀` is in that span. -/
theorem mem_span_of_implied (A : List (XorEq n)) (e₀ : XorEq n)
    (h : ∀ v, XorLine.Sol A v → e₀.Holds v) :
    (1 : Vertex n → ZMod 2) ∈ Submodule.span (ZMod 2) {g | g ∈ A.map hfun} ∨
      hfun e₀ ∈ Submodule.span (ZMod 2) {g | g ∈ A.map hfun} := by
  have hun : ∀ v, ¬ XorLine.Sol (e₀.flip :: A) v := by
    intro v hv
    rw [XorLine.sol_cons, XorEq.holds_flip_iff] at hv
    exact hv.1 (h v hv.2)
  have h1 := one_mem_span_of_unsat _ hun
  have e : {g | g ∈ (e₀.flip :: A).map hfun} = insert (hfun e₀.flip) {g | g ∈ A.map hfun} := by
    ext g
    simp [List.mem_cons]
  rw [e, Submodule.mem_span_insert] at h1
  obtain ⟨c, w, hw, heq⟩ := h1
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul, zero_add] at heq
    rw [heq]
    exact hw
  · right
    have hc1 := zmod2_eq_one_of_ne_zero c hc
    rw [hc1, one_smul, hfun_flip] at heq
    have : hfun e₀ = w := by
      funext v
      have := congrFun heq v
      simp only [Pi.add_apply, Pi.one_apply] at this
      exact zmod2_cancel _ _ this
    rw [this]
    exact hw

open Classical in
/-- The indicator of the solutions of a line is the product of `1 + h_e`. -/
theorem prod_one_add_hfun (A : List (XorEq n)) (v : Vertex n) :
    (A.map fun e => 1 + hfun e).prod v = if XorLine.Sol A v then 1 else 0 := by
  induction A with
  | nil => simp
  | cons e A ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih, XorLine.sol_cons, Pi.add_apply,
      Pi.one_apply]
    by_cases he : e.Holds v
    · rw [(hfun_eq_zero_iff e v).mpr he]
      simp [he]
    · have : hfun e v = 1 :=
        zmod2_eq_one_of_ne_zero _ fun h0 => he ((hfun_eq_zero_iff e v).mp h0)
      rw [this]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [he, h2]

theorem degLE_prod_one_add_hfun (A : List (XorEq n)) :
    DegLE (ZMod 2) A.length (A.map fun e => 1 + hfun e).prod := by
  induction A with
  | nil => simpa using degLE_one (K := ZMod 2) (n := n) 0
  | cons e A ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact ((degLE_one 1).add (degLE_hfun e)).mul ih

/-- **The falsity indicator of a line is `1` plus a combination of its failure indicators.** -/
theorem one_add_prod_mem_errSpan (A : List (XorEq n)) :
    1 + (A.map fun e => 1 + hfun e).prod ∈ errSpan (A.map hfun) A.length := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [f2_add_self]
    exact Submodule.zero_mem _
  | cons e A ih =>
    simp only [List.map_cons, List.prod_cons]
    have e1 : 1 + (1 + hfun e) * (A.map fun e => 1 + hfun e).prod =
        (1 + (A.map fun e => 1 + hfun e).prod) + (A.map fun e => 1 + hfun e).prod * hfun e := by
      ring
    rw [e1]
    refine Submodule.add_mem _ ?_ ?_
    · have hle : errSpan (A.map hfun) A.length ≤ errSpan ((e :: A).map hfun) (e :: A).length := by
        refine Submodule.span_mono fun x hx => ?_
        obtain ⟨g, hg, U, hU, rfl⟩ := hx
        exact ⟨g, List.mem_cons_of_mem _ hg, U, hU.mono (Nat.le_succ _), rfl⟩
      exact hle ih
    · exact Submodule.subset_span ⟨hfun e, List.mem_cons_self,
        _, (degLE_prod_one_add_hfun A).mono (Nat.le_succ _), rfl⟩

theorem prod_toXorLine (Q : Pattern n) :
    (Q.toXorLine.map fun e => 1 + hfun e).prod = lits (ZMod 2) Q.fixed := by
  funext v
  rw [prod_one_add_hfun]
  by_cases hc : Q.Covers v
  · rw [if_pos ((Q.sol_toXorLine v).mpr hc), lits_of_pos hc]
  · rw [if_neg fun h => hc ((Q.sol_toXorLine v).mp h), lits_of_neg hc]

theorem length_toXorLine (Q : Pattern n) : Q.toXorLine.length = Q.fixed.card := by
  unfold Pattern.toXorLine
  rw [List.length_map, Finset.length_toList]

/-! ### The simulation -/

variable {C : Submodule (ZMod 2) (Vertex n → ZMod 2)} {D : ℕ}

/-- **Errors absorb.** If `M · g · Y ∈ C` for every `g ∈ G`, then `M · X · Y ∈ C` for every
`X` in `errSpan G m`, within the degree budget. -/
theorem errSpan_mul_mem (hC : Absorbing C D) {G : List (Vertex n → ZMod 2)} {m μ c : ℕ}
    {X M Y : Vertex n → ZMod 2} (hX : X ∈ errSpan G m) (hM : DegLE (ZMod 2) μ M)
    (hG : ∀ g ∈ G, DegLE (ZMod 2) 1 g) (hY : DegLE (ZMod 2) c Y)
    (hYC : ∀ g ∈ G, M * g * Y ∈ C) (hD : m + (μ + 1 + c) ≤ D) : M * X * Y ∈ C := by
  have hle : errSpan G m ≤ C.comap (LinearMap.mulLeft (ZMod 2) (M * Y)) := by
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨g, hg, U, hU, rfl⟩ := hx
    change M * Y * (U * g) ∈ C
    have := hC.mul (hYC g hg) ((hM.mul (hG g hg)).mul hY) hU (by omega)
    have e : M * Y * (U * g) = U * (M * g * Y) := by ring
    rw [e]
    exact this
  have := hle hX
  change M * Y * X ∈ C at this
  have e : M * X * Y = M * Y * X := by ring
  rw [e]
  exact this

/-- **The simulation** (Pang, Proposition 5.1, for `XorChecked`, semantic weakening included).
Given approximators `P` of degree `≤ t` with `1 + P A` a combination of the failure indicators
of `A`, and a multiplier `f` of degree `≤ K` that puts every error `P A · g · f` of a line of
the proof in `C`: every line has `f · P A ∈ C`. -/
theorem sim (hC : Absorbing C D) {F : Finset (Pattern n)} {w Kk t : ℕ}
    (hax : ∀ Q ∈ F, lits (ZMod 2) Q.fixed ∈ C) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w)
    {f : Vertex n → ZMod 2} (hf : DegLE (ZMod 2) Kk f) (P : XorLine n → Vertex n → ZMod 2)
    (hP : ∀ A, DegLE (ZMod 2) t (P A)) (hP1 : ∀ A, 1 + P A ∈ errSpan (A.map hfun) t)
    (hD1 : Kk + 2 * t + 2 ≤ D) (hD2 : Kk + t + w + 1 ≤ D) {L : List (XorLine n)}
    (hL : XorChecked F L) (hgood : ∀ A ∈ L, ∀ g ∈ A.map hfun, P A * g * f ∈ C) :
    ∀ A ∈ L, f * P A ∈ C := by
  have hGdeg : ∀ (A : XorLine n), ∀ g ∈ A.map hfun, DegLE (ZMod 2) 1 g := by
    intro A g hg
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
    exact degLE_hfun e
  have hYdeg : ∀ A, DegLE (ZMod 2) (Kk + t) (f * P A) := fun A => hf.mul (hP A)
  induction hL with
  | nil => intro A hA; simp at hA
  | @cons A L hs _ ih =>
    have ih' := ih fun B hB => hgood B (List.mem_cons_of_mem _ hB)
    have hgA := hgood A List.mem_cons_self
    have hgY : ∀ g ∈ A.map hfun, g * (f * P A) ∈ C := fun g hg => by
      have e : g * (f * P A) = P A * g * f := by ring
      rw [e]
      exact hgA g hg
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    swap
    · exact ih' B hB
    rcases hs with ⟨Q, hQ, rfl⟩ | ⟨A₀, hA₀, hsem⟩ | ⟨e, A₀, hA₀, A₁, hA₁, he0, he1, h₀, h₁⟩
    · -- axiom
      set Y := f * P Q.toXorLine with hY
      have h1 : Y * lits (ZMod 2) Q.fixed ∈ C :=
        hC.mul (hax Q hQ) (degLE_lits (hw Q hQ)) (hYdeg _) (by omega)
      have hX : 1 + lits (ZMod 2) Q.fixed ∈ errSpan (Q.toXorLine.map hfun) w := by
        have := one_add_prod_mem_errSpan Q.toXorLine
        rw [prod_toXorLine, length_toXorLine] at this
        exact errSpan_mono _ (hw Q hQ) this
      have h2 : 1 * (1 + lits (ZMod 2) Q.fixed) * Y ∈ C :=
        errSpan_mul_mem hC hX (degLE_one 0) (hGdeg _) (hYdeg _)
          (fun g hg => by rw [one_mul]; exact hgY g hg) (by omega)
      have e : Y = Y * lits (ZMod 2) Q.fixed + 1 * (1 + lits (ZMod 2) Q.fixed) * Y := by
        linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self (Y * lits (ZMod 2) Q.fixed)
      rw [e]
      exact C.add_mem h1 h2
    · -- semantic weakening
      set Y := f * P B with hY
      by_cases hone : (1 : Vertex n → ZMod 2) ∈ Submodule.span (ZMod 2) {g | g ∈ B.map hfun}
      · have hle : Submodule.span (ZMod 2) {g | g ∈ B.map hfun} ≤
            C.comap (LinearMap.mulLeft (ZMod 2) Y) :=
          Submodule.span_le.2 fun g hg => by
            change Y * g ∈ C
            rw [mul_comm]
            exact hgY g hg
        have := hle hone
        change Y * 1 ∈ C at this
        rwa [mul_one] at this
      · have hY0 : f * P A₀ ∈ C := ih' A₀ hA₀
        have h1 : P B * (f * P A₀) ∈ C := hC.mul hY0 (hYdeg A₀) (hP B) (by omega)
        have hspan : ∀ g ∈ A₀.map hfun, 1 * g * Y ∈ C := by
          intro g hg
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hg
          have himp := (mem_span_of_implied B e₀ fun v hv => hsem v hv e₀ he₀).resolve_left hone
          have hle : Submodule.span (ZMod 2) {g | g ∈ B.map hfun} ≤
              C.comap (LinearMap.mulLeft (ZMod 2) Y) :=
            Submodule.span_le.2 fun g hg => by
              change Y * g ∈ C
              rw [mul_comm]
              exact hgY g hg
          have := hle himp
          change Y * hfun e₀ ∈ C at this
          rw [one_mul, mul_comm]
          exact this
        have h2 : 1 * (1 + P A₀) * Y ∈ C :=
          errSpan_mul_mem hC (hP1 A₀) (degLE_one 0) (hGdeg _) (hYdeg _) hspan (by omega)
        have e : Y = P B * (f * P A₀) + 1 * (1 + P A₀) * Y := by
          rw [hY]
          linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self (P B * (f * P A₀))
        rw [e]
        exact C.add_mem h1 h2
    · -- linear resolution
      set Y := f * P B with hY
      have claim : ∀ (B₀ : XorLine n) (e' : XorEq n), B₀ ∈ L →
          (∀ f' ∈ B₀, f' = e' ∨ f' ∈ B) → (1 + hfun e') * Y ∈ C := by
        intro B₀ e' hB₀ hsub
        have hY0 : f * P B₀ ∈ C := ih' B₀ hB₀
        have hMdeg : DegLE (ZMod 2) 1 (1 + hfun e') := (degLE_one 1).add (degLE_hfun e')
        have h1 : (1 + hfun e') * P B * (f * P B₀) ∈ C :=
          hC.mul hY0 (hYdeg B₀) (hMdeg.mul (hP B)) (by omega)
        have hspan : ∀ g ∈ B₀.map hfun, (1 + hfun e') * g * Y ∈ C := by
          intro g hg
          obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hg
          rcases hsub f' hf' with rfl | hfB
          · have e0 : (1 + hfun f') * hfun f' * Y = 0 := by
              linear_combination Y * f2_mul_self (hfun f') + Y * f2_add_self (hfun f')
            rw [e0]
            exact C.zero_mem
          · have hmem := hgY (hfun f') (List.mem_map.mpr ⟨f', hfB, rfl⟩)
            have := hC.mul hmem ((degLE_hfun f').mul (hYdeg B)) hMdeg (by omega)
            have e0 : (1 + hfun e') * hfun f' * Y = (1 + hfun e') * (hfun f' * Y) := by ring
            rw [e0]
            exact this
        have h2 : (1 + hfun e') * (1 + P B₀) * Y ∈ C :=
          errSpan_mul_mem hC (hP1 B₀) hMdeg (hGdeg _) (hYdeg _) hspan (by omega)
        have e : (1 + hfun e') * Y =
            (1 + hfun e') * P B * (f * P B₀) + (1 + hfun e') * (1 + P B₀) * Y := by
          rw [hY]
          linear_combination (-1 : Vertex n → ZMod 2) *
            f2_add_self ((1 + hfun e') * P B * (f * P B₀))
        rw [e]
        exact C.add_mem h1 h2
      have c0 := claim A₀ e hA₀ h₀
      have c1 := claim A₁ e.flip hA₁ h₁
      rw [hfun_flip] at c1
      have e : Y = (1 + hfun e) * Y + (1 + (1 + hfun e)) * Y := by
        linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self Y +
          (-1 : Vertex n → ZMod 2) * f2_add_self (hfun e * Y)
      rw [e]
      exact C.add_mem c0 c1

end DegreeSize

end Redundancy
