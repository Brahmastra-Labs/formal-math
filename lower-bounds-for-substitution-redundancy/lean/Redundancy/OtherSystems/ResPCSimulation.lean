import Redundancy.OtherSystems.DegreeSize
import Redundancy.OtherSystems.DegreeSizeKernelHigher

/-!
# Resolution over low-degree polynomials

`Res(PC_r)` over `𝔽₂`, its simulation in the polynomial calculus, and Pang's degree–size relation
for it. Serves Proposition 11(b).
-/

/-! ## The degree–size relation for `Res(PC_r)` over `𝔽₂`

**The system.** A line `A : PLine n` is a list of functions on the cube of degree `≤ r` (its
*polynomials*); it is falsified exactly at their common zeros (`PLine.Sol`), i.e. it is the
clause `⋁_{g ∈ A} (g = 1)`. `PChecked r e F L` (each line from earlier ones):

* **axiom**: for `Q ∈ F`, the unit failure indicators `x_i + b` of `Q`;
* **null**: `1 = ∑ U_g g` with `deg U_g ≤ e` (a degree-`e` Nullstellensatz line);
* **weakening**: from `A₀`, every polynomial of `A₀` is `∑ U_g g` over `g ∈ A`, `deg U_g ≤ e`
  (syntactic weakening and the linear part of Pang's rules are the case `e = 0`);
* **resolution**: from `A₀ ⊆ {u} ∪ A` and `A₁ ⊆ {1 + u} ∪ A` (`deg u ≤ r`) derive `A`.

Every rule is sound (`PChecked.sound`). With `r = 1`, `e = 0` this is dag-like Res(⊕) with
syntactic weakening; Pang's rules for `Res(PC_r)` (linear combination, multiplication within
degree `r`, Boolean axioms) are derivable in it with `e ≤ r` and `O(1)` lines each (not
formalized).

**Results.**
* **`pc_size_pow`**: if `F` has width `≤ w` and no polynomial calculus refutation of degree `D`
  over `𝔽₂`, then for `r ≤ K` and those budgets with `T = r t`, every refutation `L` has
  `(2 (n + 1)^r)^t ≤ |L| · (2 (n + 1)^r - (K + 1 - r)^r)^t`.
* **`pc_size_exp`**: `exp (t (K + 1 - r)^r / (2 (n + 1)^r)) ≤ |L|`.

With `K ≈ D/4`, `t ≈ D/(4r)` this is `ln |L| ≳ (D / 8r) · (D / (8 (n + 1)))^r`: Pang's
`(D/(32 p² r)) (D/(16 n))^{(p-1) r}` at `p = 2` up to constants. -/

namespace Redundancy

namespace DegreeSize

open Finset ARLowerBound DRATNonlin Module SolverCertificates

variable {n : ℕ}

/-! ### The system -/

/-- **A line of `Res(PC_r)`**: its polynomials. -/
abbrev PLine (n : ℕ) := List (Vertex n → ZMod 2)

/-- The line is falsified at `v`: every polynomial vanishes there. -/
def PLine.Sol (A : PLine n) (v : Vertex n) : Prop := ∀ g ∈ A, g v = 0

/-- **One step of the system.** -/
def PStep (r e : ℕ) (F : Finset (Pattern n)) (L : List (PLine n)) (A : PLine n) : Prop :=
  (∃ Q ∈ F, A = Q.toXorLine.map hfun) ∨
  (1 : Vertex n → ZMod 2) ∈ errSpan A e ∨
  (∃ A₀ ∈ L, ∀ g ∈ A₀, g ∈ errSpan A e) ∨
  (∃ u, DegLE (ZMod 2) r u ∧ ∃ A₀ ∈ L, ∃ A₁ ∈ L,
    (∀ g ∈ A₀, g = u ∨ g ∈ A) ∧ (∀ g ∈ A₁, g = 1 + u ∨ g ∈ A))

/-- **A checked list of `Res(PC_r)` lines**, newest first; every polynomial has degree `≤ r`.
-/
inductive PChecked (r e : ℕ) (F : Finset (Pattern n)) : List (PLine n) → Prop where
  | nil : PChecked r e F []
  | cons {A : PLine n} {L : List (PLine n)} : (∀ g ∈ A, DegLE (ZMod 2) r g) →
      PStep r e F L A → PChecked r e F L → PChecked r e F (A :: L)

/-- **A refutation**: a checked list containing the empty line. Its size is its length. -/
def PRefutation (r e : ℕ) (F : Finset (Pattern n)) (L : List (PLine n)) : Prop :=
  PChecked r e F L ∧ [] ∈ L

theorem PChecked.deg {r e : ℕ} {F : Finset (Pattern n)} {L : List (PLine n)}
    (h : PChecked r e F L) : ∀ A ∈ L, ∀ g ∈ A, DegLE (ZMod 2) r g := by
  induction h with
  | nil => intro A hA; simp at hA
  | cons hA _ _ ih =>
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    exacts [hA, ih B hB]

theorem mem_errSpan_of_mem {G : PLine n} {g : Vertex n → ZMod 2} (m : ℕ) (hg : g ∈ G) :
    g ∈ errSpan G m :=
  Submodule.subset_span ⟨g, hg, 1, degLE_one m, (one_mul g).symm⟩

theorem errSpan_vanish {G : PLine n} {m : ℕ} {v : Vertex n} (hv : G.Sol v)
    {X : Vertex n → ZMod 2} (hX : X ∈ errSpan G m) : X v = 0 := by
  unfold errSpan at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, U, -, rfl⟩ := hx
    simp [Pi.mul_apply, hv g hg]
  | zero => rfl
  | add x y _ _ hx hy => simp [Pi.add_apply, hx, hy]
  | smul c x _ hx => simp [Pi.smul_apply, hx]

theorem zmod2_one_add_eq_zero : ∀ a : ZMod 2, a ≠ 0 → 1 + a = 0 := by decide

/-- **Soundness.** Every falsifying point of a checked line is covered by a face of `F`. -/
theorem PChecked.sound {r e : ℕ} {F : Finset (Pattern n)} {L : List (PLine n)}
    (h : PChecked r e F L) : ∀ A ∈ L, ∀ v, A.Sol v → ∃ Q ∈ F, Q.Covers v := by
  induction h with
  | nil => intro A hA; simp at hA
  | @cons A L _ hs _ ih =>
    intro B hB v hv
    rcases List.mem_cons.mp hB with rfl | hB
    swap
    · exact ih B hB v hv
    rcases hs with ⟨Q, hQ, rfl⟩ | h1 | ⟨A₀, hA₀, hw⟩ | ⟨u, -, A₀, hA₀, A₁, hA₁, h0, h1⟩
    · refine ⟨Q, hQ, (Q.sol_toXorLine v).mp fun e he => ?_⟩
      exact (hfun_eq_zero_iff e v).mp (hv _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    · have := errSpan_vanish hv h1
      exact absurd this one_ne_zero
    · exact ih A₀ hA₀ v fun g hg => errSpan_vanish hv (hw g hg)
    · by_cases hu : u v = 0
      · refine ih A₀ hA₀ v fun g hg => ?_
        rcases h0 g hg with rfl | hgB
        exacts [hu, hv g hgB]
      · refine ih A₁ hA₁ v fun g hg => ?_
        rcases h1 g hg with rfl | hgB
        · simp only [Pi.add_apply, Pi.one_apply]
          exact zmod2_one_add_eq_zero _ hu
        · exact hv g hgB

/-- A refutation refutes: the base is unsatisfiable. -/
theorem PRefutation.unsat {r e : ℕ} {F : Finset (Pattern n)} {L : List (PLine n)}
    (h : PRefutation r e F L) : ∀ v : Vertex n, ∃ Q ∈ F, Q.Covers v :=
  fun v => h.1.sound [] h.2 v fun _ hg => absurd hg List.not_mem_nil

/-! ### The simulation -/

variable {C : Submodule (ZMod 2) (Vertex n → ZMod 2)} {D : ℕ}

/-- **Errors absorb**, for generators of degree `≤ r`. -/
theorem errSpan_mul_memR (hC : Absorbing C D) {G : List (Vertex n → ZMod 2)} {m μ c r : ℕ}
    {X M Y : Vertex n → ZMod 2} (hX : X ∈ errSpan G m) (hM : DegLE (ZMod 2) μ M)
    (hG : ∀ g ∈ G, DegLE (ZMod 2) r g) (hY : DegLE (ZMod 2) c Y)
    (hYC : ∀ g ∈ G, M * g * Y ∈ C) (hD : m + (μ + r + c) ≤ D) : M * X * Y ∈ C := by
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

/-- **The simulation** (Pang, Proposition 3.2, at `p = 2`). Given approximators `P` of degree
`≤ T` with `1 + P A` in the degree-`T` ideal of `A`, and a multiplier `f` of degree `≤ K` that
puts every error `P A · g · f` of a line of the proof in `C`: every line has `f · P A ∈ C`. -/
theorem simR (hC : Absorbing C D) {F : Finset (Pattern n)} {r e w Kk T : ℕ}
    (hax : ∀ Q ∈ F, lits (ZMod 2) Q.fixed ∈ C) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w)
    {f : Vertex n → ZMod 2} (hf : DegLE (ZMod 2) Kk f) (P : PLine n → Vertex n → ZMod 2)
    (hP : ∀ A, DegLE (ZMod 2) T (P A)) (hP1 : ∀ A, 1 + P A ∈ errSpan A T)
    (hD1 : Kk + 2 * T + 2 * r ≤ D) (hD2 : Kk + T + w + r ≤ D) (hD3 : Kk + T + e + r ≤ D)
    {L : List (PLine n)} (hL : PChecked r e F L)
    (hgood : ∀ A ∈ L, ∀ g ∈ A, P A * g * f ∈ C) : ∀ A ∈ L, f * P A ∈ C := by
  have hYdeg : ∀ A, DegLE (ZMod 2) (Kk + T) (f * P A) := fun A => hf.mul (hP A)
  have hLdeg := hL.deg
  induction hL with
  | nil => intro A hA; simp at hA
  | @cons A L hAdeg hs hL' ih =>
    have ih' := ih (fun B hB => hgood B (List.mem_cons_of_mem _ hB))
      (fun B hB => hLdeg B (List.mem_cons_of_mem _ hB))
    have hLd : ∀ B ∈ L, ∀ g ∈ B, DegLE (ZMod 2) r g :=
      fun B hB => hLdeg B (List.mem_cons_of_mem _ hB)
    have hgA := hgood A List.mem_cons_self
    have hgY : ∀ g ∈ A, g * (f * P A) ∈ C := fun g hg => by
      have e : g * (f * P A) = P A * g * f := by ring
      rw [e]
      exact hgA g hg
    have hgY1 : ∀ g ∈ A, 1 * g * (f * P A) ∈ C := fun g hg => by
      rw [one_mul]
      exact hgY g hg
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    swap
    · exact ih' B hB
    rcases hs with ⟨Q, hQ, hQA⟩ | hone | ⟨A₀, hA₀, hwk⟩ | ⟨u, hu, A₀, hA₀, A₁, hA₁, h₀, h₁⟩
    · -- axiom
      set Y := f * P B with hY
      have h1 : Y * lits (ZMod 2) Q.fixed ∈ C :=
        hC.mul (hax Q hQ) (degLE_lits (hw Q hQ)) (hYdeg _) (by omega)
      have hX : 1 + lits (ZMod 2) Q.fixed ∈ errSpan B w := by
        have := one_add_prod_mem_errSpan Q.toXorLine
        rw [prod_toXorLine, length_toXorLine] at this
        rw [hQA]
        exact errSpan_mono _ (hw Q hQ) this
      have h2 : 1 * (1 + lits (ZMod 2) Q.fixed) * Y ∈ C :=
        errSpan_mul_memR hC hX (degLE_one 0) hAdeg (hYdeg _) hgY1 (by omega)
      have e : Y = Y * lits (ZMod 2) Q.fixed + 1 * (1 + lits (ZMod 2) Q.fixed) * Y := by
        linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self (Y * lits (ZMod 2) Q.fixed)
      rw [e]
      exact C.add_mem h1 h2
    · -- null
      have := errSpan_mul_memR hC hone (degLE_one 0) hAdeg (hYdeg _) hgY1 (by omega)
      rwa [one_mul, one_mul] at this
    · -- weakening
      set Y := f * P B with hY
      have hY0 : f * P A₀ ∈ C := ih' A₀ hA₀
      have h1 : P B * (f * P A₀) ∈ C := hC.mul hY0 (hYdeg A₀) (hP B) (by omega)
      have hspan : ∀ g ∈ A₀, 1 * g * Y ∈ C := fun g hg =>
        errSpan_mul_memR hC (hwk g hg) (degLE_one 0) hAdeg (hYdeg _) hgY1 (by omega)
      have h2 : 1 * (1 + P A₀) * Y ∈ C :=
        errSpan_mul_memR hC (hP1 A₀) (degLE_one 0) (hLd A₀ hA₀) (hYdeg _) hspan (by omega)
      have e : Y = P B * (f * P A₀) + 1 * (1 + P A₀) * Y := by
        rw [hY]
        linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self (P B * (f * P A₀))
      rw [e]
      exact C.add_mem h1 h2
    · -- resolution
      set Y := f * P B with hY
      have claim : ∀ (B₀ : PLine n) (u' : Vertex n → ZMod 2), DegLE (ZMod 2) r u' → B₀ ∈ L →
          (∀ g ∈ B₀, g = u' ∨ g ∈ B) → (1 + u') * Y ∈ C := by
        intro B₀ u' hu' hB₀ hsub
        have hY0 : f * P B₀ ∈ C := ih' B₀ hB₀
        have hMdeg : DegLE (ZMod 2) r (1 + u') := (degLE_one r).add hu'
        have h1 : (1 + u') * P B * (f * P B₀) ∈ C :=
          hC.mul hY0 (hYdeg B₀) (hMdeg.mul (hP B)) (by omega)
        have hspan : ∀ g ∈ B₀, (1 + u') * g * Y ∈ C := by
          intro g hg
          rcases hsub g hg with rfl | hgB
          · have e0 : (1 + g) * g * Y = 0 := by
              linear_combination Y * f2_mul_self g + Y * f2_add_self g
            rw [e0]
            exact C.zero_mem
          · have hmem := hgY g hgB
            have := hC.mul hmem ((hAdeg g hgB).mul (hYdeg B)) hMdeg (by omega)
            have e0 : (1 + u') * g * Y = (1 + u') * (g * Y) := by ring
            rw [e0]
            exact this
        have h2 : (1 + u') * (1 + P B₀) * Y ∈ C :=
          errSpan_mul_memR hC (hP1 B₀) hMdeg (hLd B₀ hB₀) (hYdeg _) hspan (by omega)
        have e : (1 + u') * Y =
            (1 + u') * P B * (f * P B₀) + (1 + u') * (1 + P B₀) * Y := by
          rw [hY]
          linear_combination (-1 : Vertex n → ZMod 2) *
            f2_add_self ((1 + u') * P B * (f * P B₀))
        rw [e]
        exact C.add_mem h1 h2
      have c0 := claim A₀ u hu hA₀ h₀
      have c1 := claim A₁ (1 + u) ((degLE_one r).add hu) hA₁ h₁
      have e : Y = (1 + u) * Y + (1 + (1 + u)) * Y := by
        linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self Y +
          (-1 : Vertex n → ZMod 2) * f2_add_self (u * Y)
      rw [e]
      exact C.add_mem c0 c1

/-! ### The degree–size relation -/

/-- **Pang's degree–size relation for `Res(PC_r)` over `𝔽₂`, exact form.** Let `F` have width
`≤ w` and no polynomial calculus refutation of degree `D` over `𝔽₂`. For `1 ≤ r ≤ K` and `t`
with `K + 2rt + 2r ≤ D`, `K + rt + w + r ≤ D`, `K + rt + e + r ≤ D`, every refutation has
`(2 (n + 1)^r)^t ≤ |L| · (2 (n + 1)^r - (K + 1 - r)^r)^t`. -/
theorem pc_size_pow {F : Finset (Pattern n)} {D w r e Kk t : ℕ}
    (hfloor : ¬ Refutes (ZMod 2) F D) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w) (hr : 1 ≤ r)
    (hrK : r ≤ Kk) (hD1 : Kk + 2 * (r * t) + 2 * r ≤ D) (hD2 : Kk + r * t + w + r ≤ D)
    (hD3 : Kk + r * t + e + r ≤ D) {L : List (PLine n)} (hL : PRefutation r e F L) :
    (2 * (n + 1) ^ r) ^ t ≤ L.length * (2 * (n + 1) ^ r - (Kk + 1 - r) ^ r) ^ t := by
  have hDn : D < n := by
    by_contra hDn
    exact hfloor ((refutes_of_unsat (K := ZMod 2) hL.unsat).mono (by omega))
  have hKn : Kk ≤ n := by omega
  set C := conseq F D with hCdef
  have hC : Absorbing C D := absorbing_conseq F D
  have h1C : (1 : Vertex n → ZMod 2) ∉ C := hfloor
  have hpos : 0 < hDim C Kk := by
    unfold hDim
    by_contra hnot
    have hle : finrank (ZMod 2) (degSub (ZMod 2) n Kk) ≤
        finrank (ZMod 2) ↥(C ⊓ degSub (ZMod 2) n Kk) := by omega
    have heq := Submodule.eq_of_le_of_finrank_le
      (inf_le_right : C ⊓ degSub (ZMod 2) n Kk ≤ degSub (ZMod 2) n Kk) hle
    have h1 : (1 : Vertex n → ZMod 2) ∈ C ⊓ degSub (ZMod 2) n Kk := by
      rw [heq]
      exact degLE_iff_mem_degSub.mp (degLE_one Kk)
    exact h1C h1.1
  set N := 2 * (n + 1) ^ r with hN
  set β := (Kk + 1 - r) ^ r with hβ
  have hex : ∀ A : PLine n, ∃ P : Vertex n → ZMod 2, DegLE (ZMod 2) (r * t) P ∧
      1 + P ∈ errSpan A (r * t) ∧
      ((∀ g ∈ A, DegLE (ZMod 2) r g) → N ^ t * cP C P A Kk ≤ (N - β) ^ t * hDim C Kk) := by
    intro A
    by_cases hA : ∀ g ∈ A, DegLE (ZMod 2) r g
    · obtain ⟨P, h1, h2, h3⟩ := exists_approxR hC hA hr hrK hKn t (by omega)
      exact ⟨P, h1, h2, fun _ => h3⟩
    · refine ⟨1, degLE_one _, ?_, fun h => absurd h hA⟩
      rw [f2_add_self]
      exact Submodule.zero_mem _
  choose P hPdeg hP1 hPc using hex
  by_contra hlt
  push Not at hlt
  have hLdeg := hL.1.deg
  have aux : ∀ l : List (PLine n), (∀ A ∈ l, ∀ g ∈ A, DegLE (ZMod 2) r g) →
      N ^ t * (l.map fun A => cP C (P A) A Kk).sum ≤ l.length * ((N - β) ^ t * hDim C Kk) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.sum_cons, List.length_cons, mul_add, add_mul, one_mul]
      have h1 := hPc x (hl x List.mem_cons_self)
      have h2 := ih fun A hA => hl A (List.mem_cons_of_mem _ hA)
      omega
  have hsum : (L.map fun A => cP C (P A) A Kk).sum < hDim C Kk := by
    have h2 : L.length * ((N - β) ^ t * hDim C Kk) < N ^ t * hDim C Kk := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hlt hpos
    exact Nat.lt_of_mul_lt_mul_left ((aux L hLdeg).trans_lt h2)
  obtain ⟨f, hf, hfC, hgood⟩ :=
    exists_common_multiplier (C := C) (fun A : PLine n => A) P Kk L hsum
  have hax : ∀ Q ∈ F, lits (ZMod 2) Q.fixed ∈ C := fun Q hQ =>
    PCF.ax ⟨Q, hQ, rfl⟩ (degLE_lits ((hw Q hQ).trans (by omega)))
  have hsim := simR hC hax hw hf P hPdeg hP1 hD1 hD2 hD3 hL.1 hgood [] hL.2
  have hbot : errSpan ([] : List (Vertex n → ZMod 2)) (r * t) = ⊥ := by
    unfold errSpan
    rw [Submodule.span_eq_bot]
    rintro x ⟨g, hg, -⟩
    simp at hg
  have h0 : 1 + P [] = 0 := by
    have := hP1 []
    rw [hbot, Submodule.mem_bot] at this
    exact this
  have hP1' : P [] = 1 := by
    linear_combination h0 - f2_add_self (1 : Vertex n → ZMod 2)
  rw [hP1', mul_one] at hsim
  exact hfC hsim

/-- From a power comparison to an exponential: if `N^t ≤ S (N - β)^t` with `0 ≤ β ≤ N`,
`0 < N`, then `exp (t β / N) ≤ S`. -/
theorem exp_le_of_pow_le {N β S : ℝ} {t : ℕ} (hN : 0 < N) (hβ0 : 0 ≤ β) (hβ : β ≤ N)
    (hS : 0 ≤ S) (h : N ^ t ≤ S * (N - β) ^ t) : Real.exp (t * (β / N)) ≤ S := by
  set x := β / N with hx
  have hx0 : 0 ≤ x := div_nonneg hβ0 hN.le
  have hx1 : x ≤ 1 := (div_le_one hN).mpr hβ
  have e1 : N - β = N * (1 - x) := by
    rw [hx]
    field_simp
  rw [e1, mul_pow] at h
  have h2 : (1 - x) ^ t ≤ Real.exp (-x) ^ t :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) t
  have hNt : 0 < N ^ t := pow_pos hN t
  have h3 : N ^ t * 1 ≤ N ^ t * (S * Real.exp (-x) ^ t) := by
    rw [mul_one]
    calc N ^ t ≤ S * (N ^ t * (1 - x) ^ t) := h
      _ ≤ S * (N ^ t * Real.exp (-x) ^ t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hNt.le) hS
      _ = N ^ t * (S * Real.exp (-x) ^ t) := by ring
  have h4 : 1 ≤ S * Real.exp (-x) ^ t := le_of_mul_le_mul_left h3 hNt
  rw [← Real.exp_nat_mul] at h4
  calc Real.exp (t * x) = Real.exp (t * x) * 1 := (mul_one _).symm
    _ ≤ Real.exp (t * x) * (S * Real.exp (t * -x)) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = S * (Real.exp (t * x) * Real.exp (t * -x)) := by ring
    _ = S := by
        rw [← Real.exp_add]
        have : (t : ℝ) * x + t * -x = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

/-- **Pang's degree–size relation for `Res(PC_r)` over `𝔽₂`** (arXiv:2610.00837, Theorem 1.1
at `p = 2`, with the comparison `((K + 1 - r)/(n + 1))^r` in place of `M_n(K - r)/M_n(K)`).
Under the hypotheses of `pc_size_pow`, every refutation has at least
`exp (t (K + 1 - r)^r / (2 (n + 1)^r))` lines. -/
theorem pc_size_exp {F : Finset (Pattern n)} {D w r e Kk t : ℕ}
    (hfloor : ¬ Refutes (ZMod 2) F D) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w) (hr : 1 ≤ r)
    (hrK : r ≤ Kk) (hD1 : Kk + 2 * (r * t) + 2 * r ≤ D) (hD2 : Kk + r * t + w + r ≤ D)
    (hD3 : Kk + r * t + e + r ≤ D) {L : List (PLine n)} (hL : PRefutation r e F L) :
    Real.exp (t * (((Kk + 1 - r) ^ r : ℕ) : ℝ) / (2 * ((n : ℝ) + 1) ^ r)) ≤ L.length := by
  have hDn : D < n := by
    by_contra hDn
    exact hfloor ((refutes_of_unsat (K := ZMod 2) hL.unsat).mono (by omega))
  have hpow := pc_size_pow hfloor hw hr hrK hD1 hD2 hD3 hL
  have hβN : (Kk + 1 - r) ^ r ≤ 2 * (n + 1) ^ r :=
    (Nat.pow_le_pow_left (by omega) r).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hpowR : ((2 * (n + 1) ^ r : ℕ) : ℝ) ^ t ≤
      (L.length : ℝ) * (((2 * (n + 1) ^ r : ℕ) : ℝ) - (((Kk + 1 - r) ^ r : ℕ) : ℝ)) ^ t := by
    rw [← Nat.cast_sub hβN]
    exact_mod_cast hpow
  have hNpos : (0 : ℝ) < ((2 * (n + 1) ^ r : ℕ) : ℝ) := by positivity
  have := exp_le_of_pow_le hNpos (Nat.cast_nonneg _) (by exact_mod_cast hβN)
    (Nat.cast_nonneg _) hpowR
  have e : ((2 * (n + 1) ^ r : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) ^ r := by push_cast; ring
  rw [e] at this
  rw [mul_div_assoc]
  exact this

end DegreeSize

end Redundancy
