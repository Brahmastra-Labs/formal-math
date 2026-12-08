import Redundancy.OtherSystems.ResPCLowerBound
import Redundancy.OtherSystems.DegreeCover

/-!
# Extended resolution with low-degree proxies

Pang's degree–size relation for polynomial calculus with one more rule for the definitions of
extension variables, the translation into it of an extended resolution refutation with a low-degree
proxy, the lower bound on the uniformly random simple regular 3-CNF
(`uniform_simpleRegular_proxy_lowerBound`), and an explicit run whose proxies have degree two
while its exact solutions have large degree (`chain_proxy`, `chain_not_deg`).
-/

namespace Redundancy

namespace LowDegreeProxy

open Finset Filter DRATNonlin DegreeSize ERDepth SolverCertificates DRATDeg

open Cnf.Sparse (RegExp pcDegree sparse_ratio_ge eventually_layPCDeg_ge)

variable {n : ℕ}

/-- **The low-degree ideal** of `G`: combinations of `m · [Q falsified]`, `Q ∈ G`, `m` a product
of at most `c` literals. -/
def axIdeal (G : Finset (Pattern n)) (c : ℕ) : Submodule (ZMod 2) (Vertex n → ZMod 2) :=
  Submodule.span (ZMod 2)
    {x | ∃ Q ∈ G, ∃ s : Finset (Fin n × Bool), s.card ≤ c ∧ x = lits (ZMod 2) s * lits (ZMod 2)
        Q.fixed}

theorem axIdeal_mul {G : Finset (Pattern n)} {c k : ℕ} {x M : Vertex n → ZMod 2}
    (hx : x ∈ axIdeal G c) (hM : DegLE (ZMod 2) k M) : x * M ∈ axIdeal G (c + k) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, s, hs, rfl⟩ := hx
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨t, ht, rfl⟩ := hM
      refine Submodule.subset_span ⟨Q, hQ, s ∪ t, (card_union_le _ _).trans (by omega), ?_⟩
      rw [lits_union]
      ring
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hb
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hb

/-- Elements of the ideal vanish off the faces of `G`. -/
theorem axIdeal_vanish {G : Finset (Pattern n)} {c : ℕ} {x : Vertex n → ZMod 2}
    (hx : x ∈ axIdeal G c) {v : Vertex n} (hv : ∀ Q ∈ G, ¬ Q.Covers v) : x v = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, s, -, rfl⟩ := hx
    rw [Pi.mul_apply, lits_of_neg (K := ZMod 2) (hv Q hQ), mul_zero]
  | zero => rfl
  | add a b _ _ ha hb => simp [Pi.add_apply, ha, hb]
  | smul a b _ hb => simp [Pi.smul_apply, hb]

variable {C : Submodule (ZMod 2) (Vertex n → ZMod 2)} {D : ℕ}

/-- The ideal times a function of degree `≤ k` is a consequence, within the budget. -/
theorem axIdeal_mul_mem (hC : Absorbing C D) {G : Finset (Pattern n)} {w c k : ℕ}
    (hax : ∀ Q ∈ G, lits (ZMod 2) Q.fixed ∈ C) (hw : ∀ Q ∈ G, Q.fixed.card ≤ w)
    {x Y : Vertex n → ZMod 2} (hx : x ∈ axIdeal G c) (hY : DegLE (ZMod 2) k Y)
    (hD : w + (c + k) ≤ D) : x * Y ∈ C := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, s, hs, rfl⟩ := hx
    have := hC.mul (hax Q hQ) (degLE_lits (hw Q hQ)) ((degLE_lits hs).mul hY) hD
    have e : lits (ZMod 2) s * lits (ZMod 2) Q.fixed * Y =
        lits (ZMod 2) s * Y * lits (ZMod 2) Q.fixed := by ring
    rw [e]
    exact this
  | zero => rw [zero_mul]; exact C.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact C.add_mem ha hb
  | smul a b _ hb => rw [smul_mul_assoc]; exact C.smul_mem a hb

/-- **One step**: a step of , or a null line modulo the ideal. -/
def PStepI (r e c : ℕ) (F : Finset (Pattern n)) (L : List (PLine n)) (A : PLine n) : Prop :=
  PStep r e F L A ∨ (1 : Vertex n → ZMod 2) ∈ errSpan A e ⊔ axIdeal F c

/-- **A checked list**, newest first; every polynomial has degree `≤ r`. -/
inductive PCheckedI (r e c : ℕ) (F : Finset (Pattern n)) : List (PLine n) → Prop where
  | nil : PCheckedI r e c F []
  | cons {A : PLine n} {L : List (PLine n)} : (∀ g ∈ A, DegLE (ZMod 2) r g) →
      PStepI r e c F L A → PCheckedI r e c F L → PCheckedI r e c F (A :: L)

/-- **A refutation**: a checked list containing the empty line. -/
def PRefutationI (r e c : ℕ) (F : Finset (Pattern n)) (L : List (PLine n)) : Prop :=
  PCheckedI r e c F L ∧ [] ∈ L

theorem PCheckedI.deg {r e c : ℕ} {F : Finset (Pattern n)} {L : List (PLine n)}
    (h : PCheckedI r e c F L) : ∀ A ∈ L, ∀ g ∈ A, DegLE (ZMod 2) r g := by
  induction h with
  | nil => intro A hA; simp at hA
  | cons hA _ _ ih =>
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    exacts [hA, ih B hB]

/-- **Soundness.** -/
theorem PCheckedI.sound {r e c : ℕ} {F : Finset (Pattern n)} {L : List (PLine n)}
    (h : PCheckedI r e c F L) : ∀ A ∈ L, ∀ v, A.Sol v → ∃ Q ∈ F, Q.Covers v := by
  induction h with
  | nil => intro A hA; simp at hA
  | @cons A L _ hs _ ih =>
    intro B hB v hv
    rcases List.mem_cons.mp hB with rfl | hB
    swap
    · exact ih B hB v hv
    rcases hs with hs | hnull
    · rcases hs with ⟨Q, hQ, rfl⟩ | h1 | ⟨A₀, hA₀, hw⟩ | ⟨u, -, A₀, hA₀, A₁, hA₁, h0, h1⟩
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
    · by_contra hno
      push Not at hno
      obtain ⟨X, hX, y, hy, hXy⟩ := Submodule.mem_sup.mp hnull
      have h1 := congrFun hXy v
      rw [Pi.add_apply, errSpan_vanish hv hX, axIdeal_vanish hy hno, add_zero] at h1
      exact zero_ne_one h1

theorem PRefutationI.unsat {r e c : ℕ} {F : Finset (Pattern n)} {L : List (PLine n)}
    (h : PRefutationI r e c F L) : ∀ v : Vertex n, ∃ Q ∈ F, Q.Covers v :=
  fun v => h.1.sound [] h.2 v fun _ hg => absurd hg List.not_mem_nil

/-- **The simulation** (`simR` with the null rule modulo the ideal). -/
theorem simRI (hC : Absorbing C D) {F : Finset (Pattern n)} {r e c w Kk T : ℕ}
    (hax : ∀ Q ∈ F, lits (ZMod 2) Q.fixed ∈ C) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w)
    {f : Vertex n → ZMod 2} (hf : DegLE (ZMod 2) Kk f) (P : PLine n → Vertex n → ZMod 2)
    (hP : ∀ A, DegLE (ZMod 2) T (P A)) (hP1 : ∀ A, 1 + P A ∈ errSpan A T)
    (hD1 : Kk + 2 * T + 2 * r ≤ D) (hD2 : Kk + T + w + r ≤ D) (hD3 : Kk + T + e + r ≤ D)
    (hD4 : w + (c + (Kk + T)) ≤ D)
    {L : List (PLine n)} (hL : PCheckedI r e c F L)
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
    rcases hs with hs | hnull
    swap
    · -- null modulo the ideal
      obtain ⟨X, hX, y, hy, hXy⟩ := Submodule.mem_sup.mp hnull
      have h1 := errSpan_mul_memR hC hX (degLE_one 0) hAdeg (hYdeg _) hgY1 (by omega)
      have h2 := axIdeal_mul_mem hC hax hw hy (hYdeg B) hD4
      have e : f * P B = 1 * X * (f * P B) + y * (f * P B) := by
        rw [one_mul, ← add_mul, hXy, one_mul]
      rw [e]
      exact C.add_mem h1 h2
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

open Module in
/-- **Pang's relation for `PRefutationI`**, exact form (`pc_size_pow` with `simRI`). -/
theorem pc_size_powI {F : Finset (Pattern n)} {D w r e c Kk t : ℕ}
    (hlower : ¬ DRATNonlin.Refutes (ZMod 2) F D) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w) (hr : 1 ≤ r)
    (hrK : r ≤ Kk) (hD1 : Kk + 2 * (r * t) + 2 * r ≤ D) (hD2 : Kk + r * t + w + r ≤ D)
    (hD3 : Kk + r * t + e + r ≤ D) (hD4 : w + (c + (Kk + r * t)) ≤ D)
    {L : List (PLine n)} (hL : PRefutationI r e c F L) :
    (2 * (n + 1) ^ r) ^ t ≤ L.length * (2 * (n + 1) ^ r - (Kk + 1 - r) ^ r) ^ t := by
  have hDn : D < n := by
    by_contra hDn
    exact hlower ((refutes_of_unsat (K := ZMod 2) hL.unsat).mono (by omega))
  have hKn : Kk ≤ n := by omega
  set C := conseq F D with hCdef
  have hC : Absorbing C D := absorbing_conseq F D
  have h1C : (1 : Vertex n → ZMod 2) ∉ C := hlower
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
  have hsim := simRI hC hax hw hf P hPdeg hP1 hD1 hD2 hD3 hD4 hL.1 hgood [] hL.2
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

/-- **Pang's relation for `PRefutationI`**: `exp (t (K + 1 - r)^r / (2 (n + 1)^r)) ≤ |L|`. -/
theorem pc_size_expI {F : Finset (Pattern n)} {D w r e c Kk t : ℕ}
    (hlower : ¬ DRATNonlin.Refutes (ZMod 2) F D) (hw : ∀ Q ∈ F, Q.fixed.card ≤ w) (hr : 1 ≤ r)
    (hrK : r ≤ Kk) (hD1 : Kk + 2 * (r * t) + 2 * r ≤ D) (hD2 : Kk + r * t + w + r ≤ D)
    (hD3 : Kk + r * t + e + r ≤ D) (hD4 : w + (c + (Kk + r * t)) ≤ D)
    {L : List (PLine n)} (hL : PRefutationI r e c F L) :
    Real.exp (t * (((Kk + 1 - r) ^ r : ℕ) : ℝ) / (2 * ((n : ℝ) + 1) ^ r)) ≤ L.length := by
  have hDn : D < n := by
    by_contra hDn
    exact hlower ((refutes_of_unsat (K := ZMod 2) hL.unsat).mono (by omega))
  have hpow := pc_size_powI hlower hw hr hrK hD1 hD2 hD3 hD4 hL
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

section Replay

variable {N : ℕ}

/-- **`[Ψ_x = b]`**: zero exactly where the literal `(x, b)` is false under the proxy. -/
def litP (Ψ : Vertex n → Vertex N) (l : Fin N × Bool) : Vertex n → ZMod 2 :=
  fun v => if Ψ v l.1 = l.2 then 1 else 0

/-- **The line of a clause read through the proxy**: falsified exactly where the clause is. -/
noncomputable def clLine (Ψ : Vertex n → Vertex N) (C : Finset (Fin N × Bool)) : PLine n :=
  C.toList.map (litP Ψ)

theorem mem_clLine {Ψ : Vertex n → Vertex N} {C : Finset (Fin N × Bool)}
    {g : Vertex n → ZMod 2} : g ∈ clLine Ψ C ↔ ∃ l ∈ C, litP Ψ l = g := by
  simp [clLine, List.mem_map, Finset.mem_toList]

theorem litP_mem_clLine {Ψ : Vertex n → Vertex N} {C : Finset (Fin N × Bool)}
    {l : Fin N × Bool} (h : l ∈ C) : litP Ψ l ∈ clLine Ψ C :=
  mem_clLine.mpr ⟨l, h, rfl⟩

theorem clLine_empty (Ψ : Vertex n → Vertex N) : clLine Ψ ∅ = [] := by simp [clLine]

theorem length_clLine (Ψ : Vertex n → Vertex N) (C : Finset (Fin N × Bool)) :
    (clLine Ψ C).length = C.card := by simp [clLine]

theorem sol_clLine {Ψ : Vertex n → Vertex N} {C : Finset (Fin N × Bool)} {v : Vertex n} :
    (clLine Ψ C).Sol v ↔ ∀ l ∈ C, Ψ v l.1 ≠ l.2 := by
  constructor
  · intro h l hl he
    have := h _ (litP_mem_clLine hl)
    simp [litP, he] at this
  · intro h g hg
    obtain ⟨l, hl, rfl⟩ := mem_clLine.mp hg
    simp [litP, h l hl]

theorem litP_true (Ψ : Vertex n → Vertex N) (x : Fin N) :
    litP Ψ (x, true) = fun v => bitVal (Ψ v x) := by
  funext v
  simp [litP, bitVal]

theorem litP_false (Ψ : Vertex n → Vertex N) (x : Fin N) :
    litP Ψ (x, false) = 1 + litP Ψ (x, true) := by
  funext v
  simp only [litP, Pi.add_apply, Pi.one_apply]
  have key : ∀ a : Bool, (if a = false then (1 : ZMod 2) else 0) = 1 + if a = true then 1 else 0 :=
      by
    decide
  exact key (Ψ v x)

theorem degLE_litP {d : ℕ} {Ψ : Vertex n → Vertex N}
    (hdeg : ∀ i, DegLE (ZMod 2) d fun v => bitVal (Ψ v i)) (l : Fin N × Bool) :
    DegLE (ZMod 2) d (litP Ψ l) := by
  obtain ⟨x, b⟩ := l
  cases b
  · rw [litP_false, litP_true]; exact (degLE_one d).add (hdeg x)
  · rw [litP_true]; exact hdeg x

/-- **The violation of a definition `z ↔ a ∧ b` by the proxy.** -/
def viol (Ψ : Vertex n → Vertex N) (z : Fin N) (a b : Fin N × Bool) : Vertex n → ZMod 2 :=
  fun v => if Ψ v z = ((Ψ v a.1 == a.2) && (Ψ v b.1 == b.2)) then 0 else 1

/-- **A proxy of degree `d` with violations in the ideal of degree `c`** for the run `E` of the
formula of `G` placed in `N ≥ n` names. -/
structure Proxy (d c : ℕ) (h : n ≤ N) (G : Finset (Pattern n))
    (E : List (Redundancy.ERStep N)) (Ψ : Vertex n → Vertex N) : Prop where
  input : ∀ v j, Ψ v (Fin.castLE h j) = v j
  deg : ∀ i, DegLE (ZMod 2) d fun v => bitVal (Ψ v i)
  defs : ∀ z a b, Redundancy.ERStep.ext z a b ∈ E → viol Ψ z a b ∈ axIdeal G c

theorem viol_of_sol {Ψ : Vertex n → Vertex N} {z : Fin N} {a b : Fin N × Bool}
    {K : Finset (Fin N × Bool)} (hK : K ∈ Clausal.extClauses z a b) {v : Vertex n}
    (hv : ∀ l ∈ K, Ψ v l.1 ≠ l.2) : viol Ψ z a b v = 1 := by
  obtain ⟨x, s⟩ := a
  obtain ⟨y, t⟩ := b
  unfold Clausal.extClauses at hK
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  unfold viol
  rw [if_neg]
  rcases hK with rfl | rfl | rfl
  · have h1 := hv (z, false) (by simp)
    have h2 := hv (x, s) (by simp)
    simp only at h1 h2
    cases hz : Ψ v z <;> cases hx : Ψ v x <;> cases hy : Ψ v y <;> cases s <;> cases t <;>
      simp_all
  · have h1 := hv (z, false) (by simp)
    have h2 := hv (y, t) (by simp)
    simp only at h1 h2
    cases hz : Ψ v z <;> cases hx : Ψ v x <;> cases hy : Ψ v y <;> cases s <;> cases t <;>
      simp_all
  · have h1 := hv (z, true) (by simp)
    have h2 := hv (Redundancy.Lit.neg (x, s)) (by simp)
    have h3 := hv (Redundancy.Lit.neg (y, t)) (by simp)
    simp only [Redundancy.Lit.neg] at h1 h2 h3
    cases hz : Ψ v z <;> cases hx : Ψ v x <;> cases hy : Ψ v y <;> cases s <;> cases t <;>
      simp_all

theorem card_extClauses_le (z : Fin N) (a b : Fin N × Bool) :
    (Clausal.extClauses z a b).card ≤ 3 := Finset.card_le_three

theorem card_le_three_of_mem_extClauses {z : Fin N} {a b : Fin N × Bool}
    {K : Finset (Fin N × Bool)} (hK : K ∈ Clausal.extClauses z a b) : K.card ≤ 3 := by
  unfold Clausal.extClauses at hK
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  rcases hK with rfl | rfl | rfl
  · exact (Finset.card_le_two).trans (by norm_num)
  · exact (Finset.card_le_two).trans (by norm_num)
  · exact Finset.card_le_three

/-- **A definition clause is a null line modulo the ideal.** -/
theorem extClause_null {d c : ℕ} {G : Finset (Pattern n)} {Ψ : Vertex n → Vertex N}
    (hdeg : ∀ i, DegLE (ZMod 2) d fun v => bitVal (Ψ v i)) {z : Fin N} {a b : Fin N × Bool}
    {K : Finset (Fin N × Bool)} (hK : K ∈ Clausal.extClauses z a b)
    (hv : viol Ψ z a b ∈ axIdeal G c) :
    (1 : Vertex n → ZMod 2) ∈ errSpan (clLine Ψ K) (3 * d) ⊔ axIdeal G (c + 3 * d) := by
  set l := clLine Ψ K with hl
  have hld : ∀ g ∈ l, DegLE (ZMod 2) d g := fun g hg => by
    obtain ⟨m, -, rfl⟩ := mem_clLine.mp hg
    exact degLE_litP hdeg m
  have hlen : d * l.length ≤ 3 * d := by
    rw [hl, length_clLine]
    have := card_le_three_of_mem_extClauses hK
    nlinarith
  set pr := (l.map fun g => 1 + g).prod with hpr
  have hX : 1 + pr ∈ errSpan l (3 * d) := errSpan_mono _ hlen (one_add_prod_mem_errSpanR l hld)
  have he : pr = viol Ψ z a b * pr := by
    funext v
    rw [Pi.mul_apply, hpr, prod_one_add]
    split_ifs with hs
    · rw [viol_of_sol hK (sol_clLine.mp hs), one_mul]
    · rw [mul_zero]
  have hY : pr ∈ axIdeal G (c + 3 * d) := by
    rw [he]
    exact axIdeal_mul hv ((degLE_prod_one_add l hld).mono hlen)
  refine Submodule.mem_sup.mpr ⟨1 + pr, hX, pr, hY, ?_⟩
  linear_combination f2_add_self pr

theorem pStepI_mono {r e c : ℕ} {F : Finset (Pattern n)} {L L' : List (PLine n)} {A : PLine n}
    (h : PStepI r e c F L A) (hs : ∀ B ∈ L, B ∈ L') : PStepI r e c F L' A :=
  h.imp (fun h => pStep_mono h hs) id

theorem pCheckedI_append_of {r e c : ℕ} {F : Finset (Pattern n)} {Lp : List (PLine n)}
    (hL : PCheckedI r e c F Lp) :
    ∀ l : List (PLine n), (∀ A ∈ l, (∀ g ∈ A, DegLE (ZMod 2) r g) ∧ PStepI r e c F Lp A) →
      PCheckedI r e c F (l ++ Lp) := by
  intro l
  induction l with
  | nil => exact fun _ => hL
  | cons A l ih =>
    intro h
    obtain ⟨hdeg, hst⟩ := h A List.mem_cons_self
    exact .cons hdeg (pStepI_mono hst fun B hB => List.mem_append_right _ hB)
      (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem _root_.Redundancy.DegreeSize.PChecked.toI {r e c : ℕ} {F : Finset (Pattern n)} {L : List
    (PLine n)}
    (h : PChecked r e F L) : PCheckedI r e c F L := by
  induction h with
  | nil => exact .nil
  | cons hd hs _ ih => exact .cons hd (Or.inl hs) ih

/-- **The replay.** Every clause present after the run, read through the proxy, is in a checked
list grown by at most `faceERSize E` lines. -/
theorem replay {d c : ℕ} {G : Finset (Pattern n)} {Ψ : Vertex n → Vertex N}
    (hdeg : ∀ i, DegLE (ZMod 2) d fun v => bitVal (Ψ v i)) :
    ∀ (E : List (Redundancy.ERStep N)) (Γ : Redundancy.CNF N) (Lp : List (PLine n)),
      Redundancy.ERRefutes Γ E →
      (∀ z a b, Redundancy.ERStep.ext z a b ∈ E → viol Ψ z a b ∈ axIdeal G c) →
      PCheckedI d (3 * d) (c + 3 * d) G Lp → (∀ C ∈ Γ, clLine Ψ C ∈ Lp) →
      ∃ Lp' : List (PLine n), PCheckedI d (3 * d) (c + 3 * d) G Lp' ∧ [] ∈ Lp' ∧
        Lp'.length ≤ Lp.length + Redundancy.erSize E
  | [], Γ, Lp, hE, _, hc, hG => ⟨Lp, hc, by
      have := hG _ hE
      rwa [clLine_empty] at this, by simp [Redundancy.erSize]⟩
  | .line A :: E, Γ, Lp, hE, hdefs, hc, hG => by
    obtain ⟨-, ⟨x, C₀, hC₀, C₁, hC₁, -, -, hA⟩, hrest⟩ := hE
    have hAd : ∀ g ∈ clLine Ψ A, DegLE (ZMod 2) d g := fun g hg => by
      obtain ⟨l, -, rfl⟩ := mem_clLine.mp hg
      exact degLE_litP hdeg l
    have hc' : PCheckedI d (3 * d) (c + 3 * d) G (clLine Ψ A :: Lp) := by
      refine .cons hAd (Or.inl (Or.inr (Or.inr (Or.inr ⟨litP Ψ (x, true), degLE_litP hdeg _,
        clLine Ψ C₀, hG C₀ hC₀, clLine Ψ C₁, hG C₁ hC₁, ?_, ?_⟩)))) hc
      · intro g hg
        obtain ⟨l, hl, rfl⟩ := mem_clLine.mp hg
        by_cases hlx : l = (x, true)
        · exact Or.inl (by rw [hlx])
        · refine Or.inr (litP_mem_clLine ?_)
          rw [hA]
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlx, hl⟩)
      · intro g hg
        obtain ⟨l, hl, rfl⟩ := mem_clLine.mp hg
        by_cases hlx : l = (x, false)
        · exact Or.inl (by rw [hlx, litP_false])
        · refine Or.inr (litP_mem_clLine ?_)
          rw [hA]
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlx, hl⟩)
    obtain ⟨Lp', h1, h2, h3⟩ := replay hdeg E (insert A Γ) _ hrest
      (fun z a b hm => hdefs z a b (List.mem_cons_of_mem _ hm)) hc' (by
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hG C hC))
    refine ⟨Lp', h1, h2, ?_⟩
    simp only [List.length_cons, Redundancy.erSize] at h3 ⊢
    omega
  | .ext z a b :: E, Γ, Lp, hE, hdefs, hc, hG => by
    obtain ⟨-, -, -, -, hrest⟩ := hE
    have hv := hdefs z a b List.mem_cons_self
    set l := (Clausal.extClauses z a b).toList.map (clLine Ψ) with hl
    have hc' : PCheckedI d (3 * d) (c + 3 * d) G (l ++ Lp) := by
      refine pCheckedI_append_of hc l fun A hA => ?_
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hA
      have hK' := Finset.mem_toList.mp hK
      refine ⟨fun g hg => ?_, Or.inr (extClause_null hdeg hK' hv)⟩
      obtain ⟨m, -, rfl⟩ := mem_clLine.mp hg
      exact degLE_litP hdeg m
    obtain ⟨Lp', h1, h2, h3⟩ := replay hdeg E (Γ ∪ Clausal.extClauses z a b) _ hrest
      (fun z a b hm => hdefs z a b (List.mem_cons_of_mem _ hm)) hc' (by
        intro C hC
        rcases Finset.mem_union.mp hC with hC | hC
        · exact List.mem_append_right _ (hG C hC)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨C, Finset.mem_toList.mpr hC, rfl⟩))
    have hl3 : l.length ≤ 3 := by
      rw [hl, List.length_map, Finset.length_toList]
      exact card_extClauses_le z a b
    refine ⟨Lp', h1, h2, ?_⟩
    rw [List.length_append] at h3
    have hs : Redundancy.erSize (Redundancy.ERStep.ext z a b :: E) = Redundancy.erSize E + 3 := rfl
    rw [hs]
    omega

theorem litF_eq_litP {h : n ≤ N} {Ψ : Vertex n → Vertex N}
    (hin : ∀ v j, Ψ v (Fin.castLE h j) = v j) (ib : Fin n × Bool) :
    litF id ib = litP Ψ (Fin.castLE h ib.1, !ib.2) := by
  obtain ⟨x, b⟩ := ib
  funext v
  simp only [litF, litP, id, hin, bitVal]
  have key : ∀ a c : Bool, ((if a = true then (1 : ZMod 2) else 0) + if c = true then 1 else 0) =
      if a = !c then 1 else 0 := by decide
  exact key (v x) b

/-- **The placed axioms**: `2 |G|` lines. -/
theorem init_linesI {d e c : ℕ} (hd : 1 ≤ d) (h : n ≤ N) (G : Finset (Pattern n))
    {Ψ : Vertex n → Vertex N} (hin : ∀ v j, Ψ v (Fin.castLE h j) = v j)
    (hdeg : ∀ i, DegLE (ZMod 2) d fun v => bitVal (Ψ v i)) :
    ∃ Lp : List (PLine n), PCheckedI d e c G Lp ∧
      (∀ C ∈ Redundancy.embed h (Systems.cnfOf G), clLine Ψ C ∈ Lp) ∧ Lp.length = 2 * G.card := by
  classical
  set emb : Finset (Fin n × Bool) → Finset (Fin N × Bool) :=
    fun C => C.image fun l => (Fin.castLE h l.1, l.2) with hemb
  set L0 := G.toList.map fun Q => Q.toXorLine.map hfun with hL0
  have hc0 : PCheckedI d e c G L0 :=
    (pChecked_axioms hd G _ fun P hP => Finset.mem_toList.mp hP).toI
  set l := G.toList.map fun Q => clLine Ψ (emb (Clausal.clauseOf Q)) with hl
  have hc : PCheckedI d e c G (l ++ L0) := by
    refine pCheckedI_append_of hc0 l fun A hA => ?_
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hA
    refine ⟨fun g hg => ?_, Or.inl (Or.inr (Or.inr (Or.inl ⟨Q.toXorLine.map hfun,
      List.mem_map.mpr ⟨Q, hQ, rfl⟩, fun g hg => ?_⟩)))⟩
    · obtain ⟨m, -, rfl⟩ := mem_clLine.mp hg
      exact degLE_litP hdeg m
    · rw [toXorLine_map_hfun] at hg
      obtain ⟨ib, hib, rfl⟩ := mem_litL.mp hg
      rw [litF_eq_litP hin]
      refine mem_errSpan_of_mem e (litP_mem_clLine (Finset.mem_image.mpr
        ⟨(ib.1, !ib.2), ?_, rfl⟩))
      rw [Clausal.mem_clauseOf]
      simpa [Redundancy.Lit.neg] using hib
  refine ⟨l ++ L0, hc, fun C hC => ?_, ?_⟩
  · obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hC'
    exact List.mem_append_left _ (List.mem_map.mpr ⟨Q, Finset.mem_toList.mpr hQ, rfl⟩)
  · simp [hl, hL0]
    omega

/-- **Proxy ER is `Res(PC_d)` with null steps modulo the ideal.** -/
theorem erProxy_pRefutationI {d c : ℕ} (hd : 1 ≤ d) (h : n ≤ N) {G : Finset (Pattern n)}
    {E : List (Redundancy.ERStep N)} {Ψ : Vertex n → Vertex N} (hP : Proxy d c h G E Ψ)
    (hE : Redundancy.ERRefutes (Redundancy.embed h (Systems.cnfOf G)) E) :
    ∃ Lp : List (PLine n), PRefutationI d (3 * d) (c + 3 * d) G Lp ∧
      Lp.length ≤ 2 * G.card + Redundancy.erSize E := by
  obtain ⟨L0, hc0, hG0, hlen0⟩ := init_linesI (e := 3 * d) (c := c + 3 * d) hd h G hP.input hP.deg
  obtain ⟨Lp, hc, hnil, hlen⟩ := replay hP.deg E _ L0 hE hP.defs hc0 hG0
  exact ⟨Lp, ⟨hc, hnil⟩, by omega⟩

end Replay

/-- **Proxy ER from expansion.** -/
theorem RegExp.proxy_size {P N : ℕ} {F : Finset (Pattern (N * 3))} (h : RegExp P N F)
    (hP : 1 ≤ P) {t d c : ℕ} (hd : 1 ≤ d) (h8 : 8 * d ≤ pcDegree P N)
    (hc : 4 * (c + 3 * d) ≤ pcDegree P N) {E : List (Redundancy.ERStep (N * 3 + t))}
    {Ψ : Vertex (N * 3) → Vertex (N * 3 + t)}
    (hE : Redundancy.ERRefutes (Redundancy.embed (Nat.le_add_right _ _) (Systems.cnfOf F)) E)
    (hΨ : Proxy d c (Nat.le_add_right _ _) F E Ψ) :
    Real.exp (((pcDegree P N / (4 * d) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)) ≤
      ((2 * F.card + Redundancy.erSize E : ℕ) : ℝ) := by
  obtain ⟨Lp, hLp, hlen⟩ := erProxy_pRefutationI hd _ hΨ hE
  have hat : Real.exp (((pcDegree P N / (4 * d) : ℕ) : ℝ) *
        (((pcDegree P N / 4 + 1 - d) ^ d : ℕ) : ℝ) / (2 * (((N * 3 : ℕ) : ℝ) + 1) ^ d)) ≤
      ((2 * F.card + Redundancy.erSize E : ℕ) : ℝ) := by
    set D := pcDegree P N with hDdef
    have hX : 4 * (d * (D / (4 * d))) ≤ D := by
      have := Nat.mul_div_le D (4 * d)
      calc 4 * (d * (D / (4 * d))) = 4 * d * (D / (4 * d)) := by ring
        _ ≤ D := this
    generalize hXd : d * (D / (4 * d)) = X at hX
    have hfl := h.not_refutes (ZMod 2) hP (by omega)
    have hpc := pc_size_expI (Kk := D / 4) (t := D / (4 * d)) hfl h.fixed_card hd
      (by omega) (by rw [hXd]; omega) (by rw [hXd]; omega) (by rw [hXd]; omega)
      (by rw [hXd]; omega) hLp
    refine hpc.trans ?_
    exact_mod_cast hlen
  refine le_trans (Real.exp_le_exp.mpr ?_) hat
  have hr' := sparse_ratio_ge (N := N) hP h8
  have h0 : (0 : ℝ) ≤ ((pcDegree P N / (4 * d) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc]
  calc ((pcDegree P N / (4 * d) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)
      = ((pcDegree P N / (4 * d) : ℕ) : ℝ) *
          (1 / (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' h0

/-- The good event for proxy ER. -/
def ProxyGoodF (P N : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ∀ (t d c : ℕ) (E : List (Redundancy.ERStep (N * 3 + t))) (Ψ : Vertex (N * 3) → Vertex (N * 3 +
      t)),
    1 ≤ d → 8 * d ≤ pcDegree P N → 4 * (c + 3 * d) ≤ pcDegree P N →
    Redundancy.ERRefutes (Redundancy.embed (Nat.le_add_right _ _) (Systems.cnfOf F)) E →
    Proxy d c (Nat.le_add_right _ _) F E Ψ →
    Real.exp (((pcDegree P N / (4 * d) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)) ≤
      ((2 * F.card + Redundancy.erSize E : ℕ) : ℝ)

open Regular in
open Classical in
/-- **ER with extension variables of low degree modulo the low-degree ideal needs `exp (Ω(n))`
size on a uniformly random simple regular 3-CNF.** -/
theorem uniform_simpleRegular_proxy_lowerBound {P : ℕ} (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ Counting.SatF F ∅ ∧ ProxyGoodF P N F).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_regExp hP hε] with N hN
  refine ⟨hN.1, hN.2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.unsat, fun t d c E Ψ hd h8 hc hE hΨ =>
      RegExp.proxy_size hF.2 (by omega) hd h8 hc hE hΨ⟩

/-- The falsity indicator of a clause. -/
def clFalse (C : Finset (Fin n × Bool)) : Vertex n → ZMod 2 :=
  fun v => if ∀ l ∈ C, v l.1 ≠ l.2 then 1 else 0

/-- **The low-degree ideal of a CNF**: combinations of `m · [C falsified]`, `C ∈ F`, `m` a product
of at most `c` literals. -/
def clIdeal (F : Finset (Finset (Fin n × Bool))) (c : ℕ) :
    Submodule (ZMod 2) (Vertex n → ZMod 2) :=
  Submodule.span (ZMod 2)
    {x | ∃ C ∈ F, ∃ s : Finset (Fin n × Bool), s.card ≤ c ∧ x = lits (ZMod 2) s * clFalse C}

theorem clFalse_clauseOf (Q : Pattern n) : clFalse (Clausal.clauseOf Q) = lits (ZMod 2) Q.fixed :=
    by
  funext v
  unfold clFalse lits
  congr 1
  apply propext
  constructor
  · intro h ib hib
    obtain ⟨x, b⟩ := ib
    have hl : ((x, !b) : Fin n × Bool) ∈ Clausal.clauseOf Q := by
      rw [Clausal.mem_clauseOf]
      simpa [Redundancy.Lit.neg] using hib
    have := h _ hl
    cases b <;> simpa using this
  · intro h l hl he
    obtain ⟨x, b⟩ := l
    rw [Clausal.mem_clauseOf] at hl
    have := h _ hl
    simp only [Redundancy.Lit.neg] at this he
    rw [he] at this
    cases b <;> simp at this

theorem clIdeal_cnfOf (G : Finset (Pattern n)) (c : ℕ) :
    clIdeal (Systems.cnfOf G) c = axIdeal G c := by
  unfold clIdeal axIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨C, hC, s, hs, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨Q, hQ, s, hs, by rw [clFalse_clauseOf]⟩
  · rintro ⟨Q, hQ, s, hs, rfl⟩
    exact ⟨Clausal.clauseOf Q, Finset.mem_image_of_mem _ hQ, s, hs, by rw [clFalse_clauseOf]⟩

theorem viol_eq_zero_iff {N : ℕ} {Ψ : Vertex n → Vertex N} {z : Fin N} {a b : Fin N × Bool}
    {v : Vertex n} : viol Ψ z a b v = 0 ↔ Ψ v z = ((Ψ v a.1 == a.2) && (Ψ v b.1 == b.2)) := by
  unfold viol
  split_ifs with h <;> simp [h]

section Chain

variable (m : ℕ)

/-- Input `j` (clamped) among the `2 (m + 3)` names. -/
def xi (j : ℕ) : Fin (m + 3 + (m + 3)) := ⟨min j (m + 2), by omega⟩

/-- Extension variable `k` (clamped). -/
def yi (k : ℕ) : Fin (m + 3 + (m + 3)) := ⟨m + 3 + min k (m + 2), by omega⟩

/-- The `k`-th definition: `y₀ ↔ ¬x₀ ∧ ¬x₁`, `y₁ ↔ y₀ ∧ ¬x₂`, `y_{k+1} ↔ y_k ∧ x_{k+2}`. -/
def cstep : ℕ → Redundancy.ERStep (m + 3 + (m + 3))
  | 0 => .ext (yi m 0) (xi m 0, false) (xi m 1, false)
  | k + 1 => .ext (yi m (k + 1)) (yi m k, true) (xi m (k + 2), decide (1 ≤ k))

/-- The first `K + 1` definitions, oldest first. -/
def chain : ℕ → List (Redundancy.ERStep (m + 3 + (m + 3)))
  | 0 => [cstep m 0]
  | k + 1 => chain k ++ [cstep m (k + 1)]

theorem mem_chain {K : ℕ} {s : Redundancy.ERStep (m + 3 + (m + 3))} :
    s ∈ chain m K ↔ ∃ k ≤ K, s = cstep m k := by
  induction K with
  | zero => simp [chain]
  | succ K ih =>
    simp only [chain, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨K + 1, le_rfl, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k (K + 1) with h | h
      · exact Or.inl ⟨k, by omega, rfl⟩
      · exact Or.inr (by rw [show k = K + 1 by omega])

/-- The formula: the one clause `x₀ ∨ x₁ ∨ x₂`. -/
def chainQ : Pattern (m + 3) :=
  Pattern.slice {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} fun _ => false

/-- The proxy: inputs, `y₀` exactly, every later `y_k` the constant `false`. -/
def chainΨ : Vertex (m + 3) → Vertex (m + 3 + (m + 3)) := fun v i =>
  if h : i.val < m + 3 then v ⟨i.val, h⟩
  else if i.val = m + 3 then (!v ⟨0, by omega⟩ && !v ⟨1, by omega⟩) else false

theorem chainΨ_x (v : Vertex (m + 3)) (j : ℕ) (hj : j ≤ m + 2) :
    chainΨ m v (xi m j) = v ⟨j, by omega⟩ := by
  unfold chainΨ xi
  rw [dif_pos (by simp)]
  congr 1
  ext
  simp; omega

theorem chainΨ_y0 (v : Vertex (m + 3)) :
    chainΨ m v (yi m 0) = (!v ⟨0, by omega⟩ && !v ⟨1, by omega⟩) := by
  unfold chainΨ yi
  rw [dif_neg (by simp), if_pos (by simp)]

theorem chainΨ_y (v : Vertex (m + 3)) (k : ℕ) (hk : 1 ≤ k) : chainΨ m v (yi m k) = false := by
  unfold chainΨ yi
  rw [dif_neg (by simp), if_neg (by simp; omega)]

theorem lits_chainQ : lits (ZMod 2) (chainQ m).fixed = fun v =>
    if v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false ∧ v ⟨2, by omega⟩ = false then 1 else 0 :=
        by
  funext v
  unfold lits chainQ Pattern.slice
  congr 1
  apply propext
  simp

theorem chain_proxy :
    Proxy 2 0 (Nat.le_add_right _ _) {chainQ m} (chain m (m + 1)) (chainΨ m) := by
  refine ⟨fun v j => ?_, fun i => ?_, fun z a b hm => ?_⟩
  · unfold chainΨ
    rw [dif_pos (by simp)]
    rfl
  · unfold chainΨ
    by_cases h : i.val < m + 3
    · simp only [dif_pos h]
      have e : (fun v : Vertex (m + 3) => bitVal (v ⟨i.val, h⟩)) =
          lits (ZMod 2) {((⟨i.val, h⟩ : Fin (m + 3)), true)} := by
        funext v
        unfold lits bitVal
        cases hv : v ⟨i.val, h⟩ <;> simp [hv]
      rw [e]
      exact degLE_lits (by simp)
    · simp only [dif_neg h]
      by_cases h' : i.val = m + 3
      · simp only [if_pos h']
        have e : (fun v : Vertex (m + 3) => bitVal (!v ⟨0, by omega⟩ && !v ⟨1, by omega⟩)) =
            lits (ZMod 2) {((⟨0, by omega⟩ : Fin (m + 3)), false), (⟨1, by omega⟩, false)} := by
          funext v
          unfold lits bitVal
          have hiff : (∀ ib ∈ ({((⟨0, by omega⟩ : Fin (m + 3)), false), (⟨1, by omega⟩, false)} :
              Finset (Fin (m + 3) × Bool)), v ib.1 = ib.2) ↔
              (!v ⟨0, by omega⟩ && !v ⟨1, by omega⟩) = true := by simp
          by_cases hc : (!v ⟨0, by omega⟩ && !v ⟨1, by omega⟩) = true
          · rw [if_pos hc, if_pos (hiff.mpr hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]
        rw [e]
        exact degLE_lits (Finset.card_le_two)
      · simp only [if_neg h']
        have e : (fun _ : Vertex (m + 3) => bitVal false) = (0 : Vertex (m + 3) → ZMod 2) := by
          funext v; simp [bitVal]
        rw [e]
        exact DegLE.zero _
  · obtain ⟨k, hk, he⟩ := (mem_chain m).mp hm
    rcases k with _ | k
    · -- `y₀`: exact
      simp only [cstep, Redundancy.ERStep.ext.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have e : viol (chainΨ m) (yi m 0) (xi m 0, false) (xi m 1, false) = 0 := by
        funext v
        rw [Pi.zero_apply, viol_eq_zero_iff, chainΨ_y0, chainΨ_x m v 0 (by omega),
          chainΨ_x m v 1 (by omega)]
        cases v ⟨0, by omega⟩ <;> cases v ⟨1, by omega⟩ <;> rfl
      rw [e]
      exact Submodule.zero_mem _
    rcases k with _ | k
    · -- `y₁`: violated exactly on the clause
      simp only [cstep, Redundancy.ERStep.ext.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have e : viol (chainΨ m) (yi m 1) (yi m 0, true) (xi m 2, decide (1 ≤ 0)) =
          lits (ZMod 2) ∅ * lits (ZMod 2) (chainQ m).fixed := by
        rw [lits_empty, one_mul, lits_chainQ]
        funext v
        unfold viol
        rw [chainΨ_y m v 1 le_rfl, chainΨ_y0, chainΨ_x m v 2 (by omega)]
        cases v ⟨0, by omega⟩ <;> cases v ⟨1, by omega⟩ <;> cases v ⟨2, by omega⟩ <;> rfl
      rw [e]
      exact Submodule.subset_span ⟨chainQ m, Finset.mem_singleton_self _, ∅, by simp, rfl⟩
    · -- later `y`: the proxy `false` is exact
      simp only [cstep, Redundancy.ERStep.ext.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have e : viol (chainΨ m) (yi m (k + 2)) (yi m (k + 1), true)
          (xi m (k + 1 + 2), decide (1 ≤ k + 1)) = 0 := by
        funext v
        rw [Pi.zero_apply, viol_eq_zero_iff, chainΨ_y m v (k + 2) (by omega),
          chainΨ_y m v (k + 1) (by omega)]
        rfl
      rw [e]
      exact Submodule.zero_mem _

/-- The point where the last extension variable is true. -/
def w₀ : Vertex (m + 3) := fun j => decide (3 ≤ j.val)

/-- **In every exact solution, `y_k` is the indicator of `x_j = w₀ j` for `j ≤ k + 1`.** -/
theorem chain_exact (Φ : Vertex (m + 3) → Vertex (m + 3 + (m + 3)))
    (hin : ∀ v j, Φ v (Fin.castLE (Nat.le_add_right _ _) j) = v j)
    (hex : ∀ z a b, Redundancy.ERStep.ext z a b ∈ chain m (m + 1) → viol Φ z a b = 0) :
    ∀ k ≤ m + 1, ∀ v, Φ v (yi m k) = true ↔
      ∀ (j : ℕ) (hj : j < m + 3), j ≤ k + 1 → v ⟨j, hj⟩ = w₀ m ⟨j, hj⟩ := by
  have hx : ∀ v (j : ℕ) (hj : j ≤ m + 2), Φ v (xi m j) = v ⟨j, by omega⟩ := by
    intro v j hj
    have := hin v ⟨j, by omega⟩
    rw [← this]
    congr 1
    ext
    simp [xi]; omega
  intro k
  induction k with
  | zero =>
    intro _ v
    have h0 := congrFun (hex _ _ _ ((mem_chain m).mpr ⟨0, by omega, rfl⟩)) v
    rw [Pi.zero_apply, viol_eq_zero_iff, hx v 0 (by omega), hx v 1 (by omega)] at h0
    rw [h0]
    constructor
    · intro h j hj hj1
      have hv0 : v ⟨0, by omega⟩ = false := by
        cases h' : v ⟨0, by omega⟩ <;> simp_all
      have hv1 : v ⟨1, by omega⟩ = false := by
        cases h' : v ⟨1, by omega⟩ <;> simp_all
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [hv0]; rfl
      · rw [hv1]; rfl
    · intro h
      have h0' := h 0 (by omega) (by omega)
      have h1' := h 1 (by omega) (by omega)
      rw [h0', h1']
      rfl
  | succ k ih =>
    intro hk v
    have h0 := congrFun (hex _ _ _ ((mem_chain m).mpr ⟨k + 1, hk, rfl⟩)) v
    rw [Pi.zero_apply, viol_eq_zero_iff, hx v (k + 2) (by omega)] at h0
    rw [h0]
    have ih' := ih (by omega) v
    have hw : w₀ m ⟨k + 2, by omega⟩ = decide (1 ≤ k) := by
      unfold w₀; simp
    constructor
    · intro h j hj hjk
      have hb : Φ v (yi m k) = true ∧ v ⟨k + 2, by omega⟩ = decide (1 ≤ k) := by
        cases h1 : Φ v (yi m k) <;> cases h2 : v ⟨k + 2, by omega⟩ <;>
          cases h3 : decide (1 ≤ k) <;> simp_all
      rcases Nat.lt_or_ge j (k + 2) with hlt | hge
      · exact ih'.mp hb.1 j hj (by omega)
      · have : j = k + 2 := by omega
        subst this
        rw [hb.2, hw]
    · intro h
      have h1 : Φ v (yi m k) = true := ih'.mpr fun j hj hjk => h j hj (by omega)
      have h2 : v ⟨k + 2, by omega⟩ = decide (1 ≤ k) := by
        rw [← hw]; exact h (k + 2) (by omega) le_rfl
      rw [h1, h2]
      simp

/-- **The last extension variable has degree `m + 3` in every exact solution.** -/
theorem chain_not_deg (Φ : Vertex (m + 3) → Vertex (m + 3 + (m + 3)))
    (hin : ∀ v j, Φ v (Fin.castLE (Nat.le_add_right _ _) j) = v j)
    (hex : ∀ z a b, Redundancy.ERStep.ext z a b ∈ chain m (m + 1) → viol Φ z a b = 0) :
    ¬ DegLE (ZMod 2) (m + 2) (fun v => bitVal (Φ v (yi m (m + 1)))) := by
  have hc := chain_exact m Φ hin hex (m + 1) le_rfl
  have e : (fun v => bitVal (Φ v (yi m (m + 1)))) =
      lits (ZMod 2) (Pattern.slice Finset.univ (w₀ m)).fixed := by
    funext v
    have key : Φ v (yi m (m + 1)) = true ↔ ∀ ib ∈ (Pattern.slice Finset.univ (w₀ m)).fixed,
        v ib.1 = ib.2 := by
      rw [hc v]
      constructor
      · intro h ib hib
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hib
        exact h i.val i.isLt (by omega)
      · intro h j hj _
        exact h _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
    unfold lits bitVal
    by_cases h : Φ v (yi m (m + 1)) = true
    · rw [if_pos h, if_pos (key.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]
  rw [e]
  refine DegreeCover.not_degLE_lits_fixed _ ?_
  rw [HelperDepth.support_slice, Finset.card_univ, Fintype.card_fin]
  omega

/-- **An exact solution exists** (the honest extension values). -/
def chainΦ : Vertex (m + 3) → Vertex (m + 3 + (m + 3)) := fun v i =>
  if h : i.val < m + 3 then v ⟨i.val, h⟩
  else decide (∀ (j : ℕ) (hj : j < m + 3), j ≤ i.val - (m + 3) + 1 → v ⟨j, hj⟩ = w₀ m ⟨j, hj⟩)

theorem chainΦ_input : ∀ v j, chainΦ m v (Fin.castLE (Nat.le_add_right _ _) j) = v j := by
  intro v j
  unfold chainΦ
  rw [dif_pos (by simp)]
  rfl

theorem chainΦ_exact :
    ∀ z a b, Redundancy.ERStep.ext z a b ∈ chain m (m + 1) → viol (chainΦ m) z a b = 0 := by
  intro z a b hm
  obtain ⟨k, hk, he⟩ := (mem_chain m).mp hm
  have hx : ∀ v (j : ℕ) (hj : j ≤ m + 2), chainΦ m v (xi m j) = v ⟨j, by omega⟩ := by
    intro v j hj
    unfold chainΦ xi
    rw [dif_pos (by simp)]
    congr 1
    ext
    simp; omega
  have hy : ∀ v (k : ℕ) (hk : k ≤ m + 2), chainΦ m v (yi m k) =
      decide (∀ (j : ℕ) (hj : j < m + 3), j ≤ k + 1 → v ⟨j, hj⟩ = w₀ m ⟨j, hj⟩) := by
    intro v k hk
    unfold chainΦ yi
    rw [dif_neg (by simp)]
    congr 1
    simp only [show m + 3 + min k (m + 2) - (m + 3) = k by omega]
  funext v
  rw [Pi.zero_apply, viol_eq_zero_iff]
  rcases k with _ | k
  · simp only [cstep, Redundancy.ERStep.ext.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hy v 0 (by omega), hx v 0 (by omega), hx v 1 (by omega)]
    have e : (∀ (j : ℕ) (hj : j < m + 3), j ≤ 0 + 1 → v ⟨j, hj⟩ = w₀ m ⟨j, hj⟩) ↔
        v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false := by
      constructor
      · intro h
        exact ⟨h 0 (by omega) (by omega), h 1 (by omega) (by omega)⟩
      · rintro ⟨h0, h1⟩ j hj hj1
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · rw [h0]; rfl
        · rw [h1]; rfl
    rw [Bool.eq_iff_iff, decide_eq_true_iff, e]
    cases v ⟨0, by omega⟩ <;> cases v ⟨1, by omega⟩ <;> simp
  · simp only [cstep, Redundancy.ERStep.ext.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hy v (k + 1) (by omega), hy v k (by omega), hx v (k + 2) (by omega)]
    have hw : w₀ m ⟨k + 2, by omega⟩ = decide (1 ≤ k) := by
      unfold w₀; simp
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      exact ⟨fun j hj hjk => h j hj (by omega), by rw [← hw]; exact h (k + 2) (by omega) le_rfl⟩
    · rintro ⟨h1, h2⟩ j hj hjk
      rcases Nat.lt_or_ge j (k + 2) with hlt | hge
      · exact h1 j hj (by omega)
      · have : j = k + 2 := by omega
        subst this
        rw [h2, hw]

end Chain

end LowDegreeProxy

end Redundancy
