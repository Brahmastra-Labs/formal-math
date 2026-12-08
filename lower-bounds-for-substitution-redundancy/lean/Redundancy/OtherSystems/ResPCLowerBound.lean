import Redundancy.Models.Regular.RegularOtherSystems
import Redundancy.Systems.Rules

/-!
# Resolution over polynomials of degree `r`

Pang's rules for `Res(PC_r)` over `𝔽₂`, simulated line by line in the library's system, and the
lower bound on the uniformly random simple regular 3-CNF from the degree lower bound
(`uniform_simpleRegular_pcr_size`). Serves the supporting `Res(PC_r)` lower bound (not in the
paper).
-/

namespace Redundancy

namespace ResPC

open Finset Filter DRATNonlin DegreeSize ERDepth SolverCertificates DRATDeg

open Cnf.Sparse (RegExp pcDegree sparse_ratio_ge eventually_layPCDeg_ge)

variable {n : ℕ}

/-- **`Res(PC_r)` from expansion.** -/
theorem RegExp.pcr_size {P N : ℕ} {F : Finset (Pattern (N * 3))} (h : RegExp P N F) (hP : 1 ≤ P)
    (hD3 : 3 ≤ pcDegree P N) {r e : ℕ} (hr : 1 ≤ r) (he : e ≤ 3 * r) (h8 : 8 * r ≤ pcDegree P N)
    {L : List (PLine (N * 3))} (hL : PRefutation r e F L) :
    Real.exp (((pcDegree P N / (4 * r) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)) ≤ L.length := by
  have hat : Real.exp (((pcDegree P N / (4 * r) : ℕ) : ℝ) *
        (((pcDegree P N / 4 + 1 - r) ^ r : ℕ) : ℝ) / (2 * (((N * 3 : ℕ) : ℝ) + 1) ^ r)) ≤
      L.length := by
    set D := pcDegree P N with hDdef
    have hX : 4 * (r * (D / (4 * r))) ≤ D := by
      have := Nat.mul_div_le D (4 * r)
      calc 4 * (r * (D / (4 * r))) = 4 * r * (D / (4 * r)) := by ring
        _ ≤ D := this
    generalize hXd : r * (D / (4 * r)) = X at hX
    have hfl := h.not_refutes (ZMod 2) hP hD3
    exact pc_size_exp (Kk := D / 4) (t := D / (4 * r)) hfl h.fixed_card hr
      (by omega) (by rw [hXd]; omega) (by rw [hXd]; omega) (by rw [hXd]; omega) hL
  refine le_trans (Real.exp_le_exp.mpr ?_) hat
  have hr' := sparse_ratio_ge (N := N) hP h8
  have h0 : (0 : ℝ) ≤ ((pcDegree P N / (4 * r) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc]
  calc ((pcDegree P N / (4 * r) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)
      = ((pcDegree P N / (4 * r) : ℕ) : ℝ) *
          (1 / (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' h0

open Regular in
open Classical in
/-- **`Res(PC_r)` needs `exp (Ω_r(n))` lines on a uniformly random simple regular 3-CNF.** For
`P ≥ 8` and `ε > 0`, eventually in `N`: `fSimpleSet P N` is non-empty and at least a `1 − ε`
fraction of its elements `F` is unsatisfiable and has, for every `r ≥ 1` with `8 r ≤ D` and
every `e ≤ 3 r`, `exp (⌊D/4r⌋ / (2 (8 c_P)^r)) ≤ |L|` for every `PRefutation r e F L`. -/
theorem uniform_simpleRegular_pcr_size {P : ℕ} (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ Counting.SatF F ∅ ∧
          ∀ (r e : ℕ) (L : List (PLine (N * 3))), 1 ≤ r → e ≤ 3 * r → 8 * r ≤ pcDegree P N →
            PRefutation r e F L →
            Real.exp (((pcDegree P N / (4 * r) : ℕ) : ℝ) /
              (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)) ≤ L.length).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_regExp hP hε,
    eventually_layPCDeg_ge (P := P) (by omega) 3] with N hN h3
  refine ⟨hN.1, hN.2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.unsat, fun r e L hr he h8 hL => by
      exact_mod_cast RegExp.pcr_size hF.2 (by omega) h3 hr he h8 hL⟩

/-- **A line of Pang's `Res(PC_r)` over `𝔽₂`**: a finite set of polynomials (functions on the
cube), read as the disjunction of the equations `h = 0`. -/
abbrev SLine (n : ℕ) := Finset (Vertex n → ZMod 2)

/-- **The equation of a literal**: `ℓ = (x, b)` is true iff `x = b`, iff this polynomial is `0`. -/
def litEqP (l : Fin n × Bool) : Vertex n → ZMod 2 := fun v => if v l.1 = l.2 then 0 else 1

/-- **One step of Pang's system** (of arXiv:2610.00837, over `𝔽₂`, conclusions weakened). -/
def SStep (F : Finset (Finset (Fin n × Bool))) (earlier : List (SLine n)) (H : SLine n) : Prop :=
  (∃ x : Fin n, litEqP (x, false) ∈ H ∧ litEqP (x, true) ∈ H) ∨
  (0 : Vertex n → ZMod 2) ∈ H ∨
  (∃ C ∈ F, C.image litEqP ⊆ H) ∨
  (∃ H₀ ∈ earlier, ∀ h ∈ H₀, h = 1 ∨ h ∈ H) ∨
  (∃ H₀ ∈ earlier, ∃ H₁ ∈ earlier, ∃ f ∈ H₀, ∃ g ∈ H₁, ∃ α β : ZMod 2,
    insert (α • f + β • g) (H₀.erase f ∪ H₁.erase g) ⊆ H) ∨
  (∃ H₀ ∈ earlier, ∃ f ∈ H₀, ∃ g : Vertex n → ZMod 2, insert (f * g) (H₀.erase f) ⊆ H)

/-- **A derivation** in Pang's `Res(PC_r)`, newest line first; every polynomial has degree
`≤ r`. -/
inductive SDeriv (r : ℕ) (F : Finset (Finset (Fin n × Bool))) : List (SLine n) → Prop where
  | nil : SDeriv r F []
  | cons {H : SLine n} {L : List (SLine n)} : (∀ h ∈ H, DegLE (ZMod 2) r h) → SStep F L H →
      SDeriv r F L → SDeriv r F (H :: L)

/-- **A refutation**: a derivation containing the empty line. -/
def SRefutes (r : ℕ) (F : Finset (Finset (Fin n × Bool))) (L : List (SLine n)) : Prop :=
  SDeriv r F L ∧ ∅ ∈ L

theorem SDeriv.deg {r : ℕ} {F : Finset (Finset (Fin n × Bool))} {L : List (SLine n)}
    (h : SDeriv r F L) : ∀ H ∈ L, ∀ h ∈ H, DegLE (ZMod 2) r h := by
  induction h with
  | nil => intro H hH; simp at hH
  | cons hd _ _ ih =>
    intro H hH
    rcases List.mem_cons.mp hH with rfl | hH
    exacts [hd, ih H hH]

/-- **The `PRefutation` line of a syntactic line**: `h = 0` becomes the polynomial `1 + h`. -/
noncomputable def sLine (H : SLine n) : PLine n := H.toList.map fun h => 1 + h

theorem mem_sLine {H : SLine n} {g : Vertex n → ZMod 2} : g ∈ sLine H ↔ ∃ h ∈ H, 1 + h = g := by
  simp [sLine, List.mem_map, Finset.mem_toList]

theorem one_add_mem_sLine {H : SLine n} {h : Vertex n → ZMod 2} (hh : h ∈ H) :
    1 + h ∈ sLine H := mem_sLine.mpr ⟨h, hh, rfl⟩

theorem sLine_empty : sLine (∅ : SLine n) = [] := by simp [sLine]

theorem sLine_deg {r : ℕ} {H : SLine n} (hH : ∀ h ∈ H, DegLE (ZMod 2) r h) :
    ∀ g ∈ sLine H, DegLE (ZMod 2) r g := by
  intro g hg
  obtain ⟨h, hh, rfl⟩ := mem_sLine.mp hg
  exact (degLE_one r).add (hH h hh)

theorem litEqP_add (x : Fin n) : litEqP (x, false) + litEqP (x, true) = 1 := by
  funext v
  simp only [litEqP, Pi.add_apply, Pi.one_apply]
  cases h : v x <;> simp

theorem litF_eq_litEqP (ib : Fin n × Bool) :
    litF id ib = 1 + litEqP ((ib.1, !ib.2) : Fin n × Bool) := by
  obtain ⟨x, b⟩ := ib
  funext v
  simp only [litF, litEqP, id, Pi.add_apply, Pi.one_apply, bitVal]
  have key : ∀ a c : Bool, ((if a = true then (1 : ZMod 2) else 0) + if c = true then 1 else 0) =
      1 + if a = !c then 0 else 1 := by decide
  exact key (v x) b

theorem f2_mult_identity (f g : Vertex n → ZMod 2) : 1 + f = (1 + f) * (1 + f * g) := by
  linear_combination (-g) * f2_mul_self f - f2_add_self (f * g)

/-- **Pang's rules in `PRefutation r r`**, at most two lines per syntactic line. -/
theorem SDeriv.sim {r : ℕ} (hr : 1 ≤ r) {G : Finset (Pattern n)} {L : List (SLine n)}
    (h : SDeriv r (Systems.cnfOf G) L) :
    ∃ Lp : List (PLine n), PChecked r r G Lp ∧ (∀ H ∈ L, sLine H ∈ Lp) ∧
      Lp.length ≤ 2 * L.length := by
  classical
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @cons H L hdeg hs hL ih =>
    obtain ⟨Lp, hc, hmem, hlen⟩ := ih
    have hLdeg := hL.deg
    have hHd := sLine_deg hdeg
    -- one new line from a `PStep`
    have one : PStep r r G Lp (sLine H) →
        ∃ Lp' : List (PLine n), PChecked r r G Lp' ∧ (∀ H' ∈ H :: L, sLine H' ∈ Lp') ∧
          Lp'.length ≤ 2 * (H :: L).length := fun hst =>
      ⟨sLine H :: Lp, .cons hHd hst hc, fun H' hH' => by
        rcases List.mem_cons.mp hH' with rfl | hH'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem H' hH'),
        by simp only [List.length_cons]; omega⟩
    -- weakening from an earlier line
    have weak : ∀ H₀ ∈ L, (∀ g ∈ sLine H₀, g ∈ errSpan (sLine H) r) →
        ∃ Lp' : List (PLine n), PChecked r r G Lp' ∧ (∀ H' ∈ H :: L, sLine H' ∈ Lp') ∧
          Lp'.length ≤ 2 * (H :: L).length := fun H₀ hH₀ hw =>
      one (Or.inr (Or.inr (Or.inl ⟨sLine H₀, hmem H₀ hH₀, hw⟩)))
    -- the null rule
    have null : (1 : Vertex n → ZMod 2) ∈ errSpan (sLine H) r →
        ∃ Lp' : List (PLine n), PChecked r r G Lp' ∧ (∀ H' ∈ H :: L, sLine H' ∈ Lp') ∧
          Lp'.length ≤ 2 * (H :: L).length := fun h1 => one (Or.inr (Or.inl h1))
    have zeroCase : (0 : Vertex n → ZMod 2) ∈ H →
        (1 : Vertex n → ZMod 2) ∈ errSpan (sLine H) r := fun h0 => by
      have := mem_errSpan_of_mem r (one_add_mem_sLine h0)
      rwa [add_zero] at this
    rcases hs with ⟨x, hx0, hx1⟩ | h0 | ⟨C, hC, hCH⟩ | ⟨H₀, hH₀, hw⟩ |
      ⟨H₀, hH₀, H₁, hH₁, f, hf, g, hg, α, β, hsub⟩ | ⟨H₀, hH₀, f, hf, g, hsub⟩
    · -- Boolean axiom
      refine null ?_
      have h1 := Submodule.add_mem _ (mem_errSpan_of_mem r (one_add_mem_sLine hx0))
        (mem_errSpan_of_mem r (one_add_mem_sLine hx1))
      have e : (1 + litEqP (x, false)) + (1 + litEqP (x, true)) = (1 : Vertex n → ZMod 2) := by
        linear_combination f2_add_self (1 : Vertex n → ZMod 2) + litEqP_add x
      rwa [e] at h1
    · exact null (zeroCase h0)
    · -- a clause of the formula: the axiom of its face, then weakening
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hC
      have hc1 : PChecked r r G (Q.toXorLine.map hfun :: Lp) := by
        refine .cons (fun g hg => ?_) (Or.inl ⟨Q, hQ, rfl⟩) hc
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
        exact (degLE_hfun e).mono hr
      refine ⟨sLine H :: Q.toXorLine.map hfun :: Lp,
        .cons hHd (Or.inr (Or.inr (Or.inl ⟨_, List.mem_cons_self, fun g hg => ?_⟩))) hc1,
        fun H' hH' => ?_, by simp only [List.length_cons]; omega⟩
      · rw [toXorLine_map_hfun] at hg
        obtain ⟨ib, hib, rfl⟩ := mem_litL.mp hg
        rw [litF_eq_litEqP]
        refine mem_errSpan_of_mem r (one_add_mem_sLine (hCH (Finset.mem_image.mpr
          ⟨(ib.1, !ib.2), ?_, rfl⟩)))
        rw [Clausal.mem_clauseOf]
        simpa [Redundancy.Lit.neg] using hib
      · rcases List.mem_cons.mp hH' with rfl | hH'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem H' hH'))
    · -- weakening, contraction, deletion of `1 = 0`
      refine weak H₀ hH₀ fun g' hg' => ?_
      obtain ⟨h', hh', rfl⟩ := mem_sLine.mp hg'
      rcases hw h' hh' with rfl | hin
      · rw [f2_add_self]; exact Submodule.zero_mem _
      · exact mem_errSpan_of_mem r (one_add_mem_sLine hin)
    · -- linear combination
      have hfd : DegLE (ZMod 2) r f := hLdeg H₀ hH₀ f hf
      have side : ∀ (K : SLine n) (k : Vertex n → ZMod 2), K.erase k ⊆ H → ∀ h' ∈ K, h' ≠ k →
          1 + h' ∈ sLine H := fun K k hK h' hh' hne =>
        one_add_mem_sLine (hK (Finset.mem_erase.mpr ⟨hne, hh'⟩))
      have hs0 : H₀.erase f ⊆ H := fun x hx =>
        hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
      have hs1 : H₁.erase g ⊆ H := fun x hx =>
        hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
      have hnew : α • f + β • g ∈ H := hsub (Finset.mem_insert_self _ _)
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 α with rfl | rfl <;> rcases h01 β with rfl | rfl
      · -- `0 = 0`
        refine null (zeroCase ?_)
        simpa using hnew
      · -- `g`
        have hg' : g ∈ H := by simpa using hnew
        refine weak H₁ hH₁ fun g' hg'' => ?_
        obtain ⟨h', hh', rfl⟩ := mem_sLine.mp hg''
        by_cases hne : h' = g
        · subst hne; exact mem_errSpan_of_mem r (one_add_mem_sLine hg')
        · exact mem_errSpan_of_mem r (side H₁ g hs1 h' hh' hne)
      · -- `f`
        have hf' : f ∈ H := by simpa using hnew
        refine weak H₀ hH₀ fun g' hg'' => ?_
        obtain ⟨h', hh', rfl⟩ := mem_sLine.mp hg''
        by_cases hne : h' = f
        · subst hne; exact mem_errSpan_of_mem r (one_add_mem_sLine hf')
        · exact mem_errSpan_of_mem r (side H₀ f hs0 h' hh' hne)
      · -- `f + g`: weaken `B ∨ (g = 0)` to `C ∨ (f = 1)`, then res on `f`
        have hfg : f + g ∈ H := by simpa using hnew
        set M : PLine n := f :: sLine H with hM
        have hMd : ∀ g' ∈ M, DegLE (ZMod 2) r g' := by
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          exacts [hfd, hHd g' hg']
        have hc1 : PChecked r r G (M :: Lp) := by
          refine .cons hMd (Or.inr (Or.inr (Or.inl ⟨sLine H₁, hmem H₁ hH₁, fun g' hg'' => ?_⟩))) hc
          obtain ⟨h', hh', rfl⟩ := mem_sLine.mp hg''
          by_cases hne : h' = g
          · subst hne
            have e : 1 + h' = (1 + (f + h')) + f := by
              linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self f
            rw [e]
            exact Submodule.add_mem _
              (mem_errSpan_of_mem r (List.mem_cons_of_mem _ (one_add_mem_sLine hfg)))
              (mem_errSpan_of_mem r List.mem_cons_self)
          · exact mem_errSpan_of_mem r (List.mem_cons_of_mem _ (side H₁ g hs1 h' hh' hne))
        refine ⟨sLine H :: M :: Lp, .cons hHd (Or.inr (Or.inr (Or.inr
          ⟨f, hfd, M, List.mem_cons_self, sLine H₀,
            List.mem_cons_of_mem _ (hmem H₀ hH₀), fun g' hg' => ?_, fun g' hg' => ?_⟩))) hc1,
          fun H' hH' => ?_, by simp only [List.length_cons]; omega⟩
        · rcases List.mem_cons.mp hg' with rfl | hg'
          · exact Or.inl rfl
          · exact Or.inr hg'
        · obtain ⟨h', hh', rfl⟩ := mem_sLine.mp hg'
          by_cases hne : h' = f
          · subst hne; exact Or.inl rfl
          · exact Or.inr (side H₀ f hs0 h' hh' hne)
        · rcases List.mem_cons.mp hH' with rfl | hH'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem H' hH'))
    · -- multiplication
      have hfd : DegLE (ZMod 2) r f := hLdeg H₀ hH₀ f hf
      have hfg : f * g ∈ H := hsub (Finset.mem_insert_self _ _)
      refine weak H₀ hH₀ fun g' hg'' => ?_
      obtain ⟨h', hh', rfl⟩ := mem_sLine.mp hg''
      by_cases hne : h' = f
      · subst hne
        rw [f2_mult_identity h' g]
        exact Submodule.subset_span ⟨1 + h' * g, one_add_mem_sLine hfg, 1 + h',
          (degLE_one r).add hfd, rfl⟩
      · exact mem_errSpan_of_mem r (one_add_mem_sLine
          (hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hh'⟩))))

/-- **A syntactic refutation is a `PRefutation r r`** with at most twice the lines. -/
theorem SRefutes.pRefutation {r : ℕ} (hr : 1 ≤ r) {G : Finset (Pattern n)} {L : List (SLine n)}
    (h : SRefutes r (Systems.cnfOf G) L) :
    ∃ Lp : List (PLine n), PRefutation r r G Lp ∧ Lp.length ≤ 2 * L.length := by
  obtain ⟨Lp, hc, hmem, hlen⟩ := h.1.sim hr
  have := hmem ∅ h.2
  rw [sLine_empty] at this
  exact ⟨Lp, ⟨hc, this⟩, hlen⟩

end ResPC

end Redundancy
