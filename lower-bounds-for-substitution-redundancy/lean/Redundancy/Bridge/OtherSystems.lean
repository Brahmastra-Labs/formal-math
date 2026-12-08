import Redundancy.Bridge.Main
import Redundancy.Bridge.XorUpperBounds
import Redundancy.Models.Regular.RegularOtherSystems

/-!
# Proposition 11: other proof systems

The statements `Random3XorUpperBounds` (Proposition 11(a)), the bounded extended resolution lower
bound of Proposition 11(b), and three supporting lower bounds that are not in the paper (dag-like
Res(⊕), RAT over Res(⊕), semantic `ΣΠΣ`-PC), from the library. The systems of
`Definitions/OtherSystems.lean` and `Definitions/ExtendedResolution.lean` are translated step by
step into the library's systems, and the three measures of extension variables (support,
`𝔽₂`-degree, depth) are shown to agree on both sides.
-/

namespace Redundancy

open Finset

open Classical in
/-- **Proposition 11(a).** From `Systems.random3Xor_upperBounds_whp`. -/
theorem Bridge.random3Xor_upperBounds : Random3XorUpperBounds := by
  intro ε hε
  filter_upwards [Systems.random3Xor_upperBounds_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : XorSample (2 ^ 30 * M) =>
        Systems.XorSampleLowerBounds (2 ^ 30 * M)
          (2 ^ 30 * M * 3 / RandomXor.prBs RandomXor.lpK) ω ∧
        Systems.XorSampleEasy (2 ^ 30 * M) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr (card_le_card fun ω hω => mem_filter.mpr
    ⟨mem_univ _, fun rhs m e hu => ?_⟩))
  obtain ⟨⟨N, h, E, hE, hs⟩, hL, hR, -⟩ := (mem_filter.mp hω).2.2 rhs m e hu
  exact ⟨⟨N, h, E, hE, hs⟩, hL, hR⟩

/-! ### Supporting (not in the paper): dag-like Res(⊕) -/

section ResLin

open SolverCertificates

variable {n : ℕ}

/-- A linear equation of `Definitions/OtherSystems.lean` as the library's equation of its
negation (`Clausal.oppEq` undoes it). -/
noncomputable def xeq (f : LinEq n) : XorEq n :=
  ⟨fun i => if i ∈ f.vars then 1 else 0, bitVal (!f.rhs)⟩

theorem oppEq_xeq (f : LinEq n) : Clausal.oppEq (xeq f) = f := by
  classical
  obtain ⟨s, r⟩ := f
  have h1 : (univ.filter fun i => (if i ∈ s then (1 : ZMod 2) else 0) = 1) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  have h2 : (!decide (bitVal (!r) = 1)) = r := by cases r <;> decide
  unfold Clausal.oppEq xeq
  simp only [h1, h2]

theorem oppEq_injective : Function.Injective (Clausal.oppEq (n := n)) := by
  classical
  intro e e' h
  obtain ⟨c, r⟩ := e
  obtain ⟨c', r'⟩ := e'
  unfold Clausal.oppEq at h
  simp only [LinEq.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hc : c = c' := by
    funext i
    have := congrArg (i ∈ ·) h1
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    have key : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
    exact key _ _ this
  have hr : r = r' := by
    have key : ∀ a b : ZMod 2, (!decide (a = 1)) = !decide (b = 1) → a = b := by decide
    exact key _ _ h2
  rw [hc, hr]

theorem xeq_holds (f : LinEq n) (v : Fin n → Bool) : (xeq f).Holds v ↔ ¬ f.Holds v := by
  have := Clausal.oppEq_holds (xeq f) v
  rw [oppEq_xeq] at this
  tauto

theorem xeq_neg (f : LinEq n) : xeq f.neg = (xeq f).flip :=
  oppEq_injective (by rw [Clausal.oppEq_flip, oppEq_xeq, oppEq_xeq])

/-- A linear clause as the library's line: the conjunction of the negated equations. -/
noncomputable def trLine (C : LinClause n) : XorLine n := C.toList.map xeq

theorem mem_trLine {C : LinClause n} {g : XorEq n} : g ∈ trLine C ↔ ∃ f ∈ C, xeq f = g := by
  simp [trLine]

theorem sol_trLine (C : LinClause n) (v : Fin n → Bool) :
    (trLine C).Sol v ↔ ¬ LinSatisfies v C := by
  unfold XorLine.Sol LinSatisfies
  constructor
  · rintro h ⟨f, hf, hv⟩
    exact (xeq_holds f v).mp (h _ (mem_trLine.mpr ⟨f, hf, rfl⟩)) hv
  · intro h g hg
    obtain ⟨f, hf, rfl⟩ := mem_trLine.mp hg
    exact (xeq_holds f v).mpr fun hv => h ⟨f, hf, hv⟩

theorem trLine_empty : trLine (∅ : LinClause n) = [] := by simp [trLine]

/-- **A dag-like Res(⊕) derivation is a library derivation** with at most twice as many lines
(an axiom is the library's axiom line followed by a weakening). -/
theorem xorChecked_of_resLin {G : Finset (Pattern n)} {L : List (LinClause n)}
    (h : ResLinDerivation (Systems.cnfOf G) L) :
    ∃ L' : List (XorLine n), XorChecked G L' ∧ L'.length ≤ 2 * L.length ∧
      ∀ C ∈ L, trLine C ∈ L' := by
  classical
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, by simp⟩
  | @cons C L hs _ ih =>
    obtain ⟨L', h1, h2, h3⟩ := ih
    rcases hs with ⟨D, hD, rfl⟩ | ⟨C₀, hC₀, hw⟩ | ⟨e, C₀, hC₀, C₁, hC₁, he0, he1, hs0, hs1⟩
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hD
      refine ⟨trLine ((Clausal.clauseOf P).image litEq) :: P.toXorLine :: L',
        .cons (Or.inr (Or.inl ⟨P.toXorLine, List.mem_cons_self, fun v hv => ?_⟩))
          (.cons (Or.inl ⟨P, hP, rfl⟩) h1), by simp; omega, fun B hB => ?_⟩
      · rw [sol_trLine, ← Clausal.lineOf_toXorLine, Clausal.linSatisfies_lineOf] at hv
        exact not_not.mp hv
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h3 B hB))
    · refine ⟨trLine C :: L', .cons (Or.inr (Or.inl ⟨trLine C₀, h3 C₀ hC₀, fun v hv => ?_⟩)) h1,
        by simp; omega, fun B hB => ?_⟩
      · rw [sol_trLine] at hv ⊢
        exact fun hs => hv (hw v hs)
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h3 B hB)
    · refine ⟨trLine C :: L', .cons (Or.inr (Or.inr ⟨xeq e, trLine C₀, h3 C₀ hC₀, trLine C₁,
        h3 C₁ hC₁, mem_trLine.mpr ⟨e, he0, rfl⟩, ?_, ?_, ?_⟩)) h1, by simp; omega,
        fun B hB => ?_⟩
      · exact mem_trLine.mpr ⟨e.neg, he1, xeq_neg e⟩
      · intro g hg
        obtain ⟨f, hf, rfl⟩ := mem_trLine.mp hg
        by_cases hfe : f = e
        · exact Or.inl (hfe ▸ rfl)
        · exact Or.inr (mem_trLine.mpr ⟨f, hs0 (mem_erase.mpr ⟨hfe, hf⟩), rfl⟩)
      · intro g hg
        obtain ⟨f, hf, rfl⟩ := mem_trLine.mp hg
        by_cases hfe : f = e.neg
        · exact Or.inl (hfe ▸ xeq_neg e)
        · exact Or.inr (mem_trLine.mpr ⟨f, hs1 (mem_erase.mpr ⟨hfe, hf⟩), rfl⟩)
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h3 B hB)

theorem xorRefutation_of_resLin {G : Finset (Pattern n)} {L : List (LinClause n)}
    (h : ResLinRefutes (Systems.cnfOf G) L) :
    ∃ L' : List (XorLine n), XorRefutation G L' ∧ L'.length ≤ 2 * L.length := by
  obtain ⟨L', h1, h2, h3⟩ := xorChecked_of_resLin h.1
  have := h3 _ h.2
  rw [trLine_empty] at this
  exact ⟨L', ⟨h1, this⟩, h2⟩

/-- A face covers exactly the assignments falsifying its clause. -/
theorem covers_iff_not_satisfies (Q : Pattern n) (v : Fin n → Bool) :
    Q.Covers v ↔ ¬ Satisfies v (Clausal.clauseOf Q) := by
  unfold Pattern.Covers Satisfies
  constructor
  · rintro h ⟨l, hl, hv⟩
    have := h _ (Clausal.mem_clauseOf.mp hl)
    obtain ⟨x, b⟩ := l
    simp only [Lit.neg] at this hv
    rw [hv] at this
    cases b <;> simp at this
  · intro h ib hib
    by_contra hne
    refine h ⟨(ib.1, !ib.2), Clausal.mem_clauseOf.mpr (by simpa [Lit.neg] using hib), ?_⟩
    simp only
    revert hne
    cases v ib.1 <;> cases ib.2 <;> simp

/-! ### RAT over Res(⊕) -/

open BCXor in
theorem cov_of_linCov {G : Finset (Pattern n)} {L : List (LinClause n)} {L' : List (XorLine n)}
    (h3 : ∀ C ∈ L, trLine C ∈ L') {S : (Fin n → Bool) → Prop} {S' : Vertex n → Prop}
    (hS : ∀ v, S' v → S v) (h : LinCov (Systems.cnfOf G) L S) : Cov G L' S' := by
  rcases h with h | ⟨B, hB | ⟨D, hD, rfl⟩, hv⟩
  · exact Or.inl fun v hv => h v (hS v hv)
  · exact Or.inr ⟨trLine B, Or.inl (h3 B hB), fun v hv' =>
      (sol_trLine B v).mpr (hv v (hS v hv'))⟩
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp hD
    refine Or.inr ⟨P.toXorLine, Or.inr ⟨P, hP, rfl⟩, fun v hv' => ?_⟩
    have := hv v (hS v hv')
    rw [← Clausal.lineOf_toXorLine, Clausal.linSatisfies_lineOf] at this
    exact not_not.mp this

open BCXor in
/-- **A derivation in RAT over Res(⊕) is a library derivation** with at most twice as many
lines; every library line is the translation of a line or the line of a clause. -/
theorem bcXorChecked_of_ratResLin {G : Finset (Pattern n)} {L : List (LinClause n)}
    (h : RatResLinDerivation (Systems.cnfOf G) L) :
    ∃ L' : List (XorLine n), BCXorChecked G L' ∧ L'.length ≤ 2 * L.length ∧
      (∀ C ∈ L, trLine C ∈ L') ∧
      ∀ B ∈ L', (∃ D ∈ L, B = trLine D) ∨ ∃ P ∈ G, B = P.toXorLine := by
  classical
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, by simp, by simp⟩
  | @step C L hs _ ih =>
    obtain ⟨L', h1, h2, h3, h4⟩ := ih
    have h4' : ∀ B ∈ L', (∃ D ∈ C :: L, B = trLine D) ∨ ∃ P ∈ G, B = P.toXorLine :=
      fun B hB => (h4 B hB).imp_left fun ⟨D, hD, e⟩ => ⟨D, List.mem_cons_of_mem _ hD, e⟩
    rcases hs with ⟨D, hD, rfl⟩ | ⟨C₀, hC₀, hw⟩ | ⟨e, C₀, hC₀, C₁, hC₁, he0, he1, hs0, hs1⟩
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hD
      refine ⟨trLine ((Clausal.clauseOf P).image litEq) :: P.toXorLine :: L',
        .step (Or.inr (Or.inl ⟨P.toXorLine, List.mem_cons_self, fun v hv => ?_⟩))
          (.step (Or.inl ⟨P, hP, rfl⟩) h1), by simp; omega, fun B hB => ?_, fun B hB => ?_⟩
      · rw [sol_trLine, ← Clausal.lineOf_toXorLine, Clausal.linSatisfies_lineOf] at hv
        exact not_not.mp hv
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h3 B hB))
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inr ⟨P, hP, rfl⟩
        · exact h4' B hB
    · refine ⟨trLine C :: L', .step (Or.inr (Or.inl ⟨trLine C₀, h3 C₀ hC₀, fun v hv => ?_⟩)) h1,
        by simp; omega, fun B hB => ?_, fun B hB => ?_⟩
      · rw [sol_trLine] at hv ⊢
        exact fun hs => hv (hw v hs)
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h3 B hB)
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
        · exact h4' B hB
    · refine ⟨trLine C :: L', .step (Or.inr (Or.inr ⟨xeq e, trLine C₀, h3 C₀ hC₀, trLine C₁,
        h3 C₁ hC₁, mem_trLine.mpr ⟨e, he0, rfl⟩, ?_, ?_, ?_⟩)) h1, by simp; omega,
        fun B hB => ?_, fun B hB => ?_⟩
      · exact mem_trLine.mpr ⟨e.neg, he1, xeq_neg e⟩
      · intro g hg
        obtain ⟨f, hf, rfl⟩ := mem_trLine.mp hg
        by_cases hfe : f = e
        · exact Or.inl (hfe ▸ rfl)
        · exact Or.inr (mem_trLine.mpr ⟨f, hs0 (mem_erase.mpr ⟨hfe, hf⟩), rfl⟩)
      · intro g hg
        obtain ⟨f, hf, rfl⟩ := mem_trLine.mp hg
        by_cases hfe : f = e.neg
        · exact Or.inl (hfe ▸ xeq_neg e)
        · exact Or.inr (mem_trLine.mpr ⟨f, hs1 (mem_erase.mpr ⟨hfe, hf⟩), rfl⟩)
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h3 B hB)
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
        · exact h4' B hB
  | @rat C L hr _ ih =>
    obtain ⟨L', h1, h2, h3, h4⟩ := ih
    obtain ⟨x, g, c1, c2, c3⟩ := hr
    refine ⟨trLine C :: L', .rat ⟨x, g, ?_, fun Q hQ => ?_, fun D' hD' => ?_⟩ h1,
      by simp; omega, fun B hB => ?_, fun B hB => ?_⟩
    · exact cov_of_linCov h3 (fun v hv =>
        ⟨(sol_trLine C v).mp hv.1, (sol_trLine C (litApp x g v)).mp hv.2⟩) c1
    · exact cov_of_linCov h3 (fun v hv => ⟨(sol_trLine C v).mp hv.1,
        (covers_iff_not_satisfies Q (litApp x g v)).mp hv.2⟩)
        (c2 _ (mem_image_of_mem _ hQ))
    · rcases h4 D' hD' with ⟨D, hD, rfl⟩ | ⟨P, hP, rfl⟩
      · exact cov_of_linCov h3 (fun v hv => ⟨(sol_trLine C v).mp hv.1,
          (sol_trLine D (litApp x g v)).mp hv.2⟩) (c3 D hD)
      · exact cov_of_linCov h3 (fun v hv => ⟨(sol_trLine C v).mp hv.1,
          (covers_iff_not_satisfies P (litApp x g v)).mp
            ((P.sol_toXorLine _).mp hv.2)⟩) (c2 _ (mem_image_of_mem _ hP))
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h3 B hB)
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
      · exact (h4 B hB).imp_left fun ⟨D, hD, e⟩ => ⟨D, List.mem_cons_of_mem _ hD, e⟩

/-! ### Semantic `ΣΠΣ`-PC -/

theorem linEq_neg_holds (f : LinEq n) (v : Fin n → Bool) : f.neg.Holds v ↔ ¬ f.Holds v := by
  obtain ⟨s, r⟩ := f
  unfold LinEq.neg LinEq.Holds
  cases r <;> simp

/-- A linear equation as the library's equation with the same solutions. -/
noncomputable def yeq (f : LinEq n) : XorEq n := xeq f.neg

theorem yeq_holds (f : LinEq n) (v : Fin n → Bool) : (yeq f).Holds v ↔ f.Holds v := by
  rw [yeq, xeq_holds, linEq_neg_holds, not_not]

/-- A product term as the library's term. -/
noncomputable def trTerm (A : PCTerm n) : XorLine n := A.map yeq

theorem termFn_trTerm (A : PCTerm n) : DepthThreePC.termFn (trTerm A) = A.eval := by
  classical
  funext v
  rw [DepthThreePC.termFn_apply]
  unfold PCTerm.eval
  have : (trTerm A).Sol v ↔ ∀ e ∈ A, e.Holds v := by
    unfold XorLine.Sol trTerm
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, yeq_holds]
  simp only [this]

/-- A line as the library's line. -/
noncomputable def trPC (P : PCLine n) : DepthThreePC.SPSLine n := P.map trTerm

theorem lineFn_trPC (P : PCLine n) : DepthThreePC.lineFn (trPC P) = P.eval := by
  funext v
  induction P with
  | nil => simp [DepthThreePC.lineFn, trPC, PCLine.eval]
  | cons A P ih =>
    simp only [DepthThreePC.lineFn, trPC, PCLine.eval, List.map_cons, List.sum_cons, Pi.add_apply,
      termFn_trTerm] at ih ⊢
    rw [ih]

theorem lits_eq_clauseIndicator (Q : Pattern n) :
    DRATNonlin.lits (ZMod 2) Q.fixed = clauseIndicator (Clausal.clauseOf Q) := by
  classical
  funext v
  unfold DRATNonlin.lits clauseIndicator
  have := covers_iff_not_satisfies Q v
  unfold Pattern.Covers at this
  by_cases h : ∀ ib ∈ Q.fixed, v ib.1 = ib.2
  · rw [if_pos h, if_neg (this.mp h)]
  · rw [if_neg h, if_pos (not_not.mp (mt this.mpr h))]

theorem spsChecked_of_pc {G : Finset (Pattern n)} {π : List (PCLine n)}
    (h : PCDerivation (Systems.cnfOf G) π) :
    DepthThreePC.SPSChecked (DRATNonlin.faceAx (ZMod 2) G) (π.map trPC) := by
  induction h with
  | nil => exact .nil
  | @cons P π hs _ ih =>
    refine .cons ?_ ih
    rcases hs with ⟨C, hC, he⟩ | ⟨P₀, h0, P₁, h1, hv⟩
    · obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hC
      exact Or.inl ⟨Q, hQ, by rw [lineFn_trPC, he, lits_eq_clauseIndicator]⟩
    · refine Or.inr ⟨trPC P₀, List.mem_map_of_mem h0, trPC P₁, List.mem_map_of_mem h1,
        fun v a b => ?_⟩
      rw [lineFn_trPC] at a b ⊢
      exact hv v a b

theorem size_map_trPC (π : List (PCLine n)) : DepthThreePC.size (π.map trPC) = pcSize π := by
  unfold DepthThreePC.size DepthThreePC.terms pcSize trPC
  rw [← List.map_flatten, List.map_map]
  congr 3
  exact List.map_congr_left fun A _ => termFn_trTerm A

end ResLin

open Classical in
/-- **Supporting (not in the paper): dag-like Res(⊕).** From
`Regular.randomRegular3Cnf_resLin_lowerBound`. -/
theorem Bridge.randomRegular3Cnf_resLinLowerBound : RandomRegular3CnfResLinLowerBound := by
  intro P hP ε hε
  filter_upwards [Regular.randomRegular3Cnf_resLin_lowerBound hP hε]
    with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨_, Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF₀)⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  have hle : ((Regular.fSimpleSet P N).filter fun F =>
      ¬ Counting.SatF F ∅ ∧ ∀ L : List (XorLine (N * 3)), XorRefutation F L →
        Real.exp (Cnf.Sparse.xorLineRate P * N) ≤ L.length).card ≤
      (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ L, ResLinRefutes F L → Real.exp (resLinRate P * N) ≤ 2 * L.length).card := by
    rw [← card_image_of_injective _ Systems.cnfOf_injective]
    refine card_le_card fun G hG => ?_
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hG
    obtain ⟨hF1, hu, hL⟩ := mem_filter.mp hF
    refine mem_filter.mpr ⟨mem_univ _,
      Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF1),
      Systems.unsat_cnfOf_of_not_satF hu, fun L hL' => ?_⟩
    obtain ⟨L', h1, h2⟩ := xorRefutation_of_resLin hL'
    exact (hL L' h1).trans (by exact_mod_cast h2)
  exact_mod_cast hle

open Classical in
/-- **Supporting (not in the paper): RAT over Res(⊕).** From
`Regular.randomRegular3Cnf_ratResLin_lowerBound`. -/
theorem Bridge.randomRegular3Cnf_ratResLinLowerBound : RandomRegular3CnfRatResLinLowerBound := by
  obtain ⟨c, hc, hlib⟩ := Regular.randomRegular3Cnf_ratResLin_lowerBound
  refine ⟨c, hc, fun P hP ε hε => ?_⟩
  filter_upwards [hlib P hP ε hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨_, Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF₀)⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  have hle : ((Regular.fSimpleSet P N).filter fun F =>
      ¬ Counting.SatF F ∅ ∧ ∀ L : List (XorLine (N * 3)), BCXor.BCXorRefutation F L →
        2 ^ (Cnf.Sparse.bxD P N ^ 2 / (c * (N * 3))) ≤
          3 * 2 ^ Cnf.Sparse.bxW P * L.length).card ≤
      (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ L, RatResLinRefutes F L → 2 ^ (ratResLinDegree P N ^ 2 / (c * (N * 3))) ≤
          6 * 2 ^ (1 + 3 * (2 * P)) * L.length).card := by
    rw [← card_image_of_injective _ Systems.cnfOf_injective]
    refine card_le_card fun G hG => ?_
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hG
    obtain ⟨hF1, hu, hL⟩ := mem_filter.mp hF
    refine mem_filter.mpr ⟨mem_univ _,
      Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF1),
      Systems.unsat_cnfOf_of_not_satF hu, fun L hL' => ?_⟩
    obtain ⟨L', h1, h2, h3, -⟩ := bcXorChecked_of_ratResLin hL'.1
    have := hL L' ⟨h1, by simpa [trLine_empty] using h3 _ hL'.2⟩
    calc 2 ^ (ratResLinDegree P N ^ 2 / (c * (N * 3)))
        = 2 ^ (Cnf.Sparse.bxD P N ^ 2 / (c * (N * 3))) := rfl
      _ ≤ 3 * 2 ^ Cnf.Sparse.bxW P * L'.length := this
      _ ≤ 3 * 2 ^ Cnf.Sparse.bxW P * (2 * L.length) := Nat.mul_le_mul_left _ h2
      _ = 6 * 2 ^ (1 + 3 * (2 * P)) * L.length := by
        unfold Cnf.Sparse.bxW
        ring
  exact_mod_cast hle

open Classical in
/-- **Supporting (not in the paper): semantic `ΣΠΣ`-PC.** From
`Regular.randomRegular3Cnf_depthThreePC_lowerBound`. -/
theorem Bridge.randomRegular3Cnf_pcLowerBound : RandomRegular3CnfPCLowerBound := by
  intro P hP ε hε
  filter_upwards [Regular.randomRegular3Cnf_depthThreePC_lowerBound
    hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨_, Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF₀)⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  have hle : ((Regular.fSimpleSet P N).filter fun F =>
      ¬ Counting.SatF F ∅ ∧ ∀ π : List (DepthThreePC.SPSLine (N * 3)),
        DepthThreePC.SPSRefutation (DRATNonlin.faceAx (ZMod 2) F) π →
          2 ^ (N / Cnf.Sparse.spsLayE P) ≤ DepthThreePC.size π).card ≤
      (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ π, PCRefutes F π → 2 ^ (N / pcRate P) ≤ pcSize π).card := by
    rw [← card_image_of_injective _ Systems.cnfOf_injective]
    refine card_le_card fun G hG => ?_
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hG
    obtain ⟨hF1, hu, hL⟩ := mem_filter.mp hF
    refine mem_filter.mpr ⟨mem_univ _,
      Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF1),
      Systems.unsat_cnfOf_of_not_satF hu, fun π hπ => ?_⟩
    obtain ⟨P₁, hP₁, he⟩ := hπ.2
    have := hL (π.map trPC) ⟨spsChecked_of_pc hπ.1,
      ⟨trPC P₁, List.mem_map_of_mem hP₁, by rw [lineFn_trPC, he]; rfl⟩⟩
    rwa [size_map_trPC] at this
  exact_mod_cast hle

/-! ### Proposition 11(b): extended resolution with restricted extension variables

A refutation of `Definitions/ExtendedResolution.lean` is translated into the library's extended
resolution on faces by `Clausal.ER.erChecked_of_textbook`, which keeps the definitions in order
(`faceExts L = clauseExts E`). The three measures depend only on this list of definitions, so
they agree on the two sides. -/

section BoundedER

open Clausal.ER LocalER HelperDepth ERDepth ERDegree DRATNonlin SolverCertificates

variable {m : ℕ}

/-- The supports computed from a list of definitions. -/
def supportOfDefs : List (Fin m × Fin m × Fin m × (Bool → Bool → Bool)) →
    (Fin m → Finset (Fin m)) → Fin m → Finset (Fin m)
  | [], c => c
  | (z, a, b, _) :: X, c => supportOfDefs X (Function.update c z (c a ∪ c b))

/-- The depths computed from a list of definitions. -/
def depthOfDefs : List (Fin m × Fin m × Fin m × (Bool → Bool → Bool)) →
    (Fin m → ℕ) → Fin m → ℕ
  | [], δ => δ
  | (z, a, b, _) :: X, δ => depthOfDefs X (Function.update δ z (max (δ a) (δ b) + 1))

/-- The values computed from a list of definitions. -/
def valueOfDefs : List (Fin m × Fin m × Fin m × (Bool → Bool → Bool)) →
    (Fin m → Bool) → Fin m → Bool
  | [], u => u
  | (z, a, b, g) :: X, u => valueOfDefs X (Function.update u z (g (u a) (u b)))

theorem erConeFrom_eq : ∀ (L : List (FaceERStep m)) (c : Fin m → Finset (Fin m)),
    erConeFrom L c = supportOfDefs (faceExts L) c
  | [], _ => rfl
  | .sieve _ :: L, c => erConeFrom_eq L c
  | .extend _ _ _ _ :: L, _ => erConeFrom_eq L _

theorem extSupportFrom_eq : ∀ (E : List (ERStep m)) (c : Fin m → Finset (Fin m)),
    extSupportFrom E c = supportOfDefs (clauseExts E) c
  | [], _ => rfl
  | .line _ :: E, c => extSupportFrom_eq E c
  | .ext _ _ _ :: E, _ => extSupportFrom_eq E _

theorem depthFold_eq : ∀ (L : List (FaceERStep m)) (δ : Fin m → ℕ),
    L.foldl FaceERStep.depthAfter δ = depthOfDefs (faceExts L) δ
  | [], _ => rfl
  | .sieve _ :: L, δ => depthFold_eq L δ
  | .extend _ _ _ _ :: L, _ => depthFold_eq L _

theorem extDepthFrom_eq : ∀ (E : List (ERStep m)) (δ : Fin m → ℕ),
    extDepthFrom E δ = depthOfDefs (clauseExts E) δ
  | [], _ => rfl
  | .line _ :: E, δ => extDepthFrom_eq E δ
  | .ext _ _ _ :: E, _ => extDepthFrom_eq E _

theorem mapAfter_eq {n : ℕ} : ∀ (L : List (FaceERStep m)) (Φ : Vertex n → Vertex m) (v : Vertex n),
    mapAfter Φ L v = valueOfDefs (faceExts L) (Φ v)
  | [], _, _ => rfl
  | .sieve _ :: L, Φ, v => mapAfter_eq L Φ v
  | .extend _ _ _ _ :: L, _, v => mapAfter_eq L _ v

theorem extValueFrom_eq : ∀ (E : List (ERStep m)) (u : Fin m → Bool),
    extValueFrom E u = valueOfDefs (clauseExts E) u
  | [], _ => rfl
  | .line _ :: E, u => extValueFrom_eq E u
  | .ext _ _ _ :: E, _ => extValueFrom_eq E _

theorem initMap_cubeEmb {n : ℕ} (h : n ≤ m) (v : Vertex n) :
    initMap (cubeEmb h) v = padFalse v := by
  funext x
  unfold initMap padFalse
  by_cases hx : (x : ℕ) < n
  · rw [dif_pos hx]
    have e : x = cubeEmb h ⟨x, hx⟩ := Fin.ext rfl
    conv_lhs => rw [e]
    exact (cubeEmb h).injective.extend_apply _ _ _
  · rw [dif_neg hx, Function.extend_apply']
    rintro ⟨y, rfl⟩
    exact hx y.isLt

/-- **The transfer for one formula.** -/
theorem boundedER_of_good {P N : ℕ} {F : Finset (Pattern (N * 3))}
    (hloc : Cnf.Sparse.ERLocalGoodF P N F) (hdeg : Cnf.Sparse.ERDegGoodF P N F)
    (hdep : Cnf.Sparse.ERDepthGoodF P N F) {s M : ℕ} (h : N * 3 ≤ M) (E : List (ERStep M))
    (hs : 1 ≤ s) (hD : 8 * s ≤ boundedERDegree P N)
    (hE : ERRefutes (embed h (Systems.cnfOf F)) E)
    (hcond : ExtSupportAtMost s E ∨ ExtDegreeAtMost s (N * 3) E ∨
      ∃ k, s = 2 ^ k ∧ ExtDepthAtMost k E) :
    Real.exp (((boundedERDegree P N / (4 * s) : ℕ) : ℝ) / (2 * (boundedERBase P : ℝ) ^ s)) ≤
      2 * (Systems.cnfOf F).card + 2 * erSize E := by
  have hnt : ∀ C ∈ embed h (Systems.cnfOf F), ¬ Taut C := by
    rw [Systems.embed_cnfOf]
    exact Systems.not_tautology_cnfOf _
  obtain ⟨L, hL, he, hlen, hx⟩ := erChecked_of_textbook E _ _ hnt
    (fun C hC => ⟨C, hC, subset_rfl⟩) (fun B hB l hl => ⟨B, hB, l, hl, rfl⟩) hE
  rw [Systems.embed_cnfOf, Systems.pats_cnfOf] at hL he
  have hR : FaceERRefutes (F.image (Pattern.lift (cubeEmb h))) L := ⟨hL, he⟩
  have hD' : 8 * s ≤ Cnf.Sparse.pcDegree P N := hD
  have hcard : (Systems.cnfOf F).card = F.card :=
    card_image_of_injective _ Clausal.clauseOf_injective
  have key : Real.exp (((Cnf.Sparse.pcDegree P N / (4 * s) : ℕ) : ℝ) /
      (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ s)) ≤
        ((2 * F.card + faceERSize L : ℕ) : ℝ) := by
    rcases hcond with hsup | hdg | ⟨k, rfl, hk⟩
    · refine hloc s M (cubeEmb h) L hs hD' hR fun x => ?_
      have := hsup x
      rwa [extSupport, extSupportFrom_eq, ← hx, ← erConeFrom_eq] at this
    · refine hdeg s M (cubeEmb h) L hs hD' hR fun i => ?_
      have hfun : coordG (mapAfter (initMap (cubeEmb h)) L) i =
          fun v : Fin (N * 3) → Bool => if extValueFrom E (padFalse v) i then 1 else 0 := by
        funext v
        rw [coordG, mapAfter_eq, initMap_cubeEmb, hx, ← extValueFrom_eq, bitVal]
      rw [hfun]
      exact hdg i
    · refine hdep k M (cubeEmb h) L hD' hR fun x => ?_
      have := hk x
      rwa [extDepth, extDepthFrom_eq, ← hx, ← depthFold_eq] at this
  rw [hcard]
  refine key.trans ?_
  push_cast
  have : (faceERSize L : ℝ) ≤ 2 * erSize E := by exact_mod_cast hlen
  linarith

end BoundedER

open Classical in
/-- **Proposition 11(b).** From `Regular.randomRegular3Cnf_boundedER_lowerBound`. -/
theorem Bridge.randomRegular3Cnf_boundedERLowerBound : RandomRegular3CnfBoundedERLowerBound := by
  intro P hP ε hε
  filter_upwards [Regular.randomRegular3Cnf_boundedER_lowerBound hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨_, Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF₀)⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  have hle : ((Regular.fSimpleSet P N).filter fun F => ¬ Counting.SatF F ∅ ∧
      Cnf.Sparse.ERLocalGoodF P N F ∧ Cnf.Sparse.ERDegGoodF P N F ∧
        Cnf.Sparse.ERDepthGoodF P N F).card ≤
      (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ (s M : ℕ) (h : N * 3 ≤ M) (E : List (ERStep M)), 1 ≤ s →
          8 * s ≤ boundedERDegree P N → ERRefutes (embed h F) E →
          (ExtSupportAtMost s E ∨ ExtDegreeAtMost s (N * 3) E ∨
            ∃ k, s = 2 ^ k ∧ ExtDepthAtMost k E) →
          Real.exp (((boundedERDegree P N / (4 * s) : ℕ) : ℝ) /
              (2 * (boundedERBase P : ℝ) ^ s)) ≤
            2 * F.card + 2 * erSize E).card := by
    rw [← card_image_of_injective _ Systems.cnfOf_injective]
    refine card_le_card fun G hG => ?_
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hG
    obtain ⟨hF1, hu, hloc, hdeg, hdep⟩ := mem_filter.mp hF
    exact mem_filter.mpr ⟨mem_univ _,
      Systems.mem_simpleRegularSet.mp (mem_image_of_mem _ hF1),
      Systems.unsat_cnfOf_of_not_satF hu,
      fun s M h E hs hD hE hcond => boundedER_of_good hloc hdeg hdep h E hs hD hE hcond⟩
  exact_mod_cast hle

end Redundancy
