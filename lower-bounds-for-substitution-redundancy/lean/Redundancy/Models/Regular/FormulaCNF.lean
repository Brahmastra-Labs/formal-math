import Redundancy.Models.Regular.ConfigurationSign
import Redundancy.Models.Regular.FormulaLowerBound
import Redundancy.Models.Regular.FormulaGirth

/-!
# Simple regular 3-CNF formulas as sets of clauses

The uniformly random simple regular 3-CNF as a set of clauses, the girth characterisation, and the
clause count. Serves Appendix A.
-/

/-! ## Simple regular 3-CNFs as sets of clauses

`SimpleRegularCNF P N G`, for a set `G` of clauses on `3N` variables: every
clause has three literals, every literal lies in exactly `P` clauses, any `1 ≤ j ≤ 4` clauses
read at least `2j + 1` variables. It is `FSimple` read through `cnfOf`
(`simpleRegularCNF_cnfOf`).

* `simpleRegularSet P N`: the finite set of these formulas; `mem_simpleRegularSet`.
* **`simpleRegularCNF_iff_berge`**: the definition says: three literals on three distinct
  variables per clause, every literal in exactly `P` clauses, no Berge cycle of length 2, 3, 4.
* `SimpleRegularCNF.card_eq`: exactly `2PN` clauses. `simpleRegularSet_nonempty`.
* **`card_cfgCNF_fibre`**: in the configuration model (a sample is a bijection from the `6PN`
  slots to the `6PN` literal copies, `cfgCNF ω` its formula, clause `t` being the set of the
  three literals at its corners), every simple regular `G` is the formula of exactly
  `(2PN)! · 6^(2PN) · (P!)^(6N)` samples. -/

namespace Redundancy.Systems

open Clausal Redundancy.XorRigidity Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse Redundancy.Cnf.Critical.Sparse
open Regular Redundancy.Cnf.Girth Redundancy.RandomXor
open Finset Filter RandomClauses.FixedClauseThreshold

variable {n P N : ℕ}

/-! ### Definitions -/

/-- **A simple `2P`-regular sign-balanced 3-CNF on `3N` variables**: three literals per
clause, every literal in exactly `P` clauses, any `1 ≤ j ≤ 4` clauses on at least `2j + 1`
variables. -/
def SimpleRegularCNF (P N : ℕ) (G : CNF (N * 3)) : Prop :=
  (∀ C ∈ G, C.card = 3) ∧
  (∀ l : Lit (N * 3), (G.filter fun C => l ∈ C).card = P) ∧
  ∀ E ⊆ G, E.Nonempty → E.card ≤ 4 → 2 * E.card + 1 ≤ (E.biUnion cvars).card

theorem cvars_clauseOf_support (Q : Pattern n) : cvars (clauseOf Q) = Q.support :=
  cvars_clauseOf Q

theorem card_clauseOf (Q : Pattern n) : (clauseOf Q).card = Q.fixed.card := by
  have hinj : Function.Injective (Lit.neg (n := n)) := fun a b h => by
    rw [← Clausal.neg_neg a, h, Clausal.neg_neg]
  exact Finset.card_image_of_injective _ hinj

theorem cnfOf_injective : Function.Injective (cnfOf (n := n)) := fun F F' h => by
  rw [← pats_cnfOf F, h, pats_cnfOf]

theorem card_filter_cnfOf (F : Finset (Pattern n)) (l : Lit n) :
    ((cnfOf F).filter fun C => l ∈ C).card = (F.filter fun Q => l.neg ∈ Q.fixed).card := by
  unfold cnfOf
  rw [filter_image, card_image_of_injective _ clauseOf_injective]
  congr 1
  refine filter_congr fun Q _ => ?_
  exact mem_clauseOf

/-- **`SimpleRegularCNF` is `FSimple` read through `cnfOf`.** -/
theorem simpleRegularCNF_cnfOf {F : Finset (Pattern (N * 3))} :
    SimpleRegularCNF P N (cnfOf F) ↔ FSimple P N F := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun Q hQ => ?_, fun l => ?_, fun E hE hne h4 => ?_⟩
    · rw [← card_clauseOf]
      exact h1 _ (mem_image_of_mem _ hQ)
    · have := h2 (Lit.neg l)
      rw [card_filter_cnfOf, Clausal.neg_neg] at this
      exact this
    · have := h3 (E.image clauseOf) (image_subset_image hE) (hne.image _)
        (by rw [card_image_of_injective _ clauseOf_injective]; exact h4)
      rw [card_image_of_injective _ clauseOf_injective, image_biUnion] at this
      rw [biUnion_congr rfl fun Q _ => (cvars_clauseOf_support Q).symm]
      exact this
  · intro h
    refine ⟨fun C hC => ?_, fun l => ?_, fun E hE hne h4 => ?_⟩
    · obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hC
      rw [card_clauseOf]
      exact h.width3 Q hQ
    · rw [card_filter_cnfOf]
      exact h.reg l.neg
    · obtain ⟨E', hE', rfl⟩ := subset_image_iff.mp hE
      rw [card_image_of_injective _ clauseOf_injective, image_biUnion,
        biUnion_congr rfl fun Q _ => cvars_clauseOf_support Q]
      refine h.girth E' hE' ?_ ?_
      · exact image_nonempty.mp hne
      · rw [card_image_of_injective _ clauseOf_injective] at h4
        exact h4

theorem SimpleRegularCNF.cvars_card {G : CNF (N * 3)} (h : SimpleRegularCNF P N G)
    {C : Clause (N * 3)} (hC : C ∈ G) : (cvars C).card = 3 := by
  have h1 := h.2.2 {C} (singleton_subset_iff.mpr hC) (singleton_nonempty C) (by simp)
  rw [card_singleton, singleton_biUnion] at h1
  have h2 : (cvars C).card ≤ C.card := card_image_le
  have h3 := h.1 C hC
  omega

theorem SimpleRegularCNF.not_tautology {G : CNF (N * 3)} (h : SimpleRegularCNF P N G) :
    ∀ C ∈ G, ¬ Taut C := by
  rintro C hC ⟨x, h1, h2⟩
  have hinj : Set.InjOn Prod.fst (C : Set (Lit (N * 3))) :=
    card_image_iff.mp ((h.cvars_card hC).trans (h.1 C hC).symm)
  have := hinj h1 h2 rfl
  simp at this

/-- A simple regular CNF is `cnfOf` of a simple regular set of faces. -/
theorem SimpleRegularCNF.fSimple {G : CNF (N * 3)} (h : SimpleRegularCNF P N G) :
    FSimple P N (pats G) ∧ cnfOf (pats G) = G := by
  have e := cnfOf_pats h.not_tautology
  refine ⟨simpleRegularCNF_cnfOf.mp ?_, e⟩
  rw [e]
  exact h

/-- **The simple regular 3-CNFs** on `3N` variables: a finite set. -/
noncomputable def simpleRegularSet (P N : ℕ) : Finset (CNF (N * 3)) :=
  (fSimpleSet P N).image cnfOf

theorem mem_simpleRegularSet {G : CNF (N * 3)} :
    G ∈ simpleRegularSet P N ↔ SimpleRegularCNF P N G := by
  unfold simpleRegularSet
  rw [mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact simpleRegularCNF_cnfOf.mpr (mem_fSimpleSet.mp hF)
  · intro h
    exact ⟨pats G, mem_fSimpleSet.mpr h.fSimple.1, h.fSimple.2⟩

theorem card_simpleRegularSet : (simpleRegularSet P N).card = (fSimpleSet P N).card :=
  card_image_of_injective _ cnfOf_injective

/-- **A simple regular 3-CNF has exactly `2PN` clauses**: clause density `2P/3`. -/
theorem SimpleRegularCNF.card_eq {G : CNF (N * 3)} (h : SimpleRegularCNF P N G) :
    G.card = 2 * P * N := by
  rw [← h.fSimple.2]
  unfold cnfOf
  rw [card_image_of_injective _ clauseOf_injective]
  exact h.fSimple.1.card_eq

/-- **Simple regular 3-CNFs exist** once `768 · 8^12 · P^4 ≤ 3N`. -/
theorem simpleRegularSet_nonempty (hP : 1 ≤ P) (hbig : 768 * P ^ 4 * 8 ^ 12 ≤ N * 3) :
    (simpleRegularSet P N).Nonempty :=
  (fSimpleSet_nonempty hP hbig).image _

/-- **The exact graph-theoretic content.** A set of clauses is a simple regular 3-CNF if and
only if every clause has three literals on three distinct variables, every literal lies in
exactly `P` clauses, and the hypergraph of variable sets has no Berge cycle of length 2, 3 or
4 (the clause–variable incidence graph has girth at least 10). -/
theorem simpleRegularCNF_iff_berge {G : CNF (N * 3)} :
    SimpleRegularCNF P N G ↔ (∀ C ∈ G, C.card = 3 ∧ (cvars C).card = 3) ∧
      (∀ l : Lit (N * 3), (G.filter fun C => l ∈ C).card = P) ∧
      ∀ k, 2 ≤ k → k ≤ 4 → ¬ Cnf.Girth.BergeCycle cvars G k := by
  constructor
  · intro h
    exact ⟨fun C hC => ⟨h.1 C hC, h.cvars_card hC⟩, h.2.1,
      (girth_iff fun C hC => h.cvars_card hC).mp h.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun C hC => (h1 C hC).1, h2, (girth_iff fun C hC => (h1 C hC).2).mpr h3⟩

/-! ### The configuration model, clause form -/

/-- Clause `t` of a sample: the three literals at its corners. -/
def cfgClauseCNF (ω : CSample P N) (t : Fin (2 * P * N)) : Clause (N * 3) :=
  univ.image fun c : Fin 3 => ((ω (t, c)).1, (ω (t, c)).2.1)

/-- **The formula of a sample of the configuration model**: all `2PN` clauses. -/
def cfgCNF (ω : CSample P N) : CNF (N * 3) := univ.image (cfgClauseCNF ω)

/-- The sign flip of all literal copies. -/
def cflip (ω : CSample P N) : CSample P N := ctwS ω fun _ _ => true

theorem cvars_cfgClauseCNF (ω : CSample P N) (t : Fin (2 * P * N)) :
    cvars (cfgClauseCNF ω t) = crv ω t := by
  unfold cvars cfgClauseCNF crv
  rw [image_image]
  rfl

theorem cSimple_cflip {ω : CSample P N} : CSimple (cflip ω) ↔ CSimple ω := by
  unfold CSimple cflip
  rw [cdeleted_ctwS]

theorem clauseOf_cclause_cflip {ω : CSample P N} (hs : CSimple ω) (t : Fin (2 * P * N)) :
    clauseOf (cclause (cflip ω) t) = cfgClauseCNF ω t := by
  ext ⟨x, b⟩
  rw [mem_clauseOf, mem_fixed_cclause_iff (cSimple_cflip.mpr hs)]
  simp only [cfgClauseCNF, mem_image, mem_univ, true_and, Prod.mk.injEq, Lit.neg]
  refine exists_congr fun c => ?_
  have h1 : cvar (cflip ω) t c = (ω (t, c)).1 := rfl
  have h2 : csgn (cflip ω) t c = xor (ω (t, c)).2.1 true := rfl
  rw [h1, h2, Bool.xor_true]
  constructor
  · rintro ⟨e1, e2⟩
    exact ⟨e1, by simpa using e2⟩
  · rintro ⟨e1, e2⟩
    exact ⟨e1, by rw [e2]⟩

theorem cnfOf_cfgRaw_cflip {ω : CSample P N} (hs : CSimple ω) :
    cnfOf (cfgRaw (cflip ω)) = cfgCNF ω := by
  ext C
  simp only [cnfOf, cfgCNF, mem_image, mem_cfgRaw, mem_univ, true_and]
  constructor
  · rintro ⟨Q, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (clauseOf_cclause_cflip hs t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, clauseOf_cclause_cflip hs t⟩

/-- **A sample whose formula is simple regular is simple.** -/
theorem cSimple_of_cfgCNF {ω : CSample P N} (h : SimpleRegularCNF P N (cfgCNF ω)) :
    CSimple ω := by
  have hinj : Set.InjOn (cfgClauseCNF ω) (univ : Finset (Fin (2 * P * N))) := by
    refine card_image_iff.mp ?_
    rw [card_univ, Fintype.card_fin]
    exact h.card_eq
  rw [cSimple_iff]
  rintro E ⟨hne, h4, hE⟩
  have hc : (E.image (cfgClauseCNF ω)).card = E.card :=
    card_image_of_injOn fun a _ b _ hab => hinj (mem_coe.mpr (mem_univ a))
      (mem_coe.mpr (mem_univ b)) hab
  have hg := h.2.2 (E.image (cfgClauseCNF ω))
    (fun C hC => by
      obtain ⟨t, -, rfl⟩ := mem_image.mp hC
      exact mem_image_of_mem _ (mem_univ t))
    (hne.image _) (by rw [hc]; exact h4)
  rw [hc, image_biUnion, biUnion_congr rfl fun t _ => cvars_cfgClauseCNF ω t] at hg
  omega

open Classical in
/-- **The fibres of the configuration model.** Every simple regular 3-CNF `G` is the formula
of exactly `(2PN)! · 6^(2PN) · (P!)^(6N)` samples. Hence the configuration model conditioned
on its formula being simple regular (equivalently, on the sample having no short
configuration) is the uniform distribution on `simpleRegularSet P N`. -/
theorem card_cfgCNF_fibre {G : CNF (N * 3)} (h : SimpleRegularCNF P N G) :
    (univ.filter fun ω : CSample P N => cfgCNF ω = G).card =
      (2 * P * N).factorial * 6 ^ (2 * P * N) * P.factorial ^ (N * 3 * 2) := by
  rw [← card_configuration_fibre h.fSimple.1]
  have hiff : ∀ ω : CSample P N, cfgCNF ω = G ↔
      CSimple (ctwEquiv (fun _ _ => true) ω) ∧
        cfgRaw (ctwEquiv (fun _ _ => true) ω) = pats G := by
    intro ω
    show cfgCNF ω = G ↔ CSimple (cflip ω) ∧ cfgRaw (cflip ω) = pats G
    constructor
    · intro e
      have hs : CSimple ω := cSimple_of_cfgCNF (by rw [e]; exact h)
      refine ⟨cSimple_cflip.mpr hs, ?_⟩
      rw [← pats_cnfOf (cfgRaw (cflip ω)), cnfOf_cfgRaw_cflip hs, e]
    · rintro ⟨hs, e⟩
      rw [← cnfOf_cfgRaw_cflip (cSimple_cflip.mp hs), e]
      exact h.fSimple.2
  rw [filter_congr fun ω _ => hiff ω]
  exact Redundancy.PoolBound.card_filter_equiv (ctwEquiv fun _ _ => true)
    (fun ω : CSample P N => CSimple ω ∧ cfgRaw ω = pats G)

/-! ### The lower bounds -/

/-- **All the lower bounds for a CNF `G` at exponent `b`**: a 3-CNF in which every variable occurs,
unsatisfiable, refutable in each of BC⁻ … SR⁻, with `NoDelLowerBound`, `DerivedDelLowerBound` and
`RegLowerBoundCNF`. -/
def CNFGood (b : ℕ) (G : CNF n) : Prop :=
  (∀ C ∈ G, C.card = 3) ∧
  (∀ x, Occurs G x) ∧
  (∀ v : Fin n → Bool, ∃ C ∈ G, ¬ Satisfies v C) ∧
  (∀ R : Rule, ∃ L : List (Clause n), Refutation R G L) ∧
  NoDelLowerBound G b ∧ DerivedDelLowerBound G b ∧ RegLowerBoundCNF G b

end Redundancy.Systems
