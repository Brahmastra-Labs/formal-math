import Redundancy.Models.Regular.ResidualUnsat
import Redundancy.Models.Regular.ConfigurationSimple

/-!
# Counting satisfiable residual formulas

A first-moment bound on the number of configurations whose residual formula, after deleting the
clauses that meet some small set of variables, is satisfiable. Serves the discussion after
Theorem 4.
-/

namespace Redundancy

namespace Regular

open Cnf Cnf.Critical Cnf.Critical.Sparse

open Counting Finset RandomClauses.FixedClauseThreshold Filter

variable {P N : ℕ}

/-- The literal copies which are both outside a released variable set `U` and
falsified by a corner `v`. -/
def residualBadSet (U : Finset (Fin (N * 3))) (v : Vertex (N * 3)) :
    Finset (CPoint P N) :=
  univ.filter fun q => q.1 ∉ U ∧ q.2.1 = v q.1

/-- Exactly one of the two signs of every variable outside `U` is marked, and
there are `P` copies of that sign. -/
theorem card_residualBadSet (U : Finset (Fin (N * 3))) (v : Vertex (N * 3)) :
    (residualBadSet (P := P) U v).card = P * (N * 3 - U.card) := by
  have h : residualBadSet (P := P) U v =
      ((univ \ U) ×ˢ (univ : Finset (Fin P))).image fun p => (p.1, v p.1, p.2) := by
    ext q
    rcases q with ⟨⟨x, b⟩, i⟩
    simp [residualBadSet]
    intro hxU
    constructor
    · intro hi
      exact ⟨i.2, Prod.ext hi.symm rfl⟩
    · rintro ⟨j, hj⟩
      have hfst := congrArg Prod.fst hj
      exact hfst.symm
  rw [h, card_image_of_injective _ (fun p q hpq => by
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2.2), card_product, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin, card_univ, Fintype.card_fin]
  ring

/-- The pattern of residual-falsified slots.  It is the analogue of `cpat`,
with the released variables removed before a slot is declared bad. -/
def residualPat (ω : CSample P N) (U : Finset (Fin (N * 3))) (v : Vertex (N * 3)) :
    Fin (2 * P * N) → Fin 3 → Bool :=
  fun t c => decide (ω (t, c) ∈ residualBadSet (P := P) U v)

/-- Fixing a residual-falsified-slot pattern leaves at most the two factorial
permutations of the marked and unmarked copies.  This is the exact
configuration-model fibre bound for a fixed released set and corner. -/
theorem card_residualPat_fibre_le (U : Finset (Fin (N * 3))) (v : Vertex (N * 3))
    (p : Fin (2 * P * N) → Fin 3 → Bool) :
    ((univ : Finset (CSample P N)).filter fun ω => residualPat ω U v = p).card ≤
      (P * (N * 3 - U.card)).factorial *
        (6 * P * N - P * (N * 3 - U.card)).factorial := by
  have h := card_equivPre_le ((univ : Finset (CSlot P N)).filter fun a => p a.1 a.2 = true)
    (residualBadSet (P := P) U v)
  rw [card_residualBadSet, card_cpoint] at h
  refine le_trans ?_ h
  rw [Fintype.card_subtype]
  refine card_le_card fun ω hω => ?_
  have hp := (mem_filter.mp hω).2
  refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
  have heq := congrFun (congrFun hp a.1) a.2
  simp only [residualPat] at heq
  simp only [mem_filter, mem_univ, true_and]
  rw [← heq, decide_eq_true_eq]

/-- An all-marked residual slot triple is, in particular, monochromatic for
the original corner.  The implication needs no regularity or independence:
membership in `residualBadSet` already records the falsifying sign. -/
theorem cmono_of_residualPat_eq_true {ω : CSample P N}
    (U : Finset (Fin (N * 3))) (v : Vertex (N * 3))
    (t : Fin (2 * P * N)) (hpat : residualPat ω U v t = fun _ => true) :
    CMono ω v t := by
  funext c
  have hc := congrFun hpat c
  simp only [residualPat, decide_eq_true_eq] at hc
  simp only [residualBadSet, mem_filter, mem_univ, true_and] at hc
  simp only [cpat, cbadSet, decide_eq_true_eq, mem_filter, mem_univ, true_and]
  exact hc.2

/-- If an entire configuration triple is residual-marked, none of its three
variables belongs to the released set.  Keptness is used only to identify the
support of `cclause` with the three configuration variables. -/
theorem disjoint_support_of_residualPat_eq_true {ω : CSample P N}
    (U : Finset (Fin (N * 3))) (v : Vertex (N * 3))
    (t : Fin (2 * P * N)) (ht : t ∉ cdeleted ω)
    (hpat : residualPat ω U v t = fun _ => true) :
    Disjoint (cclause ω t).support U := by
  rw [support_cclause (cvar_injective_of_kept ht)]
  refine Finset.disjoint_left.mpr fun x hx hxU => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
  have hp := congrFun hpat c
  simp only [residualPat, decide_eq_true_eq] at hp
  simp only [residualBadSet, mem_filter, mem_univ, true_and] at hp
  exact hp.1 (by simpa [cvar] using hxU)

/-- A satisfying residual corner has no all-marked kept triple outside the
released set.  This is the pattern form consumed by the first-moment count. -/
theorem sat_cfgResidual_witness_no_residualPat_true (ω : CSample P N)
    (U : Finset (Fin (N * 3)))
    (hsat : SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅) :
    ∃ v : Vertex (N * 3), ∀ t : Fin (2 * P * N), t ∉ cdeleted ω →
      residualPat ω U v t ≠ fun _ => true := by
  obtain ⟨v, hv⟩ := sat_cfgResidual_witness_no_outside_mono ω U hsat
  refine ⟨v, fun t ht hpat => hv t ht ?_ ?_⟩
  · exact disjoint_support_of_residualPat_eq_true U v t ht hpat
  · exact cmono_of_residualPat_eq_true U v t hpat

open Classical in
/-- **Residual no-mono pattern count.**  For fixed released variables `U`
and a corner `v`, if no clause-row is all marked by `residualPat`, then the
sample belongs to one of only `7^(2PN)` row patterns.  Together with
`card_residualPat_fibre_le`, this is the configuration-model numerator before
the final union bound over `U` and `v`. -/
theorem card_residualPat_noMono_le (U : Finset (Fin (N * 3))) (v : Vertex (N * 3)) :
    ((univ : Finset (CSample P N)).filter fun ω =>
        ∀ t, residualPat ω U v t ≠ fun _ => true).card ≤
      7 ^ (2 * P * N) * ((P * (N * 3 - U.card)).factorial *
        (6 * P * N - P * (N * 3 - U.card)).factorial) := by
  let B := (P * (N * 3 - U.card)).factorial *
    (6 * P * N - P * (N * 3 - U.card)).factorial
  have hsub : ((univ : Finset (CSample P N)).filter fun ω =>
      ∀ t, residualPat ω U v t ≠ fun _ => true) ⊆
      (cpatSet P N ∅).biUnion fun p =>
        (univ : Finset (CSample P N)).filter fun ω => residualPat ω U v = p := by
    intro ω hω
    have hno := (mem_filter.mp hω).2
    refine mem_biUnion.mpr ⟨residualPat ω U v, ?_, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    unfold cpatSet
    rw [Fintype.mem_piFinset]
    intro t
    rw [if_neg (notMem_empty t)]
    exact mem_erase.mpr ⟨hno t, mem_univ _⟩
  calc
    ((univ : Finset (CSample P N)).filter fun ω =>
        ∀ t, residualPat ω U v t ≠ fun _ => true).card
      ≤ ∑ p ∈ cpatSet P N ∅, ((univ : Finset (CSample P N)).filter fun ω =>
          residualPat ω U v = p).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ cpatSet P N ∅, B := by
      refine sum_le_sum fun p _ => ?_
      simpa [B] using card_residualPat_fibre_le U v p
    _ = (cpatSet P N ∅).card * B := by rw [sum_const, smul_eq_mul]
    _ ≤ 7 ^ (2 * P * N) * B := by
      apply Nat.mul_le_mul_right
      simpa using card_cpatSet_le (P := P) (N := N) (∅ : Finset (Fin (2 * P * N)))

open Classical in
/-- **Exact finite residual union bound.**  On simple configuration samples,
if deleting every clause touching some set of at most `u` variables leaves a
satisfiable residual, then one of the `U,v` no-mono pattern events occurs.
The right side is the explicit first-moment numerator, before its elementary
asymptotic estimate and transfer to the uniform simple-regular model.

No proof-length conclusion is drawn here. -/
theorem card_csimple_exists_sat_cfgResidual_le (u : ℕ) :
    ((univ : Finset (CSample P N)).filter fun ω => cdeleted ω = ∅ ∧
        ∃ U : Finset (Fin (N * 3)), U.card ≤ u ∧
          SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅).card ≤
      ∑ U ∈ (univ : Finset (Finset (Fin (N * 3)))).filter fun U => U.card ≤ u,
        ∑ _v ∈ (univ : Finset (Vertex (N * 3))),
          7 ^ (2 * P * N) * ((P * (N * 3 - U.card)).factorial *
            (6 * P * N - P * (N * 3 - U.card)).factorial) := by
  let Us : Finset (Finset (Fin (N * 3))) :=
    (univ : Finset (Finset (Fin (N * 3)))).filter fun U => U.card ≤ u
  let E : Finset (CSample P N) := (univ : Finset (CSample P N)).filter fun ω => cdeleted ω = ∅ ∧
    ∃ U : Finset (Fin (N * 3)), U.card ≤ u ∧
      SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅
  let B : Finset (Fin (N * 3)) → Vertex (N * 3) → Finset (CSample P N) := fun U v =>
    (univ : Finset (CSample P N)).filter fun ω =>
      ∀ t, residualPat ω U v t ≠ fun _ => true
  have hsub : E ⊆ Us.biUnion fun U => (univ : Finset (Vertex (N * 3))).biUnion (B U) := by
    intro ω hω
    obtain ⟨hsimple, U, hU, hsat⟩ := (mem_filter.mp hω).2
    obtain ⟨v, hv⟩ := sat_cfgResidual_witness_no_residualPat_true ω U hsat
    refine mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hU⟩, ?_⟩
    refine mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro t
    apply hv t
    rw [hsimple]
    simp
  calc
    ((univ : Finset (CSample P N)).filter fun ω => cdeleted ω = ∅ ∧
        ∃ U : Finset (Fin (N * 3)), U.card ≤ u ∧
          SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅).card
      = E.card := rfl
    _ ≤ (Us.biUnion fun U => (univ : Finset (Vertex (N * 3))).biUnion (B U)).card :=
      card_le_card hsub
    _ ≤ ∑ U ∈ Us, ((univ : Finset (Vertex (N * 3))).biUnion (B U)).card := card_biUnion_le
    _ ≤ ∑ U ∈ Us, ∑ v ∈ (univ : Finset (Vertex (N * 3))), (B U v).card := by
      refine sum_le_sum fun U hU => card_biUnion_le
    _ ≤ ∑ U ∈ Us, ∑ _v ∈ (univ : Finset (Vertex (N * 3))),
        7 ^ (2 * P * N) * ((P * (N * 3 - U.card)).factorial *
          (6 * P * N - P * (N * 3 - U.card)).factorial) := by
      refine sum_le_sum fun U hU => sum_le_sum fun v hv => ?_
      exact card_residualPat_noMono_le U v
    _ = _ := rfl

/-- The residual satisfiability event after releasing at most `u` variable
names.  On a simple sample this is exactly the event counted by
`card_csimple_exists_sat_cfgResidual_le`. -/
def CResidualSat (P N u : ℕ) (ω : CSample P N) : Prop :=
  ∃ U : Finset (Fin (N * 3)), U.card ≤ u ∧
    SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅

/-- The explicit configuration-model numerator for `CResidualSat`, obtained
by the residual pattern union bound. -/
def cResidualSatBound (P N u : ℕ) : ℕ :=
  ∑ U ∈ (univ : Finset (Finset (Fin (N * 3)))).filter fun U => U.card ≤ u,
    ∑ _v ∈ (univ : Finset (Vertex (N * 3))),
      7 ^ (2 * P * N) * ((P * (N * 3 - U.card)).factorial *
        (6 * P * N - P * (N * 3 - U.card)).factorial)

open Classical in
/-- The exact residual count written using `CResidualSat`. -/
theorem card_csimple_cResidualSat_le (u : ℕ) :
    ((univ : Finset (CSample P N)).filter fun ω => CSimple ω ∧ CResidualSat P N u ω).card ≤
      cResidualSatBound P N u := by
  let E : Finset (CSample P N) := (univ : Finset (CSample P N)).filter fun ω =>
    cdeleted ω = ∅ ∧ ∃ U : Finset (Fin (N * 3)), U.card ≤ u ∧
      SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅
  have hE : ((univ : Finset (CSample P N)).filter fun ω => CSimple ω ∧
      CResidualSat P N u ω) = E := by
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    change (cdeleted ω = ∅ ∧ ∃ U : Finset (Fin (N * 3)), U.card ≤ u ∧
      SatF ((cfgF ω).filter fun Q => Disjoint Q.support U) ∅) ↔ ω ∈ E
    simp [E]
  rw [hE]
  exact card_csimple_exists_sat_cfgResidual_le (P := P) (N := N) u

open Classical in
/-- **Transfer to uniform simple samples.**  If simple samples occupy at least
a `c` fraction of all configuration samples, the exact residual first-moment
numerator bounds the probability of residual satisfiability in the uniform
model conditioned on simplicity. -/
theorem cResidualSat_condProbability_le (u : ℕ) {c : ℝ} (hc : 0 < c)
    (hLB : c ≤ uniformProbability (fun ω : CSample P N => CSimple ω)) :
    uniformProbability (fun ω : {ω : CSample P N // CSimple ω} => CResidualSat P N u ω.1) ≤
      (cResidualSatBound P N u : ℝ) / (c * ((6 * P * N).factorial : ℝ)) := by
  have hF : (0 : ℝ) < ((6 * P * N).factorial : ℝ) := by positivity
  have hLB' : c * ((6 * P * N).factorial : ℝ) ≤
      (Fintype.card {ω : CSample P N // CSimple ω} : ℝ) := by
    unfold uniformProbability at hLB
    rw [card_csample, le_div_iff₀ hF] at hLB
    exact hLB
  have hE :
      (Fintype.card {ω : CSample P N // CSimple ω ∧ CResidualSat P N u ω} : ℝ) ≤
        cResidualSatBound P N u := by
    rw [Fintype.card_subtype]
    exact_mod_cast card_csimple_cResidualSat_le (P := P) (N := N) u
  unfold uniformProbability
  rw [Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (CSimple : CSample P N → Prop)
      (CResidualSat P N u))]
  exact div_le_div₀ (Nat.cast_nonneg _) hE (mul_pos hc hF) hLB'

open Classical in
/-- The same eventual transfer, with a release budget allowed to vary with
the number of variables.  This pointwise form is what an entropy estimate on
an arithmetic subsequence consumes. -/
theorem cResidualSat_condProbability_le_eventually_apply (u : ℕ → ℕ) (hP : 1 ≤ P) :
    ∀ᶠ N : ℕ in atTop,
      uniformProbability (fun ω : {ω : CSample P N // CSimple ω} => CResidualSat P N (u N) ω.1) ≤
        (cResidualSatBound P N (u N) : ℝ) /
          (cSimpleC P * ((6 * P * N).factorial : ℝ)) := by
  filter_upwards [cSimpleLB hP] with N hsimple
  exact cResidualSat_condProbability_le (P := P) (N := N) (u N) (cSimpleC_pos P) hsimple

end Regular

end Redundancy
