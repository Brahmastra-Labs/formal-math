import Redundancy.Bridge.XorNarrow
import Redundancy.Deletion.XorMixedWitnesses
import Redundancy.Xor.StarFree

/-!
# Witnesses with a small domain, and mixed witnesses, on 3-XOR systems

Theorem 5 for DSPR⁻ refutations with SPR clauses of any width
(`Random3XorSPRDeletion`) and for DSR⁻ refutations whose witnesses are partial
assignments or move few variables outside their clause, with random right-hand sides
(`Random3XorMixedDeletion`), translated from the library to the statements of
`Statement.lean`. The intermediate statements (witnesses with a small domain; mixed witnesses
under robust unsatisfiability; robust unsatisfiability of random right-hand sides) are stated
here.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

/-! ### Intermediate statements -/

/-- **A step whose witness moves at most `e` variables outside its clause**: `Γ ⊢₁ C`, or `C`
is SR with respect to `Γ` with a substitution `τ` such that at most `e` variables of `dom τ` are
not variables of `C`. Every SPR step is one for `e = 0`. -/
def SmallDomainStep (e : ℕ) (Γ : CNF n) (C : Clause n) : Prop :=
  RUP Γ C ∨ ∃ τ, (dom τ \ clauseVars C).card ≤ e ∧ Witness Γ C τ

/-- A refutation with deletion all of whose additions are `SmallDomainStep e`. -/
def SmallDomainDRefutesFrom (e : ℕ) (F : CNF n) : CNF n → List (DStep n) → Prop
  | Γ, [] => (∅ : Clause n) ∈ Γ
  | Γ, .add C :: E => ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ SmallDomainStep e Γ C ∧
      SmallDomainDRefutesFrom e F (insert C Γ) E
  | Γ, .del C :: E => C ∈ Γ ∧ SmallDomainDRefutesFrom e F (Γ.erase C) E

/-- A DSR⁻ refutation whose witnesses move at most `e` variables outside their clauses. -/
def SmallDomainDRefutes (e : ℕ) (F : CNF n) (E : List (DStep n)) : Prop :=
  SmallDomainDRefutesFrom e F F E

open Classical in
/-- The lower bound of `LowerBoundXorSPRDeletion` for `SmallDomainDRefutes e`, `e ≤ n / 2¹⁹⁷`. -/
def LowerBoundXorSmallDomainDeletion {m : ℕ} (X : Xor3 n m) (b : ℕ) : Prop :=
  ∀ e, e ≤ n / 2 ^ 197 → ∀ E, SmallDomainDRefutes e X.cnf E →
    (∀ Z : Finset (Fin n), Z.card ≤ n / 2 ^ 197 →
      (∀ C ∈ deletedInput X.cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
        2 ^ b ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
    ((deletedInput X.cnf E).card ≤ n / 2 ^ 197 →
      2 ^ b ≤ 2 * eliminationBlowup 24 (3 * (deletedInput X.cnf E).card) (additions E))

open Classical in
/-- The lower bound of `LowerBoundXorMixedDeletion` under robust unsatisfiability. -/
def LowerBoundXorMixedDeletionRobust {m : ℕ} (X : Xor3 n m) (b : ℕ) : Prop :=
  ∀ e, e ≤ n / 2 ^ 197 → ∀ E, MixedDRefutes e X.cnf E →
    (∀ Z : Finset (Fin n), Z.card ≤ n / 2 ^ 197 → RobustUnsat X (18 * Z.card) →
      (∀ C ∈ deletedInput X.cnf E, ∃ x ∈ Z, x ∈ clauseVars C) →
        2 ^ b ≤ 2 * eliminationBlowup 24 (3 * Z.card) (additions E)) ∧
    ((deletedInput X.cnf E).card ≤ n / 2 ^ 197 →
      RobustUnsat X (18 * (deletedInput X.cnf E).card) →
      2 ^ b ≤ 2 * eliminationBlowup 24 (3 * (deletedInput X.cnf E).card) (additions E))

open Classical in
/-- Witnesses with a small domain, every unsatisfiable right-hand side, probability `→ 1`. -/
def Random3XorSmallDomainDeletionLowerBounds : Prop := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      (layeredXor ω rhs e).Unsat →
        LowerBoundXorSmallDomainDeletion (layeredXor ω rhs e)
          (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

open Classical in
/-- Mixed witnesses, every right-hand side, under robust unsatisfiability, probability `→ 1`. -/
def Random3XorMixedDeletionRobustLowerBounds : Prop := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      LowerBoundXorMixedDeletionRobust (layeredXor ω rhs e)
        (2 ^ 30 * M * 3 / 2 ^ 545)).card : ℝ)

open Classical in
/-- **Random right-hand sides leave `F ∖ star(Y)` unsatisfiable.** For every `ε > 0` and all
large `M`, at least a `1 − ε` fraction of the samples (`N = 2³⁰·M`, `n = 3N`) has: for every
`d ≤ N/4`, at most a `2^(−N/4)` fraction of the right-hand sides admit a set `Y` of variables
met by at most `d` equations with `F ∖ star(Y)` satisfiable. -/
def Random3XorStarFreeUnsat : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
  (1 - ε) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ ((univ.filter fun ω :
    XorSample (2 ^ 30 * M) => ∀ (m : ℕ) (e : Fin m ≃ XorKept ω) (d : ℕ), 4 * d ≤ 2 ^ 30 * M →
      2 ^ (2 ^ 30 * M / 4) * (univ.filter fun rhs : XorKept ω → Bool =>
        ∃ Y : Finset (Fin (2 ^ 30 * M * 3)),
          (univ.filter fun u => ¬ Disjoint ((layeredXor ω rhs e).eqVars u) Y).card ≤ d ∧
          ¬ Unsat (starFree (layeredXor ω rhs e).cnf Y)).card ≤ 2 ^ m).card : ℝ)

/-! ### Translations -/

theorem smallDomainStep_iff (e : ℕ) (Γ : CNF n) (C : Clause n) :
    SmallDomainStep e Γ C ↔ Systems.InferenceSROut e Γ C :=
  Iff.rfl

theorem smallDomainDRefutesFrom_iff (e : ℕ) (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    SmallDomainDRefutesFrom e F Γ E ↔
      Systems.DRefutationOf (Systems.InferenceSROut e) F Γ E
  | [], _ => Iff.rfl
  | .add C :: E, Γ =>
    and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (smallDomainStep_iff e Γ C) (smallDomainDRefutesFrom_iff e F E _)))
  | .del _ :: E, _ => and_congr Iff.rfl (smallDomainDRefutesFrom_iff e F E _)

theorem smallDomainStep_of_spr {Γ : CNF n} {C : Clause n} (h : Step .SPR Γ C) :
    SmallDomainStep 0 Γ C := by
  rcases h with h | ⟨τ, -, hd, hw⟩
  · exact Or.inl h
  · refine Or.inr ⟨τ, ?_, hw⟩
    rw [hd]
    simp [clauseVars]

theorem smallDomainFrom_of_spr (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    DRefutesFrom .SPR F Γ E → SmallDomainDRefutesFrom 0 F Γ E
  | [], _, h => h
  | .add _ :: E, _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, smallDomainStep_of_spr h3, smallDomainFrom_of_spr F E _ h4⟩
  | .del _ :: E, _, ⟨h1, h2⟩ => ⟨h1, smallDomainFrom_of_spr F E _ h2⟩

/-- **Every DSPR⁻ refutation is one whose witnesses have no variable outside the clause.** -/
theorem smallDomain_of_spr {F : CNF n} {E : List (DStep n)} (h : DRefutes .SPR F E) :
    SmallDomainDRefutes 0 F E :=
  smallDomainFrom_of_spr F E F h

theorem mixedStep_iff (e : ℕ) (Γ : CNF n) (C : Clause n) :
    MixedStep e Γ C ↔ Systems.InferenceMix e Γ C :=
  Iff.rfl

theorem mixedDRefutesFrom_iff (e : ℕ) (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    MixedDRefutesFrom e F Γ E ↔
      Systems.DRefutationOf (Systems.InferenceMix e) F Γ E
  | [], _ => Iff.rfl
  | .add C :: E, Γ =>
    and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (mixedStep_iff e Γ C) (mixedDRefutesFrom_iff e F E _)))
  | .del _ :: E, _ => and_congr Iff.rfl (mixedDRefutesFrom_iff e F E _)

theorem robustUnsat_lib {N m : ℕ} {ω : XorSample N} {rhs : XorKept ω → Bool}
    {e : Fin m ≃ XorKept ω} {d : ℕ} (h : RobustUnsat (layeredXor ω rhs e) d) :
    Systems.RobustUnsat (layeredXor ω rhs e) d := by
  intro Y hY v
  exact (StarFree.starFree_unsat_iff (layeredXor ω rhs e) Y).mp (h Y hY) v

theorem robustUnsat_mono {m : ℕ} {X : Xor3 n m} {d d' : ℕ} (h : RobustUnsat X d)
    (hd : d' ≤ d) : RobustUnsat X d' := fun Y hY => h Y (hY.trans hd)

theorem seventy_two_le (N : ℕ) : 4 * (18 * (N * 3 / 2 ^ 197)) ≤ N := by
  have h := Nat.div_mul_le_self (N * 3) (2 ^ 197)
  have h2 : 4 * (18 * (N * 3 / 2 ^ 197)) * 3 ≤ N * 3 := by
    calc 4 * (18 * (N * 3 / 2 ^ 197)) * 3 = N * 3 / 2 ^ 197 * 216 := by ring
      _ ≤ N * 3 / 2 ^ 197 * 2 ^ 197 := Nat.mul_le_mul_left _ (by norm_num)
      _ ≤ N * 3 := h
  omega

theorem mixed_of_robust {m : ℕ} {X : Xor3 n m} {b : ℕ} (hF : LowerBoundXorMixedDeletionRobust X b)
    (hrob : RobustUnsat X (18 * (n / 2 ^ 197))) : LowerBoundXorMixedDeletion X b := by
  intro e he E hE
  obtain ⟨h1, h2⟩ := hF e he E hE
  exact ⟨fun Z hZ hX => h1 Z hZ (robustUnsat_mono hrob (Nat.mul_le_mul_left _ hZ)) hX,
    fun hd => h2 hd (robustUnsat_mono hrob (Nat.mul_le_mul_left _ hd))⟩

/-! ### The probabilistic statements -/

open Classical in
/-- Witnesses with a small domain. From `Systems.xorOutDel_whp`
(`Systems.bussThapen_xorOutRelease_lowerBound`, `XorSmallDomain.release_many_shp`). -/
theorem random3Xor_smallDomainDeletionLowerBounds : Random3XorSmallDomainDeletionLowerBounds := by
  intro ε hε
  filter_upwards [Systems.xorOutDel_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorOutDelSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu => ?_⟩
  have hS : Systems.XorOutDelSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω :=
    (mem_filter.mp hω).2
  intro r hr E hE
  have hdel : ∀ C ∈ Systems.delInput (layeredXor ω rhs e).cnf E,
      C ∈ deletedInput (layeredXor ω rhs e).cnf E := by
    intro C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hS rhs m e hu r hr E ((smallDomainDRefutesFrom_iff r _ E _).mp hE)
  refine ⟨fun Z hZ hX => ?_, fun hd => ?_⟩
  · rw [adds_eq, elimBlow_eq]
    exact h1 Z hZ fun C hC => hX C (hdel C hC)
  · rw [adds_eq, elimBlow_eq]
    exact h2 _ (card_delInput_le _ E) hd

open Classical in
/-- **Theorem 5, DSPR⁻.** From `random3Xor_smallDomainDeletionLowerBounds` at `e = 0`. -/
theorem Bridge.random3Xor_sprDeletion : Random3XorSPRDeletion := by
  intro ε hε
  filter_upwards [random3Xor_smallDomainDeletionLowerBounds ε hε] with M hM
  refine hM.trans (Nat.cast_le.mpr (card_le_card fun ω hω => ?_))
  refine mem_filter.mpr ⟨mem_univ _, fun rhs m e hu E hE => ?_⟩
  exact (mem_filter.mp hω).2 rhs m e hu 0 (Nat.zero_le _) E (smallDomain_of_spr hE)

open Classical in
/-- Mixed witnesses under robust unsatisfiability. From `Systems.xorMix_whp`
(`Systems.bussThapen_xorMixRelease_lowerBound`). -/
theorem random3Xor_mixedDeletionRobustLowerBounds :
    Random3XorMixedDeletionRobustLowerBounds := by
  intro ε hε
  filter_upwards [Systems.xorMix_whp hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : Redundancy.XorSample (2 ^ 30 * M) =>
        Systems.XorMixSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e => ?_⟩
  have hS : Systems.XorMixSample (2 ^ 30 * M) (2 ^ 30 * M * 3 / 2 ^ 545) ω :=
    (mem_filter.mp hω).2
  intro r hr E hE
  have hdel : ∀ C ∈ Systems.delInput (layeredXor ω rhs e).cnf E,
      C ∈ deletedInput (layeredXor ω rhs e).cnf E := by
    intro C hC
    unfold Systems.delInput at hC
    unfold deletedInput
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hS rhs m e r hr E ((mixedDRefutesFrom_iff r _ E _).mp hE)
  refine ⟨fun Z hZ hrob hX => ?_, fun hd hrob => ?_⟩
  · rw [adds_eq, elimBlow_eq]
    exact h1 Z hZ (robustUnsat_lib hrob) fun C hC => hX C (hdel C hC)
  · rw [adds_eq, elimBlow_eq]
    exact h2 _ (card_delInput_le _ E) hd (robustUnsat_lib hrob)

open Classical in
/-- Random right-hand sides leave `F ∖ star(Y)` unsatisfiable. From
`Bridge.random3Xor_farRightHandSides` and `StarFree.starFree_sat_iff`. -/
theorem random3Xor_starFreeUnsat : Random3XorStarFreeUnsat := by
  intro ε hε
  filter_upwards [Bridge.random3Xor_farRightHandSides ε hε] with M hM
  refine hM.trans (Nat.cast_le.mpr (card_le_card fun ω hω => ?_))
  rw [mem_filter] at hω ⊢
  refine ⟨mem_univ _, fun m e d hd => ?_⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun rhs hr => ?_)) (hω.2 m e d hd)
  rw [mem_filter] at hr ⊢
  obtain ⟨Y, hYd, hsat⟩ := hr.2
  refine ⟨mem_univ _, ?_⟩
  simp only [Unsat, not_forall, not_exists, not_and, not_not] at hsat
  obtain ⟨v, hv⟩ := hsat
  refine ⟨v, le_trans (card_le_card fun u hu => ?_) hYd⟩
  rw [mem_filter] at hu ⊢
  exact ⟨mem_univ _, (StarFree.starFree_sat_iff _ Y v).mp hv u hu.2⟩

open Classical in
/-- **Theorem 5, mixed witnesses and random right-hand sides.**
`random3Xor_mixedDeletionRobustLowerBounds` and `random3Xor_starFreeUnsat` at `ε/2` each, with
`d = 18 ⌊n/2¹⁹⁷⌋ ≤ N/4`. -/
theorem Bridge.random3Xor_mixedDeletion : Random3XorMixedDeletion := by
  intro ε hε
  filter_upwards [random3Xor_mixedDeletionRobustLowerBounds (ε / 2) (by linarith),
    random3Xor_starFreeUnsat (ε / 2) (by linarith)] with M h1 h2
  set U : Finset (XorSample (2 ^ 30 * M)) := univ
  set A := U.filter fun ω => ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
      LowerBoundXorMixedDeletionRobust (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545) with hA
  set B := U.filter fun ω : XorSample (2 ^ 30 * M) => ∀ (m : ℕ) (e : Fin m ≃ XorKept ω) (d : ℕ),
      4 * d ≤ 2 ^ 30 * M →
      2 ^ (2 ^ 30 * M / 4) * (univ.filter fun rhs : XorKept ω → Bool =>
        ∃ Y : Finset (Fin (2 ^ 30 * M * 3)),
          (univ.filter fun u => ¬ Disjoint ((layeredXor ω rhs e).eqVars u) Y).card ≤ d ∧
          ¬ Unsat (starFree (layeredXor ω rhs e).cnf Y)).card ≤ 2 ^ m with hB
  have hsub : A ∩ B ⊆ U.filter fun ω : XorSample (2 ^ 30 * M) =>
      ∀ (m : ℕ) (e : Fin m ≃ XorKept ω),
      2 ^ (2 ^ 30 * M / 4) * (univ.filter fun rhs : XorKept ω → Bool =>
        ¬ LowerBoundXorMixedDeletion (layeredXor ω rhs e) (2 ^ 30 * M * 3 / 2 ^ 545)).card ≤
          2 ^ m := by
    intro ω hω
    obtain ⟨hωA, hωB⟩ := mem_inter.mp hω
    have hA' := (mem_filter.mp hωA).2
    have hB' := (mem_filter.mp hωB).2
    refine mem_filter.mpr ⟨mem_univ _, fun m e => ?_⟩
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun rhs hr => ?_))
      (hB' m e _ (seventy_two_le _))
    rw [mem_filter] at hr ⊢
    refine ⟨mem_univ _, ?_⟩
    by_contra hall
    push Not at hall
    exact hr.2 (mixed_of_robust (hA' rhs m e) fun Y hY => hall Y hY)
  have hU := card_union_add_card_inter A B
  have hUU : (A ∪ B).card ≤ U.card := card_le_card (union_subset (filter_subset _ _)
    (filter_subset _ _))
  have hcA : (1 - ε / 2) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ (A.card : ℝ) := h1
  have hcB : (1 - ε / 2) * (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) ≤ (B.card : ℝ) := h2
  have hUc : (U.card : ℝ) = (Fintype.card (XorSample (2 ^ 30 * M)) : ℝ) := by
    rw [card_univ]
  have hI : (A.card : ℝ) + B.card - U.card ≤ ((A ∩ B).card : ℝ) := by
    have : A.card + B.card ≤ U.card + (A ∩ B).card := by omega
    have : ((A.card + B.card : ℕ) : ℝ) ≤ ((U.card + (A ∩ B).card : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  have hS := card_le_card hsub
  refine le_trans ?_ (Nat.cast_le.mpr hS)
  rw [hUc] at hI
  linarith

end Redundancy
