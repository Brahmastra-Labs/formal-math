import Redundancy.Models.Regular.ConfigurationCount
import Redundancy.Models.Regular.ConfigurationSimpleLLL

/-!
# The configuration model: no short configuration

The configuration model has no short configuration with probability bounded below by `exp(−32
(54P)^4)` (`card_simple_configurations_ge`). Used for Theorem 2 and Appendix A.
-/

/-! ## Simple samples of the configuration model

A sample `ω` (a bijection slots → literal copies) is **simple**
(`CSimple ω`) if the cleanup deletes no clause, `cdeleted ω = ∅`. Equivalently
(`cSimple_iff`) there is no *short configuration*: no set of `1 ≤ j ≤ 4` clauses whose
variables number at most `2j`. Spelled out, the excluded configurations are exactly:

* `j = 1`: a clause reading the same variable at two corners (with equal or opposite signs);
* `j = 2`: two clauses sharing two or more variables (in particular duplicate clauses);
* `j = 3`: three clauses `C₁, C₂, C₃` with `C₁ ∩ C₂`, `C₂ ∩ C₃`, `C₃ ∩ C₁` non-empty and no
  variable in all three (a 3-cycle);
* `j = 4`: four clauses `C₁, …, C₄` with `C₁ ∩ C₂`, `C₂ ∩ C₃`, `C₃ ∩ C₄`, `C₄ ∩ C₁` non-empty
  (a 4-cycle).

(Given the first two exclusions, a set of 3 or 4 clauses on at most `2j` variables contains one
of the last two; this reduction is elementary and is not formalised. The formal definition is
`cSimple_iff`; `cvar_injective_of_simple`, `card_inter_le_one_of_simple` and
`card_biUnion_of_simple` are its direct consequences.) So a simple sample is a `2P`-regular
3-uniform hypergraph on `3N` vertices without repeated vertices in an edge and with no Berge
cycle of length `2, 3, 4`, together with signs making every literal occur exactly `P` times.

* `cfgRaw ω`: **the raw formula**, the forbidden faces of all `2PN` clauses, no cleanup.
  `cfgF_eq_cfgRaw`: on `CSimple`, `cfgF ω = cfgRaw ω`.
* **`cSimpleLB`**: for `P ≥ 1`, eventually in `N`,
  `exp (−32 (54P)^4) ≤ P[CSimple]` (`card_simple_configurations_ge` is the explicit form: all `N`
  with
  `768 · 8^12 · P^4 ≤ 3N`).

**Method.** The lopsided local lemma on the space of bijections. The bad events are the
pin sets `cpin ω₀ E` (the values of `ω₀` on the slots of `E`) over all `(ω₀, E)` with `E` short
in `ω₀`; a sample is simple iff it holds none of them. Each has at most 12 pins. Weight of an
event: four times its probability. The weights sum to at most `4 E[#short sets] ≤ 16 (54P)^4`
(`sum_cshortCount_le`), and the weights of the events sharing a slot or a copy with a fixed
event sum to `O_P(1/N)` (first moment of the short sets through a fixed clause, or through a
fixed variable). No correlation inequality is assumed: negative dependence is the transposition
argument `card_pin_neg`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold Redundancy.Cnf.ConfigurationLocalLemma

variable {P N : ℕ}

/-! ### Simple samples and the raw formula -/

/-- **A simple sample**: the cleanup deletes nothing. -/
def CSimple (ω : CSample P N) : Prop := cdeleted ω = ∅

/-- **Simple = no short configuration**: no `1 ≤ j ≤ 4` clauses on at most `2j` variables. -/
theorem cSimple_iff {ω : CSample P N} :
    CSimple ω ↔ ∀ E : Finset (Fin (2 * P * N)), ¬ Short (crv ω) E := by
  constructor
  · intro h E
    unfold CSimple cdeleted at h
    refine not_short_of_disjoint (V := crv ω) (E := E) fun k _ => ?_
    rw [h]
    exact Finset.notMem_empty k
  · intro h
    unfold CSimple cdeleted
    refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk => ?_
    obtain ⟨E, hne, hm, -⟩ := (mem_deleted (V := crv ω)).mp hk
    exact h E hm.1

/-- In a simple sample no clause repeats a variable. -/
theorem cvar_injective_of_simple {ω : CSample P N} (h : CSimple ω) (t : Fin (2 * P * N)) :
    Function.Injective (cvar ω t) :=
  cvar_injective_of_kept (by rw [show cdeleted ω = ∅ from h]; simp)

/-- **The raw formula of a sample**: the forbidden faces of all clauses, no cleanup. -/
noncomputable def cfgRaw (ω : CSample P N) : Finset (Pattern (N * 3)) := by
  classical exact univ.image (cclause ω)

/-- **On a simple sample the cleaned formula is the raw formula.** -/
theorem cfgF_eq_cfgRaw {ω : CSample P N} (h : CSimple ω) : cfgF ω = cfgRaw ω := by
  classical
  unfold cfgF cfgRaw
  rw [show cdeleted ω = ∅ from h]
  simp

/-! ### The bad events -/

/-- The pins of `ω` on the slots of the clauses of `E`. -/
def cpin (ω : CSample P N) (E : Finset (Fin (2 * P * N))) :
    Finset (CSlot P N × CPoint P N) :=
  (E ×ˢ (univ : Finset (Fin 3))).image fun s => (s, ω s)

theorem holds_cpin (ω : CSample P N) (E : Finset (Fin (2 * P * N))) :
    Holds ω (cpin ω E) := by
  intro p hp
  obtain ⟨s, -, rfl⟩ := mem_image.mp hp
  rfl

theorem card_cpin_le (ω : CSample P N) (E : Finset (Fin (2 * P * N))) :
    (cpin ω E).card ≤ 3 * E.card := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]

theorem eq_of_holds_cpin {ω ω₀ : CSample P N} {E : Finset (Fin (2 * P * N))}
    (h : Holds ω (cpin ω₀ E)) {s : CSlot P N} (hs : s.1 ∈ E) : ω s = ω₀ s :=
  h (s, ω₀ s) (mem_image.mpr ⟨s, mem_product.mpr ⟨hs, mem_univ _⟩, rfl⟩)

theorem short_of_holds {ω ω₀ : CSample P N} {E : Finset (Fin (2 * P * N))}
    (h : Holds ω (cpin ω₀ E)) (hs : Short (crv ω₀) E) : Short (crv ω) E := by
  have hcrv : ∀ t ∈ E, crv ω t = crv ω₀ t := by
    intro t ht
    unfold crv
    refine image_congr fun c _ => ?_
    show (ω (t, c)).1 = (ω₀ (t, c)).1
    rw [eq_of_holds_cpin h (s := (t, c)) ht]
  have hU : E.biUnion (crv ω) = E.biUnion (crv ω₀) := biUnion_congr rfl hcrv
  exact ⟨hs.1, hs.2.1, by rw [hU]; exact hs.2.2⟩

theorem cpin_eq_of_holds {ω ω₀ : CSample P N} {E : Finset (Fin (2 * P * N))}
    (h : Holds ω (cpin ω₀ E)) : cpin ω₀ E = cpin ω E := by
  unfold cpin
  refine image_congr fun s hs => ?_
  have hs' := (mem_product.mp (mem_coe.mp hs)).1
  show (s, ω₀ s) = (s, ω s)
  rw [eq_of_holds_cpin h hs']

open Classical in
/-- **The bad events**: the pin sets of all short configurations of all samples. -/
noncomputable def cBadFam (P N : ℕ) : Finset (Finset (CSlot P N × CPoint P N)) :=
  ((univ : Finset (CSample P N × Finset (Fin (2 * P * N)))).filter
    fun a => Short (crv a.1) a.2).image fun a => cpin a.1 a.2

theorem mem_cBadFam {B : Finset (CSlot P N × CPoint P N)} :
    B ∈ cBadFam P N ↔ ∃ (ω : CSample P N) (E : Finset (Fin (2 * P * N))),
      Short (crv ω) E ∧ cpin ω E = B := by
  classical
  simp [cBadFam]

/-- A sample holding no bad event is simple. -/
theorem cSimple_of_good {ω : CSample P N}
    (h : ω ∈ good (fun (B : Finset (CSlot P N × CPoint P N)) (ω : CSample P N) => Holds ω B)
      (cBadFam P N)) : CSimple ω := by
  classical
  simp only [good, mem_filter, mem_univ, true_and] at h
  rw [cSimple_iff]
  intro E hE
  exact h (cpin ω E) (mem_cBadFam.mpr ⟨ω, E, hE, rfl⟩) (holds_cpin ω E)

open Classical in
/-- **Double counting**: the total size of the bad events with a property is at most the
total number of short configurations with that property. -/
theorem sum_card_holds_le (Q : Finset (CSlot P N × CPoint P N) → Prop) [DecidablePred Q]
    [∀ ω : CSample P N, DecidablePred fun E : Finset (Fin (2 * P * N)) =>
      Short (crv ω) E ∧ Q (cpin ω E)] :
    (∑ B ∈ (cBadFam P N).filter Q,
        ((univ.filter fun ω : CSample P N => Holds ω B).card : ℝ)) ≤
      ∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ Q (cpin ω E)).card : ℝ) := by
  have h1 : (∑ B ∈ (cBadFam P N).filter Q,
        ((univ.filter fun ω : CSample P N => Holds ω B).card : ℝ)) =
      ∑ ω : CSample P N, ((((cBadFam P N).filter Q).filter fun B => Holds ω B).card : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  rw [h1]
  refine sum_le_sum fun ω _ => ?_
  have hsub : ((cBadFam P N).filter Q).filter (fun B => Holds ω B) ⊆
      ((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ Q (cpin ω E)).image (cpin ω) := by
    intro B hB
    obtain ⟨hB1, hH⟩ := mem_filter.mp hB
    obtain ⟨hB2, hQ⟩ := mem_filter.mp hB1
    obtain ⟨ω₀, E, hs, rfl⟩ := mem_cBadFam.mp hB2
    have e := cpin_eq_of_holds hH
    exact mem_image.mpr ⟨E, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      short_of_holds hH hs, by rw [← e]; exact hQ⟩, e.symm⟩
  exact_mod_cast (card_le_card hsub).trans card_image_le

/-! ### First moments through a clause and through a variable -/

open Classical in
theorem sum_card_into_le (hP : 0 < P) (hN : 0 < N) (j : ℕ)
    (EE : Finset (Finset (Fin (2 * P * N)))) (hEE : ∀ E ∈ EE, E.card = j)
    (WW : Finset (Finset (Fin (N * 3)))) (hWW : ∀ W ∈ WW, W.card = 2 * j) :
    (∑ ω : CSample P N,
        ((EE.filter fun E => ∃ W ∈ WW, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ)) ≤
      EE.card * WW.card * (((6 * P * N).factorial : ℝ) *
        (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j)) := by
  have h1 : (∑ ω : CSample P N,
        ((EE.filter fun E => ∃ W ∈ WW, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ)) =
      ∑ E ∈ EE, ((univ.filter fun ω : CSample P N =>
        ∃ W ∈ WW, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  rw [h1]
  have h2 : ∀ E ∈ EE, ((univ.filter fun ω : CSample P N =>
        ∃ W ∈ WW, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) ≤
      WW.card * (((6 * P * N).factorial : ℝ) *
        (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j)) := by
    intro E hE
    have hsub : (univ.filter fun ω : CSample P N => ∃ W ∈ WW, ∀ k ∈ E, crv ω k ⊆ W) ⊆
        WW.biUnion fun W => univ.filter fun ω : CSample P N => ∀ k ∈ E, crv ω k ⊆ W := by
      intro ω hω
      obtain ⟨W, hW, hk⟩ := (mem_filter.mp hω).2
      exact mem_biUnion.mpr ⟨W, hW, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    calc ((univ.filter fun ω : CSample P N => ∃ W ∈ WW, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ)
        ≤ ∑ W ∈ WW, ((univ.filter fun ω : CSample P N => ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _W ∈ WW, (((6 * P * N).factorial : ℝ) *
            (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j)) := by
          refine sum_le_sum fun W hW => ?_
          have := ccard_into_le hP hN E W
          rwa [hWW W hW, hEE E hE] at this
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc (∑ E ∈ EE, ((univ.filter fun ω : CSample P N =>
        ∃ W ∈ WW, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ))
      ≤ ∑ _E ∈ EE, ((WW.card : ℝ) * (((6 * P * N).factorial : ℝ) *
        (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j))) := sum_le_sum h2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem card_powersetCard_mem_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (r : ℕ) :
    (((univ : Finset ι).powersetCard (r + 1)).filter fun E => a ∈ E).card ≤
      Fintype.card ι ^ r := by
  refine (card_le_card_of_injOn (fun E => E.erase a)
    (t := (univ : Finset ι).powersetCard r) ?_ ?_).trans ?_
  · intro E hE
    obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hE)
    refine mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, ?_⟩)
    rw [card_erase_of_mem h2, (mem_powersetCard.mp h1).2]
    rfl
  · intro E hE E' hE' h
    have h2 := (mem_filter.mp (mem_coe.mp hE)).2
    have h2' := (mem_filter.mp (mem_coe.mp hE')).2
    have h' : E.erase a = E'.erase a := h
    rw [← insert_erase h2, ← insert_erase h2', h']
  · rw [card_powersetCard, card_univ]
    exact Nat.choose_le_pow _ _

theorem simple_numeric (hP : 1 ≤ P) (hN : 0 < N) {j a b : ℕ} (hj4 : j ≤ 4) (ha : a ≤ 4)
    (hab : a + b + 1 = 3 * j) :
    ((2 * P * N : ℕ) : ℝ) ^ a * ((N * 3 : ℕ) : ℝ) ^ b *
        (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) ≤
      (P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ) := by
  have hn : (0 : ℝ) < ((N * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N * 3)
  set n : ℝ := ((N * 3 : ℕ) : ℝ) with hndef
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hm : ((2 * P * N : ℕ) : ℝ) ≤ P * n := by
    rw [hndef]; push_cast; nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ P) (by positivity : (0:ℝ)
        ≤ N)]
  have hw : (((2 * j : ℕ) : ℝ)) ≤ 8 := by exact_mod_cast (by omega : 2 * j ≤ 8)
  rw [← hab]
  calc ((2 * P * N : ℕ) : ℝ) ^ a * n ^ b * (((2 * j : ℕ) : ℝ) / n) ^ (a + b + 1)
      ≤ (P * n) ^ a * n ^ b * (8 / n) ^ (a + b + 1) := by gcongr
    _ = (P : ℝ) ^ a * 8 ^ (a + b + 1) * (n ^ (a + b) * (n ^ (a + b + 1))⁻¹) := by ring
    _ = (P : ℝ) ^ a * 8 ^ (a + b + 1) / n := by
        rw [pow_succ n (a + b), mul_inv, ← mul_assoc (n ^ (a + b)),
          mul_inv_cancel₀ (pow_ne_zero _ hn.ne'), one_mul, div_eq_mul_inv]
    _ ≤ (P : ℝ) ^ 4 * 8 ^ 12 / n := by
        have h1 : (P : ℝ) ^ a ≤ (P : ℝ) ^ 4 := pow_le_pow_right₀ hPr ha
        have h2 : (8 : ℝ) ^ (a + b + 1) ≤ 8 ^ 12 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr

open Classical in
/-- **The first moment of the short configurations with a local constraint** is `O_P(1/N)`,
whenever the constraint saves one factor `N` in the count of clause sets or of variable sets. -/
theorem sum_short_adj_le (hP : 1 ≤ P) (hN : 0 < N)
    (R : CSample P N → Finset (Fin (2 * P * N)) → Prop)
    [∀ ω : CSample P N, DecidablePred fun E : Finset (Fin (2 * P * N)) =>
      Short (crv ω) E ∧ R ω E]
    (EE : ℕ → Finset (Finset (Fin (2 * P * N)))) (WW : ℕ → Finset (Finset (Fin (N * 3))))
    (a b : ℕ → ℕ)
    (hEE : ∀ j ∈ Finset.Icc 1 4, ∀ E ∈ EE j, E.card = j)
    (hWW : ∀ j ∈ Finset.Icc 1 4, ∀ W ∈ WW j, W.card = 2 * j)
    (hcE : ∀ j ∈ Finset.Icc 1 4, (EE j).card ≤ (2 * P * N) ^ a j)
    (hcW : ∀ j ∈ Finset.Icc 1 4, (WW j).card ≤ (N * 3) ^ b j)
    (hab : ∀ j ∈ Finset.Icc 1 4, a j ≤ 4 ∧ a j + b j + 1 = 3 * j)
    (hR : ∀ (ω : CSample P N) (E : Finset (Fin (2 * P * N))), Short (crv ω) E → R ω E →
      E ∈ EE E.card ∧ ∃ W ∈ WW E.card, ∀ k ∈ E, crv ω k ⊆ W) :
    (∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ R ω E).card : ℝ)) ≤
      4 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ) := by
  have hF : (0 : ℝ) ≤ ((6 * P * N).factorial : ℝ) := by positivity
  have hstep : ∀ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ R ω E).card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 4,
        (((EE j).filter fun E => ∃ W ∈ WW j, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) := by
    intro ω
    have hsub : ((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ R ω E) ⊆
        (Finset.Icc 1 4).biUnion fun j =>
          (EE j).filter fun E => ∃ W ∈ WW j, ∀ k ∈ E, crv ω k ⊆ W := by
      intro E hE
      obtain ⟨-, hs, hr⟩ := mem_filter.mp hE
      obtain ⟨h1, h2⟩ := hR ω E hs hr
      exact mem_biUnion.mpr ⟨E.card, Finset.mem_Icc.mpr ⟨hs.1.card_pos, hs.2.1⟩,
        mem_filter.mpr ⟨h1, h2⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  calc (∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ R ω E).card : ℝ))
      ≤ ∑ ω : CSample P N, ∑ j ∈ Finset.Icc 1 4,
          (((EE j).filter fun E => ∃ W ∈ WW j, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) :=
        sum_le_sum fun ω _ => hstep ω
    _ = ∑ j ∈ Finset.Icc 1 4, ∑ ω : CSample P N,
          (((EE j).filter fun E => ∃ W ∈ WW j, ∀ k ∈ E, crv ω k ⊆ W).card : ℝ) :=
        Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.Icc 1 4,
          ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ) := by
        refine sum_le_sum fun j hj => ?_
        have hj4 := (Finset.mem_Icc.mp hj).2
        have h1 := sum_card_into_le (by omega : 0 < P) hN j (EE j) (hEE j hj) (WW j) (hWW j hj)
        have h2 := simple_numeric hP hN hj4 (hab j hj).1 (hab j hj).2
        have hE : ((EE j).card : ℝ) ≤ ((2 * P * N : ℕ) : ℝ) ^ a j := by
          exact_mod_cast hcE j hj
        have hW : ((WW j).card : ℝ) ≤ ((N * 3 : ℕ) : ℝ) ^ b j := by
          exact_mod_cast hcW j hj
        have hX : (0 : ℝ) ≤ (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) := by positivity
        calc _ ≤ ((EE j).card : ℝ) * (WW j).card * (((6 * P * N).factorial : ℝ) *
                (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j)) := h1
          _ ≤ ((2 * P * N : ℕ) : ℝ) ^ a j * ((N * 3 : ℕ) : ℝ) ^ b j *
                (((6 * P * N).factorial : ℝ) *
                  (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j)) := by gcongr
          _ = ((2 * P * N : ℕ) : ℝ) ^ a j * ((N * 3 : ℕ) : ℝ) ^ b j *
                (((2 * j : ℕ) : ℝ) / (N * 3 : ℕ)) ^ (3 * j) *
                  ((6 * P * N).factorial : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 hF
    _ = _ := by simp; ring

open Classical in
/-- Short configurations through a fixed clause. -/
theorem sum_short_clause_le (hP : 1 ≤ P) (hN : 0 < N) (h8 : 8 ≤ N * 3)
    (t : Fin (2 * P * N)) :
    (∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ t ∈ E).card : ℝ)) ≤
      4 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ) := by
  refine sum_short_adj_le hP hN (fun _ E => t ∈ E)
    (fun j => ((univ : Finset (Fin (2 * P * N))).powersetCard j).filter fun E => t ∈ E)
    (fun j => (univ : Finset (Fin (N * 3))).powersetCard (2 * j))
    (fun j => j - 1) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j _ E hE
    exact (mem_powersetCard.mp (mem_filter.mp hE).1).2
  · intro j _ W hW
    exact (mem_powersetCard.mp hW).2
  · intro j hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
    have := card_powersetCard_mem_le t r
    rwa [Fintype.card_fin] at this
  · intro j _
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  · intro j hj
    obtain ⟨h1, h4⟩ := Finset.mem_Icc.mp hj
    constructor <;> omega
  · intro ω E hs ht
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ht⟩, ?_⟩
    obtain ⟨W, hW, hWc⟩ := Finset.exists_superset_card_eq hs.2.2
      (by rw [Fintype.card_fin]; have := hs.2.1; omega)
    exact ⟨W, mem_powersetCard.mpr ⟨subset_univ _, hWc⟩,
      fun k hk => (subset_biUnion_of_mem (crv ω) hk).trans hW⟩

open Classical in
/-- Short configurations through a fixed variable. -/
theorem sum_short_var_le (hP : 1 ≤ P) (hN : 0 < N) (h8 : 8 ≤ N * 3) (x : Fin (N * 3)) :
    (∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ x ∈ E.biUnion (crv ω)).card : ℝ)) ≤
      4 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ) := by
  refine sum_short_adj_le hP hN (fun ω E => x ∈ E.biUnion (crv ω))
    (fun j => (univ : Finset (Fin (2 * P * N))).powersetCard j)
    (fun j => ((univ : Finset (Fin (N * 3))).powersetCard (2 * j)).filter fun W => x ∈ W)
    (fun j => j) (fun j => 2 * j - 1) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j _ E hE
    exact (mem_powersetCard.mp hE).2
  · intro j _ W hW
    exact (mem_powersetCard.mp (mem_filter.mp hW).1).2
  · intro j _
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  · intro j hj
    have h1 := (Finset.mem_Icc.mp hj).1
    have := card_powersetCard_mem_le x (2 * j - 1)
    rwa [Fintype.card_fin, show 2 * j - 1 + 1 = 2 * j by omega] at this
  · intro j hj
    obtain ⟨h1, h4⟩ := Finset.mem_Icc.mp hj
    constructor <;> omega
  · intro ω E hs hx
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
    obtain ⟨W, hW, hWc⟩ := Finset.exists_superset_card_eq hs.2.2
      (by rw [Fintype.card_fin]; have := hs.2.1; omega)
    exact ⟨W, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hWc⟩, hW hx⟩,
      fun k hk => (subset_biUnion_of_mem (crv ω) hk).trans hW⟩

/-- A pin set adjacent to the pins of `E` in `ω` has a pin at a clause of `E` or at a copy of
a variable of `E`. -/
theorem exists_of_pAdj_cpin {A : Finset (CSlot P N × CPoint P N)} {ω : CSample P N}
    {E : Finset (Fin (2 * P * N))} (h : PAdj A (cpin ω E)) :
    ∃ p ∈ A, p.1.1 ∈ E ∨ p.2.1 ∈ E.biUnion (crv ω) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
  have hsE := (mem_product.mp hs).1
  refine ⟨p, hp, ?_⟩
  rcases hpq with h1 | h2
  · left; rw [h1]; exact hsE
  · right
    refine mem_biUnion.mpr ⟨s.1, hsE, ?_⟩
    have h2' : p.2 = ω s := h2
    rw [h2']
    exact mem_image.mpr ⟨s.2, mem_univ _, rfl⟩

open Classical in
/-- **The neighbourhood of a bad event has total size `O_P(1/N)`.** -/
theorem sum_card_holds_adj_le (hP : 1 ≤ P) (hN : 0 < N) (h8 : 8 ≤ N * 3)
    (A : Finset (CSlot P N × CPoint P N)) :
    (∑ B ∈ (cBadFam P N).filter (PAdj A),
        ((univ.filter fun ω : CSample P N => Holds ω B).card : ℝ)) ≤
      A.card * (8 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ)) := by
  refine (sum_card_holds_le (PAdj A)).trans ?_
  have hstep : ∀ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ PAdj A (cpin ω E)).card : ℝ) ≤
      ∑ p ∈ A, ((((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.1.1 ∈ E).card : ℝ) +
        (((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.2.1 ∈ E.biUnion (crv ω)).card : ℝ)) := by
    intro ω
    have hsub : ((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ PAdj A (cpin ω E)) ⊆
        A.biUnion fun p => ((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.1.1 ∈ E) ∪
          ((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.2.1 ∈ E.biUnion (crv ω)) := by
      intro E hE
      obtain ⟨hpow, hs, hadj⟩ := mem_filter.mp hE
      obtain ⟨p, hp, h⟩ := exists_of_pAdj_cpin hadj
      refine mem_biUnion.mpr ⟨p, hp, mem_union.mpr ?_⟩
      rcases h with h | h
      · exact Or.inl (mem_filter.mpr ⟨hpow, hs, h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hpow, hs, h⟩)
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∀ p ∈ A, ((((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.1.1 ∈ E) ∪
          ((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.2.1 ∈ E.biUnion (crv ω))).card) ≤
        ((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.1.1 ∈ E).card +
        ((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.2.1 ∈ E.biUnion (crv ω)).card :=
      fun p _ => card_union_le _ _
    exact_mod_cast h1.trans (sum_le_sum h2)
  calc (∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ PAdj A (cpin ω E)).card : ℝ))
      ≤ ∑ ω : CSample P N, ∑ p ∈ A, ((((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.1.1 ∈ E).card : ℝ) +
        (((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.2.1 ∈ E.biUnion (crv ω)).card : ℝ)) :=
        sum_le_sum fun ω _ => hstep ω
    _ = ∑ p ∈ A, ((∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.1.1 ∈ E).card : ℝ)) +
        ∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ p.2.1 ∈ E.biUnion (crv ω)).card : ℝ)) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun p _ => sum_add_distrib
    _ ≤ ∑ _p ∈ A, (4 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ) +
          4 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ)) :=
        sum_le_sum fun p _ => add_le_add (sum_short_clause_le hP hN h8 p.1.1)
          (sum_short_var_le hP hN h8 p.2.1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-! ### The lower bound -/

/-- **The constant**: `exp (−32 (54P)^4)`. -/
noncomputable def cSimpleC (P : ℕ) : ℝ := Real.exp (-(32 * (54 * (P : ℝ)) ^ 4))

theorem cSimpleC_pos (P : ℕ) : 0 < cSimpleC P := Real.exp_pos _

open Classical in
/-- **Simple samples are a positive fraction, explicit form**: for `P ≥ 1` and
`768 · 8^12 · P^4 ≤ 3N`, at least `exp (−32 (54P)^4) · (6PN)!` samples are simple. -/
theorem card_simple_configurations_ge (hP : 1 ≤ P) (hbig : 768 * P ^ 4 * 8 ^ 12 ≤ N * 3) :
    cSimpleC P * ((6 * P * N).factorial : ℝ) ≤
      ((univ.filter fun ω : CSample P N => CSimple ω).card : ℝ) := by
  have hP4 : 1 ≤ P ^ 4 := Nat.one_le_pow _ _ hP
  have hN3 : 768 ≤ N * 3 := by nlinarith
  have hN : 0 < N := by omega
  have h8 : 8 ≤ N * 3 := by omega
  have hF : (0 : ℝ) < ((6 * P * N).factorial : ℝ) := by positivity
  have hΩ : (Fintype.card (CSample P N) : ℝ) = ((6 * P * N).factorial : ℝ) := by
    rw [card_csample]
  have hM : 288 ≤ Fintype.card (CPoint P N) := by
    rw [card_cpoint]; nlinarith
  set bad := fun (B : Finset (CSlot P N × CPoint P N)) (ω : CSample P N) => Holds ω B
    with hbad
  set x : Finset (CSlot P N × CPoint P N) → ℝ := fun B =>
    4 * ((univ.filter fun ω : CSample P N => Holds ω B).card : ℝ) /
      Fintype.card (CSample P N) with hx
  have hx0 : ∀ B ∈ cBadFam P N, 0 ≤ x B := fun B _ => by rw [hx]; positivity
  have hsumx : ∀ T : Finset (Finset (CSlot P N × CPoint P N)),
      ∑ B ∈ T, x B = 4 * (∑ B ∈ T,
        ((univ.filter fun ω : CSample P N => Holds ω B).card : ℝ)) /
          ((6 * P * N).factorial : ℝ) := by
    intro T
    rw [hx, mul_sum, sum_div, hΩ]
  have hK : ((768 * P ^ 4 * 8 ^ 12 : ℕ) : ℝ) ≤ ((N * 3 : ℕ) : ℝ) := by exact_mod_cast hbig
  have hn : (0 : ℝ) < ((N * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N * 3)
  have hnb : ∀ A ∈ cBadFam P N, ∀ T ⊆ cBadFam P N, (∀ B ∈ T, PAdj A B) →
      ∑ B ∈ T, x B ≤ 1 / 2 := by
    intro A hA T hT hadj
    obtain ⟨ω₀, E, hs, rfl⟩ := mem_cBadFam.mp hA
    have hcard : ((cpin ω₀ E).card : ℝ) ≤ 12 := by
      exact_mod_cast (card_cpin_le ω₀ E).trans (by have := hs.2.1; omega)
    have hTsub : T ⊆ (cBadFam P N).filter (PAdj (cpin ω₀ E)) := fun B hB =>
      mem_filter.mpr ⟨hT hB, hadj B hB⟩
    have h1 : ∑ B ∈ T, ((univ.filter fun ω : CSample P N => Holds ω B).card : ℝ) ≤
        ∑ B ∈ (cBadFam P N).filter (PAdj (cpin ω₀ E)),
          ((univ.filter fun ω : CSample P N => Holds ω B).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => Nat.cast_nonneg _
    have h2 := sum_card_holds_adj_le hP hN h8 (cpin ω₀ E)
    rw [hsumx, div_le_iff₀ hF]
    have h3 : (cpin ω₀ E).card * (8 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) *
        ((6 * P * N).factorial : ℝ)) ≤
        12 * (8 * ((P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ)) * ((6 * P * N).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h4 : (P : ℝ) ^ 4 * 8 ^ 12 / (N * 3 : ℕ) ≤ 1 / 768 := by
      rw [div_le_div_iff₀ hn (by norm_num)]
      push_cast at hK ⊢
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hF.le
    linarith
  have hxhalf : ∀ B ∈ cBadFam P N, x B ≤ 1 / 2 := by
    intro B hB
    obtain ⟨ω₀, E, hs, rfl⟩ := mem_cBadFam.mp hB
    obtain ⟨t, ht⟩ := hs.1
    have hmem : ((t, (0 : Fin 3)), ω₀ (t, 0)) ∈ cpin ω₀ E :=
      mem_image.mpr ⟨(t, 0), mem_product.mpr ⟨ht, mem_univ _⟩, rfl⟩
    have := hnb _ hB {cpin ω₀ E} (singleton_subset_iff.mpr hB) (fun B' hB' => by
      rw [mem_singleton.mp hB']
      exact ⟨_, hmem, _, hmem, Or.inl rfl⟩)
    rwa [sum_singleton] at this
  have hneg : ∀ A ∈ cBadFam P N, ∀ S ⊆ cBadFam P N, (∀ B ∈ S, ¬ PAdj A B) →
      2 * ((badGood bad A S).card : ℝ) ≤ x A * (good bad S).card := by
    intro A hA S _ hna
    obtain ⟨ω₀, E, hs, rfl⟩ := mem_cBadFam.mp hA
    exact pin_lll_hyp ω₀ (cpin ω₀ E) (holds_cpin ω₀ E)
      ((card_cpin_le ω₀ E).trans (by have := hs.2.1; omega)) hM S hna
  have hlll := lll_prod bad PAdj x (cBadFam P N) hx0
    (fun B hB => (hxhalf B hB).trans (by norm_num)) hnb hneg
  have hexp := exp_le_prod_one_sub x (cBadFam P N) hx0 hxhalf
  have htot : ∑ B ∈ cBadFam P N, x B ≤ 16 * (54 * (P : ℝ)) ^ 4 := by
    rw [hsumx, div_le_iff₀ hF]
    have h1 := sum_card_holds_le (P := P) (N := N) (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h1
    have h2 := sum_cshortCount_le (P := P) hN h8 hP
    have h3 : (∑ ω : CSample P N, (((univ : Finset (Fin (2 * P * N))).powerset.filter
        fun E => Short (crv ω) E ∧ True).card : ℝ)) ≤
        ∑ ω : CSample P N, (cshortCount ω : ℝ) := by
      refine sum_le_sum fun ω _ => ?_
      unfold cshortCount
      have hsub : ((univ : Finset (Fin (2 * P * N))).powerset.filter
          fun E => Short (crv ω) E ∧ True) ⊆
          (univ : Finset (Fin (2 * P * N))).powerset.filter (Short (crv ω)) := fun E hE =>
        mem_filter.mpr ⟨(mem_filter.mp hE).1, (mem_filter.mp hE).2.1⟩
      exact_mod_cast card_le_card hsub
    linarith
  have hc : cSimpleC P ≤ ∏ B ∈ cBadFam P N, (1 - x B) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp
    linarith
  have hgood : ((good bad (cBadFam P N)).card : ℝ) ≤
      ((univ.filter fun ω : CSample P N => CSimple ω).card : ℝ) := by
    exact_mod_cast card_le_card fun ω hω =>
      mem_filter.mpr ⟨mem_univ _, cSimple_of_good hω⟩
  rw [hΩ] at hlll
  exact (mul_le_mul_of_nonneg_right hc hF.le).trans (hlll.trans hgood)

/-- **The named statement**: simple samples have probability at least `c`, eventually. -/
def CSimpleLB (P : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, c ≤ uniformProbability (fun ω : CSample P N => CSimple ω)

/-- **Simple samples have probability at least `exp (−32 (54P)^4)`**, for all large `N`. -/
theorem cSimpleLB (hP : 1 ≤ P) : CSimpleLB P (cSimpleC P) := by
  classical
  filter_upwards [eventually_ge_atTop (768 * P ^ 4 * 8 ^ 12)] with N hN
  have h := card_simple_configurations_ge (N := N) hP (by omega)
  have hF : (0 : ℝ) < ((6 * P * N).factorial : ℝ) := by positivity
  unfold uniformProbability
  rw [card_csample, le_div_iff₀ hF, Fintype.card_subtype]
  exact h

end Regular

end Redundancy
