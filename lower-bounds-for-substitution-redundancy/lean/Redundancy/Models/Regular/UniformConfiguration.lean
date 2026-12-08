import Redundancy.Cnf.LargeWitness.CountLayered

/-!
# The random regular sign-balanced 3-CNF

The configuration model: every literal has exactly `P` copies and the `6PN` copies are cut into
`2PN` clauses by a uniform bijection. Serves Theorem 2 and Appendix A.
-/

/-! ## The regular configuration model

`n = 3N` variables. A **literal copy** is `(x, b, i)`: variable `x`, sign
`b`, copy number `i < P`; there are `6PN` copies. A **slot** is `(t, c)`: clause `t < 2PN`,
corner `c < 3`. A **sample** is a bijection from slots to copies (`CSample P N`), uniform.
Clause `t` reads the three copies at its slots; `cvar`, `csgn` are their variables and signs,
`crv ω t` its set of variables.

* **Cleanup** (`cdeleted`) is `RandomXor.deleted` on `crv ω`, : one clause of each
  inclusion-minimal set of `1 ≤ j ≤ 4` clauses on at most `2j` variables. A clause with a
  repeated variable is such a set with `j = 1`, so every kept clause reads three distinct
  variables (`cvar_injective_of_kept`).
* **The formula** `cfgF ω` is the set of forbidden faces of the kept clauses.
* Deterministic fields: `cfgF_supp3`, `cfgF_deg` (degree at most `2P`), `cfgF_ls`; also
  `cfgF_signDeg` (at most `P` clauses per literal).
* **`CfgStructureWhp P μn`**: the open statement, that `UniformStructure P N μn (cfgF ω)` holds
  with probability `→ 1`. By the three theorems above it is a statement about the seven
  remaining fields: `unsat`, `bal`, `sparse`, `exp53`, `expD`, `h1`, `h2`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### The model -/

/-- A literal copy: variable, sign, copy number. -/
abbrev CPoint (P N : ℕ) := Fin (N * 3) × Bool × Fin P

/-- A slot: clause and corner. -/
abbrev CSlot (P N : ℕ) := Fin (2 * P * N) × Fin 3

/-- **A sample of the regular configuration model**: a bijection from slots to literal
copies. -/
abbrev CSample (P N : ℕ) := CSlot P N ≃ CPoint P N

/-- The variable at corner `c` of clause `t`. -/
def cvar (ω : CSample P N) (t : Fin (2 * P * N)) (c : Fin 3) : Fin (N * 3) := (ω (t, c)).1

/-- The sign at corner `c` of clause `t`. -/
def csgn (ω : CSample P N) (t : Fin (2 * P * N)) (c : Fin 3) : Bool := (ω (t, c)).2.1

/-- The variables of clause `t`. -/
def crv (ω : CSample P N) (t : Fin (2 * P * N)) : Finset (Fin (N * 3)) :=
  univ.image (cvar ω t)

/-- **The deleted clauses** (cleanup). -/
noncomputable def cdeleted (ω : CSample P N) : Finset (Fin (2 * P * N)) := deleted (crv ω)

/-- **A kept clause reads three distinct variables.** -/
theorem cvar_injective_of_kept {ω : CSample P N} {t : Fin (2 * P * N)}
    (ht : t ∉ cdeleted ω) : Function.Injective (cvar ω t) := by
  classical
  by_contra hinj
  have hlt : (crv ω t).card < 3 := by
    have h := Finset.card_image_le (s := (univ : Finset (Fin 3))) (f := cvar ω t)
    rw [card_univ, Fintype.card_fin] at h
    rcases Nat.lt_or_ge (crv ω t).card 3 with h3 | h3
    · exact h3
    · have hI := Finset.card_image_iff.mp
        ((le_antisymm h h3).trans (by rw [card_univ, Fintype.card_fin]))
      exact absurd (fun a b hab => hI (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab)
        hinj
  refine not_short_of_disjoint (V := crv ω) (E := {t}) (fun k hk => ?_)
    ⟨singleton_nonempty t, by simp, ?_⟩
  · rw [mem_singleton.mp hk]; exact ht
  · rw [singleton_biUnion, card_singleton]; omega

open Classical in
/-- The forbidden face of clause `t` (the whole cube if `t` repeats a variable). -/
noncomputable def cclause (ω : CSample P N) (t : Fin (2 * P * N)) : Pattern (N * 3) :=
  if h : Function.Injective (cvar ω t) then
    { fixed := univ.image fun c => (cvar ω t c, csgn ω t c)
      consistent := by
        rintro i ⟨h1, h2⟩
        obtain ⟨c, -, hc⟩ := mem_image.mp h1
        obtain ⟨c', -, hc'⟩ := mem_image.mp h2
        have e1 := (Prod.ext_iff.mp hc).1
        have e2 := (Prod.ext_iff.mp hc').1
        have hcc : c = c' := h (e1.trans e2.symm)
        subst hcc
        have := (Prod.ext_iff.mp hc).2.symm.trans (Prod.ext_iff.mp hc').2
        simp at this }
  else Pattern.empty _

theorem support_cclause {ω : CSample P N} {t : Fin (2 * P * N)}
    (h : Function.Injective (cvar ω t)) : (cclause ω t).support = crv ω t := by
  classical
  ext x
  rw [Pattern.mem_support_iff]
  simp only [cclause, dif_pos h, crv, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨b, c, hc, -⟩; exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩; exact ⟨csgn ω t c, c, hc, rfl⟩

open Classical in
/-- **The formula of a sample**: the forbidden faces of the kept clauses. -/
noncomputable def cfgF (ω : CSample P N) : Finset (Pattern (N * 3)) :=
  (univ.filter fun t => t ∉ cdeleted ω).image (cclause ω)

theorem mem_cfgF {ω : CSample P N} {Q : Pattern (N * 3)} :
    Q ∈ cfgF ω ↔ ∃ t, t ∉ cdeleted ω ∧ cclause ω t = Q := by
  classical
  simp [cfgF]

/-! ### The deterministic fields -/

theorem cfgF_supp3 (ω : CSample P N) : ∀ Q ∈ cfgF ω, Q.support.card = 3 := by
  classical
  intro Q hQ
  obtain ⟨t, ht, rfl⟩ := mem_cfgF.mp hQ
  have hinj := cvar_injective_of_kept ht
  rw [support_cclause hinj, crv, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **Degree at most `2P`.** -/
theorem cfgF_deg (ω : CSample P N) (x : Fin (N * 3)) :
    ((cfgF ω).filter fun Q => x ∈ Q.support).card ≤ 2 * P := by
  classical
  have hsub : (cfgF ω).filter (fun Q => x ∈ Q.support) ⊆
      ((univ : Finset (Bool × Fin P)).image fun p => (ω.symm (x, p.1, p.2)).1).image
        (cclause ω) := by
    intro Q hQ
    obtain ⟨hQF, hx⟩ := mem_filter.mp hQ
    obtain ⟨t, ht, rfl⟩ := mem_cfgF.mp hQF
    rw [support_cclause (cvar_injective_of_kept ht)] at hx
    obtain ⟨c, -, hc⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨t, mem_image.mpr ⟨((ω (t, c)).2.1, (ω (t, c)).2.2), mem_univ _, ?_⟩,
      rfl⟩
    have : (x, (ω (t, c)).2.1, (ω (t, c)).2.2) = ω (t, c) := by
      rw [← hc]; rfl
    rw [this, Equiv.symm_apply_apply]
  refine (card_le_card hsub).trans (card_image_le.trans (card_image_le.trans ?_))
  simp [Fintype.card_prod]

/-- **At most `P` clauses forbid each literal** (the copies of the literal). -/
theorem cfgF_signDeg (ω : CSample P N) (x : Fin (N * 3)) (b : Bool) :
    ((cfgF ω).filter fun Q => (x, b) ∈ Q.fixed).card ≤ P := by
  classical
  have hsub : (cfgF ω).filter (fun Q => (x, b) ∈ Q.fixed) ⊆
      ((univ : Finset (Fin P)).image fun i => (ω.symm (x, b, i)).1).image (cclause ω) := by
    intro Q hQ
    obtain ⟨hQF, hx⟩ := mem_filter.mp hQ
    obtain ⟨t, ht, rfl⟩ := mem_cfgF.mp hQF
    simp only [cclause, dif_pos (cvar_injective_of_kept ht), mem_image, mem_univ, true_and,
      Prod.mk.injEq] at hx
    obtain ⟨c, hc1, hc2⟩ := hx
    refine mem_image.mpr ⟨t, mem_image.mpr ⟨(ω (t, c)).2.2, mem_univ _, ?_⟩, rfl⟩
    have : (x, b, (ω (t, c)).2.2) = ω (t, c) := by
      rw [← hc1, ← hc2]; rfl
    rw [this, Equiv.symm_apply_apply]
  refine (card_le_card hsub).trans (card_image_le.trans (card_image_le.trans ?_))
  simp

/-- Every subset of the formula is the image of a set of kept clauses. -/
theorem exists_slots_of_subset {ω : CSample P N} {E : Finset (Pattern (N * 3))}
    (hE : E ⊆ cfgF ω) : ∃ K : Finset (Fin (2 * P * N)), (∀ k ∈ K, k ∉ cdeleted ω) ∧
      K.card = E.card ∧ K.biUnion (crv ω) = E.biUnion Pattern.support := by
  classical
  have hch : ∀ Q : E, ∃ k, k ∉ cdeleted ω ∧ cclause ω k = Q.1 :=
    fun Q => mem_cfgF.mp (hE Q.2)
  choose f hf1 hf2 using hch
  have hsupp : ∀ Q : E, crv ω (f Q) = Q.1.support := fun Q => by
    rw [← hf2 Q, support_cclause (cvar_injective_of_kept (hf1 Q))]
  refine ⟨E.attach.image f, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hk
    exact hf1 Q
  · rw [Finset.card_image_of_injective _ (fun Q Q' h => Subtype.ext (by
      rw [← hf2 Q, ← hf2 Q', h])), Finset.card_attach]
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨k, ⟨Q, rfl⟩, hx⟩
      exact ⟨Q.1, Q.2, by rw [← hsupp Q]; exact hx⟩
    · rintro ⟨Q, hQ, hx⟩
      exact ⟨f ⟨Q, hQ⟩, ⟨⟨Q, hQ⟩, rfl⟩, by rw [hsupp ⟨Q, hQ⟩]; exact hx⟩

/-- **Local sparsity at four after cleanup.** -/
theorem cfgF_ls (ω : CSample P N) : ∀ E ⊆ cfgF ω, E.Nonempty → E.card ≤ 4 →
    2 * E.card + 1 ≤ (E.biUnion Pattern.support).card := by
  intro E hE hne h4
  obtain ⟨K, hK, hKc, hKv⟩ := exists_slots_of_subset hE
  by_contra hlt
  have hlt' : (E.biUnion Pattern.support).card ≤ 2 * E.card := Nat.le_of_lt_succ (not_le.mp hlt)
  have h1 : K.Nonempty := Finset.card_pos.mp (hKc ▸ hne.card_pos)
  have h2 : K.card ≤ 4 := hKc ▸ h4
  have h3 : (K.biUnion (crv ω)).card ≤ 2 * K.card := by rw [hKv, hKc]; exact hlt'
  exact RandomXor.not_short_of_disjoint (V := crv ω) (E := K) hK ⟨h1, h2, h3⟩

/-! ### The open statement and the conditional lower bound -/

end Regular

end Redundancy
