import Redundancy.Xor.Defect

/-!
# The moved core of an inert substitution

When the substitution is the identity up to signs outside a small set, its moved core and its flips
are next to the exempt set. Used for Theorem 1.
-/

/-! ## Case (b2) with a small core

`OntoRule T σ` and `FoldRule T r A σ` are hypotheses 1 and 2 of `DefectFree`
(). The *core* of `σ` (`coreMoved σ`) is the set of variables not sent to a literal of
themselves.

* `near_of_uniqueNbr_core`: a constraint meeting the core in exactly one variable reads a variable
  of `nearVars T r A`. If the core variable is a constant, the other two sources are read once,
  so the constraint is not satisfied identically. If it is not, the constraint is sent onto a
  constraint sharing two variables with it, hence onto itself, and the variable is not moved.
* `even_moved_of_disjoint_core`: a constraint missing the core reads an even number of flipped
  variables (the violation is transported to the same constraint).
* `moved_card_le_of_core_small`: if every set of at most `s₁` variables has at least half as
  many unique neighbours, and every set of at least `s₀` variables is read oddly by a constraint
  outside any `L` given ones, then a substitution with the two rules and a core of at most `s₁`
  variables moves at most `216 · 19^r |A|` variables.
* `uniqueNbrs_quant`: the first hypothesis follows from `5/3` expansion and five readers per
  variable. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset RandomXor

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hypothesis 1 of `DefectFree`: constraints without constant variable are sent onto
constraints, with violations transported. -/
def OntoRule (T : ParityBoard n ι) (σ : LitSubst n) : Prop :=
  ∀ u, (∀ x ∈ vars T u, ∃ q, σ x = .inr q) → ∃ u', vars T u' = sources σ (vars T u) ∧
    ∀ v : Vertex n, u ∈ T.violated (σ.apply v) → u' ∈ T.violated v

/-- Hypothesis 2 of `DefectFree`: constraints with a constant variable read every source evenly,
or have all their sources in `nearVars T r A`. -/
def FoldRule (T : ParityBoard n ι) (r : ℕ) (A : Finset (Fin n)) (σ : LitSubst n) : Prop :=
  ∀ u, (∃ x ∈ vars T u, ∃ c, σ x = .inl c) →
    (∀ y, Even ((vars T u).filter fun p => y ∈ srcVar (σ p)).card) ∨
      sources σ (vars T u) ⊆ nearVars T r A

omit [Fintype ι] in
/-- Under local sparsity, two constraints sharing two variables are equal. -/
theorem eq_of_two_common {T : ParityBoard n ι} (hLS : LocallySparse T 2) {u u' : ι}
    (h : 2 ≤ (vars T u ∩ vars T u').card) : u = u' := by
  classical
  by_contra hne
  have h1 := hLS {u, u'} (by simp) (by rw [card_pair hne])
  rw [card_pair hne] at h1
  have h2 : ({u, u'} : Finset ι).biUnion (vars T) = vars T u ∪ vars T u' := by
    ext p
    simp
  have h3 := card_union_add_card_inter (vars T u) (vars T u')
  rw [h2] at h1
  rw [card_vars, card_vars] at h3
  omega

/-- **A unique neighbour of the core is near.** -/
theorem near_of_uniqueNbr_core {T : ParityBoard n ι} (hLS : LocallySparse T 2) {r : ℕ}
    {A : Finset (Fin n)} {σ : LitSubst n} (h1 : OntoRule T σ) (h2 : FoldRule T r A σ) {u : ι}
    (hu : (vars T u ∩ coreMoved σ).card = 1) : ¬ Disjoint (vars T u) (nearVars T r A) := by
  classical
  obtain ⟨j, hj⟩ := card_eq_one.mp hu
  have hjm : j ∈ vars T u ∩ coreMoved σ := by rw [hj]; exact mem_singleton_self j
  obtain ⟨hju, hjJ⟩ := mem_inter.mp hjm
  have hoth : ∀ i ∈ vars T u, i ≠ j → ∃ f, σ i = .inr (i, f) := by
    intro i hi hij
    refine not_mem_coreMoved.mp fun hiJ => hij ?_
    have hm : i ∈ vars T u ∩ coreMoved σ := mem_inter.mpr ⟨hi, hiJ⟩
    rw [hj] at hm
    exact mem_singleton.mp hm
  obtain ⟨i, hi, hij⟩ : ∃ i ∈ vars T u, i ≠ j := by
    have h3 : 1 < (vars T u).card := by rw [card_vars]; norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h3
    by_cases haj : a = j
    · exact ⟨b, hb, fun hbj => hab (haj.trans hbj.symm)⟩
    · exact ⟨a, ha, haj⟩
  obtain ⟨f, hf⟩ := hoth i hi hij
  have hisrc : ∀ i' ∈ vars T u, i' ≠ j → i' ∈ sources σ (vars T u) := by
    intro i' hi' hi'j
    obtain ⟨f', hf'⟩ := hoth i' hi' hi'j
    exact mem_biUnion.mpr ⟨i', hi', by rw [hf']; simp [srcVar]⟩
  by_cases hc : ∃ c, σ j = .inl c
  · obtain ⟨c, hc⟩ := hc
    rcases h2 u ⟨j, hju, c, hc⟩ with he | hn
    · exfalso
      have hfil : ((vars T u).filter fun p => i ∈ srcVar (σ p)) = {i} := by
        ext p
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hp, hip⟩
          by_cases hpj : p = j
          · rw [hpj, hc] at hip
            simp [srcVar] at hip
          · obtain ⟨fp, hfp⟩ := hoth p hp hpj
            rw [hfp] at hip
            have hip' : i = p := by simpa [srcVar] using hip
            exact hip'.symm
        · intro hpi
          rw [hpi]
          exact ⟨hi, by rw [hf]; simp [srcVar]⟩
      have he' := he i
      rw [hfil, card_singleton] at he'
      exact absurd he' (by decide)
    · exact not_disjoint_iff.mpr ⟨i, hi, hn (hisrc i hi hij)⟩
  · exfalso
    have hall : ∀ x ∈ vars T u, ∃ q, σ x = .inr q := by
      intro x hx
      by_cases hxj : x = j
      · rw [hxj]
        cases hσ : σ j with
        | inl c => exact absurd ⟨c, hσ⟩ hc
        | inr q => exact ⟨q, rfl⟩
      · obtain ⟨f', hf'⟩ := hoth x hx hxj
        exact ⟨_, hf'⟩
    obtain ⟨u', hu', -⟩ := h1 u hall
    have hsub : (vars T u).erase j ⊆ vars T u ∩ vars T u' := by
      intro x hx
      obtain ⟨hxj, hxu⟩ := mem_erase.mp hx
      refine mem_inter.mpr ⟨hxu, ?_⟩
      rw [hu']
      exact hisrc x hxu hxj
    have h2c := card_le_card hsub
    rw [card_erase_of_mem hju, card_vars] at h2c
    have huu : u = u' := eq_of_two_common hLS h2c
    rw [← huu] at hu'
    have hjs : j ∈ sources σ (vars T u) := by rw [← hu']; exact hju
    obtain ⟨z, hz, hjz⟩ := mem_biUnion.mp hjs
    by_cases hzj : z = j
    · rw [hzj] at hjz
      obtain ⟨q, hq⟩ := hall j hju
      rw [hq] at hjz
      have hjq : j = q.1 := by simpa [srcVar] using hjz
      refine mem_coreMoved.mp hjJ q.2 ?_
      rw [hq]
      exact congrArg Sum.inr (Prod.ext hjq.symm rfl)
    · obtain ⟨fz, hfz⟩ := hoth z hz hzj
      rw [hfz] at hjz
      have hjz' : j = z := by simpa [srcVar] using hjz
      exact hzj hjz'.symm

/-- **Flips are even off the core.** -/
theorem even_moved_of_disjoint_core {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    {σ : LitSubst n} (h1 : OntoRule T σ) {u : ι} (hu : Disjoint (vars T u) (coreMoved σ)) :
    Even (vars T u ∩ moved σ).card := by
  classical
  have hid : ∀ x ∈ vars T u, ∃ f, σ x = .inr (x, f) := fun x hx =>
    not_mem_coreMoved.mp (disjoint_left.mp hu hx)
  have hall : ∀ x ∈ vars T u, ∃ q, σ x = .inr q := fun x hx => by
    obtain ⟨f, hf⟩ := hid x hx
    exact ⟨_, hf⟩
  obtain ⟨u', hu', htr⟩ := h1 u hall
  have hsrc : sources σ (vars T u) = vars T u := by
    ext p
    simp only [sources, mem_biUnion]
    constructor
    · rintro ⟨x, hx, hp⟩
      obtain ⟨f, hf⟩ := hid x hx
      rw [hf] at hp
      have hpx : p = x := by simpa [srcVar] using hp
      rw [hpx]
      exact hx
    · intro hp
      obtain ⟨f, hf⟩ := hid p hp
      exact ⟨p, hp, by rw [hf]; simp [srcVar]⟩
  have huu : u' = u := eq_of_vars_eq hLS (hu'.trans hsrc)
  rw [huu] at htr
  obtain ⟨v, hv⟩ := exists_violated_of_noConst (T := T) (σ := σ) (u := u) hall
  have hv' := htr v hv
  have e : viol T (σ.apply v) u = viol T v u + ((vars T u ∩ moved σ).card : ZMod 2) := by
    rw [viol_eq, viol_eq]
    have hp : ∀ p ∈ vars T u,
        b2z (σ.apply v p) = b2z (v p) + if p ∈ moved σ then 1 else 0 := by
      intro p hp
      obtain ⟨f, hf⟩ := hid p hp
      have hm : p ∈ moved σ ↔ f = true := by simp [moved, hf]
      unfold LitSubst.apply
      rw [hf]
      cases f
      · rw [if_neg (by simp [hm])]
        simp [LitSubst.eval]
      · rw [if_pos (hm.mpr rfl)]
        show b2z (v p ^^ true) = b2z (v p) + 1
        cases v p <;> decide
    rw [sum_congr rfl hp, sum_add_distrib, Finset.sum_boole, filter_mem_eq_inter]
    ring
  rw [viol_of_mem hv, viol_of_mem hv'] at e
  refine (ZMod.natCast_eq_zero_iff_even).mp ?_
  linear_combination (-1 : ZMod 2) * e

/-- **A small core forces few moved variables**, given unique neighbours with a rate and a
kernel statement with exemptions. -/
theorem moved_card_le_of_core_small {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) {r s₀ s₁ L : ℕ}
    {A : Finset (Fin n)} {σ : LitSubst n} (h1 : OntoRule T σ) (h2 : FoldRule T r A σ)
    (hUN : ∀ M : Finset (Fin n), M.card ≤ s₁ → M.card ≤ 2 * (uniqueNbrs T M).card)
    (hTK : ∀ S : Finset (Fin n), s₀ ≤ S.card → ∀ O : Finset ι, O.card ≤ L →
      ∃ u, u ∉ O ∧ Odd (vars T u ∩ S).card)
    (hcore : (coreMoved σ).card ≤ s₁) (hL : 1296 * (19 ^ r * A.card) ≤ L)
    (hs : 216 * (19 ^ r * A.card) + s₀ ≤ s₁) :
    (moved σ).card ≤ 216 * (19 ^ r * A.card) := by
  classical
  have hB := card_nearVars_le hdeg r A
  have hUJ : uniqueNbrs T (coreMoved σ) ⊆ touch T (nearVars T r A) := fun u hu =>
    mem_filter.mpr ⟨mem_univ _, near_of_uniqueNbr_core hLS h1 h2 (mem_filter.mp hu).2⟩
  have hJ : (coreMoved σ).card ≤ 216 * (19 ^ r * A.card) := by
    have a := hUN _ hcore
    have b := card_le_card hUJ
    have c := card_touch_le hdeg (nearVars T r A)
    omega
  have hJm := coreMoved_subset_moved σ
  have hFl : (moved σ \ coreMoved σ).card < s₀ := by
    by_contra hge
    obtain ⟨u, huO, hodd⟩ := hTK _ (not_lt.mp hge) (touch T (coreMoved σ)) (by
      have := card_touch_le hdeg (coreMoved σ)
      omega)
    have hdis : Disjoint (vars T u) (coreMoved σ) := by
      by_contra hd
      exact huO (mem_filter.mpr ⟨mem_univ _, hd⟩)
    have he := even_moved_of_disjoint_core hLS h1 hdis
    have heq : vars T u ∩ (moved σ \ coreMoved σ) = vars T u ∩ moved σ := by
      ext p
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hp, hm, -⟩
        exact ⟨hp, hm⟩
      · rintro ⟨hp, hm⟩
        exact ⟨hp, hm, fun hJ' => disjoint_left.mp hdis hp hJ'⟩
    rw [heq] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) he
  have hmc : (moved σ).card ≤ s₁ := by
    have := card_sdiff_add_card_eq_card hJm
    omega
  have hUM : uniqueNbrs T (moved σ) ⊆ touch T (nearVars T r A) := by
    intro u hu
    have hu1 := (mem_filter.mp hu).2
    by_cases hdis : Disjoint (vars T u) (coreMoved σ)
    · have he := even_moved_of_disjoint_core hLS h1 hdis
      rw [hu1] at he
      exact absurd he (by decide)
    · obtain ⟨j, hju, hjJ⟩ := not_disjoint_iff.mp hdis
      have hsub : vars T u ∩ coreMoved σ ⊆ vars T u ∩ moved σ :=
        inter_subset_inter (Subset.refl _) hJm
      have hc1 : (vars T u ∩ coreMoved σ).card = 1 := by
        have a := card_le_card hsub
        have b : 0 < (vars T u ∩ coreMoved σ).card :=
          card_pos.mpr ⟨j, mem_inter.mpr ⟨hju, hjJ⟩⟩
        omega
      exact mem_filter.mpr ⟨mem_univ _, near_of_uniqueNbr_core hLS h1 h2 hc1⟩
  have a := hUN _ hmc
  have b := card_le_card hUM
  have c := card_touch_le hdeg (nearVars T r A)
  omega

omit [DecidableEq ι] in
/-- **Unique neighbours with a rate**, from `5/3` expansion and five readers per variable: a set
`M` of variables with `6 |M| ≤ R` has at least `|M| / 2` constraints meeting it exactly once. -/
theorem uniqueNbrs_quant {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hdeg5 : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {R : ℕ}
    (hexp : ∀ E : Finset ι, E.Nonempty → E.card ≤ R →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (M : Finset (Fin n)) (hM : 6 * M.card ≤ R) : M.card ≤ 2 * (uniqueNbrs T M).card := by
  classical
  set E₂ : Finset ι := univ.filter fun u => 2 ≤ (vars T u ∩ M).card with hE₂
  have hcount : ∑ p ∈ M, (univ.filter fun u => p ∈ vars T u).card =
      ∑ u : ι, (vars T u ∩ M).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_comm]
  have h5 : 5 * M.card ≤ ∑ p ∈ M, (univ.filter fun u => p ∈ vars T u).card := by
    have := sum_le_sum fun p (_ : p ∈ M) => hdeg5 p
    rwa [sum_const, smul_eq_mul, mul_comm] at this
  have hpt : ∀ u : ι, (vars T u ∩ M).card ≤
      (if (vars T u ∩ M).card = 1 then 1 else 0) + 3 * (if 2 ≤ (vars T u ∩ M).card then 1 else 0)
          := by
    intro u
    have h3 : (vars T u ∩ M).card ≤ 3 := by
      have := card_le_card (inter_subset_left (s₁ := vars T u) (s₂ := M))
      rwa [card_vars] at this
    split_ifs <;> omega
  have hsum : ∑ u : ι, (vars T u ∩ M).card ≤ (uniqueNbrs T M).card + 3 * E₂.card := by
    refine (sum_le_sum fun u _ => hpt u).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter]
    exact le_refl _
  have hE₂t : E₂ ⊆ touch T M := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, fun hd => ?_⟩
    have h2 := (mem_filter.mp hu).2
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at h2
    omega
  have hE₂c : E₂.card ≤ 6 * M.card := (card_le_card hE₂t).trans (card_touch_le hdeg M)
  have hE₂ : 2 * E₂.card ≤ 3 * M.card := by
    rcases E₂.eq_empty_or_nonempty with he | hne
    · rw [he, card_empty]
      omega
    · have h1 := hexp E₂ hne (hE₂c.trans hM)
      have hsub : E₂.biUnion (vars T) ⊆ M ∪ E₂.biUnion fun u => vars T u \ M := by
        intro p hp
        obtain ⟨u, hu, hpu⟩ := mem_biUnion.mp hp
        by_cases hpM : p ∈ M
        · exact mem_union_left _ hpM
        · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hpu, hpM⟩⟩)
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      have h3 : (E₂.biUnion fun u => vars T u \ M).card ≤ E₂.card := by
        refine card_biUnion_le.trans ?_
        have : ∀ u ∈ E₂, (vars T u \ M).card ≤ 1 := by
          intro u hu
          have h2' := (mem_filter.mp hu).2
          have h4 := card_sdiff_add_card_inter (vars T u) M
          rw [card_vars] at h4
          omega
        have := sum_le_sum this
        rwa [sum_const, smul_eq_mul, mul_one] at this
      omega
  omega

/-- **The small-core branch of `DefectFree`**, with the unique neighbours supplied by
expansion: a substitution with the two rules whose core has at most `s₁` variables moves at
most `216 · 19^r |A|` variables. The kernel statement `hTK` (with `L` exemptions) is a
hypothesis. -/
theorem movesAtMost_of_core_small {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hdeg5 : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) {R : ℕ}
    (hexp : ∀ E : Finset ι, E.Nonempty → E.card ≤ R →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card) {r s₀ s₁ L : ℕ}
    {A : Finset (Fin n)} {σ : LitSubst n} (h1 : OntoRule T σ) (h2 : FoldRule T r A σ)
    (hTK : ∀ S : Finset (Fin n), s₀ ≤ S.card → ∀ O : Finset ι, O.card ≤ L →
      ∃ u, u ∉ O ∧ Odd (vars T u ∩ S).card)
    (hR : 6 * s₁ ≤ R) (hcore : (coreMoved σ).card ≤ s₁)
    (hL : 1296 * (19 ^ r * A.card) ≤ L) (hs : 216 * (19 ^ r * A.card) + s₀ ≤ s₁) :
    MovesAtMost (216 * (19 ^ r * A.card)) σ :=
  moved_card_le_of_core_small hLS hdeg h1 h2
    (fun M hM => uniqueNbrs_quant hdeg hdeg5 hexp M (by omega)) hTK hcore hL hs

end XorRigidity

end Redundancy
