import Redundancy.Models.Regular.ConfigurationSimpleLowerBound

/-!
# From samples to formulas

The formula of a simple sample of the configuration model is a simple regular 3-CNF, and every
simple regular 3-CNF is the formula of exactly `(2PN)! · 6^(2PN) · (P!)^(6N)` samples
(`card_configuration_fibre`). Serves Appendix A.
-/

/-! ## The fibre of `ω ↦ cfgRaw ω` over a simple regular formula

`FSimple P N F`: `F` is a set of faces (clauses) on `3N` variables such that

* every clause has exactly three literals (`width3`);
* every one of the `6N` literals lies in exactly `P` clauses (`reg`);
* any `1 ≤ j ≤ 4` clauses read at least `2j + 1` variables (`girth`).

No sample, no labelling and no selector enters this definition. Consequences: the three
variables of a clause are distinct, `|F| = 2PN` (`FSimple.card_eq`), two clauses share at most
one variable. proves that `girth` says exactly: the hypergraph of variable sets has no
Berge cycle of length 2, 3 or 4.

* `fSimple_cfgRaw`: a simple sample has a simple regular raw formula.
* **`card_configuration_fibre`**: for `FSimple P N F`, exactly `(2PN)! · 6^(2PN) · (P!)^(6N)`
  samples `ω` are
  simple with `cfgRaw ω = F`. The three factors: the order of the clauses, the order of the
  three corners of each clause, the numbering of the `P` occurrences of each literal. The proof
  is an explicit bijection `fsample` from the type `FData` of such triples of choices.
* `fSimpleSet P N`: the finite set of simple regular formulas; `mem_fSimpleSet`.
* **`card_simple_filter`**: for every property `Q` of formulas,
  `#{ω simple : Q (cfgRaw ω)} = (2PN)! · 6^(2PN) · (P!)^(6N) · #{F simple regular : Q F}`.
  So the uniform measure on simple samples pushes forward to the uniform measure on simple
  regular formulas. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold

variable {P N : ℕ}

/-! ### Simple regular formulas -/

/-- **A simple `2P`-regular sign-balanced 3-CNF on `3N` variables**, as a set of faces: three
literals per clause, every literal in exactly `P` clauses, any `1 ≤ j ≤ 4` clauses read at
least `2j + 1` variables. -/
structure FSimple (P N : ℕ) (F : Finset (Pattern (N * 3))) : Prop where
  width3 : ∀ Q ∈ F, Q.fixed.card = 3
  reg : ∀ l : Fin (N * 3) × Bool, (F.filter fun Q : Pattern (N * 3) => l ∈ Q.fixed).card = P
  girth : ∀ E ⊆ F, E.Nonempty → E.card ≤ 4 →
    2 * E.card + 1 ≤ (E.biUnion Pattern.support).card

/-- Two fixed pairs of a face on the same variable are equal. -/
theorem fixed_eq_of_fst_eq {n : ℕ} {Q : Pattern n} {l l' : Fin n × Bool} (h : l ∈ Q.fixed)
    (h' : l' ∈ Q.fixed) (e : l.1 = l'.1) : l = l' := by
  obtain ⟨x, b⟩ := l
  obtain ⟨x', b'⟩ := l'
  simp only at e
  subst e
  have hc := Q.consistent x
  cases b <;> cases b' <;> simp_all

theorem mem_fixed_cclause {ω : CSample P N} (hs : CSimple ω) (t : Fin (2 * P * N))
    (c : Fin 3) : (cvar ω t c, csgn ω t c) ∈ (cclause ω t).fixed := by
  classical
  simp only [cclause, dif_pos (cvar_injective_of_simple hs t)]
  exact mem_image_of_mem _ (mem_univ c)

theorem mem_fixed_cclause_iff {ω : CSample P N} (hs : CSimple ω) (t : Fin (2 * P * N))
    (l : Fin (N * 3) × Bool) :
    l ∈ (cclause ω t).fixed ↔ ∃ c, (cvar ω t c, csgn ω t c) = l := by
  classical
  simp only [cclause, dif_pos (cvar_injective_of_simple hs t), mem_image, mem_univ, true_and]

theorem mem_cfgRaw {ω : CSample P N} {Q : Pattern (N * 3)} :
    Q ∈ cfgRaw ω ↔ ∃ t, cclause ω t = Q := by
  classical
  unfold cfgRaw
  simp

/-- **The raw formula of a simple sample is a simple regular formula.** -/
theorem fSimple_cfgRaw {ω : CSample P N} (h : CSimple ω) : FSimple P N (cfgRaw ω) where
  width3 := fun Q hQ => by
    obtain ⟨t, rfl⟩ := mem_cfgRaw.mp hQ
    exact card_fixed_cclause_of_simple h t
  reg := fun l => cfgRaw_signDeg_of_simple h l.1 l.2
  girth := by
    rw [← cfgF_eq_cfgRaw h]
    exact cfgF_ls ω

/-- **A simple regular formula has exactly `2PN` clauses** (density `2P/3`). -/
theorem FSimple.card_eq {F : Finset (Pattern (N * 3))} (hF : FSimple P N F) :
    F.card = 2 * P * N := by
  classical
  have hsum : ∑ l : Fin (N * 3) × Bool,
      (F.filter fun Q : Pattern (N * 3) => l ∈ Q.fixed).card =
      ∑ Q ∈ F, Q.fixed.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    simp
  rw [sum_congr rfl fun l _ => hF.reg l, sum_const_nat hF.width3, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at hsum
  have e : N * 3 * 2 * P = 2 * P * N * 3 := by ring
  omega

/-! ### The data of a sample over a formula -/

/-- **The choices that turn a formula into a sample**: an order of the clauses, an order of
the three literals of each clause, a numbering of the `P` clauses of each literal. -/
abbrev FData (P N : ℕ) (F : Finset (Pattern (N * 3))) : Type :=
  (Σ e : Fin (2 * P * N) ≃ {Q // Q ∈ F}, ∀ t, Fin 3 ≃ {l // l ∈ (e t).1.fixed}) ×
    (∀ l : Fin (N * 3) × Bool,
      Fin P ≃ {Q // Q ∈ F.filter fun Q : Pattern (N * 3) => l ∈ Q.fixed})

theorem card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial :=
  Fintype.card_equiv (Fintype.equivOfCardEq h)

/-- **The number of choices**: `(2PN)! · 6^(2PN) · (P!)^(6N)`. -/
theorem card_fData {F : Finset (Pattern (N * 3))} (hF : FSimple P N F) :
    Fintype.card (FData P N F) =
      (2 * P * N).factorial * 6 ^ (2 * P * N) * P.factorial ^ (N * 3 * 2) := by
  classical
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_pi]
  have h1 : ∀ e : Fin (2 * P * N) ≃ {Q // Q ∈ F},
      Fintype.card (∀ t, Fin 3 ≃ {l // l ∈ (e t).1.fixed}) = 6 ^ (2 * P * N) := by
    intro e
    rw [Fintype.card_pi]
    have : ∀ t : Fin (2 * P * N), Fintype.card (Fin 3 ≃ {l // l ∈ (e t).1.fixed}) = 6 := by
      intro t
      rw [card_equiv_of_card_eq (by rw [Fintype.card_coe, hF.width3 _ (e t).2,
        Fintype.card_fin]), Fintype.card_fin]
      rfl
    rw [prod_congr rfl fun t _ => this t, prod_const, card_univ, Fintype.card_fin]
  have h2 : ∀ l : Fin (N * 3) × Bool,
      Fintype.card (Fin P ≃ {Q // Q ∈ F.filter fun Q : Pattern (N * 3) => l ∈ Q.fixed}) =
        P.factorial := by
    intro l
    rw [card_equiv_of_card_eq (by rw [Fintype.card_coe, hF.reg l, Fintype.card_fin]),
      Fintype.card_fin]
  rw [sum_congr rfl fun e _ => h1 e, prod_congr rfl fun l _ => h2 l, sum_const, prod_const,
    card_univ, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    card_equiv_of_card_eq (by rw [Fintype.card_coe, hF.card_eq, Fintype.card_fin]),
    Fintype.card_fin]

variable {F : Finset (Pattern (N * 3))}

/-- The copy read at a slot. -/
def fpt (d : FData P N F) (s : CSlot P N) : CPoint P N :=
  ((d.1.2 s.1 s.2).1.1, (d.1.2 s.1 s.2).1.2,
    (d.2 (d.1.2 s.1 s.2).1).symm
      ⟨(d.1.1 s.1).1, mem_filter.mpr ⟨(d.1.1 s.1).2, (d.1.2 s.1 s.2).2⟩⟩)

theorem copy_inj (lam : ∀ l : Fin (N * 3) × Bool,
      Fin P ≃ {Q // Q ∈ F.filter fun Q : Pattern (N * 3) => l ∈ Q.fixed})
    {l l' : Fin (N * 3) × Bool} {Q Q' : Pattern (N * 3)}
    (h : Q ∈ F.filter fun Q : Pattern (N * 3) => l ∈ Q.fixed)
    (h' : Q' ∈ F.filter fun Q : Pattern (N * 3) => l' ∈ Q.fixed)
    (hl : l = l') (hc : (lam l).symm ⟨Q, h⟩ = (lam l').symm ⟨Q', h'⟩) : Q = Q' := by
  subst hl
  exact congrArg Subtype.val ((lam l).symm.injective hc)

theorem fpt_injective (d : FData P N F) : Function.Injective (fpt d) := by
  rintro ⟨t, c⟩ ⟨t', c'⟩ h
  simp only [fpt, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hl : (d.1.2 t c).1 = (d.1.2 t' c').1 := Prod.ext h1 h2
  have hQ : (d.1.1 t).1 = (d.1.1 t').1 := copy_inj d.2 _ _ hl h3
  have ht : t = t' := d.1.1.injective (Subtype.ext hQ)
  subst ht
  have hc : c = c' := (d.1.2 t).injective (Subtype.ext hl)
  rw [hc]

theorem fpt_bijective (d : FData P N F) : Function.Bijective (fpt d) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fpt_injective d, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **The sample of a choice.** -/
noncomputable def fsample (d : FData P N F) : CSample P N :=
  Equiv.ofBijective (fpt d) (fpt_bijective d)

theorem cvar_fsample (d : FData P N F) (t : Fin (2 * P * N)) (c : Fin 3) :
    cvar (fsample d) t c = (d.1.2 t c).1.1 := rfl

theorem csgn_fsample (d : FData P N F) (t : Fin (2 * P * N)) (c : Fin 3) :
    csgn (fsample d) t c = (d.1.2 t c).1.2 := rfl

theorem cvar_fsample_injective (d : FData P N F) (t : Fin (2 * P * N)) :
    Function.Injective (cvar (fsample d) t) := by
  intro c c' h
  rw [cvar_fsample, cvar_fsample] at h
  exact (d.1.2 t).injective (Subtype.ext (fixed_eq_of_fst_eq (d.1.2 t c).2 (d.1.2 t c').2 h))

theorem cclause_fsample (d : FData P N F) (t : Fin (2 * P * N)) :
    cclause (fsample d) t = (d.1.1 t).1 := by
  classical
  refine Pattern.eq_of_fixed_eq ?_
  simp only [cclause, dif_pos (cvar_fsample_injective d t)]
  ext l
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact (d.1.2 t c).2
  · intro hl
    refine ⟨(d.1.2 t).symm ⟨l, hl⟩, ?_⟩
    rw [cvar_fsample, csgn_fsample, Equiv.apply_symm_apply]

theorem cfgRaw_fsample (d : FData P N F) : cfgRaw (fsample d) = F := by
  ext Q
  rw [mem_cfgRaw]
  constructor
  · rintro ⟨t, rfl⟩
    rw [cclause_fsample]
    exact (d.1.1 t).2
  · intro hQ
    refine ⟨d.1.1.symm ⟨Q, hQ⟩, ?_⟩
    rw [cclause_fsample, Equiv.apply_symm_apply]

theorem cSimple_fsample (hF : FSimple P N F) (d : FData P N F) : CSimple (fsample d) := by
  classical
  rw [cSimple_iff]
  rintro E ⟨hne, h4, hE⟩
  have hinj : Function.Injective fun t : Fin (2 * P * N) => (d.1.1 t).1 :=
    fun t t' h => d.1.1.injective (Subtype.ext h)
  have hcrv : ∀ t, crv (fsample d) t = (d.1.1 t).1.support := fun t => by
    rw [← support_cclause (cvar_fsample_injective d t), cclause_fsample]
  have hg := hF.girth (E.image fun t => (d.1.1 t).1)
    (fun Q hQ => by
      obtain ⟨t, -, rfl⟩ := mem_image.mp hQ
      exact (d.1.1 t).2)
    (hne.image _) (by rw [card_image_of_injective _ hinj]; exact h4)
  rw [card_image_of_injective _ hinj, image_biUnion] at hg
  rw [biUnion_congr rfl fun t _ => hcrv t] at hE
  omega

/-! ### The map `FData → fibre` is a bijection -/

theorem fsample_injective : Function.Injective (fsample (P := P) (F := F)) := by
  rintro ⟨⟨e, κ⟩, lam⟩ ⟨⟨e', κ'⟩, lam'⟩ h
  have he : e = e' := by
    refine Equiv.ext fun t => Subtype.ext ?_
    have h1 := cclause_fsample (⟨⟨e, κ⟩, lam⟩ : FData P N F) t
    have h2 := cclause_fsample (⟨⟨e', κ'⟩, lam'⟩ : FData P N F) t
    rw [h] at h1
    exact h1.symm.trans h2
  subst he
  have hpt : ∀ s, fpt (⟨⟨e, κ⟩, lam⟩ : FData P N F) s =
      fpt (⟨⟨e, κ'⟩, lam'⟩ : FData P N F) s :=
    fun s => congrArg (fun ω : CSample P N => ω s) h
  have hκ : ∀ t c, (κ t c).1 = (κ' t c).1 := fun t c => by
    have := hpt (t, c)
    simp only [fpt, Prod.mk.injEq] at this
    exact Prod.ext this.1 this.2.1
  have hκ' : κ = κ' := funext fun t => Equiv.ext fun c => Subtype.ext (hκ t c)
  subst hκ'
  have hlam : lam = lam' := by
    funext l
    have key : ∀ t c,
        (lam (κ t c).1).symm ⟨(e t).1, mem_filter.mpr ⟨(e t).2, (κ t c).2⟩⟩ =
          (lam' (κ t c).1).symm ⟨(e t).1, mem_filter.mpr ⟨(e t).2, (κ t c).2⟩⟩ := by
      intro t c
      have := hpt (t, c)
      simp only [fpt, Prod.mk.injEq] at this
      exact this.2.2
    have hsymm : (lam l).symm = (lam' l).symm := by
      refine Equiv.ext fun ⟨Q, hQ⟩ => ?_
      obtain ⟨hQF, hl⟩ := mem_filter.mp hQ
      obtain ⟨t, ht⟩ : ∃ t, (e t).1 = Q :=
        ⟨e.symm ⟨Q, hQF⟩, by rw [Equiv.apply_symm_apply]⟩
      subst ht
      obtain ⟨c, hc⟩ : ∃ c, (κ t c).1 = l :=
        ⟨(κ t).symm ⟨l, hl⟩, by rw [Equiv.apply_symm_apply]⟩
      subst hc
      exact key t c
    exact Equiv.symm_bijective.injective hsymm
  rw [hlam]

theorem lit_mem_cclause {ω : CSample P N} (hs : CSimple ω) (p : CPoint P N) :
    (p.1, p.2.1) ∈ (cclause ω (ω.symm p).1).fixed := by
  have h := mem_fixed_cclause hs (ω.symm p).1 (ω.symm p).2
  unfold cvar csgn at h
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
  exact h

theorem exists_fData {ω : CSample P N} (hs : CSimple ω) :
    ∃ d : FData P N (cfgRaw ω), fsample d = ω := by
  classical
  have hk : ∀ k : Fin (2 * P * N), k ∉ cdeleted ω := fun k => by
    rw [show cdeleted ω = ∅ from hs]; simp
  have hFS := fSimple_cfgRaw hs
  let e : Fin (2 * P * N) ≃ {Q // Q ∈ cfgRaw ω} :=
    Equiv.ofBijective (fun t => ⟨cclause ω t, mem_cfgRaw.mpr ⟨t, rfl⟩⟩)
      ⟨fun t t' h => cclause_inj_kept (hk t) (hk t') (congrArg Subtype.val h),
        fun ⟨Q, hQ⟩ => by
          obtain ⟨t, rfl⟩ := mem_cfgRaw.mp hQ
          exact ⟨t, rfl⟩⟩
  let κ : ∀ t, Fin 3 ≃ {l // l ∈ (cclause ω t).fixed} := fun t =>
    Equiv.ofBijective (fun c => ⟨(cvar ω t c, csgn ω t c), mem_fixed_cclause hs t c⟩)
      ⟨fun c c' h => cvar_injective_of_simple hs t
          (congrArg (fun l : {l // l ∈ (cclause ω t).fixed} => l.1.1) h),
        fun ⟨l, hl⟩ => by
          obtain ⟨c, rfl⟩ := (mem_fixed_cclause_iff hs t l).mp hl
          exact ⟨c, rfl⟩⟩
  have hlinj : ∀ l : Fin (N * 3) × Bool, Function.Injective fun i : Fin P =>
      (⟨cclause ω (ω.symm (l.1, l.2, i)).1, mem_filter.mpr ⟨mem_cfgRaw.mpr ⟨_, rfl⟩,
        lit_mem_cclause hs (l.1, l.2, i)⟩⟩ :
        {Q // Q ∈ (cfgRaw ω).filter fun Q : Pattern (N * 3) => l ∈ Q.fixed}) := by
    intro l i i' h
    have ht : (ω.symm (l.1, l.2, i)).1 = (ω.symm (l.1, l.2, i')).1 :=
      cclause_inj_kept (hk _) (hk _) (congrArg Subtype.val h)
    have hv : cvar ω (ω.symm (l.1, l.2, i)).1 (ω.symm (l.1, l.2, i)).2 =
        cvar ω (ω.symm (l.1, l.2, i)).1 (ω.symm (l.1, l.2, i')).2 := by
      conv_rhs => rw [ht]
      unfold cvar
      rw [Prod.mk.eta, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hc := cvar_injective_of_simple hs _ hv
    have hs' : ω.symm (l.1, l.2, i) = ω.symm (l.1, l.2, i') := Prod.ext ht hc
    have := ω.symm.injective hs'
    simp only [Prod.mk.injEq, true_and] at this
    exact this
  let lam : ∀ l : Fin (N * 3) × Bool,
      Fin P ≃ {Q // Q ∈ (cfgRaw ω).filter fun Q : Pattern (N * 3) => l ∈ Q.fixed} :=
    fun l => Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hlinj l, by rw [Fintype.card_coe, hFS.reg l, Fintype.card_fin]⟩)
  refine ⟨⟨⟨e, κ⟩, lam⟩, Equiv.ext fun ⟨t, c⟩ => ?_⟩
  show fpt _ (t, c) = ω (t, c)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show (lam (cvar ω t c, csgn ω t c)).symm _ = (ω (t, c)).2.2
  refine (Equiv.symm_apply_eq _).mpr (Subtype.ext ?_)
  show cclause ω t = cclause ω (ω.symm (cvar ω t c, csgn ω t c, (ω (t, c)).2.2)).1
  have : ω.symm (cvar ω t c, csgn ω t c, (ω (t, c)).2.2) = (t, c) := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [this]

open Classical in
/-- **The fibre count.** Every simple regular formula `F` is the raw formula of exactly
`(2PN)! · 6^(2PN) · (P!)^(6N)` simple samples. -/
theorem card_configuration_fibre (hF : FSimple P N F) :
    (univ.filter fun ω : CSample P N => CSimple ω ∧ cfgRaw ω = F).card =
      (2 * P * N).factorial * 6 ^ (2 * P * N) * P.factorial ^ (N * 3 * 2) := by
  rw [← card_fData hF, ← Fintype.card_subtype]
  symm
  refine Fintype.card_of_bijective
    (f := fun d : FData P N F => (⟨fsample d, cSimple_fsample hF d, cfgRaw_fsample d⟩ :
      {ω : CSample P N // CSimple ω ∧ cfgRaw ω = F})) ⟨?_, ?_⟩
  · intro d d' h
    exact fsample_injective (congrArg Subtype.val h)
  · rintro ⟨ω, hs, rfl⟩
    obtain ⟨d, hd⟩ := exists_fData hs
    exact ⟨d, Subtype.ext hd⟩

/-! ### The set of simple regular formulas and the push-forward -/

/-- The number of samples over one formula. -/
def fibreM (P N : ℕ) : ℕ := (2 * P * N).factorial * 6 ^ (2 * P * N) * P.factorial ^ (N * 3 * 2)

theorem fibreM_pos (P N : ℕ) : 0 < fibreM P N := by
  unfold fibreM
  positivity

open Classical in
/-- **The simple regular formulas** on `3N` variables: a finite set. -/
noncomputable def fSimpleSet (P N : ℕ) : Finset (Finset (Pattern (N * 3))) :=
  (univ.filter fun ω : CSample P N => CSimple ω).image cfgRaw

theorem mem_fSimpleSet : F ∈ fSimpleSet P N ↔ FSimple P N F := by
  classical
  unfold fSimpleSet
  rw [mem_image]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact fSimple_cfgRaw (mem_filter.mp hω).2
  · intro hF
    have hpos : 0 < (univ.filter fun ω : CSample P N => CSimple ω ∧ cfgRaw ω = F).card := by
      rw [card_configuration_fibre hF]
      exact fibreM_pos P N
    obtain ⟨ω, hω⟩ := card_pos.mp hpos
    exact ⟨ω, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.1⟩,
      (mem_filter.mp hω).2.2⟩

/-- **The push-forward.** For every property `Q` of formulas, the simple samples whose raw
formula has `Q` are exactly `fibreM P N` times the simple regular formulas with `Q`. -/
theorem card_simple_filter (Q : Finset (Pattern (N * 3)) → Prop) [DecidablePred Q]
    [DecidablePred fun ω : CSample P N => Q (cfgRaw ω) ∧ CSimple ω] :
    (univ.filter fun ω : CSample P N => Q (cfgRaw ω) ∧ CSimple ω).card =
      fibreM P N * ((fSimpleSet P N).filter Q).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := cfgRaw) (t := (fSimpleSet P N).filter Q)
    (fun ω hω => by
      obtain ⟨-, hq, hs⟩ := mem_filter.mp hω
      exact mem_filter.mpr ⟨mem_fSimpleSet.mpr (fSimple_cfgRaw hs), hq⟩)]
  rw [sum_congr rfl fun F hF => ?_, sum_const, smul_eq_mul, mul_comm]
  obtain ⟨hFS, hq⟩ := mem_filter.mp hF
  unfold fibreM
  rw [← card_configuration_fibre (mem_fSimpleSet.mp hFS)]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, hs⟩, rfl⟩
    exact ⟨hs, rfl⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨⟨hq, hs⟩, rfl⟩

/-- The simple samples are `fibreM P N` times the simple regular formulas. -/
theorem card_simple_eq [DecidablePred fun ω : CSample P N => CSimple ω] :
    (univ.filter fun ω : CSample P N => CSimple ω).card = fibreM P N * (fSimpleSet P N).card := by
  classical
  have h := card_simple_filter (P := P) (N := N) fun _ => True
  simp only [true_and, filter_true_of_mem, implies_true] at h
  convert h using 2

end Regular

end Redundancy
