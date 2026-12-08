import Redundancy.Bridge.Main
import Redundancy.Spare.OneSpareBoundedOccurrence
import Redundancy.InPlace.SpareElimination

/-!
# Spare variables: Theorem 9, Lemma 15, Proposition 17

The statements `SpareVariablesLowerBound`, `Random3XorSpareVariableLowerBounds`,
`RandomRegular3CnfSpareVariableLowerBounds`, `RupDavisPutnam` and `EliminateSpareVariable` of
`Statement.lean`, from the library's results on faces. The permissive witness condition
`WeakWitness` is identified with the library's `Clausal.PermissiveWitness`, and derivations that
keep the input are translated in both directions.
-/

namespace Redundancy

open Finset Redundancy.Cnf Redundancy.SpareVariable

variable {n : ℕ}

/-! ### The permissive rule -/

/-- A substitution of the library (`LitSubst`, literals `(j, f)` read as `x_j ⊕ f`) as a
substitution of `Definitions/`. Inverse of `Clausal.toLit`. -/
def ofLit (σ : LitSubst n) : Subst n := fun i =>
  match σ i with
  | .inl c => .inl c
  | .inr p => .inr (p.1, !p.2)

theorem toLit_ofLit (σ : LitSubst n) : Clausal.toLit (ofLit σ) = σ := by
  funext i
  unfold Clausal.toLit ofLit
  cases σ i <;> simp

/-- `WeakWitness` is the library's permissive rule `Clausal.PermissiveWitness`. -/
theorem weakWitness_iff (Γ : CNF n) (C : Clause n) (τ : Subst n) :
    WeakWitness Γ C τ ↔ Clausal.PermissiveWitness Γ C τ := by
  unfold WeakWitness Clausal.PermissiveWitness
  refine forall₂_congr fun D _ => or_congr Iff.rfl ?_
  rw [RUP]
  simp only [Clausal.units_negate]

/-- **A checked step is a permissive substitution-redundancy step**, with the same witness. -/
theorem sr_of_srCheck {Γ : CNF n} (hΓ : ∀ D ∈ Γ, ¬ Taut D) {A : Pattern n} {σ : LitSubst n}
    (h : SRCheck (Clausal.pats Γ) A σ) :
    Clausal.PermissiveWitness Γ (Clausal.clauseOf A) (ofLit σ) := by
  classical
  rw [← toLit_ofLit σ] at h
  intro D hD
  obtain ⟨P, hP, rfl⟩ : ∃ P ∈ insert A (Clausal.pats Γ), Clausal.clauseOf P = D := by
    rcases mem_insert.mp hD with rfl | hD
    · exact ⟨A, mem_insert_self _ _, rfl⟩
    · refine ⟨Clausal.patOf D (hΓ D hD), mem_insert_of_mem ?_, Clausal.clauseOf_patOf _ _⟩
      rw [Clausal.mem_pats, Clausal.clauseOf_patOf D (hΓ D hD)]
      exact hD
  rcases h P hP with hk | hu
  · exact Or.inl (Or.inl ((Clausal.kills_iff _ P).mp hk))
  right
  rw [Clausal.pull_eq] at hu
  have e : Clausal.negate (Clausal.clauseOf A) = A.fixed := Clausal.negate_negate _
  rw [e]
  have hmem : ∀ l ∈ A.fixed ∪ Clausal.negate (substClause (ofLit σ)
      (Clausal.clauseOf P)), ({l} : Clause n) ∈ Γ ∪ Clausal.units A.fixed ∪
        Clausal.units (Clausal.negate (substClause (ofLit σ)
          (Clausal.clauseOf P))) := by
    intro l hl
    rcases mem_union.mp hl with hl | hl
    · exact mem_union_left _ (mem_union_right _ (Clausal.mem_units.mpr ⟨l, hl, rfl⟩))
    · exact mem_union_right _ (Clausal.mem_units.mpr ⟨l, hl, rfl⟩)
  rw [Clausal.up_iff_propagate]
  rcases Clausal.propagate_of_unitRefutable hu with ⟨x, ht, hf⟩ | hp
  · refine .unit (x, true) (hmem _ ht) (mem_singleton_self _) (by simp) ?_
    exact .conflict (hmem _ hf) (by simp [Lit.neg])
  · refine Clausal.Propagate.absorb _ hmem (a := ∅) ?_
    rw [union_empty]
    exact hp.mono (subset_union_left.trans subset_union_left) le_rfl

/-! ### Derivations that keep the input, on clauses and on faces -/

theorem pats_insert_eq {Γ : CNF n} {C : Clause n} (h : ¬ Taut C) :
    Clausal.pats (insert C Γ) = insert (Clausal.patOf C h) (Clausal.pats Γ) := by
  ext P
  rw [Clausal.mem_pats, mem_insert, mem_insert, Clausal.mem_pats]
  constructor
  · rintro (h' | h')
    · exact Or.inl (Clausal.clauseOf_injective (h'.trans (Clausal.clauseOf_patOf C h).symm))
    · exact Or.inr h'
  · rintro (h' | h')
    · exact Or.inl (h' ▸ Clausal.clauseOf_patOf C h)
    · exact Or.inr h'

theorem pats_erase_eq (Γ : CNF n) (P : Pattern n) :
    Clausal.pats (Γ.erase (Clausal.clauseOf P)) = (Clausal.pats Γ).erase P := by
  ext Q
  rw [Clausal.mem_pats, mem_erase, mem_erase, Clausal.mem_pats]
  exact and_congr_left' Clausal.clauseOf_injective.ne_iff

theorem not_mem_pats_patOf {F : CNF n} {C : Clause n} (ht : ¬ Taut C) (hC : C ∉ F) :
    Clausal.patOf C ht ∉ Clausal.pats F := fun hm => hC (by
  rw [Clausal.mem_pats, Clausal.clauseOf_patOf C ht] at hm
  exact hm)

/-- **A derivation that keeps the input, bounded footprint, is a `DelKeepFoot` derivation**
on faces, with as many additions. -/
theorem delKeepFoot_of_keep {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {p : Fin n} {r : ℕ}
    {W : Subst n → Prop} {Γ : CNF n} {k : ℕ} (h : KeepDerivation (OccursAtMost p r) W F Γ k) :
    (∀ C ∈ Γ, ¬ Taut C) ∧ ∃ L : List (Pattern n), L.length = k ∧
      DelKeepFoot (fun _ _ => True) (Clausal.pats F) p r (Clausal.pats Γ) L := by
  have hfoot : ∀ Γ : CNF n, OccursAtMost p r Γ → (foot p (Clausal.pats Γ)).card ≤ r := by
    intro Γ hΓ
    refine le_trans (card_le_card_of_injOn Clausal.clauseOf (fun Q hQ => ?_)
      Clausal.clauseOf_injective.injOn) hΓ
    obtain ⟨hQ, hp⟩ := mem_filter.mp (mem_coe.mp hQ)
    obtain ⟨a, ha⟩ := (Q.mem_support_iff p).mp hp
    refine mem_coe.mpr (mem_filter.mpr ⟨Clausal.mem_pats.mp hQ, !a, ?_⟩)
    exact Clausal.mem_clauseOf.mpr (by simpa [Lit.neg] using ha)
  induction h with
  | start => exact ⟨hF, [], rfl, .start⟩
  | @rup Γ k C _ hok ht hr ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => ?_, Clausal.patOf C ht :: L, by simp [hL], ?_⟩
    · rcases mem_insert.mp hD with rfl | hD
      exacts [ht, hΓ D hD]
    · rw [pats_insert_eq ht]
      refine .subst (LitSubst.id n) trivial hd (hfoot Γ hok) (Systems.srCheck_id_of_rup ?_)
      rw [Clausal.clauseOf_patOf C ht]
      exact hr
  | @sr Γ k C τ _ hok ht _ hw ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => ?_, Clausal.patOf C ht :: L, by simp [hL], ?_⟩
    · rcases mem_insert.mp hD with rfl | hD
      exacts [ht, hΓ D hD]
    · rw [pats_insert_eq ht]
      refine .subst (Clausal.toLit τ) trivial hd (hfoot Γ hok) (Clausal.sr_bridge ?_)
      rw [Clausal.clauseOf_patOf C ht]
      exact (weakWitness_iff Γ C τ).mp hw
  | @del Γ k C _ hC ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => hΓ D (mem_of_mem_erase hD), L, hL, ?_⟩
    by_cases ht : Taut C
    · rw [erase_eq_of_notMem (fun hm => hΓ C hm ht)]
      exact hd
    · have e := pats_erase_eq Γ (Clausal.patOf C ht)
      rw [Clausal.clauseOf_patOf C ht] at e
      rw [e]
      exact .del _ hd (not_mem_pats_patOf ht hC)

/-- **A derivation that keeps the input is a `DelKeep` derivation** on faces, with as many
additions. -/
theorem delKeep_of_keep {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {W : Subst n → Prop}
    {Γ : CNF n} {k : ℕ} (h : KeepDerivation (fun _ => True) W F Γ k) :
    (∀ C ∈ Γ, ¬ Taut C) ∧ ∃ L : List (Pattern n), L.length = k ∧
      DelKeep (fun _ _ => True) (Clausal.pats F) (Clausal.pats Γ) L := by
  induction h with
  | start => exact ⟨hF, [], rfl, .start⟩
  | @rup Γ k C _ _ ht hr ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => ?_, Clausal.patOf C ht :: L, by simp [hL], ?_⟩
    · rcases mem_insert.mp hD with rfl | hD
      exacts [ht, hΓ D hD]
    · rw [pats_insert_eq ht]
      refine .subst (LitSubst.id n) trivial hd (Systems.srCheck_id_of_rup ?_)
      rw [Clausal.clauseOf_patOf C ht]
      exact hr
  | @sr Γ k C τ _ _ ht _ hw ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => ?_, Clausal.patOf C ht :: L, by simp [hL], ?_⟩
    · rcases mem_insert.mp hD with rfl | hD
      exacts [ht, hΓ D hD]
    · rw [pats_insert_eq ht]
      refine .subst (Clausal.toLit τ) trivial hd (Clausal.sr_bridge ?_)
      rw [Clausal.clauseOf_patOf C ht]
      exact (weakWitness_iff Γ C τ).mp hw
  | @del Γ k C _ hC ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => hΓ D (mem_of_mem_erase hD), L, hL, ?_⟩
    by_cases ht : Taut C
    · rw [erase_eq_of_notMem (fun hm => hΓ C hm ht)]
      exact hd
    · have e := pats_erase_eq Γ (Clausal.patOf C ht)
      rw [Clausal.clauseOf_patOf C ht] at e
      rw [e]
      exact .del _ hd (not_mem_pats_patOf ht hC)

/-- **A `DelKeep` derivation on faces is a derivation that keeps the input**, with as many
additions; the witness `σ` of a step becomes `ofLit σ`. -/
theorem keep_of_delKeep {base : Finset (Pattern n)} {S : Pattern n → LitSubst n → Prop}
    {W : Subst n → Prop} (hS : ∀ A σ, S A σ → W (ofLit σ)) {G : Finset (Pattern n)}
    {L : List (Pattern n)} (h : DelKeep S base G L) :
    KeepDerivation (fun _ => True) W (Systems.cnfOf base) (Systems.cnfOf G) L.length := by
  induction h with
  | start => exact .start
  | @sieve G L A _ hs ih =>
    rw [Systems.cnfOf_insert, List.length_cons]
    exact .rup ih trivial (Clausal.not_tautology_clauseOf A)
      (Systems.rup_of_sieve hs)
  | @subst G L A σ hσ _ hc ih =>
    rw [Systems.cnfOf_insert, List.length_cons]
    refine .sr (ofLit σ) ih trivial (Clausal.not_tautology_clauseOf A) (hS A σ hσ)
      ((weakWitness_iff _ _ _).mpr (sr_of_srCheck (Systems.not_tautology_cnfOf G) ?_))
    rwa [Systems.pats_cnfOf]
  | @del G L P _ hP ih =>
    rw [Systems.cnfOf_erase]
    refine .del _ ih fun hm => hP ?_
    obtain ⟨Q, hQ, e⟩ := mem_image.mp hm
    rwa [← Clausal.clauseOf_injective e]

/-! ### Theorem 9 -/

/-- The hypothesis of Theorem 9 is the library's `KeepLowerBound` on the faces of `F`. -/
theorem keepLowerBound_of {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {b : ℕ}
    (h : LowerBoundKeepInput F b) : KeepInput.KeepLowerBound (Clausal.pats F) b := by
  intro G L hL href
  obtain ⟨G', L', h1, h2, h3⟩ := KeepInput.exists_refuting_prefix hL href
  have := keep_of_delKeep (W := fun _ => True) (fun _ _ _ => trivial) h1
  rw [cnfOf_pats hF] at this
  exact (h _ _ this (Systems.empty_mem_cnfOf h2)).trans (Nat.mul_le_mul_left 2 h3)

/-- **Theorem 9, permissive form.** From `Systems.regLowerBoundCNF_of_keepLowerBound`. -/
theorem Bridge.spareVariablesLowerBound : SpareVariablesLowerBound := by
  intro n F b hF h
  have := Systems.regLowerBoundCNF_of_keepLowerBound (keepLowerBound_of hF h)
  rw [cnfOf_pats hF] at this
  exact lowerBoundSpareVariables_of this

/-! ### Lemma 15 -/

theorem davisPutnam_eq (p : Fin n) (Γ : CNF n) : davisPutnam p Γ = SpareElimination.DP p Γ :=
  rfl

/-- **Lemma 15.** From `SpareElimination.rup_DP`. -/
theorem Bridge.rupDavisPutnam : RupDavisPutnam := by
  intro n p Γ C hC h
  rw [davisPutnam_eq]
  exact SpareElimination.rup_DP h hC

/-! ### Proposition 17 -/

/-- The witnesses `tauW p b σ` of the library leave `p` alone. -/
theorem leavesAlone_tauW (p : Fin n) (b : Bool) (σ : LitSubst n) :
    LeavesAlone p (ofLit (FreshProduct.tauW p b σ)) := by
  refine ⟨by simp [ofLit, FreshProduct.tauW], fun x hx c => ?_⟩
  unfold ofLit FreshProduct.tauW
  simp only [hx, if_false]
  rcases σ x with c' | ⟨j, f⟩
  · simp
  · by_cases hj : j = p
    · simp [hj]
    · simp [hj]

theorem negate_resolvent (q : Lit n) (A B : Clause n) :
    Clausal.negate (A.erase q ∪ B.erase (Lit.neg q)) =
      (Clausal.negate A) \ {Lit.neg q} ∪ (Clausal.negate B) \ {q} := by
  ext ⟨x, a⟩
  obtain ⟨y, c⟩ := q
  simp only [Clausal.mem_negate, mem_union, mem_erase, mem_sdiff, mem_singleton,
    Lit.neg, Prod.mk.injEq, ne_eq]
  by_cases hx : x = y
  · subst hx
    cases a <;> cases c <;> simp
  · simp [hx]

/-- **The family `InPhi p G` is `DP_p` of the clauses of `G`.** -/
theorem cnfOf_eq_davisPutnam {p : Fin n} {G K : Finset (Pattern n)}
    (hK : ∀ Q, Q ∈ K ↔ InPhi p G Q) :
    Systems.cnfOf K = davisPutnam p (Systems.cnfOf G) := by
  classical
  ext C
  rw [davisPutnam_eq, SpareElimination.mem_DP]
  constructor
  · rintro hC
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hC
    rcases (hK Q).mp hQ with ⟨h1, h2⟩ | ⟨R0, h0, R1, h1, h2, h3, h4⟩
    · refine Or.inl ⟨mem_image_of_mem _ h1, fun l hl e => h2 (!l.2) ?_⟩
      have := Clausal.mem_clauseOf.mp hl
      rw [← e]
      exact this
    · refine Or.inr ⟨(p, true), Clausal.clauseOf R0, Clausal.clauseOf R1, rfl,
        mem_image_of_mem _ h0, mem_image_of_mem _ h1, Clausal.mem_clauseOf.mpr h2,
        Clausal.mem_clauseOf.mpr h3, Clausal.not_tautology_clauseOf Q, ?_⟩
      have e1 : Clausal.negate (Clausal.clauseOf Q) = Clausal.negate
          (SpareElimination.res (p, true) (Clausal.clauseOf R0) (Clausal.clauseOf R1)) := by
        rw [SpareElimination.res, negate_resolvent]
        simp only [Clausal.clauseOf, Clausal.negate_negate]
        exact h4
      simpa only [Clausal.negate_negate] using congrArg Clausal.negate e1
  · rintro (⟨hC, hp⟩ | ⟨⟨x, c⟩, A, B, hx, hA, hB, hqA, hqB, ht, rfl⟩)
    · obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hC
      refine mem_image.mpr ⟨Q, (hK Q).mpr (Or.inl ⟨hQ, fun a ha => hp (p, !a) ?_ rfl⟩), rfl⟩
      exact Clausal.mem_clauseOf.mpr (by simpa [Lit.neg] using ha)
    · simp only at hx
      subst hx
      obtain ⟨RA, hRA, rfl⟩ := mem_image.mp hA
      obtain ⟨RB, hRB, rfl⟩ := mem_image.mp hB
      have hqA' := Clausal.mem_clauseOf.mp hqA
      have hqB' := Clausal.mem_clauseOf.mp hqB
      simp only [Lit.neg, Bool.not_not] at hqA' hqB'
      refine mem_image.mpr ⟨Clausal.patOf _ ht, (hK _).mpr (Or.inr ?_),
        Clausal.clauseOf_patOf _ ht⟩
      have e : (Clausal.patOf _ ht).fixed = (Clausal.negate (Clausal.clauseOf RA)) \
          {Lit.neg (x, c)} ∪ (Clausal.negate (Clausal.clauseOf RB)) \ {(x, c)} :=
        negate_resolvent _ _ _
      simp only [Clausal.clauseOf, Clausal.negate_negate] at e
      cases c
      · refine ⟨RB, hRB, RA, hRA, hqB', hqA', ?_⟩
        exact e.trans (by rw [union_comm]; rfl)
      · exact ⟨RA, hRA, RB, hRB, hqA', hqB', e⟩

/-- **Proposition 17, permissive form.** From `eliminate_spare_variable` and
`eliminate_spare_variable_of_bounded_occurrence`. -/
theorem Bridge.eliminateSpareVariable : EliminateSpareVariable := by
  intro n F p hF hp Γ s
  have hbase : ∀ P ∈ Clausal.pats F, ∀ a, (p, a) ∉ P.fixed := fun P hP a ha =>
    hp ⟨_, Clausal.mem_pats.mp hP, !a,
      Clausal.mem_clauseOf.mpr (by simpa [Lit.neg] using ha)⟩
  have hS : ∀ (A : Pattern n) (σ : LitSubst n), True →
      ∀ b, (fun σ => LeavesAlone p (ofLit σ)) (FreshProduct.tauW p b σ) :=
    fun _ σ _ b => leavesAlone_tauW p b σ
  refine ⟨fun h => ?_, fun r h => ?_⟩
  · obtain ⟨hΓ, L, hL, hd⟩ := delKeep_of_keep hF h
    obtain ⟨K, L', h1, h2, h3⟩ := eliminate_spare_variable (S := fun σ =>
        LeavesAlone p (ofLit σ)) hS hbase hd
    have := keep_of_delKeep (W := LeavesAlone p) (fun _ _ hσ => hσ) h1
    rw [cnfOf_pats hF, cnfOf_eq_davisPutnam h3, cnfOf_pats hΓ] at this
    exact ⟨_, this, hL ▸ h2⟩
  · obtain ⟨hΓ, L, hL, hd⟩ := delKeepFoot_of_keep hF h
    obtain ⟨K, L', h1, h2, h3⟩ := eliminate_spare_variable_of_bounded_occurrence
      (S := fun σ => LeavesAlone p (ofLit σ)) hS hbase hd
    have := keep_of_delKeep (W := LeavesAlone p) (fun _ _ hσ => hσ) h1
    rw [cnfOf_pats hF, cnfOf_eq_davisPutnam h3, cnfOf_pats hΓ] at this
    exact ⟨_, this, hL ▸ h2⟩

/-! ### Theorem 9 on the random models -/

/-- `2^(b+1) ≤ (4a)^(2^t)` gives `2^⌊(b+1)/2^t⌋ ≤ 4a`. -/
theorem pow_div_le_of_spare {b t a : ℕ} (h : 2 ^ (b + 1) ≤ (4 * a) ^ 2 ^ t) :
    2 ^ ((b + 1) / 2 ^ t) ≤ 4 * a := by
  have hk : 2 ^ t ≠ 0 := by positivity
  refine (Nat.pow_le_pow_iff_left hk).mp ?_
  calc (2 ^ ((b + 1) / 2 ^ t)) ^ 2 ^ t = 2 ^ ((b + 1) / 2 ^ t * 2 ^ t) := by rw [← pow_mul]
    _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)
    _ ≤ (4 * a) ^ 2 ^ t := h

open Classical in
/-- **Theorem 9 on random 3-XOR systems.** From `Bridge.random3Xor_lowerBounds`. -/
theorem Bridge.random3Xor_spareVariableLowerBounds : Random3XorSpareVariableLowerBounds := by
  intro d hd ε hε
  filter_upwards [Bridge.random3Xor_lowerBounds d hd ε hε] with M hM
  refine hM.trans (Nat.cast_le.mpr (card_le_card fun ω hω => mem_filter.mpr
    ⟨mem_univ _, fun rhs m e hu t R E hE hk => ?_⟩))
  have hgood := ((mem_filter.mp hω).2.2 rhs m e).2 hu
  exact pow_div_le_of_spare (hgood.2.2.2.1 t R E hE hk)

open Classical in
/-- **Theorem 9 on random regular 3-CNF formulas.** From `Bridge.randomRegular3Cnf_lowerBounds`. -/
theorem Bridge.randomRegular3Cnf_spareVariableLowerBounds :
    RandomRegular3CnfSpareVariableLowerBounds := by
  intro P hP ε hε
  filter_upwards [Bridge.randomRegular3Cnf_lowerBounds P hP ε hε] with N hN
  refine hN.2.trans (Nat.cast_le.mpr (card_le_card fun F hF => ?_))
  obtain ⟨-, hreg, hgood⟩ := mem_filter.mp hF
  exact mem_filter.mpr ⟨mem_univ _, hreg, hgood.2.1,
    fun t R E hE hk => pow_div_le_of_spare (hgood.2.2.2.2.2.1 t R E hE hk)⟩

end Redundancy
