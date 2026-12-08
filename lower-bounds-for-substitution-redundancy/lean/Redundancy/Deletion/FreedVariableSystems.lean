import Redundancy.Models.Regular.RegularCNF
import Redundancy.Models.Regular.RegularFreedVariables

/-!
# Released variables in Buss and Thapen's systems

The lower bounds with released variables for sets of faces, from the structure of a regular formula,
and for uniformly random simple regular 3-CNF formulas. Serves Theorem 4.
-/

/-! ## Freed variables: the uniform regular model and Buss and Thapen's systems

* `RelLowerBoundF P N b b₄ W F`: `F` is unsatisfiable; (clusters) every derivation of the empty
  clause in full SR⁻ whose erased clauses of `F` lie in far-apart clusters — stars of the
  variables of a list `qs` and single clauses of `Es`, `2P |qs| + |Es| + restrM P + 4 ≤ W` — has
  `2^b ≤ 2 · blowR (2P) |qs| |L|`; (local) if every line reads at most one released variable
  and no witness sends a variable to a literal of another released variable, then for any
  set `X` of released variables with `2P |X| + |Es| + 4 ≤ W`: `2^{b₄} ≤ |L|`.
* `relLowerBoundF_of_structure3J`: from `NearRegularStructure`.
* **`uniform_simpleRegular_release_4304`**: for `P ≥ 4304`, all but an `ε` fraction of the
  simple regular formulas have `RelLowerBoundF` with `b = restrBK P N (2K)`, `b₄ = restrBK P N
  (4K)`,
  `W = restrWdK P N (2K)`, all linear in `N`.
* `CNFRelGood`, **`bussThapen_uniform_simpleRegularCNF_release_4304`**: the same for the set of
  clause sets and refutations with deletion of Buss and Thapen; the clusters are far apart in the
  sense of
  `CClustersFar` (no variable is adjacent to, or equal to, variables of two clusters, where
  two variables are adjacent when a clause contains both). The local lower bound is for DBC⁻,
  DRAT⁻, DSPR⁻, DPR⁻ (their witnesses are partial assignments). -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions KeepInput
  ImpliedDeletion

open Redundancy.Cnf.Sparse _root_.Redundancy.Cnf.Fold

open Filter RandomClauses.FixedClauseThreshold
open Redundancy.Cnf.ConfigurationLocalLemma Redundancy.Cnf.TableRel

variable {P N : ℕ}

/-- **The lower bounds with released variables, for a set of faces.** -/
def RelLowerBoundF (P N b b₄ W : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ¬ SatF F ∅ ∧
  (∀ (qs : List (Fin (N * 3))) (Es : Finset (Pattern (N * 3))), qs.Nodup →
    2 * P * qs.length + Es.card + restrM P + 4 ≤ W → ClustersFar F qs.toFinset Es →
    ∀ (Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop)
    (ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop)
    (G D : Finset (Pattern (N * 3))) (L : List (Pattern (N * 3))),
    DelBud Sc ok F G L D → (∀ Q ∈ D, (∃ x ∈ qs, x ∈ Q.support) ∨ Q ∈ Es) →
    Pattern.empty (N * 3) ∈ G → 2 ^ b ≤ 2 * Release.blowR (2 * P) qs.length L.length) ∧
  (∀ (X : Finset (Fin (N * 3))) (Es : Finset (Pattern (N * 3))),
    2 * P * X.card + Es.card + 4 ≤ W → ClustersFar F X Es →
    ∀ (Sc : Pattern (N * 3) → LitSubst (N * 3) → Prop)
    (ok : Finset (Pattern (N * 3)) → Finset (Pattern (N * 3)) → Pattern (N * 3) →
      LitSubst (N * 3) → Prop)
    (G D : Finset (Pattern (N * 3))) (L : List (Pattern (N * 3))),
    DelBud Sc ok F G L D → (∀ A σ, Sc A σ → NoXImg X σ) →
    (∀ Q ∈ D, (∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es) → (∀ A ∈ L, XW1 X A) →
    Pattern.empty (N * 3) ∈ G → 2 ^ b₄ ≤ L.length)

/-- **The lower bounds with released variables from the structure.** -/
theorem relLowerBoundF_of_structure3J {h γ μn K : ℕ} {F : Finset (Pattern (N * 3))}
    (hP : 8 ≤ P) (hh : 7 ≤ h) (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P)
    (hN : 2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (hN4 : 4 * K * (4 * 2 ^ restrAK P (4 * K)) + 4 * (6 * P + 15) ≤ restrWd P N)
    (S : NearRegularStructure P h N γ μn F) :
    RelLowerBoundF P N (restrBK P N (2 * K)) (restrBK P N (4 * K)) (restrWdK P N (2 * K)) F :=
  ⟨S.unsat, fun _ _ hnd hW hfar _ _ _ _ _ hL hD href =>
    releasedVariable_lowerBound_of_structure hP hh hK hgapJ hN S hnd hW hfar hL hD href,
    fun _ _ hW hfar _ _ _ _ _ hL hSc hD hLX href =>
      releasedVariables_lowerBound_of_structure hP hh hK hgapJ hN4 hW S le_rfl le_rfl hfar hL hSc hD
        hLX href⟩

open Classical in
/-- **Freed variables for a uniformly random simple regular 3-CNF**, from the structure
with high probability. -/
theorem uniform_simpleRegular_release_of {γ μn : ℕ} (hP : 9 ≤ P) {K : ℕ} (hK : shellK P ≤ K)
    (hgapJ : (shellJs P + 8) * μn + 16 ≤ 16 * γ * shellJs P) (hS : CfgStruct3Whp P γ μn) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => RelLowerBoundF P N (restrBK P N (2 * K))
          (restrBK P N (4 * K)) (restrWdK P N (2 * K)) F).card : ℝ) := by
  refine formula_transfer_ev (P := P) (by omega)
    (fun N ω => NearRegularStructure P (P - 2) N γ μn (cfgF ω))
    (fun N F => RelLowerBoundF P N (restrBK P N (2 * K)) (restrBK P N (4 * K)) (restrWdK P N
      (2 * K)) F)
    hS ?_ hε
  filter_upwards [eventually_bcrWd_ge (P := P) (by omega)
      (2 * K * (4 * 2 ^ restrAK P (2 * K)) + 4 * (6 * P + 15)),
    eventually_bcrWd_ge (P := P) (by omega)
      (4 * K * (4 * 2 ^ restrAK P (4 * K)) + 4 * (6 * P + 15))] with N hw hw4
  intro ω hs h
  rw [← cfgF_eq_cfgRaw hs]
  exact relLowerBoundF_of_structure3J (by omega) (by omega) hK hgapJ hw hw4
    ((fSimple_cfgF hs).structure3 h)

open Classical in
/-- **Freed variables for a uniformly random simple regular 3-CNF, `P ≥ 4304`.** For
`P ≥ 4304`, `K ≥ shellK P` and `ε > 0`, eventually in `N`: simple regular formulas exist and at
least a `1 − ε` fraction of them has `RelLowerBoundF`. -/
theorem uniform_simpleRegular_release_4304 (hP : 4304 ≤ P) {K : ℕ} (hK : shellK P ≤ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => RelLowerBoundF P N (restrBK P N (2 * K))
          (restrBK P N (4 * K)) (restrWdK P N (2 * K)) F).card : ℝ) :=
  uniform_simpleRegular_release_of (by omega) hK (gapJ_half hP) (cfgStruct3Whp_4304 hP) hε

end Regular

end Redundancy

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse Redundancy.Cnf.Critical.Sparse Redundancy.Cnf.Critical
open Regular RandomClauses.FixedClauseThreshold Redundancy.KeepInput
open Redundancy.Cnf.TableRel
open Finset Filter

variable {n : ℕ}

/-! ### From refutations with deletion to `DelBud`, keeping track of the lines -/

/-- `delBud_of_dRefutationOf` with the record that every new line is a clause added by a
step. -/
theorem delBud_track {I : CNF n → Clause n → Prop} {S : Pattern n → LitSubst n → Prop}
    (hI : ∀ (Γ : CNF n) (A : Pattern n), I Γ (clauseOf A) → ∃ σ, S A σ ∧ SRCheck (pats Γ) A σ)
    {base : Finset (Pattern n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n) (L : List (Pattern n)) (D : Finset (Pattern n)),
      DelBud S AnyOk base (pats Γ) L D → DRefutationOf I F Γ E →
      ∃ (G' : Finset (Pattern n)) (L' : List (Pattern n)) (D' : Finset (Pattern n)),
        DelBud S AnyOk base G' L' D' ∧ Pattern.empty n ∈ G' ∧
        L'.length ≤ L.length + addCount E ∧ D' ⊆ D ∪ inputDeleted base E ∧
        ∀ A ∈ L', A ∈ L ∨ DStep.add (clauseOf A) ∈ E
  | [], Γ, L, D, hd, hE => by
    refine ⟨pats Γ, L, D, hd, ?_, by simp [addCount], subset_union_left, fun A hA => Or.inl hA⟩
    rw [mem_pats, clauseOf_empty]
    exact hE
  | .add C :: E, Γ, L, D, hd, hE => by
    obtain ⟨ht, -, hinf, hE'⟩ := hE
    have hinf' : I Γ (clauseOf (patOf C ht)) := by rwa [clauseOf_patOf]
    obtain ⟨σ, h1, h2⟩ := hI _ _ hinf'
    have hp : pats (insert C Γ) = insert (patOf C ht) (pats Γ) := by
      ext P
      rw [mem_pats, mem_insert, mem_insert, mem_pats]
      constructor
      · rintro (h | h)
        · exact Or.inl (clauseOf_injective (h.trans (clauseOf_patOf C ht).symm))
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (h ▸ clauseOf_patOf C ht)
        · exact Or.inr h
    have hd' : DelBud S AnyOk base (pats (insert C Γ)) (patOf C ht :: L) D := by
      rw [hp]
      exact .subst σ h1 hd h2 trivial
    obtain ⟨G', L', D', h3, h4, h5, h6, h7⟩ := delBud_track hI E _ _ _ hd' hE'
    refine ⟨G', L', D', h3, h4, ?_,
      h6.trans (union_subset_union subset_rfl (inputDeleted_cons_subset _ _ _)), fun A hA => ?_⟩
    · simp only [addCount, List.length_cons] at h5 ⊢
      omega
    · rcases h7 A hA with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (by rw [clauseOf_patOf]; exact List.mem_cons_self)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
  | .del C :: E, Γ, L, D, hd, hE => by
    classical
    obtain ⟨-, hE'⟩ := hE
    by_cases hC : ∃ P, clauseOf P = C
    · obtain ⟨P, rfl⟩ := hC
      have hp : pats (Γ.erase (clauseOf P)) = (pats Γ).erase P := by
        ext Q
        rw [mem_pats, mem_erase, mem_erase, mem_pats, clauseOf_injective.ne_iff]
      by_cases hP : P ∈ base
      · have hd' : DelBud S AnyOk base (pats (Γ.erase (clauseOf P))) L (insert P D) := by
          rw [hp]
          exact .delInit P hd hP
        obtain ⟨G', L', D', h3, h4, h5, h6, h7⟩ := delBud_track hI E _ _ _ hd' hE'
        refine ⟨G', L', D', h3, h4, by simpa only [addCount] using h5, h6.trans ?_,
          fun A hA => (h7 A hA).imp_right (List.mem_cons_of_mem _)⟩
        intro Q hQ
        rcases mem_union.mp hQ with h | h
        · rcases mem_insert.mp h with rfl | h
          · exact mem_union_right _ (mem_filter.mpr ⟨hP, List.mem_cons_self⟩)
          · exact mem_union_left _ h
        · exact mem_union_right _ (inputDeleted_cons_subset _ _ _ h)
      · have hd' : DelBud S AnyOk base (pats (Γ.erase (clauseOf P))) L D := by
          rw [hp]
          exact .delDerived P hd hP
        obtain ⟨G', L', D', h3, h4, h5, h6, h7⟩ := delBud_track hI E _ _ _ hd' hE'
        exact ⟨G', L', D', h3, h4, by simpa only [addCount] using h5,
          h6.trans (union_subset_union subset_rfl (inputDeleted_cons_subset _ _ _)),
          fun A hA => (h7 A hA).imp_right (List.mem_cons_of_mem _)⟩
    · have hp : pats (Γ.erase C) = pats Γ := by
        ext Q
        rw [mem_pats, mem_erase, mem_pats]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hC ⟨Q, e⟩, h⟩⟩
      have hd' : DelBud S AnyOk base (pats (Γ.erase C)) L D := by
        rw [hp]
        exact hd
      obtain ⟨G', L', D', h3, h4, h5, h6, h7⟩ := delBud_track hI E _ _ _ hd' hE'
      exact ⟨G', L', D', h3, h4, by simpa only [addCount] using h5,
        h6.trans (union_subset_union subset_rfl (inputDeleted_cons_subset _ _ _)),
        fun A hA => (h7 A hA).imp_right (List.mem_cons_of_mem _)⟩

/-- A refutation with deletion of `cnfOf F`, as a `DelBud` derivation of the empty clause whose
lines are the added clauses. -/
theorem delBud_of_dRefutation_track {F : Finset (Pattern n)} (R : Rule) (E : List (DStep n))
    (hE : DRefutation R (cnfOf F) E) :
    ∃ (G' : Finset (Pattern n)) (L' : List (Pattern n)) (D' : Finset (Pattern n)),
      DelBud (wcls R) AnyOk F G' L' D' ∧ Pattern.empty n ∈ G' ∧ L'.length ≤ addCount E ∧
      D' ⊆ inputDeleted F E ∧ ∀ A ∈ L', DStep.add (clauseOf A) ∈ E := by
  have hstart : DelBud (wcls R) AnyOk F (pats (cnfOf F)) [] ∅ := by
    rw [pats_cnfOf]
    exact .start
  obtain ⟨G', L', D', h1, h2, h3, h4, h5⟩ := delBud_track
    (fun _ _ => inference_wcls (R := R)) E _ [] ∅ hstart hE
  refine ⟨G', L', D', h1, h2, by simpa using h3, by simpa using h4, fun A hA => ?_⟩
  rcases h5 A hA with h | h
  · simp at h
  · exact h

/-- The witnesses of BC, RAT, SPR and PR send no variable to a literal of another variable. -/
theorem noXImg_of_wcls {R : Rule} (hR : R ≠ Rule.SR) (X : Finset (Fin n)) {A : Pattern n}
    {σ : LitSubst n} (h : wcls R A σ) : NoXImg X σ := by
  have key : ∀ ω : Pattern n, NoXImg X (LitSubst.ofPattern ω) := by
    intro ω y p hp _
    unfold LitSubst.ofPattern at hp
    split_ifs at hp
    exact (congrArg Prod.fst (Sum.inr.inj hp)).symm
  have one : OneLitOrId A σ → NoXImg X σ := by
    rintro (rfl | ⟨x, c, rfl⟩) y p hp _
    · exact (congrArg Prod.fst (Sum.inr.inj hp)).symm
    · unfold constAt at hp
      split_ifs at hp
      exact (congrArg Prod.fst (Sum.inr.inj hp)).symm
  cases R with
  | BC => exact one h
  | RAT => exact one h
  | SPR =>
    obtain ⟨ω, -, rfl⟩ := h
    exact key ω
  | PR =>
    obtain ⟨ω, -, rfl⟩ := h
    exact key ω
  | SR => exact absurd rfl hR

/-! ### The incidence structure of a CNF -/

/-- The neighbourhood of `x` in `G`: `x` and the variables of the clauses containing `x`. -/
def cnbhd (G : CNF n) (x : Fin n) : Finset (Fin n) :=
  insert x ((G.filter fun C => x ∈ cvars C).biUnion cvars)

/-- No variable is adjacent to (or equal to) both a variable of `U` and a variable of `U'`. -/
def CFar (G : CNF n) (U U' : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U', ∀ z ∈ cnbhd G u, z ∉ cnbhd G u'

/-- **The clusters are pairwise far apart**, for a CNF: the stars of the variables of `X` and
the single clauses of `Es`. -/
def CClustersFar (G : CNF n) (X : Finset (Fin n)) (Es : Finset (Clause n)) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → CFar G (cnbhd G x) (cnbhd G x')) ∧
  (∀ E ∈ Es, ∀ E' ∈ Es, E ≠ E' → CFar G (cvars E) (cvars E')) ∧
  ∀ x ∈ X, ∀ E ∈ Es, CFar G (cnbhd G x) (cvars E)

theorem cnbhd_cnfOf (F : Finset (Pattern n)) (x : Fin n) : cnbhd (cnfOf F) x = Cnf.nbhd F x := by
  classical
  ext z
  unfold cnbhd Cnf.nbhd cnfOf
  simp only [mem_insert, mem_biUnion, mem_filter, mem_image]
  constructor
  · rintro (h | ⟨C, ⟨⟨Q, hQ, rfl⟩, hx⟩, hz⟩)
    · exact Or.inl h
    · rw [cvars_clauseOf_support] at hx hz
      exact Or.inr ⟨Q, ⟨hQ, hx⟩, hz⟩
  · rintro (h | ⟨Q, ⟨hQ, hx⟩, hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨clauseOf Q, ⟨⟨Q, hQ, rfl⟩, by rwa [cvars_clauseOf_support]⟩,
        by rwa [cvars_clauseOf_support]⟩

theorem cFar_cnfOf (F : Finset (Pattern n)) (U U' : Finset (Fin n)) :
    CFar (cnfOf F) U U' ↔ FarSets F U U' := by
  unfold CFar FarSets
  simp only [cnbhd_cnfOf]

open Classical in
/-- The faces of `F` whose clause is in `Es`. -/
noncomputable def patsIn (F : Finset (Pattern n)) (Es : Finset (Clause n)) :
    Finset (Pattern n) := F.filter fun Q => clauseOf Q ∈ Es

theorem card_patsIn_le (F : Finset (Pattern n)) (Es : Finset (Clause n)) :
    (patsIn F Es).card ≤ Es.card := by
  classical
  refine card_le_card_of_injOn clauseOf (fun Q hQ => ?_) clauseOf_injective.injOn
  exact (mem_filter.mp hQ).2

theorem clustersFar_of_cnf {F : Finset (Pattern n)} {X : Finset (Fin n)}
    {Es : Finset (Clause n)} (h : CClustersFar (cnfOf F) X Es) :
    ClustersFar F X (patsIn F Es) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx x' hx' hne => ?_, fun E hE E' hE' hne => ?_, fun x hx E hE => ?_⟩
  · have := h1 x hx x' hx' hne
    rwa [cFar_cnfOf, cnbhd_cnfOf, cnbhd_cnfOf] at this
  · have := h2 _ (mem_filter.mp hE).2 _ (mem_filter.mp hE').2
      (fun e => hne (clauseOf_injective e))
    rwa [cFar_cnfOf, cvars_clauseOf_support, cvars_clauseOf_support] at this
  · have := h3 x hx _ (mem_filter.mp hE).2
    rwa [cFar_cnfOf, cnbhd_cnfOf, cvars_clauseOf_support] at this

/-! ### The lower bounds for a CNF -/

/-- **The lower bounds with released variables, for a CNF `G`** in which every variable lies in at
most `2P` clauses: unsatisfiable; (clusters) every refutation with deletion, in any of DBC⁻,
DRAT⁻, DSPR⁻, DPR⁻, DSR⁻, whose deleted clauses of `G` contain a variable of the list `qs` or
belong to `Es`, the clusters pairwise far apart and `2P |qs| + |Es| + 6P + 5 ≤ W`, makes `s`
additions with `2^b ≤ 2 · blowR (2P) |qs| s`; (local) every such refutation in DBC⁻, DRAT⁻,
DSPR⁻ or DPR⁻, for a set `X` of released variables with `2P |X| + |Es| + 4 ≤ W`, in which every
added clause contains at most one variable of `X`, makes at least `2^{b₄}` additions. -/
def CNFRelGood (P b b₄ W : ℕ) (G : CNF n) : Prop :=
  (∀ v : Fin n → Bool, ∃ C ∈ G, ¬ Satisfies v C) ∧
  (∀ (R : Rule) (E : List (DStep n)), DRefutation R G E →
    ∀ (qs : List (Fin n)) (Es : Finset (Clause n)), qs.Nodup →
    2 * P * qs.length + Es.card + (6 * P + 5) ≤ W → CClustersFar G qs.toFinset Es →
    (∀ C ∈ delInput G E, (∃ x ∈ qs, x ∈ cvars C) ∨ C ∈ Es) →
    2 ^ b ≤ 2 * Release.blowR (2 * P) qs.length (addCount E)) ∧
  (∀ (R : Rule) (E : List (DStep n)), R ≠ Rule.SR → DRefutation R G E →
    ∀ (X : Finset (Fin n)) (Es : Finset (Clause n)),
    2 * P * X.card + Es.card + 4 ≤ W → CClustersFar G X Es →
    (∀ C ∈ delInput G E, (∃ x ∈ X, x ∈ cvars C) ∨ C ∈ Es) →
    (∀ C, DStep.add C ∈ E → (cvars C ∩ X).card ≤ 1) → 2 ^ b₄ ≤ addCount E)

section Regular

variable {P N : ℕ}

theorem mem_delInput_of_inputDeleted {F : Finset (Pattern n)} {E : List (DStep n)}
    {Q : Pattern n} (hQ : Q ∈ inputDeleted F E) : clauseOf Q ∈ delInput (cnfOf F) E := by
  classical
  obtain ⟨h1, h2⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨mem_image_of_mem _ h1, h2⟩

/-- From the lower bounds of the set of faces. -/
theorem cnfRelGood_of {b b₄ W : ℕ} {F : Finset (Pattern (N * 3))}
    (h : RelLowerBoundF P N b b₄ W F) : CNFRelGood P b b₄ W (cnfOf F) := by
  classical
  obtain ⟨hu, hcl, hloc⟩ := h
  refine ⟨unsat_cnfOf_of_not_satF hu, fun R E hE qs Es hnd hW hfar hdel => ?_,
    fun R E hR hE X Es hW hfar hdel hadd => ?_⟩
  · obtain ⟨G', L', D', h1, h2, h3, h4, -⟩ := delBud_of_dRefutation_track R E hE
    have hc := card_patsIn_le F Es
    have h5 := hcl qs (patsIn F Es) hnd (by unfold Critical.Sparse.restrM; omega)
        (clustersFar_of_cnf hfar) _ _
      G' D' L' h1 (fun Q hQ => by
        have hQD := h4 hQ
        rcases hdel _ (mem_delInput_of_inputDeleted hQD) with ⟨x, hx, hxQ⟩ | hQE
        · exact Or.inl ⟨x, hx, by rwa [cvars_clauseOf_support] at hxQ⟩
        · exact Or.inr (mem_filter.mpr ⟨(mem_filter.mp hQD).1, hQE⟩)) h2
    exact h5.trans (Nat.mul_le_mul_left _ (blowR_mono (2 * P) qs.length h3))
  · obtain ⟨G', L', D', h1, h2, h3, h4, h5⟩ := delBud_of_dRefutation_track R E hE
    have hc := card_patsIn_le F Es
    have h6 := hloc X (patsIn F Es) (by omega) (clustersFar_of_cnf hfar) _ _ G' D' L' h1
      (fun A σ hS => noXImg_of_wcls hR X hS) (fun Q hQ => by
        have hQD := h4 hQ
        rcases hdel _ (mem_delInput_of_inputDeleted hQD) with ⟨x, hx, hxQ⟩ | hQE
        · exact Or.inl ⟨x, hx, by rwa [cvars_clauseOf_support] at hxQ⟩
        · exact Or.inr (mem_filter.mpr ⟨(mem_filter.mp hQD).1, hQE⟩))
      (fun A hA => by
        have := hadd _ (h5 A hA)
        rwa [cvars_clauseOf_support] at this) h2
    exact h6.trans h3

open Classical in
/-- **Freed variables for a uniformly random simple regular 3-CNF, `P ≥ 4304`, in Buss and Thapen's
systems.** For `P ≥ 4304`, `K ≥ shellK P` and `ε > 0`, eventually in `N`: the set of simple
`2P`-regular sign-balanced 3-CNFs on `3N` variables is non-empty and at least a `1 − ε`
fraction of its elements `G` has
`CNFRelGood P (restrBK P N (2K)) (restrBK P N (4K)) (restrWdK P N (2K)) G`. -/
theorem bussThapen_uniform_simpleRegularCNF_release_4304 (hP : 4304 ≤ P) {K : ℕ} (hK : shellK P ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (simpleRegularSet P N).Nonempty ∧
      (1 - ε) * ((simpleRegularSet P N).card : ℝ) ≤
        (((simpleRegularSet P N).filter fun G => CNFRelGood P (restrBK P N (2 * K))
          (restrBK P N (4 * K)) (restrWdK P N (2 * K)) G).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_release_4304 hP hK hε] with N hN
  refine ⟨hN.1.image _, ?_⟩
  rw [card_simpleRegularSet]
  refine hN.2.trans ?_
  have h1 : ((fSimpleSet P N).filter fun F => RelLowerBoundF P N (restrBK P N (2 * K))
      (restrBK P N (4 * K)) (restrWdK P N (2 * K)) F).card ≤
      ((fSimpleSet P N).filter fun F => CNFRelGood P (restrBK P N (2 * K))
        (restrBK P N (4 * K)) (restrWdK P N (2 * K)) (cnfOf F)).card :=
    card_le_card fun F hF => by
      rw [mem_filter] at hF ⊢
      exact ⟨hF.1, cnfRelGood_of hF.2⟩
  have h2 : ((fSimpleSet P N).filter fun F => CNFRelGood P (restrBK P N (2 * K))
        (restrBK P N (4 * K)) (restrWdK P N (2 * K)) (cnfOf F)).card =
      ((simpleRegularSet P N).filter fun G => CNFRelGood P (restrBK P N (2 * K))
        (restrBK P N (4 * K)) (restrWdK P N (2 * K)) G).card := by
    unfold simpleRegularSet
    rw [filter_image, card_image_of_injective _ cnfOf_injective]
  exact_mod_cast h1.trans h2.le

end Regular

end Redundancy.Systems
