import Statement
import Redundancy.Bridge.PoolLowerBound
import Redundancy.Clausal.ER
import Redundancy.Deletion.FreedVariableSystems
import Redundancy.InPlace.Main

/-!
# From the library to the statements of `Statement.lean`

The refutation systems of `Definitions/` are the ones the library uses; this module proves the
remaining translations (the generic derivations of the library against `Derives`, `Refutes`,
`DRefutes`; faces against clauses; the deletion regimes; in-place extended resolution) and proves
the statements of Theorems 1 to 6, Corollary 8, Proposition 10 and the sanity statements.
`Solution.lean` restates them.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

theorem rank_pos {R : Rule} (h : R ≠ .BC) : 1 ≤ R.rank := by
  cases R <;> simp_all [Rule.rank]

theorem rank_le_three {R : Rule} (h : R ≠ .SR) : R.rank ≤ 3 := by
  cases R <;> simp_all [Rule.rank]

/-! ### Refutations -/

theorem derives_iff (R : Rule) (F : CNF n) (L : List (Clause n)) :
    Derives R F L ↔ Systems.Derivation R F L := by
  induction L with
  | nil => exact ⟨fun _ => .nil, fun _ => trivial⟩
  | cons C L ih =>
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact .step (ih.mp h1) h2 h3 h4
    · intro h
      cases h with
      | step h1 h2 h3 h4 => exact ⟨ih.mpr h1, h2, h3, h4⟩

/-- same list. -/
theorem refutes_iff (R : Rule) (F : CNF n) (L : List (Clause n)) :
    Refutes R F L ↔ Systems.Refutation R F L :=
  and_congr (derives_iff R F L) Iff.rfl

theorem dRefutesFrom_iff (R : Rule) (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    DRefutesFrom R F Γ E ↔ Systems.DRefutationOf (Step R) F Γ E
  | [], _ => Iff.rfl
  | .add _ :: E, _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (dRefutesFrom_iff R F E _)))
  | .del _ :: E, _ => and_congr Iff.rfl (dRefutesFrom_iff R F E _)

/-- step for step. -/
theorem dRefutes_iff (R : Rule) (F : CNF n) (E : List (DStep n)) :
    DRefutes R F E ↔ Systems.DRefutation R F E := dRefutesFrom_iff R F E F

theorem inputSubsumed_iff (F : CNF n) : ∀ (E : List (DStep n)) (Γ : CNF n),
    InputSubsumed F Γ E ↔ Systems.SubsumesInput F Γ E
  | [], _ => Iff.rfl
  | .add _ :: E, _ => inputSubsumed_iff F E _
  | .del _ :: E, _ => and_congr Iff.rfl (inputSubsumed_iff F E _)

theorem adds_eq : ∀ E : List (DStep n), additions E = Systems.addCount E
  | [] => rfl
  | .add _ :: E => congrArg (· + 1) (adds_eq E)
  | .del _ :: E => adds_eq E

/-- An upper bound with deletion transfers. -/
theorem dRefutes_of_bt {R : Rule} {F : CNF n} {E : List (DStep n)}
    (h : Systems.DRefutation R F E) : DRefutes R F E := by
  exact (dRefutes_iff R F E).mpr h

theorem lowerBoundNoDeletion_of {F : CNF n} {b : ℕ}
    (h : Systems.NoDelLowerBound F b) : LowerBoundNoDeletion F b :=
  fun R L hL => h.1 R L ((refutes_iff R F L).mp hL)

theorem lowerBoundInputSubsumed_of {F : CNF n} {b : ℕ} (h : Systems.DerivedDelLowerBound F b) :
    LowerBoundInputSubsumed F b := fun R E hE hk => by
  rw [adds_eq]
  exact h.1 R _ ((dRefutes_iff R F E).mp hE) ((inputSubsumed_iff F E F).mp hk)

theorem LowerBoundNoDeletion.mono {F : CNF n} {b b' : ℕ} (h : LowerBoundNoDeletion F b) (hb : b' ≤
    b) :
    LowerBoundNoDeletion F b' := fun R L hL =>
  (Nat.pow_le_pow_right (by norm_num) hb).trans (h R L hL)

theorem LowerBoundInputSubsumed.mono {F : CNF n} {b b' : ℕ} (h : LowerBoundInputSubsumed F b)
    (hb : b' ≤ b) :
    LowerBoundInputSubsumed F b' := fun R E hE hk =>
  (Nat.pow_le_pow_right (by norm_num) hb).trans (h R E hE hk)

/-! ### Clauses and faces

The library works with faces of the cube (`Pattern n`): the face `A` stands for the clause
`Clausal.clauseOf A` that its corners falsify. `Clausal.pats Γ` is the set of faces of the
non-tautological clauses of `Γ`, `Systems.cnfOf G` the CNF of a set of faces. -/

section Faces

open DeletionLemmas Cnf DRATvsER

theorem cnfOf_pats {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) : Systems.cnfOf (Clausal.pats F) = F :=
    by
  classical
  have hF' : ∀ C ∈ F, ¬ Taut C := hF
  have h := Clausal.Parity.image_clauseOf_pats F
  rw [Finset.filter_false_of_mem hF', Finset.sdiff_empty] at h
  exact h

theorem card_pats {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) : (Clausal.pats F).card = F.card := by
  conv_rhs => rw [← cnfOf_pats hF]
  exact (Finset.card_image_of_injective _ Clausal.clauseOf_injective).symm

theorem empty_mem_pats {Γ : CNF n} (h : (∅ : Clause n) ∈ Γ) : Pattern.empty n ∈ Clausal.pats Γ :=
    by
  rw [Clausal.mem_pats, Clausal.clauseOf_empty]
  exact h

theorem erNames_of {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ} (h : InPlaceER X F Γ k) :
    Clausal.Parity.ERNames X F Γ k := by
  induction h with
  | start => exact .start
  | res _ hs ih => exact .res ih hs
  | del C _ hC ih => exact .del C ih hC
  | define z a b g _ hz ha hb hzΓ ih =>
    exact .define z a b g ih hz ha hb fun hmem => hzΓ (Clausal.Parity.mem_vars.mp hmem)

/-- step for step. -/
theorem erLive_of {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ} (hF : ∀ C ∈ F, ¬ Taut C)
    (h : InPlaceER X F Γ k) : ERLive X (Clausal.pats F) (Clausal.pats Γ) k :=
  (Clausal.Parity.erNames_bridge hF (erNames_of h)).2

theorem resStep_of_sieve {G : Finset (Pattern n)} {A : Pattern n} (h : FamilySieveStep G A) :
    ResStep (Systems.cnfOf G) (Clausal.clauseOf A) := by
  refine ⟨Clausal.not_tautology_clauseOf A, ?_⟩
  have weak : ∀ P ∈ G, P.Le A → ∃ B ∈ Systems.cnfOf G, B ⊆ Clausal.clauseOf A := fun P hP hle =>
    ⟨_, Finset.mem_image_of_mem _ hP, Clausal.del_clauseOf_mono hle⟩
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl (weak P hP hle)
  by_cases ht : (i, true) ∈ A.fixed
  · exact Or.inl (weak P1 hP1 (Pattern.le_of_forall_covers fun v hv => h1 v ⟨hv, hv _ ht⟩))
  by_cases hf : (i, false) ∈ A.fixed
  · exact Or.inl (weak P0 hP0 (Pattern.le_of_forall_covers fun v hv => h0 v ⟨hv, hv _ hf⟩))
  have hfree : A.Free i := ⟨ht, hf⟩
  have l0 : P0.Le (A.assign i false hfree) := Pattern.le_of_forall_covers fun v hv =>
    h0 v ((Pattern.assign_covers_iff A i false hfree v).mp hv)
  have l1 : P1.Le (A.assign i true hfree) := Pattern.le_of_forall_covers fun v hv =>
    h1 v ((Pattern.assign_covers_iff A i true hfree v).mp hv)
  have s0 : Clausal.clauseOf P0 ⊆ insert (i, true) (Clausal.clauseOf A) :=
    Clausal.del_clauseOf_subset_insert l0
  have s1 : Clausal.clauseOf P1 ⊆ insert (i, false) (Clausal.clauseOf A) :=
    Clausal.del_clauseOf_subset_insert l1
  by_cases m0 : (i, true) ∈ Clausal.clauseOf P0
  · by_cases m1 : (i, false) ∈ Clausal.clauseOf P1
    · refine Or.inr ⟨(i, true), _, Finset.mem_image_of_mem _ hP0, _,
        Finset.mem_image_of_mem _ hP1, m0, m1, fun l hl => ?_, fun l hl => ?_⟩
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hl
        exact (Finset.mem_insert.mp (s0 hmem)).resolve_left hne
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hl
        exact (Finset.mem_insert.mp (s1 hmem)).resolve_left hne
    · exact Or.inl ⟨_, Finset.mem_image_of_mem _ hP1, fun l hl =>
        (Finset.mem_insert.mp (s1 hl)).resolve_left fun e => m1 (e ▸ hl)⟩
  · exact Or.inl ⟨_, Finset.mem_image_of_mem _ hP0, fun l hl =>
      (Finset.mem_insert.mp (s0 hl)).resolve_left fun e => m0 (e ▸ hl)⟩

/-- with no more steps (erasing an
absent face is dropped). -/
theorem inPlaceER_of_erLive {X : Finset (Fin n)} {G₀ G : Finset (Pattern n)} {k : ℕ}
    (h : ERLive X G₀ G k) : ∃ k', k' ≤ k ∧
        InPlaceER X (Systems.cnfOf G₀) (Systems.cnfOf G) k' := by
  classical
  induction h with
  | start => exact ⟨0, le_rfl, .start⟩
  | @sieve G k A _ hs ih =>
    obtain ⟨k', hk, h'⟩ := ih
    refine ⟨k' + 1, by omega, ?_⟩
    rw [Systems.cnfOf_insert]
    exact .res h' (resStep_of_sieve hs)
  | @del G k P _ ih =>
    obtain ⟨k', hk, h'⟩ := ih
    by_cases hP : P ∈ G
    · refine ⟨k' + 1, by omega, ?_⟩
      rw [Systems.cnfOf_erase]
      exact .del _ h' (Finset.mem_image_of_mem _ hP)
    · rw [Finset.erase_eq_of_notMem hP]
      exact ⟨k', by omega, h'⟩
  | @define G k z a b g _ hz ha hb hu ih =>
    obtain ⟨k', hk, h'⟩ := ih
    refine ⟨k' + 4, by omega, ?_⟩
    have e : Systems.cnfOf (G ∪ defBlankets z a b g) = Systems.cnfOf G ∪ defClauses z a b g
        := by
      rw [Systems.cnfOf, Finset.image_union]
      exact congrArg _ (Clausal.Parity.defClauses_eq z a b g).symm
    rw [e]
    refine .define z a b g h' hz ha hb ?_
    rintro ⟨C, hC, c, hc⟩
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hC
    exact hu Q hQ ((Q.mem_support_iff z).mpr ⟨!c, Clausal.mem_clauseOf.mp hc⟩)

/-- Resolution with deletion (`DelER` without definitions) is `ERLive` with the empty pool. -/
theorem erLive_of_delER {W : ℕ} {base G : Finset (Pattern n)} {k e : ℕ}
    (h : DeletionLowerBound.DelER W base G k e) : e = 0 → ERLive ∅ base G k := by
  induction h with
  | start => exact fun _ => .start
  | sieve _ hs _ ih => exact fun he => .sieve (ih he) hs
  | del P _ ih => exact fun he => .del P (ih he)
  | define z a b g _ _ _ _ _ => exact fun he => absurd he (Nat.succ_ne_zero _)

end Faces

/-- The names lower bound from a BC⁻ lower bound: a resolution refutation with deletion is a list of
RUP
lines (`Systems.resLowerBound_of_bcLowerBound`), then `PoolBound.ERLive.log_names_lowerBound`. -/
theorem poolSizeLowerBound_of {F : CNF n} {b : ℕ} (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    (h : ∀ L, Refutes .BC F L → 2 ^ b ≤ 2 * L.length) : PoolSizeLowerBound F b := by
  intro X Γ k a hrun he ha ha1
  have hcnf := cnfOf_pats hF
  have hfloor : PoolBound.ResLowerBound (Clausal.pats F) (2 ^ (b - 1)) :=
    Systems.resLowerBound_of_bcLowerBound (by rw [hcnf]; exact hocc) fun L hL => by
      rw [hcnf] at hL
      exact h L ((refutes_iff .BC F L).mpr hL)
  exact PoolBound.ERLive.log_names_lowerBound hfloor (erLive_of hF hrun) (empty_mem_pats he)
    (by rw [card_pats hF]; exact ha) ha1

/-- The lower bound with new variables, from the library's `Systems.RegLowerBoundCNF`. -/
theorem lowerBoundSpareVariables_of {F : CNF n} {b : ℕ} (h : Systems.RegLowerBoundCNF F b) :
    LowerBoundSpareVariables F b := fun t R E hE hk => by
  rw [adds_eq]
  exact h t R (full (n + t)) E ((dRefutesFrom_iff R _ E _).mp hE)
    ((inputSubsumed_iff _ E _).mp hk)

theorem LowerBoundSpareVariables.mono {F : CNF n} {b b' : ℕ} (h : LowerBoundSpareVariables F b)
    (hb : b' ≤ b) :
    LowerBoundSpareVariables F b' := fun t R E hE hk =>
  (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hb)).trans (h t R E hE hk)

/-! ### 3-XOR systems, the constant, the layered models -/

section Xor

variable {m : ℕ}

/-- A 3-XOR system, in the library's structure (same fields). -/
def toX (X : Xor3 n m) : Xor3 n m := ⟨X.i, X.j, X.k, X.hij, X.hik, X.hjk, X.rhs⟩

/-- The system of a 3-XOR system (`charge` is the forbidden parity). -/
def boardOf (X : Xor3 n m) : ParityBoard n (Fin m) :=
  ⟨X.i, X.j, X.k, X.hij, X.hik, X.hjk, fun u => !X.rhs u⟩

theorem xorOf_boardOf (X : Xor3 n m) : Clausal.xorOf (boardOf X) = toX X := by
  cases X
  simp [boardOf, Clausal.xorOf, toX]

theorem cnfOf_boardOf (X : Xor3 n m) : Systems.cnfOf (NearAutomorphism.board (boardOf X)) =
    X.cnf := by
  rw [Systems.cnfOf_board, xorOf_boardOf]
  rfl

theorem xor_nontaut (X : Xor3 n m) : ∀ C ∈ X.cnf, ¬ Taut C := by
  rw [← cnfOf_boardOf X]
  exact Systems.not_tautology_cnfOf _

end Xor

/-- The constant `c₁` is `prBs lpK`. -/
theorem isXorConstant_eq {d : ℕ} (h : IsXorConstant d) : d = RandomXor.prBs RandomXor.lpK :=
  Clausal.srConstant_eq h

theorem card_xorSample (N : ℕ) : Fintype.card (XorSample N) = (N * 3).factorial ^ 6 := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

theorem xorGood_of {N b : ℕ} {ω : XorSample N} (h : Systems.XorSampleLowerBounds N b ω)
    (hr : Systems.XorSampleReg N b ω) : GoodXorSample N b ω := by
  obtain ⟨⟨rhs, m, e, hu⟩, hall⟩ := h
  refine ⟨⟨rhs, m, e, hu⟩, fun rhs m e => ?_⟩
  obtain ⟨hm, hfl⟩ := hall rhs m e
  refine ⟨hm, fun hu => ?_⟩
  obtain ⟨ho, h1, h2⟩ := hfl hu
  have h1' := lowerBoundNoDeletion_of h1
  exact ⟨ho, h1', lowerBoundInputSubsumed_of h2, lowerBoundSpareVariables_of (hr rhs m e hu),
    poolSizeLowerBound_of (xor_nontaut _) ho (h1' .BC)⟩

open Classical in
/-- From `Systems.xor_all_whp_collected` (`xor_floors_whp_collected` with the spare variable
lower bound). -/
theorem Bridge.random3Xor_lowerBounds : Random3XorLowerBounds := by
  intro d hd ε hε
  rw [isXorConstant_eq hd]
  filter_upwards [Systems.xor_all_whp_collected hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : XorSample (2 ^ 30 * M) =>
        Systems.XorSampleLowerBounds (2 ^ 30 * M)
          (2 ^ 30 * M * 3 / RandomXor.prBs RandomXor.lpK) ω ∧
        Systems.XorSampleReg (2 ^ 30 * M)
          (2 ^ 30 * M * 3 / RandomXor.prBs RandomXor.lpK) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  exact card_le_card fun ω hω =>
    mem_filter.mpr ⟨mem_univ _, xorGood_of (mem_filter.mp hω).2.1 (mem_filter.mp hω).2.2⟩

/-- From `Systems.sr_separated_from_pr`. -/
theorem Bridge.srSeparatedFromPR : SRSeparatedFromPR := by
  intro s hs ℓ hM
  obtain ⟨lab, rhs, hocc, hu, ⟨L, hL, hlen⟩, hfl⟩ := Systems.sr_separated_from_pr s hs ℓ hM
  exact ⟨lab, rhs, hocc, hu, ⟨L, (refutes_iff .SR _ L).mpr hL, hlen⟩, fun R hR L hL =>
    hfl R (rank_le_three hR) L ((refutes_iff R _ L).mp hL)⟩

/-- From `Systems.bussThapen_xor3_dratMinus_poly`. -/
theorem Bridge.xor3_polynomialDRAT : Xor3PolynomialDRAT := by
  intro n m X hu hocc R hR
  have hx := xorOf_boardOf X
  have hu' : ∀ v : Fin n → Bool, ∃ u, ¬ (Clausal.xorOf (boardOf X)).Holds v u := by
    rw [hx]
    exact hu
  obtain ⟨D, hD⟩ := Clausal.oddDependency_of_unsat hu'
  have hcnf : Systems.cnfOf (NearAutomorphism.board (boardOf X)) = X.cnf := by
    rw [Systems.cnfOf_board, hx]
    rfl
  have hread : ∀ x, ∃ u, x ∈ NearAutomorphism.vars (boardOf X) u := by
    intro x
    obtain ⟨C, hC, b, hb⟩ := hocc x
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨t.1, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb
    simp only [NearAutomorphism.vars, boardOf, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨E, hE, hlen⟩ := Systems.bussThapen_xor3_dratMinus_poly (boardOf X) hread
    (DSRLowerBound.patternHoles_board_eq_empty hD) (rank_pos hR)
  have hcard : (NearAutomorphism.board (boardOf X)).card = X.cnf.card := by
    rw [← hcnf, Systems.cnfOf, Finset.card_image_of_injective _ Clausal.clauseOf_injective]
  rw [hcnf] at hE
  refine ⟨E, dRefutes_of_bt hE, ?_⟩
  rw [← hcard]
  exact hlen

/-- From `SpareElimination.dbc_simulates_drat` (`Redundancy/InPlace/BlockedClauses.lean`). -/
theorem Bridge.dbcSimulatesDRAT : DBCSimulatesDRAT := by
  intro n F E hF hE
  obtain ⟨E', hE', hlen⟩ := SpareElimination.dbc_simulates_drat hF ((dRefutes_iff .RAT F E).mp hE)
  exact ⟨E', dRefutes_of_bt hE', hlen⟩

/-- `Bridge.xor3_polynomialDRAT`, then `Bridge.dbcSimulatesDRAT`. -/
theorem Bridge.xor3_polynomialDBC : Xor3PolynomialDBC := by
  intro n m X hu hocc
  obtain ⟨E, hE, hlen⟩ := Bridge.xor3_polynomialDRAT n m X hu hocc .RAT (by simp)
  obtain ⟨E', hE', hlen'⟩ := Bridge.dbcSimulatesDRAT n X.cnf E (xor_nontaut X) hE
  refine ⟨E', hE', hlen'.trans ?_⟩
  unfold bcCost
  gcongr

section Sparse

open Cnf.Sparse RandomClauses.FixedClauseThreshold
open Cnf.Critical.Sparse (shellK shellX_ge restrAK restrBK)

variable {P N : ℕ}

/-- by unfolding. -/
theorem cnfConstant_eq (P : ℕ) : cnfConstant P =
    Cnf.Critical.Sparse.restrCw P * shellK P * (4 * 2 ^ restrAK P (shellK P)) := rfl

end Sparse

section Regular

open Cnf.Sparse RandomClauses.FixedClauseThreshold
open Cnf.Critical.Sparse (shellK shellX_ge restrAK restrBK)

variable {P N : ℕ}

/-- The formula of a sample is the library's `Systems.cfgCNF`, by unfolding. -/
theorem cfgCNF_eq (ω : ConfigurationSample P N) : configurationCNF ω = Systems.cfgCNF ω := rfl

theorem formulaGood_of {F : CNF (N * 3)} {b b' : ℕ} (hb : b' ≤ b) (h : Systems.CNFGood b F)
    (hnt : ∀ C ∈ F, ¬ Taut C) : GoodFormula F b' := by
  obtain ⟨-, hocc, hu, hex, hnd, hdd, hreg⟩ := h
  have hnd' := (lowerBoundNoDeletion_of hnd).mono hb
  exact ⟨hocc, hu, fun R => (hex R).imp fun L hL => (refutes_iff R _ L).mpr hL,
    hnd', (lowerBoundInputSubsumed_of hdd).mono hb, (lowerBoundSpareVariables_of hreg).mono hb,
    poolSizeLowerBound_of hnt hocc (hnd' .BC)⟩

open Classical in
/-- From `Systems.bussThapen_uniform_simpleRegularCNF_lowerBounds_4304` with `K = shellK P`. -/
theorem Bridge.randomRegular3Cnf_lowerBounds : RandomRegular3CnfLowerBounds := by
  intro P hP ε hε
  have hK1 : 1 ≤ shellK P := by
    have := shellX_ge P (by omega)
    unfold shellK
    omega
  filter_upwards [Systems.bussThapen_uniform_simpleRegularCNF_lowerBounds_4304 hP (K :=
      shellK P) le_rfl hε]
    with N hN
  have hb : N * 3 / cnfConstant P - 1 ≤ restrBK P N (shellK P) := by
    rcases Nat.eq_zero_or_pos (N * 3 / cnfConstant P) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · refine Systems.restrBK_linear (by omega) hK1 ?_
      rw [Nat.sub_add_cancel h0, ← cnfConstant_eq]
      exact Nat.div_mul_le_self _ _
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨F₀, Systems.mem_simpleRegularSet.mp hF₀⟩, ?_⟩
  rw [hset]
  refine hN2.trans ?_
  exact_mod_cast card_le_card fun F hF => by
    obtain ⟨hF1, hF2⟩ := mem_filter.mp hF
    have hS := Systems.mem_simpleRegularSet.mp hF1
    exact mem_filter.mpr ⟨mem_univ _, hS, formulaGood_of hb hF2 hS.not_tautology⟩

/-- by unfolding. -/
theorem cnfDeletionConstant_eq (P : ℕ) : cnfDeletionConstant P =
    Cnf.Critical.Sparse.restrCw P * (2 * shellK P) * (4 * 2 ^ restrAK P (2 * shellK P)) := rfl

/-- `ImpliedDeletions` is the library's `Systems.ImpliedDel`, step for step. -/
theorem impliedDeletions_iff : ∀ (E : List (DStep (N * 3))) (Γ : CNF (N * 3)),
    ImpliedDeletions Γ E ↔ Systems.ImpliedDel Γ E
  | [], _ => Iff.rfl
  | .add _ :: E, _ => impliedDeletions_iff E _
  | .del _ :: E, _ => and_congr Iff.rfl (impliedDeletions_iff E _)



/-- The clauses deleted, in the library's form, are among `deletedInput`. -/
theorem card_delInput_le (F : CNF (N * 3)) (E : List (DStep (N * 3))) :
    (Systems.delInput F E).card ≤ (deletedInput F E).card := by
  classical
  refine card_le_card fun C hC => ?_
  unfold Systems.delInput at hC
  unfold deletedInput
  obtain ⟨h1, h2⟩ := mem_filter.mp hC
  exact mem_filter.mpr ⟨h1, h2⟩

open Classical in
/-- From `Systems.xor_keep_whp_collected` and `Systems.bussThapen_d1_lowerBound`. -/
theorem Bridge.random3Xor_impliedDeletionLowerBounds : Random3XorImpliedDeletionLowerBounds := by
  intro d hd ε hε
  rw [isXorConstant_eq hd]
  filter_upwards [Systems.xor_keep_whp_collected hε] with M hM
  have hM' : (1 - ε) * (((2 ^ 30 * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : XorSample (2 ^ 30 * M) =>
        Systems.XorSampleKeep (2 ^ 30 * M)
          (2 ^ 30 * M * 3 / RandomXor.prBs RandomXor.lpK) ω).card : ℝ) := hM
  rw [card_xorSample, Nat.cast_pow]
  refine hM'.trans (Nat.cast_le.mpr ?_)
  refine card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, fun rhs m e hu R E hE hm => ?_⟩
  obtain ⟨G, hG, hk⟩ := (mem_filter.mp hω).2 rhs m e hu
  have hG' : Systems.cnfOf G = (layeredXor ω rhs e).cnf := hG
  have hcard : G.card = (layeredXor ω rhs e).cnf.card := by
    rw [← card_pats (xor_nontaut _), ← hG', Systems.pats_cnfOf]
  have := Systems.bussThapen_d1_lowerBound hk R E
    (by rw [hG']; exact (dRefutes_iff R _ E).mp hE)
    (by rw [hG']; exact (impliedDeletions_iff E _).mp hm)
  rwa [← adds_eq, hcard] at this

open Classical in
/-- From `Systems.bussThapen_uniform_simpleRegularCNF_deletion_4304` with `K = shellK P`
(`Systems.bussThapen_d1_lowerBound`, `SRCNF…boundedInputDeletion_lowerBound_of_structure`), and
`Systems.restrBK_linear`
for the two exponents. -/
theorem Bridge.randomRegular3Cnf_deletionLowerBounds : RandomRegular3CnfDeletionLowerBounds := by
  intro P hP dd hdd ε hε
  have hK1 : 1 ≤ shellK P := by
    have := shellX_ge P (by omega)
    unfold shellK
    omega
  filter_upwards [Systems.bussThapen_uniform_simpleRegularCNF_deletion_4304 hP (K :=
      shellK P) le_rfl
    hdd hε] with N hN
  have hb : N * 3 / cnfConstant P - 1 ≤ restrBK P N (shellK P) := by
    rcases Nat.eq_zero_or_pos (N * 3 / cnfConstant P) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · refine Systems.restrBK_linear (by omega) hK1 ?_
      rw [Nat.sub_add_cancel h0, ← cnfConstant_eq]
      exact Nat.div_mul_le_self _ _
  have hb2 : N * 3 / cnfDeletionConstant P - 1 ≤ restrBK P N (2 * shellK P) := by
    rcases Nat.eq_zero_or_pos (N * 3 / cnfDeletionConstant P) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · refine Systems.restrBK_linear (by omega) (by omega) ?_
      rw [Nat.sub_add_cancel h0, ← cnfDeletionConstant_eq]
      exact Nat.div_mul_le_self _ _
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨F₀, Systems.mem_simpleRegularSet.mp hF₀⟩, ?_⟩
  rw [hset]
  refine hN2.trans ?_
  exact_mod_cast card_le_card fun F hF => by
    obtain ⟨hF1, hu, hd1, hle⟩ := mem_filter.mp hF
    have hS := Systems.mem_simpleRegularSet.mp hF1
    refine mem_filter.mpr ⟨mem_univ _, hS, hu, fun R E hE hm => ?_, fun R E hE hk => ?_⟩
    · rw [adds_eq]
      exact (Nat.pow_le_pow_right (by norm_num) hb).trans
        (hd1 R _ ((dRefutes_iff R F E).mp hE) ((impliedDeletions_iff E F).mp hm))
    · rw [adds_eq]
      exact (Nat.pow_le_pow_right (by norm_num) hb2).trans
        (hle R _ ((dRefutes_iff R F E).mp hE) ((card_delInput_le F E).trans hk))

/-- by unfolding. -/
theorem cnfFreedWidth_eq (P : ℕ) : cnfFreedWidth P = Cnf.Critical.Sparse.restrCw P *
    (2 * shellK P) :=
    rfl

/-- by unfolding. -/
theorem cnfFreedConstant_eq (P : ℕ) : cnfFreedConstant P =
    Cnf.Critical.Sparse.restrCw P * (4 * shellK P) * (4 * 2 ^ restrAK P (4 * shellK P)) := rfl

/-- `eliminationBlowup` is the library's `Release.blowR`. -/
theorem elimBlow_eq (r : ℕ) : ∀ k s : ℕ, eliminationBlowup r k s = Release.blowR r k s
  | 0, _ => rfl
  | k + 1, s => by simp only [eliminationBlowup, Release.blowR, elimBlow_eq r k s]

/-- `ClustersFarApart` is the library's `Systems.CClustersFar`, by unfolding. -/
theorem clustersFarApart_iff (F : CNF n) (X : Finset (Fin n)) (Es : Finset (Clause n)) :
    ClustersFarApart F X Es ↔ Systems.CClustersFar F X Es := Iff.rfl





open Classical in
/-- From `Systems.bussThapen_uniform_simpleRegularCNF_release_4304` with `K = shellK P`
(`SRCNF…releasedVariable_lowerBound_of_structure`,
`SRCNF…releasedVariables_lowerBound_of_structure`), and
`Systems.restrBK_linear` for the two exponents. -/
theorem Bridge.randomRegular3Cnf_releaseLowerBounds : RandomRegular3CnfFreedVariableLowerBounds :=
    by
  intro P hP ε hε
  have hK1 : 1 ≤ shellK P := by
    have := shellX_ge P (by omega)
    unfold shellK
    omega
  filter_upwards [Systems.bussThapen_uniform_simpleRegularCNF_release_4304 hP (K :=
      shellK P) le_rfl hε]
    with N hN
  have hb2 : N * 3 / cnfDeletionConstant P - 1 ≤ restrBK P N (2 * shellK P) := by
    rcases Nat.eq_zero_or_pos (N * 3 / cnfDeletionConstant P) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · refine Systems.restrBK_linear (by omega) (by omega) ?_
      rw [Nat.sub_add_cancel h0, ← cnfDeletionConstant_eq]
      exact Nat.div_mul_le_self _ _
  have hb4 : N * 3 / cnfFreedConstant P - 1 ≤ restrBK P N (4 * shellK P) := by
    rcases Nat.eq_zero_or_pos (N * 3 / cnfFreedConstant P) with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · refine Systems.restrBK_linear (by omega) (by omega) ?_
      rw [Nat.sub_add_cancel h0, ← cnfFreedConstant_eq]
      exact Nat.div_mul_le_self _ _
  have hW : N * 3 / cnfFreedWidth P = Cnf.Critical.Sparse.restrWdK P N (2 * shellK P) := by
    rw [Cnf.Critical.Sparse.restrWdK_eq, cnfFreedWidth_eq]
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨F₀, hF₀⟩, hN2⟩ := hN
  refine ⟨⟨F₀, Systems.mem_simpleRegularSet.mp hF₀⟩, ?_⟩
  rw [hset]
  refine hN2.trans ?_
  exact_mod_cast card_le_card fun F hF => by
    obtain ⟨hF1, hu, hcl, hloc⟩ := mem_filter.mp hF
    have hS := Systems.mem_simpleRegularSet.mp hF1
    have hdel : ∀ (E : List (DStep (N * 3))), ∀ C ∈ Systems.delInput F E,
        C ∈ deletedInput F E := by
      intro E C hC
      unfold Systems.delInput at hC
      unfold deletedInput
      obtain ⟨h1, h2⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨h1, h2⟩
    refine mem_filter.mpr ⟨mem_univ _, hS, hu, fun R E hE qs Es hnd hWle hfar hd => ?_,
      fun R E hR hE X Es hWle hfar hd hadd => ?_⟩
    · rw [adds_eq, elimBlow_eq]
      exact (Nat.pow_le_pow_right (by norm_num) hb2).trans
        (hcl R _ ((dRefutes_iff R F E).mp hE) qs Es hnd (hW ▸ hWle)
          ((clustersFarApart_iff F _ Es).mp hfar) fun C hC => hd C (hdel E C hC))
    · rw [adds_eq]
      exact (Nat.pow_le_pow_right (by norm_num) hb4).trans
        (hloc R _ hR ((dRefutes_iff R F E).mp hE) X Es (hW ▸ hWle)
          ((clustersFarApart_iff F X Es).mp hfar) (fun C hC => hd C (hdel E C hC))
          fun C hC => hadd C (hC))

/-- From `Systems.simpleRegularCNF_iff_berge` (`Cnf.Girth.girth_iff`),
`Systems.SimpleRegularCNF.card_eq`. -/
theorem Bridge.simpleRegular_characterisation : SimpleRegularCharacterisation := by
  intro P N F
  refine ⟨Systems.simpleRegularCNF_iff_berge, fun h => ⟨Systems.SimpleRegularCNF.card_eq h,
    fun hP x => ?_⟩⟩
  have hpos : 0 < (F.filter fun C => ((x, true) : Lit (N * 3)) ∈ C).card := by
    rw [h.2.1 (x, true)]
    exact hP
  obtain ⟨C, hC⟩ := card_pos.mp hpos
  exact ⟨C, (mem_filter.mp hC).1, true, (mem_filter.mp hC).2⟩

/-- From `Systems.simpleRegularSet_nonempty` (the lopsided local lemma of
`Redundancy/Models/Regular/ConfigurationSimple.lean`). -/
theorem Bridge.simpleRegular_exists : SimpleRegularExists := by
  intro P N hP hbig
  obtain ⟨F, hF⟩ := Systems.simpleRegularSet_nonempty hP hbig
  exact ⟨F, Systems.mem_simpleRegularSet.mp hF⟩

open Classical in
/-- From `Systems.card_cfgCNF_fibre`. -/
theorem Bridge.configurationModel_fibres : ConfigurationModelFibres := by
  intro P N F hF
  have h := Systems.card_cfgCNF_fibre hF
  rw [show N * 3 * 2 = 6 * N by ring] at h
  convert h
  exact cfgCNF_eq _

end Regular

/-! ### Clausal extended resolution, and the equivalence  -/

section ER

variable {N : ℕ}

theorem dratSim_iff (q : ℕ → ℕ) : DratSimulatesER q ↔ Clausal.ER.DratSimTB q := by
  constructor
  · intro h n N hn F hF hocc E hE
    obtain ⟨D, hD, hl⟩ := h n N hn F hF hocc E
      hE
    exact ⟨D, (dRefutes_iff .RAT F D).mp hD, hl⟩
  · intro h n N hn F hF hocc E hE
    obtain ⟨D, hD, hl⟩ := h n N hn F hF hocc E hE
    exact ⟨D, dRefutes_of_bt hD, hl⟩

theorem inPlaceSim_iff (q : ℕ → ℕ) : InPlaceSimulatesER q ↔ Clausal.ER.InPlaceSimTB q := by
  constructor
  · intro h n N hn F hF hocc E hE
    obtain ⟨Γ, k, hrun, he, hl⟩ := h n N hn F hF hocc E
      hE
    exact ⟨_, k, erLive_of hF hrun, empty_mem_pats he, hl⟩
  · intro h n N hn F hF hocc E hE
    obtain ⟨G, k, hG, he, hl⟩ := h n N hn F hF hocc E hE
    obtain ⟨k', hk', hrun⟩ := inPlaceER_of_erLive hG
    rw [cnfOf_pats hF] at hrun
    exact ⟨_, k', hrun, Systems.empty_mem_cnfOf he, hk'.trans hl⟩

/-- `Clausal.ER.dratSimTB_iff`, which is `InPlaceER.dratSimulatesER_iff_extSpaceSim`
transported to textbook ER and to formulas in which every variable occurs. -/
theorem Bridge.dratSimulatesER_iff_inPlace : DratSimulatesERIffInPlace := by
  constructor
  · rintro ⟨q, hp, hq⟩
    obtain ⟨q', hp', hq'⟩ := Clausal.ER.dratSimTB_iff.mp ⟨q, hp, (dratSim_iff q).mp hq⟩
    exact ⟨q', hp', (inPlaceSim_iff q').mpr hq'⟩
  · rintro ⟨q, hp, hq⟩
    obtain ⟨q', hp', hq'⟩ := Clausal.ER.dratSimTB_iff.mpr ⟨q, hp, (inPlaceSim_iff q).mp hq⟩
    exact ⟨q', hp', (dratSim_iff q').mpr hq'⟩

end ER

/-- `ERLive.dratMinus`, then `Systems.dRefutation_of_delChecked_oneLit`. -/
theorem Bridge.inPlace_to_drat : InPlaceToDRAT := by
  intro n F Γ k hF hocc h he R hR
  obtain ⟨k', hk', h2⟩ := (erLive_of hF h).dratMinus
  have hcnf := cnfOf_pats hF
  obtain ⟨E, hE, hlen⟩ := Systems.dRefutation_of_delChecked_oneLit (rank_pos hR)
    (by rw [hcnf]; exact hocc) h2 (empty_mem_pats he)
  rw [hcnf] at hE
  exact ⟨E, dRefutes_of_bt hE, by omega⟩

/-- `Clausal.ER.delChecked_of_dRefutation`, then `InPlaceER.erLive_of_dratMinus`, then
`inPlaceER_of_erLive`. -/
theorem Bridge.drat_to_inPlace_twoSpare : DRATToInPlaceTwoSpare := by
  intro n F E hF hE
  obtain ⟨G, k, hG, he, hk⟩ := Clausal.ER.delChecked_of_dRefutation (base := Clausal.pats F)
    E F 0
    .start ((dRefutes_iff .RAT F E).mp hE)
  obtain ⟨G', k', hG', he', hk'⟩ := Redundancy.InPlaceER.erLive_of_dratMinus hG he
  obtain ⟨k'', hk'', hrun⟩ := inPlaceER_of_erLive hG'
  have hbase : Systems.cnfOf ((Clausal.pats F).image
      (Pattern.lift (cubeEmb (Nat.le_add_right n 2)))) = embed (Nat.le_add_right n 2) F := by
    rw [← Systems.embed_cnfOf, cnfOf_pats hF]
  rw [hbase] at hrun
  refine ⟨_, k'', hrun, Systems.empty_mem_cnfOf he', hk''.trans (hk'.trans ?_)⟩
  rw [Nat.zero_add] at hk
  rw [card_pats hF]
  exact Nat.mul_le_mul hk (Redundancy.InPlaceER.ratCost_mono₂ le_rfl (by omega))

/-- `Redundancy.InPlaceER` is `InPlaceER`, constructor for constructor. -/
theorem weak_of_inPlaceER {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ} (h : InPlaceER X F Γ k) :
    InPlaceER X F Γ k := by
  induction h with
  | start => exact .start
  | res _ hr ih => exact .res ih hr
  | del C _ hC ih => exact .del C ih hC
  | define z a b g _ hz ha hb ho ih => exact .define z a b g ih hz ha hb ho

/-- `SpareElimination.dratMinus_of_inPlaceER_succ2` through the `InPlaceER` bridge. -/
theorem Bridge.inPlace_twoSpare_to_drat : InPlaceTwoSpareToDRAT := by
  intro n F Γ k hF hocc h he
  obtain ⟨E, hE, hlen⟩ := SpareElimination.dratMinus_of_inPlaceER_succ2 (F := F) hF hocc
    (weak_of_inPlaceER h) he
  exact ⟨E, dRefutes_of_bt hE, hlen⟩

/-- `PoolBound.ERLive.log_names_lowerBound`; the hypothesis on resolution is transported by
`inPlaceER_of_erLive`. -/
theorem Bridge.pool_lowerBound : PoolLowerBound := by
  intro n F Γ X k s a hF hres h he ha ha1
  have hfloor : PoolBound.ResLowerBound (Clausal.pats F) (2 ^ s) := by
    intro H j hH heH
    obtain ⟨j', hj', h2⟩ := inPlaceER_of_erLive (erLive_of_delER hH rfl)
    rw [cnfOf_pats hF] at h2
    exact (hres _ j' h2 (Systems.empty_mem_cnfOf heH)).trans hj'
  exact PoolBound.ERLive.log_names_lowerBound hfloor (erLive_of hF h) (empty_mem_pats he)
    (by rw [card_pats hF]; exact ha) ha1

/-- Soundness is `Systems.refutation_sound`; completeness is a resolution
refutation (`BoardCat.exists_sieve_refutation`) read as RUP lines. -/
theorem Bridge.soundAndComplete : SoundAndComplete := by
  intro n F hF
  have hcnf := cnfOf_pats hF
  refine ⟨fun R L hL v => ?_, fun hocc hu R => ?_⟩
  · have h := (refutes_iff R F L).mp hL
    rw [← hcnf] at h
    have hholes := Systems.refutation_sound R h
    have hv : v ∉ patternHoles (Clausal.pats F) := by
      rw [hholes]
      exact Finset.notMem_empty v
    rw [mem_patternHoles] at hv
    push Not at hv
    obtain ⟨P, hP, hcov⟩ := hv
    refine ⟨Clausal.clauseOf P, Clausal.mem_pats.mp hP, ?_⟩
    rintro ⟨l, hl, hvl⟩
    have := hcov _ (Clausal.mem_clauseOf.mp hl)
    simp only [Lit.neg] at this
    rw [hvl] at this
    revert this
    cases l.2 <;> simp
  · have hholes : patternHoles (Clausal.pats F) = ∅ :=
      Clausal.Parity.holes_pats_eq_empty (F := F) fun ⟨v, hv⟩ => by
        obtain ⟨C, hC, hns⟩ := hu v
        exact hns (hv C hC)
    obtain ⟨L, hL, href⟩ := BoardCat.exists_sieve_refutation hholes
    have hbc := (Systems.refutation_of_lineChecked .BC (by rw [hcnf]; exact hocc)
      (Systems.lineChecked_of_sieveChecked (Systems.ucls .BC) hL) href).1
    rw [hcnf] at hbc
    exact ⟨_, (refutes_iff R F _).mpr (Systems.refutation_mono (R := .BC) (R' := R)
      (by cases R <;> simp [Rule.rank]) hF hbc)⟩

/-- The hierarchy of the rules, from the library's `Systems.redundant_mono`. -/
theorem Bridge.ruleHierarchy : RuleHierarchy := by
  intro n Γ C hΓ hC
  have key : ∀ R R' : Rule, R.rank ≤ R'.rank → Redundant R Γ C →
      Redundant R' Γ C := fun R R' h hr =>
    Systems.redundant_mono h hΓ hC hr
  exact ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩

end Redundancy
