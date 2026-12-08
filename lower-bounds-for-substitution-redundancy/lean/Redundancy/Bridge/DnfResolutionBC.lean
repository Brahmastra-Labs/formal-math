import Statement
import Redundancy.Bridge.DnfResolution
import Redundancy.Bridge.Main
import Redundancy.InPlace.DnfResolutionBC

/-!
# Theorem 16(a): DBC⁻ and DRAT⁻ simulate DNF-resolution and `Res(k)`

* `dbc_simulates_dnf`: every DNF-resolution refutation (`DNFRefutes`; `Res(k)` is the case
  `w = k`) of a tautology-free CNF `F` on `n` variables, with `N` lines, at most `p` terms per
  line and at most `w` literals per term, gives a DBC⁻ refutation of `F` with at most
  `dnfCostDBC N w p |F| n` steps. There is no hypothesis on the number of variables: when fewer
  than `2⌈log₂ N⌉` variables occur, `F` is refuted by brute force (`bruteForce`), with at most
  `4^⌈log₂ N⌉` steps. Otherwise it is `Bridge.dratSimulatesDNFResolution` followed by
  `Bridge.dbcSimulatesDRAT`.
* `drat_simulates_dnf`: the same for DRAT⁻, with the bound `dnfCostDRAT`.
* `dbc_simulates_dnf_packaged`: the simulation and the polynomial bound in one statement.
* `dbc_simulates_dnf_sub`: the same for a refutation that uses a subformula.
* `dbc_simulates_resK`: DBC⁻ simulates `Res(k)`, by `resK_isDNF`.
* `Bridge.*`: the statements of `Statement.lean`.
-/

namespace Redundancy.DnfBC

open Finset SpareElimination

variable {n : ℕ}

/-! ### The composed theorem -/

/-- The small case: fewer than `2K` variables occur. -/
theorem small_case (R : Rule) {F : CNF n} {N w p K : ℕ} {L : ℕ → DNFLine n}
    {J : ℕ → DNFInference n} (hπ : DNFRefutes F (Occurs F) N w p L J)
    {S : Finset (Fin n)} (hS : ∀ x, Occurs F x → x ∈ S) (hK : S.card < 2 * K) :
    ∃ E, DRefutes R F E ∧ E.length ≤ 2 ^ (2 * K) := by
  obtain ⟨E, hE, hlen⟩ := bruteForce R (dnf_sound hπ) hS
  exact ⟨E, hE, hlen.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- **DRAT⁻ simulates DNF-resolution, with no side condition on the number of variables.** -/
theorem drat_simulates_dnf (n : ℕ) (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) (N w p : ℕ)
    (L : ℕ → DNFLine n) (J : ℕ → DNFInference n) (hπ : DNFRefutes F (Occurs F) N w p L J) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ dnfCostDRAT N w p F.card := by
  classical
  let S : Finset (Fin n) := univ.filter fun x => Occurs F x
  by_cases hK : 2 * Nat.clog 2 N ≤ S.card
  · obtain ⟨E, hE, hlen⟩ := Bridge.dratSimulatesDNFResolution n F hF (Nat.clog 2 N) N w p L J S
      (fun x hx => (mem_filter.mp hx).2) hK (Nat.le_pow_clog (by norm_num) N) hπ
    exact ⟨E, hE, hlen.trans (le_max_left _ _)⟩
  · obtain ⟨E, hE, hlen⟩ := small_case .RAT hπ (S := S)
      (fun x hx => mem_filter.mpr ⟨mem_univ x, hx⟩) (not_le.mp hK)
    exact ⟨E, hE, hlen.trans (le_max_right _ _)⟩

/-- **DBC⁻ simulates DNF-resolution.** A DNF-resolution refutation of a tautology-free CNF `F` on `n` variables with
`N` lines, at most `p` terms per line and at most `w` literals per term gives a DBC⁻ refutation
of `F` with at most `dnfCostDBC N w p |F| n` steps. -/
theorem dbc_simulates_dnf (n : ℕ) (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) (N w p : ℕ)
    (L : ℕ → DNFLine n) (J : ℕ → DNFInference n) (hπ : DNFRefutes F (Occurs F) N w p L J) :
    ∃ E, DRefutes .BC F E ∧ E.length ≤ dnfCostDBC N w p F.card n := by
  classical
  let S : Finset (Fin n) := univ.filter fun x => Occurs F x
  by_cases hK : 2 * Nat.clog 2 N ≤ S.card
  · obtain ⟨E, hE, hlen⟩ := Bridge.dratSimulatesDNFResolution n F hF (Nat.clog 2 N) N w p L J S
      (fun x hx => (mem_filter.mp hx).2) hK (Nat.le_pow_clog (by norm_num) N) hπ
    obtain ⟨E', hE', hlen'⟩ := Bridge.dbcSimulatesDRAT n F E hF hE
    refine ⟨E', hE', hlen'.trans ((Nat.mul_le_mul hlen ?_).trans (le_max_left _ _))⟩
    unfold bcCost
    gcongr
  · obtain ⟨E, hE, hlen⟩ := small_case .BC hπ (S := S)
      (fun x hx => mem_filter.mpr ⟨mem_univ x, hx⟩) (not_le.mp hK)
    exact ⟨E, hE, hlen.trans (le_max_right _ _)⟩

/-- **DBC⁻ simulates DNF-resolution, packaged**: there is a bound `B`, polynomial in `N + w + p + |F| + n`, such that
every DNF-resolution refutation of a tautology-free CNF `F` on `n` variables with `N` lines, at
most `p` terms per line and at most `w` literals per term gives a DBC⁻ refutation of `F` with at
most `B N w p |F| n` steps. -/
theorem dbc_simulates_dnf_packaged : ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    (∃ C k, ∀ N w p f n : ℕ, B N w p f n ≤ C * (N + w + p + f + n + 1) ^ k) ∧
    ∀ (n : ℕ) (F : CNF n), (∀ C ∈ F, ¬ Taut C) → ∀ (N w p : ℕ) (L : ℕ → DNFLine n)
      (J : ℕ → DNFInference n), DNFRefutes F (Occurs F) N w p L J →
        ∃ E, DRefutes .BC F E ∧ E.length ≤ B N w p F.card n :=
  ⟨dnfCostDBC, dnfCostDBC_poly, dbc_simulates_dnf⟩


/-! ### Refuting a subformula

The bound of `dbc_simulates_dnf` depends on `|F|`. If the DNF-resolution refutation uses only the clauses
of a subformula `F' ⊆ F`, the other clauses are deleted first (deletion is a rule of DBC⁻), and
the bound is `|F ∖ F'| + dnfCostDBC N w p |F'| n`. -/

theorem dRefutesFrom_mono (R : Rule) {F' F : CNF n} (h : ∀ x, Occurs F' x → Occurs F x) :
    ∀ (E : List (DStep n)) (Γ : CNF n), DRefutesFrom R F' Γ E → DRefutesFrom R F Γ E
  | [], _, hb => hb
  | .add _ :: E, _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, fun l hl => h _ (h2 l hl), h3, dRefutesFrom_mono R h E _ h4⟩
  | .del _ :: E, _, ⟨h1, h2⟩ => ⟨h1, dRefutesFrom_mono R h E _ h2⟩

theorem dRefutesFrom_dels (R : Rule) {F : CNF n} {E : List (DStep n)} :
    ∀ (D : List (Clause n)) (Γ : CNF n), D.Nodup → (∀ C ∈ D, C ∈ Γ) →
      DRefutesFrom R F (Γ \ D.toFinset) E → DRefutesFrom R F Γ (D.map .del ++ E)
  | [], Γ, _, _, h => by simpa using h
  | C :: D, Γ, hnd, hmem, h => by
    have hC : C ∉ D := (List.nodup_cons.mp hnd).1
    refine ⟨hmem C List.mem_cons_self, dRefutesFrom_dels R D (Γ.erase C)
      (List.nodup_cons.mp hnd).2 (fun C' hC' => mem_erase.mpr
        ⟨fun e => hC (e ▸ hC'), hmem C' (List.mem_cons_of_mem _ hC')⟩) ?_⟩
    have e : Γ.erase C \ D.toFinset = Γ \ (C :: D).toFinset := by
      ext X
      simp only [mem_sdiff, mem_erase, List.toFinset_cons, mem_insert, List.mem_toFinset]
      tauto
    rw [e]
    exact h

/-- A refutation of a subformula gives a refutation of the formula: delete the other clauses. -/
theorem refute_sub (R : Rule) {F' F : CNF n} (hsub : F' ⊆ F) {E' : List (DStep n)}
    (h : DRefutes R F' E') : ∃ E, DRefutes R F E ∧ E.length = (F \ F').card + E'.length := by
  have key : DRefutesFrom R F F ((F \ F').toList.map .del ++ E') := by
    refine dRefutesFrom_dels R (F \ F').toList F (nodup_toList _)
      (fun C hC => (mem_sdiff.mp (mem_toList.mp hC)).1) ?_
    rw [toList_toFinset, Finset.sdiff_sdiff_eq_self hsub]
    exact dRefutesFrom_mono R (fun x ⟨C, hC, b, hb⟩ => ⟨C, hsub hC, b, hb⟩) E' F' h
  exact ⟨_, key, by simp⟩

/-- **DBC⁻ simulates DNF-resolution, for a refutation that uses a subformula `F' ⊆ F`.** -/
theorem dbc_simulates_dnf_sub (n : ℕ) (F' F : CNF n) (hsub : F' ⊆ F) (hF : ∀ C ∈ F', ¬ Taut C)
    (N w p : ℕ) (L : ℕ → DNFLine n) (J : ℕ → DNFInference n)
    (hπ : DNFRefutes F' (Occurs F') N w p L J) :
    ∃ E, DRefutes .BC F E ∧ E.length ≤ (F \ F').card + dnfCostDBC N w p F'.card n := by
  obtain ⟨E', hE', hlen⟩ := dbc_simulates_dnf n F' hF N w p L J hπ
  obtain ⟨E, hE, e⟩ := refute_sub .BC hsub hE'
  exact ⟨E, hE, by omega⟩

/-- **DBC⁻ simulates `Res(k)`**, uniformly in `k`: a `Res(k)` refutation of a tautology-free `F`
with `N` lines and at most `p` terms per line gives a DBC⁻ refutation of `F` with at most
`dnfCostDBC N k p |F| n` steps (a polynomial in `N + k + p + |F| + n` by `dnfCostDBC_poly`). -/
theorem dbc_simulates_resK (n : ℕ) (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) (N k p : ℕ)
    (L : ℕ → DNFLine n) (J : ℕ → ResKInference n) (h : ResKRefutes F (Occurs F) N k p L J) :
    ∃ E, DRefutes .BC F E ∧ E.length ≤ dnfCostDBC N k p F.card n :=
  dbc_simulates_dnf n F hF N k p L _ (resK_isDNF h)

end Redundancy.DnfBC

namespace Redundancy

/-! ### The statements of `Statement.lean` -/

theorem Bridge.dratSimulatesDNFResolution_everyFormula : DRATSimulatesDNFResolutionEveryFormula :=
  DnfBC.drat_simulates_dnf

theorem Bridge.dnfCostDRAT_poly : DNFCostDRATPoly := DnfBC.dnfCostDRAT_poly

theorem Bridge.dbcSimulatesDNFResolution : DBCSimulatesDNFResolution := DnfBC.dbc_simulates_dnf

theorem Bridge.dnfCostDBC_poly : DNFCostDBCPoly := DnfBC.dnfCostDBC_poly

theorem Bridge.bruteForceRefutation : BruteForceRefutation :=
  fun R _ _ hu _ hS => DnfBC.bruteForce R hu hS

theorem Bridge.resKIsDNFResolution : ResKIsDNFResolution :=
  fun _ _ _ _ _ _ _ _ h => DnfBC.resK_isDNF h

theorem Bridge.dbcSimulatesResK : DBCSimulatesResK := DnfBC.dbc_simulates_resK

end Redundancy
