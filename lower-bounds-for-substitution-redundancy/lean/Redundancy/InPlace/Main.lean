import Redundancy.Bridge.Corollaries
import Redundancy.Systems.DeletionLowerBound
import Redundancy.InPlace.BlockedClauses
import Redundancy.InPlace.BlockedReplay
import Redundancy.InPlace.SpareElimination
import Redundancy.InPlace.Renaming
import Redundancy.Clausal.RandomXor

/-!
# DRAT⁻ and in-place extended resolution

The systems of Buss and Thapen and in-place extended resolution simulate each other polynomially
(`inPlace_simulates_rat_step` and its consequences), and every unsatisfiable 3-XOR system has
polynomial DBC⁻ refutations (`xor3_dbc_polynomial`). Serves Theorems 6 and 7.
-/

namespace Redundancy.SpareElimination

open Clausal Systems Finset

variable {n : ℕ}

theorem inference_bc_rat {Γ : CNF n} {C : Clause n} (h : Step .BC Γ C) :
    Step .RAT Γ C := by
  rcases h with h | ⟨p, hp, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, fun D hD hpD => Or.inl (hb D hD hpD)⟩

/-! ### W-B: in-place ER on the formula's own variables -/

/-! ### W-A: two spare names are eliminated -/

/-- The length after eliminating one name from `k` steps on a formula of `f` clauses. -/
def elimBound (f k : ℕ) : ℕ := k * elimCost (f + k)

theorem elimBound_mono {f f' k k' : ℕ} (hf : f ≤ f') (hk : k ≤ k') :
    elimBound f k ≤ elimBound f' k' :=
  Nat.mul_le_mul hk (elimCost_mono (by omega))

theorem elimCost_pos (M : ℕ) : 0 < elimCost M := by
  unfold elimCost dpCard
  exact Nat.mul_pos (by omega) (by omega)

/-- Eliminate `p` from a DRAT refutation of `F`, unless `p` occurs in `F`. -/
theorem elim_or_skip (p : Fin n) {F : CNF n} (hF : TautFree F) {W : Fin n → Prop}
    (hW : VarsIn W F) {E : List (DStep n)} {Γ' : CNF n} (h : Run (Step .RAT) W F E Γ')
    (he : (∅ : Clause n) ∈ Γ') :
    ∃ E' Γ'', Run (Step .RAT) (fun x => W x ∧ (x ≠ p ∨ Occurs F p)) F E' Γ'' ∧
      (∅ : Clause n) ∈ Γ'' ∧ E'.length ≤ elimBound F.card E.length := by
  by_cases hp : Occurs F p
  · exact ⟨E, Γ', run_mono (fun _ _ _ h => h) (fun x hx => ⟨hx, Or.inr hp⟩) h, he,
      Nat.le_mul_of_pos_right _ (elimCost_pos _)⟩
  · obtain ⟨E', hE', hl⟩ := eliminate_spare_run p hF hW h
    rw [DP_eq_self (fun C hC l hl e => hp ⟨C, hC, l.2, by rw [← e]; exact hl⟩)] at hE'
    exact ⟨E', DP p Γ', run_mono (fun _ _ _ h => h) (fun x hx => ⟨hx.1, Or.inl hx.2⟩) hE',
      empty_mem_DP he, hl⟩

/-- **DRAT⁻ simulates in-place ER with two spare names.** `F` is a CNF on the cube `Fin n`;
the pool `X` consists of variables occurring in `F` and of at most two other variables `s`, `t`
of the cube. An in-place ER refutation with `k` steps gives a DRAT⁻ refutation of `F`, using
only the variables occurring in `F`, with at most `elimBound |F| (elimBound |F| k)` steps. -/
theorem dratMinus_of_inPlaceER_two {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ}
    (hF : ∀ D ∈ F, ¬ Taut D) (s t : Fin n) (hX : ∀ x ∈ X, Occurs F x ∨ x = s ∨ x = t)
    (h : InPlaceER X F Γ k) (he : (∅ : Clause n) ∈ Γ) :
    ∃ E, DRefutation .RAT F E ∧ E.length ≤ elimBound F.card (elimBound F.card k) := by
  classical
  set V : Finset (Fin n) := univ.filter (fun x => Occurs F x ∨ x = s ∨ x = t) with hVdef
  have hV : ∀ x, x ∈ V ↔ (Occurs F x ∨ x = s ∨ x = t) := fun x => by simp [hVdef]
  have hW : VarsIn (fun x => x ∈ V) F := fun C hC l hl => (hV _).mpr (Or.inl ⟨C, hC, l.2, hl⟩)
  obtain ⟨E, hE, hl⟩ := run_of_inPlaceER (V := V) (fun x hx => (hV x).mpr (hX x hx)) h
  rw [rho_self hW] at hE
  have hE0 : Run (Step .RAT) (fun x => x ∈ V) F E (rho V Γ) :=
    run_mono (fun _ _ _ h => inference_bc_rat h) (fun _ h => h) hE
  obtain ⟨E₁, Γ₁, hE₁, he₁, hl₁⟩ := elim_or_skip s hF hW hE0 (empty_mem_rho he)
  have hW₁ : VarsIn (fun x => x ∈ V ∧ (x ≠ s ∨ Occurs F s)) F := by
    intro C hC l hl
    refine ⟨hW C hC l hl, ?_⟩
    by_cases e : l.1 = s
    · exact Or.inr (e ▸ ⟨C, hC, l.2, hl⟩)
    · exact Or.inl e
  obtain ⟨E₂, Γ₂, hE₂, he₂, hl₂⟩ := elim_or_skip t hF hW₁ hE₁ he₁
  refine ⟨E₂, (dRefutationOf_iff E₂ F).mpr ⟨Γ₂, run_mono (fun _ _ _ h => h) ?_ hE₂, he₂⟩,
    hl₂.trans (elimBound_mono le_rfl (hl₁.trans (elimBound_mono le_rfl hl)))⟩
  rintro x ⟨⟨hx, h1⟩, h2⟩
  rcases (hV x).mp hx with h' | rfl | rfl
  · exact h'
  · exact h1.resolve_left fun h => h rfl
  · exact h2.resolve_left fun h => h rfl

/-- **The same with `F` read over a larger cube** (`embed`): an in-place ER refutation
of `embed h F` whose pool consists of variables of `F` and two further names gives a DRAT⁻
refutation of `F` itself, over `Fin n`. -/
theorem dratMinus_of_inPlaceER_embed {N : ℕ} (h : n ≤ N) {F : CNF n}
    (hF : ∀ D ∈ F, ¬ Taut D) (s t : Fin N) {X : Finset (Fin N)}
    (hX : ∀ x ∈ X, Occurs (embed h F) x ∨ x = s ∨ x = t) {Γ : CNF N} {k : ℕ}
    (hr : InPlaceER X (embed h F) Γ k) (he : (∅ : Clause N) ∈ Γ) :
    ∃ E, DRefutation .RAT F E ∧ E.length ≤ elimBound F.card (elimBound F.card k) := by
  have hf : Function.Injective (Fin.castLE h) := Fin.castLE_injective h
  have hF' : ∀ D ∈ embed h F, ¬ Taut D := by
    intro D hD
    rw [embed_eq_mapF] at hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    exact fun ht => hF C hC ((taut_map hf).mp ht)
  obtain ⟨E', hE', hl'⟩ := dratMinus_of_inPlaceER_two hF' s t hX hr he
  rw [embed_eq_mapF] at hE'
  obtain ⟨E, hE, hl⟩ := dRefutation_unmap hf hE'
  have hc : (embed h F).card ≤ F.card := card_image_le
  exact ⟨E, hE, by
    rw [hl]
    exact hl'.trans (elimBound_mono hc (elimBound_mono hc le_rfl))⟩

/-- **DRAT⁻ simulates in-place ER on `n + 2` names** (pool: all of them), for a formula on `n`
variables all of which occur. This is the converse of `Redundancy.DRATInInPlaceER`. -/
theorem dratMinus_of_inPlaceER_succ2 {F : CNF n} (hF : ∀ D ∈ F, ¬ Taut D)
    (hocc : ∀ x, Occurs F x) {Γ : CNF (n + 2)} {k : ℕ}
    (hr : InPlaceER univ (embed (Nat.le_add_right n 2) F) Γ k) (he : (∅ : Clause (n + 2)) ∈ Γ) :
    ∃ E, DRefutation .RAT F E ∧ E.length ≤ elimBound F.card (elimBound F.card k) := by
  refine dratMinus_of_inPlaceER_embed (Nat.le_add_right n 2) hF ⟨n, by omega⟩ ⟨n + 1, by omega⟩
    (fun x _ => ?_) hr he
  by_cases hx : x.val < n
  · left
    have e : x = Fin.castLE (Nat.le_add_right n 2) ⟨x.val, hx⟩ := Fin.ext rfl
    rw [e, embed_eq_mapF]
    exact (occurs_mapF (Fin.castLE_injective _)).mpr (hocc _)
  · right
    have := x.isLt
    by_cases hx' : x.val = n
    · exact Or.inl (Fin.ext hx')
    · exact Or.inr (Fin.ext (by simp only; omega))

/-! ### W-B: 3-XOR without "every variable occurs" -/

section Xor

open Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting

variable {m : ℕ}

/-- **Every unsatisfiable 3-XOR system has a polynomial refutation in DRAT⁻, DSPR⁻, DPR⁻, DSR⁻**
(`1 ≤ R.rank`), of at most `|F| + 2²³ (m + 1)²` steps. `X` is any system of `m` equations on a
cube of `n` variables; the refutation uses only the variables occurring in `X.cnf`, by the
definition of `DRefutation`. -/
theorem xor3_dMinus_poly (X : Xor3 n m) (hu : ∀ v : Fin n → Bool, ∃ u, ¬ X.Holds v u)
    {R : Rule} (hR : 1 ≤ R.rank) :
    (∀ D ∈ X.cnf, ¬ Taut D) ∧
    ∃ E : List (DStep n), DRefutation R X.cnf E ∧
      E.length ≤ X.cnf.card + 2 ^ 23 * (m + 1) ^ 2 := by
  obtain ⟨n', f, X', hf, hcnf, hocc, hu'⟩ := xor_reindex X
  let T : ParityBoard n' (Fin m) :=
    ⟨X'.i, X'.j, X'.k, X'.hij, X'.hik, X'.hjk, fun u => !X'.rhs u⟩
  have hx : xorOf T = X' := by
    cases X'
    simp [T, xorOf]
  have hT : cnfOf (board T) = X'.cnf := by rw [cnfOf_board, hx]
  have hu'' : ∀ v : Fin n' → Bool, ∃ u, ¬ (xorOf T).Holds v u := by
    rw [hx]
    exact hu' hu
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hu''
  have hread : ∀ x, ∃ u, x ∈ vars T u := by
    intro x
    obtain ⟨C, hC, c, hc⟩ := hocc x
    obtain ⟨t, -, rfl⟩ := mem_image.mp hC
    refine ⟨t.1, ?_⟩
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hc
    simp only [vars, T, mem_insert, mem_singleton]
    tauto
  obtain ⟨E, hE, hlen⟩ := bussThapen_xor3_dratMinus_poly (R := .RAT) T hread
    (DSRLowerBound.patternHoles_board_eq_empty hD) le_rfl
  have hcard : (board T).card = X.cnf.card := by
    rw [← hcnf, mapF, card_image_of_injective _ (mapC_injective hf), ← hT, cnfOf,
      card_image_of_injective _ clauseOf_injective]
  have htf : ∀ D ∈ X.cnf, ¬ Taut D := by
    intro D hD
    rw [← hcnf] at hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    rw [← hT] at hC
    exact fun ht => not_tautology_cnfOf _ C hC ((taut_map hf).mp ht)
  rw [hT] at hE
  have hE' := dRefutation_map hf hE
  rw [hcnf] at hE'
  refine ⟨htf, E.map (mapS f), dRefutation_mono (R := .RAT) hR htf hE', ?_⟩
  rw [List.length_map, ← hcard]
  exact hlen

/-! ### W-C: DBC⁻ -/

/-- **Every unsatisfiable 3-XOR system has a polynomial DBC⁻ refutation**: with
`B = |F| + 2²³ (m + 1)²`, at most `B · bcCost n (|F| + B)` steps. -/
theorem xor3_dbc_polynomial (X : Xor3 n m) (hu : ∀ v : Fin n → Bool, ∃ u, ¬ X.Holds v u) :
    ∃ E : List (DStep n), DRefutation .BC X.cnf E ∧
      E.length ≤ (X.cnf.card + 2 ^ 23 * (m + 1) ^ 2) *
        bcCost n (X.cnf.card + (X.cnf.card + 2 ^ 23 * (m + 1) ^ 2)) := by
  obtain ⟨htf, E, hE, hl⟩ := xor3_dMinus_poly X hu (R := .RAT) le_rfl
  obtain ⟨E', hE', hl'⟩ := dbc_simulates_drat htf hE
  exact ⟨E', hE', hl'.trans (Nat.mul_le_mul hl (bcCost_mono (Nat.add_le_add_left hl _)))⟩

end Xor

end Redundancy.SpareElimination
