import Redundancy.InPlace.DnfResolution

/-!
# Brute force, the polynomial bounds, and `Res(k)` inside DNF-resolution

The parts of Theorem 16(a) that do not use the simulations.

* `bruteForce`: an unsatisfiable `F` in which at most `m` variables occur has a refutation of at
  most `2^(m+1)` steps (RUP lines only, no deletion) in each of the systems DBC⁻, …, DSR⁻.
* `dnfCostDRAT_poly`, `dnfCostDBC_poly`: the bounds `dnfCostDRAT` and `dnfCostDBC` of
  `PaperDefinitions.lean` are at most `C · (N + w + p + f + n + 1)^k` for absolute `C`, `k`.
* `resK_isDNF`: a `Res(k)` refutation (`ResKRefutes`, the rules written out with their side
  formulas) is a `DNFRefutes` refutation with the same lines.
-/

namespace Redundancy.DnfBC

open Finset SpareElimination

variable {n : ℕ}


/-! ### Runs of RUP lines are refutations in every system -/

theorem dRefutesFrom_of_run (R : Rule) {F : CNF n} : ∀ (E : List (DStep n)) (Γ Γ' : CNF n),
    Run (fun Γ C => RUP Γ C) (Occurs F) Γ E Γ' → (∅ : Clause n) ∈ Γ' → DRefutesFrom R F Γ E
  | [], Γ, Γ', h, hb => by
    have e : Γ = Γ' := h
    subst e
    exact hb
  | .add C :: E, Γ, Γ', h, hb =>
    ⟨h.1, h.2.1, Or.inl h.2.2.1, dRefutesFrom_of_run R E _ _ h.2.2.2 hb⟩
  | .del C :: E, Γ, Γ', h, hb => ⟨h.1, dRefutesFrom_of_run R E _ _ h.2 hb⟩

/-! ### Brute force -/

/-- The variables of a clause. -/
def cvars (C : Clause n) : Finset (Fin n) := C.image Prod.fst

theorem rup_split {Γ : CNF n} {C : Clause n} {x : Fin n}
    (h1 : insert ((x, true) : Lit n) C ∈ Γ) (h0 : insert ((x, false) : Lit n) C ∈ Γ) :
    RUP Γ C := by
  refine rup_iff.mpr fun b hb => ?_
  by_contra hc
  push Not at hc
  have a1 : ((x, true) : Lit n) ∈ b := hb.unit h1 fun l' h1 h2 => by
    rcases mem_insert.mp h1 with e | h
    · exact absurd e h2
    · exact hc l' h
  have a0 : ((x, false) : Lit n) ∈ b := hb.unit h0 fun l' h1 h2 => by
    rcases mem_insert.mp h1 with e | h
    · exact absurd e h2
    · exact hc l' h
  exact hb.1 _ a1 a0

/-- A non-tautological clause that mentions every occurring variable of an unsatisfiable `F`
contains a clause of `F`. -/
theorem subsumed_of_full {F : CNF n} (hu : Unsat F) {C : Clause n} (hC : ¬ Taut C)
    (hfull : ∀ x, Occurs F x → x ∈ cvars C) : ∃ D ∈ F, D ⊆ C := by
  classical
  obtain ⟨D, hD, hns⟩ := hu fun x => decide ((x, true) ∉ C)
  refine ⟨D, hD, fun l hl => ?_⟩
  have hx : l.1 ∈ cvars C := hfull l.1 ⟨D, hD, l.2, hl⟩
  obtain ⟨l', hl', e⟩ := mem_image.mp hx
  have hne : ¬ (decide ((l.1, true) ∉ C) = l.2) := fun h => hns ⟨l, hl, h⟩
  obtain ⟨x, b⟩ := l
  obtain ⟨x', b'⟩ := l'
  simp only at e
  subst e
  cases b <;> cases b'
  · exact hl'
  · exfalso
    apply hne
    simp only [decide_eq_false_iff_not, not_not]
    exact hl'
  · exfalso
    apply hne
    simp only [decide_eq_true_eq]
    intro ht
    exact hC ⟨x', ht, hl'⟩
  · exact hl'

/-- **Brute force.** For an unsatisfiable `F`, a clause `C` on occurring variables such that every
occurring variable is in `C` or in `Rem` is derived from any `Γ ⊇ F` by at most
`2^(|Rem|+1) − 1` RUP lines. -/
theorem brute_aux {F : CNF n} (hu : Unsat F) : ∀ (Rem : Finset (Fin n)) (C : Clause n)
    (Γ : CNF n), ¬ Taut C → (∀ l ∈ C, Occurs F l.1) →
    (∀ x, Occurs F x → x ∈ Rem ∨ x ∈ cvars C) → F ⊆ Γ →
    ∃ E Γ', Run (fun Γ C => RUP Γ C) (Occurs F) Γ E Γ' ∧ Γ ⊆ Γ' ∧ C ∈ Γ' ∧
      E.length + 1 ≤ 2 ^ (Rem.card + 1) := by
  classical
  intro Rem
  induction Rem using Finset.induction_on with
  | empty =>
    intro C Γ hC hV hfull hΓ
    obtain ⟨D, hD, hsub⟩ := subsumed_of_full hu hC fun x hx => by
      rcases hfull x hx with h | h
      · exact absurd h (notMem_empty x)
      · exact h
    exact ⟨[.add C], insert C Γ, ⟨hC, hV, rup_of_subset (hΓ hD) hsub, rfl⟩,
      subset_insert _ _, mem_insert_self _ _, by simp⟩
  | insert x Rem hx ih =>
    intro C Γ hC hV hfull hΓ
    have hcard : (insert x Rem).card = Rem.card + 1 := card_insert_of_notMem hx
    by_cases hskip : x ∈ cvars C ∨ ¬ Occurs F x
    · obtain ⟨E, Γ', hrun, hsub, hmem, hlen⟩ := ih C Γ hC hV (fun y hy => by
        rcases hfull y hy with h | h
        · rcases mem_insert.mp h with e | h
          · subst e
            rcases hskip with h | h
            · exact Or.inr h
            · exact absurd hy h
          · exact Or.inl h
        · exact Or.inr h) hΓ
      refine ⟨E, Γ', hrun, hsub, hmem, ?_⟩
      rw [hcard, pow_succ]
      omega
    · push Not at hskip
      obtain ⟨hxC, hxo⟩ := hskip
      have hnot : ∀ b, ((x, b) : Lit n) ∉ C := fun b h =>
        hxC (mem_image.mpr ⟨(x, b), h, rfl⟩)
      have key : ∀ (b : Bool) (Δ : CNF n), F ⊆ Δ →
          ∃ E Γ', Run (fun Γ C => RUP Γ C) (Occurs F) Δ E Γ' ∧ Δ ⊆ Γ' ∧
            insert ((x, b) : Lit n) C ∈ Γ' ∧ E.length + 1 ≤ 2 ^ (Rem.card + 1) := by
        intro b Δ hΔ
        refine ih (insert (x, b) C) Δ ?_ ?_ ?_ hΔ
        · exact not_taut_insert hC (hnot _)
        · intro l hl
          rcases mem_insert.mp hl with e | h
          · rw [e]
            exact hxo
          · exact hV l h
        · intro y hy
          rcases hfull y hy with h | h
          · rcases mem_insert.mp h with e | h
            · subst e
              exact Or.inr (mem_image.mpr ⟨(y, b), mem_insert_self _ _, rfl⟩)
            · exact Or.inl h
          · obtain ⟨l, hl, e⟩ := mem_image.mp h
            exact Or.inr (mem_image.mpr ⟨l, mem_insert_of_mem hl, e⟩)
      obtain ⟨E₁, Γ₁, r₁, s₁, m₁, l₁⟩ := key true Γ hΓ
      obtain ⟨E₀, Γ₂, r₀, s₀, m₀, l₀⟩ := key false Γ₁ (hΓ.trans s₁)
      refine ⟨E₁ ++ (E₀ ++ [.add C]), insert C Γ₂, ?_, ?_, mem_insert_self _ _, ?_⟩
      · refine run_append r₁ (run_append r₀ ?_)
        exact ⟨hC, hV, rup_split (s₀ m₁) m₀, rfl⟩
      · exact (s₁.trans s₀).trans (subset_insert _ _)
      · rw [hcard, pow_succ]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega

/-- **Brute force**: an unsatisfiable `F` in which at most `m` variables occur has a refutation of
at most `2^(m+1)` steps (RUP lines only, no deletion) in each of the systems DBC⁻, …, DSR⁻. -/
theorem bruteForce (R : Rule) {F : CNF n} (hu : Unsat F) {S : Finset (Fin n)}
    (hS : ∀ x, Occurs F x → x ∈ S) : ∃ E, DRefutes R F E ∧ E.length ≤ 2 ^ (S.card + 1) := by
  obtain ⟨E, Γ', hrun, -, hmem, hlen⟩ := brute_aux hu S ∅ F
    (fun ⟨x, h, _⟩ => absurd h (notMem_empty _)) (fun l hl => absurd hl (notMem_empty l))
    (fun x hx => Or.inl (hS x hx)) subset_rfl
  exact ⟨E, dRefutesFrom_of_run R E F Γ' hrun hmem, by omega⟩

/-! ### The bound is a polynomial -/

section Poly

variable {T : ℕ}

theorem badd (hT : 2 ≤ T) {a b i j : ℕ} (ha : a ≤ T ^ i) (hb : b ≤ T ^ j) :
    a + b ≤ T ^ (max i j + 1) := by
  have h1 : T ^ i ≤ T ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : T ^ j ≤ T ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * T ^ max i j ≤ T ^ (max i j + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hT
  omega

theorem bmul {a b i j : ℕ} (ha : a ≤ T ^ i) (hb : b ≤ T ^ j) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem bmax (hT : 2 ≤ T) {a b i j : ℕ} (ha : a ≤ T ^ i) (hb : b ≤ T ^ j) :
    max a b ≤ T ^ (max i j + 1) :=
  (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (badd hT ha hb)

theorem bnum (hT : 2 ≤ T) (c : ℕ) : c ≤ T ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hT c)

/-! In the proofs below, the block `repeat (first | assumption | apply badd hT | apply bmul |
apply bmax hT | exact bnum hT _)` bounds a polynomial expression in atoms that are bounded by
powers of `T`. -/

theorem walk_pow : ∃ e, ∀ T, 2 ≤ T → ∀ K g p f, K ≤ T ^ 1 → 2 ^ K ≤ T ^ 1 → g ≤ T ^ 1 →
    p ≤ T ^ 1 → f ≤ T ^ 1 → dnfWalkCost K g p f ≤ T ^ e := by
  apply Exists.intro
  intro T hT K g p f hK hA hg hp hf
  have hA1 : 2 ^ (K + 1) ≤ T ^ (1 + 1) := by
    rw [pow_succ]
    exact bmul hA (by simpa using hT)
  unfold dnfWalkCost
  repeat (first
    | assumption
    | apply badd hT
    | apply bmul
    | apply bmax hT
    | exact bnum hT _)

theorem cover_pow : ∃ e, ∀ T, 2 ≤ T → ∀ K g p f, K ≤ T ^ 1 → 2 ^ K ≤ T ^ 1 → g ≤ T ^ 1 →
    p ≤ T ^ 1 → f ≤ T ^ 1 → dnfCoverCost K g p f ≤ T ^ e := by
  obtain ⟨e₁, h₁⟩ := walk_pow
  apply Exists.intro
  intro T hT K g p f hK hA hg hp hf
  have hW := h₁ T hT K g p f hK hA hg hp hf
  have hA2 : 2 ^ (2 * K) ≤ T ^ (1 + 1) := by
    rw [two_mul, pow_add]
    exact bmul hA hA
  have hA3 : 2 ^ (2 * K + 1) ≤ T ^ (1 + 1 + 1) := by
    rw [pow_succ]
    exact bmul hA2 (by simpa using hT)
  unfold dnfCoverCost
  generalize dnfWalkCost K g p f = W at hW ⊢
  repeat (first
    | assumption
    | apply badd hT
    | apply bmul
    | apply bmax hT
    | exact bnum hT _)

theorem dnfCost_pow : ∃ e, ∀ T, 2 ≤ T → ∀ K w p f, K ≤ T ^ 1 → 2 ^ K ≤ T ^ 1 → w + 1 ≤ T ^ 1 →
    max p 1 ≤ T ^ 1 → f ≤ T ^ 1 → dnfCost K w p f ≤ T ^ e := by
  obtain ⟨e₁, h₁⟩ := cover_pow
  apply Exists.intro
  intro T hT K w p f hK hA hg hp hf
  have hW := h₁ T hT K (w + 1) (max p 1) f hK hA hg hp hf
  unfold dnfCost
  generalize dnfCoverCost K (w + 1) (max p 1) f = c at hW ⊢
  repeat (first
    | assumption
    | apply badd hT
    | apply bmul
    | apply bmax hT
    | exact bnum hT _)

theorem clog_bounds (N : ℕ) : Nat.clog 2 N ≤ 2 ^ Nat.clog 2 N ∧ 2 ^ Nat.clog 2 N ≤ 2 * N + 1 := by
  refine ⟨Nat.lt_two_pow_self.le, ?_⟩
  rcases Nat.lt_or_ge 1 N with h | h
  · have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) h
    have e : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ]
      ring
    omega
  · have e : Nat.clog 2 N = 0 := Nat.clog_of_right_le_one h 2
    rw [e]
    omega

/-- With `T = 2(N + w + p + f + n + 1)` every atom is at most `T`. -/
theorem atoms (N w p f n : ℕ) :
    2 ≤ 2 * (N + w + p + f + n + 1) ∧
    Nat.clog 2 N ≤ (2 * (N + w + p + f + n + 1)) ^ 1 ∧
    2 ^ Nat.clog 2 N ≤ (2 * (N + w + p + f + n + 1)) ^ 1 ∧
    w + 1 ≤ (2 * (N + w + p + f + n + 1)) ^ 1 ∧
    max p 1 ≤ (2 * (N + w + p + f + n + 1)) ^ 1 ∧
    f ≤ (2 * (N + w + p + f + n + 1)) ^ 1 ∧
    n ≤ (2 * (N + w + p + f + n + 1)) ^ 1 := by
  obtain ⟨h1, h2⟩ := clog_bounds N
  have : max p 1 ≤ p + 1 := max_le (Nat.le_succ p) (Nat.le_add_left 1 p)
  simp only [pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The DRAT⁻ bound is a polynomial** in `N + w + p + f`. -/
theorem dnfCostDRAT_poly : ∃ C k, ∀ N w p f : ℕ, dnfCostDRAT N w p f ≤ C * (N + w + p + f + 1) ^ k := by
  obtain ⟨e₁, h₁⟩ := dnfCost_pow
  suffices h : ∃ e, ∀ N w p f : ℕ, dnfCostDRAT N w p f ≤ (2 * (N + w + p + f + 1)) ^ e by
    obtain ⟨e, he⟩ := h
    exact ⟨2 ^ e, e, fun N w p f => by rw [← mul_pow]; exact he N w p f⟩
  apply Exists.intro
  intro N w p f
  obtain ⟨hT, hK, hA, hg, hp, hf, -⟩ := atoms N w p f 0
  have hD := h₁ _ hT _ w p f hK hA hg hp hf
  have hA2 : 2 ^ (2 * Nat.clog 2 N) ≤ (2 * (N + w + p + f + 0 + 1)) ^ (1 + 1) := by
    rw [two_mul, pow_add]
    exact bmul hA hA
  unfold dnfCostDRAT
  generalize dnfCost (Nat.clog 2 N) w p f = d at hD ⊢
  generalize Nat.clog 2 N = K at *
  simp only [Nat.add_zero] at *
  generalize 2 * (N + w + p + f + 1) = T at *
  repeat (first
    | assumption
    | apply badd hT
    | apply bmul
    | apply bmax hT
    | exact bnum hT _)

/-- **The DBC⁻ bound is a polynomial** in `N + w + p + f + n`. -/
theorem dnfCostDBC_poly :
    ∃ C k, ∀ N w p f n : ℕ, dnfCostDBC N w p f n ≤ C * (N + w + p + f + n + 1) ^ k := by
  obtain ⟨e₁, h₁⟩ := dnfCost_pow
  suffices h : ∃ e, ∀ N w p f n : ℕ, dnfCostDBC N w p f n ≤ (2 * (N + w + p + f + n + 1)) ^ e by
    obtain ⟨e, he⟩ := h
    exact ⟨2 ^ e, e, fun N w p f n => by rw [← mul_pow]; exact he N w p f n⟩
  apply Exists.intro
  intro N w p f n
  obtain ⟨hT, hK, hA, hg, hp, hf, hn⟩ := atoms N w p f n
  have hD := h₁ _ hT _ w p f hK hA hg hp hf
  have hA2 : 2 ^ (2 * Nat.clog 2 N) ≤ (2 * (N + w + p + f + n + 1)) ^ (1 + 1) := by
    rw [two_mul, pow_add]
    exact bmul hA hA
  unfold dnfCostDBC bcCost
  generalize dnfCost (Nat.clog 2 N) w p f = d at hD ⊢
  generalize Nat.clog 2 N = K at *
  generalize 2 * (N + w + p + f + n + 1) = T at *
  repeat (first
    | assumption
    | apply badd hT
    | apply bmul
    | apply bmax hT
    | exact bnum hT _)

end Poly

/-! ### Krajíček's `Res(k)`, with its rules written literally

A check of `DNFRefutes`: the system `ResKRefutes` has exactly the rules of `Res(k)` as they are
printed in the literature (lines are disjunctions of conjunctions of at most `k` literals;
axioms; weakening; ∧-elimination; ∧-introduction; cut), each in the literal form
"from `A ∨ …` and `B ∨ …` infer `…`" with explicit side formulas `A`, `B`. Every refutation in it
**is** a `DNFRefutes` refutation with the same lines (`resK_isDNF`): no overhead at all.
The definitions (`ResKInference`, `ResKOk`, `ResKRefutes`, `ResKInference.toDNF`) are in
`PaperDefinitions.lean`. -/

/-- **`Res(k)` is literally included in DNF-resolution**: the same lines, justified by the
corresponding rules, form a `DNFRefutes` refutation with `w = k`. -/
theorem resK_isDNF {F : CNF n} {V : Fin n → Prop} {N k p : ℕ} {L : ℕ → DNFLine n}
    {J : ℕ → ResKInference n} (h : ResKRefutes F V N k p L J) :
    DNFRefutes F V N k p L fun m => (J m).toDNF := by
  refine ⟨h.pos, h.last, fun m hm => ?_, h.cons, h.vars, h.width, h.terms⟩
  have hok := h.ok m hm
  cases hJ : J m with
  | ax C =>
    rw [hJ] at hok
    exact hok
  | em l =>
    rw [hJ] at hok
    exact hok
  | weak i B =>
    rw [hJ] at hok
    obtain ⟨hi, e⟩ := hok
    exact ⟨hi, fun T hT => ⟨T, by rw [e]; exact mem_union_left _ hT, subset_rfl⟩⟩
  | andE i A T T' =>
    rw [hJ] at hok
    obtain ⟨hi, hsub, e1, e2⟩ := hok
    refine ⟨hi, fun T₀ hT₀ => ?_⟩
    rw [e1] at hT₀
    rcases mem_insert.mp hT₀ with e | hA
    · exact ⟨T', by rw [e2]; exact mem_insert_self _ _, by rw [e]; exact hsub⟩
    · exact ⟨T₀, by rw [e2]; exact mem_insert_of_mem hA, subset_rfl⟩
  | andI i j A B T₁ T₂ =>
    rw [hJ] at hok
    obtain ⟨hi, hj, e1, e2, e3⟩ := hok
    refine ⟨hi, hj, by rw [e3]; exact mem_insert_self _ _, ?_, ?_⟩
    · rw [e1, e3]
      exact insert_subset_insert _ ((subset_union_left).trans (subset_insert _ _))
    · rw [e2, e3]
      exact insert_subset_insert _ ((subset_union_right).trans (subset_insert _ _))
  | cut i j A B T =>
    rw [hJ] at hok
    obtain ⟨hi, hj, e1, e2, e3⟩ := hok
    have hT : T ∈ L i := by rw [e1]; exact mem_insert_self _ _
    refine ⟨hi, hj, h.cons i (hi.trans hm) T hT, h.vars i (hi.trans hm) T hT,
      h.width i (hi.trans hm) T hT, ?_, ?_⟩
    · rw [e1, e3]
      exact insert_subset_insert _ subset_union_left
    · rw [e2, e3]
      exact union_subset_union_left subset_union_right

/-- Resolution (with weakening) is `Res(1)`: the resolution rule is the cut on a one-literal
term. A sanity check that the system is at least resolution. -/
theorem resolution_step_isCut {F : CNF n} {L : ℕ → DNFLine n} {m i j : ℕ} {A B : DNFLine n}
    {l : Lit n} (hi : i < m) (hj : j < m) (e1 : L i = insert {l} A)
    (e2 : L j = insert {l.neg} B) (e3 : L m = A ∪ B) :
    ResKOk F L m (.cut i j A B {l}) := by
  refine ⟨hi, hj, e1, ?_, e3⟩
  rw [e2, image_singleton, union_comm]
  rfl

end Redundancy.DnfBC
