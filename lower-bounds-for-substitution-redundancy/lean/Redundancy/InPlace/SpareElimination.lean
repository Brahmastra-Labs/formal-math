import Redundancy.InPlace.UnitPropagation

/-!
# Eliminating a spare variable

The Davis–Putnam family `DP p Γ` and the simulation of a run of DRAT with arbitrary deletion by a
run on `DP p` (`eliminate_spare_run`, `rup_DP`). Serves Lemma 15 and Theorem 7(b).
-/

namespace Redundancy.SpareElimination

open Clausal Systems

variable {n : ℕ}

/-- The resolvent of `A ∋ q` and `B ∋ q̄`. -/
def res (q : Lit n) (A B : Clause n) : Clause n := A.erase q ∪ B.erase q.neg

theorem res_neg (q : Lit n) (A B : Clause n) : res q.neg A B = res q B A := by
  unfold res
  rw [neg_neg, Finset.union_comm]

open Classical in
/-- The non-tautological resolvents on the literal `q`. -/
noncomputable def dpRes (q : Lit n) (Γ : CNF n) : CNF n :=
  (((Γ.filter fun A => q ∈ A) ×ˢ (Γ.filter fun B => q.neg ∈ B)).image
    fun x => res q x.1 x.2).filter fun C => ¬ Taut C

open Classical in
/-- **The Davis–Putnam family** of `Γ` on the variable `p`. -/
noncomputable def DP (p : Fin n) (Γ : CNF n) : CNF n :=
  (Γ.filter fun C => ∀ l ∈ C, l.1 ≠ p) ∪ (dpRes (p, true) Γ ∪ dpRes (p, false) Γ)

theorem mem_dpRes {q : Lit n} {Γ : CNF n} {C : Clause n} :
    C ∈ dpRes q Γ ↔ ∃ A ∈ Γ, ∃ B ∈ Γ, q ∈ A ∧ q.neg ∈ B ∧ ¬ Taut C ∧ C = res q A B := by
  classical
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    exact ⟨x.1, (Finset.mem_filter.mp ha).1, x.2, (Finset.mem_filter.mp hb).1,
      (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, h2, rfl⟩
  · rintro ⟨A, hA, B, hB, hq, hqn, ht, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hA, hq⟩, Finset.mem_filter.mpr ⟨hB, hqn⟩⟩, rfl⟩, ht⟩

theorem mem_DP {p : Fin n} {Γ : CNF n} {C : Clause n} :
    C ∈ DP p Γ ↔ (C ∈ Γ ∧ ∀ l ∈ C, l.1 ≠ p) ∨
      ∃ q A B, q.1 = p ∧ A ∈ Γ ∧ B ∈ Γ ∧ q ∈ A ∧ q.neg ∈ B ∧ ¬ Taut C ∧ C = res q A B := by
  classical
  unfold DP
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, mem_dpRes, mem_dpRes]
  constructor
  · rintro (h | ⟨A, hA, B, hB, h⟩ | ⟨A, hA, B, hB, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(p, true), A, B, rfl, hA, hB, h⟩
    · exact Or.inr ⟨(p, false), A, B, rfl, hA, hB, h⟩
  · rintro (h | ⟨⟨x, b⟩, A, B, rfl, hA, hB, h⟩)
    · exact Or.inl h
    · cases b
      · exact Or.inr (Or.inr ⟨A, hA, B, hB, h⟩)
      · exact Or.inr (Or.inl ⟨A, hA, B, hB, h⟩)

/-- A bound for `|DP p Γ|` when `|Γ| ≤ K`. -/
def dpCard (K : ℕ) : ℕ := K + 2 * (K * K)

theorem dpCard_mono {K K' : ℕ} (h : K ≤ K') : dpCard K ≤ dpCard K' := by
  unfold dpCard
  have := Nat.mul_le_mul h h
  omega

theorem card_DP_le (p : Fin n) (Γ : CNF n) : (DP p Γ).card ≤ dpCard Γ.card := by
  classical
  have hr : ∀ q : Lit n, (dpRes q Γ).card ≤ Γ.card * Γ.card := by
    intro q
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
  have h1 := Finset.card_union_le (Γ.filter fun C => ∀ l ∈ C, l.1 ≠ p)
    (dpRes (p, true) Γ ∪ dpRes (p, false) Γ)
  have h2 := Finset.card_union_le (dpRes (p, true) Γ) (dpRes (p, false) Γ)
  have h3 := Finset.card_filter_le Γ fun C => ∀ l ∈ C, l.1 ≠ p
  have h4 := hr (p, true)
  have h5 := hr (p, false)
  unfold DP dpCard
  omega

theorem DP_mono {p : Fin n} {Γ Γ' : CNF n} (h : Γ ⊆ Γ') : DP p Γ ⊆ DP p Γ' := by
  intro C hC
  rcases mem_DP.mp hC with ⟨h1, h2⟩ | ⟨q, A, B, hq, hA, hB, h3⟩
  · exact mem_DP.mpr (Or.inl ⟨h h1, h2⟩)
  · exact mem_DP.mpr (Or.inr ⟨q, A, B, hq, h hA, h hB, h3⟩)

theorem DP_tautFree {p : Fin n} {Γ : CNF n} (hΓ : TautFree Γ) : TautFree (DP p Γ) := by
  intro C hC
  rcases mem_DP.mp hC with ⟨h1, -⟩ | ⟨q, A, B, -, -, -, -, -, h3, -⟩
  · exact hΓ C h1
  · exact h3

/-- A resolvent on `p` of two non-tautological clauses does not contain `p`. -/
theorem res_free {q : Lit n} {A B : Clause n} (hA : ¬ Taut A) (hB : ¬ Taut B)
    (hq : q ∈ A) (hqn : q.neg ∈ B) : ∀ l ∈ res q A B, l.1 ≠ q.1 := by
  intro l hl e
  rcases Finset.mem_union.mp hl with hl | hl
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hl
    rcases eq_or_eq_neg e with rfl | rfl
    · exact h1 rfl
    · exact hA (taut_iff.mpr ⟨q, hq, h2⟩)
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hl
    rcases eq_or_eq_neg e with rfl | rfl
    · exact hB (taut_iff.mpr ⟨l, h2, hqn⟩)
    · exact h1 rfl

theorem DP_free {p : Fin n} {Γ : CNF n} (hΓ : TautFree Γ) :
    ∀ C ∈ DP p Γ, ∀ l ∈ C, l.1 ≠ p := by
  intro C hC
  rcases mem_DP.mp hC with ⟨-, h2⟩ | ⟨q, A, B, rfl, hA, hB, hqA, hqB, -, rfl⟩
  · exact h2
  · exact res_free (hΓ A hA) (hΓ B hB) hqA hqB

theorem DP_varsIn {V : Fin n → Prop} {p : Fin n} {Γ : CNF n} (hΓ : TautFree Γ)
    (hV : VarsIn V Γ) : VarsIn (fun x => V x ∧ x ≠ p) (DP p Γ) := by
  intro C hC l hl
  refine ⟨?_, DP_free hΓ C hC l hl⟩
  rcases mem_DP.mp hC with ⟨h1, -⟩ | ⟨q, A, B, -, hA, hB, -, -, -, rfl⟩
  · exact hV C h1 l hl
  · rcases Finset.mem_union.mp hl with hl | hl
    · exact hV A hA l (Finset.mem_of_mem_erase hl)
    · exact hV B hB l (Finset.mem_of_mem_erase hl)

/-- If `p` does not occur in `Γ`, the family is `Γ`. -/
theorem DP_eq_self {p : Fin n} {Γ : CNF n} (h : ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ p) : DP p Γ = Γ := by
  ext C
  rw [mem_DP]
  constructor
  · rintro (h1 | ⟨q, A, B, hq, hA, -, hqA, -⟩)
    · exact h1.1
    · exact absurd hq (h A hA q hqA)
  · exact fun hC => Or.inl ⟨hC, h C hC⟩

theorem empty_mem_DP {p : Fin n} {Γ : CNF n} (h : (∅ : Clause n) ∈ Γ) :
    (∅ : Clause n) ∈ DP p Γ :=
  mem_DP.mpr (Or.inl ⟨h, fun l hl => absurd hl (Finset.notMem_empty l)⟩)

/-! ### Fixpoints lift -/

/-- **A fixpoint of unit propagation on `DP p Γ` extends to one on `Γ`** that has the same
literals on the other variables. -/
theorem lift_model {p : Fin n} {Γ : CNF n} {b : Finset (Lit n)} (hm : Model (DP p Γ) b) :
    ∃ b', Model Γ b' ∧ ∀ l : Lit n, l.1 ≠ p → (l ∈ b' ↔ l ∈ b) := by
  classical
  set b₀ := b.filter fun l => l.1 ≠ p with hb₀
  have mem₀ : ∀ l, l ∈ b₀ ↔ l ∈ b ∧ l.1 ≠ p := fun l => Finset.mem_filter
  have hcons₀ : Cons b₀ := fun l hl hn => hm.1 l ((mem₀ l).mp hl).1 ((mem₀ _).mp hn).1
  by_cases hex : ∃ q : Lit n, q.1 = p ∧ ∃ A ∈ Γ, q ∈ A ∧ ∀ l ∈ A, l ≠ q → l.neg ∈ b₀
  · obtain ⟨q, hq, A, hA, hqA, hall⟩ := hex
    have hqb : q ∉ b₀ := fun h => ((mem₀ q).mp h).2 hq
    have hqnb : q.neg ∉ b₀ := fun h => ((mem₀ _).mp h).2 hq
    refine ⟨insert q b₀, ⟨?_, ?_⟩, ?_⟩
    · intro m hm' hmn
      rcases Finset.mem_insert.mp hm' with rfl | hm'
      · rcases Finset.mem_insert.mp hmn with e | e
        · exact neg_ne _ e
        · exact hqnb e
      · rcases Finset.mem_insert.mp hmn with e | e
        · exact ((mem₀ m).mp hm').2 (by rw [← neg_fst m, e, hq])
        · exact hcons₀ m hm' e
    · intro C hC
      by_cases hqC : q ∈ C
      · exact Or.inl ⟨q, hqC, Finset.mem_insert_self _ _⟩
      by_cases hqnC : q.neg ∈ C
      · by_cases ht : Taut (res q A C)
        · obtain ⟨l, h1, h2⟩ := taut_iff.mp ht
          rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨e1, m1⟩ := Finset.mem_erase.mp h1
            obtain ⟨e2, m2⟩ := Finset.mem_erase.mp h2
            exact absurd (hall _ m2 e2) (hcons₀ _ (hall _ m1 e1))
          · obtain ⟨e1, m1⟩ := Finset.mem_erase.mp h1
            exact Or.inl ⟨l.neg, Finset.mem_of_mem_erase h2,
              Finset.mem_insert_of_mem (hall _ m1 e1)⟩
          · obtain ⟨e2, m2⟩ := Finset.mem_erase.mp h2
            have := hall _ m2 e2
            rw [neg_neg] at this
            exact Or.inl ⟨l, Finset.mem_of_mem_erase h1, Finset.mem_insert_of_mem this⟩
          · exact live_of_taut (taut_iff.mpr
              ⟨l, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩)
        · have hmem : res q A C ∈ DP p Γ :=
            mem_DP.mpr (Or.inr ⟨q, A, C, hq, hA, hC, hqA, hqnC, ht, rfl⟩)
          have inC : ∀ l ∈ res q A C, l.neg ∉ b → l ∈ C ∧ l ≠ q.neg := by
            intro l hl hn
            rcases Finset.mem_union.mp hl with hl | hl
            · obtain ⟨e1, m1⟩ := Finset.mem_erase.mp hl
              exact absurd ((mem₀ _).mp (hall _ m1 e1)).1 hn
            · exact ⟨Finset.mem_of_mem_erase hl, (Finset.mem_erase.mp hl).1⟩
          have hfree : ∀ l ∈ C, l ≠ q.neg → l.1 ≠ p := by
            intro l hl hne e
            rcases eq_or_eq_neg (e.trans hq.symm) with rfl | rfl
            · exact hqC hl
            · exact hne rfl
          rcases hm.2 _ hmem with ⟨l, hl, hlb⟩ | ⟨l₁, h1, l₂, h2, hne, hn1, hn2⟩
          · obtain ⟨hlC, hlne⟩ := inC l hl (hm.1 l hlb)
            exact Or.inl ⟨l, hlC, Finset.mem_insert_of_mem
              ((mem₀ l).mpr ⟨hlb, hfree l hlC hlne⟩)⟩
          · obtain ⟨c1, d1⟩ := inC l₁ h1 hn1
            obtain ⟨c2, d2⟩ := inC l₂ h2 hn2
            refine Or.inr ⟨l₁, c1, l₂, c2, hne, fun h => ?_, fun h => ?_⟩
            · rcases Finset.mem_insert.mp h with e | e
              · exact d1 (by rw [← e, neg_neg])
              · exact hn1 ((mem₀ _).mp e).1
            · rcases Finset.mem_insert.mp h with e | e
              · exact d2 (by rw [← e, neg_neg])
              · exact hn2 ((mem₀ _).mp e).1
      · have hfree : ∀ l ∈ C, l.1 ≠ p := by
          intro l hl e
          rcases eq_or_eq_neg (e.trans hq.symm) with rfl | rfl
          · exact hqC hl
          · exact hqnC hl
        refine live_congr (fun l hl => ⟨fun h => ?_, fun h => ?_⟩)
          (hm.2 C (mem_DP.mpr (Or.inl ⟨hC, hfree⟩)))
        · exact Finset.mem_insert_of_mem ((mem₀ l).mpr ⟨h, hfree l hl⟩)
        · rcases Finset.mem_insert.mp h with e | e
          · exact absurd (by rw [← neg_fst l, e, hq]) (hfree l hl)
          · exact ((mem₀ _).mp e).1
    · intro l hl
      rw [Finset.mem_insert, mem₀]
      constructor
      · rintro (rfl | h)
        · exact absurd hq hl
        · exact h.1
      · exact fun h => Or.inr ⟨h, hl⟩
  · push Not at hex
    refine ⟨b₀, ⟨hcons₀, fun C hC => ?_⟩, fun l hl => ⟨fun h => ((mem₀ l).mp h).1,
      fun h => (mem₀ l).mpr ⟨h, hl⟩⟩⟩
    by_cases hfree : ∀ l ∈ C, l.1 ≠ p
    · exact live_congr (fun l hl => ⟨fun h => (mem₀ l).mpr ⟨h, hfree l hl⟩,
        fun h => ((mem₀ _).mp h).1⟩) (hm.2 C (mem_DP.mpr (Or.inl ⟨hC, hfree⟩)))
    · push Not at hfree
      obtain ⟨q, hqC, hq⟩ := hfree
      obtain ⟨l, hl, hne, hlb⟩ := hex q hq C hC hqC
      exact Or.inr ⟨q, hqC, l, hl, hne.symm, fun h => ((mem₀ _).mp h).2 hq, hlb⟩

/-- **RUP survives the elimination**: a clause without `p` that is RUP with respect to `Γ` is
RUP with respect to `DP p Γ`. -/
theorem rup_DP {p : Fin n} {Γ : CNF n} {C : Clause n} (h : RUP Γ C) (hC : ∀ l ∈ C, l.1 ≠ p) :
    RUP (DP p Γ) C := by
  refine rup_iff.mpr fun b hb => ?_
  obtain ⟨b', hb', hagree⟩ := lift_model hb
  obtain ⟨l, hl, hn⟩ := rup_iff.mp h b' hb'
  exact ⟨l, hl, fun h' => hn ((hagree l.neg (hC l hl)).mpr h')⟩

theorem rup_superset {Γ : CNF n} {C C' : Clause n} (h : RUP Γ C) (hs : C ⊆ C') : RUP Γ C' := by
  refine rup_iff.mpr fun b hb => ?_
  obtain ⟨l, hl, hn⟩ := rup_iff.mp h b hb
  exact ⟨l, hs hl, hn⟩

/-- The resolvent of two present clauses is RUP. -/
theorem rup_res {Γ : CNF n} {A B : Clause n} (q : Lit n) (hA : A ∈ Γ) (hB : B ∈ Γ) :
    RUP Γ (res q A B) := by
  refine rup_iff.mpr fun b hb => ?_
  by_contra hc
  push Not at hc
  have h1 : q ∈ b := hb.unit hA fun l' h1 h2 =>
    hc l' (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2, h1⟩))
  have h2 : q.neg ∈ b := hb.unit hB fun l' h1 h2 =>
    hc l' (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, h1⟩))
  exact hb.1 q h1 h2

/-- If `C ∪ (B ∖ q̄)` is RUP and `B` is present, the resolvent of `C` and `B` on `q` is RUP. -/
theorem rup_res_of_rup_union {Γ : CNF n} {C B : Clause n} {q : Lit n} (hB : B ∈ Γ)
    (h : RUP Γ (C ∪ B.erase q.neg)) : RUP Γ (res q C B) := by
  refine rup_iff.mpr fun b hb => ?_
  by_contra hc
  push Not at hc
  have h2 : q.neg ∈ b := hb.unit hB fun l' h1 h2 =>
    hc l' (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, h1⟩))
  obtain ⟨l, hl, hn⟩ := rup_iff.mp h b hb
  rcases Finset.mem_union.mp hl with hl | hl
  · by_cases e : l = q
    · subst e
      exact hn h2
    · exact hn (hc l (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hl⟩)))
  · exact hn (hc l (Finset.mem_union_right _ hl))

/-- The clauses of `DP p (Γ ∪ {C})` are RUP with respect to `Γ`, as soon as `C` (when it has
no `p`) and its resolvents with the clauses of `Γ` are. -/
theorem rup_of_mem_DP_insert {p : Fin n} {Γ : CNF n} {C : Clause n} (hC : ¬ Taut C)
    (h1 : (∀ l ∈ C, l.1 ≠ p) → RUP Γ C)
    (h2 : ∀ q : Lit n, q.1 = p → q ∈ C → ∀ B ∈ Γ, q.neg ∈ B → ¬ Taut (res q C B) →
      RUP Γ (res q C B)) :
    ∀ D ∈ DP p (insert C Γ), RUP Γ D := by
  intro D hD
  rcases mem_DP.mp hD with ⟨hm, hfree⟩ | ⟨q, A, B, hq, hA, hB, hqA, hqB, ht, rfl⟩
  · rcases Finset.mem_insert.mp hm with rfl | hm
    · exact h1 hfree
    · exact rup_of_subset hm subset_rfl
  · rcases Finset.mem_insert.mp hA with eA | hA' <;>
      rcases Finset.mem_insert.mp hB with eB | hB'
    · subst eA
      subst eB
      exact absurd (taut_iff.mpr ⟨q, hqA, hqB⟩) hC
    · subst eA
      exact h2 q hq hqA B hB' hqB ht
    · subst eB
      rw [← res_neg] at ht ⊢
      exact h2 q.neg hq hqB A hA' (by rwa [neg_neg]) ht
    · exact rup_res q hA' hB'

/-! ### Segments -/

variable {V : Fin n → Prop}

/-- One source addition whose images are all RUP: at most `dpCard (|Γ| + 1)` additions. -/
theorem seg_add (p : Fin n) {Γ : CNF n} {C : Clause n} (hΓ : TautFree (insert C Γ))
    (hV : VarsIn V (insert C Γ)) (h : ∀ D ∈ DP p (insert C Γ), RUP Γ D) :
    ∃ E, Run (Step .RAT) (fun x => V x ∧ x ≠ p) (DP p Γ) E (DP p (insert C Γ)) ∧
      E.length ≤ dpCard (Γ.card + 1) := by
  classical
  have hsub : DP p Γ ⊆ DP p (insert C Γ) := DP_mono (Finset.subset_insert _ _)
  obtain ⟨E, hE, hl⟩ := run_adds_finset (I := Step .RAT) (V := fun x => V x ∧ x ≠ p)
    (DP p (insert C Γ) \ DP p Γ) (DP p Γ) (by
      intro D hD Γ' hΓ' _
      have hD' := (Finset.mem_sdiff.mp hD).1
      exact ⟨DP_tautFree hΓ D hD', DP_varsIn hΓ hV D hD',
        Or.inl (rup_mono hΓ' (rup_DP (h D hD') (DP_free hΓ D hD')))⟩)
  rw [Finset.union_sdiff_of_subset hsub] at hE
  refine ⟨E, hE, ?_⟩
  rw [hl]
  exact (Finset.card_le_card Finset.sdiff_subset).trans ((card_DP_le p _).trans
    (dpCard_mono (Finset.card_insert_le _ _)))

/-- A list of source additions, each RUP with respect to `Γ`. -/
theorem seg_rups (p : Fin n) : ∀ (L : List (Clause n)) (Γ : CNF n), TautFree Γ → VarsIn V Γ →
    (∀ u ∈ L, ¬ Taut u ∧ (∀ l ∈ u, V l.1) ∧ RUP Γ u) →
    ∃ E, Run (Step .RAT) (fun x => V x ∧ x ≠ p) (DP p Γ) E (DP p (Γ ∪ L.toFinset)) ∧
      E.length ≤ L.length * dpCard (Γ.card + L.length) := by
  intro L
  induction L with
  | nil =>
    intro Γ _ _ _
    exact ⟨[], by show DP p Γ = _; simp, by simp⟩
  | cons u L ih =>
    intro Γ hΓ hV h
    obtain ⟨hu, huV, hur⟩ := h u List.mem_cons_self
    have hΓ' := hΓ.insert hu
    have hV' := hV.insert huV
    obtain ⟨E₁, hE₁, hl₁⟩ := seg_add p hΓ' hV' (rup_of_mem_DP_insert hu (fun _ => hur)
      fun q _ _ B hB _ _ => rup_res_of_rup_union hB (rup_superset hur Finset.subset_union_left))
    obtain ⟨E₂, hE₂, hl₂⟩ := ih (insert u Γ) hΓ' hV' fun u' hu' =>
      let ⟨a, b, c⟩ := h u' (List.mem_cons_of_mem _ hu')
      ⟨a, b, rup_mono (Finset.subset_insert _ _) c⟩
    have e : Γ ∪ (u :: L).toFinset = insert u Γ ∪ L.toFinset := by
      ext D
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    refine ⟨E₁ ++ E₂, run_append hE₁ hE₂, ?_⟩
    have hc := Finset.card_insert_le u Γ
    have m1 : dpCard (Γ.card + 1) ≤ dpCard (Γ.card + (L.length + 1)) := dpCard_mono (by omega)
    have m2 : dpCard ((insert u Γ).card + L.length) ≤ dpCard (Γ.card + (L.length + 1)) :=
      dpCard_mono (by omega)
    have m3 := Nat.mul_le_mul_left L.length m2
    rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A subsumed clause or a tautology, from a resolvent on `p` inside the target. -/
theorem sub_or_taut {p : Fin n} {Δ : CNF n} {X Y T : Clause n} {q : Lit n} (hX : X ∈ Δ)
    (hY : Y ∈ Δ) (hq : q.1 = p) (hqX : q ∈ X) (hqY : q.neg ∈ Y) (hs : res q X Y ⊆ T) :
    Taut T ∨ ∃ H ∈ DP p Δ, H ⊆ T := by
  by_cases ht : Taut (res q X Y)
  · exact Or.inl (taut_mono hs ht)
  · exact Or.inr ⟨_, mem_DP.mpr (Or.inr ⟨q, X, Y, hq, hX, hY, hqX, hqY, ht, rfl⟩), hs⟩

/-- **The RAT checks after elimination.** `C ∋ l` with `l` not on `p`; `Γ⁺ ⊇ Γ` contains
`C ∪ (G ∖ l̄)` for every `G ∈ Γ` with `l̄ ∈ G` (unless tautological), and its clauses outside
`Γ` contain `l`. Then every new clause `D` of `DP p (Γ⁺ ∪ {C})` contains `l`, and for every
clause `G ∋ l̄` of that family, `D ∪ (G ∖ l̄)` is tautological or contains a clause of
`DP p Γ⁺`. -/
theorem rat_DP {p : Fin n} {Γ Γp : CNF n} {C : Clause n} {l : Lit n} (hsub : Γ ⊆ Γp)
    (hΓp : TautFree Γp) (hC : ¬ Taut C) (hl : l ∈ C) (hlp : l.1 ≠ p)
    (hnew : ∀ X ∈ Γp, X ∉ Γ → l ∈ X)
    (hU : ∀ G ∈ Γ, l.neg ∈ G → Taut (C ∪ G.erase l.neg) ∨ C ∪ G.erase l.neg ∈ Γp) :
    ∀ D ∈ DP p (insert C Γp), D ∉ DP p Γp → l ∈ D ∧ ∀ G ∈ DP p (insert C Γp), l.neg ∈ G →
      Taut (D ∪ G.erase l.neg) ∨ ∃ H ∈ DP p Γp, H ⊆ D ∪ G.erase l.neg := by
  intro D hD hDn
  have hΓ : TautFree Γ := fun X hX => hΓp X (hsub hX)
  have hlnC : l.neg ∉ C := fun h => hC (taut_iff.mpr ⟨l, hl, h⟩)
  -- the shape of `D`
  have hDshape : (C = D ∧ ∀ m ∈ C, m.1 ≠ p) ∨
      ∃ q B, q.1 = p ∧ q ∈ C ∧ B ∈ Γp ∧ q.neg ∈ B ∧ D = res q C B := by
    rcases mem_DP.mp hD with ⟨hm, hfree⟩ | ⟨q, A, B, hq, hA, hB, hqA, hqB, ht, rfl⟩
    · rcases Finset.mem_insert.mp hm with e | hm
      · exact Or.inl ⟨e.symm, e ▸ hfree⟩
      · exact absurd (mem_DP.mpr (Or.inl ⟨hm, hfree⟩)) hDn
    · rcases Finset.mem_insert.mp hA with eA | hA' <;>
        rcases Finset.mem_insert.mp hB with eB | hB'
      · subst eA
        subst eB
        exact absurd (taut_iff.mpr ⟨q, hqA, hqB⟩) hC
      · subst eA
        exact Or.inr ⟨q, B, hq, hqA, hB', hqB, rfl⟩
      · subst eB
        exact Or.inr ⟨q.neg, A, hq, hqB, hA', by rwa [neg_neg], (res_neg q B A).symm⟩
      · exact absurd (mem_DP.mpr (Or.inr ⟨q, A, B, hq, hA', hB', hqA, hqB, ht, rfl⟩)) hDn
  have hlD : l ∈ D := by
    rcases hDshape with ⟨rfl, -⟩ | ⟨q, B, hq, -, -, -, rfl⟩
    · exact hl
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => hlp (e ▸ hq), hl⟩)
  refine ⟨hlD, fun G hG hlG => ?_⟩
  have hGt : ¬ Taut G := DP_tautFree (hΓp.insert hC) G hG
  -- parents of `G` lie in `Γ`
  have hpar : ∀ X ∈ insert C Γp, X ∉ Γ → l ∈ X := by
    intro X hX hXΓ
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact hl
    · exact hnew X hX hXΓ
  have hGshape : (G ∈ Γ ∧ ∀ m ∈ G, m.1 ≠ p) ∨
      ∃ r A B', r.1 = p ∧ A ∈ Γ ∧ B' ∈ Γ ∧ r ∈ A ∧ r.neg ∈ B' ∧ G = res r A B' := by
    rcases mem_DP.mp hG with ⟨hm, hfree⟩ | ⟨r, A, B', hr, hA, hB', hrA, hrB, -, rfl⟩
    · refine Or.inl ⟨?_, hfree⟩
      by_contra hGΓ
      exact hGt (taut_iff.mpr ⟨l, hpar G hm hGΓ, hlG⟩)
    · refine Or.inr ⟨r, A, B', hr, ?_, ?_, hrA, hrB, rfl⟩
      · by_contra hAΓ
        refine hGt (taut_iff.mpr ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun e => hlp (e ▸ hr), hpar A hA hAΓ⟩), hlG⟩)
      · by_contra hBΓ
        refine hGt (taut_iff.mpr ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun e => hlp (by rw [e, neg_fst, hr]), hpar B' hB' hBΓ⟩), hlG⟩)
  rcases hDshape with ⟨rfl, hCfree⟩ | ⟨q, B, hq, hqC, hB, hqB, rfl⟩
  · rcases hGshape with ⟨hGΓ, hGfree⟩ | ⟨r, A, B', hr, hA, hB', hrA, hrB, rfl⟩
    · -- `D = C` without `p`, `G ∈ Γ` without `p`
      rcases hU G hGΓ hlG with ht | hmem
      · exact Or.inl ht
      · refine Or.inr ⟨_, mem_DP.mpr (Or.inl ⟨hmem, fun m hm => ?_⟩), subset_rfl⟩
        rcases Finset.mem_union.mp hm with hm | hm
        · exact hCfree m hm
        · exact hGfree m (Finset.mem_of_mem_erase hm)
    · -- `D = C` without `p`, `G` a resolvent
      have star : ∀ X ∈ Γ, ∃ X', X' ⊆ C ∪ X.erase l.neg ∧ (∀ m ∈ X, m.1 = p → m ∈ X') ∧
          (Taut X' ∨ X' ∈ Γp) ∧ ∀ m ∈ X', m.1 = p → m ∈ X := by
        intro X hX
        by_cases hlX : l.neg ∈ X
        · refine ⟨C ∪ X.erase l.neg, subset_rfl, fun m hm hmp => ?_, hU X hX hlX,
            fun m hm hmp => ?_⟩
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
              ⟨fun e => hlp (by rw [← neg_fst l, ← e, hmp]), hm⟩)
          · rcases Finset.mem_union.mp hm with hm | hm
            · exact absurd hmp (hCfree m hm)
            · exact Finset.mem_of_mem_erase hm
        · refine ⟨X, ?_, fun m hm _ => hm, Or.inr (hsub hX), fun m hm _ => hm⟩
          rw [Finset.erase_eq_of_notMem hlX]
          exact Finset.subset_union_right
      obtain ⟨A', hA's, hA'p, hA'm, hA'q⟩ := star A hA
      obtain ⟨B'', hB's, hB'p, hB'm, hB'q⟩ := star B' hB'
      have hs : res r A' B'' ⊆ C ∪ (res r A B').erase l.neg := by
        intro m hm
        rcases Finset.mem_union.mp hm with hm | hm
        · obtain ⟨e, hm⟩ := Finset.mem_erase.mp hm
          rcases Finset.mem_union.mp (hA's hm) with h | h
          · exact Finset.mem_union_left _ h
          · obtain ⟨e', h⟩ := Finset.mem_erase.mp h
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr
              ⟨e', Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, h⟩)⟩)
        · obtain ⟨e, hm⟩ := Finset.mem_erase.mp hm
          rcases Finset.mem_union.mp (hB's hm) with h | h
          · exact Finset.mem_union_left _ h
          · obtain ⟨e', h⟩ := Finset.mem_erase.mp h
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr
              ⟨e', Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e, h⟩)⟩)
      rcases hA'm with ht | hA'm
      · refine Or.inl (taut_mono (Finset.subset_union_left.trans hs) (taut_erase ht fun h => ?_))
        exact hΓ A hA (taut_iff.mpr ⟨r, hrA, hA'q _ h (by rw [neg_fst, hr])⟩)
      rcases hB'm with ht | hB'm
      · refine Or.inl (taut_mono (Finset.subset_union_right.trans hs) (taut_erase ht fun h => ?_))
        rw [neg_neg] at h
        exact hΓ B' hB' (taut_iff.mpr ⟨r, hB'q _ h hr, hrB⟩)
      exact sub_or_taut hA'm hB'm hr (hA'p r hrA hr) (hB'p _ hrB (by rw [neg_fst, hr])) hs
  · have hqnC : q.neg ∉ C := fun h => hC (taut_iff.mpr ⟨q, hqC, h⟩)
    rcases hGshape with ⟨hGΓ, hGfree⟩ | ⟨r, A, B', hr, hA, hB', hrA, hrB, rfl⟩
    · -- `D` a resolvent of `C`, `G ∈ Γ` without `p`
      have hs : res q (C ∪ G.erase l.neg) B ⊆ res q C B ∪ G.erase l.neg := by
        intro m hm
        rcases Finset.mem_union.mp hm with hm | hm
        · obtain ⟨e, hm⟩ := Finset.mem_erase.mp hm
          rcases Finset.mem_union.mp hm with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, h⟩))
          · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
      rcases hU G hGΓ hlG with ht | hmem
      · refine Or.inl (taut_mono (Finset.subset_union_left.trans hs) (taut_erase ht fun h => ?_))
        rcases Finset.mem_union.mp h with h | h
        · exact hqnC h
        · exact hGfree _ (Finset.mem_of_mem_erase h) (by rw [neg_fst, hq])
      · exact sub_or_taut hmem hB hq (Finset.mem_union_left _ hqC) hqB hs
    · -- `D` a resolvent of `C`, `G` a resolvent: bring `G` to the pivot `q`
      have hGq : ∃ A₁ ∈ Γ, ∃ B₁ ∈ Γ, q ∈ A₁ ∧ q.neg ∈ B₁ ∧ res r A B' = res q A₁ B₁ := by
        rcases eq_or_eq_neg (hr.trans hq.symm) with rfl | rfl
        · exact ⟨A, hA, B', hB', hrA, hrB, rfl⟩
        · exact ⟨B', hB', A, hA, by rwa [neg_neg] at hrB, hrA, res_neg q A B'⟩
      obtain ⟨A₁, hA₁, B₁, hB₁, hqA₁, -, e⟩ := hGq
      rw [e] at hlG ⊢
      by_cases hlA : l.neg ∈ A₁
      · have hs : res q (C ∪ A₁.erase l.neg) B ⊆ res q C B ∪ (res q A₁ B₁).erase l.neg := by
          intro m hm
          rcases Finset.mem_union.mp hm with hm | hm
          · obtain ⟨e1, hm⟩ := Finset.mem_erase.mp hm
            rcases Finset.mem_union.mp hm with h | h
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_erase.mpr ⟨e1, h⟩))
            · obtain ⟨e2, h⟩ := Finset.mem_erase.mp h
              exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨e2, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e1, h⟩)⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
        rcases hU A₁ hA₁ hlA with ht | hmem
        · refine Or.inl (taut_mono (Finset.subset_union_left.trans hs)
            (taut_erase ht fun h => ?_))
          rcases Finset.mem_union.mp h with h | h
          · exact hqnC h
          · exact hΓ A₁ hA₁ (taut_iff.mpr ⟨q, hqA₁, Finset.mem_of_mem_erase h⟩)
        · exact sub_or_taut hmem hB hq (Finset.mem_union_left _ hqC) hqB hs
      · refine sub_or_taut (hsub hA₁) hB hq hqA₁ hqB fun m hm => ?_
        rcases Finset.mem_union.mp hm with hm | hm
        · obtain ⟨e1, hm⟩ := Finset.mem_erase.mp hm
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨fun e2 => hlA (e2 ▸ hm), Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e1, hm⟩)⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)

/-! ### One step, and the run -/

/-- The cost of eliminating one variable from one step, at a set of at most `M` clauses. -/
def elimCost (M : ℕ) : ℕ := (M + 2) * dpCard (2 * M + 1)

theorem elimCost_mono {M M' : ℕ} (h : M ≤ M') : elimCost M ≤ elimCost M' :=
  Nat.mul_le_mul (by omega) (dpCard_mono (by omega))

theorem dpCard_le_elimCost {K M : ℕ} (h : K ≤ 2 * M + 1) : dpCard K ≤ elimCost M :=
  (dpCard_mono h).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- **A RAT addition on a literal of another variable.** -/
theorem elim_add_rat (p : Fin n) {Γ : CNF n} {C : Clause n} {l : Lit n} (hΓ : TautFree Γ)
    (hV : VarsIn V Γ) (hC : ¬ Taut C) (hCV : ∀ m ∈ C, V m.1) (hlp : l.1 ≠ p)
    (h : RATon Γ C l) :
    ∃ E, Run (Step .RAT) (fun x => V x ∧ x ≠ p) (DP p Γ) E (DP p (insert C Γ)) ∧
      E.length ≤ elimCost Γ.card := by
  classical
  obtain ⟨hl, hrat⟩ := h
  set U := (Γ.filter fun G => l.neg ∈ G ∧ ¬ Taut (C ∪ G.erase l.neg)).image
    fun G => C ∪ G.erase l.neg with hUdef
  have memU : ∀ u ∈ U, ∃ G ∈ Γ, l.neg ∈ G ∧ ¬ Taut (C ∪ G.erase l.neg) ∧
      u = C ∪ G.erase l.neg := by
    intro u hu
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hG
    exact ⟨G, h1, h2, h3, rfl⟩
  have hUprop : ∀ u ∈ U, ¬ Taut u ∧ (∀ m ∈ u, V m.1) ∧ RUP Γ u ∧ l ∈ u := by
    intro u hu
    obtain ⟨G, hG, hlG, hnt, rfl⟩ := memU u hu
    refine ⟨hnt, fun m hm => ?_, ?_, Finset.mem_union_left _ hl⟩
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hCV m hm
      · exact hV G hG m (Finset.mem_of_mem_erase hm)
    · rcases hrat G hG hlG with ht | hr
      · exact absurd (taut_mono (Finset.union_subset_union_left (Finset.erase_subset _ _)) ht) hnt
      · exact hr
  set Γp := Γ ∪ U with hΓpdef
  have hsub : Γ ⊆ Γp := Finset.subset_union_left
  have hΓp : TautFree Γp := by
    intro X hX
    rcases Finset.mem_union.mp hX with hX | hX
    · exact hΓ X hX
    · exact (hUprop X hX).1
  have hVp : VarsIn V Γp := by
    intro X hX
    rcases Finset.mem_union.mp hX with hX | hX
    · exact hV X hX
    · exact (hUprop X hX).2.1
  have hnew : ∀ X ∈ Γp, X ∉ Γ → l ∈ X := by
    intro X hX hXΓ
    rcases Finset.mem_union.mp hX with hX | hX
    · exact absurd hX hXΓ
    · exact (hUprop X hX).2.2.2
  have hU' : ∀ G ∈ Γ, l.neg ∈ G → Taut (C ∪ G.erase l.neg) ∨ C ∪ G.erase l.neg ∈ Γp := by
    intro G hG hlG
    by_cases ht : Taut (C ∪ G.erase l.neg)
    · exact Or.inl ht
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨G, Finset.mem_filter.mpr ⟨hG, hlG, ht⟩, rfl⟩))
  -- step 1
  obtain ⟨E₁, hE₁, hl₁⟩ := seg_rups (V := V) p U.toList Γ hΓ hV fun u hu =>
    let ⟨a, b, c, _⟩ := hUprop u (Finset.mem_toList.mp hu)
    ⟨a, b, c⟩
  rw [Finset.toList_toFinset] at hE₁
  rw [Finset.length_toList] at hl₁
  -- step 2
  have hΓpC := hΓp.insert hC
  have hsub₂ : DP p Γp ⊆ DP p (insert C Γp) := DP_mono (Finset.subset_insert _ _)
  obtain ⟨E₂, hE₂, hl₂⟩ := run_adds_finset (I := Step .RAT) (V := fun x => V x ∧ x ≠ p)
    (DP p (insert C Γp) \ DP p Γp) (DP p Γp) (by
      intro D hD Δ hΔ hΔ'
      obtain ⟨hD', hDn⟩ := Finset.mem_sdiff.mp hD
      obtain ⟨hlD, hchk⟩ := rat_DP hsub hΓp hC hl hlp hnew hU' D hD' hDn
      have hDt := DP_tautFree hΓpC D hD'
      refine ⟨hDt, DP_varsIn hΓpC (hVp.insert hCV) D hD', Or.inr ⟨l, hlD, fun G hG hlG => ?_⟩⟩
      have hG' : G ∈ DP p (insert C Γp) := by
        rcases Finset.mem_union.mp (hΔ' hG) with h' | h'
        · exact hsub₂ h'
        · exact (Finset.mem_sdiff.mp h').1
      rcases hchk G hG' hlG with ht | ⟨H, hH, hHs⟩
      · left
        have hlnT : l.neg ∉ D ∪ G.erase l.neg := by
          intro h'
          rcases Finset.mem_union.mp h' with h' | h'
          · exact hDt (taut_iff.mpr ⟨l, hlD, h'⟩)
          · exact Finset.notMem_erase _ _ h'
        refine taut_mono (fun m hm => ?_) (taut_erase ht hlnT)
        obtain ⟨e, hm⟩ := Finset.mem_erase.mp hm
        rcases Finset.mem_union.mp hm with hm | hm
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hm⟩)
        · exact Finset.mem_union_right _ hm
      · exact Or.inr (rup_of_subset (hΔ hH) hHs))
  rw [Finset.union_sdiff_of_subset hsub₂] at hE₂
  -- step 3
  have hsub₃ : DP p (insert C Γ) ⊆ DP p (insert C Γp) :=
    DP_mono (Finset.insert_subset_insert _ hsub)
  obtain ⟨E₃, hE₃, hl₃⟩ := run_dels_finset (I := Step .RAT) (V := fun x => V x ∧ x ≠ p)
    (DP p (insert C Γp) \ DP p (insert C Γ)) (DP p (insert C Γp)) Finset.sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hsub₃] at hE₃
  refine ⟨E₁ ++ (E₂ ++ E₃), run_append hE₁ (run_append hE₂ hE₃), ?_⟩
  have hUcard : U.card ≤ Γ.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hΓpcard : Γp.card ≤ Γ.card + U.card := Finset.card_union_le _ _
  have hins : (insert C Γp).card ≤ Γp.card + 1 := Finset.card_insert_le _ _
  have a1 : dpCard (Γ.card + U.card) ≤ dpCard (2 * Γ.card + 1) := dpCard_mono (by omega)
  have a2 : (DP p (insert C Γp)).card ≤ dpCard (2 * Γ.card + 1) :=
    (card_DP_le p _).trans (dpCard_mono (by omega))
  have a3 : (DP p (insert C Γp) \ DP p Γp).card ≤ (DP p (insert C Γp)).card :=
    Finset.card_le_card Finset.sdiff_subset
  have a4 : (DP p (insert C Γp) \ DP p (insert C Γ)).card ≤ (DP p (insert C Γp)).card :=
    Finset.card_le_card Finset.sdiff_subset
  have a5 := Nat.mul_le_mul hUcard a1
  simp only [List.length_append, elimCost]
  rw [Nat.add_mul]
  omega

/-- **Eliminating one variable from a DRAT run with deletion.** A run from `Γ` to `Γ'` on the
variables `V` gives a run from `DP p Γ` to `DP p Γ'` on the variables `V ∖ {p}`, with at most
`elimCost (|Γ| + |E|)` steps for each step. -/
theorem eliminate_spare_run (p : Fin n) {Γ Γ' : CNF n} {E : List (DStep n)} (hΓ : TautFree Γ)
    (hV : VarsIn V Γ) (h : Run (Step .RAT) V Γ E Γ') :
    ∃ E', Run (Step .RAT) (fun x => V x ∧ x ≠ p) (DP p Γ) E' (DP p Γ') ∧
      E'.length ≤ E.length * elimCost (Γ.card + E.length) := by
  classical
  have key := sim (I := Step .RAT) (V := V) (I' := Step .RAT)
    (V' := fun x => V x ∧ x ≠ p) (DP p) (fun Γ => TautFree Γ ∧ VarsIn V Γ)
    (Γ.card + E.length) (elimCost (Γ.card + E.length))
    (by
      rintro Δ C ⟨h1, h2⟩ hM hC hCV hI
      refine ⟨⟨h1.insert hC, h2.insert hCV⟩, ?_⟩
      have hrup : (∀ D ∈ DP p (insert C Δ), RUP Δ D) →
          ∃ E', Run (Step .RAT) (fun x => V x ∧ x ≠ p) (DP p Δ) E' (DP p (insert C Δ)) ∧
            E'.length ≤ elimCost (Γ.card + E.length) := by
        intro hall
        obtain ⟨E', hE', hl⟩ := seg_add p (h1.insert hC) (h2.insert hCV) hall
        exact ⟨E', hE', hl.trans (dpCard_le_elimCost (by omega))⟩
      rcases hI with hr | ⟨l, hl, hrat⟩
      · exact hrup (rup_of_mem_DP_insert hC (fun _ => hr) fun q _ _ B hB _ _ =>
          rup_res_of_rup_union hB (rup_superset hr Finset.subset_union_left))
      · by_cases hlp : l.1 = p
        · refine hrup (rup_of_mem_DP_insert hC (fun hfree => absurd hlp (hfree l hl))
            fun q hq hqC B hB hqB ht => ?_)
          rcases eq_or_eq_neg (hq.trans hlp.symm) with rfl | rfl
          · rcases hrat B hB hqB with ht' | hr
            · exact absurd ht' ht
            · exact rup_res_of_rup_union hB hr
          · exact absurd (taut_iff.mpr ⟨l, hl, hqC⟩) hC
        · obtain ⟨E', hE', hl'⟩ := elim_add_rat p h1 h2 hC hCV hlp ⟨hl, hrat⟩
          exact ⟨E', hE', hl'.trans (elimCost_mono hM.le)⟩)
    (by
      rintro Δ C ⟨h1, h2⟩ hM hC
      refine ⟨⟨fun D hD => h1 D (Finset.mem_of_mem_erase hD),
        fun D hD => h2 D (Finset.mem_of_mem_erase hD)⟩, ?_⟩
      have hsub : DP p (Δ.erase C) ⊆ DP p Δ := DP_mono (Finset.erase_subset _ _)
      obtain ⟨E', hE', hl⟩ := run_dels_finset (I := Step .RAT)
        (V := fun x => V x ∧ x ≠ p) (DP p Δ \ DP p (Δ.erase C)) (DP p Δ) Finset.sdiff_subset
      rw [Finset.sdiff_sdiff_eq_self hsub] at hE'
      refine ⟨E', hE', ?_⟩
      rw [hl]
      exact (Finset.card_le_card Finset.sdiff_subset).trans ((card_DP_le p _).trans
        (dpCard_le_elimCost (by omega))))
    E Γ Γ' ⟨hΓ, hV⟩ le_rfl h
  exact key.2

end Redundancy.SpareElimination
