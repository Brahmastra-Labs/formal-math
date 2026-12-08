import Redundancy.InPlace.UnitPropagation

/-!
# Restricting runs of in-place extended resolution

Under the restriction that sets every variable outside a set `V` to `0`, a run of in-place extended
resolution stays a run. Used for Theorem 7.
-/

namespace Redundancy.SpareElimination

open Clausal Systems Finset

variable {n : ℕ}

/-! ### The system -/

theorem mem_defClauses {z a b : Fin n} {g : Bool → Bool → Bool} {E : Clause n} :
    E ∈ defClauses z a b g ↔ ∃ v : Fin n → Bool, v z ≠ g (v a) (v b) ∧
      E = ({z, a, b} : Finset (Fin n)).image fun i => (i, !v i) := by
  unfold defClauses
  rw [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, (mem_filter.mp hv).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩

theorem card_defClauses_le (z a b : Fin n) (g : Bool → Bool → Bool) :
    (defClauses z a b g).card ≤ 4 := by
  have hsub : defClauses z a b g ⊆ (univ : Finset (Bool × Bool)).image fun x =>
      ({(z, g x.1 x.2), (a, !x.1), (b, !x.2)} : Clause n) := by
    intro E hE
    obtain ⟨v, hv, rfl⟩ := mem_defClauses.mp hE
    refine mem_image.mpr ⟨(v a, v b), mem_univ _, ?_⟩
    have e : (!v z) = g (v a) (v b) := by
      revert hv
      cases v z <;> cases g (v a) (v b) <;> simp
    rw [image_insert, image_insert, image_singleton, e]
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-! ### The restriction -/

/-- The clause contains a literal `x̄` with `x ∉ V`: it is satisfied when the variables outside
`V` are set to `0`. -/
def SatOut (V : Finset (Fin n)) (C : Clause n) : Prop := ∃ l ∈ C, l.1 ∉ V ∧ l.2 = false

/-- The literals of `C` on `V`. -/
def cut (V : Finset (Fin n)) (C : Clause n) : Clause n := C.filter fun l => l.1 ∈ V

open Classical in
/-- `Γ` restricted by setting the variables outside `V` to `0`. -/
noncomputable def rho (V : Finset (Fin n)) (Γ : CNF n) : CNF n :=
  (Γ.filter fun C => ¬ SatOut V C).image (cut V)

variable {V : Finset (Fin n)}

theorem mem_rho {Γ : CNF n} {D : Clause n} :
    D ∈ rho V Γ ↔ ∃ C ∈ Γ, ¬ SatOut V C ∧ D = cut V C := by
  classical
  unfold rho
  rw [mem_image]
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C, (mem_filter.mp hC).1, (mem_filter.mp hC).2, rfl⟩
  · rintro ⟨C, hC, hs, rfl⟩
    exact ⟨C, mem_filter.mpr ⟨hC, hs⟩, rfl⟩

theorem rho_insert_sat {Γ : CNF n} {C : Clause n} (h : SatOut V C) :
    rho V (insert C Γ) = rho V Γ := by
  ext D
  rw [mem_rho, mem_rho]
  constructor
  · rintro ⟨C', hC', hs, rfl⟩
    rcases mem_insert.mp hC' with rfl | hC'
    · exact absurd h hs
    · exact ⟨C', hC', hs, rfl⟩
  · rintro ⟨C', hC', hs, rfl⟩
    exact ⟨C', mem_insert_of_mem hC', hs, rfl⟩

theorem rho_insert {Γ : CNF n} {C : Clause n} (h : ¬ SatOut V C) :
    rho V (insert C Γ) = insert (cut V C) (rho V Γ) := by
  ext D
  rw [mem_insert, mem_rho, mem_rho]
  constructor
  · rintro ⟨C', hC', hs, rfl⟩
    rcases mem_insert.mp hC' with rfl | hC'
    · exact Or.inl rfl
    · exact Or.inr ⟨C', hC', hs, rfl⟩
  · rintro (rfl | ⟨C', hC', hs, rfl⟩)
    · exact ⟨C, mem_insert_self _ _, h, rfl⟩
    · exact ⟨C', mem_insert_of_mem hC', hs, rfl⟩

theorem rho_union (Γ Δ : CNF n) : rho V (Γ ∪ Δ) = rho V Γ ∪ rho V Δ := by
  ext D
  rw [mem_union, mem_rho, mem_rho, mem_rho]
  constructor
  · rintro ⟨C', hC', hs, rfl⟩
    rcases mem_union.mp hC' with hC' | hC'
    · exact Or.inl ⟨C', hC', hs, rfl⟩
    · exact Or.inr ⟨C', hC', hs, rfl⟩
  · rintro (⟨C', hC', hs, rfl⟩ | ⟨C', hC', hs, rfl⟩)
    · exact ⟨C', mem_union_left _ hC', hs, rfl⟩
    · exact ⟨C', mem_union_right _ hC', hs, rfl⟩

theorem rho_self {F : CNF n} (h : ∀ C ∈ F, ∀ l ∈ C, l.1 ∈ V) : rho V F = F := by
  have hcut : ∀ C ∈ F, cut V C = C := fun C hC => filter_true_of_mem (h C hC)
  have hsat : ∀ C ∈ F, ¬ SatOut V C := fun C hC ⟨l, hl, hlV, _⟩ => hlV (h C hC l hl)
  ext D
  rw [mem_rho]
  constructor
  · rintro ⟨C, hC, -, rfl⟩
    rw [hcut C hC]
    exact hC
  · exact fun hD => ⟨D, hD, hsat D hD, (hcut D hD).symm⟩

theorem empty_mem_rho {Γ : CNF n} (h : (∅ : Clause n) ∈ Γ) : (∅ : Clause n) ∈ rho V Γ :=
  mem_rho.mpr ⟨∅, h, fun ⟨l, hl, _⟩ => absurd hl (notMem_empty l), by simp [cut]⟩

variable {I : CNF n → Clause n → Prop} {W : Fin n → Prop}

/-- A deletion becomes at most one deletion. -/
theorem rho_erase {Γ : CNF n} {C : Clause n} (hC : C ∈ Γ) :
    ∃ E, Run I W (rho V Γ) E (rho V (Γ.erase C)) ∧ E.length ≤ 1 := by
  classical
  by_cases hkeep : SatOut V C ∨ cut V C ∈ rho V (Γ.erase C)
  · refine ⟨[], ?_, by simp⟩
    show rho V Γ = rho V (Γ.erase C)
    ext D
    rw [mem_rho, mem_rho]
    constructor
    · rintro ⟨C', hC', hs, rfl⟩
      by_cases e : C' = C
      · subst e
        rcases hkeep with h | h
        · exact absurd h hs
        · exact mem_rho.mp h
      · exact ⟨C', mem_erase.mpr ⟨e, hC'⟩, hs, rfl⟩
    · rintro ⟨C', hC', hs, rfl⟩
      exact ⟨C', mem_of_mem_erase hC', hs, rfl⟩
  · push Not at hkeep
    obtain ⟨hs, hnot⟩ := hkeep
    refine ⟨[.del (cut V C)], ⟨mem_rho.mpr ⟨C, hC, hs, rfl⟩, ?_⟩, by simp⟩
    show (rho V Γ).erase (cut V C) = rho V (Γ.erase C)
    ext D
    rw [mem_erase, mem_rho, mem_rho]
    constructor
    · rintro ⟨hne, C', hC', hs', rfl⟩
      refine ⟨C', mem_erase.mpr ⟨?_, hC'⟩, hs', rfl⟩
      rintro rfl
      exact hne rfl
    · rintro ⟨C', hC', hs', rfl⟩
      refine ⟨fun e => hnot ?_, C', mem_of_mem_erase hC', hs', rfl⟩
      rw [← e]
      exact mem_rho.mpr ⟨C', hC', hs', rfl⟩

/-- A resolution step with a pivot outside `V` is a weakening after restriction. -/
theorem rup_cut_of_out {Γ : CNF n} {B C : Clause n} {q : Lit n} (hB : B ∈ Γ)
    (hq2 : q.2 = true) (hsub : B.erase q ⊆ C) (hC : ¬ SatOut V C) (hqV : q.1 ∉ V) :
    RUP (rho V Γ) (cut V C) := by
  have hBs : ¬ SatOut V B := by
    rintro ⟨l, hl, hlV, hl2⟩
    refine hC ⟨l, hsub (mem_erase.mpr ⟨?_, hl⟩), hlV, hl2⟩
    rintro rfl
    rw [hq2] at hl2
    exact Bool.noConfusion hl2
  refine rup_of_subset (mem_rho.mpr ⟨B, hB, hBs, rfl⟩) fun l hl => ?_
  obtain ⟨hl, hlV⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨hsub (mem_erase.mpr ⟨?_, hl⟩), hlV⟩
  rintro rfl
  exact hqV hlV

/-- A resolution step becomes at most one RUP addition. -/
theorem rho_res {Γ : CNF n} {C : Clause n} (h : ResStep Γ C) :
    ∃ E, Run (Step .BC) (fun x => x ∈ V) (rho V Γ) E (rho V (insert C Γ)) ∧
      E.length ≤ 1 := by
  by_cases hs : SatOut V C
  · exact ⟨[], (rho_insert_sat hs).symm, by simp⟩
  refine ⟨[.add (cut V C)], ⟨fun ht => h.1 (taut_mono (filter_subset _ _) ht),
    fun l hl => (mem_filter.mp hl).2, Or.inl ?_, (rho_insert hs).symm⟩, by simp⟩
  rcases h.2 with ⟨B, hB, hBC⟩ | ⟨p, B₀, hB₀, B₁, hB₁, hp0, hp1, hs0, hs1⟩
  · have hBs : ¬ SatOut V B := fun ⟨l, hl, h1, h2⟩ => hs ⟨l, hBC hl, h1, h2⟩
    exact rup_of_subset (mem_rho.mpr ⟨B, hB, hBs, rfl⟩) (filter_subset_filter _ hBC)
  · by_cases hpV : p.1 ∈ V
    · have hsat : ∀ (B : Clause n) (q : Lit n), q.1 = p.1 → B.erase q ⊆ C → ¬ SatOut V B := by
        rintro B q hq hsub ⟨l, hl, h1, h2⟩
        refine hs ⟨l, hsub (mem_erase.mpr ⟨?_, hl⟩), h1, h2⟩
        rintro rfl
        exact h1 (hq ▸ hpV)
      refine rup_iff.mpr fun b hb => ?_
      by_contra hc
      push Not at hc
      have h1 : p ∈ b := hb.unit (mem_rho.mpr ⟨B₀, hB₀, hsat B₀ p rfl hs0, rfl⟩)
        fun l' hl' hne => hc l' (mem_filter.mpr
          ⟨hs0 (mem_erase.mpr ⟨hne, (mem_filter.mp hl').1⟩), (mem_filter.mp hl').2⟩)
      have h2 : p.neg ∈ b := hb.unit (mem_rho.mpr ⟨B₁, hB₁, hsat B₁ p.neg rfl hs1, rfl⟩)
        fun l' hl' hne => hc l' (mem_filter.mpr
          ⟨hs1 (mem_erase.mpr ⟨hne, (mem_filter.mp hl').1⟩), (mem_filter.mp hl').2⟩)
      exact hb.1 p h1 h2
    · by_cases hp2 : p.2 = true
      · exact rup_cut_of_out hB₀ hp2 hs0 hs hpV
      · refine rup_cut_of_out (q := p.neg) hB₁ ?_ hs1 hs hpV
        simpa [Lit.neg] using hp2

/-- A definition becomes at most four blocked clauses. -/
theorem rho_define {Γ : CNF n} {z a b : Fin n} {g : Bool → Bool → Bool} (hz : z ∈ V)
    (ha : a ≠ z) (hb : b ≠ z) (hocc : ¬ Occurs Γ z) :
    ∃ E, Run (Step .BC) (fun x => x ∈ V) (rho V Γ) E (rho V (Γ ∪ defClauses z a b g)) ∧
      E.length ≤ 4 := by
  classical
  obtain ⟨E, hE, hl⟩ := run_adds_finset (I := Step .BC) (V := fun x => x ∈ V)
    (rho V (defClauses z a b g)) (rho V Γ) (by
      intro D hD Δ _ hΔ
      obtain ⟨E₀, hE₀, hsat, rfl⟩ := mem_rho.mp hD
      obtain ⟨v, hv, rfl⟩ := mem_defClauses.mp hE₀
      have memE : ∀ (w : Fin n → Bool) (l : Lit n),
          l ∈ (({z, a, b} : Finset (Fin n)).image fun i => (i, !w i)) ↔
            (l.1 = z ∨ l.1 = a ∨ l.1 = b) ∧ l.2 = !w l.1 := by
        intro w l
        rw [mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          simpa using hi
        · rintro ⟨h1, h2⟩
          exact ⟨l.1, by simpa using h1, Prod.ext rfl h2.symm⟩
      -- outside `V`, the two inputs read `0` in a clause that survives
      have hout : ∀ (w : Fin n → Bool) (x : Fin n), (x = a ∨ x = b) → x ∉ V →
          ¬ SatOut V (({z, a, b} : Finset (Fin n)).image fun i => (i, !w i)) → w x = false := by
        intro w x hx hxV hns
        by_contra hw
        exact hns ⟨(x, !w x), (memE w _).mpr ⟨Or.inr hx, rfl⟩, hxV, by simpa using hw⟩
      refine ⟨?_, fun l hl => (mem_filter.mp hl).2, Or.inr ⟨(z, !v z), ?_, ?_⟩⟩
      · rintro ⟨x, h1, h2⟩
        have e1 := ((memE v _).mp (mem_filter.mp h1).1).2
        have e2 := ((memE v _).mp (mem_filter.mp h2).1).2
        simp only at e1 e2
        rw [← e1] at e2
        exact Bool.noConfusion e2
      · exact mem_filter.mpr ⟨(memE v _).mpr ⟨Or.inl rfl, rfl⟩, hz⟩
      · intro G hG hzG
        rcases mem_union.mp (hΔ hG) with hG | hG
        · obtain ⟨G₀, hG₀, -, rfl⟩ := mem_rho.mp hG
          exact absurd ⟨G₀, hG₀, _, (mem_filter.mp hzG).1⟩ hocc
        · obtain ⟨G₀, hG₀, hsatG, rfl⟩ := mem_rho.mp hG
          obtain ⟨w, hw, rfl⟩ := mem_defClauses.mp hG₀
          have hwz : (!(!v z)) = !w z := ((memE w _).mp (mem_filter.mp hzG).1).2
          have hne : g (v a) (v b) ≠ g (w a) (w b) := by
            revert hv hw hwz
            cases v z <;> cases w z <;> cases g (v a) (v b) <;> cases g (w a) (w b) <;> simp
          -- an input `x ∈ {a, b}` on which `v` and `w` differ
          have hdiff : ∃ x, (x = a ∨ x = b) ∧ v x ≠ w x := by
            by_contra hc
            push Not at hc
            rw [hc a (Or.inl rfl), hc b (Or.inr rfl)] at hne
            exact hne rfl
          obtain ⟨x, hx, hvw⟩ := hdiff
          have hxz : x ≠ z := by
            rcases hx with rfl | rfl
            · exact ha
            · exact hb
          have hxV : x ∈ V := by
            by_contra hxV
            exact hvw ((hout v x hx hxV hsat).trans (hout w x hx hxV hsatG).symm)
          refine taut_iff.mpr ⟨(x, !v x), mem_union_left _ (mem_erase.mpr ⟨?_, mem_filter.mpr
            ⟨(memE v _).mpr ⟨Or.inr hx, rfl⟩, hxV⟩⟩), mem_union_right _ (mem_erase.mpr
            ⟨?_, mem_filter.mpr ⟨(memE w _).mpr ⟨Or.inr hx, ?_⟩, hxV⟩⟩)⟩
          · exact fun e => hxz (congrArg Prod.fst e)
          · exact fun e => hxz (congrArg Prod.fst e)
          · show (!(!v x)) = !w x
            revert hvw
            cases v x <;> cases w x <;> simp)
  rw [← rho_union] at hE
  refine ⟨E, hE, ?_⟩
  rw [hl]
  exact (card_image_le.trans (card_filter_le _ _)).trans (card_defClauses_le z a b g)

/-- **In-place ER with pool `X ⊆ V` is replayed, under the restriction to `V`, by RUP additions,
blocked-clause additions and deletions on the variables `V`**, with at most as many steps. -/
theorem run_of_inPlaceER {X : Finset (Fin n)} (hXV : X ⊆ V) {F Γ : CNF n} {k : ℕ}
    (h : InPlaceER X F Γ k) :
    ∃ E, Run (Step .BC) (fun x => x ∈ V) (rho V F) E (rho V Γ) ∧ E.length ≤ k := by
  induction h with
  | start => exact ⟨[], rfl, le_rfl⟩
  | res _ hres ih =>
    obtain ⟨E, hE, hl⟩ := ih
    obtain ⟨E', hE', hl'⟩ := rho_res (V := V) hres
    exact ⟨E ++ E', run_append hE hE', by rw [List.length_append]; omega⟩
  | del C _ hC ih =>
    obtain ⟨E, hE, hl⟩ := ih
    obtain ⟨E', hE', hl'⟩ := rho_erase (I := Step .BC) (W := fun x => x ∈ V) (V := V) hC
    exact ⟨E ++ E', run_append hE hE', by rw [List.length_append]; omega⟩
  | define z a b g _ hz ha hb hocc ih =>
    obtain ⟨E, hE, hl⟩ := ih
    obtain ⟨E', hE', hl'⟩ := rho_define (V := V) (g := g) (hXV hz) ha hb hocc
    exact ⟨E ++ E', run_append hE hE', by rw [List.length_append]; omega⟩

end Redundancy.SpareElimination
