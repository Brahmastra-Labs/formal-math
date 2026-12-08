import Redundancy.InPlace.UnitPropagation

/-!
# RAT steps by blocked clauses

A RAT step is replaced by blocked-clause steps, RUP steps and deletions, so DBC⁻ polynomially
simulates DRAT⁻ (`dbc_simulates_drat`). Serves Theorem 7(c) and Theorem 6.
-/

namespace Redundancy.SpareElimination

open Clausal Systems

variable {n : ℕ} {V : Fin n → Prop}


theorem bcCost_mono {n M M' : ℕ} (h : M ≤ M') : bcCost n M ≤ bcCost n M' := by
  unfold bcCost
  have := Nat.mul_le_mul_right (2 * n) h
  omega

/-- **One RAT step in DBC⁻.** -/
theorem bc_of_rat_step {Γ : CNF n} {C : Clause n} {p : Lit n} (hΓ : TautFree Γ)
    (hV : VarsIn V Γ) (hC : ¬ Taut C) (hCV : ∀ l ∈ C, V l.1) (h : RATon Γ C p) :
    ∃ E, Run (Step .BC) V Γ E (insert C Γ) ∧ E.length ≤ bcCost n Γ.card := by
  classical
  obtain ⟨hp, hrat⟩ := h
  have hpn : p.neg ∉ C := fun h' => hC (taut_iff.mpr ⟨p, hp, h'⟩)
  set C' := C.erase p with hC'
  set S := Γ.filter (fun D => p.neg ∈ D ∧ ¬ Taut (C' ∪ D.erase p.neg)) with hS
  let aux : Clause n → Finset (Clause n) := fun D =>
    insert (C' ∪ D.erase p.neg) ((C' \ D.erase p.neg).image fun c => insert c.neg D)
  set A := S.biUnion aux with hA
  have hSΓ : S ⊆ Γ := Finset.filter_subset _ _
  have memA : ∀ X ∈ A, ∃ D ∈ S, X = C' ∪ D.erase p.neg ∨
      ∃ c ∈ C', c ∉ D.erase p.neg ∧ X = insert c.neg D := by
    intro X hX
    obtain ⟨D, hD, hX⟩ := Finset.mem_biUnion.mp hX
    refine ⟨D, hD, ?_⟩
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact Or.inl rfl
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hX
      exact Or.inr ⟨c, (Finset.mem_sdiff.mp hc).1, (Finset.mem_sdiff.mp hc).2, rfl⟩
  have memS : ∀ D ∈ S, D ∈ Γ ∧ p.neg ∈ D ∧ ¬ Taut (C' ∪ D.erase p.neg) :=
    fun D hD => Finset.mem_filter.mp hD
  have hC'sub : C' ⊆ C := Finset.erase_subset _ _
  -- every auxiliary clause containing `p̄` has a tautological resolvent with `C`
  have hAt : ∀ X ∈ A, p.neg ∈ X → Taut (C' ∪ X.erase p.neg) := by
    intro X hX hpX
    obtain ⟨D, hD, rfl | ⟨c, hc, -, rfl⟩⟩ := memA X hX
    · rcases Finset.mem_union.mp hpX with h' | h'
      · exact absurd (hC'sub h') hpn
      · exact absurd h' (Finset.notMem_erase _ _)
    · refine taut_iff.mpr ⟨c, Finset.mem_union_left _ hc, Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨fun e => ?_, Finset.mem_insert_self _ _⟩)⟩
      exact (Finset.mem_erase.mp hc).1 (neg_inj e)
  have hAS : ∀ X ∈ A, X ∉ S := fun X hX hXS => (memS X hXS).2.2 (hAt X hX (memS X hXS).2.1)
  -- phase 1
  obtain ⟨E₁, hE₁, hl₁⟩ := run_adds_finset (I := Step .BC) (V := V) A Γ (by
    intro X hX Γ' hΓ' _
    obtain ⟨D, hD, rfl | ⟨c, hc, hcD, rfl⟩⟩ := memA X hX
    · obtain ⟨hDΓ, hpD, hnt⟩ := memS D hD
      refine ⟨hnt, fun l hl => ?_, Or.inl (rup_mono hΓ' (rup_iff.mpr fun b hb => ?_))⟩
      · rcases Finset.mem_union.mp hl with hl | hl
        · exact hCV l (hC'sub hl)
        · exact hV D hDΓ l (Finset.mem_of_mem_erase hl)
      · by_contra hc
        push Not at hc
        have hpb : p.neg ∈ b := hb.unit hDΓ fun l' h1 h2 =>
          hc l' (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, h1⟩))
        rcases hrat D hDΓ hpD with ht | hr
        · exact hnt ht
        · obtain ⟨l, hl, hlb⟩ := rup_iff.mp hr b hb
          rcases Finset.mem_union.mp hl with hl | hl
          · by_cases e : l = p
            · subst e
              exact hlb hpb
            · exact hlb (hc l (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hl⟩)))
          · exact hlb (hc l (Finset.mem_union_right _ hl))
    · obtain ⟨hDΓ, hpD, hnt⟩ := memS D hD
      have hcD' : c ∉ D := fun h' => hcD (Finset.mem_erase.mpr
        ⟨fun e => hpn (e ▸ hC'sub hc), h'⟩)
      refine ⟨not_taut_insert (hΓ D hDΓ) (by rwa [neg_neg]), fun l hl => ?_,
        Or.inl (rup_of_subset (hΓ' hDΓ) (Finset.subset_insert _ _))⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hCV c (hC'sub hc)
      · exact hV D hDΓ l hl)
  -- phase 2
  obtain ⟨E₂, hE₂, hl₂⟩ := run_dels_finset (I := Step .BC) (V := V) S (Γ ∪ A)
    (hSΓ.trans Finset.subset_union_left)
  -- phase 3
  have hE₃ : Run (Step .BC) V ((Γ ∪ A) \ S) [.add C] (insert C ((Γ ∪ A) \ S)) := by
    refine ⟨hC, hCV, Or.inr ⟨p, hp, fun G hG hpG => ?_⟩, rfl⟩
    obtain ⟨hG, hGS⟩ := Finset.mem_sdiff.mp hG
    rcases Finset.mem_union.mp hG with hG | hG
    · by_contra hnt
      exact hGS (Finset.mem_filter.mpr ⟨hG, hpG, hnt⟩)
    · exact hAt G hG hpG
  -- phase 4
  obtain ⟨E₄, hE₄, hl₄⟩ := run_adds_finset (I := Step .BC) (V := V) S
    (insert C ((Γ ∪ A) \ S)) (by
    intro D hD Γ' hΓ' _
    obtain ⟨hDΓ, hpD, hnt⟩ := memS D hD
    have hin : ∀ X ∈ A, X ∈ Γ' := fun X hX => hΓ' (Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hX, hAS X hX⟩))
    refine ⟨hΓ D hDΓ, hV D hDΓ, Or.inl (rup_iff.mpr fun b hb => ?_)⟩
    by_contra hc
    push Not at hc
    have hRA : C' ∪ D.erase p.neg ∈ A :=
      Finset.mem_biUnion.mpr ⟨D, hD, Finset.mem_insert_self _ _⟩
    refine hb.not_all_false (hin _ hRA) fun l hl => ?_
    rcases Finset.mem_union.mp hl with hl | hl
    · by_cases hlD : l ∈ D.erase p.neg
      · exact hc l (Finset.mem_of_mem_erase hlD)
      · have hWA : insert l.neg D ∈ A := Finset.mem_biUnion.mpr ⟨D, hD, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨l, Finset.mem_sdiff.mpr ⟨hl, hlD⟩, rfl⟩)⟩
        refine hb.unit (hin _ hWA) fun l' h1 h2 => ?_
        rcases Finset.mem_insert.mp h1 with e | h1
        · exact absurd e h2
        · exact hc l' h1
    · exact hc l (Finset.mem_of_mem_erase hl))
  -- phase 5
  obtain ⟨E₅, hE₅, hl₅⟩ := run_dels_finset (I := Step .BC) (V := V) (A \ insert C Γ)
    (insert C ((Γ ∪ A) \ S) ∪ S) (by
    intro X hX
    obtain ⟨hXA, -⟩ := Finset.mem_sdiff.mp hX
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hXA, hAS X hXA⟩)))
  have hfin : (insert C ((Γ ∪ A) \ S) ∪ S) \ (A \ insert C Γ) = insert C Γ := by
    ext X
    have h1 : X ∈ S → X ∈ Γ := fun h' => hSΓ h'
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
    tauto
  rw [hfin] at hE₅
  refine ⟨E₁ ++ (E₂ ++ ([.add C] ++ (E₄ ++ E₅))),
    run_append hE₁ (run_append hE₂ (run_append hE₃ (run_append hE₄ hE₅))), ?_⟩
  have hScard : S.card ≤ Γ.card := Finset.card_le_card hSΓ
  have hAcard : A.card ≤ S.card * (2 * n) := by
    refine Finset.card_biUnion_le.trans ?_
    have hs := Finset.sum_le_card_nsmul S (fun D => (aux D).card) (2 * n) ?_
    · rwa [smul_eq_mul] at hs
    intro D _
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 : ((C' \ D.erase p.neg).image fun c => insert c.neg D).card ≤ C'.card :=
      Finset.card_image_le.trans (Finset.card_le_card Finset.sdiff_subset)
    have h2 : C'.card + 1 = C.card := Finset.card_erase_add_one hp
    have h3 := card_clause_le C
    omega
  have h5 : (A \ insert C Γ).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
  have h6 : S.card * (2 * n) ≤ Γ.card * (2 * n) := Nat.mul_le_mul_right _ hScard
  simp only [List.length_append, List.length_cons, List.length_nil, bcCost]
  omega

/-- **DBC⁻ simulates DRAT⁻, run by run**, with `bcCost n (|Γ| + |E|)` steps for each step. -/
theorem bc_of_rat_run {Γ Γ' : CNF n} {E : List (DStep n)} (hΓ : TautFree Γ) (hV : VarsIn V Γ)
    (h : Run (Step .RAT) V Γ E Γ') :
    ∃ E', Run (Step .BC) V Γ E' Γ' ∧
      E'.length ≤ E.length * bcCost n (Γ.card + E.length) := by
  have key := sim (I := Step .RAT) (V := V) (I' := Step .BC) (V' := V) (fun Γ => Γ)
    (fun Γ => TautFree Γ ∧ VarsIn V Γ) (Γ.card + E.length) (bcCost n (Γ.card + E.length))
    (by
      rintro Δ C ⟨h1, h2⟩ hM hC hCV hI
      refine ⟨⟨h1.insert hC, h2.insert hCV⟩, ?_⟩
      rcases hI with hr | ⟨p, hp⟩
      · exact ⟨[.add C], ⟨hC, hCV, Or.inl hr, rfl⟩, by simp [bcCost]⟩
      · obtain ⟨E', hE', hl⟩ := bc_of_rat_step h1 h2 hC hCV hp
        exact ⟨E', hE', hl.trans (bcCost_mono hM.le)⟩)
    (by
      rintro Δ C ⟨h1, h2⟩ _ hC
      exact ⟨⟨fun D hD => h1 D (Finset.mem_of_mem_erase hD),
        fun D hD => h2 D (Finset.mem_of_mem_erase hD)⟩, [.del C], ⟨hC, rfl⟩, by simp [bcCost]⟩)
    E Γ Γ' ⟨hΓ, hV⟩ le_rfl h
  exact key.2

/-- **Buss and Thapen, Theorem 3.1: DBC⁻ simulates DRAT⁻.** A DRAT⁻ refutation of `F` with `k` steps
gives a
DBC⁻ refutation of `F` with at most `k · (2(|F| + k)(2n + 1) + 1)` steps. -/
theorem dbc_simulates_drat {F : CNF n} (hF : ∀ D ∈ F, ¬ Taut D) {E : List (DStep n)}
    (h : DRefutation .RAT F E) :
    ∃ E', DRefutation .BC F E' ∧ E'.length ≤ E.length * bcCost n (F.card + E.length) := by
  obtain ⟨Γ', hrun, he⟩ := (dRefutationOf_iff E F).mp h
  obtain ⟨E', hE', hl⟩ := bc_of_rat_run hF (varsIn_occurs F) hrun
  exact ⟨E', (dRefutationOf_iff E' F).mpr ⟨Γ', hE', he⟩, hl⟩

end Redundancy.SpareElimination
