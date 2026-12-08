import PaperDefinitions

/-!
# Evacuating and restoring a variable inside DRAT⁻

DRAT⁻ segments between clause sets (`Reach`); evacuating `x`, that is `Γ ↦ DP_x(Γ)`, by adding the
resolvents on `x` and deleting the clauses of `x` (`reach_evacuate`); restoring it by adding back
the blocked clauses and then the clauses that are RAT on `x̄` (`reach_restore`); moving the clauses
of an evacuated variable to another variable (`reach_migrate`). Serves the supporting statements
on hosted extended resolution (not in the paper).
-/

namespace Redundancy

namespace Hosting

open Redundancy Finset

variable {n : ℕ}

@[simp] theorem neg_neg (l : Lit n) : l.neg.neg = l := by
  rcases l with ⟨x, b⟩; simp [Lit.neg]

@[simp] theorem neg_fst (l : Lit n) : l.neg.1 = l.1 := rfl

@[simp] theorem neg_snd (l : Lit n) : l.neg.2 = !l.2 := rfl

theorem neg_ne (l : Lit n) : l.neg ≠ l := by
  rcases l with ⟨x, b⟩; cases b <;> simp [Lit.neg]

theorem mem_clauseVars {C : Clause n} {x : Fin n} :
    x ∈ clauseVars C ↔ ∃ b, (x, b) ∈ C := by
  unfold clauseVars
  constructor
  · intro h
    obtain ⟨⟨y, b⟩, hl, rfl⟩ := mem_image.mp h
    exact ⟨b, hl⟩
  · rintro ⟨b, hb⟩
    exact mem_image.mpr ⟨(x, b), hb, rfl⟩

theorem fst_mem_clauseVars {C : Clause n} {l : Lit n} (h : l ∈ C) : l.1 ∈ clauseVars C :=
  mem_clauseVars.mpr ⟨l.2, by simpa using h⟩

theorem not_taut_of_subset {C D : Clause n} (h : C ⊆ D) (hD : ¬ Taut D) : ¬ Taut C :=
  fun ⟨x, h1, h2⟩ => hD ⟨x, h h1, h h2⟩

theorem unitRes_mono {Γ Γ' : CNF n} (hs : Γ ⊆ Γ') {C : Clause n} (h : UnitRes Γ C) :
    UnitRes Γ' C := by
  induction h with
  | ax hC => exact .ax (hs hC)
  | res p _ _ hp ih1 ih2 => exact .res p ih1 ih2 hp

theorem rup_mono {Γ Γ' : CNF n} (hs : Γ ⊆ Γ') {C : Clause n} (h : RUP Γ C) : RUP Γ' C :=
  unitRes_mono (union_subset_union hs (subset_refl _)) h

theorem unitRes_sdiff {Γ : CNF n} {C : Clause n} (hC : UnitRes Γ C) (S : Finset (Lit n))
    (hS : ∀ l ∈ S, UnitRes Γ {l.neg}) : UnitRes Γ (C \ S) := by
  induction S using Finset.induction_on with
  | empty => simpa using hC
  | insert a S ha ih =>
    have ih' := ih fun l hl => hS l (mem_insert_of_mem hl)
    have he : C \ insert a S = (C \ S).erase a := by
      ext l; simp [mem_sdiff, mem_erase, mem_insert]; tauto
    rw [he]
    by_cases hm : a ∈ C \ S
    · have := UnitRes.res a.neg (hS a (mem_insert_self a S)) ih' (by rw [neg_neg]; exact hm)
      rwa [neg_neg] at this
    · rwa [erase_eq_of_notMem hm]

/-- A clause that contains a present clause is RUP. -/
theorem rup_of_subset {Γ : CNF n} {C D : Clause n} (hD : D ∈ Γ) (hsub : D ⊆ C) : RUP Γ C := by
  unfold RUP UP
  have h := unitRes_sdiff (UnitRes.ax (Γ := Γ ∪ C.image fun l => {l.neg}) (mem_union_left _ hD))
    D fun l hl => .ax (mem_union_right _ (mem_image.mpr ⟨l, hsub hl, rfl⟩))
  simpa using h

/-- A clause that contains a resolvent of two present clauses is RUP. -/
theorem rup_of_res {Γ : CNF n} {C B₀ B₁ : Clause n} {p : Lit n} (h₀ : B₀ ∈ Γ) (h₁ : B₁ ∈ Γ)
    (hp : p ∈ B₀) (hq : p.neg ∈ B₁) (s₀ : B₀.erase p ⊆ C) (s₁ : B₁.erase p.neg ⊆ C) :
    RUP Γ C := by
  unfold RUP UP
  set G := Γ ∪ C.image fun l => {l.neg}
  have hu : ∀ l ∈ C, UnitRes G {l.neg} := fun l hl =>
    .ax (mem_union_right _ (mem_image.mpr ⟨l, hl, rfl⟩))
  have k₀ := unitRes_sdiff (UnitRes.ax (Γ := G) (mem_union_left _ h₀)) (B₀.erase p)
    fun l hl => hu l (s₀ hl)
  have k₁ := unitRes_sdiff (UnitRes.ax (Γ := G) (mem_union_left _ h₁)) (B₁.erase p.neg)
    fun l hl => hu l (s₁ hl)
  have e₀ : B₀ \ B₀.erase p = {p} := by
    ext l; simp only [mem_sdiff, mem_erase, mem_singleton]; constructor
    · rintro ⟨h1, h2⟩; by_contra hne; exact h2 ⟨hne, h1⟩
    · rintro rfl; exact ⟨hp, fun h => h.1 rfl⟩
  have e₁ : B₁ \ B₁.erase p.neg = {p.neg} := by
    ext l; simp only [mem_sdiff, mem_erase, mem_singleton]; constructor
    · rintro ⟨h1, h2⟩; by_contra hne; exact h2 ⟨hne, h1⟩
    · rintro rfl; exact ⟨hq, fun h => h.1 rfl⟩
  rw [e₀] at k₀; rw [e₁] at k₁
  have := UnitRes.res p k₀ k₁ (mem_singleton_self _)
  simpa using this

/-- A DRAT⁻ segment of `k` steps from `Γ` to `Δ`, newest step last: additions are checked by
`Step .RAT` (RUP or RAT) against the current set and use only variables of `F`; any present
clause may be deleted. -/
inductive Reach (F : CNF n) (Γ : CNF n) : CNF n → ℕ → Prop where
  | refl : Reach F Γ Γ 0
  | add {Δ : CNF n} {k : ℕ} {C : Clause n} : Reach F Γ Δ k → ¬ Taut C →
      (∀ l ∈ C, Occurs F l.1) → Step .RAT Δ C → Reach F Γ (insert C Δ) (k + 1)
  | del {Δ : CNF n} {k : ℕ} {C : Clause n} : Reach F Γ Δ k → C ∈ Δ →
      Reach F Γ (Δ.erase C) (k + 1)

namespace Reach

variable {F : CNF n}

theorem trans {Γ Δ Θ : CNF n} {k j : ℕ} (h₁ : Reach F Γ Δ k) (h₂ : Reach F Δ Θ j) :
    Reach F Γ Θ (k + j) := by
  induction h₂ with
  | refl => exact h₁
  | add _ ht ho hs ih => exact .add ih ht ho hs
  | del _ hC ih => exact .del ih hC

/-- The segment, followed by a DRAT⁻ refutation from its end, is a refutation from its start. -/
theorem dRefutesFrom {Γ Δ : CNF n} {k : ℕ} (h : Reach F Γ Δ k) :
    ∀ E', DRefutesFrom .RAT F Δ E' → ∃ E, DRefutesFrom .RAT F Γ E ∧ E.length = k + E'.length := by
  induction h with
  | refl => exact fun E' hE => ⟨E', hE, by simp⟩
  | @add Δ k C _ ht ho hs ih =>
    intro E' hE
    obtain ⟨E, h1, h2⟩ := ih (.add C :: E') ⟨ht, ho, hs, hE⟩
    exact ⟨E, h1, by rw [h2]; simp; omega⟩
  | @del Δ k C _ hC ih =>
    intro E' hE
    obtain ⟨E, h1, h2⟩ := ih (.del C :: E') ⟨hC, hE⟩
    exact ⟨E, h1, by rw [h2]; simp; omega⟩

/-- **A segment from `F` to a set containing `⊥` is a DRAT⁻ refutation of the same length.** -/
theorem dRefutes {Δ : CNF n} {k : ℕ} (h : Reach F F Δ k) (he : (∅ : Clause n) ∈ Δ) :
    ∃ E, DRefutes .RAT F E ∧ E.length = k := by
  obtain ⟨E, h1, h2⟩ := h.dRefutesFrom [] he
  exact ⟨E, h1, by simpa using h2⟩

theorem cast {Γ Δ Δ' : CNF n} {k k' : ℕ} (h : Reach F Γ Δ k) (e : Δ = Δ') (e' : k = k') :
    Reach F Γ Δ' k' := e ▸ e' ▸ h

/-- Add a set of clauses one by one; each must be a legal addition after any subset of the
others. -/
theorem addSet (Δ S : CNF n)
    (hS : ∀ C ∈ S, ∀ T ⊆ S, C ∉ T →
      ¬ Taut C ∧ (∀ l ∈ C, Occurs F l.1) ∧ Step .RAT (Δ ∪ T) C) :
    Reach F Δ (Δ ∪ S) S.card := by
  induction S using Finset.induction_on with
  | empty => simpa using (Reach.refl : Reach F Δ Δ 0)
  | insert a S ha ih =>
    have ih' := ih fun C hC T hT hCT => hS C (mem_insert_of_mem hC) T
      (hT.trans (subset_insert _ _)) hCT
    obtain ⟨h1, h2, h3⟩ := hS a (mem_insert_self a S) S (subset_insert _ _) ha
    have := Reach.add ih' h1 h2 h3
    rw [card_insert_of_notMem ha]
    exact this.cast (by ext C; simp only [mem_union, mem_insert]; tauto) rfl

/-- Delete a set of present clauses one by one. -/
theorem delSet (Δ S : CNF n) (hS : S ⊆ Δ) : Reach F Δ (Δ \ S) S.card := by
  induction S using Finset.induction_on with
  | empty => simpa using (Reach.refl : Reach F Δ Δ 0)
  | insert a S ha ih =>
    have ih' := ih ((subset_insert _ _).trans hS)
    have hm : a ∈ Δ \ S := mem_sdiff.mpr ⟨hS (mem_insert_self a S), ha⟩
    have := Reach.del ih' hm
    rw [card_insert_of_notMem ha]
    exact this.cast (by ext C; simp only [mem_sdiff, mem_erase, mem_insert]; tauto) rfl

/-- Add a set of RUP clauses. -/
theorem addRup (Δ S : CNF n) (hocc : ∀ x, Occurs F x)
    (hS : ∀ C ∈ S, ¬ Taut C ∧ RUP Δ C) : Reach F Δ (Δ ∪ S) S.card :=
  addSet Δ S fun C hC _ _ _ =>
    ⟨(hS C hC).1, fun l _ => hocc l.1, .inl (rup_mono subset_union_left (hS C hC).2)⟩

end Reach

instance decTaut : DecidablePred (Taut (n := n)) := fun C => by
  unfold Taut; infer_instance

/-- The clauses containing `x` (either sign). -/
def xcl (Γ : CNF n) (x : Fin n) : CNF n := Γ.filter fun C => x ∈ clauseVars C

/-- The clauses containing the literal `x`. -/
def posCl (Γ : CNF n) (x : Fin n) : CNF n := Γ.filter fun C => (x, true) ∈ C

/-- The clauses containing the literal `x̄`. -/
def negCl (Γ : CNF n) (x : Fin n) : CNF n := Γ.filter fun C => (x, false) ∈ C

/-- The non-tautological resolvents on `x` of a clause of `P` and a clause of `N`. -/
def resPN (P N : CNF n) (x : Fin n) : CNF n :=
  ((P ×ˢ N).image fun q => q.1.erase (x, true) ∪ q.2.erase (x, false)).filter fun C => ¬ Taut C

/-- The non-tautological resolvents of `Γ` on `x`. -/
def resolvents (Γ : CNF n) (x : Fin n) : CNF n := resPN (posCl Γ x) (negCl Γ x) x

/-- **`DP_x(Γ)`**: the clauses without `x`, and the non-tautological resolvents on `x`. -/
def dp (Γ : CNF n) (x : Fin n) : CNF n :=
  Γ.filter (fun C => x ∉ clauseVars C) ∪ Hosting.resolvents Γ x

theorem mem_resPN {P N : CNF n} {x : Fin n} {C : Clause n} :
    C ∈ resPN P N x ↔ ¬ Taut C ∧ ∃ A ∈ P, ∃ B ∈ N, C = A.erase (x, true) ∪ B.erase (x, false) := by
  unfold resPN
  simp only [mem_filter, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨A, B, ⟨hA, hB⟩, rfl⟩, ht⟩; exact ⟨ht, A, hA, B, hB, rfl⟩
  · rintro ⟨ht, A, hA, B, hB, rfl⟩; exact ⟨⟨A, B, ⟨hA, hB⟩, rfl⟩, ht⟩

theorem card_resPN_le (P N : CNF n) (x : Fin n) : (resPN P N x).card ≤ P.card * N.card :=
  (card_filter_le _ _).trans (card_image_le.trans (by rw [card_product]))

/-- A resolvent avoids `x` when the premises are not tautologies. -/
theorem not_mem_vars_resPN {P N : CNF n} {x : Fin n}
    (hP : ∀ A ∈ P, (x, true) ∈ A ∧ ¬ Taut A) (hN : ∀ B ∈ N, (x, false) ∈ B ∧ ¬ Taut B)
    {C : Clause n} (hC : C ∈ resPN P N x) : x ∉ clauseVars C := by
  obtain ⟨_, A, hA, B, hB, rfl⟩ := mem_resPN.mp hC
  rw [mem_clauseVars]
  rintro ⟨b, hb⟩
  rcases mem_union.mp hb with h | h
  · obtain ⟨hne, hm⟩ := mem_erase.mp h
    cases b
    · exact (hP A hA).2 ⟨x, (hP A hA).1, hm⟩
    · exact hne rfl
  · obtain ⟨hne, hm⟩ := mem_erase.mp h
    cases b
    · exact hne rfl
    · exact (hN B hB).2 ⟨x, hm, (hN B hB).1⟩

theorem mem_xcl {Γ : CNF n} {x : Fin n} {C : Clause n} :
    C ∈ xcl Γ x ↔ C ∈ Γ ∧ x ∈ clauseVars C := mem_filter

theorem mem_dp {Γ : CNF n} {x : Fin n} {C : Clause n} :
    C ∈ dp Γ x ↔ (C ∈ Γ ∧ x ∉ clauseVars C) ∨ C ∈ Hosting.resolvents Γ x := by
  unfold dp; rw [mem_union, mem_filter]

theorem posCl_spec {Γ : CNF n} {x : Fin n} (hT : ∀ C ∈ Γ, x ∈ clauseVars C → ¬ Taut C) :
    ∀ A ∈ posCl Γ x, (x, true) ∈ A ∧ ¬ Taut A := fun A hA => by
  obtain ⟨h1, h2⟩ := mem_filter.mp hA
  exact ⟨h2, hT A h1 (fst_mem_clauseVars h2)⟩

theorem negCl_spec {Γ : CNF n} {x : Fin n} (hT : ∀ C ∈ Γ, x ∈ clauseVars C → ¬ Taut C) :
    ∀ B ∈ negCl Γ x, (x, false) ∈ B ∧ ¬ Taut B := fun B hB => by
  obtain ⟨h1, h2⟩ := mem_filter.mp hB
  exact ⟨h2, hT B h1 (fst_mem_clauseVars h2)⟩

theorem not_mem_vars_resolvents {Γ : CNF n} {x : Fin n}
    (hT : ∀ C ∈ Γ, x ∈ clauseVars C → ¬ Taut C) {C : Clause n} (hC : C ∈ Hosting.resolvents Γ x) :
    x ∉ clauseVars C := not_mem_vars_resPN (posCl_spec hT) (negCl_spec hT) hC

/-- Every resolvent is RUP. -/
theorem rup_resolvent {Γ : CNF n} {x : Fin n} {C : Clause n} (hC : C ∈ Hosting.resolvents Γ x) :
    RUP Γ C := by
  obtain ⟨_, A, hA, B, hB, rfl⟩ := mem_resPN.mp hC
  exact rup_of_res (p := (x, true)) (mem_filter.mp hA).1 (mem_filter.mp hB).1
    (mem_filter.mp hA).2 (mem_filter.mp hB).2 subset_union_left subset_union_right

theorem card_resolvents_le (Γ : CNF n) (x : Fin n) :
    (Hosting.resolvents Γ x).card ≤ (xcl Γ x).card * (xcl Γ x).card :=
  (card_resPN_le _ _ _).trans (Nat.mul_le_mul
    (card_le_card fun _ hC => mem_filter.mpr ⟨(mem_filter.mp hC).1,
      fst_mem_clauseVars (mem_filter.mp hC).2⟩)
    (card_le_card fun _ hC => mem_filter.mpr ⟨(mem_filter.mp hC).1,
      fst_mem_clauseVars (mem_filter.mp hC).2⟩))

/-- **Evacuate.** `Γ ⟶ DP_x(Γ)` in DRAT⁻: add the `|R|` non-tautological resolvents on `x`
(RUP), then delete the `|Γ_x|` clauses containing `x`. Only the clauses of `x` need be
non-tautological. Afterwards `x` occurs nowhere (`not_mem_vars_dp`). -/
theorem reach_evacuate {F : CNF n} (hocc : ∀ x, Occurs F x) (Γ : CNF n) (x : Fin n)
    (hT : ∀ C ∈ Γ, x ∈ clauseVars C → ¬ Taut C) :
    Reach F Γ (dp Γ x) ((Hosting.resolvents Γ x).card + (xcl Γ x).card) := by
  have h1 := Reach.addRup (F := F) Γ (Hosting.resolvents Γ x) hocc fun C hC =>
    ⟨(mem_resPN.mp hC).1, rup_resolvent hC⟩
  have h2 := Reach.delSet (F := F) (Γ ∪ Hosting.resolvents Γ x) (xcl Γ x)
    ((filter_subset _ _).trans subset_union_left)
  refine (h1.trans h2).cast ?_ rfl
  ext C
  rw [mem_sdiff, mem_union, mem_xcl, mem_dp]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact .inl ⟨h, fun hx => h' ⟨h, hx⟩⟩
    · exact .inr h
  · rintro (⟨h, hx⟩ | h)
    · exact ⟨.inl h, fun h' => hx h'.2⟩
    · exact ⟨.inr h, fun h' => not_mem_vars_resolvents hT h h'.2⟩

theorem not_mem_vars_dp {Γ : CNF n} {x : Fin n} (hT : ∀ C ∈ Γ, x ∈ clauseVars C → ¬ Taut C) :
    ∀ C ∈ dp Γ x, x ∉ clauseVars C := fun C hC => by
  rcases mem_dp.mp hC with ⟨_, h⟩ | h
  · exact h
  · exact not_mem_vars_resolvents hT h

/-- **Restore.** If `x` occurs in no clause of `Δ` and `Δ` contains every non-tautological
resolvent on `x` of `P` (clauses with `x`) and `N` (clauses with `x̄`), then `P` can be added
(each blocked on `x`: no clause with `x̄` is present) and then `N` (each RAT on `x̄`: every
resolvent with a clause of `P` is a tautology or contains a clause of `Δ`), in `|P| + |N|`
steps. -/
theorem reach_restore {F : CNF n} (hocc : ∀ x, Occurs F x) (Δ P N : CNF n) (x : Fin n)
    (hP : ∀ A ∈ P, (x, true) ∈ A ∧ ¬ Taut A) (hN : ∀ B ∈ N, (x, false) ∈ B ∧ ¬ Taut B)
    (hΔ : ∀ C ∈ Δ, x ∉ clauseVars C) (hR : resPN P N x ⊆ Δ) :
    Reach F Δ (Δ ∪ P ∪ N) (P.card + N.card) := by
  have h1 := Reach.addSet (F := F) Δ P fun C hC T hT _ =>
    ⟨(hP C hC).2, fun l _ => hocc l.1, .inr ⟨(x, true), (hP C hC).1, fun D hD hneg => by
      exfalso
      rcases mem_union.mp hD with hD | hD
      · exact hΔ D hD (fst_mem_clauseVars hneg)
      · exact (hP D (hT hD)).2 ⟨x, (hP D (hT hD)).1, hneg⟩⟩⟩
  have h2 := Reach.addSet (F := F) (Δ ∪ P) N fun C hC T hT _ =>
    ⟨(hN C hC).2, fun l _ => hocc l.1, .inr ⟨(x, false), (hN C hC).1, fun D hD hneg => by
      change (x, true) ∈ D at hneg
      rcases mem_union.mp hD with hD | hD
      · rcases mem_union.mp hD with hD | hD
        · exact absurd (fst_mem_clauseVars hneg) (hΔ D hD)
        · by_cases ht : Taut (C.erase (x, false) ∪ D.erase (x, true))
          · exact .inl ht
          · refine .inr (rup_of_subset (D := D.erase (x, true) ∪ C.erase (x, false))
              (mem_union_left _ (mem_union_left _ (hR (mem_resPN.mpr ⟨?_, D, hD, C, hC, rfl⟩))))
              ?_)
            · rwa [union_comm]
            · exact union_subset subset_union_right
                ((erase_subset _ _).trans subset_union_left)
      · exact absurd ⟨x, hneg, (hN D (hT hD)).1⟩ (hN D (hT hD)).2⟩⟩
  exact h1.trans h2

theorem vars_union {A B : Clause n} {y : Fin n} (h : y ∈ clauseVars (A ∪ B)) :
    y ∈ clauseVars A ∨ y ∈ clauseVars B := by
  obtain ⟨b, hb⟩ := mem_clauseVars.mp h
  rcases mem_union.mp hb with h | h
  · exact .inl (mem_clauseVars.mpr ⟨b, h⟩)
  · exact .inr (mem_clauseVars.mpr ⟨b, h⟩)

theorem vars_erase {A : Clause n} {l : Lit n} {y : Fin n} (h : y ∈ clauseVars (A.erase l)) :
    y ∈ clauseVars A := by
  obtain ⟨b, hb⟩ := mem_clauseVars.mp h
  exact mem_clauseVars.mpr ⟨b, mem_of_mem_erase hb⟩

theorem posCl_xcl (Γ : CNF n) (x : Fin n) : posCl (xcl Γ x) x = posCl Γ x := by
  unfold posCl xcl; rw [filter_filter]
  exact filter_congr fun C _ => ⟨fun h => h.2, fun h => ⟨fst_mem_clauseVars h, h⟩⟩

theorem negCl_xcl (Γ : CNF n) (x : Fin n) : negCl (xcl Γ x) x = negCl Γ x := by
  unfold negCl xcl; rw [filter_filter]
  exact filter_congr fun C _ => ⟨fun h => h.2, fun h => ⟨fst_mem_clauseVars h, h⟩⟩

/-- The resolvents on `x` depend only on the clauses of `x`. -/
theorem resolvents_xcl (Γ : CNF n) (x : Fin n) : Hosting.resolvents (xcl Γ x) x =
    Hosting.resolvents Γ x := by
  unfold Hosting.resolvents; rw [posCl_xcl, negCl_xcl]

theorem taut_iff' {C : Clause n} : Taut C ↔ ∃ l ∈ C, l.neg ∈ C := by
  constructor
  · rintro ⟨x, h1, h2⟩; exact ⟨(x, true), h1, h2⟩
  · rintro ⟨⟨x, b⟩, h1, h2⟩
    cases b
    · exact ⟨x, h2, h1⟩
    · exact ⟨x, h1, h2⟩

theorem taut_insert {l : Lit n} {C : Clause n} (h : Taut (insert l C)) : l.neg ∈ C ∨ Taut C := by
  obtain ⟨m, hm, hm'⟩ := taut_iff'.mp h
  rcases mem_insert.mp hm with rfl | hm
  · rcases mem_insert.mp hm' with h' | h'
    · exact absurd h' (neg_ne _)
    · exact .inl h'
  · rcases mem_insert.mp hm' with h' | h'
    · exact .inl (by rw [← h', neg_neg]; exact hm)
    · exact .inr (taut_iff'.mpr ⟨m, hm, h'⟩)

theorem not_taut_singleton (l : Lit n) : ¬ Taut ({l} : Clause n) := fun h => by
  obtain ⟨m, hm, hm'⟩ := taut_iff'.mp h
  rw [mem_singleton] at hm hm'
  exact neg_ne m (hm'.trans hm.symm)

/-- Rename `z` to `y` in a clause. -/
def ren (z y : Fin n) (C : Clause n) : Clause n :=
  C.image fun l => if l.1 = z then (y, l.2) else l

theorem ren_of_not_mem {z y : Fin n} {C : Clause n} (h : z ∉ clauseVars C) : ren z y C = C := by
  unfold ren
  conv_rhs => rw [← image_id (s := C)]
  refine image_congr fun l hl => ?_
  have hz : l.1 ≠ z := fun e => h (e ▸ fst_mem_clauseVars (mem_coe.mp hl))
  simp only [id, if_neg hz]

theorem not_mem_vars_ren {z y : Fin n} (hyz : y ≠ z) (C : Clause n) :
    z ∉ clauseVars (ren z y C) := fun h => by
  obtain ⟨b, hb⟩ := mem_clauseVars.mp h
  obtain ⟨l, _, he⟩ := mem_image.mp hb
  split_ifs at he with hl
  · exact hyz (congrArg Prod.fst he)
  · exact hl (congrArg Prod.fst he)

/-- **Migration.** If `y ≠ z` occurs in no clause, the clauses of `z` move to `y` in DRAT⁻:
add `ȳ ∨ z` and `y ∨ z̄` (the definition `y ↔ z`; blocked), derive each `C[y/z]` (RUP, one
resolution), delete every clause of `z`. At most `2|Γ_z| + 4` steps. -/
theorem reach_migrate {F : CNF n} (hocc : ∀ x, Occurs F x) (Γ : CNF n) (z y : Fin n)
    (hyz : y ≠ z) (hy : ∀ C ∈ Γ, y ∉ clauseVars C) (hT : ∀ C ∈ Γ, z ∈ clauseVars C → ¬ Taut C) :
    ∃ k ≤ 2 * (xcl Γ z).card + 4, Reach F Γ (Γ.image (ren z y)) k := by
  set c₁ : Clause n := {(y, false), (z, true)}
  set c₂ : Clause n := {(y, true), (z, false)}
  have pair : ∀ {l m : Lit n}, l.neg ≠ m → ¬ Taut ({l, m} : Clause n) := fun h ht => by
    rcases taut_insert ht with h' | h'
    · exact h (mem_singleton.mp h')
    · exact not_taut_singleton _ h'
  have t₁ : ¬ Taut c₁ := pair fun h => hyz (congrArg Prod.fst h)
  have t₂ : ¬ Taut c₂ := pair fun h => hyz (congrArg Prod.fst h)
  have r₁ := Reach.add (F := F) (Reach.refl (Γ := Γ)) t₁ (fun l _ => hocc l.1)
    (.inr ⟨(y, false), mem_insert_self _ _, fun D hD hn =>
      absurd (fst_mem_clauseVars hn) (hy D hD)⟩)
  have r₂ := Reach.add (F := F) r₁ t₂ (fun l _ => hocc l.1)
    (.inr ⟨(y, true), mem_insert_self _ _, fun D hD hn => by
      change (y, false) ∈ D at hn
      rcases mem_insert.mp hD with rfl | hD
      · have hz1 : (z, true) ∈ c₁.erase (y, false) :=
          mem_erase.mpr ⟨fun h => hyz (congrArg Prod.fst h).symm, by simp [c₁]⟩
        have hz2 : (z, false) ∈ c₂.erase (y, true) :=
          mem_erase.mpr ⟨fun h => hyz (congrArg Prod.fst h).symm, by simp [c₂]⟩
        exact .inl (taut_iff'.mpr ⟨(z, true), mem_union_right _ hz1, mem_union_left _ hz2⟩)
      · exact absurd (fst_mem_clauseVars hn) (hy D hD)⟩)
  set Γ₁ := insert c₂ (insert c₁ Γ)
  set S := (xcl Γ z).image (ren z y)
  have r₃ := Reach.addRup (F := F) Γ₁ S hocc fun D hD => by
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    obtain ⟨hCΓ, hzC⟩ := mem_xcl.mp hC
    have hCt := hT C hCΓ hzC
    obtain ⟨b, hb⟩ := mem_clauseVars.mp hzC
    have only : ∀ l ∈ C, l.1 = z → l = (z, b) := by
      intro l hl hlz
      by_contra hne
      have h2 : l.2 = !b := by
        by_contra h3
        apply hne
        refine Prod.ext hlz ?_
        cases hb2 : l.2 <;> cases b <;> simp_all
      exact hCt (taut_iff'.mpr ⟨(z, b), hb, by
        rw [show Lit.neg (z, b) = l from Prod.ext hlz.symm h2.symm]; exact hl⟩)
    have hren : ren z y C = insert (y, b) (C.erase (z, b)) := by
      ext m
      simp only [ren, mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨l, hl, rfl⟩
        split_ifs with h1
        · rw [only l hl h1]; exact .inl rfl
        · exact .inr ⟨fun e => h1 (by rw [e]), hl⟩
      · rintro (rfl | ⟨hne, hm⟩)
        · exact ⟨(z, b), hb, by simp⟩
        · exact ⟨m, hm, by rw [if_neg fun e => hne (only m hm e)]⟩
    rw [hren]
    refine ⟨fun ht => ?_, ?_⟩
    · rcases taut_insert ht with h | h
      · exact hy C hCΓ (fst_mem_clauseVars (mem_of_mem_erase h))
      · exact not_taut_of_subset (erase_subset _ _) hCt h
    · refine rup_of_res (p := (z, b)) (B₁ := if b then c₂ else c₁) (mem_insert_of_mem
        (mem_insert_of_mem hCΓ)) ?_ hb ?_ (subset_insert _ _) ?_
      · cases b
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_self _ _
      · cases b <;> simp [c₁, c₂, Lit.neg]
      · intro l hl
        obtain ⟨hne, hl⟩ := mem_erase.mp hl
        refine mem_insert.mpr (.inl ?_)
        cases b <;> simp only [c₁, c₂, Bool.false_eq_true, if_true, if_false, mem_insert,
          mem_singleton] at hl <;> rcases hl with h | h <;> first | exact h | exact absurd h hne
  have hsub : xcl (Γ₁ ∪ S) z ⊆ insert c₂ (insert c₁ (xcl Γ z)) := by
    intro D hD
    obtain ⟨hD, hzD⟩ := mem_xcl.mp hD
    rcases mem_union.mp hD with hD | hD
    · rcases mem_insert.mp hD with rfl | hD
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hD with rfl | hD
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_xcl.mpr ⟨hD, hzD⟩))
    · obtain ⟨C, _, rfl⟩ := mem_image.mp hD
      exact absurd hzD (not_mem_vars_ren hyz C)
  have r₄ := Reach.delSet (F := F) (Γ₁ ∪ S) (xcl (Γ₁ ∪ S) z) (filter_subset _ _)
  refine ⟨_, ?_, ((r₂.trans r₃).trans r₄).cast ?_ rfl⟩
  · have h1 := card_le_card hsub
    have h2 : (insert c₂ (insert c₁ (xcl Γ z))).card ≤ (xcl Γ z).card + 2 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
    have h3 : S.card ≤ (xcl Γ z).card := card_image_le
    omega
  · ext D
    rw [mem_sdiff, mem_xcl, mem_image]
    constructor
    · rintro ⟨hD, hn⟩
      have hzD : z ∉ clauseVars D := fun h => hn ⟨hD, h⟩
      rcases mem_union.mp hD with hD | hD
      · rcases mem_insert.mp hD with rfl | hD
        · exact absurd (fst_mem_clauseVars (by simp [c₂] : (z, false) ∈ c₂)) hzD
        · rcases mem_insert.mp hD with rfl | hD
          · exact absurd (fst_mem_clauseVars (by simp [c₁] : (z, true) ∈ c₁)) hzD
          · exact ⟨D, hD, ren_of_not_mem hzD⟩
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
        exact ⟨C, (mem_xcl.mp hC).1, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      refine ⟨?_, fun h => not_mem_vars_ren hyz C h.2⟩
      by_cases hz : z ∈ clauseVars C
      · exact mem_union_right _ (mem_image_of_mem _ (mem_xcl.mpr ⟨hC, hz⟩))
      · rw [ren_of_not_mem hz]
        exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hC))

end Hosting

end Redundancy
