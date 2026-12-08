import Redundancy.Xor.InertSubstitutionsLinear

/-!
# The remainder of inert substitutions

Fake constants, the shadow on a member, and what the remainder statement contains. Used for Theorem
1.
-/

/-! ## Fake constants and the remainder

Fix a restriction `ρ`, a line `A` in the expansion family, and a witness `σ`.

* **Fake constants** (`fakeSubst σ F`). Every value `σ x = (y, f)` that reads a variable `y`
  set by the literals `F` is replaced by the constant that `F` gives it (`b ⊕ f` for
  `(y, b) ∈ F`). Constants stay constants, other literals stay.
  - `relRigidConclusion_of_fake`: for `F ⊆ A`, the rigidity conclusion for `fakeSubst σ F` gives it
    for `σ`.
* **Larger lines** (`RelRigidConclusion.of_superset`): the conclusion for a line `B ⊇ A`
  gives it for `A`. Contrapositively, a failure at `A` is a failure at every member `β ⊇ A`.
* **The shadow on a member** (`not_relRigidConclusion_fake_member`). If the conclusion fails
  for `(A, σ)`, it fails for `(β, σ.fake β)` for every member `β ⊇ A`. The new witness has an
  empty shadow on `supp β` (`xShadow_fake_eq_empty`) and moves at least the variables `σ`
  moves (`moved_subset_moved_fake`). Taking `β ⊇ A` to cover the near set `X` turns the
  shadow problem of into the following question. A witness that reads no variable of `X`
  fails rigidity at a line `β` of width `≤ |A| + |X|`; is it inert?
* **What the remainder contains.**

- `InertOutsideRemainder` is **not** proved.
- No counterexample is known. Every failure found or constructed in this section is an inert
  ruin, possibly up to fake constants on `A`. So its rarity is the probabilistic
  `NoInertRuin` statement, not a consequence of the deterministic system facts.
- The reduction from the remainder to `NoInertRuin` is incomplete. After `fake` on a member
  `β ⊇ X`, local freeness for `β` together with three literals just outside `X` is still
  needed. `relMem_extend_far_gen` gives it only at distance `42` from `Fix(β) ⊇ X`.
- Nothing here bounds systems with new variables, and nothing decides NP versus coNP. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fake constants -/

/-- A value that reads a variable set by `F` becomes the constant `F` gives it. -/
def fakeVal (F : Finset (Fin n × Bool)) : Bool ⊕ (Fin n × Bool) → Bool ⊕ (Fin n × Bool)
  | .inl c => .inl c
  | .inr p => if (p.1, true) ∈ F then .inl (!p.2) else if (p.1, false) ∈ F then .inl p.2
      else .inr p

/-- **Fake constants**: `σ` with every literal of a variable set by `F` replaced by its value. -/
def fakeSubst (σ : LitSubst n) (F : Finset (Fin n × Bool)) : LitSubst n :=
  fun x => fakeVal F (σ x)

/-- Fake constants keep every kill. -/
theorem kills_fake_of_kills {σ : LitSubst n} {F s : Finset (Fin n × Bool)} (h : σ.Kills s) :
    (fakeSubst σ F).Kills s := by
  obtain ⟨ib, hib, hk⟩ := h
  exact ⟨ib, hib, by simp [fakeSubst, hk, fakeVal]⟩

/-- **What fake constants drop from a pull-back lies in `F`**, unless they kill. -/
theorem pull_subset_fake_union {σ : LitSubst n} {F s : Finset (Fin n × Bool)}
    (h : ¬ (fakeSubst σ F).Kills s) : σ.pull s ⊆ (fakeSubst σ F).pull s ∪ F := by
  intro jb hjb
  obtain ⟨⟨x, b⟩, hib, hj⟩ := mem_biUnion.mp hjb
  cases hσ : σ x with
  | inl c => simp [hσ, LitSubst.litPull] at hj
  | inr p =>
    obtain ⟨y, f⟩ := p
    rw [hσ] at hj
    simp only [LitSubst.litPull, mem_singleton] at hj
    subst hj
    by_cases h1 : (y, true) ∈ F
    · have hfx : (fakeSubst σ F) x = .inl (!f) := by simp [fakeSubst, hσ, fakeVal, h1]
      have hne : ¬ ((!f) = !b) := fun he => h ⟨(x, b), hib, by rw [hfx, he]⟩
      have : (b ^^ f) = true := by cases f <;> cases b <;> simp_all
      rw [this]
      exact mem_union_right _ h1
    · by_cases h2 : (y, false) ∈ F
      · have hfx : (fakeSubst σ F) x = .inl f := by simp [fakeSubst, hσ, fakeVal, h1, h2]
        have hne : ¬ (f = !b) := fun he => h ⟨(x, b), hib, by rw [hfx, he]⟩
        have : (b ^^ f) = false := by cases f <;> cases b <;> simp_all
        rw [this]
        exact mem_union_right _ h2
      · have hfx : (fakeSubst σ F) x = .inr (y, f) := by
          simp [fakeSubst, hσ, fakeVal, h1, h2]
        exact mem_union_left _ (LitSubst.mem_pull hib hfx)

omit [DecidableEq ι] in
/-- **Fake constants on `A` do not create the conclusion.** For `F ⊆ A`, the conclusion for
`fakeSubst σ F` gives it for `σ`. -/
theorem relRigidConclusion_of_fake {T : ParityBoard n ι} {ρ A : Pattern n} {c k : ℕ}
    {σ : LitSubst n} {F : Finset (Fin n × Bool)} (hF : F ⊆ A.fixed)
    (h : RelRigidConclusion T ρ c k A (fakeSubst σ F)) : RelRigidConclusion T ρ c k A σ := by
  obtain ⟨Q, hQ, hK, β, hβ, hsub⟩ := h
  refine ⟨Q, hQ, fun hk => hK (kills_fake_of_kills hk), β, hβ, union_subset
    (subset_union_left.trans hsub) ?_⟩
  refine (pull_subset_fake_union hK).trans (union_subset (subset_union_right.trans hsub) ?_)
  exact hF.trans (subset_union_left.trans hsub)

/-! ### Larger lines and the shadow on a member -/

theorem pull_mono (σ : LitSubst n) {s s' : Finset (Fin n × Bool)} (h : s ⊆ s') :
    σ.pull s ⊆ σ.pull s' :=
  biUnion_subset_biUnion_of_subset_left _ h

omit [DecidableEq ι] in
/-- **The conclusion for a larger line gives it for a smaller one.** -/
theorem RelRigidConclusion.of_superset {T : ParityBoard n ι} {ρ A B : Pattern n} {c k : ℕ}
    {σ : LitSubst n} (hAB : A.fixed ⊆ B.fixed) (h : RelRigidConclusion T ρ c k B σ) :
    RelRigidConclusion T ρ c k A σ := by
  obtain ⟨Q, hQ, hK, β, hβ, hsub⟩ := h
  rcases mem_insert.mp hQ with rfl | hQ
  · refine ⟨A, mem_insert_self _ _, fun ⟨ib, hib, hk⟩ => hK ⟨ib, hAB hib, hk⟩, β, hβ, ?_⟩
    exact (union_subset_union hAB (pull_mono σ hAB)).trans hsub
  · exact ⟨Q, mem_insert_of_mem hQ, hK, β, hβ,
      (union_subset_union hAB subset_rfl).trans hsub⟩

/-- **Fake constants on a member remove its whole shadow.** -/
theorem xShadow_fake_eq_empty (σ : LitSubst n) (P : Pattern n) :
    xShadow (fakeSubst σ P.fixed) P.support = ∅ := by
  ext a
  simp only [mem_xShadow, Finset.notMem_empty, iff_false, not_not]
  simp only [fakeSubst]
  cases σ a with
  | inl c => simp [fakeVal, srcVar]
  | inr p =>
    obtain ⟨y, f⟩ := p
    by_cases h1 : (y, true) ∈ P.fixed
    · simp [fakeVal, h1, srcVar]
    · by_cases h2 : (y, false) ∈ P.fixed
      · simp [fakeVal, h1, h2, srcVar]
      · have hy : y ∉ P.support := by
          rw [Pattern.mem_support_iff]
          rintro ⟨b, hb⟩
          cases b <;> simp_all
        simp [fakeVal, h1, h2, srcVar, hy]

/-- **Fake constants move at least as much.** -/
theorem moved_subset_moved_fake (σ : LitSubst n) (F : Finset (Fin n × Bool)) :
    moved σ ⊆ moved (fakeSubst σ F) := by
  intro x hx
  simp only [moved, mem_filter, mem_univ, true_and] at hx ⊢
  intro hfx
  apply hx
  simp only [fakeSubst] at hfx
  cases hσ : σ x with
  | inl c => rw [hσ] at hfx; simp [fakeVal] at hfx
  | inr p =>
    rw [hσ] at hfx
    simp only [fakeVal] at hfx
    split_ifs at hfx
    simp_all

omit [DecidableEq ι] in
/-- **A failure at the line is a failure at every member above it, without shadow.** If the
conclusion fails for `(A, σ)`, then for every member `β ⊇ A` it fails for `(β, σ.fake β)`;
that witness reads no variable of `supp β` and moves every variable `σ` moves. -/
theorem not_relRigidConclusion_fake_member {T : ParityBoard n ι} {ρ A β : Pattern n} {c k : ℕ}
    {σ : LitSubst n} (hAβ : A.fixed ⊆ β.fixed) (h : ¬ RelRigidConclusion T ρ c k A σ) :
    ¬ RelRigidConclusion T ρ c k β (fakeSubst σ β.fixed) ∧
      xShadow (fakeSubst σ β.fixed) β.support = ∅ ∧ moved σ ⊆ moved (fakeSubst σ β.fixed) :=
  ⟨fun h' => h ((relRigidConclusion_of_fake subset_rfl h').of_superset hAβ),
    xShadow_fake_eq_empty σ β, moved_subset_moved_fake σ _⟩

/-! ### Violations inside a member -/

/-! ### Witnesses inert after fake constants -/

/-- Two substitutions that agree on the variables of `s` have the same pull-back and kills. -/
theorem pull_kills_congr {σ σ' : LitSubst n} {s : Finset (Fin n × Bool)}
    (h : ∀ ib ∈ s, σ' ib.1 = σ ib.1) : σ'.pull s = σ.pull s ∧ (σ'.Kills s ↔ σ.Kills s) := by
  refine ⟨biUnion_congr rfl fun ib hib => by rw [h ib hib], ?_⟩
  constructor
  · rintro ⟨ib, hib, hk⟩; exact ⟨ib, hib, by rw [← h ib hib, hk]⟩
  · rintro ⟨ib, hib, hk⟩; exact ⟨ib, hib, by rw [h ib hib, hk]⟩

end XorRigidity

end Redundancy
