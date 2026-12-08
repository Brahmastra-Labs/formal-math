import Redundancy.Spare.PermissiveStepsLowerBound
import Redundancy.Spare.OneSpareBoundedOccurrence
import Redundancy.InPlace.SpareElimination

/-!
# Eliminating one spare variable, strong form

Proposition 17 in the strong form: after the elimination of a spare variable `p` no line
contains `p`, every witness leaves `p` alone, and the same holds with the rule of Buss and
Thapen in the hypothesis and the conclusion.
-/

namespace Redundancy

namespace PermissiveSteps

open Clausal Systems Finset Redundancy Cnf KeepInput

open SpareVariable FreshProduct

variable {n : ℕ}

/-- The clause does not contain the variable `p`. -/
def PFree (p : Fin n) (C : Clause n) : Prop := ∀ l ∈ C, l.1 ≠ p

theorem substLit_self {p : Fin n} {τ : Subst n} (h : LeavesAlone p τ) :
    substLit τ (p, true) = .inr (p, true) := by
  simp [substLit, h.1]

theorem substLit_ne {p : Fin n} {τ : Subst n} (h : LeavesAlone p τ) {l q : Redundancy.Lit n}
    (hl : l.1 ≠ p) (e : substLit τ l = .inr q) : q.1 ≠ p := by
  intro hq
  unfold substLit at e
  rcases e' : τ l.1 with c | r
  · rw [e'] at e
    cases e
  · rw [e'] at e
    simp only [Sum.inr.injEq] at e
    subst e
    exact h.2 l.1 hl r.2 (by rw [e']; exact congrArg Sum.inr (Prod.ext hq rfl))

theorem falsifier_inr {G : Clause n} {y : Fin n} {r : Redundancy.Lit n} (h : falsifier G y = .inr
    r) :
    r = (y, true) := by
  unfold falsifier at h
  split_ifs at h
  exact (Sum.inr.inj h).symm

/-- `α_G ∘ τ` leaves `p` alone when `τ` does and `G` does not contain `p`. -/
theorem leavesAlone_comp {p : Fin n} {τ : Subst n} (h : LeavesAlone p τ) {G : Clause n}
    (hG : PFree p G) : LeavesAlone p (comp (falsifier G) τ) := by
  have hfp : falsifier G p = .inr (p, true) := by
    have h1 : (p, true) ∉ G := fun hm => hG _ hm rfl
    have h2 : (p, false) ∉ G := fun hm => hG _ hm rfl
    simp [falsifier, h1, h2]
  refine ⟨?_, fun x hx c => ?_⟩
  · simp [comp, h.1, substLit, hfp]
  · unfold comp
    rcases e : τ x with c' | r
    · simp
    · simp only
      have hr : r.1 ≠ p := by
        intro hr
        apply h.2 x hx r.2
        rw [e]
        congr 1
        exact Prod.ext hr rfl
      unfold substLit
      rcases e' : falsifier G r.1 with d | s
      · simp
      · have := falsifier_inr e'
        subst this
        intro h'
        exact hr (congrArg Prod.fst (Sum.inr.inj h'))

theorem hW_pfree (p : Fin n) : ∀ (τ : Subst n) (G : Clause n), LeavesAlone p τ → PFree p G →
    ¬ Taut G → LeavesAlone p (comp (falsifier G) τ) :=
  fun _ _ h hG _ => leavesAlone_comp h hG

theorem hline_pfree (p : Fin n) : ∀ (τ : Subst n) (C : Clause n), LeavesAlone p τ → PFree p C →
    ¬ Taut C → ∀ m ∈ substClause (comp (falsifier C) τ) C, PFree p (insert m.neg C) := by
  intro τ C h hC _ m hm l hl
  rcases mem_insert.mp hl with rfl | hl
  · obtain ⟨l', hl', e⟩ := mem_substClause.mp hm
    exact substLit_ne (q := m) (leavesAlone_comp h hC) (hC l' hl') e
  · exact hC l hl

/-- `Γ` under `p := 0`: the clauses without `p̄`, with `p` erased. -/
def r0 (p : Fin n) (Γ : CNF n) : CNF n :=
  (Γ.filter fun D => (p, false) ∉ D).image fun D => D.erase (p, true)

theorem mem_r0 {p : Fin n} {Γ : CNF n} {E : Clause n} :
    E ∈ r0 p Γ ↔ ∃ D ∈ Γ, (p, false) ∉ D ∧ D.erase (p, true) = E := by
  simp [r0, and_assoc]

theorem r0_union (p : Fin n) (A B : CNF n) : r0 p (A ∪ B) = r0 p A ∪ r0 p B := by
  simp [r0, filter_union, image_union]

theorem pfree_erase {p : Fin n} {D : Clause n} (h : (p, false) ∉ D) :
    PFree p (D.erase (p, true)) := by
  intro l hl e
  obtain ⟨h1, h2⟩ := mem_erase.mp hl
  obtain ⟨x, b⟩ := l
  simp only at e
  subst e
  cases b
  · exact h h2
  · exact h1 rfl

theorem erase_of_pfree {p : Fin n} {D : Clause n} (h : PFree p D) : D.erase (p, true) = D :=
  erase_eq_of_notMem fun hm => h _ hm rfl

theorem r0_pfree {p : Fin n} {Γ : CNF n} (h : ∀ D ∈ Γ, PFree p D) : r0 p Γ = Γ := by
  ext E
  rw [mem_r0]
  constructor
  · rintro ⟨D, hD, -, rfl⟩
    rwa [erase_of_pfree (h D hD)]
  · intro hE
    exact ⟨E, hE, fun hm => h E hE _ hm rfl, erase_of_pfree (h E hE)⟩

theorem live_mono {b : Finset (Redundancy.Lit n)} {E D : Clause n} (hs : E ⊆ D) (h :
    SpareElimination.Live b E) :
    SpareElimination.Live b D := by
  rcases h with ⟨l, hl, hb⟩ | ⟨l, hl, l', hl', hne, h1, h2⟩
  · exact Or.inl ⟨l, hs hl, hb⟩
  · exact Or.inr ⟨l, hs hl, l', hs hl', hne, h1, h2⟩

/-- **Unit propagation survives the restriction `p := 0`.** -/
theorem upRefutes_r0 {p : Fin n} {Δ : CNF n} (h : UP Δ) : UP (r0 p Δ) := by
  classical
  rw [SpareElimination.upRefutes_iff] at h ⊢
  rintro ⟨b, hb⟩
  refine h ⟨insert (p, false) (b.filter fun l => l.1 ≠ p), ?_, fun D hD => ?_⟩
  · intro l hl hln
    rcases mem_insert.mp hl with rfl | hl
    · rcases mem_insert.mp hln with e | hln
      · simp [Lit.neg] at e
      · exact (mem_filter.mp hln).2 rfl
    · obtain ⟨hl, hlp⟩ := mem_filter.mp hl
      rcases mem_insert.mp hln with e | hln
      · exact hlp (by rw [← SpareElimination.neg_fst l, e])
      · exact hb.1 l hl (mem_filter.mp hln).1
  · by_cases hD' : (p, false) ∈ D
    · exact Or.inl ⟨(p, false), hD', mem_insert_self _ _⟩
    · have hE := hb.2 _ (mem_r0.mpr ⟨D, hD, hD', rfl⟩)
      refine live_mono (erase_subset _ _) (SpareElimination.live_congr (fun l hl => ⟨fun hlb => ?_,
        fun hlb => ?_⟩) hE)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hlb, pfree_erase hD' l hl⟩)
      · rcases mem_insert.mp hlb with e | hlb
        · exact absurd (by rw [← SpareElimination.neg_fst l, e]) (pfree_erase hD' l hl)
        · exact (mem_filter.mp hlb).1

theorem r0_units_negate {p : Fin n} {X : Clause n} (hX : (p, false) ∉ X) :
    r0 p (units (negate X)) ⊆ units (negate (X.erase (p, true))) := by
  intro E hE
  obtain ⟨D, hD, hDp, rfl⟩ := mem_r0.mp hE
  obtain ⟨y, hy, rfl⟩ := mem_units.mp hD
  have hy' := mem_negate.mp hy
  have hyt : y ≠ (p, true) := by
    rintro rfl
    exact hX (by simpa [Lit.neg] using hy')
  have hyf : y ≠ (p, false) := fun e => hDp (e ▸ mem_singleton_self _)
  rw [erase_eq_of_notMem (fun hm => hyt (mem_singleton.mp hm).symm)]
  refine mem_units.mpr ⟨y, mem_negate.mpr (mem_erase.mpr ⟨fun e => hyf ?_, hy'⟩), rfl⟩
  rw [← SpareElimination.neg_neg y, e]
  rfl

theorem rup_r0 {p : Fin n} {Γ : CNF n} {C : Clause n} (h : RUP Γ C) (hC : (p, false) ∉ C) :
    RUP (r0 p Γ) (C.erase (p, true)) := by
  have := upRefutes_r0 (p := p) h
  rw [r0_union, ← units_negate] at this
  rw [RUP, ← units_negate]
  exact this.mono (union_subset_union subset_rfl (r0_units_negate hC))

theorem substClause_erase {p : Fin n} {τ : Subst n} (h : LeavesAlone p τ) {D : Clause n}
    (hD : (p, false) ∉ D) :
    substClause τ (D.erase (p, true)) = (substClause τ D).erase (p, true) := by
  ext q
  rw [mem_erase, mem_substClause, mem_substClause]
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨hl1, hl2⟩ := mem_erase.mp hl
    have hlp : l.1 ≠ p := pfree_erase hD l hl
    exact ⟨fun hq => substLit_ne h hlp e (by rw [hq]), l, hl2, e⟩
  · rintro ⟨hq, l, hl, e⟩
    refine ⟨l, mem_erase.mpr ⟨fun hlp => hq ?_, hl⟩, e⟩
    rw [hlp, substLit_self h] at e
    exact (Sum.inr.inj e).symm

theorem neg_p_not_mem_substClause {p : Fin n} {τ : Subst n} (h : LeavesAlone p τ)
    {D : Clause n} (hD : (p, false) ∉ D) : (p, false) ∉ substClause τ D := by
  intro hm
  obtain ⟨l, hl, e⟩ := mem_substClause.mp hm
  by_cases hlp : l.1 = p
  · have hl' : l = (p, true) := by
      obtain ⟨x, b⟩ := l
      simp only at hlp
      subst hlp
      cases b
      · exact absurd hl hD
      · rfl
    rw [hl', substLit_self h] at e
    simp at e
  · exact substLit_ne h hlp e rfl

/-- **A permissive step whose witness leaves `p` alone survives `p := 0`.** -/
theorem sr_r0 {p : Fin n} {Γ : CNF n} {C : Clause n} {τ : Subst n} (hsr : PermissiveWitness Γ C τ)
    (h : LeavesAlone p τ) (hC : (p, false) ∉ C) : PermissiveWitness (r0 p Γ) (C.erase (p, true))
        τ := by
  intro D' hD'
  obtain ⟨D, hD, hDp, rfl⟩ : ∃ D ∈ insert C Γ, (p, false) ∉ D ∧ D.erase (p, true) = D' := by
    rcases mem_insert.mp hD' with rfl | hD'
    · exact ⟨C, mem_insert_self _ _, hC, rfl⟩
    · obtain ⟨D, hD, hDp, rfl⟩ := mem_r0.mp hD'
      exact ⟨D, mem_insert_of_mem hD, hDp, rfl⟩
  have hτD := neg_p_not_mem_substClause h hDp
  rcases hsr D hD with (⟨l, hl, e⟩ | ht) | hu
  · refine Or.inl (Or.inl ⟨l, mem_erase.mpr ⟨?_, hl⟩, e⟩)
    rintro rfl
    rw [substLit_self h] at e
    cases e
  · left; right
    rw [substClause_erase h hDp]
    obtain ⟨m, h1, h2⟩ := SpareElimination.taut_iff.mp ht
    refine SpareElimination.taut_iff.mpr ⟨m, mem_erase.mpr ⟨?_, h1⟩, mem_erase.mpr ⟨?_, h2⟩⟩
    · rintro rfl
      exact hτD h2
    · intro e
      have hm : m = (p, false) := by rw [← SpareElimination.neg_neg m, e]; rfl
      exact hτD (hm ▸ h1)
  · right
    have := upRefutes_r0 (p := p) hu
    rw [r0_union, r0_union] at this
    rw [substClause_erase h hDp]
    exact this.mono (union_subset_union (union_subset_union subset_rfl (r0_units_negate hC))
      (r0_units_negate hτD))

/-- **No line contains `p`.** A derivation that keeps a `p`-free input, by the permissive rule
with witnesses that leave `p` alone, becomes under `p := 0` one in which no added clause
contains `p`, with at most as many additions, reaching `r0 p Γ`. -/
theorem keep_r0 {p : Fin n} {line : Clause n → Prop} {F : CNF n} (hFp : ∀ D ∈ F, PFree p D)
    {Γ : CNF n} {k : ℕ} (h : Keep line (Perm (LeavesAlone p)) F Γ k) :
    ∃ k', k' ≤ k ∧ Keep (PFree p) (Perm (LeavesAlone p)) F (r0 p Γ) k' := by
  induction h with
  | start => exact ⟨0, le_rfl, by rw [r0_pfree hFp]; exact .start⟩
  | @add Γ k C _ ht _ hi ih =>
    obtain ⟨k', hk', hd⟩ := ih
    by_cases hC : (p, false) ∈ C
    · have e : r0 p (insert C Γ) = r0 p Γ := by
        unfold r0
        rw [filter_insert, if_neg (not_not.mpr hC)]
      exact ⟨k', by omega, by rw [e]; exact hd⟩
    · have e : r0 p (insert C Γ) = insert (C.erase (p, true)) (r0 p Γ) := by
        unfold r0
        rw [filter_insert, if_pos hC, image_insert]
      refine ⟨k' + 1, by omega, ?_⟩
      rw [e]
      refine .add hd (fun htC => ht (SpareElimination.taut_mono (erase_subset _ _) htC))
          (pfree_erase hC) ?_
      rcases hi with hr | ⟨τ, hτ, hsr⟩
      · exact Or.inl (rup_r0 hr hC)
      · exact Or.inr ⟨τ, hτ, sr_r0 hsr hτ hC⟩
  | @del Γ k C hd0 hCF ih =>
    obtain ⟨k', hk', hd⟩ := ih
    have hFΓ := hd0.base_subset
    by_cases hw : (p, false) ∈ C ∨ ∃ D ∈ Γ, D ≠ C ∧ (p, false) ∉ D ∧
        D.erase (p, true) = C.erase (p, true)
    · have e : r0 p (Γ.erase C) = r0 p Γ := by
        ext E
        rw [mem_r0, mem_r0]
        constructor
        · rintro ⟨D, hD, h1, h2⟩
          exact ⟨D, mem_of_mem_erase hD, h1, h2⟩
        · rintro ⟨D, hD, h1, rfl⟩
          by_cases hDC : D = C
          · subst hDC
            rcases hw with hw | ⟨D', hD', hne, h1', h2'⟩
            · exact absurd hw h1
            · exact ⟨D', mem_erase.mpr ⟨hne, hD'⟩, h1', h2'⟩
          · exact ⟨D, mem_erase.mpr ⟨hDC, hD⟩, h1, rfl⟩
      exact ⟨k', hk', by rw [e]; exact hd⟩
    · push Not at hw
      obtain ⟨hC, hw⟩ := hw
      have e : r0 p (Γ.erase C) = (r0 p Γ).erase (C.erase (p, true)) := by
        ext E
        rw [mem_erase, mem_r0, mem_r0]
        constructor
        · rintro ⟨D, hD, h1, rfl⟩
          obtain ⟨hDC, hD⟩ := mem_erase.mp hD
          exact ⟨fun e => hw D hD hDC h1 e, D, hD, h1, rfl⟩
        · rintro ⟨hne, D, hD, h1, rfl⟩
          refine ⟨D, mem_erase.mpr ⟨?_, hD⟩, h1, rfl⟩
          rintro rfl
          exact hne rfl
      refine ⟨k', hk', ?_⟩
      rw [e]
      refine .del _ hd fun hF => ?_
      have hpf := hFp _ hF
      refine hw _ (hFΓ hF) (fun e => hCF (e ▸ hF)) (fun hm => hpf _ hm rfl) ?_
      exact erase_of_pfree hpf

/-- **A `Keep` derivation by the permissive rule is a `DelKeep` derivation on faces**, with as
many additions. -/
theorem delKeep_of_keep {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {line : Clause n → Prop}
    {W : Subst n → Prop} {Γ : CNF n} {k : ℕ} (h : Keep line (Perm W) F Γ k) :
    (∀ C ∈ Γ, ¬ Taut C) ∧ ∃ L : List (Pattern n), L.length = k ∧
      DelKeep (fun _ _ => True) (pats F) (pats Γ) L := by
  induction h with
  | start => exact ⟨hF, [], rfl, .start⟩
  | @add Γ k C _ ht _ hi ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => ?_, patOf C ht :: L, by simp [hL], ?_⟩
    · rcases mem_insert.mp hD with rfl | hD
      exacts [ht, hΓ D hD]
    · rw [pats_insert_eq ht]
      rcases hi with hr | ⟨τ, -, hw⟩
      · refine .subst (LitSubst.id n) trivial hd (srCheck_id_of_rup ?_)
        rw [clauseOf_patOf C ht]
        exact hr
      · refine .subst (toLit τ) trivial hd (sr_bridge ?_)
        rw [clauseOf_patOf C ht]
        exact hw
  | @del Γ k C _ hC ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => hΓ D (mem_of_mem_erase hD), L, hL, ?_⟩
    by_cases ht : Taut C
    · rw [erase_eq_of_notMem (fun hm => hΓ C hm ht)]
      exact hd
    · have e := pats_erase_eq Γ (patOf C ht)
      rw [clauseOf_patOf C ht] at e
      rw [e]
      exact .del _ hd (not_mem_pats_patOf ht hC)

/-- **A derivation that keeps the input with a condition `ok` on the current set whenever a
clause is added** (for the bounded-occurrence form of Proposition 17). -/
inductive KeepOk (ok : CNF n → Prop) (I : CNF n → Clause n → Prop) (F : CNF n) :
    CNF n → ℕ → Prop where
  | start : KeepOk ok I F F 0
  | add {Γ : CNF n} {k : ℕ} {C : Clause n} : KeepOk ok I F Γ k → ok Γ → ¬ Taut C →
      I Γ C → KeepOk ok I F (insert C Γ) (k + 1)
  | del {Γ : CNF n} {k : ℕ} (C : Clause n) : KeepOk ok I F Γ k → C ∉ F →
      KeepOk ok I F (Γ.erase C) k

/-- The bounded-occurrence form on faces. -/
theorem delKeepFoot_of_keepOk {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {p : Fin n} {r : ℕ}
    {W : Subst n → Prop} {Γ : CNF n} {k : ℕ} (h : KeepOk (OccursAtMost p r) (Perm W) F Γ k) :
    (∀ C ∈ Γ, ¬ Taut C) ∧ ∃ L : List (Pattern n), L.length = k ∧
      DelKeepFoot (fun _ _ => True) (pats F) p r (pats Γ) L := by
  have hfoot : ∀ Γ : CNF n, OccursAtMost p r Γ → (foot p (pats Γ)).card ≤ r := by
    intro Γ hΓ
    refine le_trans (card_le_card_of_injOn clauseOf (fun Q hQ => ?_)
      clauseOf_injective.injOn) hΓ
    obtain ⟨hQ, hp⟩ := mem_filter.mp (mem_coe.mp hQ)
    obtain ⟨a, ha⟩ := (Q.mem_support_iff p).mp hp
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_pats.mp hQ, !a, ?_⟩)
    exact mem_clauseOf.mpr (by simpa [Redundancy.Lit.neg] using ha)
  induction h with
  | start => exact ⟨hF, [], rfl, .start⟩
  | @add Γ k C _ hok ht hi ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => ?_, patOf C ht :: L, by simp [hL], ?_⟩
    · rcases mem_insert.mp hD with rfl | hD
      exacts [ht, hΓ D hD]
    · rw [pats_insert_eq ht]
      rcases hi with hr | ⟨τ, -, hw⟩
      · refine .subst (LitSubst.id n) trivial hd (hfoot Γ hok) (srCheck_id_of_rup ?_)
        rw [clauseOf_patOf C ht]
        exact hr
      · refine .subst (toLit τ) trivial hd (hfoot Γ hok) (sr_bridge ?_)
        rw [clauseOf_patOf C ht]
        exact hw
  | @del Γ k C _ hC ih =>
    obtain ⟨hΓ, L, hL, hd⟩ := ih
    refine ⟨fun D hD => hΓ D (mem_of_mem_erase hD), L, hL, ?_⟩
    by_cases ht : Taut C
    · rw [erase_eq_of_notMem (fun hm => hΓ C hm ht)]
      exact hd
    · have e := pats_erase_eq Γ (patOf C ht)
      rw [clauseOf_patOf C ht] at e
      rw [e]
      exact .del _ hd (not_mem_pats_patOf ht hC)

theorem hbase_of {F : CNF n} {p : Fin n} (hp : ¬ Occurs F p) :
    ∀ P ∈ pats F, ∀ a, (p, a) ∉ P.fixed := fun P hP a ha =>
  hp ⟨_, mem_pats.mp hP, !a, mem_clauseOf.mpr (by simpa [Redundancy.Lit.neg] using ha)⟩

theorem pfree_of {F : CNF n} {p : Fin n} (hp : ¬ Occurs F p) : ∀ D ∈ F, PFree p D :=
  fun D hD l hl e => hp ⟨D, hD, l.2, by rw [← e]; exact hl⟩

/-- From the faces back to clauses, then `p := 0`. -/
theorem finish {F Γ : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (hΓ : ∀ C ∈ Γ, ¬ Taut C)
    {p : Fin n} (hp : ¬ Occurs F p) {K : Finset (Pattern n)} {L' : List (Pattern n)}
    (h1 : DelKeep (fun _ σ => LeavesAlone p (ofLit σ)) (pats F) K L')
    (h3 : ∀ Q, Q ∈ K ↔ InPhi p (pats Γ) Q) :
    ∃ s', s' ≤ L'.length ∧ Keep (PFree p) (Perm (LeavesAlone p)) F (SpareElimination.DP p Γ) s' :=
        by
  have hk := PermissiveSteps.keep_of_delKeep (W := LeavesAlone p) (fun _ _ hσ => hσ) h1
  rw [Systems.cnfOf_pats hF, cnfOf_eq_davisPutnam h3, Systems.cnfOf_pats hΓ] at hk
  obtain ⟨k', hk', hr⟩ := keep_r0 (pfree_of hp) hk
  rw [davisPutnam_eq, r0_pfree (SpareElimination.DP_free hΓ)] at hr
  exact ⟨k', hk', hr⟩

/-- **Proposition 17, strong form.** Let `p` not occur in `F`. A derivation from `F` that keeps
the input, by the permissive rule (any witnesses) or RUP, reaching `Γ` with `s` additions, gives
one that reaches exactly `DP_p(Γ)` with at most `4 s²` additions, **in which no added clause
contains `p`** and every witness leaves `p` alone. -/
theorem eliminate_strong {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {p : Fin n}
    (hp : ¬ Occurs F p) {Γ : CNF n} {s : ℕ}
    (h : Keep (fun _ => True) (Perm (fun _ => True)) F Γ s) :
    ∃ s', s' ≤ 4 * s ^ 2 ∧ Keep (PFree p) (Perm (LeavesAlone p)) F (SpareElimination.DP p Γ) s' :=
        by
  obtain ⟨hΓ, L, hL, hd⟩ := PermissiveSteps.delKeep_of_keep hF h
  obtain ⟨K, L', h1, h2, h3⟩ := eliminate_spare_variable (S := fun σ => LeavesAlone p (ofLit σ))
    (fun _ σ _ b => leavesAlone_tauW p b σ) (hbase_of hp) hd
  obtain ⟨s', hs', hr⟩ := finish hF hΓ hp h1 h3
  exact ⟨s', hs'.trans (hL ▸ h2), hr⟩

/-- **Proposition 17, strong form, bounded occurrence.** If at most `r` clauses of the current
set contain `p` whenever a clause is added, `(8r + 4) s` additions suffice. -/
theorem eliminate_strong_foot {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {p : Fin n}
    (hp : ¬ Occurs F p) {Γ : CNF n} {s r : ℕ}
    (h : KeepOk (OccursAtMost p r) (Perm (fun _ => True)) F Γ s) :
    ∃ s', s' ≤ (8 * r + 4) * s ∧ Keep (PFree p) (Perm (LeavesAlone p)) F (SpareElimination.DP p Γ)
        s' := by
  obtain ⟨hΓ, L, hL, hd⟩ := delKeepFoot_of_keepOk hF h
  obtain ⟨K, L', h1, h2, h3⟩ := eliminate_spare_variable_of_bounded_occurrence (S := fun σ =>
      LeavesAlone p (ofLit σ))
    (fun _ σ _ b => leavesAlone_tauW p b σ) (hbase_of hp) hd
  obtain ⟨s', hs', hr⟩ := finish hF hΓ hp h1 h3
  exact ⟨s', hs'.trans (hL ▸ h2), hr⟩

/-- **Proposition 17 with Buss and Thapen's rule throughout.** A DSR⁻ derivation from `F` (Buss and
Thapen's
rule or RUP) that keeps the input and reaches `Γ` with `s` additions gives a DSR⁻ derivation
that keeps the input, reaches exactly `DP_p(Γ)` with at most `(n + 1) · 4 s²` additions, in
which no added clause contains `p` and every witness leaves `p` alone. -/
theorem eliminate_strong_bt {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {p : Fin n}
    (hp : ¬ Occurs F p) {Γ : CNF n} {s : ℕ}
    (h : Keep (fun _ => True) (BussThapen (fun _ => True)) F Γ s) :
    ∃ s', s' ≤ (n + 1) * (4 * s ^ 2) ∧
      Keep (PFree p) (BussThapen (LeavesAlone p)) F (SpareElimination.DP p Γ) s' := by
  obtain ⟨s1, hs1, h1⟩ := eliminate_strong hF hp (h.mono (fun _ h => h) fun _ _ h => h.perm)
  obtain ⟨s2, hs2, h2⟩ := sim (hW_pfree p) (hline_pfree p) hF h1
  exact ⟨s2, hs2.trans (Nat.mul_le_mul_left _ hs1), h2⟩

end PermissiveSteps

end Redundancy
