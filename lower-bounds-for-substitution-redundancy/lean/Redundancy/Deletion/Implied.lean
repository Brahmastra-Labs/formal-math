import Redundancy.Deletion.EliminationLowerBound
import Redundancy.Systems.DeletionChecked
import Redundancy.Spare.OneSpare
import Redundancy.Deletion.KeepInput

/-!
# Deletion of implied clauses

Sound deletion disciplines (deleting a clause implied by unit propagation; variable elimination) and
the lower bound for refutations that delete only implied clauses (`impliedDeletion_lowerBound`).
Serves Theorem 3(b).
-/

/-! ## Sound deletion

`SDel D S base G a d`: from the family `base`, with `a` additions (sieve
steps and substitution-redundant lines with witnesses in `S`, checked against the current
family) and `d` erased faces, the current family is `G`. Every deletion step `G ↦ G'` must
satisfy the discipline `D G G'`.

* **The lower bound for `D1`.** `unitRefutable_pull`: unit propagation pulls back along a
  substitution once the pulled-back clauses are present as lemmas.
  `inputSubsumed_of_impliedDeletion`: a `D1`
  derivation is simulated by a `DelKeep` derivation (no clause of the base is ever erased) in
  which the erased faces are kept, at `≤ |base| + a + d + 1` additions per addition: before
  each substitution line `A, σ`, the lemmas `A ∨ σ(B)` are added as RUP lines, first for the
  present faces, then for the erased ones in reverse order of erasure, and erased again
  afterwards. **`impliedDeletion_lowerBound`**: `KeepLowerBound F b` gives
  `2^b ≤ 2 a (|F| + a + d + 1)` for every `D1` refutation. -/

namespace Redundancy

namespace ImpliedDeletion

open Finset DeletionLemmas DeletionLowerBound Cnf KeepInput

variable {n : ℕ}

/-! ### The disciplines -/

/-- A deletion discipline: which sub-families `G'` may replace the current family `G`. -/
abbrev Disc (n : ℕ) := Finset (Pattern n) → Finset (Pattern n) → Prop

/-- **Sound, equivalence-preserving deletion**: erase a face refuted by unit propagation from
the remaining faces. -/
def D1 : Disc n := fun G G' => ∃ P ∈ G, G' = G.erase P ∧ UnitRefutable (G.erase P) P.fixed

/-- **The side condition of variable elimination**: every resolvent on `x` is present, or
refuted by unit propagation from the faces that do not read `x`. -/
def ElimOK (G : Finset (Pattern n)) (x : Fin n) : Prop :=
  ∀ R ∈ resolvents G x, R ∈ G ∨ UnitRefutable (G.filter fun P => x ∉ P.support) R.fixed

/-- **Sound, satisfiability-preserving deletion**: `D1`, or eliminate a variable. -/
def D2 : Disc n := fun G G' =>
  D1 G G' ∨ ∃ x, G' = G.filter (fun P => x ∉ P.support) ∧ ElimOK G x

/-- **Arbitrary deletion.** -/
def D3 : Disc n := fun G G' => G' ⊆ G

theorem d1_le_d2 {G G' : Finset (Pattern n)} (h : D1 G G') : D2 G G' := Or.inl h

theorem d2_le_d3 {G G' : Finset (Pattern n)} (h : D2 G G') : D3 G G' := by
  rcases h with ⟨P, -, rfl, -⟩ | ⟨x, rfl, -⟩
  · exact erase_subset _ _
  · exact filter_subset _ _

/-- **A derivation with a deletion discipline.** `a` counts the additions, `d` the faces
erased. -/
inductive SDel (D : Disc n) (S : Pattern n → LitSubst n → Prop) (base : Finset (Pattern n)) :
    Finset (Pattern n) → ℕ → ℕ → Prop where
  | start : SDel D S base base 0 0
  | sieve {G : Finset (Pattern n)} {a d : ℕ} {A : Pattern n} : SDel D S base G a d →
      FamilySieveStep G A → SDel D S base (insert A G) (a + 1) d
  | subst {G : Finset (Pattern n)} {a d : ℕ} {A : Pattern n} (σ : LitSubst n) : S A σ →
      SDel D S base G a d → SRCheck G A σ → SDel D S base (insert A G) (a + 1) d
  | del {G G' : Finset (Pattern n)} {a d : ℕ} : SDel D S base G a d → D G G' →
      SDel D S base G' a (d + (G \ G').card)

variable {S : Pattern n → LitSubst n → Prop} {base : Finset (Pattern n)}

/-- Conversely, a `DelChecked` derivation is a `D3` derivation. -/
theorem SDel.of_delChecked {G : Finset (Pattern n)} {k : ℕ} (h : DelChecked S base G k) :
    ∃ a d, a + d ≤ k ∧ SDel D3 S base G a d := by
  induction h with
  | start => exact ⟨0, 0, le_rfl, .start⟩
  | sieve _ hs ih =>
    obtain ⟨a, d, hk, h'⟩ := ih
    exact ⟨a + 1, d, by omega, .sieve h' hs⟩
  | subst σ hσ _ hc ih =>
    obtain ⟨a, d, hk, h'⟩ := ih
    exact ⟨a + 1, d, by omega, .subst σ hσ h' hc⟩
  | @del G k P _ ih =>
    obtain ⟨a, d, hk, h'⟩ := ih
    refine ⟨a, d + (G \ G.erase P).card, ?_, .del h' (erase_subset _ _)⟩
    have : (G \ G.erase P).card ≤ 1 := by
      refine (card_le_card (fun Q hQ => ?_)).trans (card_singleton P).le
      rw [mem_sdiff, mem_erase] at hQ
      exact mem_singleton.mpr (by_contra fun hne => hQ.2 ⟨hne, hQ.1⟩)
    omega

/-- The faces present and the faces erased are at most the base and the additions. -/
theorem SDel.card_add_le {D : Disc n} (hD : ∀ G G', D G G' → G' ⊆ G) {G : Finset (Pattern n)}
    {a d : ℕ} (h : SDel D S base G a d) : G.card + d ≤ base.card + a := by
  induction h with
  | start => omega
  | @sieve G a d A _ _ ih => have := card_insert_le A G; omega
  | @subst G a d A _ _ _ _ ih => have := card_insert_le A G; omega
  | @del G G' a d _ hd ih =>
    have := card_sdiff_add_card_eq_card (hD _ _ hd)
    omega

/-! ### What sound deletion preserves -/

/-! ### Unit propagation pulled back along a substitution -/

theorem pull_mono (σ : LitSubst n) {s t : Finset (Fin n × Bool)} (h : s ⊆ t) :
    σ.pull s ⊆ σ.pull t := by
  unfold LitSubst.pull
  exact biUnion_subset_biUnion_of_subset_left _ h

theorem pull_insert (σ : LitSubst n) (ib : Fin n × Bool) (s : Finset (Fin n × Bool)) :
    σ.pull (insert ib s) = LitSubst.litPull (σ ib.1) ib.2 ∪ σ.pull s := by
  unfold LitSubst.pull
  rw [biUnion_insert]

/-- The lemma `t ∨ σ(B)` is available in `H`: `σ` satisfies `B`, or a face of `H` lies above
`t ∪ σ⁻¹B`, or that set is contradictory. -/
def Good (H : Finset (Pattern n)) (t : Finset (Fin n × Bool)) (σ : LitSubst n)
    (B : Pattern n) : Prop :=
  σ.Kills B.fixed ∨ (∃ C ∈ H, C.fixed ⊆ t ∪ σ.pull B.fixed) ∨
    ∃ i, (i, true) ∈ t ∪ σ.pull B.fixed ∧ (i, false) ∈ t ∪ σ.pull B.fixed

theorem Good.mono {H H' : Finset (Pattern n)} {t : Finset (Fin n × Bool)} {σ : LitSubst n}
    {B : Pattern n} (h : Good H t σ B) (hH : H ⊆ H') : Good H' t σ B := by
  rcases h with h | ⟨C, hC, hs⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨C, hH hC, hs⟩)
  · exact Or.inr (Or.inr h)

/-- A good face gives the check. -/
theorem Good.check {H : Finset (Pattern n)} {t : Finset (Fin n × Bool)} {σ : LitSubst n}
    {B : Pattern n} (h : Good H t σ B) :
    σ.Kills B.fixed ∨ UnitRefutable H (t ∪ σ.pull B.fixed) := by
  rcases h with h | ⟨C, hC, hs⟩ | ⟨i, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (.conflict hC hs)
  · exact Or.inr (.clash i h1 h2)

/-- **Unit propagation pulls back.** If every face of `F` has its lemma in `H`, a unit
refutation of `s` from `F` gives: `σ` satisfies the clause of `s`, or `t ∪ σ⁻¹s` is
unit-refutable from `H`. -/
theorem unitRefutable_pull {F H : Finset (Pattern n)} {t : Finset (Fin n × Bool)}
    {σ : LitSubst n} (hF : ∀ B ∈ F, Good H t σ B) {s : Finset (Fin n × Bool)}
    (h : UnitRefutable F s) : σ.Kills s ∨ UnitRefutable H (t ∪ σ.pull s) := by
  induction h with
  | @conflict s B hB hsub =>
    rcases hF B hB with ⟨ib, hib, hk⟩ | ⟨C, hC, hs⟩ | ⟨i, h1, h2⟩
    · exact Or.inl ⟨ib, hsub hib, hk⟩
    · exact Or.inr (.conflict hC (hs.trans (union_subset_union_right (pull_mono σ hsub))))
    · exact Or.inr (.clash i (union_subset_union_right (pull_mono σ hsub) h1)
        (union_subset_union_right (pull_mono σ hsub) h2))
  | @clash s i ht hf =>
    rcases hσ : σ i with c | ⟨j, e⟩
    · cases c
      · exact Or.inl ⟨(i, true), ht, by simpa using hσ⟩
      · exact Or.inl ⟨(i, false), hf, by simpa using hσ⟩
    · have key : ∀ b : Bool, (i, b) ∈ s → (j, b ^^ e) ∈ t ∪ σ.pull s := fun b hb =>
        mem_union_right _ (mem_biUnion.mpr ⟨(i, b), hb, by
          show (j, b ^^ e) ∈ LitSubst.litPull (σ i) b
          rw [hσ]; simp [LitSubst.litPull]⟩)
      have h1 := key true ht
      have h2 := key false hf
      cases e
      · exact Or.inr (.clash j (by simpa using h1) (by simpa using h2))
      · exact Or.inr (.clash j (by simpa using h2) (by simpa using h1))
  | @unit s B i b hB hsub _ ih =>
    rcases hσ : σ i with c | ⟨j, e⟩
    · -- `σ` gives `i` a constant: the pulled-back sets do not see `i`
      have hp : ∀ x : Bool, σ.pull (insert (i, x) s) = σ.pull s := fun x => by
        rw [pull_insert]
        show LitSubst.litPull (σ i) x ∪ σ.pull s = σ.pull s
        rw [hσ]; simp [LitSubst.litPull]
      rw [hp] at ih
      rcases hF B hB with ⟨ib, hib, hk⟩ | ⟨C, hC, hs⟩ | ⟨k, h1, h2⟩
      · rcases mem_insert.mp (hsub hib) with rfl | hib
        · rcases ih with ⟨ib', hib', hk'⟩ | ih
          · rcases mem_insert.mp hib' with rfl | hib'
            · simp only [hσ, Bool.not_not] at hk hk'
              rw [hk'] at hk
              cases b <;> simp at hk
            · exact Or.inl ⟨ib', hib', hk'⟩
          · exact Or.inr ih
        · exact Or.inl ⟨ib, hib, hk⟩
      · have := hs.trans (union_subset_union_right (pull_mono σ hsub))
        rw [hp] at this
        exact Or.inr (.conflict hC this)
      · have h1' := union_subset_union_right (s := t) (pull_mono σ hsub) h1
        have h2' := union_subset_union_right (s := t) (pull_mono σ hsub) h2
        rw [hp] at h1' h2'
        exact Or.inr (.clash k h1' h2')
    · -- `σ` sends `i` to a literal of `j`
      have hp : ∀ x : Bool, t ∪ σ.pull (insert (i, x) s) = insert (j, x ^^ e) (t ∪ σ.pull s) :=
        fun x => by
          rw [pull_insert]
          show t ∪ (LitSubst.litPull (σ i) x ∪ σ.pull s) = _
          rw [hσ]
          simp only [LitSubst.litPull]
          ext y
          simp only [mem_union, mem_insert, mem_singleton]
          tauto
      have hnk : ∀ x : Bool, σ.Kills (insert (i, x) s) → σ.Kills s := by
        rintro x ⟨ib, hib, hk⟩
        rcases mem_insert.mp hib with rfl | hib
        · simp [hσ] at hk
        · exact ⟨ib, hib, hk⟩
      have ih' : σ.Kills s ∨ UnitRefutable H (insert (j, !(b ^^ e)) (t ∪ σ.pull s)) := by
        rcases ih with ih | ih
        · exact Or.inl (hnk _ ih)
        · rw [hp] at ih
          have hb : ((!b) ^^ e) = !(b ^^ e) := by cases b <;> cases e <;> rfl
          rw [hb] at ih
          exact Or.inr ih
      rcases ih' with ih' | ih'
      · exact Or.inl ih'
      rcases hF B hB with hk | ⟨C, hC, hs⟩ | ⟨k, h1, h2⟩
      · obtain ⟨ib, hib, hk⟩ := hk
        exact Or.inl (hnk b ⟨ib, hsub hib, hk⟩)
      · have := hs.trans (union_subset_union_right (pull_mono σ hsub))
        rw [hp] at this
        exact Or.inr (.unit j (b ^^ e) hC this ih')
      · have h1' := union_subset_union_right (s := t) (pull_mono σ hsub) h1
        have h2' := union_subset_union_right (s := t) (pull_mono σ hsub) h2
        rw [hp] at h1' h2'
        rcases mem_insert.mp h1' with e1 | g1
        · rcases mem_insert.mp h2' with e2 | g2
          · have := (Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm
            simp at this
          · have hkj : k = j := (Prod.mk.inj e1).1
            have hbe : true = (b ^^ e) := (Prod.mk.inj e1).2
            subst hkj
            have hmem : (k, !(b ^^ e)) ∈ t ∪ σ.pull s := by rw [← hbe]; exact g2
            rw [insert_eq_of_mem hmem] at ih'
            exact Or.inr ih'
        · rcases mem_insert.mp h2' with e2 | g2
          · have hkj : k = j := (Prod.mk.inj e2).1
            have hbe : false = (b ^^ e) := (Prod.mk.inj e2).2
            subst hkj
            have hmem : (k, !(b ^^ e)) ∈ t ∪ σ.pull s := by rw [← hbe]; exact g1
            rw [insert_eq_of_mem hmem] at ih'
            exact Or.inr ih'
          · exact Or.inr (.clash k g1 g2)

/-! ### Lemmas for the erased faces -/

/-- **The erased faces, newest last.** Each is unit-refutable from the present faces and the
faces erased after it. -/
def Chain (G : Finset (Pattern n)) : List (Pattern n) → Prop
  | [] => True
  | P :: K => UnitRefutable (G ∪ K.toFinset) P.fixed ∧ Chain G K

theorem Chain.mono {G G' : Finset (Pattern n)} (hG : G ⊆ G') :
    ∀ {K : List (Pattern n)}, Chain G K → Chain G' K
  | [], _ => trivial
  | _ :: _, h => ⟨h.1.mono (union_subset_union_left hG), Chain.mono hG h.2⟩

theorem Chain.snoc {G G' : Finset (Pattern n)} {P : Pattern n} (hG : G ⊆ insert P G')
    (hP : UnitRefutable G' P.fixed) : ∀ {K : List (Pattern n)}, Chain G K → Chain G' (K ++ [P])
  | [], _ => ⟨hP.mono subset_union_left, trivial⟩
  | Q :: K, h => by
    show Chain G' (Q :: (K ++ [P]))
    refine ⟨h.1.mono fun R hR => ?_, Chain.snoc hG hP h.2⟩
    rw [List.toFinset_append, mem_union, mem_union]
    rcases mem_union.mp hR with hR | hR
    · rcases mem_insert.mp (hG hR) with rfl | hR
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inl hR
    · exact Or.inr (Or.inl hR)

/-- **One lemma.** If `σ` satisfies `B` or `t ∪ σ⁻¹B` is unit-refutable, at most one RUP line
makes `B` good. -/
theorem add_lemma (hS : ∀ A : Pattern n, S A (LitSubst.id n)) {H : Finset (Pattern n)}
    {L : List (Pattern n)} (h : DelKeep S base H L) {t : Finset (Fin n × Bool)}
    {σ : LitSubst n} {B : Pattern n}
    (hB : σ.Kills B.fixed ∨ UnitRefutable H (t ∪ σ.pull B.fixed)) :
    ∃ (H' : Finset (Pattern n)) (L' : List (Pattern n)), DelKeep S base H' L' ∧ H ⊆ H' ∧
      (∀ Q ∈ H', Q ∈ H ∨ t ⊆ Q.fixed) ∧ Good H' t σ B ∧ L'.length ≤ L.length + 1 := by
  rcases hB with hB | hB
  · exact ⟨H, L, h, subset_rfl, fun Q hQ => Or.inl hQ, Or.inl hB, by omega⟩
  by_cases hcl : ∃ i, (i, true) ∈ t ∪ σ.pull B.fixed ∧ (i, false) ∈ t ∪ σ.pull B.fixed
  · exact ⟨H, L, h, subset_rfl, fun Q hQ => Or.inl hQ, Or.inr (Or.inr hcl), by omega⟩
  · let C : Pattern n := ⟨t ∪ σ.pull B.fixed, fun i hi => hcl ⟨i, hi⟩⟩
    refine ⟨insert C H, C :: L,
      .subst (LitSubst.id n) (hS C) h (srCheck_of_unitRefutable hB _), subset_insert _ _,
      fun Q hQ => ?_, Or.inr (Or.inl ⟨C, mem_insert_self _ _, subset_rfl⟩), by simp⟩
    rcases mem_insert.mp hQ with rfl | hQ
    · exact Or.inr subset_union_left
    · exact Or.inl hQ

/-- **Lemmas for a set of faces whose checks hold.** -/
theorem lemmas_set (hS : ∀ A : Pattern n, S A (LitSubst.id n)) {t : Finset (Fin n × Bool)}
    {σ : LitSubst n} (T : Finset (Pattern n)) :
    ∀ {H : Finset (Pattern n)} {L : List (Pattern n)}, DelKeep S base H L →
      (∀ B ∈ T, σ.Kills B.fixed ∨ UnitRefutable H (t ∪ σ.pull B.fixed)) →
      ∃ (H' : Finset (Pattern n)) (L' : List (Pattern n)), DelKeep S base H' L' ∧ H ⊆ H' ∧
        (∀ Q ∈ H', Q ∈ H ∨ t ⊆ Q.fixed) ∧ (∀ B ∈ T, Good H' t σ B) ∧
        L'.length ≤ L.length + T.card := by
  induction T using Finset.induction_on with
  | empty => exact fun {H L} h _ => ⟨H, L, h, subset_rfl, fun Q hQ => Or.inl hQ, by simp, by simp⟩
  | insert B T hBT ih =>
    intro H L h hT
    obtain ⟨H₁, L₁, h₁, hs₁, hq₁, hg₁, hl₁⟩ := ih h fun B' hB' => hT B' (mem_insert_of_mem hB')
    obtain ⟨H₂, L₂, h₂, hs₂, hq₂, hg₂, hl₂⟩ := add_lemma hS h₁
      ((hT B (mem_insert_self _ _)).imp_right fun hu => hu.mono hs₁)
    refine ⟨H₂, L₂, h₂, hs₁.trans hs₂, fun Q hQ => ?_, fun B' hB' => ?_, ?_⟩
    · rcases hq₂ Q hQ with hQ | hQ
      · exact hq₁ Q hQ
      · exact Or.inr hQ
    · rcases mem_insert.mp hB' with rfl | hB'
      · exact hg₂
      · exact (hg₁ B' hB').mono hs₂
    · rw [card_insert_of_notMem hBT]; omega

/-- **Lemmas for the erased faces**, oldest erasure last. -/
theorem lemmas_chain (hS : ∀ A : Pattern n, S A (LitSubst.id n)) {t : Finset (Fin n × Bool)}
    {σ : LitSubst n} {G : Finset (Pattern n)} :
    ∀ (K : List (Pattern n)) {H : Finset (Pattern n)} {L : List (Pattern n)},
      DelKeep S base H L → (∀ B ∈ G, Good H t σ B) → Chain G K →
      ∃ (H' : Finset (Pattern n)) (L' : List (Pattern n)), DelKeep S base H' L' ∧ H ⊆ H' ∧
        (∀ Q ∈ H', Q ∈ H ∨ t ⊆ Q.fixed) ∧ (∀ B ∈ G ∪ K.toFinset, Good H' t σ B) ∧
        L'.length ≤ L.length + K.length
  | [], H, L, h, hG, _ =>
    ⟨H, L, h, subset_rfl, fun Q hQ => Or.inl hQ, fun B hB => hG B (by simpa using hB), by simp⟩
  | P :: K, H, L, h, hG, hK => by
    obtain ⟨H₁, L₁, h₁, hs₁, hq₁, hg₁, hl₁⟩ := lemmas_chain hS K h hG hK.2
    obtain ⟨H₂, L₂, h₂, hs₂, hq₂, hg₂, hl₂⟩ := add_lemma hS h₁ (unitRefutable_pull hg₁ hK.1)
    refine ⟨H₂, L₂, h₂, hs₁.trans hs₂, fun Q hQ => ?_, fun B hB => ?_, ?_⟩
    · rcases hq₂ Q hQ with hQ | hQ
      · exact hq₁ Q hQ
      · exact Or.inr hQ
    · rw [List.toFinset_cons, union_insert, mem_insert] at hB
      rcases hB with rfl | hB
      · exact hg₂
      · exact (hg₁ B hB).mono hs₂
    · simp only [List.length_cons]; omega

/-! ### The simulation and the lower bound -/

/-- **`D1` inside the system that keeps the input.** The erased faces `K` are kept; the
simulation makes at most `|base| + a + d + 1` additions for each addition. -/
theorem inputSubsumed_of_impliedDeletion (hS : ∀ A : Pattern n,
    S A (LitSubst.id n)) {G : Finset (Pattern n)}
    {a d : ℕ} (h : SDel D1 S base G a d) :
    ∃ (K L : List (Pattern n)), DelKeep S base (G ∪ K.toFinset) L ∧ Chain G K ∧
      K.length ≤ d ∧ G.card ≤ base.card + a ∧ L.length ≤ a * (base.card + a + d + 1) := by
  induction h with
  | start => exact ⟨[], [], by simpa using DelKeep.start, trivial, le_rfl, by omega, by simp⟩
  | @sieve G a d A _ hs ih =>
    obtain ⟨K, L, hd, hc, hk, hg, hl⟩ := ih
    refine ⟨K, A :: L, ?_, hc.mono (subset_insert _ _), hk,
      (card_insert_le _ _).trans (by omega), ?_⟩
    · rw [insert_union]
      exact .sieve hd (hs.mono subset_union_left)
    · have : (a + 1) * (base.card + (a + 1) + d + 1) =
          a * (base.card + a + d + 1) + a + (base.card + (a + 1) + d + 1) := by ring
      simp only [List.length_cons]
      omega
  | @subst G a d A σ hσ _ hcheck ih =>
    obtain ⟨K, L, hd, hc, hk, hg, hl⟩ := ih
    -- lemmas for the present faces
    obtain ⟨H₁, L₁, h₁, hs₁, hq₁, hg₁, hl₁⟩ := lemmas_set hS (t := A.fixed) (σ := σ) G hd
      fun B hB => (hcheck B (mem_insert_of_mem hB)).imp_right fun hu =>
        hu.mono subset_union_left
    -- lemmas for the erased faces
    obtain ⟨H₂, L₂, h₂, hs₂, hq₂, hg₂, hl₂⟩ := lemmas_chain hS K h₁ hg₁ hc
    have hsub : G ⊆ H₂ := subset_union_left.trans (hs₁.trans hs₂)
    have hA := hcheck A (mem_insert_self _ _)
    have hcheck₂ : SRCheck H₂ A σ := by
      intro Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · exact hA.imp_right fun hu => hu.mono hsub
      · have hQ' : Q ∈ G ∪ K.toFinset ∨ A.fixed ⊆ Q.fixed := by
          rcases hq₂ Q hQ with hQ | hQ
          · exact hq₁ Q hQ
          · exact Or.inr hQ
        rcases hQ' with hQ' | hQ'
        · exact (hg₂ Q hQ').check
        · rcases hA with ⟨ib, hib, hkill⟩ | hu
          · exact Or.inl ⟨ib, hQ' hib, hkill⟩
          · exact Or.inr ((hu.mono hsub).superset
              (union_subset_union_right (pull_mono σ hQ')))
    have h₃ := DelKeep.subst σ hσ h₂ hcheck₂
    have h₄ := SpareVariable.delKeep_shrink h₃ (G₂ := insert A (G ∪ K.toFinset))
      (hd.base_subset.trans (subset_insert _ _))
      (insert_subset_insert _ (hs₁.trans hs₂))
    refine ⟨K, A :: L₂, by rwa [insert_union], hc.mono (subset_insert _ _), hk,
      (card_insert_le _ _).trans (by omega), ?_⟩
    have : (a + 1) * (base.card + (a + 1) + d + 1) =
        a * (base.card + a + d + 1) + a + (base.card + (a + 1) + d + 1) := by ring
    simp only [List.length_cons]
    omega
  | @del G G' a d _ hdel ih =>
    obtain ⟨K, L, hd, hc, hk, hg, hl⟩ := ih
    obtain ⟨P, hP, rfl, hu⟩ := hdel
    have hone : (G \ G.erase P).card = 1 := by
      have : G \ G.erase P = {P} := by
        ext Q
        simp only [mem_sdiff, mem_erase, mem_singleton]
        constructor
        · rintro ⟨hQ, hn⟩
          exact by_contra fun hne => hn ⟨hne, hQ⟩
        · rintro rfl
          exact ⟨hP, fun h => h.1 rfl⟩
      rw [this, card_singleton]
    refine ⟨K ++ [P], L, ?_, hc.snoc (by rw [insert_erase hP]) hu, by simp; omega,
      (card_erase_le).trans hg, hl.trans (Nat.mul_le_mul_left _ (by omega))⟩
    have : G.erase P ∪ (K ++ [P]).toFinset = G ∪ K.toFinset := by
      ext Q
      simp only [mem_union, mem_erase, List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, mem_singleton]
      constructor
      · rintro (⟨-, hQ⟩ | hQ | rfl)
        · exact Or.inl hQ
        · exact Or.inr hQ
        · exact Or.inl hP
      · rintro (hQ | hQ)
        · by_cases hQP : Q = P
          · exact Or.inr (Or.inr hQP)
          · exact Or.inl ⟨hQP, hQ⟩
        · exact Or.inr (Or.inl hQ)
    rwa [this]

/-- **The lower bound for `D1`.** If full SR⁻ with deletion of derived lines needs `2^b / 2`
additions on `F`, then every `D1` refutation of `F` (full SR⁻; any face implied by the rest
through unit propagation may be erased, clauses of `F` included) with `a` additions and `d`
erasures has `2^b ≤ 2 a (|F| + a + d + 1)`. -/
theorem impliedDeletion_lowerBound {F : Finset (Pattern n)} {b : ℕ} (hF : KeepLowerBound F b)
    {G : Finset (Pattern n)}
    {a d : ℕ} (h : SDel D1 (fun _ _ => True) F G a d) (hemp : Pattern.empty n ∈ G) :
    2 ^ b ≤ 2 * (a * (F.card + a + d + 1)) := by
  obtain ⟨K, L, hd, -, -, -, hl⟩ := inputSubsumed_of_impliedDeletion (fun _ => trivial) h
  have := hF _ L hd (refutes_of_mem hd (mem_union_left _ hemp))
  omega

/-- The same in terms of additions only: `d ≤ |F| + a`. -/
theorem d1_lowerBound_adds {F : Finset (Pattern n)} {b : ℕ} (hF : KeepLowerBound F b)
    {G : Finset (Pattern n)} {a d : ℕ} (h : SDel D1 (fun _ _ => True) F G a d)
    (hemp : Pattern.empty n ∈ G) : 2 ^ b ≤ 2 * (a * (2 * (F.card + a) + 1)) := by
  have h1 := impliedDeletion_lowerBound hF h hemp
  have h2 := h.card_add_le fun G G' hd => d2_le_d3 (d1_le_d2 hd)
  have h3 : a * (F.card + a + d + 1) ≤ a * (2 * (F.card + a) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end ImpliedDeletion

end Redundancy
