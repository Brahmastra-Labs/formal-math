import Redundancy.Cnf.Critical.RobustCentres

/-!
# Union-closed sets of centres

A union-closed set of centres makes the blocks outside it satisfiable last, which gives membership
in the consistency family and rigidity. Used for Theorem 2.
-/

/-! ## Union-closed sets of centres

* `ClosedU F R B E` (the repair): every nonempty `Y` of at most `R` centres outside `E` has a
  centre that is robust relative to `(E ∪ Y, B)`. `bSat_of_closedU`, `mem_dupFamily_of_closedU`,
  `rigidAt_of_closedU`, `ClosedWitnessU`, `rigid_of_closedWitnessU`: the statements of
  for it; the settings now have to live on `B` itself.
* `TokInv F B E`: a token assignment on `E` with three tokens at every unblocked centre and
  the per-clause bound of `tokA_clause_le`. `tokInv_step`: it survives adding a set `Y` all of
  whose centres are non-robust relative to `(E ∪ Y, B)`; the centres of `E` keep the tokens
  they had when they entered. (For independent non-robust sets this fails by one token per
  shared clause; for nested ones the integer count goes through.)
* `card_le_of_tokInv`: under `(2 − 1/d)` expansion, `d |E| ≤ 2 D |E| + d (3D + 3) |B|`.
* **`exists_closedU`**: with `2D < d` there is a `ClosedU` set of at most `d (3D + 3) |B|`
  centres. No larger expansion parameter is needed. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### `ClosedC` is closed under adjacency -/

/-- **`E` is union-closed relative to `B`**: every nonempty set `Y` of at most `R` centres
outside `E` has a centre that is robust relative to `(E ∪ Y, B)`. -/
def ClosedU (F : Finset (Pattern n)) (R : ℕ) (B E : Finset (Fin n)) : Prop :=
  ∀ Y : Finset (Fin n), Y.Nonempty → Disjoint Y E → Y.card ≤ R →
    ∃ x ∈ Y, Robust F (E ∪ Y) B x

open Classical in
/-- **Blocks outside a union-closed set can be satisfied last.** -/
theorem bSat_of_closedU {F : Finset (Pattern n)} (hm : TwoMeet F) {R : ℕ}
    {B E : Finset (Fin n)} (hcl : ClosedU F R B E) {s : Finset (Fin n × Bool)}
    (hs : litVars s ⊆ B) (hE : BSat F E s) (G : Finset (Fin n))
    (hG : (G \ E).card ≤ R) : BSat F G s := by
  have key : ∀ j, ∀ G : Finset (Fin n), E ⊆ G → (G \ E).card = j → (G \ E).card ≤ R →
      BSat F G s := by
    intro j
    induction j with
    | zero =>
      intro G _ h0 _
      exact hE.mono (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)) le_rfl
    | succ j ih =>
      intro G hEG hj hR
      have hne : (G \ E).Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx, hr⟩ := hcl (G \ E) hne disjoint_sdiff_self_left hR
      have hxG : x ∈ G := (mem_sdiff.mp hx).1
      have hxE : x ∉ E := (mem_sdiff.mp hx).2
      rw [union_sdiff_of_subset hEG] at hr
      have he : G.erase x \ E = (G \ E).erase x := by
        ext y
        simp only [mem_sdiff, mem_erase]
        tauto
      refine robust_lastSat hm hxG (robust_anti hs hr) (ih (G.erase x) ?_ ?_ ?_)
      · exact fun y hy => mem_erase.mpr ⟨fun h => hxE (h ▸ hy), hEG hy⟩
      · rw [he, card_erase_of_mem hx]; omega
      · rw [he]; exact (card_erase_le).trans hR
  have h := key _ (G ∪ E) subset_union_right rfl (by rwa [union_sdiff_right])
  exact h.mono subset_union_left le_rfl

/-- **Membership from a union-closed set.** -/
theorem mem_dupFamily_of_closedU {F : Finset (Pattern n)} (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) {ρ : Pattern n} {R c k : ℕ} (hP : PeelRel F ρ R c)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) {R' : ℕ} {B E : Finset (Fin n)}
    (hcl : ClosedU F R' B E) (hR' : c * k ≤ R') {v : Vertex n}
    (hvρ : ∀ ib ∈ ρ.fixed, v ib.1 = ib.2) (hvE : ∀ y ∈ E, Blk F y v) {β : Pattern n}
    (hw : β.width ≤ k) (hvβ : ∀ ib ∈ β.fixed, v ib.1 = ib.2)
    (hsup : β.support ∪ ρ.support ⊆ B) :
    (dupFamily F hm hne ρ hP hk hck).mem β := by
  classical
  refine ⟨hw, fun G hG => bSat_of_closedU hm hcl ?_ ⟨v, ?_, hvE⟩ G
    ((card_le_card sdiff_subset).trans (hG.trans hR'))⟩
  · intro i hi
    obtain ⟨ib, hib, rfl⟩ := mem_image.mp hi
    rcases mem_union.mp hib with h | h
    · exact hsup (mem_union_left _ (mem_support_of_fixed h))
    · exact hsup (mem_union_right _ (mem_support_of_fixed h))
  · intro ib hib
    rcases mem_union.mp hib with h | h
    · exact hvβ ib h
    · exact hvρ ib h

open Classical in
/-- **Rigidity from a union-closed set.** -/
theorem rigidAt_of_closedU {F : Finset (Pattern n)} (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) {ρ : Pattern n} {R c k : ℕ} (hP : PeelRel F ρ R c)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) {R' : ℕ} {B E : Finset (Fin n)}
    (hcl : ClosedU F R' B E) (hR' : c * k ≤ R') {v : Vertex n}
    (hvρ : ∀ ib ∈ ρ.fixed, v ib.1 = ib.2) (hvE : ∀ y ∈ E, Blk F y v) {A : Pattern n}
    (hAw : A.width + 3 ≤ k) (hvA : ∀ ib ∈ A.fixed, v ib.1 = ib.2) {σ : LitSubst n}
    {Q : Pattern n} (hQ : Q ∈ F) (hQ3 : Q.fixed.card ≤ 3) (hcov : Q.Covers (σ.apply v))
    (hsup : A.support ∪ litVars (σ.pull Q.fixed) ∪ ρ.support ⊆ B) :
    RigidAt F (dupFamily F hm hne ρ hP hk hck) A σ := by
  obtain ⟨hK, hpull⟩ := LitSubst.holds_pull (σ := σ) (s := Q.fixed) (v := v)
    (fun ib hib => hcov ib hib)
  have hvβ : ∀ ib ∈ A.fixed ∪ σ.pull Q.fixed, v ib.1 = ib.2 := by
    intro ib hib
    rcases mem_union.mp hib with h | h
    · exact hvA ib h
    · exact hpull ib h
  let β : Pattern n := ⟨A.fixed ∪ σ.pull Q.fixed, fun i h =>
    Bool.noConfusion ((hvβ (i, true) h.1).symm.trans (hvβ (i, false) h.2))⟩
  have hβw : β.width ≤ k := by
    have h1 : (A.fixed ∪ σ.pull Q.fixed).card ≤ A.fixed.card + (σ.pull Q.fixed).card :=
      card_union_le _ _
    have h2 := card_pull_le σ Q.fixed
    have h3 : A.width = A.fixed.card := rfl
    have h4 : β.width = (A.fixed ∪ σ.pull Q.fixed).card := rfl
    omega
  have hβ : (dupFamily F hm hne ρ hP hk hck).mem β := by
    refine mem_dupFamily_of_closedU hm hne hP hk hck hcl hR' hvρ hvE hβw hvβ fun i hi => ?_
    rcases mem_union.mp hi with h | h
    · obtain ⟨c', hc'⟩ := (Pattern.mem_support_iff β i).mp h
      rcases mem_union.mp hc' with h' | h'
      · exact hsup (mem_union_left _ (mem_union_left _ (mem_support_of_fixed h')))
      · exact hsup (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(i, c'), h', rfl⟩)))
    · exact hsup (mem_union_right _ h)
  exact ⟨Q, mem_insert_of_mem hQ, hK, β, hβ, Subset.refl _⟩

def ClosedWitnessU (F : Finset (Pattern n)) (ρ : Pattern n) (R' : ℕ) (A : Pattern n)
    (σ : LitSubst n) : Prop :=
  ∃ (B E : Finset (Fin n)) (v : Vertex n) (Q : Pattern n), ClosedU F R' B E ∧
    (∀ ib ∈ ρ.fixed, v ib.1 = ib.2) ∧ (∀ y ∈ E, Blk F y v) ∧
    (∀ ib ∈ A.fixed, v ib.1 = ib.2) ∧ Q ∈ F ∧ Q.Covers (σ.apply v) ∧
    A.support ∪ litVars (σ.pull Q.fixed) ∪ ρ.support ⊆ B

/-- **A union-closed witness gives rigidity in the Duplicator family.** -/
theorem rigid_of_closedWitnessU {F : Finset (Pattern n)} (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) (h3 : ∀ Q ∈ F, Q.support.card = 3) {ρ : Pattern n}
    {R c k : ℕ} (hP : PeelRel F ρ R c) (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) {R' : ℕ}
    (hR' : c * k ≤ R') {A : Pattern n} (hAw : A.width + 3 ≤ k) {σ : LitSubst n}
    (h : ClosedWitnessU F ρ R' A σ) : RigidAt F (dupFamily F hm hne ρ hP hk hck) A σ := by
  obtain ⟨B, E, v, Q, hcl, hvρ, hvE, hvA, hQ, hcov, hsup⟩ := h
  exact rigidAt_of_closedU hm hne hP hk hck hcl hR' hvρ hvE hAw hvA hQ
    (fixed_card_eq (h3 Q hQ)).le hcov hsup

/-! ### Tokens along a nested sequence -/

open Classical in
/-- **The token invariant**: three tokens (with the blocked ones) at every unblocked centre,
and the per-clause bound. -/
def TokInv (F : Finset (Pattern n)) (B E : Finset (Fin n)) : Prop :=
  ∃ t : Fin n → Pattern n → ℕ,
    (∀ x ∈ E, x ∉ B → 3 ≤ ∑ Q ∈ clThrough F x, (t x Q + tokB B Q)) ∧
    ∀ Q ∈ cenCl F E, (∑ x ∈ Q.support.filter (· ∈ E), t x Q) + 2 ≤
      2 * (Q.support.filter (· ∈ E)).card +
        (Q.support.filter fun u => u ∉ E ∧ 2 ≤ degIn (cenCl F E) u).card

theorem tokInv_empty (F : Finset (Pattern n)) (B : Finset (Fin n)) : TokInv F B ∅ := by
  classical
  refine ⟨fun _ _ => 0, fun x hx => absurd hx (notMem_empty x), fun Q hQ => ?_⟩
  obtain ⟨-, x, hx, -⟩ := mem_cenCl.mp hQ
  exact absurd hx (notMem_empty x)

theorem cenCl_mono {F : Finset (Pattern n)} {E E' : Finset (Fin n)} (h : E ⊆ E') :
    cenCl F E ⊆ cenCl F E' := fun Q hQ => by
  obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQ
  exact mem_cenCl.mpr ⟨hQF, x, h hx, hxQ⟩

open Classical in
/-- **The invariant survives a nested non-robust set.** -/
theorem tokInv_step {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    {B E Y : Finset (Fin n)} (hT : TokInv F B E)
    (hnr : ∀ x ∈ Y, ¬ Robust F (E ∪ Y) B x) : TokInv F B (E ∪ Y) := by
  obtain ⟨t, h1, h2⟩ := hT
  refine ⟨fun x Q => if x ∈ E then t x Q else tokA F (E ∪ Y) B x Q, ?_, ?_⟩
  · intro x hx hxB
    dsimp only
    by_cases hE : x ∈ E
    · simp only [if_pos hE]; exact h1 x hE hxB
    · simp only [if_neg hE]
      exact three_le_tokens h3 hlit hxB (hnr x ((mem_union.mp hx).resolve_left hE))
  · intro Q hQ
    dsimp only
    by_cases hQE : Q ∈ cenCl F E
    · have old := h2 Q hQE
      obtain ⟨-, x0, hx0, hx0Q⟩ := mem_cenCl.mp hQE
      have hsplit : Q.support.filter (· ∈ E ∪ Y) =
          Q.support.filter (· ∈ E) ∪ Q.support.filter (fun u => u ∈ E ∪ Y ∧ u ∉ E) := by
        ext u
        simp only [mem_filter, mem_union]
        tauto
      have hdisj : Disjoint (Q.support.filter (· ∈ E))
          (Q.support.filter (fun u => u ∈ E ∪ Y ∧ u ∉ E)) := by
        rw [disjoint_left]
        intro u hu hu'
        exact (mem_filter.mp hu').2.2 (mem_filter.mp hu).2
      rw [hsplit, sum_union hdisj, card_union_of_disjoint hdisj]
      have e1 : ∑ x ∈ Q.support.filter (· ∈ E),
          (if x ∈ E then t x Q else tokA F (E ∪ Y) B x Q) =
          ∑ x ∈ Q.support.filter (· ∈ E), t x Q :=
        sum_congr rfl fun x hx => if_pos (mem_filter.mp hx).2
      have e2 : ∑ x ∈ Q.support.filter (fun u => u ∈ E ∪ Y ∧ u ∉ E),
          (if x ∈ E then t x Q else tokA F (E ∪ Y) B x Q) =
          (Q.support.filter (fun u => u ∈ E ∪ Y ∧ u ∉ E)).card := by
        rw [card_eq_sum_ones]
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨-, -, hxE⟩ := mem_filter.mp hx
        rw [if_neg hxE]
        unfold tokA
        rw [if_pos ⟨x0, mem_union_left _ hx0, fun h => hxE (h ▸ hx0), hx0Q⟩]
      have hp : (Q.support.filter fun u => u ∉ E ∧ 2 ≤ degIn (cenCl F E) u).card ≤
          (Q.support.filter fun u => u ∉ E ∪ Y ∧ 2 ≤ degIn (cenCl F (E ∪ Y)) u).card +
            (Q.support.filter (fun u => u ∈ E ∪ Y ∧ u ∉ E)).card := by
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        obtain ⟨huQ, huE, hdeg⟩ := mem_filter.mp hu
        by_cases huY : u ∈ E ∪ Y
        · exact mem_union_right _ (mem_filter.mpr ⟨huQ, huY, huE⟩)
        · refine mem_union_left _ (mem_filter.mpr ⟨huQ, huY, hdeg.trans ?_⟩)
          unfold degIn
          exact card_le_card (filter_subset_filter _ (cenCl_mono subset_union_left))
      rw [e1, e2]
      omega
    · have hall : ∀ x ∈ Q.support.filter (· ∈ E ∪ Y), x ∉ E := fun x hx hE =>
        hQE (mem_cenCl.mpr ⟨(mem_cenCl.mp hQ).1, x, hE, (mem_filter.mp hx).1⟩)
      rw [sum_congr rfl fun x hx => if_neg (hall x hx)]
      exact tokA_clause_le hQ

open Classical in
/-- **The cycle count for any tokens with the per-clause bound.** -/
theorem tok_le_excess_of_clause (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (E : Finset (Fin n)) (t : Fin n → Pattern n → ℕ)
    (hc : ∀ Q ∈ cenCl F E, (∑ x ∈ Q.support.filter (· ∈ E), t x Q) + 2 ≤
      2 * (Q.support.filter (· ∈ E)).card +
        (Q.support.filter fun u => u ∉ E ∧ 2 ≤ degIn (cenCl F E) u).card) :
    (∑ x ∈ E, ∑ Q ∈ clThrough F x, t x Q) +
        2 * ((cenCl F E).biUnion Pattern.support).card ≤
      4 * (cenCl F E).card + 2 * E.card := by
  rw [sum_centres_swap]
  have hper := sum_le_sum fun Q (hQ : Q ∈ cenCl F E) => hc Q hQ
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at hper
  rw [sum_card_filter_support, sum_card_filter_support] at hper
  have h3C : ∑ Q ∈ cenCl F E, (Q.support.filter fun _ => True).card = 3 * (cenCl F E).card := by
    rw [sum_congr rfl fun Q hQ => by
      rw [filter_true_of_mem fun _ _ => trivial, h3 Q (mem_cenCl.mp hQ).1], sum_const,
      smul_eq_mul, mul_comm]
  rw [sum_card_filter_support] at h3C
  simp only [if_true] at h3C
  have hV : ((cenCl F E).biUnion Pattern.support).card =
      (univ.filter fun u => 1 ≤ degIn (cenCl F E) u).card := by
    congr 1
    ext u
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    unfold degIn
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
    exact ⟨fun ⟨Q, hQ, hu⟩ => ⟨Q, mem_filter.mpr ⟨hQ, hu⟩⟩,
      fun ⟨Q, hQ⟩ => ⟨Q, (mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩⟩
  have hVsplit : (univ.filter fun u => 1 ≤ degIn (cenCl F E) u).card ≤
      (univ.filter fun u => u ∉ E ∧ 1 ≤ degIn (cenCl F E) u).card + E.card := by
    have : (univ.filter fun u => 1 ≤ degIn (cenCl F E) u) ⊆
        (univ.filter fun u => u ∉ E ∧ 1 ≤ degIn (cenCl F E) u) ∪ E := by
      intro u hu
      by_cases huE : u ∈ E
      · exact mem_union_right _ huE
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, huE, (mem_filter.mp hu).2⟩)
    exact (card_le_card this).trans (card_union_le _ _)
  have hpt : ∀ u, 2 * (if u ∈ E then degIn (cenCl F E) u else 0) +
      (if u ∉ E ∧ 2 ≤ degIn (cenCl F E) u then degIn (cenCl F E) u else 0) +
      2 * (if u ∉ E ∧ 1 ≤ degIn (cenCl F E) u then 1 else 0) ≤ 2 * degIn (cenCl F E) u := by
    intro u
    by_cases huE : u ∈ E
    · simp [huE]
    · simp only [huE, if_false, not_false_eq_true, true_and]
      split_ifs <;> omega
  have hsum := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin n))) => hpt u
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  rw [← card_filter] at hsum
  rw [hV]
  omega

open Classical in
/-- **Sets with the token invariant are small**: `d |E| ≤ 2 D |E| + d (3D + 3) |B|`. -/
theorem card_le_of_tokInv {F : Finset (Pattern n)} {D d R : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    {E B : Finset (Fin n)} (hER : D * E.card ≤ R) (hT : TokInv F B E) :
    d * E.card ≤ 2 * D * E.card + d * (3 * D + 3) * B.card := by
  obtain ⟨t, h1, h2⟩ := hT
  have hA := tok_le_excess_of_clause F h3 E t h2
  have hB := tokB_sum_le F h3 hdeg E B
  set C := cenCl F E
  have hCt : C.card ≤ D * E.card := by
    have : C ⊆ E.biUnion (clThrough F) := by
      intro Q hQ
      obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQ
      exact mem_biUnion.mpr ⟨x, hx, mem_clThrough.mpr ⟨hQF, hxQ⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    calc ∑ x ∈ E, (clThrough F x).card ≤ ∑ _x ∈ E, D := sum_le_sum fun x _ => by
          unfold clThrough; exact hdeg x
      _ = D * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hCF : C ⊆ F := fun Q hQ => (mem_cenCl.mp hQ).1
  have hex := hexp C hCF (hCt.trans hER)
  have hT' : 3 * (E.filter fun x => x ∉ B).card ≤
      ∑ x ∈ E, ∑ Q ∈ clThrough F x, (t x Q + tokB B Q) := by
    calc 3 * (E.filter fun x => x ∉ B).card = ∑ _x ∈ E.filter (fun x => x ∉ B), 3 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ E.filter (fun x => x ∉ B), ∑ Q ∈ clThrough F x, (t x Q + tokB B Q) :=
          sum_le_sum fun x hx => h1 x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  simp_rw [sum_add_distrib] at hT'
  have hEB : E.card ≤ (E.filter fun x => x ∉ B).card + B.card := by
    have : E ⊆ (E.filter fun x => x ∉ B) ∪ B := by
      intro x hx
      by_cases h : x ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    exact (card_le_card this).trans (card_union_le _ _)
  have key : E.card + 2 * (C.biUnion Pattern.support).card ≤
      4 * C.card + (3 * D + 3) * B.card := by
    have : 3 * E.card ≤ 3 * (E.filter fun x => x ∉ B).card + 3 * B.card := by omega
    nlinarith
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hex' : 2 * d * C.card ≤ d * (C.biUnion Pattern.support).card + C.card := by
    have : (2 * d - 1) * C.card + C.card = 2 * d * C.card := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have k1 := Nat.mul_le_mul_left d key
  nlinarith

/-! ### Closed sets of linear size -/

open Classical in
/-- **A union-closed set of at most `d (3D + 3) |B|` centres**, with the token invariant. -/
theorem exists_closedU {F : Finset (Pattern n)} {D d R R' : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * D < d) (B : Finset (Fin n))
    (hR : D * (d * (3 * D + 3) * B.card + R') ≤ R) :
    ∃ E : Finset (Fin n), ClosedU F R' B E ∧ E.card ≤ d * (3 * D + 3) * B.card ∧
      TokInv F B E := by
  have hsmall : ∀ E : Finset (Fin n), TokInv F B E → D * E.card ≤ R →
      E.card ≤ d * (3 * D + 3) * B.card := by
    intro E hT hER
    have h := card_le_of_tokInv h3 hdeg hexp hER hT
    have h1 : E.card ≤ (d - 2 * D) * E.card := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (d - 2 * D) * E.card + 2 * D * E.card = d * E.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd.le]
    omega
  obtain ⟨E, hE, hmax⟩ := ((univ : Finset (Finset (Fin n))).filter fun E =>
      TokInv F B E ∧ E.card ≤ d * (3 * D + 3) * B.card).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, tokInv_empty F B, by simp⟩⟩
  obtain ⟨-, hET, hEc⟩ := mem_filter.mp hE
  refine ⟨E, fun Y hY hYE hYR => ?_, hEc, hET⟩
  by_contra hno
  push Not at hno
  have hT' := tokInv_step h3 hlit hET hno
  have hcard : (E ∪ Y).card = E.card + Y.card := card_union_of_disjoint hYE.symm
  have hc' : (E ∪ Y).card ≤ d * (3 * D + 3) * B.card :=
    hsmall _ hT' ((Nat.mul_le_mul_left D (by omega)).trans hR)
  have := hmax (E ∪ Y) (mem_filter.mpr ⟨mem_univ _, hT', hc'⟩)
  have := card_pos.mpr hY
  omega

end Critical

end Cnf

end Redundancy
