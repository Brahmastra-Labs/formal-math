import Redundancy.Cnf.Critical.SmallSets

/-!
# Three values on a small set

A setting of at most three variables that falsifies no clause is block-satisfiable on every small
centre set, by a Hall-type argument from local sparsity (`threeValues_of_sparse`). Deterministic.
Used for Theorem 2.
-/

/-! ## Clause-free settings of three variables are block-satisfiable

`F` is a 3-CNF whose clauses meet in at most one variable, every literal is
forbidden by at least seven clauses, degree `≤ D`, and every set `C` of at most `D s` clauses
reads at least `2 |C|` variables (local sparsity: every small connected piece is a tree or has
one cycle). `τ` fixes at most three variables and contains no clause of `F`.

* `bSat_of_clean` (semantic, no counting): if every centre of `E` has, for each sign, two
  **clean** clauses (the two other variables private: unblocked and in no other centre's
  neighbourhood) and some corner `v₀ ⊇ τ` satisfies the clauses through the centres that have
  no private variable, then the blocks of `E` hold together with `τ`. The corner keeps `v₀` off
  the private variables; a centre `x` takes two clean clauses forbidding the opposite of
  `v₀ x` as critical clauses, and every other clause through `x` with a private variable is
  satisfied by that variable.
* `exists_sat_of_hall`: Hall's theorem. If every set `T` of clauses of `S` not satisfied by `τ`
  reads at least `|T|` variables outside `supp τ`, a corner extending `τ` satisfies `S`.
* `hall_of_sparse`: the Hall condition for clause-free `τ` of width `≤ 3`: one clause has a
  variable outside `τ` (clause-free), two clauses read five variables (`TwoMeet`), `m ≥ 3`
  clauses read `2m ≥ m + 3` (sparsity).
* **`bSat_three_of_sparse`** (L3): `BSat F N τ` for **every** centre set `N` of at most `s`
  centres. Proof: a minimal unsatisfiable `E ⊆ N` has no robust centre relative to
  `(E, supp τ)`; the refined cycle count of gives `∑ tokens ≤ 2|E| + 3` with at least
  two tokens per centre, so every centre has at most five clauses that are not clean, hence two
  clean ones per sign; `bSat_of_clean` satisfies `E`.

`Robust` cannot prove this (`SmallRobust F 4` is false): it does not read the values of
`τ`. The values enter only through Hall's condition. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### The semantic lemma -/

open Classical in
/-- **Blocks from clean clauses and one corner for the rest.** -/
theorem bSat_of_clean {F : Finset (Pattern n)} (hm : TwoMeet F) {E : Finset (Fin n)}
    {τ : Finset (Fin n × Bool)}
    (hcl : ∀ x ∈ E, ∀ b : Bool, ∃ Q ∈ F, ∃ Q' ∈ F, Q ≠ Q' ∧
      ((x, b) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x → Priv F E (litVars τ) x u) ∧
      ((x, b) ∈ Q'.fixed ∧ ∀ u ∈ Q'.support, u ≠ x → Priv F E (litVars τ) x u))
    (v₀ : Vertex n) (hv₀ : ∀ ib ∈ τ, v₀ ib.1 = ib.2)
    (hnc : ∀ x ∈ E, ∀ Q ∈ F, x ∈ Q.support →
      (∀ u ∈ Q.support, u ≠ x → ¬ Priv F E (litVars τ) x u) → ¬ Q.Covers v₀) :
    BSat F E τ := by
  have hcl' : ∀ x : Fin n, ∃ Q Q' : Pattern n, x ∈ E → Q ∈ F ∧ Q' ∈ F ∧ Q ≠ Q' ∧
      ((x, !v₀ x) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x → Priv F E (litVars τ) x u) ∧
      ((x, !v₀ x) ∈ Q'.fixed ∧ ∀ u ∈ Q'.support, u ≠ x → Priv F E (litVars τ) x u) := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨Q, hQ, Q', hQ', h⟩ := hcl x hx (!v₀ x)
      exact ⟨Q, Q', fun _ => ⟨hQ, hQ', h⟩⟩
    · exact ⟨Pattern.empty n, Pattern.empty n, fun h => absurd h hx⟩
  choose K₀ K₁ hK using hcl'
  let own : Fin n → Fin n → Prop := fun u x =>
    x ∈ E ∧ u ≠ x ∧ u ∈ nbhd F x ∧ Priv F E (litVars τ) x u
  let v : Vertex n := fun u =>
    if ∃ x, own u x then
      decide (∃ x, own u x ∧ ∃ Q ∈ F, x ∈ Q.support ∧ u ∈ Q.support ∧
        (((Q = K₀ x ∨ Q = K₁ x) ∧ (u, true) ∈ Q.fixed) ∨
          (¬ (Q = K₀ x ∨ Q = K₁ x) ∧ (u, false) ∈ Q.fixed)))
    else v₀ u
  have hnown : ∀ u, (¬ ∃ x, own u x) → v u = v₀ u := fun u h => by
    simp only [v, if_neg h]
  have hown : ∀ x ∈ E, ∀ Q ∈ F, x ∈ Q.support → ∀ u ∈ Q.support, u ≠ x →
      Priv F E (litVars τ) x u →
      (v u = true ↔ (((Q = K₀ x ∨ Q = K₁ x) ∧ (u, true) ∈ Q.fixed) ∨
          (¬ (Q = K₀ x ∨ Q = K₁ x) ∧ (u, false) ∈ Q.fixed))) := by
    intro x hx Q hQ hxQ u huQ hux hp
    have ho : ∃ x, own u x := ⟨x, hx, hux, support_subset_nbhd hQ hxQ huQ, hp⟩
    simp only [v, if_pos ho, decide_eq_true_eq]
    constructor
    · rintro ⟨x', ⟨hx', -, hun', -⟩, Q', hQ', hx'Q', huQ', h⟩
      have hxx : x' = x := by
        by_contra hne
        exact hp.2 x' hx' hne hun'
      subst hxx
      have hQQ : Q' = Q := by
        by_contra hne
        exact hux (hm Q' hQ' Q hQ hne u x' huQ' huQ hx'Q' hxQ)
      subst hQQ
      exact h
    · intro h
      exact ⟨x, ⟨hx, hux, support_subset_nbhd hQ hxQ huQ, hp⟩, Q, hQ, hxQ, huQ, h⟩
  have hcen : ∀ x ∈ E, ¬ ∃ x', own x x' := by
    rintro x hx ⟨x', hx', hne, -, hp⟩
    exact hp.2 x hx hne (mem_nbhd_self F x)
  have hvx : ∀ x ∈ E, v x = v₀ x := fun x hx => hnown x (hcen x hx)
  refine ⟨v, fun ib hib => ?_, fun x hx => ?_⟩
  · rw [hnown ib.1 ?_]
    · exact hv₀ ib hib
    · rintro ⟨x', -, -, -, hp⟩
      exact hp.1 (mem_image.mpr ⟨ib, hib, rfl⟩)
  obtain ⟨hK₀F, hK₁F, hK01, ⟨hxK₀, hK₀p⟩, hxK₁, hK₁p⟩ := hK x hx
  have hcrit : ∀ Q ∈ F, (Q = K₀ x ∨ Q = K₁ x) → (x, !v₀ x) ∈ Q.fixed →
      (∀ u ∈ Q.support, u ≠ x → Priv F E (litVars τ) x u) → CritCl Q x v := by
    intro Q hQ hQK hxQ hQp
    refine ⟨by rw [hvx x hx]; exact hxQ, fun ib hib hne => ?_⟩
    have hu : ib.1 ∈ Q.support := mem_support_of_fixed hib
    have h := hown x hx Q hQ (mem_support_of_fixed hxQ) ib.1 hu hne (hQp ib.1 hu hne)
    obtain ⟨i, c⟩ := ib
    cases c
    · have : ¬ v i = true := by
        rw [h]
        rintro (⟨-, ht⟩ | ⟨hno, -⟩)
        · exact Q.consistent i ⟨ht, hib⟩
        · exact hno hQK
      simpa using this
    · exact h.mpr (Or.inl ⟨hQK, hib⟩)
  refine ⟨fun Q hQ hxQ hcov => ?_, K₀ x, hK₀F, K₁ x, hK₁F, hK01,
    hcrit _ hK₀F (Or.inl rfl) hxK₀ hK₀p, hcrit _ hK₁F (Or.inr rfl) hxK₁ hK₁p⟩
  by_cases hpr : ∃ u ∈ Q.support, u ≠ x ∧ Priv F E (litVars τ) x u
  · obtain ⟨u, huQ, hux, hp⟩ := hpr
    have h := hown x hx Q hQ hxQ u huQ hux hp
    by_cases hQK : Q = K₀ x ∨ Q = K₁ x
    · have hxf : (x, !v₀ x) ∈ Q.fixed := by
        rcases hQK with rfl | rfl
        · exact hxK₀
        · exact hxK₁
      have := hcov _ hxf
      rw [hvx x hx] at this
      simp at this
    · obtain ⟨c, hc⟩ := (Pattern.mem_support_iff Q u).mp huQ
      have hvu : v u = c := hcov _ hc
      cases c
      · have : v u = true := h.mpr (Or.inr ⟨hQK, hc⟩)
        rw [hvu] at this
        exact Bool.noConfusion this
      · rcases h.mp hvu with ⟨hk, -⟩ | ⟨-, hf⟩
        · exact hQK hk
        · exact Q.consistent u ⟨hc, hf⟩
  · push Not at hpr
    refine hnc x hx Q hQ hxQ hpr fun ib hib => ?_
    have hu : ib.1 ∈ Q.support := mem_support_of_fixed hib
    rw [← hnown ib.1 ?_]
    · exact hcov ib hib
    · by_cases hux : ib.1 = x
      · rw [hux]; exact hcen x hx
      · rintro ⟨x', hx', -, -, hp⟩
        by_cases hxx : x' = x
        · subst hxx
          exact hpr ib.1 hu hux hp
        · exact hp.2 x hx (Ne.symm hxx) (support_subset_nbhd hQ hxQ hu)

/-! ### Hall's theorem for clauses -/

/-- `τ` satisfies the clause `Q`: it gives one variable of `Q` the value that `Q` does not
forbid. -/
def TSat (τ : Pattern n) (Q : Pattern n) : Prop :=
  ∃ ib ∈ τ.fixed, (ib.1, !ib.2) ∈ Q.fixed

open Classical in
/-- **A corner from distinct representatives.** -/
theorem exists_sat_of_hall (S : Finset (Pattern n)) (τ : Pattern n)
    (hall : ∀ T ⊆ S, (∀ Q ∈ T, ¬ TSat τ Q) →
      T.card ≤ (T.biUnion Pattern.support \ τ.support).card) :
    ∃ v₀ : Vertex n, (∀ ib ∈ τ.fixed, v₀ ib.1 = ib.2) ∧ ∀ Q ∈ S, ¬ Q.Covers v₀ := by
  let S' := S.filter fun Q => ¬ TSat τ Q
  let t : S' → Finset (Fin n) := fun Q => Q.1.support \ τ.support
  have hH : ∀ s : Finset S', s.card ≤ (s.biUnion t).card := by
    intro s
    have hT : s.image Subtype.val ⊆ S := fun Q hQ => by
      obtain ⟨Q', -, rfl⟩ := mem_image.mp hQ
      exact (mem_filter.mp Q'.2).1
    have hT' : ∀ Q ∈ s.image Subtype.val, ¬ TSat τ Q := fun Q hQ => by
      obtain ⟨Q', -, rfl⟩ := mem_image.mp hQ
      exact (mem_filter.mp Q'.2).2
    have h := hall _ hT hT'
    rw [card_image_of_injective _ Subtype.val_injective] at h
    refine h.trans (card_le_card fun u hu => ?_)
    obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
    obtain ⟨Q, hQ, huQ⟩ := mem_biUnion.mp hu1
    obtain ⟨Q', hQ', rfl⟩ := mem_image.mp hQ
    exact mem_biUnion.mpr ⟨Q', hQ', mem_sdiff.mpr ⟨huQ, hu2⟩⟩
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
  let v₀ : Vertex n := fun u =>
    if u ∈ τ.support then vtx τ u else decide (∃ Q : S', f Q = u ∧ (u, false) ∈ Q.1.fixed)
  have hτ : ∀ ib ∈ τ.fixed, v₀ ib.1 = ib.2 := by
    intro ib hib
    simp only [v₀, if_pos (mem_support_of_fixed (Q := τ) (x := ib.1) (b := ib.2) hib)]
    exact covers_vtx τ ib hib
  refine ⟨v₀, hτ, fun Q hQ hcov => ?_⟩
  by_cases hs : TSat τ Q
  · obtain ⟨ib, hib, hQib⟩ := hs
    have h1 := hτ ib hib
    have h2 := hcov _ hQib
    simp only at h2
    rw [h1] at h2
    cases hb : ib.2 <;> rw [hb] at h2 <;> exact Bool.noConfusion h2
  · let Q' : S' := ⟨Q, mem_filter.mpr ⟨hQ, hs⟩⟩
    obtain ⟨huQ, huτ⟩ := mem_sdiff.mp (hft Q')
    obtain ⟨c, hc⟩ := (Pattern.mem_support_iff Q (f Q')).mp huQ
    have hvu : v₀ (f Q') = c := hcov _ hc
    have hval : v₀ (f Q') = true ↔ (f Q', false) ∈ Q.fixed := by
      simp only [v₀, if_neg huτ, decide_eq_true_eq]
      constructor
      · rintro ⟨Q'', he, hfx⟩
        rw [hf he] at hfx
        exact hfx
      · exact fun h => ⟨Q', rfl, h⟩
    cases c
    · have : v₀ (f Q') = true := hval.mpr hc
      rw [hvu] at this
      exact Bool.noConfusion this
    · exact Q.consistent _ ⟨hc, hval.mp hvu⟩

open Classical in
/-- **Hall's condition for a clause-free setting of at most three variables**, from `TwoMeet`
and sparsity. -/
theorem hall_of_sparse {F : Finset (Pattern n)} (hm : TwoMeet F)
    (h3 : ∀ Q ∈ F, Q.support.card = 3) {τ : Pattern n} (hτ3 : τ.fixed.card ≤ 3)
    (hfree : ∀ Q ∈ F, ¬ Q.fixed ⊆ τ.fixed) {T : Finset (Pattern n)} (hTF : T ⊆ F)
    (hsp : 2 * T.card ≤ (T.biUnion Pattern.support).card) (hns : ∀ Q ∈ T, ¬ TSat τ Q) :
    T.card ≤ (T.biUnion Pattern.support \ τ.support).card := by
  have hτs : τ.support.card ≤ 3 := by
    unfold Pattern.support
    exact card_image_le.trans hτ3
  have hsd := le_card_sdiff τ.support (T.biUnion Pattern.support)
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ 3 ≤ T.card by omega) with h | h | h | h
  · omega
  · obtain ⟨Q, rfl⟩ := card_eq_one.mp h
    rw [card_singleton, singleton_biUnion, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
      sdiff_eq_empty_iff_subset]
    intro hsub
    refine hfree Q (hTF (mem_singleton_self Q)) fun ib hib => ?_
    obtain ⟨c, hc⟩ := (Pattern.mem_support_iff τ ib.1).mp (hsub (mem_support_of_fixed
      (Q := Q) (x := ib.1) (b := ib.2) hib))
    by_cases hcb : c = ib.2
    · rw [hcb] at hc; exact hc
    · exfalso
      refine hns Q (mem_singleton_self Q) ⟨(ib.1, c), hc, ?_⟩
      have : (!c) = ib.2 := by
        cases c <;> cases hb : ib.2 <;> simp_all
      simp only [this]
      exact hib
  · obtain ⟨Q, Q', hne, rfl⟩ := card_eq_two.mp h
    have hQ : Q ∈ F := hTF (mem_insert_self _ _)
    have hQ' : Q' ∈ F := hTF (mem_insert_of_mem (mem_singleton_self _))
    have hu3 := card_union_add_card_inter Q.support Q'.support
    rw [h3 Q hQ, h3 Q' hQ'] at hu3
    have hi : (Q.support ∩ Q'.support).card ≤ 1 := card_le_one.mpr fun u hu w hw =>
      hm Q hQ Q' hQ' hne u w (mem_inter.mp hu).1 (mem_inter.mp hu).2 (mem_inter.mp hw).1
        (mem_inter.mp hw).2
    rw [biUnion_insert, singleton_biUnion] at hsd ⊢
    omega
  · omega

/-! ### The local lemma -/

open Classical in
/-- **(L3) A clause-free setting of at most three variables is block-satisfiable on every
centre set of at most `s` centres**, from local sparsity up to `D s` clauses. -/
theorem bSat_three_of_sparse {F : Finset (Pattern n)} (hm : TwoMeet F) {D s : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 7 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hsp : ∀ C ⊆ F, C.card ≤ D * s → 2 * C.card ≤ (C.biUnion Pattern.support).card)
    (τ : Pattern n) (hτ3 : τ.fixed.card ≤ 3) (hfree : ∀ Q ∈ F, ¬ Q.fixed ⊆ τ.fixed)
    (N : Finset (Fin n)) (hN : N.card ≤ s) : BSat F N τ.fixed := by
  by_contra hno
  obtain ⟨E, hEN, hE, hmin⟩ := exists_minimal_unsatB hno
  have hnr := nonrobust_of_minimal hm hE hmin
  set B := litVars τ.fixed with hB
  have hB3 : B.card ≤ 3 := card_image_le.trans hτ3
  have hEs : E.card ≤ s := (card_le_card hEN).trans hN
  have hCt : (cenCl F E).card ≤ D * E.card := by
    have : cenCl F E ⊆ E.biUnion (clThrough F) := by
      intro Q hQ
      obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQ
      exact mem_biUnion.mpr ⟨x, hx, mem_clThrough.mpr ⟨hQF, hxQ⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    calc ∑ x ∈ E, (clThrough F x).card ≤ ∑ _x ∈ E, D := sum_le_sum fun x _ => by
          unfold clThrough; exact hdeg x
      _ = D * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hCs : (cenCl F E).card ≤ D * s := hCt.trans (Nat.mul_le_mul_left D hEs)
  have hCF : cenCl F E ⊆ F := fun Q hQ => (mem_cenCl.mp hQ).1
  have hV := hsp (cenCl F E) hCF hCs
  have hcount := tokP_le_excess F h3 E B
  have hγ : ((B \ E) ∩ cenN F E).card ≤ 3 :=
    (card_le_card (inter_subset_left.trans sdiff_subset)).trans hB3
  have hlit5 : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card :=
    fun x b => le_trans (by norm_num) (hlit x b)
  -- every centre has at most five tokens
  have htok : ∀ x ∈ E, ∑ Q ∈ clThrough F x, tokP F E B x Q ≤ 5 := by
    intro x hx
    have h2 : 2 * (E.erase x).card ≤ ∑ y ∈ E.erase x, ∑ Q ∈ clThrough F y, tokP F E B y Q := by
      calc 2 * (E.erase x).card = ∑ _y ∈ E.erase x, 2 := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun y hy =>
            (tokP_lower h3 hlit5 (hnr y (mem_of_mem_erase hy))).1
    rw [← add_sum_erase E _ hx] at hcount
    rw [card_erase_of_mem hx] at h2
    have hpos : 1 ≤ E.card := card_pos.mpr ⟨x, hx⟩
    omega
  -- two clean clauses per sign
  have hcl : ∀ x ∈ E, ∀ b : Bool, ∃ Q ∈ F, ∃ Q' ∈ F, Q ≠ Q' ∧
      ((x, b) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u) ∧
      ((x, b) ∈ Q'.fixed ∧ ∀ u ∈ Q'.support, u ≠ x → Priv F E B x u) := by
    intro x hx b
    set A := F.filter fun Q => (x, b) ∈ Q.fixed with hA
    have hsplit := card_filter_add_card_filter_not (s := A)
      (fun Q => ∀ u ∈ Q.support, u ≠ x → Priv F E B x u)
    have hbad : (A.filter fun Q => ¬ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u).card ≤ 5 := by
      refine le_trans ?_ (htok x hx)
      have hsub : (A.filter fun Q => ¬ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u) ⊆
          clThrough F x := fun Q hQ => by
        have hQA := (mem_filter.mp hQ).1
        exact mem_clThrough.mpr ⟨(mem_filter.mp hQA).1,
          mem_support_of_fixed (mem_filter.mp hQA).2⟩
      refine le_trans ?_ (sum_le_sum_of_subset (f := fun Q => tokP F E B x Q) hsub)
      have := card_nsmul_le_sum
        (A.filter fun Q => ¬ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u)
        (fun Q => tokP F E B x Q) 1 fun Q hQ => by
          have hQ' := (mem_filter.mp hQ).2
          push Not at hQ'
          obtain ⟨u, hu, hux, hup⟩ := hQ'
          exact one_le_tokP (Or.inr ⟨u, hu, hux, hup⟩)
      simpa using this
    have h7 : 7 ≤ A.card := hlit x b
    have h2 : 1 < (A.filter fun Q => ∀ u ∈ Q.support, u ≠ x → Priv F E B x u).card := by
      omega
    obtain ⟨Q, hQ, Q', hQ', hne⟩ := one_lt_card.mp h2
    obtain ⟨hQA, hQp⟩ := mem_filter.mp hQ
    obtain ⟨hQA', hQp'⟩ := mem_filter.mp hQ'
    exact ⟨Q, (mem_filter.mp hQA).1, Q', (mem_filter.mp hQA').1, hne,
      ⟨(mem_filter.mp hQA).2, hQp⟩, (mem_filter.mp hQA').2, hQp'⟩
  -- one corner for all clauses through the centres
  obtain ⟨v₀, hv₀, hsat⟩ := exists_sat_of_hall (cenCl F E) τ fun T hT hns =>
    hall_of_sparse hm h3 hτ3 hfree (hT.trans hCF)
      (hsp T (hT.trans hCF) ((card_le_card hT).trans hCs)) hns
  exact hE (bSat_of_clean hm hcl v₀ hv₀ fun x hx Q hQ hxQ _ =>
    hsat Q (mem_cenCl.mpr ⟨hQ, x, hx, hxQ⟩))

/-- **(L3) as a property of the formula**: every clause-free setting of at most three
variables is block-satisfiable on every centre set of at most `s` centres. -/
def BlockSat3 (F : Finset (Pattern n)) (s : ℕ) : Prop :=
  ∀ τ : Pattern n, τ.fixed.card ≤ 3 → (∀ Q ∈ F, ¬ Q.fixed ⊆ τ.fixed) →
    ∀ N : Finset (Fin n), N.card ≤ s → BSat F N τ.fixed

theorem threeValues_of_sparse {F : Finset (Pattern n)} (hm : TwoMeet F) {D s : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 7 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hsp : ∀ C ⊆ F, C.card ≤ D * s → 2 * C.card ≤ (C.biUnion Pattern.support).card) :
    BlockSat3 F s :=
  fun τ hτ3 hfree N hN => bSat_three_of_sparse hm h3 hdeg hlit hsp τ hτ3 hfree N hN

/-! ### The closed-set form -/

end Critical

end Cnf

end Redundancy
