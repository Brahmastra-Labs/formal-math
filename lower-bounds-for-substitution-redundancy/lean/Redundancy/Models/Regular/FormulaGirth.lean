import Redundancy.Models.Regular.Formula

/-!
# No short configuration and girth

"No short configuration" is "no Berge cycle of length 2, 3 or 4". Serves Appendix A.
-/

/-! ## Short configurations and Berge cycles

Let `V t` be the set of variables of clause `t`. A **Berge cycle of length
`k ≥ 2`** is a list of `k` distinct clauses `c₀, …, c_{k−1}` and `k` distinct variables
`x₀, …, x_{k−1}` with `xᵢ ∈ V(cᵢ) ∩ V(c_{i+1})` (indices mod `k`): `BergeCycle V S k`. It is the
same thing as a cycle of length `2k` in the bipartite clause–variable incidence graph. So:

* length 2: two clauses sharing two variables (a 4-cycle of the incidence graph);
* length 3: a triangle `C₁, C₂, C₃` with three distinct shared variables (a 6-cycle);
* length 4: an 8-cycle of the incidence graph.

* `card_biUnion_le_of_berge`: the clauses of a Berge cycle of length `k`, each of at most three
  variables, read at most `2k` variables.
* `berge_of_short`: if every clause has at least three variables, any `1 ≤ j ≤ 4` clauses on
  at most `2j` variables contain a Berge cycle of length 2, 3 or 4.
* **`girth_iff`**: for clauses of exactly three variables, "any `1 ≤ j ≤ 4` clauses read at
  least `2j + 1` variables" ⟺ "no Berge cycle of length 2, 3 or 4" ⟺ the hypergraph is linear
  of girth at least 5 ⟺ the incidence graph has girth at least 10.
* `FSimple.occurs`, `FSimple.support_card`, `FSimple.inter_le_one`: every literal occurs
  (`P ≥ 1`), the three variables of a clause are distinct, two clauses share at most one
  variable. -/

namespace Redundancy

namespace Cnf

namespace Girth

open Finset

variable {ι α : Type*}

/-- **A Berge cycle of length `k`** among the sets `V t`, `t ∈ S`: distinct `c₀ … c_{k−1} ∈ S`
and distinct `x₀ … x_{k−1}` with `xᵢ ∈ V(cᵢ) ∩ V(c_{i+1 mod k})`. -/
def BergeCycle (V : ι → Finset α) (S : Finset ι) (k : ℕ) : Prop :=
  ∃ (c : Fin k → ι) (x : Fin k → α), Function.Injective c ∧ Function.Injective x ∧
    ∀ i, c i ∈ S ∧ x i ∈ V (c i) ∧ x i ∈ V (c (finRotate k i))

theorem BergeCycle.mono {V : ι → Finset α} {S S' : Finset ι} {k : ℕ} (h : BergeCycle V S k)
    (hS : S ⊆ S') : BergeCycle V S' k := by
  obtain ⟨c, x, hc, hx, h⟩ := h
  exact ⟨c, x, hc, hx, fun i => ⟨hS (h i).1, (h i).2⟩⟩

theorem finRotate_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [finRotate_apply]
  intro h
  have h1 : (1 : Fin (m + 2)) = 0 := by
    have := congrArg (fun j => j - i) h
    simp at this
  exact absurd h1 (by simp)

/-! ### Small Berge cycles from explicit data -/

theorem berge2 {V : ι → Finset α} {S : Finset ι} {a b : ι}
    {x y : α} (hab : a ≠ b) (hxy : x ≠ y) (ha : a ∈ S) (hb : b ∈ S)
    (hxa : x ∈ V a) (hxb : x ∈ V b) (hya : y ∈ V a) (hyb : y ∈ V b) : BergeCycle V S 2 := by
  refine ⟨![a, b], ![x, y], ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact ⟨ha, hxa, hxb⟩
    · exact ⟨hb, hyb, hya⟩

theorem berge3 {V : ι → Finset α} {S : Finset ι} {a b c : ι}
    {x y z : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hxa : x ∈ V a) (hxb : x ∈ V b) (hyb : y ∈ V b) (hyc : y ∈ V c) (hzc : z ∈ V c)
    (hza : z ∈ V a) : BergeCycle V S 3 := by
  refine ⟨![a, b, c], ![x, y, z], ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact ⟨ha, hxa, hxb⟩
    · exact ⟨hb, hyb, hyc⟩
    · exact ⟨hc, hzc, hza⟩

theorem berge4 {V : ι → Finset α} {S : Finset ι} {a b c d : ι}
    {x y z w : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hxa : x ∈ V a) (hxb : x ∈ V b) (hyb : y ∈ V b) (hyc : y ∈ V c)
    (hzc : z ∈ V c) (hzd : z ∈ V d) (hwd : w ∈ V d) (hwa : w ∈ V a) : BergeCycle V S 4 := by
  refine ⟨![a, b, c, d], ![x, y, z, w], ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact ⟨ha, hxa, hxb⟩
    · exact ⟨hb, hyb, hyc⟩
    · exact ⟨hc, hzc, hzd⟩
    · exact ⟨hd, hwd, hwa⟩

variable [DecidableEq ι] [DecidableEq α] {V : ι → Finset α} {S : Finset ι}

/-! ### A Berge cycle is a short configuration -/

/-- **The `k` clauses of a Berge cycle read at most `2k` variables.** -/
theorem card_biUnion_le_of_berge {k : ℕ} (hk : 2 ≤ k) (h3 : ∀ t ∈ S, (V t).card ≤ 3)
    (h : BergeCycle V S k) : ∃ E ⊆ S, E.card = k ∧ (E.biUnion V).card ≤ 2 * k := by
  obtain ⟨c, x, hc, hx, h⟩ := h
  refine ⟨univ.image c, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp ht
    exact (h i).1
  · rw [card_image_of_injective _ hc, card_univ, Fintype.card_fin]
  · rw [image_biUnion]
    have hsub : (univ : Finset (Fin k)).biUnion (fun i => V (c i)) ⊆
        (univ : Finset (Fin k)).biUnion fun i => (V (c i)).erase (x i) := by
      intro y hy
      obtain ⟨i, -, hyi⟩ := mem_biUnion.mp hy
      by_cases hyx : y = x i
      · subst hyx
        exact mem_biUnion.mpr ⟨finRotate k i, mem_univ _, mem_erase.mpr
          ⟨fun e => finRotate_ne hk i (hx e).symm, (h i).2.2⟩⟩
      · exact mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr ⟨hyx, hyi⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have : ∀ i ∈ (univ : Finset (Fin k)), ((V (c i)).erase (x i)).card ≤ 2 := fun i _ => by
      rw [card_erase_of_mem (h i).2.1]
      have := h3 _ (h i).1
      omega
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ### A minimal short configuration contains a short Berge cycle -/

/-- In a minimal short configuration every clause shares, with another clause, a variable
different from any given one. -/
theorem exists_shared {E : Finset ι} (h2 : 2 ≤ E.card)
    (hs : (E.biUnion V).card ≤ 2 * E.card)
    (hmin : ∀ E' ⊂ E, E'.Nonempty → 2 * E'.card < (E'.biUnion V).card)
    (h3 : ∀ t ∈ E, 3 ≤ (V t).card) {X : ι} (hX : X ∈ E) (u : α) :
    ∃ T ∈ E, T ≠ X ∧ ∃ v, v ∈ V X ∧ v ∈ V T ∧ v ≠ u := by
  have hc : (E.erase X).card = E.card - 1 := card_erase_of_mem hX
  have hm := hmin (E.erase X) (erase_ssubset hX) (card_pos.mp (by omega))
  have hU : E.biUnion V = V X ∪ (E.erase X).biUnion V := by
    conv_lhs => rw [← insert_erase hX, biUnion_insert]
  have hci := card_union_add_card_inter (V X) ((E.erase X).biUnion V)
  rw [← hU] at hci
  have h3X := h3 X hX
  have hI : 2 ≤ (V X ∩ (E.erase X).biUnion V).card := by omega
  have hI' : 0 < ((V X ∩ (E.erase X).biUnion V).erase u).card := by
    have := pred_card_le_card_erase (s := V X ∩ (E.erase X).biUnion V) (a := u)
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hI'
  obtain ⟨hvu, hv⟩ := mem_erase.mp hv
  obtain ⟨hvX, hvB⟩ := mem_inter.mp hv
  obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hvB
  obtain ⟨hTX, hTE⟩ := mem_erase.mp hT
  exact ⟨T, hTE, hTX, v, hvX, hvT, hvu⟩

/-- **A minimal short configuration of at least two clauses contains a Berge cycle of length
2, 3 or 4.** -/
theorem berge_of_minShort {E : Finset ι} (h2 : 2 ≤ E.card) (h4 : E.card ≤ 4)
    (hs : (E.biUnion V).card ≤ 2 * E.card)
    (hmin : ∀ E' ⊂ E, E'.Nonempty → 2 * E'.card < (E'.biUnion V).card)
    (h3 : ∀ t ∈ E, 3 ≤ (V t).card) : ∃ k, 2 ≤ k ∧ k ≤ 4 ∧ BergeCycle V E k := by
  obtain ⟨A, hA⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨u₀, -⟩ := card_pos.mp (show 0 < (V A).card from by have := h3 A hA; omega)
  obtain ⟨Y, hY, hYA, y, hyA, hyY, -⟩ := exists_shared h2 hs hmin h3 hA u₀
  obtain ⟨Z, hZ, hZA, z, hzA, hzZ, hzy⟩ := exists_shared h2 hs hmin h3 hA y
  by_cases hZY : Z = Y
  · subst hZY
    exact ⟨2, le_rfl, by norm_num, berge2 hZA.symm (Ne.symm hzy) hA hZ hyA hyY hzA hzZ⟩
  obtain ⟨T, hT, hTY, y', hy'Y, hy'T, hy'y⟩ := exists_shared h2 hs hmin h3 hY y
  by_cases hTA : T = A
  · subst hTA
    exact ⟨2, le_rfl, by norm_num, berge2 hYA.symm (Ne.symm hy'y) hT hY hyA hyY hy'T hy'Y⟩
  by_cases hy'z : y' = z
  · subst hy'z
    exact ⟨2, le_rfl, by norm_num, berge2 hYA.symm (Ne.symm hzy) hA hY hyA hyY hzA hy'Y⟩
  by_cases hTZ : T = Z
  · subst hTZ
    exact ⟨3, by norm_num, by norm_num, berge3 hYA.symm (Ne.symm hTY) hZA (Ne.symm hy'y) hy'z
      hzy hA hY hT hyA hyY hy'Y hy'T hzZ hzA⟩
  obtain ⟨T', hT', hT'Z, z', hz'Z, hz'T', hz'z⟩ := exists_shared h2 hs hmin h3 hZ z
  by_cases hT'A : T' = A
  · subst hT'A
    exact ⟨2, le_rfl, by norm_num, berge2 hZA.symm (Ne.symm hz'z) hT' hZ hzA hzZ hz'T' hz'Z⟩
  by_cases hz'y : z' = y
  · subst hz'y
    exact ⟨2, le_rfl, by norm_num, berge2 hZA.symm hzy hA hZ hzA hzZ hyA hz'Z⟩
  by_cases hT'Y : T' = Y
  · subst hT'Y
    exact ⟨3, by norm_num, by norm_num, berge3 hZA.symm (Ne.symm hT'Z) hYA (Ne.symm hz'z) hz'y
      (Ne.symm hzy) hA hZ hT' hzA hzZ hz'Z hz'T' hyY hyA⟩
  by_cases hy'z' : y' = z'
  · subst hy'z'
    exact ⟨3, by norm_num, by norm_num, berge3 hYA.symm (Ne.symm hZY) hZA (Ne.symm hy'y) hy'z
      hzy hA hY hZ hyA hyY hy'Y hz'Z hzZ hzA⟩
  by_cases hT'T : T' = T
  · subst hT'T
    exact ⟨4, by norm_num, le_rfl, berge4 hYA.symm (Ne.symm hT'A) hZA.symm (Ne.symm hTY)
      (Ne.symm hZY) hTZ (Ne.symm hy'y) (Ne.symm hz'y) (Ne.symm hzy) hy'z' hy'z hz'z hA hY hT'
      hZ hyA hyY hy'Y hy'T hz'T' hz'Z hzZ hzA⟩
  exfalso
  have hsub : ({A, Y, Z, T, T'} : Finset ι) ⊆ E := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({A, Y, Z, T, T'} : Finset ι).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton]
    · simpa using Ne.symm hT'T
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hTZ, Ne.symm hT'Z⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hZY, Ne.symm hTY, Ne.symm hT'Y⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hYA, Ne.symm hZA, Ne.symm hTA, Ne.symm hT'A⟩
  have := card_le_card hsub
  omega

/-- **Any `1 ≤ j ≤ 4` clauses of at least three variables on at most `2j` variables contain a
Berge cycle of length 2, 3 or 4.** -/
theorem berge_of_short (h3 : ∀ t ∈ S, 3 ≤ (V t).card) :
    ∀ E : Finset ι, E ⊆ S → E.Nonempty → E.card ≤ 4 → (E.biUnion V).card ≤ 2 * E.card →
      ∃ k, 2 ≤ k ∧ k ≤ 4 ∧ BergeCycle V S k := by
  intro E
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hES hne h4 hs
    by_cases hmin : ∀ E' ⊂ E, E'.Nonempty → 2 * E'.card < (E'.biUnion V).card
    · have h2 : 2 ≤ E.card := by
        by_contra hlt
        have h1 : E.card = 1 := by have := hne.card_pos; omega
        obtain ⟨t, rfl⟩ := card_eq_one.mp h1
        rw [singleton_biUnion, card_singleton] at hs
        have := h3 t (hES (mem_singleton_self t))
        omega
      obtain ⟨k, hk2, hk4, hk⟩ := berge_of_minShort h2 h4 hs hmin fun t ht => h3 t (hES ht)
      exact ⟨k, hk2, hk4, hk.mono hES⟩
    · push Not at hmin
      obtain ⟨E', hE', hne', hs'⟩ := hmin
      exact ih E' hE' (hE'.subset.trans hES) hne' ((card_le_card hE'.subset).trans h4) hs'

/-- **Girth.** For sets of exactly three elements: any `1 ≤ j ≤ 4` of them have at least
`2j + 1` elements in all, if and only if there is no Berge cycle of length 2, 3 or 4. -/
theorem girth_iff (h3 : ∀ t ∈ S, (V t).card = 3) :
    (∀ E ⊆ S, E.Nonempty → E.card ≤ 4 → 2 * E.card + 1 ≤ (E.biUnion V).card) ↔
      ∀ k, 2 ≤ k → k ≤ 4 → ¬ BergeCycle V S k := by
  constructor
  · intro h k hk2 hk4 hc
    obtain ⟨E, hES, hEk, hE⟩ := card_biUnion_le_of_berge hk2 (fun t ht => (h3 t ht).le) hc
    have := h E hES (card_pos.mp (by omega)) (by omega)
    omega
  · intro h E hES hne h4
    by_contra hlt
    obtain ⟨k, hk2, hk4, hk⟩ := berge_of_short (fun t ht => (h3 t ht).ge) E hES hne h4
      (by omega)
    exact h k hk2 hk4 hk

end Girth

end Cnf

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Finset RandomXor Girth

variable {P N : ℕ}

/-! ### Simple regular formulas and simple samples -/

/-- **Every literal occurs** in a simple regular formula with `P ≥ 1`. -/
theorem FSimple.occurs {F : Finset (Pattern (N * 3))} (h : FSimple P N F) (hP : 1 ≤ P)
    (l : Fin (N * 3) × Bool) : ∃ Q ∈ F, l ∈ Q.fixed := by
  have hpos : 0 < (F.filter fun Q => l ∈ Q.fixed).card := by rw [h.reg l]; exact hP
  obtain ⟨Q, hQ⟩ := card_pos.mp hpos
  exact ⟨Q, (mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩

end Regular

end Redundancy
