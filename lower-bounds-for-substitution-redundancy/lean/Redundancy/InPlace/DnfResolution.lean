import Redundancy.InPlace.PointerWalkInPlace

/-!
# DRAT⁻ p-simulates DNF-resolution (Res(k) for every k, also unbounded)

* `DNFRefutes F V N w p L J`: a DNF-resolution refutation of `F` with `N` lines `L 0, …,
  L (N-1)`, justified by the inferences `J k`; every line is a set of at most `p` terms, every
  term a consistent set of at most `w` literals on the names `V`.  Rules: axioms of `F`, excluded
  middle, the true line, subsumption (weakening and ∧-elimination), cut on a term, ∧-introduction.
  `Res(k)` is the case `w = k`.
* `dnf_isDAG`: such a refutation with `N ≤ 2 ^ K` is a decision DAG (`IsDAG`) with `2 ^ K` nodes,
  at most `w + 1` branches and at most `max p 1` pieces per node.
* `dnf_walk`: hence a DRAT refutation on the names of `F` and `2K` fresh names.
* `dnf_restr`: DNF-resolution refutations are closed under restriction, line by line.
* **`drat_minus_simulates_dnf_resolution`**: hence a DRAT⁻ refutation of `F`, on exactly the names
  of `F`, of length `inplaceBound K (w + 1) (max p 1) |F|`: polynomial in `2 ^ K`, `w`, `p`, `|F|`,
  with no factor `2 ^ w`.
-/

namespace Redundancy.PointerWalk

open Finset SpareElimination TwoWorlds

variable {n K : ℕ}

/-! ### DNF-resolution

The definitions (`DNFLine`, `DNFInference`, `DNFOk`, `DNFRefutes`) are in
`PaperDefinitions.lean`; `negc T` is `T.image Lit.neg`. -/

/-! ### One node of a decision DAG -/

theorem negc_empty : negc (∅ : Finset (Lit n)) = ∅ := image_empty _

theorem negc_single (l : Lit n) : negc ({l} : Finset (Lit n)) = {l.neg} := image_singleton _ _

theorem negc_single_neg (l : Lit n) : negc ({l.neg} : Finset (Lit n)) = {l} := by
  rw [negc_single, SpareElimination.neg_neg]

/-- The conditions of `IsDAG` on the branches `B` of the node `t`. -/
def NodeOK (F : CNF n) (V : Fin n → Prop) (K : ℕ) (P : ℕ → CNF n) (t : ℕ)
    (B : Finset (Finset (Lit n) × Option ℕ)) : Prop :=
  (∀ q ∈ B, ∀ l ∈ q.1, V l.1) ∧ (∀ q ∈ B, ¬ Taut (negc q.1)) ∧
  (∀ G a G' a', (G, some a) ∈ B → (G', some a') ∈ B → a ≠ a' → ∃ l ∈ G, l.neg ∈ G') ∧
  RUP (F ∪ P t ∪ B.image fun q => negc q.1) ∅ ∧
  (∀ G a, (G, some a) ∈ B → t < a ∧ a < 2 ^ K ∧ ∀ R ∈ P a, RUP (F ∪ P t ∪ units G) R) ∧
  (∀ G, (G, none) ∈ B → RUP (F ∪ P t ∪ units G) ∅)

/-- A leaf: the pieces of the node conflict with `F` by unit propagation. -/
theorem nodeOK_leaf {F : CNF n} {V : Fin n → Prop} {P : ℕ → CNF n} {t : ℕ}
    (h : RUP (F ∪ P t) ∅) : NodeOK F V K P t {(∅, none)} := by
  refine ⟨?_, ?_, ?_, rup_mono subset_union_left h, ?_, fun G _ => rup_mono subset_union_left h⟩
  · intro q hq l hl
    rw [mem_singleton.mp hq] at hl
    exact absurd hl (notMem_empty l)
  · intro q hq
    rw [mem_singleton.mp hq]
    show ¬ Taut (negc ∅)
    rw [negc_empty]
    exact not_taut_empty
  · intro G a G' a' h1
    cases (Prod.mk.inj (mem_singleton.mp h1)).2
  · intro G a h1
    cases (Prod.mk.inj (mem_singleton.mp h1)).2

/-- One successor, whose pieces are subsumed by the pieces of the node. -/
theorem nodeOK_sub {F : CNF n} {V : Fin n → Prop} {P : ℕ → CNF n} {t a : ℕ} (h1 : t < a)
    (h2 : a < 2 ^ K) (h3 : ∀ R ∈ P a, ∃ R' ∈ P t, R' ⊆ R) :
    NodeOK F V K P t {(∅, some a)} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq l hl
    rw [mem_singleton.mp hq] at hl
    exact absurd hl (notMem_empty l)
  · intro q hq
    rw [mem_singleton.mp hq]
    show ¬ Taut (negc ∅)
    rw [negc_empty]
    exact not_taut_empty
  · intro G a₁ G' a₂ g1 g2 hne
    have e1 := (Prod.mk.inj (mem_singleton.mp g1)).2
    have e2 := (Prod.mk.inj (mem_singleton.mp g2)).2
    exact absurd (Option.some.inj (e1.trans e2.symm)) hne
  · refine rup_of_subset (D := ∅) (mem_union_right _ ?_) (Subset.refl _)
    exact mem_image.mpr ⟨(∅, some a), mem_singleton_self _, negc_empty⟩
  · intro G a₁ g1
    have e1 := Option.some.inj (Prod.mk.inj (mem_singleton.mp g1)).2
    subst e1
    refine ⟨h1, h2, fun R hR => ?_⟩
    obtain ⟨R', hR', hsub⟩ := h3 R hR
    exact rup_of_subset (mem_union_left _ (mem_union_right _ hR')) hsub
  · intro G g1
    cases (Prod.mk.inj (mem_singleton.mp g1)).2

/-- The branches of a split on the term `T`: `T` holds (go to `a₂`), or one of its literals fails
(go to `a₁`). -/
def splitBr (T : Finset (Lit n)) (a₁ a₂ : ℕ) : Finset (Finset (Lit n) × Option ℕ) :=
  insert (T, some a₂) (T.image fun l => (({l.neg} : Finset (Lit n)), some a₁))

theorem mem_splitBr {T : Finset (Lit n)} {a₁ a₂ : ℕ} {q : Finset (Lit n) × Option ℕ} :
    q ∈ splitBr T a₁ a₂ ↔ q = (T, some a₂) ∨ ∃ l ∈ T, q = ({l.neg}, some a₁) := by
  unfold splitBr
  rw [mem_insert, mem_image]
  constructor
  · rintro (h | ⟨l, hl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, rfl⟩
  · rintro (h | ⟨l, hl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, rfl⟩

theorem card_splitBr_le (T : Finset (Lit n)) (a₁ a₂ : ℕ) : (splitBr T a₁ a₂).card ≤ T.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

/-- A split node (cut, ∧-introduction). -/
theorem nodeOK_split {F : CNF n} {V : Fin n → Prop} {P : ℕ → CNF n} {t a₁ a₂ : ℕ}
    {T : Finset (Lit n)} (hTV : ∀ l ∈ T, V l.1) (hT : ¬ Taut (negc T))
    (h1 : t < a₁) (h1' : a₁ < 2 ^ K) (h2 : t < a₂) (h2' : a₂ < 2 ^ K)
    (hp1 : ∀ R ∈ P a₁, R ∈ P t ∨ ∀ l ∈ T, l.neg ∈ R)
    (hp2 : ∀ R ∈ P a₂, RUP (F ∪ P t ∪ units T) R) :
    NodeOK F V K P t (splitBr T a₁ a₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq l hl
    rcases mem_splitBr.mp hq with rfl | ⟨m, hm, rfl⟩
    · exact hTV l hl
    · rw [mem_singleton.mp hl]
      exact hTV m hm
  · intro q hq
    rcases mem_splitBr.mp hq with rfl | ⟨m, hm, rfl⟩
    · exact hT
    · show ¬ Taut (negc {m.neg})
      rw [negc_single_neg]
      exact not_taut_single m
  · intro G a G' a' g1 g2 hne
    rcases mem_splitBr.mp g1 with e1 | ⟨m, hm, e1⟩ <;>
      rcases mem_splitBr.mp g2 with e2 | ⟨m', hm', e2⟩
    · exact absurd (Option.some.inj ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)) hne
    · rw [(Prod.mk.inj e1).1, (Prod.mk.inj e2).1]
      exact ⟨m', hm', mem_singleton_self _⟩
    · rw [(Prod.mk.inj e1).1, (Prod.mk.inj e2).1]
      exact ⟨m.neg, mem_singleton_self _, by rwa [SpareElimination.neg_neg]⟩
    · exact absurd (Option.some.inj ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)) hne
  · refine rup_of_false fun b hb _ => ?_
    have hTb : T ⊆ b := by
      intro l hl
      have hmem : ({l} : Clause n) ∈
          F ∪ P t ∪ (splitBr T a₁ a₂).image fun q => negc q.1 :=
        mem_union_right _ (mem_image.mpr ⟨({l.neg}, some a₁),
          mem_splitBr.mpr (Or.inr ⟨l, hl, rfl⟩), negc_single_neg l⟩)
      exact hb.unit hmem (l := l) fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
    have hmem : negc T ∈ F ∪ P t ∪ (splitBr T a₁ a₂).image fun q => negc q.1 :=
      mem_union_right _ (mem_image.mpr ⟨(T, some a₂), mem_splitBr.mpr (Or.inl rfl), rfl⟩)
    exact hb.not_all_false hmem (false_negc hTb)
  · intro G a g1
    rcases mem_splitBr.mp g1 with e1 | ⟨m, hm, e1⟩
    · obtain ⟨rfl, e⟩ := Prod.mk.inj e1
      have e' := Option.some.inj e
      subst e'
      exact ⟨h2, h2', hp2⟩
    · obtain ⟨rfl, e⟩ := Prod.mk.inj e1
      have e' := Option.some.inj e
      subst e'
      refine ⟨h1, h1', fun R hR => ?_⟩
      rcases hp1 R hR with h | h
      · exact rup_of_subset (mem_union_left _ (mem_union_right _ h)) (Subset.refl _)
      · exact rup_of_subset (D := {m.neg})
          (mem_union_right _ (mem_image_of_mem _ (mem_singleton_self _)))
          (singleton_subset_iff.mpr (h m hm))
  · intro G g1
    rcases mem_splitBr.mp g1 with e1 | ⟨m, hm, e1⟩
    · cases (Prod.mk.inj e1).2
    · cases (Prod.mk.inj e1).2

/-! ### The decision DAG of a DNF-resolution refutation -/

/-- The branches of the node of a line with the given justification; line `i` is node
`N - 1 - i`. -/
def brOf (N : ℕ) : DNFInference n → Finset (Finset (Lit n) × Option ℕ)
  | .ax _ => {(∅, none)}
  | .em _ => {(∅, none)}
  | .top => {(∅, none)}
  | .sub i => {(∅, some (N - 1 - i))}
  | .cut i j T => splitBr T (N - 1 - i) (N - 1 - j)
  | .andI i j T₁ _ => splitBr T₁ (N - 1 - i) (N - 1 - j)

/-- The pieces of node `j`: the negations of the terms of line `N - 1 - j`; padding nodes carry
the empty clause. -/
def dagP (N : ℕ) (L : ℕ → DNFLine n) (j : ℕ) : CNF n :=
  if j < N then (L (N - 1 - j)).image negc else {∅}

/-- The branches of node `j`. -/
def dagBr (N : ℕ) (J : ℕ → DNFInference n) (j : ℕ) : Finset (Finset (Lit n) × Option ℕ) :=
  if j < N then brOf N (J (N - 1 - j)) else {(∅, none)}

theorem dnf_node {F : CNF n} {V : Fin n → Prop} {N w p : ℕ} {L : ℕ → DNFLine n} {J : ℕ → DNFInference n}
    (hπ : DNFRefutes F V N w p L J) (hN : N ≤ 2 ^ K) (t : ℕ) :
    NodeOK F V K (dagP N L) t (dagBr N J t) := by
  by_cases ht : t < N
  · have hk : N - 1 - t < N := by omega
    have hPt : dagP N L t = (L (N - 1 - t)).image negc := if_pos ht
    have hBt : dagBr N J t = brOf N (J (N - 1 - t)) := if_pos ht
    have hPa : ∀ i, i < N - 1 - t → t < N - 1 - i ∧ N - 1 - i < 2 ^ K ∧
        dagP N L (N - 1 - i) = (L i).image negc := by
      intro i hi
      refine ⟨by omega, by omega, ?_⟩
      unfold dagP
      rw [if_pos (by omega), show N - 1 - (N - 1 - i) = i from by omega]
    have hok := hπ.ok _ hk
    have hcons := hπ.cons _ hk
    have hvars := hπ.vars _ hk
    rw [hBt]
    generalize J (N - 1 - t) = I at hok
    generalize N - 1 - t = k at hk hPt hPa hok hcons hvars
    cases I with
    | ax C =>
      obtain ⟨hC, hL⟩ := hok
      refine nodeOK_leaf (rup_of_false fun b hb _ => ?_)
      refine hb.not_all_false (mem_union_left _ hC) fun l hl => ?_
      have hmem : ({l.neg} : Clause n) ∈ F ∪ dagP N L t := by
        rw [hPt, hL]
        exact mem_union_right _ (mem_image.mpr ⟨{l}, mem_image_of_mem _ hl, negc_single l⟩)
      exact hb.unit hmem (l := l.neg) fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
    | em l =>
      refine nodeOK_leaf (rup_of_false fun b hb _ => ?_)
      have hL : L k = {{l}, {l.neg}} := hok
      have m1 : ({l.neg} : Clause n) ∈ F ∪ dagP N L t := by
        rw [hPt, hL]
        exact mem_union_right _ (mem_image.mpr ⟨{l}, mem_insert_self _ _, negc_single l⟩)
      have m2 : ({l} : Clause n) ∈ F ∪ dagP N L t := by
        rw [hPt, hL]
        exact mem_union_right _ (mem_image.mpr ⟨{l.neg},
          mem_insert_of_mem (mem_singleton_self _), negc_single_neg l⟩)
      have b1 := hb.unit m1 (l := l.neg) fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
      have b2 := hb.unit m2 (l := l) fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
      exact hb.1 l b2 b1
    | top =>
      have hL : (∅ : Finset (Lit n)) ∈ L k := hok
      refine nodeOK_leaf (rup_of_subset (D := ∅) ?_ (Subset.refl _))
      rw [hPt]
      exact mem_union_right _ (mem_image.mpr ⟨∅, hL, negc_empty⟩)
    | sub i =>
      obtain ⟨hi, hs⟩ := hok
      obtain ⟨a1, a2, a3⟩ := hPa i hi
      refine nodeOK_sub a1 a2 fun R hR => ?_
      rw [a3] at hR
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hR
      obtain ⟨T', hT', hsub⟩ := hs T hT
      rw [hPt]
      exact ⟨negc T', mem_image_of_mem _ hT', image_subset_image hsub⟩
    | cut i j T =>
      obtain ⟨hi, hj, hT, hTV, -, h1, h2⟩ := hok
      obtain ⟨a1, a2, a3⟩ := hPa i hi
      obtain ⟨c1, c2, c3⟩ := hPa j hj
      refine nodeOK_split hTV hT a1 a2 c1 c2 (fun R hR => ?_) (fun R hR => ?_)
      · rw [a3] at hR
        obtain ⟨T', hT', rfl⟩ := mem_image.mp hR
        rcases mem_insert.mp (h1 hT') with rfl | h
        · exact Or.inr fun l hl => mem_image_of_mem _ hl
        · rw [hPt]
          exact Or.inl (mem_image_of_mem _ h)
      · rw [c3] at hR
        obtain ⟨T', hT', rfl⟩ := mem_image.mp hR
        rcases mem_union.mp (h2 hT') with h | h
        · refine rup_of_subset (mem_union_left _ (mem_union_right _ ?_)) (Subset.refl _)
          rw [hPt]
          exact mem_image_of_mem _ h
        · obtain ⟨l, hl, rfl⟩ := mem_image.mp h
          rw [negc_single_neg]
          exact rup_of_subset (mem_union_right _ (mem_image_of_mem _ hl)) (Subset.refl _)
    | andI i j T₁ T₂ =>
      obtain ⟨hi, hj, hm, h1, h2⟩ := hok
      obtain ⟨a1, a2, a3⟩ := hPa i hi
      obtain ⟨c1, c2, c3⟩ := hPa j hj
      have hT : ¬ Taut (negc T₁) := fun h =>
        hcons _ hm (taut_mono (image_subset_image subset_union_left) h)
      refine nodeOK_split (fun l hl => hvars _ hm l (mem_union_left _ hl)) hT a1 a2 c1 c2
        (fun R hR => ?_) (fun R hR => ?_)
      · rw [a3] at hR
        obtain ⟨T', hT', rfl⟩ := mem_image.mp hR
        rcases mem_insert.mp (h1 hT') with rfl | h
        · exact Or.inr fun l hl => mem_image_of_mem _ hl
        · rw [hPt]
          exact Or.inl (mem_image_of_mem _ h)
      · rw [c3] at hR
        obtain ⟨T', hT', rfl⟩ := mem_image.mp hR
        rcases mem_insert.mp (h2 hT') with rfl | h
        · refine rup_of_false fun b hb hf => ?_
          have hT'b : T' ⊆ b := sub_of_false_negc hf
          have hT₁b : T₁ ⊆ b := by
            intro l hl
            have hmem : ({l} : Clause n) ∈ F ∪ dagP N L t ∪ units T₁ :=
              mem_union_right _ (mem_image_of_mem _ hl)
            exact hb.unit hmem (l := l) fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
          have hmem : negc (T₁ ∪ T') ∈ F ∪ dagP N L t ∪ units T₁ := by
            rw [hPt]
            exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hm))
          exact hb.not_all_false hmem (false_negc (union_subset hT₁b hT'b))
        · refine rup_of_subset (mem_union_left _ (mem_union_right _ ?_)) (Subset.refl _)
          rw [hPt]
          exact mem_image_of_mem _ h
  · have hPt : dagP N L t = {∅} := if_neg ht
    have hBt : dagBr N J t = {(∅, none)} := if_neg ht
    rw [hBt]
    refine nodeOK_leaf (rup_of_subset (D := ∅) ?_ (Subset.refl _))
    rw [hPt]
    exact mem_union_right _ (mem_singleton_self _)

/-- **A DNF-resolution refutation is a decision DAG.** `N ≤ 2 ^ K` lines, terms of at most `w`
literals, at most `p` terms per line: a decision DAG with `2 ^ K` nodes, at most `w + 1` branches
and at most `max p 1` pieces per node. -/
theorem dnf_isDAG {F : CNF n} {V : Fin n → Prop} {N w p : ℕ} {L : ℕ → DNFLine n} {J : ℕ → DNFInference n}
    (hπ : DNFRefutes F V N w p L J) (hN : N ≤ 2 ^ K) :
    IsDAG F V K (w + 1) (max p 1) (dagP N L) (dagBr N J) := by
  have node := dnf_node hπ hN
  refine ⟨?_, ?_, ?_, ?_, ?_, fun t _ => (node t).1, fun t _ => (node t).2.1,
    fun t _ => (node t).2.2.1, fun t _ => (node t).2.2.2.1, fun t _ => (node t).2.2.2.2.1,
    fun t _ => (node t).2.2.2.2.2⟩
  · unfold dagP
    rw [if_pos hπ.pos, Nat.sub_zero, hπ.last, image_empty]
  · intro j _
    unfold dagP
    split_ifs with hj
    · exact (card_image_le.trans (hπ.terms _ (by omega))).trans (le_max_left _ _)
    · rw [card_singleton]
      exact le_max_right _ _
  · intro j _ D hD
    unfold dagP at hD
    split_ifs at hD with hj
    · obtain ⟨T, hT, rfl⟩ := mem_image.mp hD
      exact hπ.cons _ (by omega) T hT
    · rw [mem_singleton.mp hD]
      exact not_taut_empty
  · intro j _ D hD l hl
    unfold dagP at hD
    split_ifs at hD with hj
    · obtain ⟨T, hT, rfl⟩ := mem_image.mp hD
      exact hπ.vars _ (by omega) T hT l.neg (mem_negc.mp hl)
    · rw [mem_singleton.mp hD] at hl
      exact absurd hl (notMem_empty l)
  · intro t _
    unfold dagBr
    split_ifs with ht
    · have hk : N - 1 - t < N := by omega
      have hok := hπ.ok _ hk
      have hwd := hπ.width _ hk
      generalize J (N - 1 - t) = I at hok
      cases I with
      | ax C => exact (card_singleton _).trans_le (by omega)
      | em l => exact (card_singleton _).trans_le (by omega)
      | top => exact (card_singleton _).trans_le (by omega)
      | sub i => exact (card_singleton _).trans_le (by omega)
      | cut i j T =>
        obtain ⟨-, -, -, -, hw, -, -⟩ := hok
        exact (card_splitBr_le _ _ _).trans (Nat.add_le_add_right hw 1)
      | andI i j T₁ T₂ =>
        obtain ⟨-, -, hm, -, -⟩ := hok
        exact (card_splitBr_le _ _ _).trans (Nat.add_le_add_right
          ((card_le_card subset_union_left).trans (hwd _ hm)) 1)
    · exact (card_singleton _).trans_le (by omega)

/-- **DRAT simulates DNF-resolution with `2K` extra names.** A DNF-resolution refutation of `F`
with `N ≤ 2 ^ K` lines gives a DRAT run from `F` to the empty clause on the names of `F` and two
banks of `K` fresh names, of length polynomial in `2 ^ K`, `w`, `p`, `K`, `|F|`. -/
theorem dnf_walk {F : CNF n} {V : Fin n → Prop} {N w p : ℕ} {L : ℕ → DNFLine n} {J : ℕ → DNFInference n}
    (hF : VarsIn V F) (hπ : DNFRefutes F V N w p L J) (hN : N ≤ 2 ^ K)
    {Z Z' : Fin K → Fin n}
    (hZ : Function.Injective Z) (hZV : ∀ c, ¬ V (Z c)) (hZ' : Function.Injective Z')
    (hZ'V : ∀ c, ¬ V (Z' c)) (hZZ' : ∀ c c', Z c ≠ Z' c') :
    ∃ E Γ', Run (Step .RAT) (fun x => V x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') F E Γ' ∧
      (∅ : Clause n) ∈ Γ' ∧
      E.length ≤ (2 * (K + (2 ^ K + 2 ^ K * max p 1)) + F.card)
        + 2 ^ K * (2 * ((2 ^ K + (w + 1)) * K
            + (2 ^ K + 2 ^ K * max p 1) * (w + 1 + 1 + 2 ^ (K + 1)))
            + (F.card + (2 ^ K + 2 ^ K * max p 1)))
        + 2 ^ (K + 1) :=
  walk hF (dnf_isDAG hπ hN) hZ hZV hZ' hZ'V hZZ'

/-! ### Closure under restriction -/

/-- A term under a total assignment of the names `B`: the literals on `B` are erased. -/
def rT (B : Finset (Fin n)) (T : Finset (Lit n)) : Finset (Lit n) := T.filter fun l => l.1 ∉ B

/-- A line under the total assignment `cube B U` of the names `B`: the falsified terms are
dropped, the satisfied literals erased. -/
def rL (B U : Finset (Fin n)) (L : DNFLine n) : DNFLine n :=
  (L.filter fun T => ∀ l ∈ T, l.neg ∉ cube B U).image (rT B)

theorem mem_rL {B U : Finset (Fin n)} {L : DNFLine n} {T : Finset (Lit n)} :
    T ∈ rL B U L ↔ ∃ T₀ ∈ L, (∀ l ∈ T₀, l.neg ∉ cube B U) ∧ T = rT B T₀ := by
  unfold rL
  constructor
  · intro h
    obtain ⟨T₀, h0, rfl⟩ := mem_image.mp h
    exact ⟨T₀, (mem_filter.mp h0).1, (mem_filter.mp h0).2, rfl⟩
  · rintro ⟨T₀, h1, h2, rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨h1, h2⟩)

theorem cube_cons {B U : Finset (Fin n)} {l : Lit n} (h : l ∈ cube B U) : l.neg ∉ cube B U := by
  intro h'
  have e1 := (mem_cube.mp h).2
  have e2 : (!l.2) = decide (l.1 ∈ U) := (mem_cube.mp h').2
  rw [← e1] at e2
  revert e2
  cases l.2 <;> simp

theorem rT_single {B : Finset (Fin n)} {l : Lit n} (h : l.1 ∉ B) :
    rT B ({l} : Finset (Lit n)) = {l} :=
  filter_true_of_mem fun m hm => by rw [mem_singleton.mp hm]; exact h

theorem nf_single {B U : Finset (Fin n)} {l : Lit n} (h : l.1 ∉ B) :
    ∀ m ∈ ({l} : Finset (Lit n)), m.neg ∉ cube B U := by
  intro m hm hc
  rw [mem_singleton.mp hm] at hc
  exact h (mem_cube.mp hc).1

/-- A one-literal term satisfied by the assignment becomes the true term. -/
theorem rL_top {B U : Finset (Fin n)} {L : DNFLine n} {m : Lit n} (hm : m ∈ cube B U)
    (hL : ({m} : Finset (Lit n)) ∈ L) : (∅ : Finset (Lit n)) ∈ rL B U L := by
  refine mem_rL.mpr ⟨{m}, hL, fun l hl => ?_, ?_⟩
  · rw [mem_singleton.mp hl]
    exact cube_cons hm
  · refine (filter_eq_empty_iff.mpr fun l hl => ?_).symm
    rw [mem_singleton.mp hl]
    exact not_not.mpr (mem_cube.mp hm).1

theorem rL_insert {B U : Finset (Fin n)} {L' L : DNFLine n} {T : Finset (Lit n)}
    (h : L' ⊆ insert T L) : rL B U L' ⊆ insert (rT B T) (rL B U L) := by
  intro T' hT'
  obtain ⟨T₀, h0, hn0, rfl⟩ := mem_rL.mp hT'
  rcases mem_insert.mp (h h0) with rfl | h1
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_rL.mpr ⟨T₀, h1, hn0, rfl⟩)

/-- If the term `T` is falsified, a premise `A ∨ T` restricts to a subline of the conclusion. -/
theorem rL_falsified {B U : Finset (Fin n)} {L' L : DNFLine n} {T : Finset (Lit n)}
    (h : L' ⊆ insert T L) (hT : ¬ ∀ l ∈ T, l.neg ∉ cube B U) :
    ∀ T' ∈ rL B U L', ∃ T'' ∈ rL B U L, T'' ⊆ T' := by
  intro T' hT'
  obtain ⟨T₀, h0, hn0, rfl⟩ := mem_rL.mp hT'
  rcases mem_insert.mp (h h0) with rfl | h1
  · exact absurd hn0 hT
  · exact ⟨rT B T₀, mem_rL.mpr ⟨T₀, h1, hn0, rfl⟩, Subset.refl _⟩

/-- Every inference restricts to an inference. -/
theorem ok_restr (B U : Finset (Fin n)) {F : CNF n} {V : Fin n → Prop} {w : ℕ} {L : ℕ → DNFLine n}
    {k : ℕ} {I : DNFInference n} (h : DNFOk F V w L k I) :
    ∃ I', DNFOk (restr B U F) (fun x => V x ∧ x ∉ B) w (fun k => rL B U (L k)) k I' := by
  cases I with
  | ax C =>
    obtain ⟨hC, hL⟩ := h
    by_cases hd : Disjoint C (cube B U)
    · refine ⟨.ax (C.filter fun l => l.1 ∉ B), mem_restr.mpr ⟨C, hC, hd, rfl⟩, ?_⟩
      show rL B U (L k) = _
      ext T
      rw [mem_rL, hL]
      constructor
      · rintro ⟨T₀, h0, hnf, rfl⟩
        obtain ⟨l, hl, rfl⟩ := mem_image.mp h0
        have hlB : l.1 ∉ B := fun hB =>
          hnf l (mem_singleton_self _) (neg_mem_cube hB (disjoint_left.mp hd hl))
        exact mem_image.mpr ⟨l, mem_filter.mpr ⟨hl, hlB⟩, (rT_single hlB).symm⟩
      · intro hT
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hT
        obtain ⟨hl, hlB⟩ := mem_filter.mp hl
        exact ⟨{l}, mem_image_of_mem _ hl, nf_single hlB, (rT_single hlB).symm⟩
    · obtain ⟨l, hl, hlc⟩ := not_disjoint_iff.mp hd
      refine ⟨.top, rL_top hlc ?_⟩
      rw [hL]
      exact mem_image_of_mem _ hl
  | em l =>
    have hL : L k = {{l}, {l.neg}} := h
    by_cases hB : l.1 ∈ B
    · by_cases hc : l ∈ cube B U
      · refine ⟨.top, rL_top hc ?_⟩
        rw [hL]
        exact mem_insert_self _ _
      · refine ⟨.top, rL_top (neg_mem_cube hB hc) ?_⟩
        rw [hL]
        exact mem_insert_of_mem (mem_singleton_self _)
    · have hB' : l.neg.1 ∉ B := hB
      refine ⟨.em l, ?_⟩
      show rL B U (L k) = _
      ext T
      rw [mem_rL, hL]
      constructor
      · rintro ⟨T₀, h0, -, rfl⟩
        rcases mem_insert.mp h0 with rfl | h0
        · rw [rT_single hB]
          exact mem_insert_self _ _
        · rw [mem_singleton.mp h0, rT_single hB']
          exact mem_insert_of_mem (mem_singleton_self _)
      · intro hT
        rcases mem_insert.mp hT with rfl | hT
        · exact ⟨{l}, mem_insert_self _ _, nf_single hB, (rT_single hB).symm⟩
        · rw [mem_singleton.mp hT]
          exact ⟨{l.neg}, mem_insert_of_mem (mem_singleton_self _), nf_single hB',
            (rT_single hB').symm⟩
  | top =>
    have hL : (∅ : Finset (Lit n)) ∈ L k := h
    exact ⟨.top, mem_rL.mpr ⟨∅, hL, fun l hl => absurd hl (notMem_empty l),
      (filter_empty _).symm⟩⟩
  | sub i =>
    obtain ⟨hi, hs⟩ := h
    refine ⟨.sub i, hi, fun T hT => ?_⟩
    obtain ⟨T₀, h0, hnf, rfl⟩ := mem_rL.mp hT
    obtain ⟨T', hT', hsub⟩ := hs T₀ h0
    exact ⟨rT B T', mem_rL.mpr ⟨T', hT', fun l hl => hnf l (hsub hl), rfl⟩,
      filter_subset_filter _ hsub⟩
  | cut i j T =>
    obtain ⟨hi, hj, hT, hTV, hTw, h1, h2⟩ := h
    by_cases hnf : ∀ l ∈ T, l.neg ∉ cube B U
    · refine ⟨.cut i j (rT B T), hi, hj,
        fun ht => hT (taut_mono (image_subset_image (filter_subset _ _)) ht),
        fun l hl => ⟨hTV l (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩,
        (card_filter_le _ _).trans hTw, rL_insert h1, ?_⟩
      intro T' hT'
      obtain ⟨T₀, h0, hn0, rfl⟩ := mem_rL.mp hT'
      rcases mem_union.mp (h2 h0) with h3 | h3
      · exact mem_union_left _ (mem_rL.mpr ⟨T₀, h3, hn0, rfl⟩)
      · obtain ⟨l, hl, rfl⟩ := mem_image.mp h3
        have hlB : l.1 ∉ B := by
          intro hB
          by_cases hc : l ∈ cube B U
          · exact hn0 l.neg (mem_singleton_self _) (by rwa [SpareElimination.neg_neg])
          · exact hnf l hl (neg_mem_cube hB hc)
        have hlB' : l.neg.1 ∉ B := hlB
        exact mem_union_right _ (mem_image.mpr ⟨l, mem_filter.mpr ⟨hl, hlB⟩,
          (rT_single hlB').symm⟩)
    · exact ⟨.sub i, hi, rL_falsified h1 hnf⟩
  | andI i j T₁ T₂ =>
    obtain ⟨hi, hj, hm, h1, h2⟩ := h
    by_cases hn1 : ∀ l ∈ T₁, l.neg ∉ cube B U
    · by_cases hn2 : ∀ l ∈ T₂, l.neg ∉ cube B U
      · refine ⟨.andI i j (rT B T₁) (rT B T₂), hi, hj, ?_, rL_insert h1, rL_insert h2⟩
        refine mem_rL.mpr ⟨T₁ ∪ T₂, hm, fun l hl => ?_, (filter_union _ _ _).symm⟩
        rcases mem_union.mp hl with hl | hl
        · exact hn1 l hl
        · exact hn2 l hl
      · exact ⟨.sub j, hj, rL_falsified h2 hn2⟩
    · exact ⟨.sub i, hi, rL_falsified h1 hn1⟩

/-- **DNF-resolution is closed under restriction.** The lines of a refutation of `F`, restricted
by a total assignment of the names `B`, are the lines of a refutation of `F|ρ` with the same
number of lines and the same bounds, on names outside `B`. -/
theorem dnf_restr (B U : Finset (Fin n)) {F : CNF n} {V : Fin n → Prop} {N w p : ℕ}
    {L : ℕ → DNFLine n} {J : ℕ → DNFInference n} (hπ : DNFRefutes F V N w p L J) :
    ∃ J', DNFRefutes (restr B U F) (fun x => V x ∧ x ∉ B) N w p
      (fun k => rL B U (L k)) J' := by
  have hex : ∀ k, ∃ I', k < N →
      DNFOk (restr B U F) (fun x => V x ∧ x ∉ B) w (fun k => rL B U (L k)) k I' := by
    intro k
    by_cases hk : k < N
    · obtain ⟨I', h⟩ := ok_restr B U (hπ.ok k hk)
      exact ⟨I', fun _ => h⟩
    · exact ⟨.top, fun h => absurd h hk⟩
  choose J' hJ' using hex
  refine ⟨J', hπ.pos, ?_, hJ', ?_, ?_, ?_, ?_⟩
  · show rL B U (L (N - 1)) = ∅
    rw [hπ.last]
    rfl
  · intro k hk T hT
    obtain ⟨T₀, h0, -, rfl⟩ := mem_rL.mp hT
    exact fun ht => hπ.cons k hk T₀ h0 (taut_mono (image_subset_image (filter_subset _ _)) ht)
  · intro k hk T hT l hl
    obtain ⟨T₀, h0, -, rfl⟩ := mem_rL.mp hT
    exact ⟨hπ.vars k hk T₀ h0 l (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
  · intro k hk T hT
    obtain ⟨T₀, h0, -, rfl⟩ := mem_rL.mp hT
    exact (card_filter_le _ _).trans (hπ.width k hk T₀ h0)
  · intro k hk
    exact (card_image_le.trans (card_le_card (filter_subset _ _))).trans (hπ.terms k hk)

/-! ### The theorem -/

/-- **DRAT⁻ p-simulates DNF-resolution** (terms of any width; `Res(k)` is `w = k`).
`F` without tautologies, two disjoint banks of `K` names that occur in `F`.  A DNF-resolution
refutation of `F` with `N ≤ 2 ^ K` lines, at most `p` terms per line and at most `w` literals
per term gives a DRAT⁻ refutation of `F` of length at most `inplaceBound K (w + 1) (max p 1) |F|`,
which is polynomial in `2 ^ K`, `w`, `p` and `|F|` (there is no factor `2 ^ w`). -/
theorem drat_minus_simulates_dnf_resolution {F : CNF n} (hF : TautFree F)
    {Z Z' : Fin K → Fin n} (hZ : Function.Injective Z)
    (hZ' : Function.Injective Z') (hZZ' : ∀ c c', Z c ≠ Z' c') (hZo : ∀ c, Occurs F (Z c))
    (hZ'o : ∀ c, Occurs F (Z' c)) {N w p : ℕ} {L : ℕ → DNFLine n} {J : ℕ → DNFInference n}
    (hπ : DNFRefutes F (Occurs F) N w p L J) (hN : N ≤ 2 ^ K) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ inplaceBound K (w + 1) (max p 1) F.card :=
  walk_inplace hF hZ hZ' hZZ' hZo hZ'o fun U _ => by
    obtain ⟨J', h'⟩ := dnf_restr (bank Z Z') U hπ
    exact ⟨_, _, dnf_isDAG h' hN⟩

/-- The same without explicit banks: it suffices that `F` has `2K` names, `2 ^ K ≥ N`. -/
theorem drat_minus_simulates_dnf_resolution' {F : CNF n} (hF : TautFree F)
    {S : Finset (Fin n)} (hS : ∀ x ∈ S, Occurs F x) (hK : 2 * K ≤ S.card)
    {N w p : ℕ} {L : ℕ → DNFLine n} {J : ℕ → DNFInference n}
    (hπ : DNFRefutes F (Occurs F) N w p L J) (hN : N ≤ 2 ^ K) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ inplaceBound K (w + 1) (max p 1) F.card := by
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hK
  have hmem : ∀ i, t.orderEmbOfFin htc i ∈ S := fun i => hts (orderEmbOfFin_mem t htc i)
  refine drat_minus_simulates_dnf_resolution hF
    (Z := fun c => t.orderEmbOfFin htc ⟨c, by have := c.2; omega⟩)
    (Z' := fun c => t.orderEmbOfFin htc ⟨K + c, by have := c.2; omega⟩)
    ?_ ?_ ?_ (fun c => hS _ (hmem _)) (fun c => hS _ (hmem _)) hπ hN
  · intro c c' h
    have h1 := congrArg Fin.val ((t.orderEmbOfFin htc).injective h)
    exact Fin.ext h1
  · intro c c' h
    have h1 : K + (c : ℕ) = K + c' := congrArg Fin.val ((t.orderEmbOfFin htc).injective h)
    exact Fin.ext (by omega)
  · intro c c' h
    have h1 : (c : ℕ) = K + c' := congrArg Fin.val ((t.orderEmbOfFin htc).injective h)
    have := c.2
    omega

end Redundancy.PointerWalk

