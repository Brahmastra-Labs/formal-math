import Redundancy.InPlace.DnfResolution

/-!
# Few pivot names ⇒ decision DAG (the core of Theorem 16(b))

A DRAT run with deletion in which every non-RUP step is RAT on a pivot whose name is one of the
`k` names `m 0, …, m (k-1)` (`Run (PivotStep (univ.image m))`) and which reaches the empty clause
yields a guard-list decision DAG (`IsDAG`, the source object of `walk`) with
`2 ^ k * (T + k + 2)` nodes, `T` the number of steps.  This is the converse of `walk`.

Nodes are `j = q * 2 ^ k + v`, `v < 2 ^ k` coding a total assignment of the pivot names:
* blocks `q ≤ k`: a decision tree reading the pivot names (`q < k` reads `m q`); pieces are the
  units of the first `q` bits of `v`;
* blocks `q = k + 1 + t`, `t ≤ T`: the layer of time `t`; pieces are the clause set `Γ_t`
  restricted by the assignment `v` (`rst`): no pivot name occurs;
* a RUP addition or a deletion moves `(t, v)` to `(t + 1, v)`; a RAT addition of `C` on the
  pivot `p`, false under `v`, branches on the literals of `C` outside the pivot names:
  some literal true ⇒ `(t + 1, v)`, all false ⇒ `(t + 1, v with p flipped)`.

* `rup_rst`: unit propagation commutes with restriction by an assignment.
* `layers_dag`: the DAG, from a sequence of clause sets.
* **`few_pivots_decision_dag`**: the DAG, from a run.
* **`few_pivots_normal_form`**: composed with `walk`: the run is re-proved by a DRAT run on the
  same names and two banks of `K` fresh pointer names.
-/

namespace Redundancy.PointerWalk

open Finset SpareElimination TwoWorlds

variable {n k : ℕ}

/-! ### Runs with pivots in `M`

The step predicate is `PivotStep M` of `PaperDefinitions.lean`: a clause that is not RUP is RAT on
a pivot whose name is in `M`. -/

theorem pivotStep_step {M : Finset (Fin n)} {Γ : CNF n} {C : Clause n} (h : PivotStep M Γ C) :
    Step .RAT Γ C :=
  h.elim Or.inl fun ⟨p, _, hp⟩ => Or.inr ⟨p, hp⟩

theorem mstep_univ {Γ : CNF n} {C : Clause n} (h : Step .RAT Γ C) : PivotStep univ Γ C :=
  h.elim Or.inl fun ⟨p, hp⟩ => Or.inr ⟨p, mem_univ _, hp⟩

/-- A run with pivots in `M` is a DRAT run. -/
theorem mrun_run {M : Finset (Fin n)} {V : Fin n → Prop} {Γ Γ' : CNF n} {E : List (DStep n)}
    (h : Run (PivotStep M) V Γ E Γ') : Run (Step .RAT) V Γ E Γ' :=
  run_mono (fun _ _ _ h => pivotStep_step h) (fun _ h => h) h

/-! ### Small facts -/

theorem neg_var_cases {l p : Lit n} (h : l.1 = p.1) : l = p ∨ l = p.neg := by
  rcases l with ⟨x, a⟩
  rcases p with ⟨y, b⟩
  have h' : x = y := h
  subst h'
  cases a <;> cases b <;> simp [Lit.neg]

theorem not_taut_singleton (l : Lit n) : ¬ Taut ({l} : Clause n) := by
  rintro ⟨x, h1, h2⟩
  have e := (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm
  cases e

theorem model_unit_mem {Γ : CNF n} {b : Finset (Lit n)} (hb : Model Γ b) {l : Lit n}
    (h : ({l} : Clause n) ∈ Γ) : l ∈ b :=
  hb.unit h fun _ h1 h2 => absurd (mem_singleton.mp h1) h2

/-! ### Restriction by an assignment -/

/-- `A` is a total consistent assignment of the names `M`, as a set of literals. -/
structure IsAsg (M : Finset (Fin n)) (A : Finset (Lit n)) : Prop where
  var : ∀ l ∈ A, l.1 ∈ M
  total : ∀ l : Lit n, l.1 ∈ M → l ∈ A ∨ l.neg ∈ A
  cons : ∀ l ∈ A, l.neg ∉ A

/-- `Γ|A`: drop the clauses with a literal in `A`, remove the literals on `M`. -/
def rst (M : Finset (Fin n)) (A : Finset (Lit n)) (Γ : CNF n) : CNF n :=
  (Γ.filter fun C => Disjoint C A).image fun C => C.filter fun l => l.1 ∉ M

theorem mem_rst {M : Finset (Fin n)} {A : Finset (Lit n)} {Γ : CNF n} {D : Clause n} :
    D ∈ rst M A Γ ↔ ∃ C ∈ Γ, Disjoint C A ∧ D = C.filter fun l => l.1 ∉ M := by
  unfold rst
  constructor
  · intro h
    obtain ⟨C, hC, rfl⟩ := mem_image.mp h
    exact ⟨C, (mem_filter.mp hC).1, (mem_filter.mp hC).2, rfl⟩
  · rintro ⟨C, h1, h2, rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨h1, h2⟩)

theorem rst_mono {M : Finset (Fin n)} {A : Finset (Lit n)} {Γ Γ' : CNF n} (h : Γ ⊆ Γ') :
    rst M A Γ ⊆ rst M A Γ' := by
  intro D hD
  obtain ⟨C, hC, hd, rfl⟩ := mem_rst.mp hD
  exact mem_rst.mpr ⟨C, h hC, hd, rfl⟩

theorem card_rst_le (M : Finset (Fin n)) (A : Finset (Lit n)) (Γ : CNF n) :
    (rst M A Γ).card ≤ Γ.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

/-- **Unit propagation commutes with restriction.** If `C` is RUP from `Γ` and the assignment
`A` of `M` does not satisfy `C`, then `C` without its `M`-literals is RUP from `Γ|A`. -/
theorem rup_rst {M : Finset (Fin n)} {A : Finset (Lit n)} (hA : IsAsg M A) {Γ : CNF n}
    {C : Clause n} (hC : Disjoint C A) (hr : RUP Γ C) :
    RUP (rst M A Γ) (C.filter fun l => l.1 ∉ M) := by
  refine rup_of_false fun b hb hall => ?_
  have hcons : Cons (b.filter (fun l => l.1 ∉ M) ∪ A) := by
    intro l hl hn
    rcases mem_union.mp hl with h | h <;> rcases mem_union.mp hn with h' | h'
    · exact hb.1 l (mem_filter.mp h).1 (mem_filter.mp h').1
    · exact (mem_filter.mp h).2 (hA.var l.neg h')
    · exact (mem_filter.mp h').2 (hA.var l h)
    · exact hA.cons l h h'
  have hmod : Model Γ (b.filter (fun l => l.1 ∉ M) ∪ A) := by
    refine ⟨hcons, fun D hD => ?_⟩
    by_cases hd : Disjoint D A
    · rcases hb.2 _ (mem_rst.mpr ⟨D, hD, hd, rfl⟩) with ⟨l, hl, hlb⟩ | ⟨l, hl, l', hl', hne, h1, h2⟩
      · exact Or.inl ⟨l, (mem_filter.mp hl).1,
          mem_union_left _ (mem_filter.mpr ⟨hlb, (mem_filter.mp hl).2⟩)⟩
      · refine Or.inr ⟨l, (mem_filter.mp hl).1, l', (mem_filter.mp hl').1, hne, ?_, ?_⟩
        · intro h
          rcases mem_union.mp h with h | h
          · exact h1 (mem_filter.mp h).1
          · exact (mem_filter.mp hl).2 (hA.var l.neg h)
        · intro h
          rcases mem_union.mp h with h | h
          · exact h2 (mem_filter.mp h).1
          · exact (mem_filter.mp hl').2 (hA.var l'.neg h)
    · obtain ⟨l, hl, hlA⟩ := not_disjoint_iff.mp hd
      exact Or.inl ⟨l, hl, mem_union_right _ hlA⟩
  refine false_of_rup hr hmod fun l hl => ?_
  by_cases hM : l.1 ∈ M
  · rcases hA.total l hM with h | h
    · exact absurd h (disjoint_left.mp hC hl)
    · exact mem_union_right _ h
  · exact mem_union_left _ (mem_filter.mpr ⟨hall l (mem_filter.mpr ⟨hl, hM⟩), hM⟩)

/-! ### Assignments of the pivot names coded by numbers -/

/-- The first `d` pivot names with the bits of `v`. -/
def asg (m : Fin k → Fin n) (d v : ℕ) : Finset (Lit n) :=
  (univ.filter fun c : Fin k => c.val < d).image fun c => (m c, v.testBit c)

theorem mem_asg {m : Fin k → Fin n} {d v : ℕ} {l : Lit n} :
    l ∈ asg m d v ↔ ∃ c : Fin k, c.val < d ∧ l = (m c, v.testBit c) := by
  unfold asg
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h
    exact ⟨c, (mem_filter.mp hc).2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩

theorem card_asg_le (m : Fin k → Fin n) (d v : ℕ) : (asg m d v).card ≤ k := by
  refine card_image_le.trans ((card_le_univ _).trans ?_)
  rw [Fintype.card_fin]

theorem isAsg {m : Fin k → Fin n} (hm : Function.Injective m) (v : ℕ) :
    IsAsg (univ.image m) (asg m k v) where
  var := fun l hl => by
    obtain ⟨c, -, rfl⟩ := mem_asg.mp hl
    exact mem_image_of_mem m (mem_univ c)
  total := fun l hl => by
    obtain ⟨c, -, hc⟩ := mem_image.mp hl
    by_cases e : v.testBit c = l.2
    · exact Or.inl (mem_asg.mpr ⟨c, c.2, Prod.ext hc.symm e.symm⟩)
    · refine Or.inr (mem_asg.mpr ⟨c, c.2, Prod.ext hc.symm ?_⟩)
      show (!l.2) = v.testBit c
      revert e
      cases v.testBit c <;> cases l.2 <;> simp
  cons := fun l hl hn => by
    obtain ⟨c, -, rfl⟩ := mem_asg.mp hl
    obtain ⟨c', -, e⟩ := mem_asg.mp hn
    have e1 : m c = m c' := congrArg Prod.fst e
    obtain rfl : c = c' := hm e1
    have e2 : (!v.testBit c) = v.testBit c := congrArg Prod.snd e
    revert e2
    cases v.testBit c <;> simp

/-- Flip bit `c` of `v`. -/
def flipb (v c : ℕ) : ℕ := v ^^^ 2 ^ c

theorem testBit_flipb_self (v c : ℕ) : (flipb v c).testBit c = !v.testBit c := by
  unfold flipb
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp

theorem testBit_flipb_ne (v : ℕ) {c i : ℕ} (h : c ≠ i) :
    (flipb v c).testBit i = v.testBit i := by
  unfold flipb
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp [h]

theorem flipb_lt {v c : ℕ} (hv : v < 2 ^ k) (hc : c < k) : flipb v c < 2 ^ k :=
  Nat.xor_lt_two_pow hv (Nat.pow_lt_pow_right (by norm_num) hc)

/-- Set bit `q` of `v` to `β`. -/
def setb (v q : ℕ) (β : Bool) : ℕ := if v.testBit q = β then v else flipb v q

theorem testBit_setb_self (v q : ℕ) (β : Bool) : (setb v q β).testBit q = β := by
  unfold setb
  split_ifs with h
  · exact h
  · rw [testBit_flipb_self]
    revert h
    cases v.testBit q <;> cases β <;> simp

theorem testBit_setb_ne (v : ℕ) (β : Bool) {q i : ℕ} (h : i ≠ q) :
    (setb v q β).testBit i = v.testBit i := by
  unfold setb
  split_ifs
  · rfl
  · exact testBit_flipb_ne v (Ne.symm h)

theorem setb_lt {v q : ℕ} (β : Bool) (hv : v < 2 ^ k) (hq : q < k) : setb v q β < 2 ^ k := by
  unfold setb
  split_ifs
  · exact hv
  · exact flipb_lt hv hq

theorem asg_flip_ne {m : Fin k → Fin n} {v : ℕ} {c : Fin k} {l : Lit n} (h : l.1 ≠ m c) :
    l ∈ asg m k (flipb v c) ↔ l ∈ asg m k v := by
  constructor
  · intro hl
    obtain ⟨c', hc', rfl⟩ := mem_asg.mp hl
    have hd : (c : ℕ) ≠ c' := fun e => h (by rw [Fin.ext e])
    exact mem_asg.mpr ⟨c', hc', by rw [testBit_flipb_ne v hd]⟩
  · intro hl
    obtain ⟨c', hc', rfl⟩ := mem_asg.mp hl
    have hd : (c : ℕ) ≠ c' := fun e => h (by rw [Fin.ext e])
    exact mem_asg.mpr ⟨c', hc', by rw [testBit_flipb_ne v hd]⟩

theorem asg_flip_eq {m : Fin k → Fin n} (hm : Function.Injective m) {v : ℕ} {c : Fin k}
    {l : Lit n} (h : l.1 = m c) (hl : l.neg ∈ asg m k v) : l ∈ asg m k (flipb v c) := by
  obtain ⟨c', -, e⟩ := mem_asg.mp hl
  have e1 : l.1 = m c' := congrArg Prod.fst e
  obtain rfl : c' = c := hm (e1.symm.trans h)
  have e2 : (!l.2) = v.testBit c' := congrArg Prod.snd e
  refine mem_asg.mpr ⟨c', c'.2, Prod.ext h ?_⟩
  show l.2 = (flipb v c').testBit c'
  rw [testBit_flipb_self, ← e2]
  simp

/-! ### Branch shapes -/

/-- The conditions of `IsDAG` on the branches of one node. -/
structure BrOK (F : CNF n) (V : Fin n → Prop) (K g : ℕ) (P : ℕ → CNF n) (t : ℕ)
    (b : Finset (Finset (Lit n) × Option ℕ)) : Prop where
  brcard : b.card ≤ g
  Gvars : ∀ q ∈ b, ∀ l ∈ q.1, V l.1
  Gtaut : ∀ q ∈ b, ¬ Taut (negc q.1)
  clash : ∀ G a G' a', (G, some a) ∈ b → (G', some a') ∈ b → a ≠ a' → ∃ l ∈ G, l.neg ∈ G'
  exh : RUP (F ∪ P t ∪ b.image fun q => negc q.1) ∅
  step : ∀ G a, (G, some a) ∈ b → t < a ∧ a < 2 ^ K ∧ ∀ R ∈ P a, RUP (F ∪ P t ∪ units G) R
  leaf : ∀ G, (G, none) ∈ b → RUP (F ∪ P t ∪ units G) ∅

theorem brok_some {F : CNF n} {V : Fin n → Prop} {K g : ℕ} {P : ℕ → CNF n} {t a : ℕ}
    (hg : 1 ≤ g) (ha : t < a ∧ a < 2 ^ K) (h : ∀ R ∈ P a, RUP (F ∪ P t) R) :
    BrOK F V K g P t {(∅, some a)} where
  brcard := by
    rw [card_singleton]
    exact hg
  Gvars := fun q hq l hl => by
    rw [mem_singleton.mp hq] at hl
    exact absurd hl (notMem_empty l)
  Gtaut := fun q hq => by
    rw [mem_singleton.mp hq, negc_empty]
    exact not_taut_empty
  clash := fun G a₁ G' a₂ h1 h2 hne => by
    have e1 := (Prod.mk.inj (mem_singleton.mp h1)).2
    have e2 := (Prod.mk.inj (mem_singleton.mp h2)).2
    exact absurd (Option.some.inj (e1.trans e2.symm)) hne
  exh := by
    refine rup_of_subset (D := negc ∅) (mem_union_right _ (mem_image.mpr
      ⟨(∅, some a), mem_singleton_self _, rfl⟩)) ?_
    rw [negc_empty]
  step := fun G a' hG => by
    have e := Option.some.inj (Prod.mk.inj (mem_singleton.mp hG)).2
    subst e
    exact ⟨ha.1, ha.2, fun R hR => rup_mono subset_union_left (h R hR)⟩
  leaf := fun G hG => by
    have e := (Prod.mk.inj (mem_singleton.mp hG)).2
    cases e

theorem brok_none {F : CNF n} {V : Fin n → Prop} {K g : ℕ} {P : ℕ → CNF n} {t : ℕ}
    (hg : 1 ≤ g) (h : (∅ : Clause n) ∈ P t) : BrOK F V K g P t {(∅, none)} where
  brcard := by
    rw [card_singleton]
    exact hg
  Gvars := fun q hq l hl => by
    rw [mem_singleton.mp hq] at hl
    exact absurd hl (notMem_empty l)
  Gtaut := fun q hq => by
    rw [mem_singleton.mp hq, negc_empty]
    exact not_taut_empty
  clash := fun G a₁ G' a₂ h1 _ _ => by
    have e1 := (Prod.mk.inj (mem_singleton.mp h1)).2
    cases e1
  exh := rup_of_subset (mem_union_left _ (mem_union_right _ h)) subset_rfl
  step := fun G a' hG => by
    have e := (Prod.mk.inj (mem_singleton.mp hG)).2
    cases e
  leaf := fun G _ => rup_of_subset (mem_union_left _ (mem_union_right _ h)) subset_rfl

/-- Branch on the clause `Cs`: a literal `l` of `Cs` true ⇒ `a₁`; all false ⇒ `a₂`. -/
def split (Cs : Clause n) (a₁ a₂ : ℕ) : Finset (Finset (Lit n) × Option ℕ) :=
  Cs.image (fun l => (({l} : Finset (Lit n)), some a₁)) ∪ {(negc Cs, some a₂)}

theorem mem_split {Cs : Clause n} {a₁ a₂ : ℕ} {q : Finset (Lit n) × Option ℕ} :
    q ∈ split Cs a₁ a₂ ↔ (∃ l ∈ Cs, q = ({l}, some a₁)) ∨ q = (negc Cs, some a₂) := by
  unfold split
  rw [mem_union, mem_image, mem_singleton]
  constructor
  · rintro (⟨l, hl, rfl⟩ | h)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr h
  · rintro (⟨l, hl, rfl⟩ | h)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr h

theorem negc_negc_mem {Cs : Clause n} {l : Lit n} (h : l ∈ negc (negc Cs)) : l ∈ Cs := by
  have h' := mem_negc.mp (mem_negc.mp h)
  rwa [SpareElimination.neg_neg] at h'

theorem neg_mem_negc {Cs : Clause n} {l : Lit n} (h : l ∈ Cs) : l.neg ∈ negc Cs :=
  mem_negc.mpr (by rwa [SpareElimination.neg_neg])

theorem brok_split {F : CNF n} {V : Fin n → Prop} {K g : ℕ} {P : ℕ → CNF n} {t a₁ a₂ : ℕ}
    {Cs : Clause n} (hg : Cs.card + 1 ≤ g) (hV : ∀ l ∈ Cs, V l.1) (hT : ¬ Taut Cs)
    (h1 : t < a₁ ∧ a₁ < 2 ^ K) (h2 : t < a₂ ∧ a₂ < 2 ^ K)
    (hs1 : ∀ l ∈ Cs, ∀ R ∈ P a₁, RUP (F ∪ P t ∪ units {l}) R)
    (hs2 : ∀ R ∈ P a₂, RUP (F ∪ P t ∪ units (negc Cs)) R) :
    BrOK F V K g P t (split Cs a₁ a₂) where
  brcard := by
    unfold split
    refine (card_union_le _ _).trans ?_
    have := card_image_le (s := Cs) (f := fun l => (({l} : Finset (Lit n)), some a₁))
    rw [card_singleton]
    omega
  Gvars := fun q hq l' hl' => by
    rcases mem_split.mp hq with ⟨l, hl, rfl⟩ | rfl
    · rw [mem_singleton.mp hl']
      exact hV l hl
    · exact hV l'.neg (mem_negc.mp hl')
  Gtaut := fun q hq => by
    rcases mem_split.mp hq with ⟨l, hl, rfl⟩ | rfl
    · rintro ⟨x, e1, e2⟩
      have e := (mem_singleton.mp (mem_negc.mp e1)).trans (mem_singleton.mp (mem_negc.mp e2)).symm
      cases e
    · rintro ⟨x, e1, e2⟩
      exact hT ⟨x, negc_negc_mem e1, negc_negc_mem e2⟩
  clash := fun G a G' a' hG hG' hne => by
    rcases mem_split.mp hG with ⟨l, hl, e⟩ | e <;> rcases mem_split.mp hG' with ⟨l', hl', e'⟩ | e'
    · exact absurd (Option.some.inj ((Prod.mk.inj e).2.trans (Prod.mk.inj e').2.symm)) hne
    · rw [(Prod.mk.inj e).1, (Prod.mk.inj e').1]
      exact ⟨l, mem_singleton_self _, neg_mem_negc hl⟩
    · rw [(Prod.mk.inj e).1, (Prod.mk.inj e').1]
      refine ⟨l'.neg, neg_mem_negc hl', ?_⟩
      rw [SpareElimination.neg_neg]
      exact mem_singleton_self _
    · exact absurd (Option.some.inj ((Prod.mk.inj e).2.trans (Prod.mk.inj e').2.symm)) hne
  exh := by
    refine rup_of_false fun b hb _ => ?_
    have hu : ∀ l ∈ Cs, l.neg ∈ b := fun l hl =>
      hb.unit (C := negc {l}) (mem_union_right _ (mem_image.mpr
        ⟨({l}, some a₁), mem_split.mpr (Or.inl ⟨l, hl, rfl⟩), rfl⟩)) fun l' h1 h2 => by
        have e := mem_singleton.mp (mem_negc.mp h1)
        refine absurd ?_ h2
        rw [← e, SpareElimination.neg_neg]
    exact hb.not_all_false (C := negc (negc Cs)) (mem_union_right _ (mem_image.mpr
      ⟨(negc Cs, some a₂), mem_split.mpr (Or.inr rfl), rfl⟩))
      fun l hl => hu l (negc_negc_mem hl)
  step := fun G a hG => by
    rcases mem_split.mp hG with ⟨l, hl, e⟩ | e
    · rw [(Prod.mk.inj e).1, Option.some.inj (Prod.mk.inj e).2]
      exact ⟨h1.1, h1.2, hs1 l hl⟩
    · rw [(Prod.mk.inj e).1, Option.some.inj (Prod.mk.inj e).2]
      exact ⟨h2.1, h2.2, hs2⟩
  leaf := fun G hG => by
    rcases mem_split.mp hG with ⟨l, hl, e⟩ | e
    · cases (Prod.mk.inj e).2
    · cases (Prod.mk.inj e).2

/-! ### The local arguments -/

/-- `C` without its literals on the pivot names. -/
def outM (m : Fin k → Fin n) (C : Clause n) : Clause n := C.filter fun l => l.1 ∉ univ.image m

theorem not_taut_outM {m : Fin k → Fin n} {C : Clause n} (h : ¬ Taut C) : ¬ Taut (outM m C) :=
  fun ⟨x, h1, h2⟩ => h ⟨x, (mem_filter.mp h1).1, (mem_filter.mp h2).1⟩

/-- Tree step: the units of the first `q + 1` bits follow from those of the first `q` bits and
the guard. -/
theorem tree_step (m : Fin k → Fin n) {q v : ℕ} (hq : q < k) (β : Bool) {X : CNF n}
    (hX : units (asg m q v) ⊆ X) :
    ∀ R ∈ units (asg m (q + 1) (setb v q β)), RUP (X ∪ units {(m ⟨q, hq⟩, β)}) R := by
  intro R hR
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hR
  obtain ⟨c, hc, rfl⟩ := mem_asg.mp hl
  by_cases e : c.val = q
  · obtain rfl : c = ⟨q, hq⟩ := Fin.ext e
    refine rup_of_subset (D := {(m ⟨q, hq⟩, β)})
      (mem_union_right _ (mem_image_of_mem _ (mem_singleton_self _))) ?_
    show ({(m ⟨q, hq⟩, β)} : Clause n) ⊆ {(m ⟨q, hq⟩, (setb v q β).testBit q)}
    rw [testBit_setb_self]
  · have hlt : c.val < q := by omega
    rw [testBit_setb_ne v β e]
    exact rup_of_subset (mem_union_left _ (hX (mem_image_of_mem _ (mem_asg.mpr ⟨c, hlt, rfl⟩))))
      subset_rfl

/-- From the tree to layer 0: `F|A` follows from `F` and the units of `A`. -/
theorem tree_end {m : Fin k → Fin n} (hm : Function.Injective m) {v : ℕ} {F X : CNF n}
    (hF : F ⊆ X) (hX : units (asg m k v) ⊆ X) :
    ∀ R ∈ rst (univ.image m) (asg m k v) F, RUP X R := by
  intro R hR
  obtain ⟨D, hD, hd, rfl⟩ := mem_rst.mp hR
  refine rup_of_false fun b hb hall => hb.not_all_false (hF hD) fun l hl => ?_
  by_cases hM : l.1 ∈ univ.image m
  · rcases (isAsg hm v).total l hM with h | h
    · exact absurd h (disjoint_left.mp hd hl)
    · exact model_unit_mem hb (hX (mem_image_of_mem _ h))
  · exact hall l (mem_filter.mpr ⟨hl, hM⟩)

/-- **The RAT step.** `C` is RAT on the pivot `(m c, b)` w.r.t. `Γ` and is not satisfied by the
assignment `v`.  Then every clause of `(Γ ∪ {C})|v'`, `v'` = `v` with the pivot flipped, is RUP
from `Γ|v` and the units "all literals of `C` outside the pivot names are false". -/
theorem rat_piece {m : Fin k → Fin n} (hm : Function.Injective m) {Γ : CNF n}
    (hΓ : TautFree Γ) {C : Clause n} {c : Fin k} {b : Bool} {v : ℕ} (hC : ¬ Taut C)
    (hdis : Disjoint C (asg m k v)) (hrat : RATon Γ C (m c, b)) {X : CNF n}
    (hX : rst (univ.image m) (asg m k v) Γ ⊆ X) :
    ∀ R ∈ rst (univ.image m) (asg m k (flipb v c)) (insert C Γ),
      RUP (X ∪ units (negc (outM m C))) R := by
  have hA := isAsg hm v
  have hpA : ((m c, b) : Lit n) ∉ asg m k v := disjoint_left.mp hdis hrat.1
  have hpnA : Lit.neg (m c, b) ∈ asg m k v :=
    (hA.total (m c, b) (mem_image_of_mem m (mem_univ c))).resolve_left hpA
  have hpA' : ((m c, b) : Lit n) ∈ asg m k (flipb v c) := asg_flip_eq hm rfl hpnA
  intro R hR
  obtain ⟨D, hD, hDd, rfl⟩ := mem_rst.mp hR
  rcases mem_insert.mp hD with rfl | hDS
  · exact absurd hpA' (disjoint_left.mp hDd hrat.1)
  have hpD : ((m c, b) : Lit n) ∉ D := fun h => disjoint_left.mp hDd h hpA'
  by_cases hpn : Lit.neg (m c, b) ∈ D
  · rcases hrat.2 D hDS hpn with ht | hrup
    · obtain ⟨l, hl1, hl2⟩ := taut_iff.mp ht
      have key : ∃ l, l ∈ C ∧ l ≠ (m c, b) ∧ l.neg ∈ D := by
        rcases mem_union.mp hl1 with a | a <;> rcases mem_union.mp hl2 with a' | a'
        · exact absurd (taut_iff.mpr ⟨l, (mem_erase.mp a).2, (mem_erase.mp a').2⟩) hC
        · exact ⟨l, (mem_erase.mp a).2, (mem_erase.mp a).1, (mem_erase.mp a').2⟩
        · refine ⟨l.neg, (mem_erase.mp a').2, (mem_erase.mp a').1, ?_⟩
          rw [SpareElimination.neg_neg]
          exact (mem_erase.mp a).2
        · exact absurd (taut_iff.mpr ⟨l, (mem_erase.mp a).2, (mem_erase.mp a').2⟩) (hΓ D hDS)
      obtain ⟨l, hlC, hlp, hlD⟩ := key
      by_cases hM : l.1 ∈ univ.image m
      · have hlnA : l.neg ∈ asg m k v := (hA.total l hM).resolve_left (disjoint_left.mp hdis hlC)
        have hne : l.neg.1 ≠ m c := by
          intro e
          rcases neg_var_cases (l := l) (p := (m c, b)) e with h | h
          · exact hlp h
          · rw [h] at hlC
            exact hC (taut_iff.mpr ⟨_, hrat.1, hlC⟩)
        exact absurd ((asg_flip_ne hne).mpr hlnA) (disjoint_left.mp hDd hlD)
      · exact rup_of_subset (D := {l.neg})
          (mem_union_right _ (mem_image_of_mem _ (neg_mem_negc (mem_filter.mpr ⟨hlC, hM⟩))))
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hlD, hM⟩))
    · have hdis2 : Disjoint (C ∪ D.erase (Lit.neg (m c, b))) (asg m k v) := by
        rw [disjoint_left]
        intro l hl hlA
        rcases mem_union.mp hl with h | h
        · exact disjoint_left.mp hdis h hlA
        · have hne : l.1 ≠ m c := by
            intro e
            rcases neg_var_cases (l := l) (p := (m c, b)) e with h' | h'
            · exact hpA (h' ▸ hlA)
            · exact (mem_erase.mp h).1 h'
          exact disjoint_left.mp hDd (mem_erase.mp h).2 ((asg_flip_ne hne).mpr hlA)
      have h3 := rup_rst hA hdis2 hrup
      refine rup_of_false fun b' hb hall =>
        false_of_rup h3 (hb.mono (hX.trans subset_union_left)) fun l hl => ?_
      obtain ⟨hl, hM⟩ := mem_filter.mp hl
      rcases mem_union.mp hl with h | h
      · exact model_unit_mem hb
          (mem_union_right _ (mem_image_of_mem _ (neg_mem_negc (mem_filter.mpr ⟨h, hM⟩))))
      · exact hall l (mem_filter.mpr ⟨(mem_erase.mp h).2, hM⟩)
  · have hd : Disjoint D (asg m k v) := by
      rw [disjoint_left]
      intro l hl hlA
      by_cases e : l.1 = m c
      · rcases neg_var_cases (l := l) (p := (m c, b)) e with h' | h'
        · exact hpD (h' ▸ hl)
        · exact hpn (h' ▸ hl)
      · exact disjoint_left.mp hDd hl ((asg_flip_ne e).mpr hlA)
    exact rup_of_subset (mem_union_left _ (hX (mem_rst.mpr ⟨D, hDS, hd, rfl⟩))) subset_rfl

/-! ### The DAG of a sequence of clause sets -/

/-- The clause sets `S 0 = F, …, S T ∋ ⊥` of a run with pivots among the `m c`. -/
structure Layers (F : CNF n) (V : Fin n → Prop) (m : Fin k → Fin n) (T pb : ℕ)
    (S : ℕ → CNF n) : Prop where
  S0 : S 0 = F
  taut : ∀ t ≤ T, TautFree (S t)
  vars : ∀ t ≤ T, VarsIn V (S t)
  card : ∀ t ≤ T, (S t).card ≤ pb
  bot : (∅ : Clause n) ∈ S T
  step : ∀ t < T, S (t + 1) ⊆ S t ∨ ∃ C, ¬ Taut C ∧ (∀ l ∈ C, V l.1) ∧
    S (t + 1) ⊆ insert C (S t) ∧ (RUP (S t) C ∨ ∃ c b, RATon (S t) C (m c, b))

/-- Step `t` adds `r.1` by RAT on `(m r.2.1, r.2.2)`, not RUP, not satisfied by `v`. -/
def RatCase (V : Fin n → Prop) (m : Fin k → Fin n) (S : ℕ → CNF n) (t v : ℕ)
    (r : Clause n × Fin k × Bool) : Prop :=
  ¬ Taut r.1 ∧ (∀ l ∈ r.1, V l.1) ∧ S (t + 1) ⊆ insert r.1 (S t) ∧ ¬ RUP (S t) r.1 ∧
    Disjoint r.1 (asg m k v) ∧ RATon (S t) r.1 (m r.2.1, r.2.2)

/-- Pieces of the node `(q, v)`. -/
def Pq (m : Fin k → Fin n) (T : ℕ) (S : ℕ → CNF n) (q v : ℕ) : CNF n :=
  if q ≤ k then units (asg m q v)
  else if q ≤ k + 1 + T then rst (univ.image m) (asg m k v) (S (q - (k + 1)))
  else {∅}

open Classical in
/-- Branches of the node `(q, v)`. -/
noncomputable def brq (V : Fin n → Prop) (m : Fin k → Fin n) (T : ℕ) (S : ℕ → CNF n)
    (q v : ℕ) : Finset (Finset (Lit n) × Option ℕ) :=
  if hq : q < k then
    split {(m ⟨q, hq⟩, false)} ((q + 1) * 2 ^ k + setb v q false) ((q + 1) * 2 ^ k + setb v q true)
  else if q = k then {(∅, some ((q + 1) * 2 ^ k + v))}
  else if q < k + 1 + T then
    if h : ∃ r, RatCase V m S (q - (k + 1)) v r then
      split (outM m (Classical.choose h).1) ((q + 1) * 2 ^ k + v)
        ((q + 1) * 2 ^ k + flipb v (Classical.choose h).2.1)
    else {(∅, some ((q + 1) * 2 ^ k + v))}
  else {(∅, none)}

theorem nd_div {q v : ℕ} (hv : v < 2 ^ k) : (q * 2 ^ k + v) / 2 ^ k = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hv,
    Nat.zero_add]

theorem nd_mod {q v : ℕ} (hv : v < 2 ^ k) : (q * 2 ^ k + v) % 2 ^ k = v := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem succ_bounds {K T q v v' : ℕ} (hK : 2 ^ k * (T + k + 2) ≤ 2 ^ K) (hq : q < k + 1 + T)
    (hv : v < 2 ^ k) (hv' : v' < 2 ^ k) :
    q * 2 ^ k + v < (q + 1) * 2 ^ k + v' ∧ (q + 1) * 2 ^ k + v' < 2 ^ K := by
  have h1 : (q + 1) * 2 ^ k = q * 2 ^ k + 2 ^ k := Nat.succ_mul _ _
  have h2 : (q + 2) * 2 ^ k ≤ (T + k + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  have h3 : (q + 2) * 2 ^ k = (q + 1) * 2 ^ k + 2 ^ k := Nat.succ_mul _ _
  rw [Nat.mul_comm] at hK
  omega

theorem Pq_ok {F : CNF n} {V : Fin n → Prop} {m : Fin k → Fin n} {T pb : ℕ} {S : ℕ → CNF n}
    (hmV : ∀ c, V (m c)) (L : Layers F V m T pb S) (q v : ℕ) :
    (Pq m T S q v).card ≤ k + pb + 1 ∧ TautFree (Pq m T S q v) ∧ VarsIn V (Pq m T S q v) := by
  unfold Pq
  split_ifs with h1 h2
  · refine ⟨?_, ?_, ?_⟩
    · have := card_image_le (s := asg m q v) (f := fun l => ({l} : Clause n))
      have := card_asg_le m q v
      unfold units
      omega
    · intro D hD
      obtain ⟨l, -, rfl⟩ := mem_image.mp hD
      exact not_taut_singleton l
    · intro D hD l' hl'
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hD
      rw [mem_singleton.mp hl']
      obtain ⟨c, -, rfl⟩ := mem_asg.mp hl
      exact hmV c
  · have ht : q - (k + 1) ≤ T := by omega
    refine ⟨?_, ?_, ?_⟩
    · have := card_rst_le (univ.image m) (asg m k v) (S (q - (k + 1)))
      have := L.card _ ht
      omega
    · intro D hD
      obtain ⟨C, hC, -, rfl⟩ := mem_rst.mp hD
      exact fun ⟨x, e1, e2⟩ => L.taut _ ht C hC ⟨x, (mem_filter.mp e1).1, (mem_filter.mp e2).1⟩
    · intro D hD l hl
      obtain ⟨C, hC, -, rfl⟩ := mem_rst.mp hD
      exact L.vars _ ht C hC l (mem_filter.mp hl).1
  · refine ⟨?_, ?_, ?_⟩
    · rw [card_singleton]
      omega
    · intro D hD
      rw [mem_singleton.mp hD]
      exact not_taut_empty
    · intro D hD l hl
      rw [mem_singleton.mp hD] at hl
      exact absurd hl (notMem_empty l)

theorem brq_ok {F : CNF n} {V : Fin n → Prop} {m : Fin k → Fin n} (hm : Function.Injective m)
    (hmV : ∀ c, V (m c)) {T pb : ℕ} {S : ℕ → CNF n} (L : Layers F V m T pb S) {K : ℕ}
    (hK : 2 ^ k * (T + k + 2) ≤ 2 ^ K) (q v : ℕ) (hv : v < 2 ^ k) :
    BrOK F V K (2 * n + 2) (fun j => Pq m T S (j / 2 ^ k) (j % 2 ^ k)) (q * 2 ^ k + v)
      (brq V m T S q v) := by
  have eP : ∀ q' v', v' < 2 ^ k →
      Pq m T S ((q' * 2 ^ k + v') / 2 ^ k) ((q' * 2 ^ k + v') % 2 ^ k) = Pq m T S q' v' := by
    intro q' v' hv'
    rw [nd_div hv', nd_mod hv']
  have hcard : ∀ C : Clause n, C.card ≤ 2 * n := by
    intro C
    refine (card_le_univ C).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  unfold brq
  by_cases hq : q < k
  · rw [dif_pos hq]
    have e0 : Pq m T S q v = units (asg m q v) := if_pos (by omega)
    have e1 : ∀ v', Pq m T S (q + 1) v' = units (asg m (q + 1) v') := fun v' => if_pos (by omega)
    refine brok_split ?_ ?_ (not_taut_singleton _)
      (succ_bounds hK (by omega) hv (setb_lt false hv hq))
      (succ_bounds hK (by omega) hv (setb_lt true hv hq)) ?_ ?_
    · rw [card_singleton]
      omega
    · intro l hl
      rw [mem_singleton.mp hl]
      exact hmV _
    · intro l hl R hR
      rw [eP _ _ (setb_lt false hv hq), e1] at hR
      rw [eP _ _ hv, e0, mem_singleton.mp hl]
      exact tree_step m hq false subset_union_right R hR
    · intro R hR
      rw [eP _ _ (setb_lt true hv hq), e1] at hR
      rw [eP _ _ hv, e0]
      have e : negc ({(m ⟨q, hq⟩, false)} : Finset (Lit n)) = {(m ⟨q, hq⟩, true)} := by
        unfold negc
        rw [image_singleton]
        rfl
      rw [e]
      exact tree_step m hq true subset_union_right R hR
  rw [dif_neg hq]
  by_cases hqk : q = k
  · rw [if_pos hqk]
    have e0 : Pq m T S q v = units (asg m k v) := by
      rw [hqk]
      exact if_pos le_rfl
    have e1 : Pq m T S (q + 1) v = rst (univ.image m) (asg m k v) F := by
      unfold Pq
      rw [if_neg (by omega), if_pos (by omega)]
      have : q + 1 - (k + 1) = 0 := by omega
      rw [this, L.S0]
    refine brok_some (by omega) (succ_bounds hK (by omega) hv hv) fun R hR => ?_
    rw [eP _ _ hv, e1] at hR
    rw [eP _ _ hv, e0]
    exact tree_end hm subset_union_left subset_union_right R hR
  rw [if_neg hqk]
  by_cases hqT : q < k + 1 + T
  · rw [if_pos hqT]
    have ht : q - (k + 1) < T := by omega
    have e0 : Pq m T S q v = rst (univ.image m) (asg m k v) (S (q - (k + 1))) := by
      unfold Pq
      rw [if_neg (by omega), if_pos (by omega)]
    have e1 : ∀ v', Pq m T S (q + 1) v' =
        rst (univ.image m) (asg m k v') (S (q - (k + 1) + 1)) := by
      intro v'
      unfold Pq
      rw [if_neg (by omega), if_pos (by omega)]
      have : q + 1 - (k + 1) = q - (k + 1) + 1 := by omega
      rw [this]
    by_cases h : ∃ r, RatCase V m S (q - (k + 1)) v r
    · rw [dif_pos h]
      obtain ⟨hr1, hr2, hr3, -, hr5, hr6⟩ := Classical.choose_spec h
      have hfl : flipb v (Classical.choose h).2.1 < 2 ^ k := flipb_lt hv (Classical.choose h).2.1.2
      refine brok_split ?_ (fun l hl => hr2 l (mem_filter.mp hl).1) (not_taut_outM hr1)
        (succ_bounds hK hqT hv hv) (succ_bounds hK hqT hv hfl) ?_ ?_
      · have := hcard (outM m (Classical.choose h).1)
        omega
      · intro l hl R hR
        rw [eP _ _ hv, e1] at hR
        rw [eP _ _ hv, e0]
        obtain ⟨D, hD, hd, rfl⟩ := mem_rst.mp hR
        rcases mem_insert.mp (hr3 hD) with rfl | hDS
        · exact rup_of_subset (D := {l})
            (mem_union_right _ (mem_image_of_mem _ (mem_singleton_self _)))
            (singleton_subset_iff.mpr hl)
        · exact rup_of_subset
            (mem_union_left _ (mem_union_right _ (mem_rst.mpr ⟨D, hDS, hd, rfl⟩))) subset_rfl
      · intro R hR
        rw [eP _ _ hfl, e1] at hR
        rw [eP _ _ hv, e0]
        exact rat_piece hm (L.taut _ ht.le) hr1 hr5 hr6 subset_union_right R (rst_mono hr3 hR)
    · rw [dif_neg h]
      refine brok_some (by omega) (succ_bounds hK hqT hv hv) fun R hR => ?_
      rw [eP _ _ hv, e1] at hR
      rw [eP _ _ hv, e0]
      obtain ⟨D, hD, hd, rfl⟩ := mem_rst.mp hR
      have old : ∀ D ∈ S (q - (k + 1)), Disjoint D (asg m k v) →
          RUP (F ∪ rst (univ.image m) (asg m k v) (S (q - (k + 1))))
            (D.filter fun l => l.1 ∉ univ.image m) := fun D hDS hd =>
        rup_of_subset (mem_union_right _ (mem_rst.mpr ⟨D, hDS, hd, rfl⟩)) subset_rfl
      rcases L.step _ ht with hsub | ⟨C, hC1, hC2, hC3, hC4⟩
      · exact old D (hsub hD) hd
      · rcases mem_insert.mp (hC3 hD) with rfl | hDS
        · by_cases hrup : RUP (S (q - (k + 1))) D
          · exact rup_mono subset_union_right (rup_rst (isAsg hm v) hd hrup)
          · obtain ⟨c, b, hcb⟩ := hC4.resolve_left hrup
            exact absurd ⟨(D, c, b), hC1, hC2, hC3, hrup, hd, hcb⟩ h
        · exact old D hDS hd
  · rw [if_neg hqT]
    refine brok_none (by omega) ?_
    rw [eP _ _ hv]
    unfold Pq
    rw [if_neg (by omega)]
    split_ifs with h2
    · have : q - (k + 1) = T := by omega
      rw [this]
      exact mem_rst.mpr ⟨∅, L.bot, disjoint_empty_left _, (filter_empty _).symm⟩
    · exact mem_singleton_self _

/-- **The decision DAG of a layered sequence.** -/
theorem layers_dag {F : CNF n} {V : Fin n → Prop} {m : Fin k → Fin n}
    (hm : Function.Injective m) (hmV : ∀ c, V (m c)) {T pb : ℕ} {S : ℕ → CNF n}
    (L : Layers F V m T pb S) {K : ℕ} (hK : 2 ^ k * (T + k + 2) ≤ 2 ^ K) :
    IsDAG F V K (2 * n + 2) (k + pb + 1) (fun j => Pq m T S (j / 2 ^ k) (j % 2 ^ k))
      (fun j => brq V m T S (j / 2 ^ k) (j % 2 ^ k)) := by
  have hb : ∀ t, BrOK F V K (2 * n + 2) (fun j => Pq m T S (j / 2 ^ k) (j % 2 ^ k)) t
      (brq V m T S (t / 2 ^ k) (t % 2 ^ k)) := by
    intro t
    have h := brq_ok hm hmV L hK (t / 2 ^ k) (t % 2 ^ k) (Nat.mod_lt _ (Nat.two_pow_pos k))
    rwa [Nat.div_add_mod'] at h
  refine ⟨?_, fun j _ => (Pq_ok hmV L _ _).1, fun j _ => (Pq_ok hmV L _ _).2.1,
    fun j _ => (Pq_ok hmV L _ _).2.2, fun t _ => (hb t).brcard, fun t _ => (hb t).Gvars,
    fun t _ => (hb t).Gtaut, fun t _ => (hb t).clash, fun t _ => (hb t).exh,
    fun t _ => (hb t).step, fun t _ => (hb t).leaf⟩
  show Pq m T S (0 / 2 ^ k) (0 % 2 ^ k) = ∅
  rw [Nat.zero_div, Nat.zero_mod]
  unfold Pq
  rw [if_pos (Nat.zero_le k)]
  unfold units asg
  simp

/-! ### The clause sets of a run -/

/-- The clause set after `t` steps of `E` from `Γ`. -/
def stateAt : CNF n → List (DStep n) → ℕ → CNF n
  | Γ, [], _ => Γ
  | Γ, _ :: _, 0 => Γ
  | Γ, .add C :: E, t + 1 => stateAt (insert C Γ) E t
  | Γ, .del C :: E, t + 1 => stateAt (Γ.erase C) E t

theorem stateAt_zero (Γ : CNF n) (E : List (DStep n)) : stateAt Γ E 0 = Γ := by
  cases E <;> rfl

theorem state_card : ∀ (E : List (DStep n)) (Γ : CNF n) (t : ℕ),
    (stateAt Γ E t).card ≤ Γ.card + E.length := by
  intro E
  induction E with
  | nil => exact fun Γ t => Nat.le_add_right _ _
  | cons s E ih =>
    intro Γ t
    cases t with
    | zero =>
      rw [stateAt_zero]
      exact Nat.le_add_right _ _
    | succ t =>
      cases s with
      | add C =>
        have h := ih (insert C Γ) t
        have h' := card_insert_le C Γ
        rw [List.length_cons]
        show (stateAt (insert C Γ) E t).card ≤ _
        omega
      | del C =>
        have h := ih (Γ.erase C) t
        have h' := card_erase_le (s := Γ) (a := C)
        rw [List.length_cons]
        show (stateAt (Γ.erase C) E t).card ≤ _
        omega

theorem state_inv {I : CNF n → Clause n → Prop} {V : Fin n → Prop} :
    ∀ (E : List (DStep n)) (Γ Γ' : CNF n), TautFree Γ → VarsIn V Γ → Run I V Γ E Γ' →
      ∀ t, TautFree (stateAt Γ E t) ∧ VarsIn V (stateAt Γ E t) := by
  intro E
  induction E with
  | nil => exact fun Γ Γ' h1 h2 _ t => ⟨h1, h2⟩
  | cons s E ih =>
    intro Γ Γ' h1 h2 hr t
    cases t with
    | zero =>
      rw [stateAt_zero]
      exact ⟨h1, h2⟩
    | succ t =>
      cases s with
      | add C =>
        refine ih (insert C Γ) Γ' (h1.insert hr.1) ?_ hr.2.2.2 t
        intro D hD
        rcases mem_insert.mp hD with rfl | hD
        · exact hr.2.1
        · exact h2 D hD
      | del C =>
        exact ih (Γ.erase C) Γ' (fun D hD => h1 D (mem_of_mem_erase hD))
          (fun D hD => h2 D (mem_of_mem_erase hD)) hr.2 t

theorem state_end {I : CNF n → Clause n → Prop} {V : Fin n → Prop} :
    ∀ (E : List (DStep n)) (Γ Γ' : CNF n), Run I V Γ E Γ' → stateAt Γ E E.length = Γ' := by
  intro E
  induction E with
  | nil => exact fun Γ Γ' h => h
  | cons s E ih =>
    intro Γ Γ' hr
    cases s with
    | add C => exact ih _ _ hr.2.2.2
    | del C => exact ih _ _ hr.2

theorem state_step {I : CNF n → Clause n → Prop} {V : Fin n → Prop} :
    ∀ (E : List (DStep n)) (Γ Γ' : CNF n), Run I V Γ E Γ' → ∀ t < E.length,
      stateAt Γ E (t + 1) ⊆ stateAt Γ E t ∨ ∃ C, ¬ Taut C ∧ (∀ l ∈ C, V l.1) ∧
        stateAt Γ E (t + 1) ⊆ insert C (stateAt Γ E t) ∧ I (stateAt Γ E t) C := by
  intro E
  induction E with
  | nil => exact fun Γ Γ' _ t ht => absurd ht (Nat.not_lt_zero t)
  | cons s E ih =>
    intro Γ Γ' hr t ht
    cases t with
    | zero =>
      cases s with
      | add C =>
        refine Or.inr ⟨C, hr.1, hr.2.1, ?_, ?_⟩
        · show stateAt (insert C Γ) E 0 ⊆ insert C (stateAt Γ (.add C :: E) 0)
          rw [stateAt_zero, stateAt_zero]
        · rw [stateAt_zero]
          exact hr.2.2.1
      | del C =>
        refine Or.inl ?_
        show stateAt (Γ.erase C) E 0 ⊆ stateAt Γ (.del C :: E) 0
        rw [stateAt_zero, stateAt_zero]
        exact erase_subset _ _
    | succ t =>
      rw [List.length_cons] at ht
      cases s with
      | add C => exact ih _ _ hr.2.2.2 t (by omega)
      | del C => exact ih _ _ hr.2 t (by omega)

/-! ### The theorems -/

/-- **Few pivot names ⇒ decision DAG.** A DRAT run with deletion from `F` to the empty clause in
which every non-RUP step is RAT on a pivot whose name is one of `m 0, …, m (k - 1)` (these may
be names of `F` or new names) gives a guard-list decision DAG for `F` with
`2 ^ K ≥ 2 ^ k * (T + k + 2)` nodes, `T` the number of steps, at most `2 n + 2` branches and at
most `k + |F| + T + 1` pieces per node. -/
theorem few_pivots_decision_dag {F : CNF n} {V : Fin n → Prop} (hF : TautFree F)
    (hV : VarsIn V F) (m : Fin k → Fin n) (hm : Function.Injective m) (hmV : ∀ c, V (m c))
    {E : List (DStep n)} {Γ' : CNF n} (hrun : Run (PivotStep (univ.image m)) V F E Γ')
    (hbot : (∅ : Clause n) ∈ Γ') {K : ℕ} (hK : 2 ^ k * (E.length + k + 2) ≤ 2 ^ K) :
    ∃ P br, IsDAG F V K (2 * n + 2) (k + (F.card + E.length) + 1) P br := by
  have L : Layers F V m E.length (F.card + E.length) (stateAt F E) := by
    refine ⟨stateAt_zero F E, fun t _ => (state_inv E F Γ' hF hV hrun t).1,
      fun t _ => (state_inv E F Γ' hF hV hrun t).2, fun t _ => state_card E F t, ?_, ?_⟩
    · rw [state_end E F Γ' hrun]
      exact hbot
    · intro t ht
      rcases state_step E F Γ' hrun t ht with h | ⟨C, h1, h2, h3, h4⟩
      · exact Or.inl h
      · refine Or.inr ⟨C, h1, h2, h3, ?_⟩
        rcases h4 with h4 | ⟨p, hp, hrat⟩
        · exact Or.inl h4
        · obtain ⟨c, -, hc⟩ := mem_image.mp hp
          refine Or.inr ⟨c, p.2, ?_⟩
          rw [hc]
          exact hrat
  exact ⟨_, _, layers_dag hm hmV L hK⟩

/-- **Normal form for few pivot names.** A DRAT run from `F` to the empty clause with `T` steps
whose RAT pivots are on `k` names is re-proved by a DRAT run on the same names and two banks of
`K` fresh pointer names, `2 ^ K ≥ 2 ^ k * (T + k + 2)`, of length polynomial in `2 ^ K`, `n`,
`|F|` and `T` (the run of `walk`, in which RAT is used on pointer names only). -/
theorem few_pivots_normal_form {F : CNF n} {V : Fin n → Prop} (hF : TautFree F)
    (hV : VarsIn V F) (m : Fin k → Fin n) (hm : Function.Injective m) (hmV : ∀ c, V (m c))
    {E : List (DStep n)} {Γ' : CNF n} (hrun : Run (PivotStep (univ.image m)) V F E Γ')
    (hbot : (∅ : Clause n) ∈ Γ') {K : ℕ} (hK : 2 ^ k * (E.length + k + 2) ≤ 2 ^ K)
    {Z Z' : Fin K → Fin n} (hZ : Function.Injective Z) (hZV : ∀ c, ¬ V (Z c))
    (hZ' : Function.Injective Z') (hZ'V : ∀ c, ¬ V (Z' c)) (hZZ' : ∀ c c', Z c ≠ Z' c') :
    ∃ E₁ Γ₁, Run (Step .RAT) (fun x => V x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') F E₁ Γ₁ ∧
      (∅ : Clause n) ∈ Γ₁ ∧
      E₁.length ≤ walkBound K (2 * n + 2) (k + (F.card + E.length) + 1) F.card := by
  obtain ⟨P, br, hD⟩ := few_pivots_decision_dag hF hV m hm hmV hrun hbot hK
  exact walk hV hD hZ hZV hZ' hZ'V hZZ'

end Redundancy.PointerWalk

