import Redundancy.InPlace.TwoWorlds

/-!
# The pointer walk (bank swap)

`F` is a CNF on the input names `Vin`.  Two banks `Z Z' : Fin K → Fin n` of fresh names hold a
pointer `j < 2 ^ K` in binary.  A *decision DAG* for `F` (`IsDAG`) attaches to every node `j` a
set `P j` of clauses ("pieces": pointer at `j` ⇒ these clauses hold) and a set `br j` of
branches `(G, a)`: a guard cube `G` on input names and a successor `a > j` whose pieces are RUP
from `F`, the pieces of `j` and `G` (or no successor, and then a unit-propagation conflict).
The guards of a node are exhaustive by unit propagation, and guards with different successors
clash.

* `case_split`: if `E ∨ ¬(cube W U)` is RUP for every total assignment `U` of `W`, then `E` is
  derived in fewer than `2 ^ (|W| + 1)` RUP steps.
* `init_run`: `F ⟶ F ∪ New P Z 0`.
* `step_run`: `F ∪ New P Z t ⟶ F ∪ New P Z' (t + 1)` for `t < 2 ^ K`.
* `end_run`: `F ∪ New P Z (2 ^ K) ⟶ ⊥`.
* **`walk`**: a DRAT run from `F` to the empty clause on the names `Vin`, `Z`, `Z'`, of length
  polynomial in `2 ^ K`, `g`, `p`, `K`, `|F|`.
-/

namespace Redundancy.PointerWalk

open Finset SpareElimination TwoWorlds

variable {n K : ℕ}

/-! ### Cubes and clauses -/

/-- Bit `c` of the pointer value `j`, as a literal of the bank `Z`. -/
def ptLit (Z : Fin K → Fin n) (j : ℕ) (c : Fin K) : Lit n := (Z c, j.testBit c)

/-- The cube "`Z = j`". -/
def eqCube (Z : Fin K → Fin n) (j : ℕ) : Finset (Lit n) := univ.image (ptLit Z j)

/-- The clause "`Z ≠ j`". -/
def neCl (Z : Fin K → Fin n) (j : ℕ) : Clause n := negc (eqCube Z j)

/-- The total assignment on the names `S` that makes exactly the names of `U` true. -/
def cube (S U : Finset (Fin n)) : Finset (Lit n) := S.image fun x => (x, decide (x ∈ U))

theorem mem_negc {T : Finset (Lit n)} {l : Lit n} : l ∈ negc T ↔ l.neg ∈ T := by
  unfold negc
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    rwa [SpareElimination.neg_neg]
  · intro h
    exact mem_image.mpr ⟨l.neg, h, SpareElimination.neg_neg l⟩

theorem mem_cube {S U : Finset (Fin n)} {l : Lit n} :
    l ∈ cube S U ↔ l.1 ∈ S ∧ l.2 = decide (l.1 ∈ U) := by
  unfold cube
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩
    exact mem_image.mpr ⟨l.1, h1, Prod.ext rfl h2.symm⟩

theorem mem_negc_cube {S U : Finset (Fin n)} {x : Fin n} {v : Bool} :
    ((x, v) : Lit n) ∈ negc (cube S U) ↔ x ∈ S ∧ (!v) = decide (x ∈ U) :=
  mem_negc.trans mem_cube

theorem negc_cube_var {S U : Finset (Fin n)} {l : Lit n} (h : l ∈ negc (cube S U)) : l.1 ∈ S :=
  (mem_cube.mp (mem_negc.mp h)).1

theorem false_negc {T b : Finset (Lit n)} (h : T ⊆ b) : ∀ l ∈ negc T, l.neg ∈ b :=
  fun _ hl => h (mem_negc.mp hl)

theorem sub_of_false_negc {T b : Finset (Lit n)} (h : ∀ l ∈ negc T, l.neg ∈ b) : T ⊆ b := by
  intro l hl
  have h1 : l.neg ∈ negc T := mem_negc.mpr (by rwa [SpareElimination.neg_neg])
  have h2 := h l.neg h1
  rwa [SpareElimination.neg_neg] at h2

theorem not_taut_empty : ¬ Taut (∅ : Clause n) :=
  fun ⟨_, h, _⟩ => absurd h (notMem_empty _)

theorem not_taut_union {A B : Clause n} (hA : ¬ Taut A) (hB : ¬ Taut B)
    (h : ∀ l ∈ A, ∀ l' ∈ B, l.1 ≠ l'.1) : ¬ Taut (A ∪ B) := by
  rintro ⟨x, h1, h2⟩
  rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
  · exact hA ⟨x, h1, h2⟩
  · exact h _ h1 _ h2 rfl
  · exact h _ h2 _ h1 rfl
  · exact hB ⟨x, h1, h2⟩

theorem not_taut_negc_cube (S U : Finset (Fin n)) : ¬ Taut (negc (cube S U)) := by
  rintro ⟨x, h1, h2⟩
  have e1 : (!true) = decide (x ∈ U) := (mem_negc_cube.mp h1).2
  have e2 : (!false) = decide (x ∈ U) := (mem_negc_cube.mp h2).2
  rw [← e1] at e2
  cases e2

/-! ### Pointer values -/

theorem bits_inj {i j : ℕ} (hi : i < 2 ^ K) (hj : j < 2 ^ K)
    (h : ∀ c : Fin K, i.testBit c = j.testBit c) : i = j := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < K
  · exact h ⟨k, hk⟩
  · have hle : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi hle),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj hle)]

theorem bits_exists (f : Fin K → Bool) : ∃ i < 2 ^ K, ∀ c : Fin K, i.testBit c = f c :=
  ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f, fun c => Nat.testBit_ofBits_lt f c c.2⟩

theorem ptLit_of_ne (Z : Fin K → Fin n) {i j : ℕ} {c : Fin K}
    (h : i.testBit c ≠ j.testBit c) : ptLit Z i c = (ptLit Z j c).neg := by
  refine Prod.ext rfl ?_
  show i.testBit c = !j.testBit c
  revert h
  cases i.testBit c <;> cases j.testBit c <;> simp

theorem mem_neCl (Z : Fin K → Fin n) (j : ℕ) (c : Fin K) : (ptLit Z j c).neg ∈ neCl Z j :=
  mem_image_of_mem _ (mem_image_of_mem _ (mem_univ c))

theorem neCl_lit {Z : Fin K → Fin n} {j : ℕ} {l : Lit n} (h : l ∈ neCl Z j) :
    ∃ c, l = (ptLit Z j c).neg := by
  obtain ⟨m, hm, rfl⟩ := mem_image.mp h
  obtain ⟨c, -, rfl⟩ := mem_image.mp hm
  exact ⟨c, rfl⟩

theorem neCl_var {Z : Fin K → Fin n} {j : ℕ} {l : Lit n} (h : l ∈ neCl Z j) :
    ∃ c, Z c = l.1 := by
  obtain ⟨c, rfl⟩ := neCl_lit h
  exact ⟨c, rfl⟩

theorem not_taut_neCl {Z : Fin K → Fin n} (hZ : Function.Injective Z) (j : ℕ) :
    ¬ Taut (neCl Z j) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨c, e1⟩ := neCl_lit h1
  obtain ⟨c', e2⟩ := neCl_lit h2
  have f1 : x = Z c := congrArg Prod.fst e1
  have f2 : x = Z c' := congrArg Prod.fst e2
  have hc : c = c' := hZ (f1.symm.trans f2)
  subst hc
  have b1 : true = !j.testBit c := congrArg Prod.snd e1
  have b2 : false = !j.testBit c := congrArg Prod.snd e2
  rw [← b1] at b2
  cases b2

/-- Different pointer values clash. -/
theorem taut_neCl_ne (Z : Fin K → Fin n) {i j : ℕ} (hi : i < 2 ^ K) (hj : j < 2 ^ K)
    (hne : i ≠ j) : Taut (neCl Z i ∪ neCl Z j) := by
  have hex : ∃ c : Fin K, i.testBit c ≠ j.testBit c := by
    by_contra hall
    push Not at hall
    exact hne (bits_inj hi hj hall)
  obtain ⟨c, hc⟩ := hex
  refine taut_iff.mpr ⟨ptLit Z i c, mem_union_right _ ?_, mem_union_left _ (mem_neCl Z i c)⟩
  rw [ptLit_of_ne Z hc]
  exact mem_neCl Z j c

/-- A consistent set of literals holds at most one pointer value. -/
theorem eqCube_inj {Z : Fin K → Fin n} {b : Finset (Lit n)} (hb : Cons b) {i j : ℕ}
    (hi : i < 2 ^ K) (hj : j < 2 ^ K) (h1 : eqCube Z i ⊆ b) (h2 : eqCube Z j ⊆ b) : i = j := by
  refine bits_inj hi hj fun c => ?_
  by_contra hne
  have m1 : ptLit Z i c ∈ b := h1 (mem_image_of_mem _ (mem_univ c))
  have m2 : ptLit Z j c ∈ b := h2 (mem_image_of_mem _ (mem_univ c))
  rw [ptLit_of_ne Z hne] at m1
  exact hb _ m2 m1

/-- A total assignment on a set containing the bank fixes a pointer value. -/
theorem exists_eqCube {Z : Fin K → Fin n} {W U : Finset (Fin n)} (hW : ∀ c, Z c ∈ W)
    {b : Finset (Lit n)} (hb : cube W U ⊆ b) : ∃ i < 2 ^ K, eqCube Z i ⊆ b := by
  obtain ⟨i, hi, hbits⟩ := bits_exists fun c => decide (Z c ∈ U)
  refine ⟨i, hi, fun l hl => ?_⟩
  obtain ⟨c, -, rfl⟩ := mem_image.mp hl
  exact hb (mem_cube.mpr ⟨hW c, hbits c⟩)

/-! ### Unit propagation -/

theorem rup_weaken {Γ : CNF n} {C D : Clause n} (h : C ⊆ D) (hr : RUP Γ C) : RUP Γ D :=
  rup_iff.mpr fun b hb => by
    obtain ⟨l, hl, hn⟩ := rup_iff.mp hr b hb
    exact ⟨l, h hl, hn⟩

theorem rup_of_false {Γ : CNF n} {C : Clause n}
    (h : ∀ b, Model Γ b → (∀ l ∈ C, l.neg ∈ b) → False) : RUP Γ C :=
  rup_iff.mpr fun b hb => by
    by_contra hc
    push Not at hc
    exact h b hb hc

theorem false_of_rup {Γ : CNF n} {C : Clause n} (hr : RUP Γ C) {b : Finset (Lit n)}
    (hb : Model Γ b) (h : ∀ l ∈ C, l.neg ∈ b) : False := by
  obtain ⟨l, hl, hn⟩ := rup_iff.mp hr b hb
  exact hn (h l hl)

theorem live_of_union {b : Finset (Lit n)} {X R : Clause n} (hb : Cons b)
    (hX : ∀ l ∈ X, l.neg ∈ b) (h : Live b (X ∪ R)) : Live b R := by
  have key : ∀ l ∈ X ∪ R, l.neg ∉ b → l ∈ R := fun l hl hn => by
    rcases mem_union.mp hl with h | h
    · exact absurd (hX l h) hn
    · exact h
  rcases h with ⟨l, hl, hlb⟩ | ⟨l, hl, l', hl', hne, h1, h2⟩
  · exact Or.inl ⟨l, key l hl (fun hn => hb l hlb hn), hlb⟩
  · exact Or.inr ⟨l, key l hl h1, l', key l' hl' h2, hne, h1, h2⟩

/-- **Model transfer.** A fixpoint of a database containing `F` and the guarded pieces `X ∨ R`,
in which the guard `X` is false and the clauses of `Ex` are live, is a fixpoint of `F`, the
pieces and `Ex`. -/
theorem model_transfer {Γ : CNF n} {b : Finset (Lit n)} (hb : Model Γ b) {F Pt Ex : CNF n}
    {X : Clause n} (hF : F ⊆ Γ) (hP : ∀ R ∈ Pt, X ∪ R ∈ Γ)
    (hX : ∀ l ∈ X, l.neg ∈ b) (hEx : ∀ C ∈ Ex, Live b C) : Model (F ∪ Pt ∪ Ex) b := by
  refine ⟨hb.1, fun C hC => ?_⟩
  rcases mem_union.mp hC with hC | hC
  · rcases mem_union.mp hC with hC | hC
    · exact hb.2 C (hF hC)
    · exact live_of_union hb.1 hX (hb.2 _ (hP C hC))
  · exact hEx C hC

theorem live_units {b T : Finset (Lit n)} (hT : T ⊆ b) : ∀ C ∈ units T, Live b C := by
  intro C hC
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hC
  exact Or.inl ⟨l, mem_singleton_self _, hT hl⟩

/-! ### The case-split lemma -/

theorem cube_insert_sub {x : Fin n} {W U : Finset (Fin n)} (hx : x ∉ W) (hU : U ⊆ W)
    (bv : Bool) :
    negc (cube (insert x W) (if bv then U else insert x U)) ⊆
      insert (x, bv) (negc (cube W U)) := by
  rintro ⟨y, v⟩ hl
  obtain ⟨h1, h2⟩ := mem_negc_cube.mp hl
  rcases mem_insert.mp h1 with rfl | hy
  · refine mem_insert.mpr (Or.inl ?_)
    have hyU : y ∉ U := fun h => hx (hU h)
    cases bv <;> cases v <;> simp_all
  · have hne : y ≠ x := fun e => hx (e ▸ hy)
    refine mem_insert_of_mem (mem_negc_cube.mpr ⟨hy, ?_⟩)
    rw [h2]
    cases bv <;> simp [hne]

/-- **Case split.** If `E ∨ ¬(cube W U)` is RUP for every total assignment `U` of the names
`W`, then `E` is derived by RUP steps. -/
theorem case_split {V : Fin n → Prop} (W : Finset (Fin n)) :
    ∀ (E : Clause n) (Γ : CNF n), ¬ Taut E → (∀ l ∈ E, V l.1) → (∀ x ∈ W, V x) →
      (∀ U ⊆ W, RUP Γ (E ∪ negc (cube W U))) →
      ∃ L Γ', Run (Step .RAT) V Γ L Γ' ∧ Γ ⊆ Γ' ∧ E ∈ Γ' ∧
        L.length + 1 ≤ 2 ^ (W.card + 1) := by
  induction W using Finset.induction_on with
  | empty =>
    intro E Γ hE hEV _ h
    have h0 := h ∅ subset_rfl
    have e : E ∪ negc (cube ∅ ∅) = E := by simp [cube, negc]
    rw [e] at h0
    have rE : Run (Step .RAT) V Γ [.add E] (insert E Γ) := ⟨hE, hEV, Or.inl h0, rfl⟩
    exact ⟨[.add E], insert E Γ, rE, subset_insert _ _, mem_insert_self _ _, by simp⟩
  | insert x W hx ih =>
    intro E Γ hE hEV hWV h
    have hWV' : ∀ y ∈ W, V y := fun y hy => hWV y (mem_insert_of_mem hy)
    have hsub : ∀ (bv : Bool) (Γ₁ : CNF n), Γ ⊆ Γ₁ → ∀ U ⊆ W,
        RUP Γ₁ (insert (x, bv) E ∪ negc (cube W U)) := by
      intro bv Γ₁ hΓ U hU
      have hU' : (if bv then U else insert x U) ⊆ insert x W := by
        cases bv
        · exact insert_subset_insert _ hU
        · exact hU.trans (subset_insert _ _)
      refine rup_mono hΓ (rup_weaken ?_ (h _ hU'))
      intro l hl
      rcases mem_union.mp hl with hl | hl
      · exact mem_union_left _ (mem_insert_of_mem hl)
      · rcases mem_insert.mp (cube_insert_sub hx hU bv hl) with e | e
        · exact mem_union_left _ (e ▸ mem_insert_self _ _)
        · exact mem_union_right _ e
    have hcard : (insert x W).card = W.card + 1 := card_insert_of_notMem hx
    have hpow := pow_succ 2 (W.card + 1)
    by_cases hex : ∃ bv, (x, bv) ∈ E
    · obtain ⟨bv, hbv⟩ := hex
      obtain ⟨L, Γ', r, s1, s2, len⟩ := ih E Γ hE hEV hWV' (fun U hU => by
        have h1 := hsub bv Γ subset_rfl U hU
        rwa [insert_eq_of_mem hbv] at h1)
      refine ⟨L, Γ', r, s1, s2, ?_⟩
      rw [hcard]
      omega
    · push Not at hex
      have hnt : ∀ bv, ¬ Taut (insert (x, bv) E) := fun bv => not_taut_insert hE (hex _)
      have hV' : ∀ bv, ∀ l ∈ insert (x, bv) E, V l.1 := by
        intro bv l hl
        rcases mem_insert.mp hl with rfl | hl
        · exact hWV x (mem_insert_self _ _)
        · exact hEV l hl
      obtain ⟨L1, Γ1, r1, s1, m1, len1⟩ :=
        ih _ Γ (hnt true) (hV' true) hWV' (hsub true Γ subset_rfl)
      obtain ⟨L2, Γ2, r2, s2, m2, len2⟩ :=
        ih _ Γ1 (hnt false) (hV' false) hWV' (hsub false Γ1 s1)
      have hr : RUP Γ2 E := by
        refine rup_of_false fun b hb hf => ?_
        have ht : ((x, true) : Lit n) ∈ b := hb.unit (s2 m1) fun l' h1 h2 => by
          rcases mem_insert.mp h1 with e | e
          · exact absurd e h2
          · exact hf l' e
        have hf' : ((x, false) : Lit n) ∈ b := hb.unit m2 fun l' h1 h2 => by
          rcases mem_insert.mp h1 with e | e
          · exact absurd e h2
          · exact hf l' e
        exact hb.1 _ ht hf'
      have rE : Run (Step .RAT) V Γ2 [.add E] (insert E Γ2) := ⟨hE, hEV, Or.inl hr, rfl⟩
      refine ⟨L1 ++ (L2 ++ [.add E]), insert E Γ2, run_append r1 (run_append r2 rE),
        s1.trans (s2.trans (subset_insert _ _)), mem_insert_self _ _, ?_⟩
      rw [hcard]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Add those clauses of `Cs` that are not tautological; all of them are RUP. -/
theorem add_opt {V : Fin n → Prop} (Cs : Finset (Clause n)) :
    ∀ Γ : CNF n, (∀ C ∈ Cs, (∀ l ∈ C, V l.1) ∧ RUP Γ C) →
      ∃ L Γ', Run (Step .RAT) V Γ L Γ' ∧ Γ ⊆ Γ' ∧ (∀ C ∈ Cs, ¬ Taut C → C ∈ Γ') ∧
        L.length ≤ Cs.card := by
  induction Cs using Finset.induction_on with
  | empty =>
    intro Γ _
    exact ⟨[], Γ, rfl, subset_rfl, fun C hC => absurd hC (notMem_empty C), by simp⟩
  | insert C Cs hC ih =>
    intro Γ h
    obtain ⟨h1, h2⟩ := h C (mem_insert_self _ _)
    rw [card_insert_of_notMem hC]
    by_cases ht : Taut C
    · obtain ⟨L, Γ', r, s, m, len⟩ := ih Γ fun C' hC' => h C' (mem_insert_of_mem hC')
      refine ⟨L, Γ', r, s, fun C' hC' hnt => ?_, by omega⟩
      rcases mem_insert.mp hC' with rfl | hC'
      · exact absurd ht hnt
      · exact m C' hC' hnt
    · have rC : Run (Step .RAT) V Γ [.add C] (insert C Γ) := ⟨ht, h1, Or.inl h2, rfl⟩
      obtain ⟨L, Γ', r, s, m, len⟩ := ih (insert C Γ) fun C' hC' =>
        ⟨(h C' (mem_insert_of_mem hC')).1,
          rup_mono (subset_insert _ _) (h C' (mem_insert_of_mem hC')).2⟩
      refine ⟨[.add C] ++ L, Γ', run_append rC r, (subset_insert _ _).trans s,
        fun C' hC' hnt => ?_, ?_⟩
      · rcases mem_insert.mp hC' with rfl | hC'
        · exact s (mem_insert_self _ _)
        · exact m C' hC' hnt
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

/-- Derive a set of target clauses one after the other. -/
theorem derive_each {V : Fin n → Prop} (c : ℕ) (Tg : Finset (Clause n)) :
    ∀ Γ : CNF n, (∀ E ∈ Tg, ∀ Γ', Γ ⊆ Γ' →
        ∃ L Γ'', Run (Step .RAT) V Γ' L Γ'' ∧ Γ' ⊆ Γ'' ∧ E ∈ Γ'' ∧ L.length ≤ c) →
      ∃ L Γ', Run (Step .RAT) V Γ L Γ' ∧ Γ ⊆ Γ' ∧ Tg ⊆ Γ' ∧ L.length ≤ Tg.card * c := by
  induction Tg using Finset.induction_on with
  | empty =>
    intro Γ _
    exact ⟨[], Γ, rfl, subset_rfl, empty_subset _, by simp⟩
  | insert E Tg hE ih =>
    intro Γ h
    obtain ⟨L1, Γ1, r1, s1, m1, len1⟩ := h E (mem_insert_self _ _) Γ subset_rfl
    obtain ⟨L2, Γ2, r2, s2, m2, len2⟩ := ih Γ1 fun E' hE' Γ' hΓ' =>
      h E' (mem_insert_of_mem hE') Γ' (s1.trans hΓ')
    refine ⟨L1 ++ L2, Γ2, run_append r1 r2, s1.trans s2, insert_subset (s2 m1) m2, ?_⟩
    rw [card_insert_of_notMem hE, List.length_append, Nat.succ_mul]
    omega

/-- After a run, delete everything outside a target contained in the result. -/
theorem run_trim {I : CNF n → Clause n → Prop} {V : Fin n → Prop} {Γ Γ' T : CNF n}
    {L : List (DStep n)} (r : Run I V Γ L Γ') (hT : T ⊆ Γ') :
    ∃ L', Run I V Γ L' T ∧ L'.length ≤ 2 * L.length + Γ.card := by
  obtain ⟨L0, r0, l0⟩ := run_dels_finset (I := I) (V := V) (Γ' \ T) Γ' sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hT] at r0
  refine ⟨L ++ L0, run_append r r0, ?_⟩
  have c1 := run_card r
  have c2 := card_le_card (sdiff_subset (s := Γ') (t := T))
  rw [List.length_append]
  omega

/-! ### Definitions of a bank -/

/-- For every pair (side clause `X`, value `a`) of `T` and every bit `c`, the clause
`X ∨ (bit c of Z' = bit c of a)`. -/
def defs (Z' : Fin K → Fin n) (T : Finset (Clause n × ℕ)) : CNF n :=
  (T ×ˢ (univ : Finset (Fin K))).image fun q => insert (ptLit Z' q.1.2 q.2) q.1.1

theorem mem_defs {Z' : Fin K → Fin n} {T : Finset (Clause n × ℕ)} {C : Clause n} :
    C ∈ defs Z' T ↔ ∃ X a c, (X, a) ∈ T ∧ C = insert (ptLit Z' a c) X := by
  unfold defs
  constructor
  · intro h
    obtain ⟨⟨⟨X, a⟩, c⟩, hq, rfl⟩ := mem_image.mp h
    exact ⟨X, a, c, (mem_product.mp hq).1, rfl⟩
  · rintro ⟨X, a, c, h, rfl⟩
    exact mem_image.mpr ⟨((X, a), c), mem_product.mpr ⟨h, mem_univ _⟩, rfl⟩

theorem card_defs_le (Z' : Fin K → Fin n) (T : Finset (Clause n × ℕ)) :
    (defs Z' T).card ≤ T.card * K := by
  unfold defs
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, card_univ, Fintype.card_fin]

/-- **Defining a fresh bank.** The definition clauses are blocked on their `Z'` literal as soon
as side clauses with different values clash. -/
theorem run_defs {V : Fin n → Prop} {Z' : Fin K → Fin n} (hZ' : Function.Injective Z')
    (hV : ∀ c, V (Z' c)) {Γ : CNF n} (hΓ : ∀ D ∈ Γ, ∀ l ∈ D, l.1 ∉ Set.range Z')
    (T : Finset (Clause n × ℕ))
    (hT : ∀ q ∈ T, ¬ Taut q.1 ∧ ∀ l ∈ q.1, V l.1 ∧ l.1 ∉ Set.range Z')
    (hclash : ∀ q ∈ T, ∀ q' ∈ T, q.2 ≠ q'.2 → Taut (q.1 ∪ q'.1)) :
    ∃ L, Run (Step .RAT) V Γ L (Γ ∪ defs Z' T) ∧ L.length ≤ T.card * K := by
  obtain ⟨L, r, len⟩ := run_adds_finset (I := Step .RAT) (V := V) (defs Z' T) Γ (by
    intro C hC Γ' _ h2
    obtain ⟨X, a, c, hq, rfl⟩ := mem_defs.mp hC
    obtain ⟨hX, hXV⟩ := hT _ hq
    refine ⟨not_taut_insert hX (fun h => (hXV _ h).2 ⟨c, rfl⟩), ?_,
      Or.inr ⟨ptLit Z' a c, mem_insert_self _ _, fun D hD hn => Or.inl ?_⟩⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact hV c
      · exact (hXV l hl).1
    · rcases mem_union.mp (h2 hD) with hD | hD
      · exact absurd (show (ptLit Z' a c).neg.1 ∈ Set.range Z' from ⟨c, rfl⟩) (hΓ D hD _ hn)
      · obtain ⟨X', a', c', hq', rfl⟩ := mem_defs.mp hD
        obtain ⟨-, hXV'⟩ := hT _ hq'
        rcases mem_insert.mp hn with e | e
        · have e1 : Z' c = Z' c' := congrArg Prod.fst e
          have hc : c = c' := hZ' e1
          subst hc
          have hbit : (!a.testBit c) = a'.testBit c := congrArg Prod.snd e
          have hne : a ≠ a' := by
            rintro rfl
            simp at hbit
          refine taut_mono ?_ (hclash _ hq _ hq' hne)
          intro l hl
          rcases mem_union.mp hl with hl | hl
          · exact mem_union_left _ (mem_erase.mpr
              ⟨fun e' => (hXV l hl).2 ⟨c, (congrArg Prod.fst e').symm⟩, mem_insert_of_mem hl⟩)
          · exact mem_union_right _ (mem_erase.mpr
              ⟨fun e' => (hXV' l hl).2 ⟨c, (congrArg Prod.fst e').symm⟩, mem_insert_of_mem hl⟩)
        · exact absurd (show (ptLit Z' a c).neg.1 ∈ Set.range Z' from ⟨c, rfl⟩) (hXV' _ e).2)
  exact ⟨L, r, by rw [len]; exact card_defs_le Z' T⟩

/-- A definition clause whose side clause is false propagates the value. -/
theorem def_prop {Γ : CNF n} {b : Finset (Lit n)} (hb : Model Γ b) {Z' : Fin K → Fin n}
    {T : Finset (Clause n × ℕ)} {X : Clause n} {a : ℕ} (hq : (X, a) ∈ T)
    (hsub : defs Z' T ⊆ Γ) (hX : ∀ l ∈ X, l.neg ∈ b) : eqCube Z' a ⊆ b := by
  intro l hl
  obtain ⟨c, -, rfl⟩ := mem_image.mp hl
  exact hb.unit (hsub (mem_defs.mpr ⟨X, a, c, hq, rfl⟩)) fun l' h1 h2 => by
    rcases mem_insert.mp h1 with e | e
    · exact absurd e h2
    · exact hX l' e

/-! ### Decision DAGs and the invariant -/

/-- **Decision DAG** for `F` with nodes `j < 2 ^ K`: pieces `P j` (at most `p`, on the names
`Vin`) and branches `br j` (at most `g`): a branch `(G, a)` is a guard cube `G` on the names
`Vin` with the successor `a`, if any. -/
structure IsDAG (F : CNF n) (Vin : Fin n → Prop) (K g p : ℕ) (P : ℕ → CNF n)
    (br : ℕ → Finset (Finset (Lit n) × Option ℕ)) : Prop where
  P0 : P 0 = ∅
  Pcard : ∀ j < 2 ^ K, (P j).card ≤ p
  Ptaut : ∀ j < 2 ^ K, TautFree (P j)
  Pvars : ∀ j < 2 ^ K, VarsIn Vin (P j)
  brcard : ∀ t < 2 ^ K, (br t).card ≤ g
  Gvars : ∀ t < 2 ^ K, ∀ q ∈ br t, ∀ l ∈ q.1, Vin l.1
  Gtaut : ∀ t < 2 ^ K, ∀ q ∈ br t, ¬ Taut (negc q.1)
  clash : ∀ t < 2 ^ K, ∀ G a G' a', (G, some a) ∈ br t → (G', some a') ∈ br t → a ≠ a' →
    ∃ l ∈ G, l.neg ∈ G'
  exh : ∀ t < 2 ^ K, RUP (F ∪ P t ∪ (br t).image fun q => negc q.1) ∅
  step : ∀ t < 2 ^ K, ∀ G a, (G, some a) ∈ br t →
    t < a ∧ a < 2 ^ K ∧ ∀ R ∈ P a, RUP (F ∪ P t ∪ units G) R
  leaf : ∀ t < 2 ^ K, ∀ G, (G, none) ∈ br t → RUP (F ∪ P t ∪ units G) ∅

/-- The invariant at time `t` is `F ∪ New P Z t`: the pointer is not below `t`, and at `j ≥ t`
the pieces of `j` hold. -/
def New (P : ℕ → CNF n) (Z : Fin K → Fin n) (t : ℕ) : CNF n :=
  (range t).image (neCl Z) ∪
    (Ico t (2 ^ K)).biUnion fun j => (P j).image fun R => neCl Z j ∪ R

theorem mem_New {P : ℕ → CNF n} {Z : Fin K → Fin n} {t : ℕ} {C : Clause n} :
    C ∈ New P Z t ↔ (∃ j < t, C = neCl Z j) ∨
      ∃ j, t ≤ j ∧ j < 2 ^ K ∧ ∃ R ∈ P j, C = neCl Z j ∪ R := by
  unfold New
  rw [mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, h⟩)
    · exact Or.inl ⟨j, mem_range.mp hj, rfl⟩
    · obtain ⟨R, hR, rfl⟩ := mem_image.mp h
      exact Or.inr ⟨j, (mem_Ico.mp hj).1, (mem_Ico.mp hj).2, R, hR, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, h1, h2, R, hR, rfl⟩)
    · exact Or.inl ⟨j, mem_range.mpr hj, rfl⟩
    · exact Or.inr ⟨j, mem_Ico.mpr ⟨h1, h2⟩, mem_image_of_mem _ hR⟩

section DAG
variable {F : CNF n} {Vin V : Fin n → Prop} {g p : ℕ} {P : ℕ → CNF n}
  {br : ℕ → Finset (Finset (Lit n) × Option ℕ)}

theorem card_New_le (hD : IsDAG F Vin K g p P br) (Z : Fin K → Fin n) {t : ℕ}
    (ht : t ≤ 2 ^ K) : (New P Z t).card ≤ 2 ^ K + 2 ^ K * p := by
  unfold New
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [card_range]
    exact ht
  · refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ p fun j hj =>
      card_image_le.trans (hD.Pcard j (mem_Ico.mp hj).2)).trans ?_
    rw [Nat.card_Ico, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem new_vars (hD : IsDAG F Vin K g p P br) (Z : Fin K → Fin n) (t : ℕ) :
    ∀ D ∈ New P Z t, ∀ l ∈ D, Vin l.1 ∨ l.1 ∈ Set.range Z := by
  intro D hD' l hl
  rcases mem_New.mp hD' with ⟨j, -, rfl⟩ | ⟨j, -, hj, R, hR, rfl⟩
  · exact Or.inr (neCl_var hl)
  · rcases mem_union.mp hl with hl | hl
    · exact Or.inr (neCl_var hl)
    · exact Or.inl (hD.Pvars j hj R hR l hl)

theorem new_not_taut (hD : IsDAG F Vin K g p P br) {Z : Fin K → Fin n}
    (hZ : Function.Injective Z) (hZV : ∀ c, ¬ Vin (Z c)) (t : ℕ) :
    ∀ D ∈ New P Z t, ¬ Taut D := by
  intro D hD'
  rcases mem_New.mp hD' with ⟨j, -, rfl⟩ | ⟨j, -, hj, R, hR, rfl⟩
  · exact not_taut_neCl hZ j
  · refine not_taut_union (not_taut_neCl hZ j) (hD.Ptaut j hj R hR) fun l hl l' hl' e => ?_
    obtain ⟨c, hc⟩ := neCl_var hl
    refine hZV c ?_
    rw [hc, e]
    exact hD.Pvars j hj R hR l' hl'
/-- The side clauses and values that define the next pointer from the pointer `Z` at time
`t`. -/
def wT (Z : Fin K → Fin n) (br : ℕ → Finset (Finset (Lit n) × Option ℕ)) (t : ℕ) :
    Finset (Clause n × ℕ) :=
  (Ioo t (2 ^ K)).image (fun j => (neCl Z j, j)) ∪
    (br t).biUnion fun q => q.2.toFinset.image fun a => (neCl Z t ∪ negc q.1, a)

theorem mem_wT {Z : Fin K → Fin n} {t : ℕ} {q : Clause n × ℕ} :
    q ∈ wT Z br t ↔ (∃ j, t < j ∧ j < 2 ^ K ∧ q = (neCl Z j, j)) ∨
      ∃ G a, (G, some a) ∈ br t ∧ q = (neCl Z t ∪ negc G, a) := by
  unfold wT
  rw [mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨⟨G, o⟩, hq, h⟩)
    · exact Or.inl ⟨j, (mem_Ioo.mp hj).1, (mem_Ioo.mp hj).2, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      have e : o = some a := Option.mem_toFinset.mp ha
      subst e
      exact Or.inr ⟨G, a, hq, rfl⟩
  · rintro (⟨j, h1, h2, rfl⟩ | ⟨G, a, hq, rfl⟩)
    · exact Or.inl ⟨j, mem_Ioo.mpr ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨(G, some a), hq,
        mem_image.mpr ⟨a, Option.mem_toFinset.mpr rfl, rfl⟩⟩

theorem card_wT_le (Z : Fin K → Fin n) {t : ℕ} (hg : (br t).card ≤ g) :
    (wT Z br t).card ≤ 2 ^ K + g := by
  unfold wT
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [Nat.card_Ioo]
    exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  · refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans ?_
    · refine card_image_le.trans ?_
      rcases q with ⟨G, o⟩
      cases o <;> simp
    · rw [smul_eq_mul, mul_one]
      exact hg

/-! ### Costs -/

/-- Steps of `init_run`. -/
def initCost (K p f : ℕ) : ℕ := 2 * (K + (2 ^ K + 2 ^ K * p)) + f

/-- Steps of `step_run`. -/
def stepCost (K g p f : ℕ) : ℕ :=
  2 * ((2 ^ K + g) * K + (2 ^ K + 2 ^ K * p) * (g + 1 + 2 ^ (K + 1))) + (f + (2 ^ K + 2 ^ K * p))

/-! ### Init, step, end -/

/-- **Init.** `F ⟶ F ∪ New P Z 0`: set the pointer to `0`, add the guarded pieces, forget the
pointer. -/
theorem init_run (hF : VarsIn Vin F) (hD : IsDAG F Vin K g p P br) {Z : Fin K → Fin n}
    (hZ : Function.Injective Z) (hZV : ∀ c, ¬ Vin (Z c)) (hVin : ∀ x, Vin x → V x)
    (hVZ : ∀ c, V (Z c)) :
    ∃ L, Run (Step .RAT) V F L (F ∪ New P Z 0) ∧ L.length ≤ initCost K p F.card := by
  obtain ⟨L1, r1, len1⟩ := run_defs (V := V) hZ hVZ (Γ := F)
    (fun D hD' l hl ⟨c, e⟩ => hZV c (by rw [e]; exact hF D hD' l hl)) {((∅ : Clause n), 0)}
    (by
      intro q hq
      rw [mem_singleton] at hq
      subst hq
      exact ⟨not_taut_empty, fun l hl => absurd hl (notMem_empty l)⟩)
    (by
      intro q hq q' hq' hne
      rw [mem_singleton] at hq hq'
      subst hq
      subst hq'
      exact absurd rfl hne)
  obtain ⟨L2, r2, len2⟩ := run_adds_finset (I := Step .RAT) (V := V) (New P Z 0)
    (F ∪ defs Z {((∅ : Clause n), 0)}) (by
      intro C hC Γ' h1 _
      refine ⟨new_not_taut hD hZ hZV 0 C hC, fun l hl => ?_, Or.inl ?_⟩
      · rcases new_vars hD Z 0 C hC l hl with h | ⟨c, hc⟩
        · exact hVin _ h
        · rw [← hc]
          exact hVZ c
      · refine rup_of_false fun b hb hf => ?_
        have h0 : eqCube Z 0 ⊆ b := def_prop hb (mem_singleton_self _)
          (subset_union_right.trans h1) fun l hl => absurd hl (notMem_empty l)
        rcases mem_New.mp hC with ⟨j, hj, -⟩ | ⟨j, -, hj, R, hR, rfl⟩
        · omega
        · have hjb : eqCube Z j ⊆ b :=
            sub_of_false_negc fun l hl => hf l (mem_union_left _ hl)
          have e : j = 0 := eqCube_inj hb.1 hj (Nat.two_pow_pos K) hjb h0
          subst e
          rw [hD.P0] at hR
          exact absurd hR (notMem_empty R))
  obtain ⟨L3, r3, len3⟩ := run_trim (T := F ∪ New P Z 0) (run_append r1 r2)
    (union_subset_union subset_union_left subset_rfl)
  refine ⟨L3, r3, ?_⟩
  have c1 := card_New_le hD Z (Nat.zero_le (2 ^ K))
  rw [List.length_append] at len3
  rw [card_singleton] at len1
  unfold initCost
  omega
/-- **Step.** `F ∪ New P Z t ⟶ F ∪ New P Z' (t + 1)`: define the next pointer in the bank
`Z'`; derive every clause `E` of the new invariant: first `E ∨ Z ≠ t ∨ ¬G` for the guards `G`
of `t`, then `E ∨ Z ≠ t`, then `E` by a case split on the old pointer; delete the rest. -/
theorem step_run (hF : VarsIn Vin F) (hD : IsDAG F Vin K g p P br) {Z Z' : Fin K → Fin n}
    (hZ : Function.Injective Z) (hZV : ∀ c, ¬ Vin (Z c)) (hZ' : Function.Injective Z')
    (hZ'V : ∀ c, ¬ Vin (Z' c)) (hZZ' : ∀ c c', Z c ≠ Z' c') (hVin : ∀ x, Vin x → V x)
    (hVZ : ∀ c, V (Z c)) (hVZ' : ∀ c, V (Z' c)) {t : ℕ} (ht : t < 2 ^ K) :
    ∃ L, Run (Step .RAT) V (F ∪ New P Z t) L (F ∪ New P Z' (t + 1)) ∧
      L.length ≤ stepCost K g p F.card := by
  -- names of the old database
  have hΓ0 : ∀ D ∈ F ∪ New P Z t, ∀ l ∈ D, Vin l.1 ∨ l.1 ∈ Set.range Z := by
    intro D hD' l hl
    rcases mem_union.mp hD' with h | h
    · exact Or.inl (hF D h l hl)
    · exact new_vars hD Z t D h l hl
  have hnotZ' : ∀ x, Vin x ∨ x ∈ Set.range Z → x ∉ Set.range Z' := by
    rintro x (h | ⟨c, rfl⟩) ⟨c', e⟩
    · exact hZ'V c' (by rw [e]; exact h)
    · exact hZZ' c c' e.symm
  have hVall : ∀ x, Vin x ∨ x ∈ Set.range Z → V x := by
    rintro x (h | ⟨c, rfl⟩)
    · exact hVin x h
    · exact hVZ c
  have hneV : ∀ j, ∀ l ∈ neCl Z j, V l.1 ∧ l.1 ∉ Set.range Z' := fun j l hl =>
    ⟨hVall _ (Or.inr (neCl_var hl)), hnotZ' _ (Or.inr (neCl_var hl))⟩
  have hGV : ∀ q ∈ br t, ∀ l ∈ negc q.1, V l.1 ∧ l.1 ∉ Set.range Z' := by
    intro q hq l hl
    have h : Vin l.1 := hD.Gvars t ht q hq l.neg (mem_negc.mp hl)
    exact ⟨hVall _ (Or.inl h), hnotZ' _ (Or.inl h)⟩
  -- 1. the definitions of `Z'`
  obtain ⟨L1, r1, len1⟩ := run_defs (V := V) hZ' hVZ' (Γ := F ∪ New P Z t)
    (fun D hD' l hl => hnotZ' _ (hΓ0 D hD' l hl)) (wT Z br t)
    (by
      intro q hq
      rcases mem_wT.mp hq with ⟨j, -, -, rfl⟩ | ⟨G, a, hG, rfl⟩
      · exact ⟨not_taut_neCl hZ j, hneV j⟩
      · refine ⟨not_taut_union (not_taut_neCl hZ t) (hD.Gtaut t ht _ hG)
          fun l hl l' hl' e => ?_, fun l hl => ?_⟩
        · obtain ⟨c, hc⟩ := neCl_var hl
          refine hZV c ?_
          rw [hc, e]
          exact hD.Gvars t ht _ hG l'.neg (mem_negc.mp hl')
        · rcases mem_union.mp hl with hl | hl
          · exact hneV t l hl
          · exact hGV _ hG l hl)
    (by
      intro q hq q' hq' hne
      rcases mem_wT.mp hq with ⟨j, hj1, hj2, rfl⟩ | ⟨G, a, hG, rfl⟩ <;>
        rcases mem_wT.mp hq' with ⟨j', hj1', hj2', rfl⟩ | ⟨G', a', hG', rfl⟩
      · exact taut_neCl_ne Z hj2 hj2' hne
      · exact taut_mono (union_subset_union subset_rfl subset_union_left)
          (taut_neCl_ne Z hj2 ht (Nat.ne_of_gt hj1))
      · exact taut_mono (union_subset_union subset_union_left subset_rfl)
          (taut_neCl_ne Z ht hj2' (Nat.ne_of_lt hj1'))
      · obtain ⟨l, h1, h2⟩ := hD.clash t ht G a G' a' hG hG' hne
        refine taut_mono (union_subset_union subset_union_right subset_union_right)
          (taut_iff.mpr ⟨l.neg, mem_union_left _ (mem_negc.mpr ?_),
            mem_union_right _ (mem_negc.mpr ?_)⟩)
        · rwa [SpareElimination.neg_neg]
        · rwa [SpareElimination.neg_neg])
  -- 2. the new invariant, clause by clause
  have hWV : ∀ x ∈ univ.image Z, V x := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := mem_image.mp hx
    exact hVZ c
  have cZ : (univ.image Z).card ≤ K := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
  have hold : ∀ D ∈ New P Z t, D ∈ F ∪ New P Z t ∪ defs Z' (wT Z br t) :=
    fun D h => mem_union_left _ (mem_union_right _ h)
  obtain ⟨L2, Γ2, r2, s2, m2, len2⟩ := derive_each (V := V) (g + 1 + 2 ^ (K + 1))
    (New P Z' (t + 1)) (F ∪ New P Z t ∪ defs Z' (wT Z br t)) (by
      intro E hE Γ' hΓ'
      have hEnt : ¬ Taut E := new_not_taut hD hZ' hZ'V (t + 1) E hE
      have hEV : ∀ l ∈ E, V l.1 := by
        intro l hl
        rcases new_vars hD Z' (t + 1) E hE l hl with h | ⟨c, hc⟩
        · exact hVin _ h
        · rw [← hc]
          exact hVZ' c
      have hXnt : ¬ Taut (E ∪ neCl Z t) := by
        refine not_taut_union hEnt (not_taut_neCl hZ t) fun l hl l' hl' e => ?_
        obtain ⟨c, hc⟩ := neCl_var hl'
        rcases new_vars hD Z' (t + 1) E hE l hl with h | ⟨c', hc'⟩
        · exact hZV c (by rw [hc, ← e]; exact h)
        · exact hZZ' c c' (by rw [hc, hc', e])
      have hXV : ∀ l ∈ E ∪ neCl Z t, V l.1 := by
        intro l hl
        rcases mem_union.mp hl with hl | hl
        · exact hEV l hl
        · exact (hneV t l hl).1
      -- with the new pointer at `a`, the clause `E` is not false
      have hfin : ∀ b, Model (F ∪ New P Z t ∪ defs Z' (wT Z br t)) b →
          (∀ l ∈ E, l.neg ∈ b) → ∀ a, t < a → a < 2 ^ K → eqCube Z' a ⊆ b →
          (∀ R ∈ P a, (∀ l ∈ R, l.neg ∈ b) → False) → False := by
        intro b hb hEf a ha1 ha2 hab haR
        rcases mem_New.mp hE with ⟨j, hj, rfl⟩ | ⟨j, -, hj, R, hR, rfl⟩
        · have e : j = a := eqCube_inj hb.1 (by omega) ha2 (sub_of_false_negc hEf) hab
          omega
        · have hjb : eqCube Z' j ⊆ b :=
            sub_of_false_negc fun l hl => hEf l (mem_union_left _ hl)
          have e : j = a := eqCube_inj hb.1 hj ha2 hjb hab
          subst e
          exact haR R hR fun l hl => hEf l (mem_union_right _ hl)
      -- with the old pointer at `t` and a guard true, the clause `E` is not false
      have hG : ∀ b, Model (F ∪ New P Z t ∪ defs Z' (wT Z br t)) b →
          (∀ l ∈ E, l.neg ∈ b) → eqCube Z t ⊆ b → ∀ q ∈ br t, q.1 ⊆ b → False := by
        rintro b hb hEf hib ⟨G, o⟩ hq hGb
        have hm : Model (F ∪ P t ∪ units G) b :=
          model_transfer hb (X := neCl Z t) (subset_union_left.trans subset_union_left)
            (fun R hR => hold _ (mem_New.mpr (Or.inr ⟨t, le_rfl, ht, R, hR, rfl⟩)))
            (false_negc hib) (live_units hGb)
        cases o with
        | none =>
          exact false_of_rup (hD.leaf t ht G hq) hm fun l hl => absurd hl (notMem_empty l)
        | some a =>
          obtain ⟨h1, h2, h3⟩ := hD.step t ht G a hq
          refine hfin b hb hEf a h1 h2 ?_ fun R hR hRf => false_of_rup (h3 R hR) hm hRf
          refine def_prop hb (mem_wT.mpr (Or.inr ⟨G, a, hq, rfl⟩)) subset_union_right
            fun l hl => ?_
          rcases mem_union.mp hl with hl | hl
          · exact false_negc hib l hl
          · exact false_negc hGb l hl
      -- (i) the clauses `E ∨ Z ≠ t ∨ ¬G`
      obtain ⟨La, Γa, ra, sa, ma, lena⟩ := add_opt (V := V)
        ((br t).image fun q => E ∪ neCl Z t ∪ negc q.1) Γ' (by
          intro C hC
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hC
          refine ⟨fun l hl => ?_, rup_of_false fun b hb hf => ?_⟩
          · rcases mem_union.mp hl with hl | hl
            · exact hXV l hl
            · exact (hGV q hq l hl).1
          · exact hG b (hb.mono hΓ')
              (fun l hl => hf l (mem_union_left _ (mem_union_left _ hl)))
              (sub_of_false_negc fun l hl => hf l (mem_union_left _ (mem_union_right _ hl)))
              q hq (sub_of_false_negc fun l hl => hf l (mem_union_right _ hl)))
      -- (ii) the clause `E ∨ Z ≠ t`
      have hrX : RUP Γa (E ∪ neCl Z t) := by
        refine rup_of_false fun b hb hf => ?_
        have hib : eqCube Z t ⊆ b :=
          sub_of_false_negc fun l hl => hf l (mem_union_right _ hl)
        have hm : Model (F ∪ P t ∪ (br t).image fun q => negc q.1) b :=
          model_transfer (hb.mono (hΓ'.trans sa)) (X := neCl Z t)
            (subset_union_left.trans subset_union_left)
            (fun R hR => hold _ (mem_New.mpr (Or.inr ⟨t, le_rfl, ht, R, hR, rfl⟩)))
            (false_negc hib) (by
              intro C hC
              obtain ⟨q, hq, rfl⟩ := mem_image.mp hC
              refine live_of_union hb.1 hf ?_
              by_cases htaut : Taut (E ∪ neCl Z t ∪ negc q.1)
              · exact live_of_taut htaut
              · exact hb.2 _ (ma _ (mem_image_of_mem _ hq) htaut))
        exact false_of_rup (hD.exh t ht) hm fun l hl => absurd hl (notMem_empty l)
      have rX : Run (Step .RAT) V Γa [.add (E ∪ neCl Z t)] (insert (E ∪ neCl Z t) Γa) :=
        ⟨hXnt, hXV, Or.inl hrX, rfl⟩
      -- (iii) case split on the old pointer
      obtain ⟨Lc, Γc, rc, sc, mc, lenc⟩ := case_split (V := V) (univ.image Z) E
        (insert (E ∪ neCl Z t) Γa) hEnt hEV hWV (by
          intro U _
          refine rup_of_false fun b hb hf => ?_
          have hcube : cube (univ.image Z) U ⊆ b :=
            sub_of_false_negc fun l hl => hf l (mem_union_right _ hl)
          have hEf : ∀ l ∈ E, l.neg ∈ b := fun l hl => hf l (mem_union_left _ hl)
          obtain ⟨i, hi, hib⟩ := exists_eqCube (Z := Z)
            (fun c => mem_image_of_mem _ (mem_univ c)) hcube
          have hb1 : Model (F ∪ New P Z t ∪ defs Z' (wT Z br t)) b :=
            hb.mono ((hΓ'.trans sa).trans (subset_insert _ _))
          rcases lt_trichotomy i t with hlt | heq | hgt
          · exact hb1.not_all_false (hold _ (mem_New.mpr (Or.inl ⟨i, hlt, rfl⟩)))
              (false_negc hib)
          · rw [heq] at hib
            refine hb.not_all_false (mem_insert_self _ _) fun l hl => ?_
            rcases mem_union.mp hl with hl | hl
            · exact hEf l hl
            · exact false_negc hib l hl
          · refine hfin b hb1 hEf i hgt hi ?_ fun R hR hRf => ?_
            · exact def_prop hb1 (mem_wT.mpr (Or.inl ⟨i, hgt, hi, rfl⟩))
                subset_union_right (false_negc hib)
            · refine hb1.not_all_false (hold _ (mem_New.mpr
                (Or.inr ⟨i, hgt.le, hi, R, hR, rfl⟩))) fun l hl => ?_
              rcases mem_union.mp hl with hl | hl
              · exact false_negc hib l hl
              · exact hRf l hl)
      refine ⟨La ++ ([.add (E ∪ neCl Z t)] ++ Lc), Γc, run_append ra (run_append rX rc),
        sa.trans ((subset_insert _ _).trans sc), mc, ?_⟩
      have cb : ((br t).image fun q => E ∪ neCl Z t ∪ negc q.1).card ≤ g :=
        card_image_le.trans (hD.brcard t ht)
      have cp := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.add_le_add_right cZ 1)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
  -- 3. delete the rest
  obtain ⟨L3, r3, len3⟩ := run_trim (T := F ∪ New P Z' (t + 1)) (run_append r1 r2)
    (union_subset ((subset_union_left.trans subset_union_left).trans s2) m2)
  refine ⟨L3, r3, ?_⟩
  have c0 := card_union_le F (New P Z t)
  have c1 := card_New_le hD Z ht.le
  have c2 := card_New_le hD Z' (t := t + 1) ht
  have c3 : (wT Z br t).card * K ≤ (2 ^ K + g) * K :=
    Nat.mul_le_mul_right _ (card_wT_le Z (hD.brcard t ht))
  have c5 : (New P Z' (t + 1)).card * (g + 1 + 2 ^ (K + 1))
      ≤ (2 ^ K + 2 ^ K * p) * (g + 1 + 2 ^ (K + 1)) := Nat.mul_le_mul_right _ c2
  rw [List.length_append] at len3
  unfold stepCost
  omega

/-- **End.** At time `2 ^ K` every pointer value is excluded. -/
theorem end_run (Z : Fin K → Fin n) (hVZ : ∀ c, V (Z c)) :
    ∃ L Γ', Run (Step .RAT) V (F ∪ New P Z (2 ^ K)) L Γ' ∧ (∅ : Clause n) ∈ Γ' ∧
      L.length ≤ 2 ^ (K + 1) := by
  obtain ⟨L, Γ', r, -, m, len⟩ := case_split (V := V) (univ.image Z) ∅ (F ∪ New P Z (2 ^ K))
    not_taut_empty (fun l hl => absurd hl (notMem_empty l))
    (by
      intro x hx
      obtain ⟨c, -, rfl⟩ := mem_image.mp hx
      exact hVZ c)
    (by
      intro U _
      refine rup_of_false fun b hb hf => ?_
      have hcube : cube (univ.image Z) U ⊆ b :=
        sub_of_false_negc fun l hl => hf l (mem_union_right _ hl)
      obtain ⟨i, hi, hib⟩ := exists_eqCube (Z := Z)
        (fun c => mem_image_of_mem _ (mem_univ c)) hcube
      exact hb.not_all_false (mem_union_right _ (mem_New.mpr (Or.inl ⟨i, hi, rfl⟩)))
        (false_negc hib))
  refine ⟨L, Γ', r, m, ?_⟩
  have c : (univ.image Z).card ≤ K := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.add_le_add_right c 1)
  omega

end DAG

/-! ### The walk -/

/-- The bound of `walk`. -/
def walkBound (K g p f : ℕ) : ℕ := initCost K p f + 2 ^ K * stepCost K g p f + 2 ^ (K + 1)

/-- The invariant is reached at every time, in one of the two banks. -/
theorem walk_reach {F : CNF n} {Vin : Fin n → Prop} {g p : ℕ} {P : ℕ → CNF n}
    {br : ℕ → Finset (Finset (Lit n) × Option ℕ)}
    (hF : VarsIn Vin F) (hD : IsDAG F Vin K g p P br) {Z Z' : Fin K → Fin n}
    (hZ : Function.Injective Z) (hZV : ∀ c, ¬ Vin (Z c)) (hZ' : Function.Injective Z')
    (hZ'V : ∀ c, ¬ Vin (Z' c)) (hZZ' : ∀ c c', Z c ≠ Z' c') :
    ∀ t ≤ 2 ^ K, ∃ L,
      (Run (Step .RAT) (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') F L
          (F ∪ New P Z t) ∨
        Run (Step .RAT) (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') F L
          (F ∪ New P Z' t)) ∧
      L.length ≤ initCost K p F.card + t * stepCost K g p F.card := by
  have hVin : ∀ x, Vin x → (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') x :=
    fun x h => Or.inl h
  have hVZ : ∀ c, (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') (Z c) :=
    fun c => Or.inr (Or.inl ⟨c, rfl⟩)
  have hVZ' : ∀ c, (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') (Z' c) :=
    fun c => Or.inr (Or.inr ⟨c, rfl⟩)
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨L, r, len⟩ := init_run hF hD hZ hZV hVin hVZ
    exact ⟨L, Or.inl r, by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨L, r, len⟩ := ih (by omega)
    rcases r with r | r
    · obtain ⟨L', r', len'⟩ := step_run hF hD hZ hZV hZ' hZ'V hZZ' hVin hVZ hVZ'
        (t := t) (by omega)
      refine ⟨L ++ L', Or.inr (run_append r r'), ?_⟩
      rw [List.length_append, Nat.succ_mul]
      omega
    · obtain ⟨L', r', len'⟩ := step_run hF hD hZ' hZ'V hZ hZV (fun c c' => (hZZ' c' c).symm)
        hVin hVZ' hVZ (t := t) (by omega)
      refine ⟨L ++ L', Or.inl (run_append r r'), ?_⟩
      rw [List.length_append, Nat.succ_mul]
      omega
/-- **The pointer walk.** `F` on the names `Vin` with a decision DAG on `2 ^ K` nodes, at most
`g` branches and at most `p` pieces per node; two disjoint banks `Z`, `Z'` of `K` fresh names.
Then `F` has a DRAT run to the empty clause on the names `Vin`, `Z`, `Z'` whose length is
polynomial in `2 ^ K`, `g`, `p`, `K` and `|F|`. -/
theorem walk {F : CNF n} {Vin : Fin n → Prop} {g p : ℕ} {P : ℕ → CNF n}
    {br : ℕ → Finset (Finset (Lit n) × Option ℕ)}
    (hF : VarsIn Vin F) (hD : IsDAG F Vin K g p P br) {Z Z' : Fin K → Fin n}
    (hZ : Function.Injective Z) (hZV : ∀ c, ¬ Vin (Z c)) (hZ' : Function.Injective Z')
    (hZ'V : ∀ c, ¬ Vin (Z' c)) (hZZ' : ∀ c c', Z c ≠ Z' c') :
    ∃ E Γ', Run (Step .RAT) (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') F E Γ' ∧
      (∅ : Clause n) ∈ Γ' ∧
      E.length ≤ (2 * (K + (2 ^ K + 2 ^ K * p)) + F.card)
        + 2 ^ K * (2 * ((2 ^ K + g) * K + (2 ^ K + 2 ^ K * p) * (g + 1 + 2 ^ (K + 1)))
            + (F.card + (2 ^ K + 2 ^ K * p)))
        + 2 ^ (K + 1) := by
  obtain ⟨L, r, len⟩ := walk_reach hF hD hZ hZV hZ' hZ'V hZZ' (2 ^ K) le_rfl
  have key : ∀ Z₀ : Fin K → Fin n,
      (∀ c, (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') (Z₀ c)) →
      Run (Step .RAT) (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') F L
        (F ∪ New P Z₀ (2 ^ K)) →
      ∃ E Γ', Run (Step .RAT) (fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') F E Γ' ∧
        (∅ : Clause n) ∈ Γ' ∧ E.length ≤ walkBound K g p F.card := by
    intro Z₀ hV₀ r₀
    obtain ⟨L', Γ', r', m, len'⟩ := end_run (F := F) (P := P)
      (V := fun x => Vin x ∨ x ∈ Set.range Z ∨ x ∈ Set.range Z') Z₀ hV₀
    refine ⟨L ++ L', Γ', run_append r₀ r', m, ?_⟩
    rw [List.length_append]
    unfold walkBound
    omega
  rcases r with r | r
  · exact key Z (fun c => Or.inr (Or.inl ⟨c, rfl⟩)) r
  · exact key Z' (fun c => Or.inr (Or.inr ⟨c, rfl⟩)) r

end Redundancy.PointerWalk

