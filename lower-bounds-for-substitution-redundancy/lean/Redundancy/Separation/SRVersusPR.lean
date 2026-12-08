import Redundancy.Xor.PRMiddleWidth

/-!
# SR⁻ against PR⁻: flips and walk systems

Flip witnesses on sets of variables mapped onto themselves, the walk systems, and the PR⁻ lower
bound without the trivial-kernel hypothesis. Serves Proposition 10.
-/

namespace Redundancy

namespace SRversusPR

open Finset NearAutomorphism XorRigidity XorExpansion

/-! ### Kernel flips after earlier lines -/

section Flip

variable {n : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A setting on a variable outside `S` pulls back to itself under the flip of `S`. -/
theorem mem_pull_flip_of_not_mem {S : Finset (Fin n)} {s : Finset (Fin n × Bool)} {x : Fin n}
    {b : Bool} (h : (x, b) ∈ s) (hx : x ∉ S) : (x, b) ∈ (NearAutomorphism.flip S).pull s := by
  have := LitSubst.mem_pull (σ := NearAutomorphism.flip S) h (y := x) (f := false)
    (by simp [NearAutomorphism.flip, hx])
  simpa using this

/-- **The kernel-flip SR check after earlier lines.** Let `S` meet every constraint of `T`
evenly and contain `x`. If every line of `F` outside the system fixes only variables outside `S`,
then the flip of `S` is an SR witness for either unit blanket at `x` with respect to `F`. -/
theorem kernel_flip_srCheck_of (T : ParityBoard n ι) (S : Finset (Fin n))
    (hS : ∀ u, Even (vars T u ∩ S).card) {x : Fin n} (hx : x ∈ S) (b : Bool)
    {F : Finset (Pattern n)} (hF : board T ⊆ F)
    (hfix : ∀ P ∈ F, P ∉ board T → ∀ ib ∈ P.fixed, ib.1 ∉ S) :
    SRCheck F (unit x b) (NearAutomorphism.flip S) := by
  intro P hP
  by_cases hPT : P ∈ insert (unit x b) (board T)
  · exact (kernel_flip_srCheck T S hS hx b P hPT).imp id fun h => h.mono hF
  · have hPF : P ∈ F := by
      rcases Finset.mem_insert.mp hP with rfl | h
      · exact absurd (Finset.mem_insert_self _ _) hPT
      · exact h
    have hPb : P ∉ board T := fun h => hPT (Finset.mem_insert_of_mem h)
    right
    refine .conflict hPF fun ib hib => Finset.mem_union_right _ ?_
    obtain ⟨i, c⟩ := ib
    exact mem_pull_flip_of_not_mem hib (hfix P hPF hPb _ hib)

end Flip

/-! ### Walk systems -/

section Walk

variable {ℓ d : ℕ}

/-- **A walk system's data**: a cycle of `ℓ + 2` constraints, the label read by each, and the
forbidden parities. -/
structure Walk (ℓ d : ℕ) where
  /-- The label variable read by constraint `t`. -/
  lab : Fin (ℓ + 2) → Fin d
  /-- The forbidden parity of constraint `t`. -/
  charge : Fin (ℓ + 2) → Bool

namespace Walk

variable (W : Walk ℓ d)

/-- The cycle variable `v_t`. -/
def cyc (_W : Walk ℓ d) (t : Fin (ℓ + 2)) : Fin (ℓ + 2 + d) := Fin.castAdd d t

/-- The label variable `s`. -/
def lbl (_W : Walk ℓ d) (s : Fin d) : Fin (ℓ + 2 + d) := Fin.natAdd (ℓ + 2) s

theorem cyc_inj {t t' : Fin (ℓ + 2)} : W.cyc t = W.cyc t' ↔ t = t' := by
  simp [cyc, Fin.ext_iff]

theorem lbl_inj {s s' : Fin d} : W.lbl s = W.lbl s' ↔ s = s' := by
  simp [lbl, Fin.ext_iff]

theorem cyc_ne_lbl (t : Fin (ℓ + 2)) (s : Fin d) : W.cyc t ≠ W.lbl s := by
  simp only [cyc, lbl, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

theorem fin_ne_add_one (t : Fin (ℓ + 2)) : t ≠ t + 1 := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_add_one] at h'
  split_ifs at h' with hl
  · subst hl
    simp at h'
  · omega

/-- **The walk system**: constraint `t` reads `v_t`, `v_{t+1}` and `s_{lab t}`. -/
def toBoard : ParityBoard (ℓ + 2 + d) (Fin (ℓ + 2)) where
  i t := W.cyc t
  j t := W.cyc (t + 1)
  k t := W.lbl (W.lab t)
  hij t h := fin_ne_add_one t (W.cyc_inj.mp h)
  hik _ := W.cyc_ne_lbl _ _
  hjk _ := W.cyc_ne_lbl _ _
  charge := W.charge

/-- Every label occurs an even number of times. -/
def EvenLabels : Prop := ∀ s : Fin d, Even (univ.filter fun t => W.lab t = s).card

/-- An odd number of constraints forbid the even parity (so the sum of all constraints reads
`0 = 1` when the labels are even). -/
def OddCharge : Prop := Odd (univ.filter fun t => W.charge t = false).card

end Walk

/-- **Prefix parities.** `bpre f k = f 0 ⊕ ⋯ ⊕ f (k - 1)`. -/
def bpre (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => bpre f k ^^ f k

theorem bpre_succ (f : ℕ → Bool) (k : ℕ) : bpre f (k + 1) = (bpre f k ^^ f k) := rfl

theorem decide_odd_succ (c : ℕ) : decide (Odd (c + 1)) = !decide (Odd c) := by
  by_cases h : Odd c <;> simp [h, Nat.odd_add_one]

theorem bpre_eq (f : ℕ → Bool) (k : ℕ) :
    bpre f k = decide (Odd ((range k).filter fun i => f i = true).card) := by
  induction k with
  | zero => simp [bpre]
  | succ k ih =>
    rw [bpre_succ, ih, Finset.range_add_one, Finset.filter_insert]
    cases hk : f k
    · simp
    · rw [if_pos rfl, Finset.card_insert_of_notMem (by simp), decide_odd_succ]
      simp

theorem card_range_filter (N : ℕ) (f : ℕ → Bool) :
    ((range N).filter fun i => f i = true).card = (univ.filter fun t : Fin N => f t = true).card :=
        by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_map, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hi, hf⟩
    exact ⟨⟨i, hi⟩, hf, rfl⟩
  · rintro ⟨t, hf, rfl⟩
    exact ⟨t.isLt, hf⟩

namespace Walk

variable (W : Walk ℓ d)

/-- Constraint `i` reads label `s` (as a function on `ℕ`). -/
def lf (s : Fin d) (i : ℕ) : Bool := if h : i < ℓ + 2 then decide (W.lab ⟨i, h⟩ = s) else false

/-- Constraint `i` forbids the even parity (as a function on `ℕ`). -/
def cf (i : ℕ) : Bool := if h : i < ℓ + 2 then !W.charge ⟨i, h⟩ else false

theorem lf_val (s : Fin d) (t : Fin (ℓ + 2)) : W.lf s t = decide (W.lab t = s) := by
  simp [lf, t.isLt]

theorem cf_val (t : Fin (ℓ + 2)) : W.cf t = !W.charge t := by
  simp [cf, t.isLt]

theorem bpre_lf_total (hev : W.EvenLabels) (s : Fin d) : bpre (W.lf s) (ℓ + 2) = false := by
  rw [bpre_eq, card_range_filter]
  have : (univ.filter fun t : Fin (ℓ + 2) => W.lf s t = true) =
      univ.filter fun t => W.lab t = s := by
    apply Finset.filter_congr
    intro t _
    rw [lf_val]
    simp
  rw [this]
  simpa using Nat.not_odd_iff_even.mpr (hev s)

theorem bpre_cf_total (hodd : W.OddCharge) : bpre W.cf (ℓ + 2) = true := by
  rw [bpre_eq, card_range_filter]
  have : (univ.filter fun t : Fin (ℓ + 2) => W.cf t = true) =
      univ.filter fun t => W.charge t = false := by
    apply Finset.filter_congr
    intro t _
    rw [cf_val]
    simp
  rw [this]
  simpa [OddCharge] using hodd

/-- **The kernel element of a label**: `K_s = {s} ∪ {v_j : s occurs an odd number of times among
the constraints before `j`}`. -/
def ker (s : Fin d) : Finset (Fin (ℓ + 2 + d)) :=
  insert (W.lbl s) ((univ.filter fun j : Fin (ℓ + 2) => bpre (W.lf s) j = true).image W.cyc)

theorem mem_ker_cyc (s : Fin d) (j : Fin (ℓ + 2)) :
    W.cyc j ∈ W.ker s ↔ bpre (W.lf s) j = true := by
  simp only [ker, mem_insert, mem_image, mem_filter, mem_univ, true_and, cyc_inj]
  constructor
  · rintro (h | ⟨j', hj', rfl⟩)
    · exact absurd h (W.cyc_ne_lbl j s)
    · exact hj'
  · intro h
    exact Or.inr ⟨j, h, rfl⟩

theorem mem_ker_lbl (s s' : Fin d) : W.lbl s' ∈ W.ker s ↔ s' = s := by
  simp only [ker, mem_insert, lbl_inj, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | ⟨j, -, hj⟩)
    · exact h
    · exact absurd hj (W.cyc_ne_lbl j s')
  · intro h
    exact Or.inl h

/-- **`K_s` is a kernel element**: every constraint reads an even number of its variables. -/
theorem ker_even (hev : W.EvenLabels) (s : Fin d) (t : Fin (ℓ + 2)) :
    Even (vars W.toBoard t ∩ W.ker s).card := by
  rw [← Nat.not_odd_iff_even, odd_iff_xor]
  change ¬ ((decide (W.cyc t ∈ W.ker s) ^^ decide (W.cyc (t + 1) ∈ W.ker s)) ^^
    decide (W.lbl (W.lab t) ∈ W.ker s)) = true
  simp only [mem_ker_cyc, mem_ker_lbl, Bool.decide_eq_true]
  rw [← W.lf_val s t]
  by_cases hl : t = Fin.last (ℓ + 1)
  · subst hl
    have h0 : ((Fin.last (ℓ + 1) + 1 : Fin (ℓ + 2)) : ℕ) = 0 := by
      rw [Fin.val_add_one]
      simp
    have htot := W.bpre_lf_total hev s
    rw [show ℓ + 2 = (Fin.last (ℓ + 1) : ℕ) + 1 by simp, bpre_succ] at htot
    rw [h0]
    revert htot
    cases bpre (W.lf s) (Fin.last (ℓ + 1)) <;> cases W.lf s (Fin.last (ℓ + 1)) <;> simp [bpre]
  · have h1 : ((t + 1 : Fin (ℓ + 2)) : ℕ) = t + 1 := by
      rw [Fin.val_add_one]
      simp [hl]
    rw [h1, bpre_succ]
    cases bpre (W.lf s) t <;> cases W.lf s t <;> simp

/-! ### The SR⁻ refutation of a walk system -/

/-- **The flip lines**: the unit blankets "label `s` is on" for the labels `s < k`, newest first. -/
def units : ℕ → List (Pattern (ℓ + 2 + d))
  | 0 => []
  | k + 1 => if h : k < d then unit (W.lbl ⟨k, h⟩) true :: units k else units k

theorem mem_units {k : ℕ} {P : Pattern (ℓ + 2 + d)} (h : P ∈ W.units k) :
    ∃ s : Fin d, (s : ℕ) < k ∧ P = unit (W.lbl s) true := by
  induction k with
  | zero => simp [units] at h
  | succ k ih =>
    unfold units at h
    split_ifs at h with hk
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨⟨k, hk⟩, by simp, rfl⟩
      · obtain ⟨s, hs, rfl⟩ := ih h
        exact ⟨s, by omega, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := ih h
      exact ⟨s, by omega, rfl⟩

theorem unit_mem_units {k : ℕ} (s : Fin d) (hs : (s : ℕ) < k) :
    unit (W.lbl s) true ∈ W.units k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold units
    split_ifs with hk
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
      · exact List.mem_cons_of_mem _ (ih h)
      · have : s = ⟨k, hk⟩ := Fin.ext h
        subst this
        exact List.mem_cons_self
    · exact ih (by have := s.isLt; omega)

theorem length_units {k : ℕ} (hk : k ≤ d) : (W.units k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold units
    rw [dif_pos (by omega), List.length_cons, ih (by omega)]

/-- The witnesses of the refutation: a flip or the identity. -/
def FlipOrId {N : ℕ} (_A : Pattern N) (σ : LitSubst N) : Prop :=
  (∃ K, σ = NearAutomorphism.flip K) ∨ σ = LitSubst.id N

theorem units_checked (hev : W.EvenLabels) {k : ℕ} (hk : k ≤ d) :
    LineCheckedBy FlipOrId (board W.toBoard) (W.units k) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    unfold units
    rw [dif_pos (by omega)]
    refine .subst (NearAutomorphism.flip (W.ker ⟨k, by omega⟩)) (Or.inl ⟨_, rfl⟩) (ih (by omega)) ?_
    refine kernel_flip_srCheck_of W.toBoard _ (W.ker_even hev _) (Finset.mem_insert_self _ _) true
      Finset.subset_union_left ?_
    intro P hP hPb ib hib
    have hPL : P ∈ W.units k := by
      rcases Finset.mem_union.mp hP with h | h
      · exact absurd h hPb
      · exact List.mem_toFinset.mp h
    obtain ⟨s, hs, rfl⟩ := W.mem_units hPL
    have : ib = (W.lbl s, true) := by simpa [unit] using hib
    subst this
    rw [mem_ker_lbl]
    intro h
    rw [h] at hs
    simp at hs

/-- The face fixing two distinct variables. -/
def pair {N : ℕ} (x y : Fin N) (a b : Bool) (h : x ≠ y) : Pattern N where
  fixed := {(x, a), (y, b)}
  consistent := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
    rcases hi with ⟨(⟨rfl, h1⟩ | ⟨rfl, h1⟩), (⟨h2, h3⟩ | ⟨h2, h3⟩)⟩ <;> simp_all

/-- **The chain lines**: the face "`v_0 = a` and `v_{j+1}` has the wrong value", where the
right value is `a` plus the parity of the allowed sums of the first `j + 1` constraints. -/
def A (j : Fin (ℓ + 1)) (a : Bool) : Pattern (ℓ + 2 + d) :=
  pair (W.cyc 0) (W.cyc j.succ) a (!(a ^^ bpre W.cf (j + 1)))
    (fun h => Fin.succ_ne_zero j ((W.cyc_inj.mp h).symm))

/-- The chain lines for the positions `1, …, k`, newest first, on top of all flip lines. -/
def chain : ℕ → List (Pattern (ℓ + 2 + d))
  | 0 => W.units d
  | k + 1 => if h : k < ℓ + 1 then W.A ⟨k, h⟩ true :: W.A ⟨k, h⟩ false :: chain k else chain k

theorem units_sub_chain (k : ℕ) {P : Pattern (ℓ + 2 + d)} (h : P ∈ W.units d) : P ∈ W.chain k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold chain
    split_ifs
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)
    · exact ih

theorem A_mem_chain {k : ℕ} (j : Fin (ℓ + 1)) (hj : (j : ℕ) < k) (a : Bool) :
    W.A j a ∈ W.chain k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold chain
    split_ifs with hk
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))
      · have : j = ⟨k, hk⟩ := Fin.ext h
        rw [this]
        cases a
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    · exact ih (by have := j.isLt; omega)

theorem length_chain {k : ℕ} (hk' : k ≤ ℓ + 1) :
    (W.chain k).length = d + 2 * k := by
  induction k with
  | zero => simp [chain, W.length_units le_rfl]
  | succ k ih =>
    unfold chain
    rw [dif_pos (by omega), List.length_cons, List.length_cons, ih (by omega)]
    ring

/-- **One propagation step along the cycle.** With label `s_{lab t}` off (its unit blanket in
`F`), the face `s` holding `v_{t+1} = w`, and `c ⊕ w` forbidden by constraint `t`, unit
propagation forces `v_t = !c`; so a face refuted after adding `v_t = !c` is refuted. -/
theorem rup_step {F : Finset (Pattern (ℓ + 2 + d))} (hF : board W.toBoard ⊆ F) (t : Fin (ℓ + 2))
    (hU : unit (W.lbl (W.lab t)) true ∈ F) {s : Finset (Fin (ℓ + 2 + d) × Bool)} {c w : Bool}
    (hw : (W.cyc (t + 1), w) ∈ s) (hcw : (c ^^ w) = W.charge t)
    (hrest : UnitRefutable F (insert (W.cyc t, !c) (insert (W.lbl (W.lab t), false) s))) :
    UnitRefutable F s := by
  refine .unit (W.lbl (W.lab t)) true (B := unit (W.lbl (W.lab t)) true) hU (by simp [unit]) ?_
  let B : Blocker (ℓ + 2 + d) := ⟨W.cyc t, W.cyc (t + 1), W.lbl (W.lab t), W.toBoard.hij t,
    W.toBoard.hik t, W.toBoard.hjk t, c, w, false⟩
  have hB : B.toPattern ∈ F := by
    refine hF (mem_board.mpr ⟨t, B, mem_group.mpr ⟨rfl, rfl, rfl, ?_⟩, rfl⟩)
    change ((c ^^ w) ^^ false) = W.charge t
    simp [hcw]
  refine .unit (W.cyc t) c hB ?_ hrest
  intro ib hib
  simp only [B, Blocker.toPattern, Finset.mem_insert, Finset.mem_singleton] at hib
  rcases hib with rfl | rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem cyc_succ_eq (k : ℕ) (hk : k < ℓ + 1) :
    W.cyc ((⟨k, by omega⟩ : Fin (ℓ + 2)) + 1) = W.cyc (⟨k, hk⟩ : Fin (ℓ + 1)).succ := by
  rw [cyc_inj, Fin.ext_iff, Fin.val_add_one]
  have : (⟨k, by omega⟩ : Fin (ℓ + 2)) ≠ Fin.last (ℓ + 1) := by
    simp [Fin.ext_iff]
    omega
  simp [this]

theorem charge_step (a : Bool) (k : ℕ) (hk : k < ℓ + 2) :
    ((a ^^ bpre W.cf k) ^^ !(a ^^ bpre W.cf (k + 1))) = W.charge ⟨k, hk⟩ := by
  rw [bpre_succ, show W.cf k = W.cf (⟨k, hk⟩ : Fin (ℓ + 2)) from rfl, cf_val]
  cases a <;> cases bpre W.cf k <;> cases W.charge ⟨k, hk⟩ <;> rfl

theorem chain_checked (hev : W.EvenLabels) {k : ℕ} (hk : k ≤ ℓ + 1) :
    LineCheckedBy FlipOrId (board W.toBoard) (W.chain k) := by
  induction k with
  | zero => exact W.units_checked hev le_rfl
  | succ k ih =>
    have ih := ih (by omega)
    unfold chain
    rw [dif_pos (by omega)]
    have hstep : ∀ (a : Bool) (F : Finset (Pattern (ℓ + 2 + d))),
        board W.toBoard ∪ (W.chain k).toFinset ⊆ F →
        UnitRefutable F (W.A ⟨k, by omega⟩ a).fixed := by
      intro a F hF
      have hbF : board W.toBoard ⊆ F := Finset.subset_union_left.trans hF
      have hmem : ∀ P ∈ W.chain k, P ∈ F := fun P hP =>
        hF (Finset.mem_union_right _ (List.mem_toFinset.mpr hP))
      set t : Fin (ℓ + 2) := ⟨k, by omega⟩ with ht
      have hU : unit (W.lbl (W.lab t)) true ∈ F :=
        hmem _ (W.units_sub_chain k (W.unit_mem_units _ (W.lab t).isLt))
      refine W.rup_step hbF t hU (c := a ^^ bpre W.cf k) (w := !(a ^^ bpre W.cf (k + 1)))
        ?_ (W.charge_step a k (by omega)) ?_
      · simp only [A, pair, Finset.mem_insert, Finset.mem_singleton]
        right
        rw [W.cyc_succ_eq k (by omega)]
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · -- position 1: `v_0 = a` is already in the face
          have h0 : (W.cyc t, a) ∈ insert (W.cyc t, !(a ^^ bpre W.cf 0))
              (insert (W.lbl (W.lab t), false) (W.A ⟨0, by omega⟩ a).fixed) := by
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            simp only [A, pair, Finset.mem_insert, Finset.mem_singleton]
            left
            rfl
          have h1 : (W.cyc t, !a) ∈ insert (W.cyc t, !(a ^^ bpre W.cf 0))
              (insert (W.lbl (W.lab t), false) (W.A ⟨0, by omega⟩ a).fixed) := by
            rw [show bpre W.cf 0 = false from rfl, Bool.xor_false]
            exact Finset.mem_insert_self _ _
          cases a
          · exact .clash _ h1 h0
          · exact .clash _ h0 h1
        · -- earlier position: the line `A (k - 1) a`
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          refine .conflict (hmem _ (W.A_mem_chain ⟨k', by omega⟩ (by simp) a)) ?_
          intro ib hib
          simp only [A, pair, Finset.mem_insert, Finset.mem_singleton] at hib
          rcases hib with rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
              simp [A, pair]))
          · have : W.cyc (⟨k', by omega⟩ : Fin (ℓ + 1)).succ = W.cyc t := by
              rw [cyc_inj, Fin.ext_iff]
              simp [ht]
            rw [this]
            exact Finset.mem_insert_self _ _
    refine .subst (LitSubst.id _) (Or.inr rfl) ?_ (srCheck_of_unitRefutable
      (hstep true _ ?_) _)
    · refine .subst (LitSubst.id _) (Or.inr rfl) ih (srCheck_of_unitRefutable
        (hstep false _ le_rfl) _)
    · intro P hP
      rcases Finset.mem_union.mp hP with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))

/-- **The whole SR⁻ refutation**: the chain, the two units at `v_0`, and the empty face. -/
def proof : List (Pattern (ℓ + 2 + d)) :=
  Pattern.empty _ :: unit (W.cyc 0) true :: unit (W.cyc 0) false :: W.chain (ℓ + 1)

theorem proof_checked (hev : W.EvenLabels) (hodd : W.OddCharge) :
    LineCheckedBy FlipOrId (board W.toBoard) W.proof := by
  have hc := W.chain_checked hev (le_refl (ℓ + 1))
  have hlast : ∀ (a : Bool) (F : Finset (Pattern (ℓ + 2 + d))),
      board W.toBoard ∪ (W.chain (ℓ + 1)).toFinset ⊆ F →
      UnitRefutable F (unit (W.cyc 0) a).fixed := by
    intro a F hF
    have hbF : board W.toBoard ⊆ F := Finset.subset_union_left.trans hF
    have hmem : ∀ P ∈ W.chain (ℓ + 1), P ∈ F := fun P hP =>
      hF (Finset.mem_union_right _ (List.mem_toFinset.mpr hP))
    set t : Fin (ℓ + 2) := Fin.last (ℓ + 1) with ht
    have hU : unit (W.lbl (W.lab t)) true ∈ F :=
      hmem _ (W.units_sub_chain _ (W.unit_mem_units _ (W.lab t).isLt))
    have htot := W.bpre_cf_total hodd
    rw [bpre_succ, show W.cf (ℓ + 1) = W.cf (t : ℕ) by simp [ht], cf_val] at htot
    refine W.rup_step hbF t hU (c := a ^^ bpre W.cf (ℓ + 1)) (w := a) ?_ ?_ ?_
    · have : t + 1 = 0 := by
        rw [Fin.ext_iff, Fin.val_add_one]
        simp [ht]
      rw [this]
      simp [unit]
    · revert htot
      cases a <;> cases bpre W.cf (ℓ + 1) <;> cases W.charge t <;> simp
    · refine .conflict (hmem _ (W.A_mem_chain ⟨ℓ, by omega⟩ (by simp) a)) ?_
      intro ib hib
      simp only [A, pair, Finset.mem_insert, Finset.mem_singleton] at hib
      rcases hib with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [unit]))
      · have : W.cyc (⟨ℓ, by omega⟩ : Fin (ℓ + 1)).succ = W.cyc t := by
          rw [cyc_inj, Fin.ext_iff]
          simp [ht]
        rw [this]
        exact Finset.mem_insert_self _ _
  have hsub : ∀ (Q : Pattern (ℓ + 2 + d)) (L : List (Pattern (ℓ + 2 + d))),
      board W.toBoard ∪ L.toFinset ⊆ board W.toBoard ∪ (Q :: L).toFinset := by
    intro Q L P hP
    rcases Finset.mem_union.mp hP with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
  have h1 : LineCheckedBy FlipOrId (board W.toBoard) (unit (W.cyc 0) false :: W.chain (ℓ + 1)) :=
    .subst (LitSubst.id _) (Or.inr rfl) hc (srCheck_of_unitRefutable (hlast false _ le_rfl) _)
  have h2 : LineCheckedBy FlipOrId (board W.toBoard)
      (unit (W.cyc 0) true :: unit (W.cyc 0) false :: W.chain (ℓ + 1)) :=
    .subst (LitSubst.id _) (Or.inr rfl) h1 (srCheck_of_unitRefutable
      (hlast true _ (hsub _ _)) _)
  refine .subst (LitSubst.id _) (Or.inr rfl) h2 (srCheck_of_unitRefutable ?_ _)
  have hT : unit (W.cyc 0) true ∈ board W.toBoard ∪
      (unit (W.cyc 0) true :: unit (W.cyc 0) false :: W.chain (ℓ + 1)).toFinset :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
  have hF : unit (W.cyc 0) false ∈ board W.toBoard ∪
      (unit (W.cyc 0) true :: unit (W.cyc 0) false :: W.chain (ℓ + 1)).toFinset :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ List.mem_cons_self))
  refine .unit (W.cyc 0) true hT (by simp [unit]) (.conflict hF (by simp [unit]))

theorem length_proof : W.proof.length = d + 2 * (ℓ + 1) + 3 := by
  simp only [proof, List.length_cons, W.length_chain le_rfl]

/-- **Headline (upper half).** A walk system whose labels all occur an even number of times and
with an odd number of `false` charges has an SR⁻ refutation of `d + 2 (ℓ + 1) + 3` lines (at most
twice the number `ℓ + 2 + d` of variables), every witness a flip or the identity. The `d` flip
lines use the kernel elements `K_s` (`Walk.ker_even`). -/
theorem srMinus_refutation (hev : W.EvenLabels) (hodd : W.OddCharge) :
    ∃ L : List (Pattern (ℓ + 2 + d)), LineCheckedBy FlipOrId (board W.toBoard) L ∧
      RedundancyRefutes (board W.toBoard) L ∧ L.length = d + 2 * (ℓ + 1) + 3 :=
  ⟨W.proof, W.proof_checked hev hodd,
    Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self), W.length_proof⟩

/-- The same refutation in the full SR⁻ class (`fun _ _ => True`) . -/
theorem srMinus_refutation_full (hev : W.EvenLabels) (hodd : W.OddCharge) :
    ∃ L : List (Pattern (ℓ + 2 + d)), LineCheckedBy (fun _ _ => True) (board W.toBoard) L ∧
      RedundancyRefutes (board W.toBoard) L ∧ L.length ≤ 2 * (ℓ + 2 + d) := by
  obtain ⟨L, hL, href, hlen⟩ := W.srMinus_refutation hev hodd
  have hd := (W.lab 0).isLt
  exact ⟨L, hL.mono_witness (fun _ _ _ => trivial), href, by omega⟩

end Walk

end Walk

/-! ### The PR⁻ lower bound needs neither trivial kernel nor rigidity -/

/-! ### Walk systems never have the PR⁻ facts -/

section NoFacts

open RandomXor

namespace Walk

variable {ℓ d : ℕ} (W : Walk ℓ d)

/-- The occurrences of the label `s`. -/
def occ (s : Fin d) : Finset (Fin (ℓ + 2)) := univ.filter fun t => W.lab t = s

theorem readers_lbl (s : Fin d) :
    (univ.filter fun t => W.lbl s ∈ vars W.toBoard t) = W.occ s := by
  ext t
  simp only [occ, mem_filter, mem_univ, true_and, vars, mem_insert, mem_singleton]
  change (W.lbl s = W.cyc t ∨ W.lbl s = W.cyc (t + 1) ∨ W.lbl s = W.lbl (W.lab t)) ↔ _
  rw [lbl_inj]
  constructor
  · rintro (h | h | h)
    · exact absurd h.symm (W.cyc_ne_lbl _ _)
    · exact absurd h.symm (W.cyc_ne_lbl _ _)
    · exact h.symm
  · intro h
    exact Or.inr (Or.inr h.symm)

theorem cyc_or_lbl (x : Fin (ℓ + 2 + d)) : (∃ t, x = W.cyc t) ∨ ∃ s, x = W.lbl s := by
  refine Fin.addCases (fun t => ?_) (fun s => ?_) x
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr ⟨s, rfl⟩

end Walk

end NoFacts

end SRversusPR

end Redundancy
