import Redundancy.Deletion.XorEasyWithDeletion
import Redundancy.Spare.SpareSimulation

/-!
# The in-place refutation of the lifted ordering principle

Local exhaustion, the names of the construction and the invariant of each bank of spare variables.
Serves
the supporting statement `PoolLowerBound` on the pool of in-place extended resolution (not in
the paper).
-/

/-! ## A walk with its state in the spare variables

* `rsv_of_local`: a face `A` is written by at most `2 ^ (|W| + 1) − 1` sieve steps when every
  corner of `A` lies under a present face that reads only names of `A` and of `W`. Every
  derivation of this file is an instance: the argument is about corners, the cost is `2 ^ |W|`.
* `Names n ρ M`: an injective naming, in the `M`-cube, of two names `y e 0, y e 1` for each of
  the `n` variables `e` of `F` (the lifted variable is `y e 0 ⊕ y e 1`), two banks of `ρ`
  spare variables, and three temporaries.
* A *configuration* `C` gives each label `l : Fin ρ → Bool` a face of the `n`-cube (the
  partial assignment known at `l`) or `none` (the label is dead). `inv s C` are the faces that
  say so about bank `s`: `(bank = l)` for a dead label, and `(bank = l ∧ y e 0 ⊕ y e 1 ≠ b)`
  for every `(e, b)` fixed by the face of a live label `l`.
* `Walk F C a u`: the configuration `C` is reached from "every label knows nothing" by `a`
  jumps and `u` unit steps.
  - jump `(j, x, β, b')`: the label `j` moves to `b'` when the variable `x` has the value `β`;
    every label learns the value of `x` that it saw.
  - unit step: each label forgets, dies on an axiom of `F` that its face falsifies, or learns
    a literal by unit propagation from an axiom of `F`.
* **`jump_reach`**: a jump is replayed on the lift by a run that defines the three
  temporaries and the other bank, and then erases every face that reads the old bank
  (leapfrog). **`unit_reach`**: a unit step is a run of sieve steps.
* **`Walk.refute`**: a walk that ends with every label dead gives an in-place ER refutation of
  any family that contains the lift of `F`, with spare variables the `2 ρ + 3` names, of at most
  `a · jumpCost + u · unitCost + 2 ^ (ρ + 1)` steps. -/

namespace Redundancy

namespace LiftedOrdering

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER

variable {M : ℕ} {X : Finset (Fin M)}

/-! ### Local exhaustion -/

theorem support_assign' (P : Pattern M) (i : Fin M) (b : Bool) (h : P.Free i) :
    (P.assign i b h).support = insert i P.support := by
  ext j
  rw [Pattern.mem_support_iff, mem_insert, Pattern.mem_support_iff]
  constructor
  · rintro ⟨c, hc⟩
    change (j, c) ∈ insert (i, b) P.fixed at hc
    rcases mem_insert.mp hc with hc | hc
    · exact Or.inl (congrArg Prod.fst hc)
    · exact Or.inr ⟨c, hc⟩
  · rintro (rfl | ⟨c, hc⟩)
    · exact ⟨b, mem_insert_self _ _⟩
    · exact ⟨c, mem_insert_of_mem hc⟩

/-- **Local exhaustion.** If every corner of `A` lies under a face of `G` that reads only
names of `A` and of `W`, then `A` is written by at most `2 ^ (d + 1) − 1` sieve steps, `d` the
number of names of `W` that `A` leaves free. -/
theorem rsv_of_local_aux {G : Finset (Pattern M)} (W : Finset (Fin M)) :
    ∀ (d : ℕ) (A : Pattern M), (W \ A.support).card ≤ d →
      (∀ v, A.Covers v → ∃ P ∈ G, P.support ⊆ A.support ∪ W ∧ P.Covers v) →
      RSv X G A (2 ^ (d + 1) - 1) := by
  intro d
  induction d with
  | zero =>
    intro A hd h
    have hW : W ⊆ A.support :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.le_zero.mp hd))
    set v := A.cornerWith fun _ => false with hv
    have hAv : A.Covers v := A.cornerWith_covers _
    obtain ⟨P, hP, hPs, hPv⟩ := h v hAv
    refine RSv.step (Or.inl ⟨P, hP, ?_⟩)
    rintro ⟨i, b⟩ hib
    have h1 : v i = b := hPv (i, b) hib
    have hi : i ∈ A.support := by
      rcases mem_union.mp (hPs (InPlaceER.mem_support_of_fixed hib)) with h | h
      · exact h
      · exact hW h
    have h2 := fixed_of_covers hAv hi
    rwa [h1] at h2
  | succ d ih =>
    intro A hd h
    by_cases hW : W ⊆ A.support
    · refine (ih A ?_ h).mono subset_rfl ?_
      · rw [sdiff_eq_empty_iff_subset.mpr hW]
        simp
      · have := Nat.one_le_two_pow (n := d + 1)
        rw [pow_succ 2 (d + 1)]
        omega
    · obtain ⟨i, hiW, hi⟩ := not_subset.mp hW
      have hfree : A.Free i :=
        ⟨fun h => hi (InPlaceER.mem_support_of_fixed h),
          fun h => hi (InPlaceER.mem_support_of_fixed h)⟩
      have hsub : ∀ b, RSv X G (A.assign i b hfree) (2 ^ (d + 1) - 1) := by
        intro b
        refine ih _ ?_ ?_
        · rw [support_assign']
          have he : W \ insert i A.support = (W \ A.support).erase i := by
            ext j
            simp only [mem_sdiff, mem_insert, mem_erase]
            tauto
          rw [he, card_erase_of_mem (mem_sdiff.mpr ⟨hiW, hi⟩)]
          omega
        · intro v hv
          obtain ⟨P, hP, hPs, hPv⟩ := h v ((A.assign_covers_iff i b hfree v).mp hv).1
          refine ⟨P, hP, hPs.trans ?_, hPv⟩
          rw [support_assign']
          exact union_subset_union_left (subset_insert _ _)
      have h2 : RSv X (insert (A.assign i true hfree) (insert (A.assign i false hfree) G)) A 1 :=
        RSv.split i false
          ⟨_, mem_insert_of_mem (mem_insert_self _ _), fun v hv hvi =>
            (A.assign_covers_iff i false hfree v).mpr ⟨hv, hvi⟩⟩
          ⟨_, mem_insert_self _ _, fun v hv hvi =>
            (A.assign_covers_iff i true hfree v).mpr ⟨hv, by simpa using hvi⟩⟩
      refine ((hsub false).andThen (((hsub true).mono (subset_insert _ _) le_rfl).andThen
        h2)).mono subset_rfl ?_
      have := Nat.one_le_two_pow (n := d + 1)
      rw [pow_succ 2 (d + 1)]
      omega

/-- Local exhaustion over `W`: at most `2 ^ (|W| + 1)` sieve steps. -/
theorem rsv_of_local {G : Finset (Pattern M)} (W : Finset (Fin M)) {A : Pattern M}
    (h : ∀ v, A.Covers v → ∃ P ∈ G, P.support ⊆ A.support ∪ W ∧ P.Covers v) :
    RSv X G A (2 ^ (W.card + 1)) :=
  (rsv_of_local_aux W W.card A (card_le_card sdiff_subset) h).mono subset_rfl (Nat.sub_le _ _)

/-- A corner that breaks a wide definition lies under one of its faces. -/
theorem wide_cover {t : Fin M} {U : Finset (Fin M)} {w v : Vertex M} (ht : t ∉ U)
    (h : ¬ (v t = true ↔ ∀ i ∈ U, v i = w i)) :
    ∃ P ∈ wide t U w, P.support ⊆ insert t U ∧ P.Covers v := by
  cases hvt : v t
  · have hall : ∀ i ∈ U, v i = w i := by
      by_contra hno
      exact h ⟨fun h1 => (by rw [hvt] at h1; cases h1), fun h1 => absurd h1 hno⟩
    refine ⟨wT1 t U w, mem_insert_self _ _, ?_, (wT1_covers ht).mpr ⟨hvt, hall⟩⟩
    rw [wT1, Pattern.slice_support]
  · have hex : ∃ i ∈ U, v i ≠ w i := by
      by_contra hno
      push Not at hno
      exact h ⟨fun _ => hno, fun _ => hvt⟩
    obtain ⟨i, hi, hne⟩ := hex
    have hit : i ≠ t := fun h => ht (h ▸ hi)
    refine ⟨wT3 t w i, mem_insert_of_mem (mem_image_of_mem _ hi), ?_,
      (wT3_covers hit).mpr ⟨hvt, ?_⟩⟩
    · rw [wT3, Pattern.slice_support]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert_self _ _
      · rw [mem_singleton.mp hx]
        exact mem_insert_of_mem hi
    · revert hne
      cases v i <;> cases w i <;> simp

theorem support_wide {t : Fin M} {U : Finset (Fin M)} {w : Vertex M} {Q : Pattern M}
    (hQ : Q ∈ wide t U w) : Q.support ⊆ insert t U := by
  rcases mem_insert.mp hQ with rfl | hQ
  · rw [wT1, Pattern.slice_support]
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
    rw [wT3, Pattern.slice_support]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    · rw [mem_singleton.mp hx]
      exact mem_insert_of_mem hi

/-! ### Names, labels, the invariant -/

/-- **The names**: `y e c` for the two halves of the variable `e`, two banks `bk s ·` of `ρ`
spare variables, three temporaries `tmp ·`; all distinct. -/
structure Names (n ρ M : ℕ) where
  nm : (Fin n × Bool) ⊕ ((Bool × Fin ρ) ⊕ Fin 3) ↪ Fin M

/-- A configuration: what each label knows (`none`: the label is dead). -/
abbrev Config (n ρ : ℕ) := (Fin ρ → Bool) → Option (Pattern n)

namespace Names

variable {n ρ : ℕ} (N : Names n ρ M)

def y (e : Fin n) (c : Bool) : Fin M := N.nm (.inl (e, c))

def bk (s : Bool) (k : Fin ρ) : Fin M := N.nm (.inr (.inl (s, k)))

def tmp (i : Fin 3) : Fin M := N.nm (.inr (.inr i))

@[simp] theorem bk_eq_bk {s s' : Bool} {k k' : Fin ρ} :
    N.bk s k = N.bk s' k' ↔ s = s' ∧ k = k' := by
  simp [bk]

@[simp] theorem tmp_eq_tmp {i i' : Fin 3} : N.tmp i = N.tmp i' ↔ i = i' := by
  simp [tmp]

@[simp] theorem bk_ne_y {e : Fin n} {c s : Bool} {k : Fin ρ} : N.bk s k ≠ N.y e c := by
  simp [y, bk]

@[simp] theorem y_ne_tmp {e : Fin n} {c : Bool} {i : Fin 3} : N.y e c ≠ N.tmp i := by
  simp [y, tmp]

@[simp] theorem tmp_ne_y {e : Fin n} {c : Bool} {i : Fin 3} : N.tmp i ≠ N.y e c := by
  simp [y, tmp]

@[simp] theorem bk_ne_tmp {s : Bool} {k : Fin ρ} {i : Fin 3} : N.bk s k ≠ N.tmp i := by
  simp [bk, tmp]

@[simp] theorem tmp_ne_bk {s : Bool} {k : Fin ρ} {i : Fin 3} : N.tmp i ≠ N.bk s k := by
  simp [bk, tmp]

/-- The value of the lifted variable `e` at a corner: `y e 0 ⊕ y e 1`. -/
def xval (v : Vertex M) : Vertex n := fun e => xor (v (N.y e false)) (v (N.y e true))

/-- The label held by bank `s` at a corner. -/
def lab (s : Bool) (v : Vertex M) : Fin ρ → Bool := fun k => v (N.bk s k)

/-- The names of bank `s`. -/
def bset (s : Bool) : Finset (Fin M) := univ.image (N.bk s)

/-- The two names of the variable `e`. -/
def ypair (e : Fin n) : Finset (Fin M) := {N.y e false, N.y e true}

/-- The names of the variables of a face. -/
def ysupp (A : Pattern n) : Finset (Fin M) := A.support.biUnion N.ypair

/-- A name of the lifted formula. -/
def IsY (i : Fin M) : Prop := ∃ e c, i = N.y e c

theorem mem_bset {s : Bool} {i : Fin M} : i ∈ N.bset s ↔ ∃ k, N.bk s k = i := by
  simp [bset]

theorem bk_mem_bset (s : Bool) (k : Fin ρ) : N.bk s k ∈ N.bset s := N.mem_bset.mpr ⟨k, rfl⟩

theorem mem_ypair {e : Fin n} {i : Fin M} : i ∈ N.ypair e ↔ i = N.y e false ∨ i = N.y e true := by
  simp [ypair]

theorem card_bset_le (s : Bool) : (N.bset s).card ≤ ρ := by
  unfold bset
  simpa using (card_image_le (s := (univ : Finset (Fin ρ))) (f := N.bk s))

theorem card_ypair_le (e : Fin n) : (N.ypair e).card ≤ 2 := card_le_two

theorem card_ysupp_le (A : Pattern n) : (N.ysupp A).card ≤ 2 * A.support.card := by
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun e _ => N.card_ypair_le e

theorem ypair_subset_ysupp {A : Pattern n} {e : Fin n} (he : e ∈ A.support) :
    N.ypair e ⊆ N.ysupp A := subset_biUnion_of_mem N.ypair he

theorem lab_congr {s : Bool} {v w : Vertex M} (h : ∀ i ∈ N.bset s, v i = w i) :
    N.lab s v = N.lab s w := funext fun k => h _ (N.bk_mem_bset s k)

theorem xval_congr {e : Fin n} {v w : Vertex M} (h : ∀ i ∈ N.ypair e, v i = w i) :
    N.xval v e = N.xval w e := by
  unfold xval
  rw [h _ (N.mem_ypair.mpr (Or.inl rfl)), h _ (N.mem_ypair.mpr (Or.inr rfl))]

/-- A corner whose bank `s` holds the label `l`. -/
noncomputable def vert (s : Bool) (l : Fin ρ → Bool) : Vertex M := fun i =>
  if h : ∃ k, N.bk s k = i then l h.choose else false

theorem vert_bk (s : Bool) (l : Fin ρ → Bool) (k : Fin ρ) : N.vert s l (N.bk s k) = l k := by
  have h : ∃ k', N.bk s k' = N.bk s k := ⟨k, rfl⟩
  have hc := h.choose_spec
  rw [N.bk_eq_bk] at hc
  unfold vert
  rw [dif_pos h, hc.2]

/-! ### The invariant -/

/-- The faces `(bank s = l)` of the dead labels `l`. -/
def invDead (s : Bool) (C : Config n ρ) : Finset (Pattern M) :=
  (univ.filter fun w : Vertex M => C (N.lab s w) = none).image (Pattern.slice (N.bset s))

/-- The faces `(bank s = l ∧ y e 0 ⊕ y e 1 ≠ b)` for the live labels `l` whose face fixes
`(e, b)`. -/
def invLit (s : Bool) (C : Config n ρ) (e : Fin n) : Finset (Pattern M) :=
  (univ.filter fun w : Vertex M =>
    (C (N.lab s w)).map (fun D => decide ((e, !N.xval w e) ∈ D.fixed)) = some true).image
      (Pattern.slice (N.bset s ∪ N.ypair e))

/-- **The invariant of bank `s` for the configuration `C`.** -/
def inv (s : Bool) (C : Config n ρ) : Finset (Pattern M) :=
  N.invDead s C ∪ univ.biUnion (N.invLit s C)

theorem card_inv_le (s : Bool) (C : Config n ρ) : (N.inv s C).card ≤ (n + 1) * 2 ^ (ρ + 2) := by
  have h1 : (N.invDead s C).card ≤ 2 ^ (ρ + 2) :=
    (DelEasy.card_image_slice_le _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (by have := N.card_bset_le s; omega))
  have h2 : ∀ e, (N.invLit s C e).card ≤ 2 ^ (ρ + 2) := fun e =>
    (DelEasy.card_image_slice_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by
      have := card_union_le (N.bset s) (N.ypair e)
      have := N.card_bset_le s
      have := N.card_ypair_le e
      omega))
  have h3 : ((univ : Finset (Fin n)).biUnion (N.invLit s C)).card ≤ n * 2 ^ (ρ + 2) := by
    simpa using card_biUnion_le_card_mul (univ : Finset (Fin n)) (N.invLit s C) _ fun e _ => h2 e
  unfold inv
  have := card_union_le (N.invDead s C) (univ.biUnion (N.invLit s C))
  rw [Nat.add_one_mul]
  omega

/-- A corner at a dead label lies under a face of the invariant that reads only the bank. -/
theorem cover_dead {s : Bool} {C : Config n ρ} {v : Vertex M} (h : C (N.lab s v) = none) :
    ∃ P ∈ N.inv s C, P.support ⊆ N.bset s ∧ P.Covers v := by
  refine ⟨Pattern.slice (N.bset s) v, mem_union_left _ (mem_image_of_mem _ ?_), ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, h⟩
  · rw [Pattern.slice_support]
  · exact (Pattern.slice_covers_iff _ _ _).mpr fun _ _ => rfl

/-- A corner at a live label that breaks a literal of its face lies under a face of the
invariant that reads only the bank and the two names of the variable. -/
theorem cover_lit {s : Bool} {C : Config n ρ} {v : Vertex M} {D : Pattern n} {e : Fin n}
    {b : Bool} (h : C (N.lab s v) = some D) (hb : (e, b) ∈ D.fixed) (hv : N.xval v e ≠ b) :
    ∃ P ∈ N.inv s C, P.support ⊆ N.bset s ∪ N.ypair e ∧ P.Covers v := by
  have hb' : b = !N.xval v e := by
    revert hv
    cases N.xval v e <;> cases b <;> simp
  refine ⟨Pattern.slice (N.bset s ∪ N.ypair e) v, mem_union_right _ (mem_biUnion.mpr
    ⟨e, mem_univ _, mem_image_of_mem _ ?_⟩), ?_, ?_⟩
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [h, Option.map_some, ← hb']
    simp [hb]
  · rw [Pattern.slice_support]
  · exact (Pattern.slice_covers_iff _ _ _).mpr fun _ _ => rfl

/-- **What a face of the invariant says.** It fixes the bank to a label `l`; the label is
dead, or its face fixes some `(e, b)` and the face of the invariant fixes the two names of `e`
to values with `y e 0 ⊕ y e 1 = ¬b`. -/
theorem inv_kind {s : Bool} {C : Config n ρ} {P : Pattern M} (hP : P ∈ N.inv s C) :
    N.bset s ⊆ P.support ∧ (∀ i ∈ P.support, i ∈ N.bset s ∨ N.IsY i) ∧
      ∃ l, (∀ v, P.Covers v → N.lab s v = l) ∧
        (C l = none ∨ ∃ D e b, C l = some D ∧ (e, b) ∈ D.fixed ∧ N.ypair e ⊆ P.support ∧
          ∀ v, P.Covers v → N.xval v e = !b) := by
  rcases mem_union.mp hP with hP | hP
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hP
    rw [Pattern.slice_support]
    refine ⟨subset_rfl, fun i hi => Or.inl hi, N.lab s w, fun v hv => ?_,
      Or.inl (mem_filter.mp hw).2⟩
    exact N.lab_congr ((Pattern.slice_covers_iff _ _ _).mp hv)
  · obtain ⟨e, -, hP⟩ := mem_biUnion.mp hP
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hP
    have hw' := (mem_filter.mp hw).2
    rw [Pattern.slice_support]
    refine ⟨subset_union_left, fun i hi => ?_, N.lab s w, fun v hv => ?_, Or.inr ?_⟩
    · rcases mem_union.mp hi with hi | hi
      · exact Or.inl hi
      · rcases N.mem_ypair.mp hi with rfl | rfl
        · exact Or.inr ⟨e, false, rfl⟩
        · exact Or.inr ⟨e, true, rfl⟩
    · exact N.lab_congr fun i hi =>
        (Pattern.slice_covers_iff _ _ _).mp hv i (mem_union_left _ hi)
    · cases hC : C (N.lab s w) with
      | none => rw [hC] at hw'; simp at hw'
      | some D =>
        rw [hC, Option.map_some] at hw'
        refine ⟨D, e, !N.xval w e, rfl, by simpa using hw', subset_union_right, fun v hv => ?_⟩
        rw [Bool.not_not]
        exact N.xval_congr fun i hi =>
          (Pattern.slice_covers_iff _ _ _).mp hv i (mem_union_right _ hi)

/-- The invariant of "every label knows nothing" is empty. -/
theorem inv_start (s : Bool) : N.inv s (fun _ => some (Pattern.empty n)) = ∅ := by
  unfold inv invDead invLit
  simp only [reduceCtorEq, filter_false, image_empty, Option.map_some, Pattern.empty,
    notMem_empty, decide_false, Option.some.injEq, Bool.false_eq_true, empty_union]
  refine eq_empty_of_forall_notMem fun P hP => ?_
  obtain ⟨e, -, h⟩ := mem_biUnion.mp hP
  exact absurd h (notMem_empty _)

end Names

/-! ### The two steps of a walk, replayed -/

/-- The transition of a jump: the label `j` moves to `b'` when the queried variable has the
value `β`. -/
def jumpTo {ρ : ℕ} (j b' : Fin ρ → Bool) (β : Bool) (l : Fin ρ → Bool) (v : Bool) :
    Fin ρ → Bool :=
  if l = j ∧ v = β then b' else l

/-- The gate of one bit of the new bank: the old bit, flipped when the jump fires and the bit
differs between `j` and `b'`. -/
def jumpGate (c : Bool) : Bool → Bool → Bool := fun α τ => xor α (τ && c)

/-- The steps charged for a jump. -/
def jumpCost (c M n ρ : ℕ) : ℕ :=
  2 * (4 + (ρ + 2) * (c + (n + 1) * 2 ^ (ρ + 2) + 4 + 3 * M + 20) + 4 * ρ +
    (n + 1) * 2 ^ (ρ + 2) * 2 ^ (2 * ρ + 6)) + (c + (n + 1) * 2 ^ (ρ + 2))

/-- The steps charged for a unit step, `w` the largest number of variables of an axiom. -/
def unitCost (c n ρ w : ℕ) : ℕ :=
  2 * ((n + 1) * 2 ^ (ρ + 2) * 2 ^ (2 * w + 1)) + (c + (n + 1) * 2 ^ (ρ + 2))

namespace Names

variable {n ρ : ℕ} (N : Names n ρ M)

/-- The definitions of the bits `K` of the other bank. -/
def bankDefs (s : Bool) (t : Fin M) (j b' : Fin ρ → Bool) (K : Finset (Fin ρ)) :
    Finset (Pattern M) :=
  K.biUnion fun k => defBlankets (N.bk (!s) k) (N.bk s k) t (jumpGate (xor (j k) (b' k)))

theorem bk_ne_bk_not (s : Bool) (k k' : Fin ρ) : N.bk s k ≠ N.bk (!s) k' := by
  intro h
  have := (N.bk_eq_bk.mp h).1
  cases s <;> simp at this

theorem bankDefs_reach (hX : ∀ q, N.nm (.inr q) ∈ X) {H : Finset (Pattern M)} (s : Bool)
    {t : Fin M} (ht : ∀ k, t ≠ N.bk (!s) k) (j b' : Fin ρ → Bool)
    (hH : ∀ Q ∈ H, ∀ k, N.bk (!s) k ∉ Q.support) :
    ∀ K : Finset (Fin ρ), RReach X H (H ∪ N.bankDefs s t j b' K) (4 * K.card) := by
  intro K
  induction K using Finset.induction_on with
  | empty => simpa [bankDefs] using RReach.refl (X := X) H
  | insert k K hk ih =>
    have hdef : RReach X (H ∪ N.bankDefs s t j b' K) ((H ∪ N.bankDefs s t j b' K) ∪
        defBlankets (N.bk (!s) k) (N.bk s k) t (jumpGate (xor (j k) (b' k)))) 4 := by
      refine RReach.define _ _ _ _ (hX (.inl (!s, k))) (N.bk_ne_bk_not s k k) (ht k) ?_
      intro Q hQ hi
      rcases mem_union.mp hQ with hQ | hQ
      · exact hH Q hQ k hi
      · obtain ⟨k', hk', hQ⟩ := mem_biUnion.mp hQ
        rw [support_of_mem_defBlankets hQ] at hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with h | h | h
        · exact hk ((N.bk_eq_bk.mp h).2 ▸ hk')
        · exact N.bk_ne_bk_not s k' k h.symm
        · exact ht k h.symm
    have he : H ∪ N.bankDefs s t j b' (insert k K) = (H ∪ N.bankDefs s t j b' K) ∪
        defBlankets (N.bk (!s) k) (N.bk s k) t (jumpGate (xor (j k) (b' k))) := by
      unfold bankDefs
      rw [biUnion_insert]
      ext P
      simp only [mem_union]
      tauto
    rw [he, card_insert_of_notMem hk]
    exact (ih.trans hdef).mono (by omega)

/-- **A jump, replayed.** Define `tmp 0 ↔ y x 0 ⊕ y x 1`, the wide conjunction
`t ↔ (bank s = j ∧ tmp 0 = β)` on the other two temporaries, and every bit of the other bank;
write the invariant of the other bank; erase everything else. -/
theorem jump_reach (hX : ∀ q, N.nm (.inr q) ∈ X) {Base : Finset (Pattern M)}
    (hBs : ∀ P ∈ Base, ∀ i ∈ P.support, N.IsY i) {C C' : Config n ρ} (s : Bool)
    (j b' : Fin ρ → Bool) (x : Fin n) (β : Bool)
    (hstep : ∀ l v D, C l = some D → (x, !v) ∈ D.fixed ∨
      ∃ D', C' (jumpTo j b' β l v) = some D' ∧ D'.fixed ⊆ insert (x, v) D.fixed) :
    RReach X (Base ∪ N.inv s C) (Base ∪ N.inv (!s) C') (jumpCost Base.card M n ρ) := by
  obtain ⟨G, hG⟩ : ∃ G, G = Base ∪ N.inv s C := ⟨_, rfl⟩
  rw [← hG]
  have hGs : ∀ Q ∈ G, ∀ i ∈ Q.support, i ∈ N.bset s ∨ N.IsY i := by
    intro Q hQ i hi
    rw [hG] at hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact Or.inr (hBs Q hQ i hi)
    · exact (N.inv_kind hQ).2.1 i hi
  have hGcard : G.card ≤ Base.card + (n + 1) * 2 ^ (ρ + 2) := by
    rw [hG]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (N.card_inv_le s C) _)
  have htmpG : ∀ Q ∈ G, ∀ i : Fin 3, N.tmp i ∉ Q.support := by
    intro Q hQ i hi
    rcases hGs Q hQ _ hi with h | ⟨e, c, h⟩
    · obtain ⟨k, hk⟩ := N.mem_bset.mp h
      exact N.bk_ne_tmp hk
    · exact N.tmp_ne_y h
  -- step 1: the parity of the queried variable
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = G ∪ defBlankets (N.tmp 0) (N.y x false) (N.y x true) xor :=
    ⟨_, rfl⟩
  have h1 : RReach X G G1 4 := by
    rw [hG1]
    exact RReach.define _ _ _ _ (hX (.inr 0)) N.y_ne_tmp N.y_ne_tmp fun Q hQ => htmpG Q hQ 0
  have hG1s : ∀ Q ∈ G1, ∀ i ∈ Q.support, i ∈ N.bset s ∨ N.IsY i ∨ i = N.tmp 0 := by
    intro Q hQ i hi
    rw [hG1] at hQ
    rcases mem_union.mp hQ with hQ | hQ
    · rcases hGs Q hQ i hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [support_of_mem_defBlankets hQ] at hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨x, false, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, true, rfl⟩)
  have hG1card : G1.card ≤ G.card + 4 := by
    rw [hG1]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_defBlankets_le _ _ _ _) _)
  have htmpG1 : ∀ i : Fin 3, i ≠ 0 → ∀ Q ∈ G1, N.tmp i ∉ Q.support := by
    intro i hi0 Q hQ hi
    rcases hG1s Q hQ _ hi with h | ⟨e, c, h⟩ | h
    · obtain ⟨k, hk⟩ := N.mem_bset.mp h
      exact N.bk_ne_tmp hk
    · exact N.tmp_ne_y h
    · exact hi0 (N.tmp_eq_tmp.mp h)
  -- step 2: the wide conjunction
  obtain ⟨U, hU⟩ : ∃ U, U = insert (N.tmp 0) (N.bset s) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Function.update (N.vert s j) (N.tmp 0) β := ⟨_, rfl⟩
  have hUtmp : ∀ i : Fin 3, i ≠ 0 → N.tmp i ∉ U := by
    intro i hi0 hi
    rw [hU] at hi
    rcases mem_insert.mp hi with h | h
    · exact hi0 (N.tmp_eq_tmp.mp h)
    · obtain ⟨k, hk⟩ := N.mem_bset.mp h
      exact N.bk_ne_tmp hk
  obtain ⟨t, t', htt, h2⟩ := wide_andX (X := X) (H := G1) (a := N.tmp 1) (b := N.tmp 2)
    (by simp) (hX (.inr 1)) (hX (.inr 2)) (htmpG1 1 (by decide)) (htmpG1 2 (by decide)) w U
    (hUtmp 1 (by decide)) (hUtmp 2 (by decide))
  obtain ⟨it, hit0, rfl⟩ : ∃ i : Fin 3, i ≠ 0 ∧ t = N.tmp i := by
    rcases htt with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  have hUcard : U.card ≤ ρ + 1 := by
    rw [hU]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (N.card_bset_le s) 1)
  obtain ⟨G2, hG2⟩ : ∃ G2, G2 = G1 ∪ wide (N.tmp it) U w := ⟨_, rfl⟩
  rw [← hG2] at h2
  have hnewG2 : ∀ Q ∈ G2, ∀ k, N.bk (!s) k ∉ Q.support := by
    intro Q hQ k hi
    rw [hG2] at hQ
    rcases mem_union.mp hQ with hQ | hQ
    · rcases hG1s Q hQ _ hi with h | ⟨e, c, h⟩ | h
      · obtain ⟨k', hk'⟩ := N.mem_bset.mp h
        exact N.bk_ne_bk_not s k' k hk'
      · exact N.bk_ne_y h
      · exact N.bk_ne_tmp h
    · have hi' := support_wide hQ hi
      rw [hU] at hi'
      rcases mem_insert.mp hi' with h | h
      · exact N.bk_ne_tmp h
      · rcases mem_insert.mp h with h | h
        · exact N.bk_ne_tmp h
        · obtain ⟨k', hk'⟩ := N.mem_bset.mp h
          exact N.bk_ne_bk_not s k' k hk'
  -- step 3: the other bank
  have h3 := N.bankDefs_reach hX (H := G2) s (t := N.tmp it) (fun k => N.tmp_ne_bk) j b'
    hnewG2 univ
  obtain ⟨G3, hG3⟩ : ∃ G3, G3 = G2 ∪ N.bankDefs s (N.tmp it) j b' univ := ⟨_, rfl⟩
  rw [← hG3] at h3
  have hinvG3 : N.inv s C ⊆ G3 := by
    intro P hP
    rw [hG3, hG2, hG1, hG]
    simp only [mem_union]
    tauto
  -- step 4: the invariant of the other bank
  obtain ⟨W, hW⟩ : ∃ W, W = N.bset s ∪ N.bset (!s) ∪
      ({N.tmp 0, N.tmp 1, N.tmp 2} ∪ N.ypair x) := ⟨_, rfl⟩
  have hWcard : W.card ≤ 2 * ρ + 5 := by
    have := card_union_le (N.bset s ∪ N.bset (!s)) ({N.tmp 0, N.tmp 1, N.tmp 2} ∪ N.ypair x)
    have := card_union_le (N.bset s) (N.bset (!s))
    have := card_union_le ({N.tmp 0, N.tmp 1, N.tmp 2} : Finset (Fin M)) (N.ypair x)
    have := N.card_bset_le s
    have := N.card_bset_le (!s)
    have := N.card_ypair_le x
    have : ({N.tmp 0, N.tmp 1, N.tmp 2} : Finset (Fin M)).card ≤ 3 := card_le_three
    rw [hW]
    omega
  have htW : ∀ i : Fin 3, N.tmp i ∈ W := by
    intro i
    rw [hW]
    refine mem_union_right _ (mem_union_left _ ?_)
    fin_cases i <;> simp
  have hbW : ∀ k, N.bk s k ∈ W := fun k => by
    rw [hW]
    exact mem_union_left _ (mem_union_left _ (N.bk_mem_bset s k))
  have hyW : ∀ c, N.y x c ∈ W := fun c => by
    rw [hW]
    refine mem_union_right _ (mem_union_right _ (N.mem_ypair.mpr ?_))
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h4 : ∀ Q ∈ N.inv (!s) C', RSv X G3 Q (2 ^ (2 * ρ + 6)) := by
    intro Q hQ
    refine (rsv_of_local W ?_).mono subset_rfl (Nat.pow_le_pow_right (by norm_num) (by omega))
    intro v hv
    obtain ⟨-, -, l', hl', hkind⟩ := N.inv_kind hQ
    by_cases hx : v (N.tmp 0) = xor (v (N.y x false)) (v (N.y x true))
    swap
    · obtain ⟨P, hP, hPv⟩ := covers_defBlankets_iff.mpr hx
      refine ⟨P, ?_, ?_, hPv⟩
      · rw [hG3, hG2, hG1]
        simp only [mem_union]
        tauto
      · rw [support_of_mem_defBlankets hP]
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        refine mem_union_right _ ?_
        rcases hi with rfl | rfl | rfl
        · exact htW 0
        · exact hyW false
        · exact hyW true
    by_cases ht : (v (N.tmp it) = true ↔ ∀ i ∈ U, v i = w i)
    swap
    · obtain ⟨P, hP, hPs, hPv⟩ := wide_cover (hUtmp it hit0) ht
      refine ⟨P, ?_, hPs.trans ?_, hPv⟩
      · rw [hG3, hG2]
        simp only [mem_union]
        tauto
      · intro i hi
        refine mem_union_right _ ?_
        rw [hU] at hi
        rcases mem_insert.mp hi with rfl | hi
        · exact htW it
        · rcases mem_insert.mp hi with rfl | hi
          · exact htW 0
          · obtain ⟨k, rfl⟩ := N.mem_bset.mp hi
            exact hbW k
    by_cases hk : ∀ k, v (N.bk (!s) k) =
        jumpGate (xor (j k) (b' k)) (v (N.bk s k)) (v (N.tmp it))
    swap
    · push Not at hk
      obtain ⟨k, hk⟩ := hk
      obtain ⟨P, hP, hPv⟩ := covers_defBlankets_iff.mpr hk
      refine ⟨P, ?_, ?_, hPv⟩
      · rw [hG3]
        exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, hP⟩)
      · rw [support_of_mem_defBlankets hP]
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        refine mem_union_right _ ?_
        rcases hi with rfl | rfl | rfl
        · rw [hW]
          exact mem_union_left _ (mem_union_right _ (N.bk_mem_bset _ _))
        · exact hbW k
        · exact htW it
    -- every definition holds at `v`
    have hcond : (∀ i ∈ U, v i = w i) ↔ (N.lab s v = j ∧ N.xval v x = β) := by
      constructor
      · intro h
        refine ⟨funext fun k => ?_, ?_⟩
        · have := h (N.bk s k) (by rw [hU]; exact mem_insert_of_mem (N.bk_mem_bset s k))
          rw [hw, Function.update_of_ne N.bk_ne_tmp, N.vert_bk] at this
          exact this
        · have := h (N.tmp 0) (by rw [hU]; exact mem_insert_self _ _)
          rw [hw, Function.update_self, hx] at this
          exact this
      · rintro ⟨h1, h2⟩ i hi
        rw [hU] at hi
        rcases mem_insert.mp hi with rfl | hi
        · rw [hw, Function.update_self, hx, ← h2]
          rfl
        · obtain ⟨k, rfl⟩ := N.mem_bset.mp hi
          rw [hw, Function.update_of_ne N.bk_ne_tmp, N.vert_bk, ← h1]
          rfl
    have hnew : N.lab (!s) v = jumpTo j b' β (N.lab s v) (N.xval v x) := by
      funext k
      show v (N.bk (!s) k) = _
      rw [hk k]
      unfold jumpTo jumpGate
      by_cases hc : N.lab s v = j ∧ N.xval v x = β
      · rw [if_pos hc, ht.mpr (hcond.mpr hc)]
        have hvk : v (N.bk s k) = j k := by
          rw [← hc.1]
          rfl
        rw [hvk]
        cases j k <;> cases b' k <;> rfl
      · rw [if_neg hc]
        have hvt : v (N.tmp it) = false := by
          cases h : v (N.tmp it)
          · rfl
          · exact absurd (hcond.mp (ht.mp h)) hc
        rw [hvt]
        simp [Names.lab]
    have hl'' : jumpTo j b' β (N.lab s v) (N.xval v x) = l' := by
      rw [← hnew]
      exact hl' v hv
    cases hC : C (N.lab s v) with
    | none =>
      obtain ⟨P, hP, hPs, hPv⟩ := N.cover_dead hC
      refine ⟨P, hinvG3 hP, hPs.trans ?_, hPv⟩
      rw [hW]
      exact subset_union_left.trans (subset_union_left.trans subset_union_right)
    | some D =>
      rcases hstep _ (N.xval v x) D hC with h | ⟨D', hD', hsub⟩
      · obtain ⟨P, hP, hPs, hPv⟩ := N.cover_lit hC h (by cases N.xval v x <;> simp)
        refine ⟨P, hinvG3 hP, hPs.trans ?_, hPv⟩
        rw [hW]
        refine subset_union_right.trans' (union_subset ?_ ?_)
        · exact subset_union_left.trans subset_union_left
        · exact subset_union_right.trans subset_union_right
      · rw [hl''] at hD'
        rcases hkind with hnone | ⟨D'', e, b, hD'', hb, hye, hxe⟩
        · rw [hnone] at hD'
          cases hD'
        · rw [hD''] at hD'
          cases hD'
          rcases mem_insert.mp (hsub hb) with h | h
          · exfalso
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            have := hxe v hv
            revert this
            cases N.xval v e <;> simp
          · obtain ⟨P, hP, hPs, hPv⟩ := N.cover_lit hC h (by
              rw [hxe v hv]
              cases b <;> simp)
            refine ⟨P, hinvG3 hP, hPs.trans (union_subset ?_ ?_), hPv⟩
            · rw [hW]
              exact subset_union_left.trans (subset_union_left.trans subset_union_right)
            · exact hye.trans subset_union_left
  obtain ⟨G4, hG34, hI4, h5⟩ := RSv.all (N.inv (!s) C') h4 G3 subset_rfl
  have hB4 : Base ∪ N.inv (!s) C' ⊆ G4 := by
    refine union_subset (fun P hP => hG34 ?_) hI4
    rw [hG3, hG2, hG1, hG]
    simp only [mem_union]
    tauto
  have hrun := ((h1.trans h2).trans h3).trans h5
  have hcard4 := hrun.card_le
  have h6 := RReach.restrict (X := X) hB4
  refine (hrun.trans h6).mono ?_
  have e1 : (U.card + 1) * (G1.card + 3 * M + 20) ≤
      (ρ + 2) * (Base.card + (n + 1) * 2 ^ (ρ + 2) + 4 + 3 * M + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e2 : (N.inv (!s) C').card * 2 ^ (2 * ρ + 6) ≤
      (n + 1) * 2 ^ (ρ + 2) * 2 ^ (2 * ρ + 6) := Nat.mul_le_mul_right _ (N.card_inv_le _ _)
  unfold jumpCost
  simp only [card_univ, Fintype.card_fin] at hcard4 ⊢
  generalize (U.card + 1) * (G1.card + 3 * M + 20) = a1 at *
  generalize (N.inv (!s) C').card * 2 ^ (2 * ρ + 6) = a2 at *
  generalize (ρ + 2) * (Base.card + (n + 1) * 2 ^ (ρ + 2) + 4 + 3 * M + 20) = a3 at *
  generalize (n + 1) * 2 ^ (ρ + 2) * 2 ^ (2 * ρ + 6) = a4 at *
  omega

/-- A corner at a live label lies under a lifted axiom or under a face of the invariant, when
every literal of the axiom is known at the label or holds at the corner. -/
theorem cover_axiom {F : Finset (Pattern n)} {Base : Finset (Pattern M)}
    (hBc : ∀ A ∈ F, ∀ v, A.Covers (N.xval v) → ∃ P ∈ Base, P.support ⊆ N.ysupp A ∧ P.Covers v)
    {s : Bool} {C : Config n ρ} {A : Pattern n} (hA : A ∈ F) {v : Vertex M} {D : Pattern n}
    (hC : C (N.lab s v) = some D) (h : ∀ q ∈ A.fixed, q ∈ D.fixed ∨ N.xval v q.1 = q.2) :
    ∃ P ∈ Base ∪ N.inv s C, P.support ⊆ N.bset s ∪ N.ysupp A ∧ P.Covers v := by
  by_cases hcov : A.Covers (N.xval v)
  · obtain ⟨P, hP, hPs, hPv⟩ := hBc A hA v hcov
    exact ⟨P, mem_union_left _ hP, hPs.trans subset_union_right, hPv⟩
  · unfold Pattern.Covers at hcov
    push Not at hcov
    obtain ⟨q, hq, hne⟩ := hcov
    rcases h q hq with h | h
    · obtain ⟨P, hP, hPs, hPv⟩ := N.cover_lit (e := q.1) (b := q.2) hC h hne
      exact ⟨P, mem_union_right _ hP, hPs.trans (union_subset_union_right
        (N.ypair_subset_ysupp (InPlaceER.mem_support_of_fixed (b := q.2) hq))), hPv⟩
    · exact absurd h hne

/-- **A unit step, replayed**: sieve steps only, on the same bank. -/
theorem unit_reach {F : Finset (Pattern n)} {Base : Finset (Pattern M)}
    (hBc : ∀ A ∈ F, ∀ v, A.Covers (N.xval v) → ∃ P ∈ Base, P.support ⊆ N.ysupp A ∧ P.Covers v)
    {w : ℕ} (hw : ∀ A ∈ F, A.support.card ≤ w) {C C' : Config n ρ} (s : Bool)
    (hstep : ∀ l D, C l = some D → (∃ A ∈ F, A.fixed ⊆ D.fixed) ∨
      ∃ D', C' l = some D' ∧ ∀ e b, (e, b) ∈ D'.fixed → (e, b) ∈ D.fixed ∨
        ∃ A ∈ F, (e, !b) ∈ A.fixed ∧ ∀ q ∈ A.fixed, q ≠ (e, !b) → q ∈ D.fixed) :
    RReach X (Base ∪ N.inv s C) (Base ∪ N.inv s C') (unitCost Base.card n ρ w) := by
  have key : ∀ Q ∈ N.inv s C', RSv X (Base ∪ N.inv s C) Q (2 ^ (2 * w + 1)) := by
    intro Q hQ
    obtain ⟨hQb, -, l, hl, hkind⟩ := N.inv_kind hQ
    have fin : ∀ W : Finset (Fin M), W.card ≤ 2 * w →
        (∀ v, Q.Covers v → ∃ P ∈ Base ∪ N.inv s C, P.support ⊆ Q.support ∪ W ∧ P.Covers v) →
        RSv X (Base ∪ N.inv s C) Q (2 ^ (2 * w + 1)) := fun W hWc h =>
      (rsv_of_local W h).mono subset_rfl (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hAW : ∀ A ∈ F, (N.ysupp A).card ≤ 2 * w := fun A hA =>
      (N.card_ysupp_le A).trans (Nat.mul_le_mul_left 2 (hw A hA))
    cases hC : C l with
    | none =>
      refine fin ∅ (by simp) fun v hv => ?_
      obtain ⟨P, hP, hPs, hPv⟩ := N.cover_dead (s := s) (C := C) (v := v) (by
        rw [hl v hv]
        exact hC)
      exact ⟨P, mem_union_right _ hP, hPs.trans (hQb.trans subset_union_left), hPv⟩
    | some D =>
      rcases hstep l D hC with ⟨A, hA, hAD⟩ | ⟨D', hD', hlit⟩
      · refine fin (N.ysupp A) (hAW A hA) fun v hv => ?_
        obtain ⟨P, hP, hPs, hPv⟩ := N.cover_axiom hBc hA (s := s) (C := C) (v := v) (D := D) (by
          rw [hl v hv]
          exact hC) fun q hq => Or.inl (hAD hq)
        exact ⟨P, hP, hPs.trans (union_subset_union_left hQb), hPv⟩
      · rcases hkind with hnone | ⟨D'', e, b, hD'', hb, hye, hxe⟩
        · rw [hnone] at hD'
          cases hD'
        · rw [hD''] at hD'
          cases hD'
          rcases hlit e b hb with h | ⟨A, hA, -, hrest⟩
          · refine fin ∅ (by simp) fun v hv => ?_
            obtain ⟨P, hP, hPs, hPv⟩ := N.cover_lit (s := s) (C := C) (v := v) (by
              rw [hl v hv]
              exact hC) h (by
              rw [hxe v hv]
              cases b <;> simp)
            exact ⟨P, mem_union_right _ hP,
              hPs.trans ((union_subset hQb hye).trans subset_union_left), hPv⟩
          · refine fin (N.ysupp A) (hAW A hA) fun v hv => ?_
            obtain ⟨P, hP, hPs, hPv⟩ := N.cover_axiom hBc hA (s := s) (C := C) (v := v)
              (D := D) (by
                rw [hl v hv]
                exact hC) fun q hq => by
                by_cases hqe : q = (e, !b)
                · right
                  rw [hqe]
                  exact hxe v hv
                · exact Or.inl (hrest q hq hqe)
            exact ⟨P, hP, hPs.trans (union_subset_union_left hQb), hPv⟩
  obtain ⟨G4, hG4, hI4, h5⟩ := RSv.all (N.inv s C') key (Base ∪ N.inv s C) subset_rfl
  have hB4 : Base ∪ N.inv s C' ⊆ G4 :=
    union_subset (subset_union_left.trans hG4) hI4
  have hcard4 := h5.card_le
  have h6 := RReach.restrict (X := X) hB4
  refine (h5.trans h6).mono ?_
  have e0 : (Base ∪ N.inv s C).card ≤ Base.card + (n + 1) * 2 ^ (ρ + 2) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (N.card_inv_le s C) _)
  have e2 : (N.inv s C').card * 2 ^ (2 * w + 1) ≤
      (n + 1) * 2 ^ (ρ + 2) * 2 ^ (2 * w + 1) := Nat.mul_le_mul_right _ (N.card_inv_le _ _)
  unfold unitCost
  generalize (N.inv s C').card * 2 ^ (2 * w + 1) = a2 at *
  generalize (n + 1) * 2 ^ (ρ + 2) * 2 ^ (2 * w + 1) = a4 at *
  omega

end Names

/-! ### Walks -/

/-- **A walk.** `Walk F C a u`: the configuration `C` is reached from "every label knows
nothing" by `a` jumps and `u` unit steps.

* jump `(j, x, β, b')`: a label `l` that sees the value `v` of `x` moves to `jumpTo j b' β l v`
  and may keep what it knew and `x = v`, unless it knew `x = ¬v`.
* unit step: a label dies on an axiom that its face falsifies, or keeps a part of what it
  knew together with literals forced by one axiom each. -/
inductive Walk {n ρ : ℕ} (F : Finset (Pattern n)) : Config n ρ → ℕ → ℕ → Prop where
  | start : Walk F (fun _ => some (Pattern.empty n)) 0 0
  | jump {C C' : Config n ρ} {a u : ℕ} (j b' : Fin ρ → Bool) (x : Fin n) (β : Bool) :
      Walk F C a u →
      (∀ l v D, C l = some D → (x, !v) ∈ D.fixed ∨
        ∃ D', C' (jumpTo j b' β l v) = some D' ∧ D'.fixed ⊆ insert (x, v) D.fixed) →
      Walk F C' (a + 1) u
  | unit {C C' : Config n ρ} {a u : ℕ} : Walk F C a u →
      (∀ l D, C l = some D → (∃ A ∈ F, A.fixed ⊆ D.fixed) ∨
        ∃ D', C' l = some D' ∧ ∀ e b, (e, b) ∈ D'.fixed → (e, b) ∈ D.fixed ∨
          ∃ A ∈ F, (e, !b) ∈ A.fixed ∧ ∀ q ∈ A.fixed, q ≠ (e, !b) → q ∈ D.fixed) →
      Walk F C' a (u + 1)

/-- **A walk, replayed on the lift.** -/
theorem Walk.reach {n ρ : ℕ} (N : Names n ρ M) (hX : ∀ q, N.nm (.inr q) ∈ X)
    {F : Finset (Pattern n)} {Base : Finset (Pattern M)}
    (hBs : ∀ P ∈ Base, ∀ i ∈ P.support, N.IsY i)
    (hBc : ∀ A ∈ F, ∀ v, A.Covers (N.xval v) → ∃ P ∈ Base, P.support ⊆ N.ysupp A ∧ P.Covers v)
    {w : ℕ} (hw : ∀ A ∈ F, A.support.card ≤ w) {C : Config n ρ} {a u : ℕ} (h : Walk F C a u) :
    ∃ s, RReach X Base (Base ∪ N.inv s C)
      (a * jumpCost Base.card M n ρ + u * unitCost Base.card n ρ w) := by
  induction h with
  | start =>
    refine ⟨false, ?_⟩
    rw [N.inv_start, union_empty]
    simpa using RReach.refl (X := X) Base
  | jump j b' x β _ hstep ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨!s, (hs.trans (N.jump_reach hX hBs s j b' x β hstep)).mono ?_⟩
    rw [Nat.add_one_mul]
    omega
  | unit _ hstep ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, (hs.trans (N.unit_reach hBc hw s hstep)).mono ?_⟩
    rw [Nat.add_one_mul]
    omega

/-- **A walk that kills every label refutes the lift**, with spare variables the two banks and the
three temporaries: for every family `Base` that reads only the names `y` and contains, over
each corner whose lifted values falsify an axiom `A` of `F`, a face that reads only the names
of the variables of `A`. -/
theorem Walk.refute {n ρ : ℕ} (N : Names n ρ M) (hX : ∀ q, N.nm (.inr q) ∈ X)
    {F : Finset (Pattern n)} {Base : Finset (Pattern M)}
    (hBs : ∀ P ∈ Base, ∀ i ∈ P.support, N.IsY i)
    (hBc : ∀ A ∈ F, ∀ v, A.Covers (N.xval v) → ∃ P ∈ Base, P.support ⊆ N.ysupp A ∧ P.Covers v)
    {w : ℕ} (hw : ∀ A ∈ F, A.support.card ≤ w) {a u : ℕ} (h : Walk F (fun _ =>
        none : Config n ρ) a u) :
    ∃ G, Pattern.empty M ∈ G ∧ RReach X Base G
      (a * jumpCost Base.card M n ρ + u * unitCost Base.card n ρ w + 2 ^ (ρ + 1)) := by
  obtain ⟨s, hs⟩ := h.reach N hX hBs hBc hw
  have hend : RSv X (Base ∪ N.inv s fun _ => none) (Pattern.empty M) (2 ^ (ρ + 1)) := by
    refine (rsv_of_local (N.bset s) fun v _ => ?_).mono subset_rfl
      (Nat.pow_le_pow_right (by norm_num) (by have := N.card_bset_le s; omega))
    obtain ⟨P, hP, hPs, hPv⟩ := N.cover_dead (s := s) (C := fun _ => none) (v := v) rfl
    exact ⟨P, mem_union_right _ hP, hPs.trans subset_union_right, hPv⟩
  obtain ⟨G, -, he, hr⟩ := hend _ subset_rfl
  exact ⟨G, he, hs.trans hr⟩

end LiftedOrdering

end Redundancy
