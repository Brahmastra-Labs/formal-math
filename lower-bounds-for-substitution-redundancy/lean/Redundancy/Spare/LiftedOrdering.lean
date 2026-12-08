import Redundancy.Spare.SpareVariablesLive
import Redundancy.Spare.LiftedOrderingWalk

/-!
# The lifted ordering principle in place

The XOR-lift of a family of faces and of the ordering principle, and its in-place extended
resolution refutation with few names (`liftedOrdering_inPlace_upperBound`). Serves
the supporting statement `PoolLowerBound` on the pool of in-place extended resolution (not in
the paper).
-/

/-! ## The lifted ordering principle with `log₂ N + O(1)` spare variables

* `xorLift F`: the XOR-lift of a family `F` on `N` names, a family on `N · 2` names: the
  variable `e` is replaced by the parity of the names `(e, 0)` and `(e, 1)`.
* **`slotSize_xorLift_of_walk`** (the simulation lemma): a walk for `F` with `2 ^ ρ` labels,
  `a` jumps and `u` unit steps that kills every label gives a slot refutation of `xorLift F`
  with `2 ρ + 3` spare names, of `a · jumpCost + u · unitCost + 2 ^ (ρ + 1)` steps.
* `opCNF n`: the ordering principle on `n` elements as a 3-CNF. One variable `pv a b` for each
  unordered pair (it says that the smaller element precedes the larger one), so totality and
  antisymmetry are built in. Clauses: `tri i j k` (no cycle `i ≺ j ≺ k ≺ i`) for distinct
  `i, j, k`; "somebody precedes `j`" as a chain with the variables `cv j 0, …, cv j n`:
  `cv j 0`, `¬cv j t ∨ (t ≺ j) ∨ cv j (t+1)`, `¬cv j n`.
* **`op_walk`**: a walk for `opCNF n` with `2 ^ ρ ≥ n + 1` labels, at most `2 · 2 ^ ρ + 2 n²`
  jumps and `n² + n + 3` unit steps. Label `m < n` says "`m` precedes every element seen so
  far"; label `n` is a scratch label. -/

namespace Redundancy

namespace LiftedOrdering

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER PoolBound

/-! ### The XOR-lift and the simulation lemma -/

/-- The two names of each variable. -/
def xorNames (N : ℕ) : Fin N × Bool ≃ Fin (N * 2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

/-- The values of the lifted variables at a corner. -/
def xorVal {N : ℕ} (v : Vertex (N * 2)) : Vertex N := fun e =>
  xor (v (xorNames N (e, false))) (v (xorNames N (e, true)))

/-- The names of the variables of a face. -/
def xorSupp {N : ℕ} (A : Pattern N) : Finset (Fin (N * 2)) :=
  A.support.biUnion fun e => {xorNames N (e, false), xorNames N (e, true)}

/-- **The XOR-lift of a face**: the faces on the names of its variables whose parities are the
values that the face fixes. -/
def xorLiftFace {N : ℕ} (A : Pattern N) : Finset (Pattern (N * 2)) :=
  (univ.filter fun w : Vertex (N * 2) => A.Covers (xorVal w)).image (Pattern.slice (xorSupp A))

/-- **The XOR-lift of a family.** -/
def xorLift {N : ℕ} (F : Finset (Pattern N)) : Finset (Pattern (N * 2)) :=
  F.biUnion xorLiftFace

theorem card_xorSupp_le {N : ℕ} (A : Pattern N) : (xorSupp A).card ≤ 2 * A.support.card := by
  exact (card_biUnion_le_card_mul _ _ _ fun e _ => card_le_two).trans (Nat.mul_comm _ _).le

theorem card_xorLift_le {N : ℕ} {F : Finset (Pattern N)} {w : ℕ}
    (hw : ∀ A ∈ F, A.support.card ≤ w) : (xorLift F).card ≤ F.card * 2 ^ (2 * w) := by
  refine card_biUnion_le_card_mul _ _ _ fun A hA => ?_
  exact (DelEasy.card_image_slice_le _ _).trans (Nat.pow_le_pow_right (by norm_num)
    ((card_xorSupp_le A).trans (Nat.mul_le_mul_left 2 (hw A hA))))

/-- The spare variables: two banks of `ρ` and three temporaries, as the last `2 ρ + 3` names. -/
def regEquiv (ρ : ℕ) : (Bool × Fin ρ) ⊕ Fin 3 ≃ Fin (2 * ρ + 3) :=
  (Equiv.sumCongr ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl (Fin 3))).trans finSumFinEquiv

/-- The naming of the lift in the `(N · 2 + (2 ρ + 3))`-cube. -/
def liftNames (N ρ : ℕ) : Names N ρ (N * 2 + (2 * ρ + 3)) where
  nm := ((Equiv.sumCongr (xorNames N) (regEquiv ρ)).trans finSumFinEquiv).toEmbedding

theorem liftNames_y (N ρ : ℕ) (e : Fin N) (c : Bool) :
    (liftNames N ρ).y e c = cubeEmb (Nat.le_add_right _ _) (xorNames N (e, c)) := by
  simp [Names.y, liftNames, cubeEmb]
  rfl

theorem liftNames_reg_mem (N ρ : ℕ) (q : (Bool × Fin ρ) ⊕ Fin 3) :
    (liftNames N ρ).nm (.inr q) ∈ spareNames (N * 2) (2 * ρ + 3) := by
  unfold spareNames baseNames
  rw [mem_compl, mem_image]
  rintro ⟨j, -, h⟩
  have := congrArg Fin.val h
  simp [liftNames, cubeEmb] at this
  omega

theorem jumpCost_mono {c c' : ℕ} (h : c ≤ c') (M n ρ : ℕ) :
    jumpCost c M n ρ ≤ jumpCost c' M n ρ := by
  unfold jumpCost
  gcongr

theorem unitCost_mono {c c' : ℕ} (h : c ≤ c') (n ρ w : ℕ) :
    unitCost c n ρ w ≤ unitCost c' n ρ w := by
  unfold unitCost
  gcongr

/-- **The simulation lemma.** A walk for `F` with `2 ^ ρ` labels that kills every label gives
an in-place ER refutation of the XOR-lift of `F` that defines only `2 ρ + 3` spare names. -/
theorem slotSize_xorLift_of_walk {N ρ w a u : ℕ} {F : Finset (Pattern N)}
    (hw : ∀ A ∈ F, A.support.card ≤ w) (h : Walk F (fun _ => none : Config N ρ) a u) :
    SlotSize (xorLift F) (2 * ρ + 3)
      (a * jumpCost (xorLift F).card (N * 2 + (2 * ρ + 3)) N ρ +
        u * unitCost (xorLift F).card N ρ w + 2 ^ (ρ + 1)) := by
  set Base := (xorLift F).image (Pattern.lift (cubeEmb (Nat.le_add_right (N * 2) (2 * ρ + 3))))
    with hBase
  have hcard : Base.card ≤ (xorLift F).card := card_image_le
  have hBs : ∀ P ∈ Base, ∀ i ∈ P.support, (liftNames N ρ).IsY i := by
    intro P hP i hi
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP
    obtain ⟨A, -, hQ⟩ := mem_biUnion.mp hQ
    obtain ⟨w', -, rfl⟩ := mem_image.mp hQ
    rw [support_lift, Pattern.slice_support] at hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨e, -, hx⟩ := mem_biUnion.mp hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨e, false, (liftNames_y N ρ e false).symm⟩
    · exact ⟨e, true, (liftNames_y N ρ e true).symm⟩
  have hBc : ∀ A ∈ F, ∀ v, A.Covers ((liftNames N ρ).xval v) →
      ∃ P ∈ Base, P.support ⊆ (liftNames N ρ).ysupp A ∧ P.Covers v := by
    intro A hA v hv
    set v0 : Vertex (N * 2) := fun i => v (cubeEmb (Nat.le_add_right _ _) i) with hv0
    have hval : (liftNames N ρ).xval v = xorVal v0 := by
      funext e
      simp only [Names.xval, xorVal, liftNames_y, hv0]
    refine ⟨(Pattern.slice (xorSupp A) v0).lift (cubeEmb (Nat.le_add_right _ _)),
      mem_image_of_mem _ (mem_biUnion.mpr ⟨A, hA, mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ _, hval ▸ hv⟩)⟩), ?_, ?_⟩
    · rw [support_lift, Pattern.slice_support]
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
      refine mem_biUnion.mpr ⟨e, he, (liftNames N ρ).mem_ypair.mpr ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (liftNames_y N ρ e false).symm
      · exact Or.inr (liftNames_y N ρ e true).symm
    · rw [Pattern.lift_covers]
      exact (Pattern.slice_covers_iff _ _ _).mpr fun _ _ => rfl
  obtain ⟨G, he, j, hj, hrun⟩ := h.refute (X := spareNames (N * 2) (2 * ρ + 3))
    (liftNames N ρ) (liftNames_reg_mem N ρ) hBs hBc hw
  refine ⟨G, j, hrun, he, hj.trans ?_⟩
  have h1 := jumpCost_mono hcard (N * 2 + (2 * ρ + 3)) N ρ
  have h2 := unitCost_mono hcard N ρ w
  gcongr

/-! ### Numbered labels -/

/-- The labels, numbered `0, …, 2 ^ ρ − 1`. -/
def labNum (ρ : ℕ) : (Fin ρ → Bool) ≃ Fin (2 ^ ρ) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The number of a label. -/
def num {ρ : ℕ} (l : Fin ρ → Bool) : ℕ := (labNum ρ l).val

theorem num_lt {ρ : ℕ} (l : Fin ρ → Bool) : num l < 2 ^ ρ := (labNum ρ l).isLt

/-- The label with a given number. -/
def lbl {ρ : ℕ} (m : ℕ) : Fin ρ → Bool :=
  if h : m < 2 ^ ρ then (labNum ρ).symm ⟨m, h⟩ else fun _ => false

theorem num_lbl {ρ m : ℕ} (h : m < 2 ^ ρ) : num (lbl m : Fin ρ → Bool) = m := by
  unfold num lbl
  rw [dif_pos h, Equiv.apply_symm_apply]

theorem eq_lbl_iff {ρ m : ℕ} (h : m < 2 ^ ρ) {l : Fin ρ → Bool} : l = lbl m ↔ num l = m := by
  constructor
  · rintro rfl
    exact num_lbl h
  · intro hl
    unfold lbl
    rw [dif_pos h, Equiv.eq_symm_apply]
    exact Fin.ext hl

/-- A jump between numbered labels. -/
theorem Walk.jumpNum {N ρ : ℕ} {F : Finset (Pattern N)} {Cf Cf' : ℕ → Option (Pattern N)}
    {a u mj mb : ℕ} (hj : mj < 2 ^ ρ) (hb : mb < 2 ^ ρ) (x : Fin N) (β : Bool)
    (h : Walk F (fun l : Fin ρ → Bool => Cf (num l)) a u)
    (hstep : ∀ m v D, m < 2 ^ ρ → Cf m = some D → (x, !v) ∈ D.fixed ∨
      ∃ D', Cf' (if m = mj ∧ v = β then mb else m) = some D' ∧
        D'.fixed ⊆ insert (x, v) D.fixed) :
    Walk F (fun l : Fin ρ → Bool => Cf' (num l)) (a + 1) u := by
  refine Walk.jump (lbl mj) (lbl mb) x β h fun l v D hD => ?_
  rcases hstep (num l) v D (num_lt l) hD with h | ⟨D', hD', hs⟩
  · exact Or.inl h
  · refine Or.inr ⟨D', ?_, hs⟩
    show Cf' (num (jumpTo (lbl mj) (lbl mb) β l v)) = some D'
    unfold jumpTo
    by_cases hc : num l = mj ∧ v = β
    · rw [if_pos hc] at hD'
      rw [if_pos ⟨(eq_lbl_iff hj).mpr hc.1, hc.2⟩, num_lbl hb]
      exact hD'
    · rw [if_neg hc] at hD'
      rw [if_neg fun h => hc ⟨(eq_lbl_iff hj).mp h.1, h.2⟩]
      exact hD'

/-- A unit step between numbered labels. -/
theorem Walk.unitNum {N ρ : ℕ} {F : Finset (Pattern N)} {Cf Cf' : ℕ → Option (Pattern N)}
    {a u : ℕ} (h : Walk F (fun l : Fin ρ → Bool => Cf (num l)) a u)
    (hstep : ∀ m D, m < 2 ^ ρ → Cf m = some D → (∃ A ∈ F, A.fixed ⊆ D.fixed) ∨
      ∃ D', Cf' m = some D' ∧ ∀ e b, (e, b) ∈ D'.fixed → (e, b) ∈ D.fixed ∨
        ∃ A ∈ F, (e, !b) ∈ A.fixed ∧ ∀ q ∈ A.fixed, q ≠ (e, !b) → q ∈ D.fixed) :
    Walk F (fun l : Fin ρ → Bool => Cf' (num l)) a (u + 1) :=
  Walk.unit h fun l D hD => hstep (num l) D (num_lt l) hD

/-! ### The ordering principle -/

variable {n : ℕ}

/-- The variables: one for each unordered pair of elements, and `n + 1` chain variables for
each element. -/
abbrev OPVar (n : ℕ) := Sym2 (Fin n) ⊕ (Fin n × Fin (n + 1))

/-- The number of variables of the ordering principle on `n` elements. -/
def opN (n : ℕ) : ℕ := Fintype.card (OPVar n)

/-- A numbering of the variables. -/
noncomputable def opE (n : ℕ) : OPVar n ≃ Fin (opN n) := Fintype.equivFin _

/-- The variable of the pair `{a, b}`: true when the smaller of the two precedes the larger. -/
noncomputable def pv (a b : Fin n) : Fin (opN n) := opE n (.inl s(a, b))

/-- The chain variable `t` of the element `j`. -/
noncomputable def cv (j : Fin n) (t : Fin (n + 1)) : Fin (opN n) := opE n (.inr (j, t))

/-- The assignment "`a` precedes `b`". -/
noncomputable def prec (a b : Fin n) : Fin (opN n) × Bool := (pv a b, decide (a < b))

theorem pv_eq_pv {a b c d : Fin n} : pv a b = pv c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp [pv]

theorem pv_comm (a b : Fin n) : pv a b = pv b a := pv_eq_pv.mpr (Or.inr ⟨rfl, rfl⟩)

theorem cv_eq_cv {j j' : Fin n} {t t' : Fin (n + 1)} : cv j t = cv j' t' ↔ j = j' ∧ t = t' := by
  simp [cv]

theorem pv_ne_cv {a b j : Fin n} {t : Fin (n + 1)} : pv a b ≠ cv j t := by
  simp [pv, cv]

theorem cv_ne_pv {a b j : Fin n} {t : Fin (n + 1)} : cv j t ≠ pv a b := by
  simp [pv, cv]

theorem prec_of_lt {a b : Fin n} (h : a < b) : prec a b = (pv a b, true) := by
  simp [prec, h]

theorem prec_of_gt {a b : Fin n} (h : b < a) : prec a b = (pv b a, false) := by
  simp [prec, pv_comm a b, h.asymm]

theorem prec_flip {a b : Fin n} (h : a ≠ b) : (pv a b, !decide (a < b)) = prec b a := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [prec_of_gt h']
    simp [h']
  · rw [prec_of_lt h', pv_comm]
    simp [h'.asymm]

/-- The face with a given set of fixed pairs (the whole cube if the set is inconsistent; it is
consistent in every use below). -/
def litFace {N : ℕ} (S : Finset (Fin N × Bool)) : Pattern N :=
  if h : ∀ i : Fin N, ¬ ((i, true) ∈ S ∧ (i, false) ∈ S) then ⟨S, h⟩ else Pattern.empty N

theorem litFace_fixed {N : ℕ} {S : Finset (Fin N × Bool)}
    (h : ∀ i : Fin N, ¬ ((i, true) ∈ S ∧ (i, false) ∈ S)) : (litFace S).fixed = S := by
  unfold litFace
  rw [dif_pos h]

/-- The clause "not `i ≺ j ≺ k ≺ i`" (transitivity, with totality built in). -/
noncomputable def tri (i j k : Fin n) : Pattern (opN n) :=
  litFace {prec i j, prec j k, prec k i}

theorem tri_fixed {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (tri i j k).fixed = {prec i j, prec j k, prec k i} := by
  refine litFace_fixed fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  have := hij.symm
  have := hjk.symm
  have := hik.symm
  simp only [mem_insert, mem_singleton, prec, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    simp_all [pv_eq_pv]

/-- The unit clause `cv j 0`. -/
noncomputable def chainStart (j : Fin n) : Pattern (opN n) := litFace {(cv j 0, false)}

/-- The clause `¬cv j t ∨ (t ≺ j) ∨ cv j (t + 1)` (without the middle literal when `t = j`). -/
noncomputable def chainStep (j t : Fin n) : Pattern (opN n) :=
  litFace (insert (cv j t.castSucc, true) (insert (cv j t.succ, false)
    (if t = j then ∅ else {prec j t})))

/-- The unit clause `¬cv j n`. -/
noncomputable def chainEnd (j : Fin n) : Pattern (opN n) := litFace {(cv j (Fin.last n), true)}

theorem chainStart_fixed (j : Fin n) : (chainStart j).fixed = {(cv j 0, false)} :=
  litFace_fixed fun x hx => by simp at hx

theorem chainEnd_fixed (j : Fin n) : (chainEnd j).fixed = {(cv j (Fin.last n), true)} :=
  litFace_fixed fun x hx => by simp at hx

theorem chainStep_fixed (j t : Fin n) : (chainStep j t).fixed =
    insert (cv j t.castSucc, true) (insert (cv j t.succ, false)
      (if t = j then ∅ else {prec j t})) := by
  refine litFace_fixed fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  have hne : t.castSucc ≠ t.succ := (Fin.castSucc_lt_succ).ne
  have hR : ∀ b, (x, b) ∈ (if t = j then (∅ : Finset (Fin (opN n) × Bool)) else {prec j t}) →
      x = pv j t ∧ b = decide (j < t) := by
    intro b hb
    split_ifs at hb
    · simp at hb
    · rw [mem_singleton, prec, Prod.mk.injEq] at hb
      exact hb
  rcases mem_insert.mp h1 with h1 | h1
  · have hx : x = cv j t.castSucc := (Prod.mk.inj h1).1
    rcases mem_insert.mp h2 with h2 | h2
    · exact absurd (Prod.mk.inj h2).2 (by simp)
    · rcases mem_insert.mp h2 with h2 | h2
      · have h3 := (Prod.mk.inj h2).1
        rw [hx, cv_eq_cv] at h3
        exact hne h3.2
      · have h3 := (hR _ h2).1
        rw [hx] at h3
        exact cv_ne_pv h3
  · rcases mem_insert.mp h1 with h1 | h1
    · exact absurd (Prod.mk.inj h1).2 (by simp)
    · obtain ⟨hx, hb⟩ := hR _ h1
      rcases mem_insert.mp h2 with h2 | h2
      · exact absurd (Prod.mk.inj h2).2 (by simp)
      · rcases mem_insert.mp h2 with h2 | h2
        · have h3 := (Prod.mk.inj h2).1
          rw [hx] at h3
          exact pv_ne_cv h3
        · have h3 := (hR _ h2).2
          rw [← h3] at hb
          cases hb

/-- **The ordering principle on `n` elements as a 3-CNF.** -/
noncomputable def opCNF (n : ℕ) : Finset (Pattern (opN n)) :=
  ((univ.filter fun p : Fin n × Fin n × Fin n =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2).image fun p => tri p.1 p.2.1 p.2.2) ∪
    (univ.image chainStart ∪ ((univ : Finset (Fin n × Fin n)).image fun p => chainStep p.1 p.2) ∪
      univ.image chainEnd)

theorem tri_mem {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tri i j k ∈ opCNF n :=
  mem_union_left _ (mem_image.mpr ⟨(i, j, k), mem_filter.mpr ⟨mem_univ _, hij, hjk, hik⟩, rfl⟩)

theorem chainStart_mem (j : Fin n) : chainStart j ∈ opCNF n :=
  mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))

theorem chainStep_mem (j t : Fin n) : chainStep j t ∈ opCNF n :=
  mem_union_right _ (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨(j, t), mem_univ _, rfl⟩)))

theorem chainEnd_mem (j : Fin n) : chainEnd j ∈ opCNF n :=
  mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

/-- Every clause has at most three variables. -/
theorem opCNF_width : ∀ A ∈ opCNF n, A.support.card ≤ 3 := by
  intro A hA
  refine (A.support_card_le_width).trans ?_
  unfold Pattern.width
  rcases mem_union.mp hA with hA | hA
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hp
    rw [tri_fixed h1 h2 h3]
    exact card_le_three
  · rcases mem_union.mp hA with hA | hA
    · rcases mem_union.mp hA with hA | hA
      · obtain ⟨j, -, rfl⟩ := mem_image.mp hA
        rw [chainStart_fixed]
        simp
      · obtain ⟨p, -, rfl⟩ := mem_image.mp hA
        rw [chainStep_fixed]
        split_ifs
        · exact (card_le_two).trans (by norm_num)
        · exact card_le_three
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hA
      rw [chainEnd_fixed]
      simp

theorem card_opCNF_le (n : ℕ) : (opCNF n).card ≤ (n + 1) ^ 3 := by
  have h1 : ((univ.filter fun p : Fin n × Fin n × Fin n =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2).image fun p => tri p.1 p.2.1 p.2.2).card ≤
      n * (n * n) := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simp
  have h2 : ((univ : Finset (Fin n)).image chainStart).card ≤ n := by
    simpa using card_image_le (s := (univ : Finset (Fin n))) (f := chainStart)
  have h3 : (((univ : Finset (Fin n × Fin n)).image fun p => chainStep p.1 p.2)).card ≤ n * n := by
    simpa using card_image_le (s := (univ : Finset (Fin n × Fin n)))
      (f := fun p => chainStep p.1 p.2)
  have h4 : ((univ : Finset (Fin n)).image chainEnd).card ≤ n := by
    simpa using card_image_le (s := (univ : Finset (Fin n))) (f := chainEnd)
  unfold opCNF
  have e1 := card_union_le ((univ.filter fun p : Fin n × Fin n × Fin n =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2).image fun p => tri p.1 p.2.1 p.2.2)
    (univ.image chainStart ∪ ((univ : Finset (Fin n × Fin n)).image fun p => chainStep p.1 p.2) ∪
      univ.image chainEnd)
  have e2 := card_union_le
    (univ.image chainStart ∪ ((univ : Finset (Fin n × Fin n)).image fun p => chainStep p.1 p.2))
    ((univ : Finset (Fin n)).image chainEnd)
  have e3 := card_union_le ((univ : Finset (Fin n)).image chainStart)
    ((univ : Finset (Fin n × Fin n)).image fun p => chainStep p.1 p.2)
  have e4 : n * (n * n) + n + n * n + n ≤ (n + 1) ^ 3 := by nlinarith [Nat.zero_le n]
  omega

/-! ### What the labels know -/

/-- The corner "smaller rank precedes": the pair variable `{a, b}` is true when the smaller
element has the smaller rank; every chain variable is true. -/
noncomputable def wr (r : Fin n → ℕ) : Vertex (opN n) := fun x =>
  Sum.elim (Sym2.lift ⟨fun a b => decide (r (min a b) < r (max a b)), fun a b => by
    dsimp only
    rw [min_comm, max_comm]⟩) (fun _ => true) ((opE n).symm x)

theorem wr_cv (r : Fin n → ℕ) (j : Fin n) (t : Fin (n + 1)) : wr r (cv j t) = true := by
  simp [wr, cv]

theorem wr_pv (r : Fin n → ℕ) (a b : Fin n) :
    wr r (pv a b) = decide (r (min a b) < r (max a b)) := by
  simp [wr, pv]

theorem wr_prec {r : Fin n → ℕ} {a b : Fin n} (hab : a ≠ b) (h : r a < r b) :
    wr r (pv a b) = decide (a < b) := by
  rw [wr_pv]
  rcases lt_or_gt_of_ne hab with h' | h'
  · rw [min_eq_left h'.le, max_eq_right h'.le]
    simp [h, h']
  · rw [min_eq_right h'.le, max_eq_left h'.le]
    simp [not_lt.mpr h.le, not_lt.mpr h'.le]

/-- `m` first. -/
def r1 (m : Fin n) : Fin n → ℕ := fun a => if a = m then 0 else 1

/-- `i` first, then `m`. -/
def r2 (i m : Fin n) : Fin n → ℕ := fun a => if a = i then 0 else if a = m then 1 else 2

theorem wr1 {m k : Fin n} (h : m ≠ k) : wr (r1 m) (pv m k) = decide (m < k) :=
  wr_prec h (by simp [r1, h.symm])

theorem wr2a {i m : Fin n} (h : i ≠ m) : wr (r2 i m) (pv i m) = decide (i < m) :=
  wr_prec h (by simp [r2, h.symm])

theorem wr2b {i m k : Fin n} (hmi : m ≠ i) (hki : k ≠ i) (hkm : k ≠ m) :
    wr (r2 i m) (pv m k) = decide (m < k) :=
  wr_prec hkm.symm (by simp [r2, hmi, hki, hkm])

/-- The pair variables of `m` with the elements below `i`. -/
noncomputable def opU (i : ℕ) (m : Fin n) : Finset (Fin (opN n)) :=
  (univ.filter fun k : Fin n => k.val < i ∧ k ≠ m).image (pv m)

/-- The first `t` chain variables of `m`. -/
noncomputable def opCH (m : Fin n) (t : ℕ) : Finset (Fin (opN n)) :=
  (univ.filter fun t' : Fin (n + 1) => t'.val < t).image (cv m)

/-- What the label `m` knows: `m` precedes every other element below `i`, and the first `t`
chain variables of `m` are true. -/
noncomputable def opD (i t : ℕ) (m : Fin n) : Pattern (opN n) :=
  Pattern.slice (opU i m ∪ opCH m t) (wr (r1 m))

/-- What the scratch label knows after the jump: `ie` precedes `m`, and `m` precedes every
other element below `ie`. -/
noncomputable def opDσ (m ie : Fin n) : Pattern (opN n) :=
  Pattern.slice (insert (pv m ie) (opU ie.val m)) (wr (r2 ie m))

theorem prec_mem_opD {i t : ℕ} {m k : Fin n} (hk : k.val < i) (hkm : k ≠ m) :
    prec m k ∈ (opD i t m).fixed := by
  rw [prec, opD, Pattern.mem_slice_fixed]
  exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hk, hkm⟩)),
    wr1 hkm.symm⟩

theorem cv_mem_opD {i t : ℕ} {m : Fin n} {t' : Fin (n + 1)} (h : t'.val < t) :
    (cv m t', true) ∈ (opD i t m).fixed := by
  rw [opD, Pattern.mem_slice_fixed]
  exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩)), wr_cv _ _ _⟩

theorem opD_cases {i t : ℕ} {m : Fin n} {e : Fin (opN n)} {b : Bool}
    (he : (e, b) ∈ (opD i t m).fixed) :
    (∃ k : Fin n, k.val < i ∧ k ≠ m ∧ (e, b) = prec m k) ∨
      ∃ t' : Fin (n + 1), t'.val < t ∧ (e, b) = (cv m t', true) := by
  rw [opD, Pattern.mem_slice_fixed] at he
  obtain ⟨he, rfl⟩ := he
  rcases mem_union.mp he with he | he
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp he
    obtain ⟨-, hk, hkm⟩ := mem_filter.mp hk
    exact Or.inl ⟨k, hk, hkm, by rw [prec, wr1 hkm.symm]⟩
  · obtain ⟨t', ht', rfl⟩ := mem_image.mp he
    exact Or.inr ⟨t', (mem_filter.mp ht').2, by rw [wr_cv]⟩

theorem precie_mem_opDσ {m ie : Fin n} (hne : m ≠ ie) : prec ie m ∈ (opDσ m ie).fixed := by
  rw [prec, opDσ, Pattern.mem_slice_fixed]
  exact ⟨by rw [pv_comm]; exact mem_insert_self _ _, wr2a hne.symm⟩

theorem precm_mem_opDσ {m ie k : Fin n} (hne : m ≠ ie) (hk : k.val < ie.val) (hkm : k ≠ m) :
    prec m k ∈ (opDσ m ie).fixed := by
  rw [prec, opDσ, Pattern.mem_slice_fixed]
  refine ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hk, hkm⟩)),
    wr2b hne ?_ hkm⟩
  intro h
  rw [h] at hk
  exact lt_irrefl _ hk

theorem opDσ_cases {m ie : Fin n} (hne : m ≠ ie) {e : Fin (opN n)} {b : Bool}
    (he : (e, b) ∈ (opDσ m ie).fixed) :
    (e, b) = prec ie m ∨ ∃ k : Fin n, k.val < ie.val ∧ k ≠ m ∧ (e, b) = prec m k := by
  rw [opDσ, Pattern.mem_slice_fixed] at he
  obtain ⟨he, rfl⟩ := he
  rcases mem_insert.mp he with rfl | he
  · left
    rw [pv_comm m ie, wr2a hne.symm, prec]
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp he
    obtain ⟨-, hk, hkm⟩ := mem_filter.mp hk
    refine Or.inr ⟨k, hk, hkm, ?_⟩
    rw [prec, wr2b hne ?_ hkm]
    intro h
    rw [h] at hk
    exact lt_irrefl _ hk

/-! ### The configurations -/

/-- A configuration given on the element labels. -/
def onElt {α : Type} (f : Fin n → Option α) (ℓ : ℕ) : Option α :=
  if h : ℓ < n then f ⟨ℓ, h⟩ else none

theorem onElt_val {α : Type} (f : Fin n → Option α) (m : Fin n) : onElt f m.val = f m := by
  unfold onElt
  rw [dif_pos m.isLt]

theorem onElt_some {α : Type} {f : Fin n → Option α} {ℓ : ℕ} {a : α} (h : onElt f ℓ = some a) :
    ∃ m : Fin n, m.val = ℓ ∧ f m = some a := by
  unfold onElt at h
  by_cases hl : ℓ < n
  · rw [dif_pos hl] at h
    exact ⟨⟨ℓ, hl⟩, rfl, h⟩
  · rw [dif_neg hl] at h
    cases h

/-- The level known at the label `m` while the element `i` is added and the labels below `m₀`
have been treated. -/
def opLev (i m₀ : ℕ) (m : Fin n) : ℕ := if m.val < m₀ ∨ m.val = i then i + 1 else i

/-- The configuration while the element `i` is added: the labels below `m₀` have been
treated; `li` says whether the label `i` is live; `σc` is the content of the scratch label. -/
noncomputable def opT (i m₀ : ℕ) (li : Bool) (σc : Option (Pattern (opN n))) :
    ℕ → Option (Pattern (opN n)) := fun ℓ =>
  if ℓ = n then σc else onElt (fun m : Fin n =>
    if m.val < i ∨ (m.val = i ∧ li = true) then some (opD (opLev i m₀ m) 0 m) else none) ℓ

theorem opT_sigma (i m₀ : ℕ) (li : Bool) (σc : Option (Pattern (opN n))) :
    opT i m₀ li σc n = σc := by
  unfold opT
  rw [if_pos rfl]

theorem opT_elt (i m₀ : ℕ) (li : Bool) (σc : Option (Pattern (opN n))) (m : Fin n) :
    opT i m₀ li σc m.val =
      if m.val < i ∨ (m.val = i ∧ li = true) then some (opD (opLev i m₀ m) 0 m) else none := by
  unfold opT
  rw [if_neg m.isLt.ne, onElt_val]

theorem opT_some {i m₀ : ℕ} {li : Bool} {σc : Option (Pattern (opN n))} {ℓ : ℕ}
    {D : Pattern (opN n)} (h : opT i m₀ li σc ℓ = some D) :
    (ℓ = n ∧ σc = some D) ∨ ∃ m : Fin n, m.val = ℓ ∧ (m.val < i ∨ (m.val = i ∧ li = true)) ∧
      D = opD (opLev i m₀ m) 0 m := by
  unfold opT at h
  by_cases hl : ℓ = n
  · rw [if_pos hl] at h
    exact Or.inl ⟨hl, h⟩
  · rw [if_neg hl] at h
    obtain ⟨m, hm, h⟩ := onElt_some h
    by_cases hc : m.val < i ∨ (m.val = i ∧ li = true)
    · rw [if_pos hc] at h
      exact Or.inr ⟨m, hm, hc, (Option.some.inj h).symm⟩
    · rw [if_neg hc] at h
      cases h

/-- **Adding the element `ie` at the label `m`**: two jumps and one unit step. -/
theorem op_stage_step {ρ : ℕ} (hρ : n + 1 ≤ 2 ^ ρ) {m ie : Fin n} (hm : m < ie) {a u : ℕ}
    {li : Bool}
    (h : Walk (opCNF n) (fun l : Fin ρ → Bool => opT ie.val m.val li none (num l)) a u) :
    Walk (opCNF n) (fun l : Fin ρ → Bool => opT ie.val (m.val + 1) true none (num l))
      (a + 2) (u + 1) := by
  have hne : m ≠ ie := hm.ne
  have hmv : m.val < ie.val := hm
  have hσ : n < 2 ^ ρ := by omega
  have hn := m.isLt
  have hien := ie.isLt
  -- the jump out of `m` when `ie` precedes `m`
  have hA : Walk (opCNF n) (fun l : Fin ρ → Bool =>
      opT ie.val (m.val + 1) li (some (opDσ m ie)) (num l)) (a + 1) u := by
    refine Walk.jumpNum (Cf := opT ie.val m.val li none)
      (Cf' := opT ie.val (m.val + 1) li (some (opDσ m ie))) (mj := m.val) (mb := n)
      (by omega) hσ (pv m ie) false h ?_
    intro ℓ v D _ hD
    right
    rcases opT_some hD with ⟨-, hc⟩ | ⟨m', hm', hlive, rfl⟩
    · cases hc
    · subst hm'
      by_cases hc : m'.val = m.val ∧ v = false
      · obtain rfl : m' = m := Fin.ext hc.1
        rw [if_pos hc, opT_sigma, hc.2]
        refine ⟨_, rfl, ?_⟩
        have hlev : opLev ie.val m'.val m' = ie.val := by
          unfold opLev
          rw [if_neg (by omega)]
        rw [hlev]
        rintro ⟨e, b⟩ he
        rcases opDσ_cases hne he with h1 | ⟨k, hk, hkm, h1⟩
        · rw [h1, prec_of_gt hm]
          exact mem_insert_self _ _
        · rw [h1]
          exact mem_insert_of_mem (prec_mem_opD hk hkm)
      · rw [if_neg hc, opT_elt, if_pos hlive]
        refine ⟨_, rfl, ?_⟩
        by_cases hmm : m'.val = m.val
        · obtain rfl : m' = m := Fin.ext hmm
          have hv : v = true := by
            cases v
            · exact absurd ⟨rfl, rfl⟩ hc
            · rfl
          have hlev : opLev ie.val m'.val m' = ie.val := by
            unfold opLev
            rw [if_neg (by omega)]
          have hlev' : opLev ie.val (m'.val + 1) m' = ie.val + 1 := by
            unfold opLev
            rw [if_pos (by omega)]
          rw [hlev, hlev', hv]
          rintro ⟨e, b⟩ he
          rcases opD_cases he with ⟨k, hk, hkm, h1⟩ | ⟨t', ht', -⟩
          · by_cases hki : k.val = ie.val
            · obtain rfl : k = ie := Fin.ext hki
              rw [h1, prec_of_lt hm]
              exact mem_insert_self _ _
            · rw [h1]
              exact mem_insert_of_mem (prec_mem_opD (by omega) hkm)
          · omega
        · have hlev : opLev ie.val (m.val + 1) m' = opLev ie.val m.val m' := by
            unfold opLev
            split_ifs <;> first | rfl | omega
          rw [hlev]
          exact subset_insert _ _
  -- the scratch label learns that `ie` precedes everything below
  have hB : Walk (opCNF n) (fun l : Fin ρ → Bool =>
      opT ie.val (m.val + 1) li (some (opD (ie.val + 1) 0 ie)) (num l)) (a + 1) (u + 1) := by
    refine Walk.unitNum (Cf := opT ie.val (m.val + 1) li (some (opDσ m ie)))
      (Cf' := opT ie.val (m.val + 1) li (some (opD (ie.val + 1) 0 ie))) hA ?_
    intro ℓ D _ hD
    right
    rcases opT_some hD with ⟨hℓ, hc⟩ | ⟨m', hm', hlive, rfl⟩
    · obtain rfl := Option.some.inj hc
      subst hℓ
      refine ⟨_, opT_sigma _ _ _ _, ?_⟩
      intro e b he
      rcases opD_cases he with ⟨k, hk, hkie, h1⟩ | ⟨t', ht', -⟩
      · have hki : k.val < ie.val := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
          · exact h
          · exact absurd (Fin.ext h) hkie
        by_cases hkm : k = m
        · left
          rw [h1, hkm]
          exact precie_mem_opDσ hne
        · right
          rw [prec, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          refine ⟨tri ie m k, tri_mem hne.symm (Ne.symm hkm) (Ne.symm hkie), ?_, ?_⟩
          · rw [tri_fixed hne.symm (Ne.symm hkm) (Ne.symm hkie), prec_flip (Ne.symm hkie)]
            simp
          · intro q hq hqne
            rw [tri_fixed hne.symm (Ne.symm hkm) (Ne.symm hkie)] at hq
            simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · exact precie_mem_opDσ hne
            · exact precm_mem_opDσ hne hki hkm
            · exact absurd (prec_flip (Ne.symm hkie)).symm hqne
      · omega
    · subst hm'
      refine ⟨_, ?_, fun e b he => Or.inl he⟩
      rw [opT_elt, if_pos hlive]
  -- the scratch label moves to the label `ie`
  refine Walk.jumpNum (Cf := opT ie.val (m.val + 1) li (some (opD (ie.val + 1) 0 ie)))
    (Cf' := opT ie.val (m.val + 1) true none) (mj := n) (mb := ie.val) hσ (by omega)
    (pv ie m) false hB ?_
  intro ℓ v D _ hD
  rcases opT_some hD with ⟨hℓ, hc⟩ | ⟨m', hm', hlive, rfl⟩
  · obtain rfl := Option.some.inj hc
    subst hℓ
    cases v
    · right
      rw [if_pos ⟨rfl, rfl⟩, opT_elt, if_pos (Or.inr ⟨rfl, rfl⟩)]
      have hlev : opLev ie.val (m.val + 1) ie = ie.val + 1 := by
        unfold opLev
        rw [if_pos (Or.inr rfl)]
      rw [hlev]
      exact ⟨_, rfl, subset_insert _ _⟩
    · left
      have h1 := prec_mem_opD (i := ie.val + 1) (t := 0) (m := ie) (k := m) (by omega) hne
      rw [prec_of_gt hm, pv_comm] at h1
      exact h1
  · subst hm'
    right
    have hnσ : ¬ (m'.val = n ∧ v = false) := fun h => m'.isLt.ne h.1
    rw [if_neg hnσ, opT_elt, if_pos (by
      rcases hlive with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, rfl⟩)]
    exact ⟨_, rfl, subset_insert _ _⟩

/-- The element `i` is added: from every label below `i` live to every label below `i + 1`
live. -/
theorem op_stage {ρ : ℕ} (hρ : n + 1 ≤ 2 ^ ρ) {i : ℕ} (hi : i < n) {a u : ℕ}
    (h : Walk (opCNF n) (fun l : Fin ρ → Bool => opT i 0 false none (num l)) a u) :
    ∀ m₀ ≤ i, Walk (opCNF n) (fun l : Fin ρ → Bool => opT i m₀ (decide (0 < m₀)) none (num l))
      (a + 2 * m₀) (u + m₀) := by
  intro m₀
  induction m₀ with
  | zero => exact fun _ => by simpa using h
  | succ m₀ ih =>
    intro hm
    have h1 := op_stage_step hρ (m := ⟨m₀, by omega⟩) (ie := ⟨i, hi⟩) (Nat.lt_of_succ_le hm)
      (ih (by omega))
    have e1 : decide (0 < m₀ + 1) = true := by simp
    rw [e1, show a + 2 * (m₀ + 1) = a + 2 * m₀ + 2 by ring, ← Nat.add_assoc]
    exact h1

theorem opT_next (i : ℕ) :
    opT (n := n) i i true none = opT (i + 1) 0 false none := by
  funext ℓ
  unfold opT onElt opLev
  by_cases hℓ : ℓ = n
  · rw [if_pos hℓ, if_pos hℓ]
  · rw [if_neg hℓ, if_neg hℓ]
    by_cases hl : ℓ < n
    · rw [dif_pos hl, dif_pos hl]
      simp only [Bool.false_eq_true, and_false, or_false, and_true, Nat.not_lt_zero, false_or]
      split_ifs <;> first | rfl | omega
    · rw [dif_neg hl, dif_neg hl]

/-- All the elements are added. -/
theorem op_stages {ρ : ℕ} (hρ : n + 1 ≤ 2 ^ ρ) {a u : ℕ}
    (h : Walk (opCNF n) (fun l : Fin ρ → Bool => opT 1 0 false none (num l)) a u) :
    ∀ i, 1 ≤ i → i ≤ n → ∃ a' u', a' ≤ a + 2 * i ^ 2 ∧ u' ≤ u + i ^ 2 ∧
      Walk (opCNF n) (fun l : Fin ρ → Bool => opT i 0 false none (num l)) a' u' := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => ⟨a, u, by omega, by omega, h⟩
  | succ i hi ih =>
    intro hin
    obtain ⟨a', u', ha, hu, hw⟩ := ih (by omega)
    have h1 := op_stage hρ (by omega : i < n) hw i le_rfl
    have e1 : decide (0 < i) = true := decide_eq_true (by omega)
    rw [e1, opT_next i] at h1
    have e2 : (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 := by ring
    exact ⟨_, _, by omega, by omega, h1⟩

/-! ### The start: every label but `0` is emptied -/

/-- The configuration while the labels are collected: the label `m₀` holds `c`, the labels
`0` and above `m₀` know nothing, the others are dead. -/
noncomputable def opK (m₀ : ℕ) (c : Option (Pattern (opN n))) : ℕ → Option (Pattern (opN n)) :=
  fun ℓ => if ℓ = m₀ then c else if ℓ = 0 ∨ m₀ < ℓ then some (Pattern.empty _) else none

theorem opK_self (m₀ : ℕ) (c : Option (Pattern (opN n))) : opK m₀ c m₀ = c := by
  unfold opK
  rw [if_pos rfl]

theorem opK_zero {m₀ : ℕ} (h : 1 ≤ m₀) (c : Option (Pattern (opN n))) :
    opK m₀ c 0 = some (Pattern.empty _) := by
  unfold opK
  rw [if_neg (by omega), if_pos (Or.inl rfl)]

theorem opK_ne {m₀ ℓ : ℕ} (h : ℓ ≠ m₀) (c c' : Option (Pattern (opN n))) :
    opK m₀ c ℓ = opK m₀ c' ℓ := by
  unfold opK
  rw [if_neg h, if_neg h]

theorem opK_succ {m₀ : ℕ} (h : 1 ≤ m₀) :
    opK (n := n) m₀ none = opK (m₀ + 1) (some (Pattern.empty _)) := by
  funext ℓ
  unfold opK
  split_ifs <;> first | rfl | omega

/-- The label `m₀` is emptied into the label `0`: two jumps on any variable. -/
theorem op_collect_step {ρ : ℕ} (x0 : Fin (opN n)) {m₀ a u : ℕ} (h1 : 1 ≤ m₀)
    (hlt : m₀ < 2 ^ ρ)
    (h : Walk (opCNF n) (fun l : Fin ρ → Bool =>
      opK m₀ (some (Pattern.empty _)) (num l)) a u) :
    Walk (opCNF n) (fun l : Fin ρ → Bool => opK m₀ none (num l)) (a + 2) u := by
  have hA : Walk (opCNF n) (fun l : Fin ρ → Bool =>
      opK m₀ (some (Pattern.slice {x0} fun _ => false)) (num l)) (a + 1) u := by
    refine Walk.jumpNum (Cf := opK m₀ (some (Pattern.empty _)))
      (Cf' := opK m₀ (some (Pattern.slice {x0} fun _ => false))) (mj := m₀) (mb := 0) hlt
      (by omega) x0 true h ?_
    intro ℓ v D _ hD
    right
    by_cases hℓ : ℓ = m₀
    · subst hℓ
      rw [opK_self] at hD
      obtain rfl := Option.some.inj hD
      cases v
      · rw [if_neg (by simp), opK_self]
        refine ⟨_, rfl, ?_⟩
        rintro ⟨y, b⟩ hy
        rw [Pattern.mem_slice_fixed] at hy
        obtain ⟨hy, rfl⟩ := hy
        rw [mem_singleton.mp hy]
        exact mem_insert_self _ _
      · rw [if_pos ⟨rfl, rfl⟩, opK_zero h1]
        exact ⟨_, rfl, by simp [Pattern.empty]⟩
    · rw [if_neg fun h => hℓ h.1, opK_ne hℓ _ (some (Pattern.empty _))]
      exact ⟨D, hD, subset_insert _ _⟩
  refine Walk.jumpNum (Cf := opK m₀ (some (Pattern.slice {x0} fun _ => false)))
    (Cf' := opK m₀ none) (mj := m₀) (mb := 0) hlt (by omega) x0 false hA ?_
  intro ℓ v D _ hD
  by_cases hℓ : ℓ = m₀
  · subst hℓ
    rw [opK_self] at hD
    obtain rfl := Option.some.inj hD
    cases v
    · right
      rw [if_pos ⟨rfl, rfl⟩, opK_zero h1]
      exact ⟨_, rfl, by simp [Pattern.empty]⟩
    · left
      rw [Pattern.mem_slice_fixed]
      exact ⟨mem_singleton_self _, rfl⟩
  · right
    rw [if_neg fun h => hℓ h.1, opK_ne hℓ _ (some (Pattern.slice {x0} fun _ => false))]
    exact ⟨D, hD, subset_insert _ _⟩

/-- Every label but `0` is emptied. -/
theorem op_collect {ρ : ℕ} (x0 : Fin (opN n)) : ∀ d, d + 1 < 2 ^ ρ →
    Walk (opCNF n) (fun l : Fin ρ → Bool =>
      opK (d + 1) (some (Pattern.empty _)) (num l)) (2 * d) 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    have he : (fun l : Fin ρ → Bool => opK (n := n) (0 + 1) (some (Pattern.empty _)) (num l)) =
        fun _ => some (Pattern.empty _) := by
      funext l
      unfold opK
      split_ifs <;> first | rfl | omega
    rw [he]
    exact Walk.start
  | succ d ih =>
    intro hd
    have h1 := op_collect_step x0 (by omega) (by omega) (ih (by omega))
    rw [opK_succ (by omega)] at h1
    rw [show 2 * (d + 1) = 2 * d + 2 by ring]
    exact h1

/-! ### The end: the chains -/

/-- The configuration at the end: the label `m` knows that `m` precedes every element and
that its first `t` chain variables are true. -/
noncomputable def opEnd (t : ℕ) : ℕ → Option (Pattern (opN n)) :=
  onElt fun m : Fin n => some (opD n t m)

theorem opT_end : opT (n := n) n 0 false none = opEnd 0 := by
  funext ℓ
  unfold opT opEnd onElt opLev
  by_cases hℓ : ℓ = n
  · rw [if_pos hℓ, dif_neg (by omega)]
  · rw [if_neg hℓ]
    by_cases hl : ℓ < n
    · rw [dif_pos hl, dif_pos hl]
      dsimp only
      rw [if_pos (Or.inl hl), if_neg (by omega)]
    · rw [dif_neg hl, dif_neg hl]

/-- One step along the chains: one unit step for all the labels. -/
theorem op_chain_step {ρ : ℕ} {t a u : ℕ} (ht : t ≤ n)
    (h : Walk (opCNF n) (fun l : Fin ρ → Bool => opEnd t (num l)) a u) :
    Walk (opCNF n) (fun l : Fin ρ → Bool => opEnd (t + 1) (num l)) a (u + 1) := by
  refine Walk.unitNum (Cf := opEnd t) (Cf' := opEnd (t + 1)) h ?_
  intro ℓ D _ hD
  right
  obtain ⟨m, rfl, hm⟩ := onElt_some hD
  obtain rfl := Option.some.inj hm
  refine ⟨opD n (t + 1) m, onElt_val _ m, ?_⟩
  intro e b he
  rcases opD_cases he with ⟨k, hk, hkm, h1⟩ | ⟨t', ht', h1⟩
  · left
    rw [h1]
    exact prec_mem_opD hk hkm
  · by_cases hlt : t'.val < t
    · left
      rw [h1]
      exact cv_mem_opD hlt
    · right
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      have hte : t'.val = t := by omega
      cases t with
      | zero =>
        obtain rfl : t' = 0 := Fin.ext hte
        refine ⟨chainStart m, chainStart_mem m, ?_, ?_⟩
        · rw [chainStart_fixed]
          simp
        · intro q hq hne
          rw [chainStart_fixed, mem_singleton] at hq
          exact absurd hq hne
      | succ s =>
        have hs : s < n := by omega
        obtain rfl : t' = (⟨s, hs⟩ : Fin n).succ := Fin.ext hte
        refine ⟨chainStep m ⟨s, hs⟩, chainStep_mem m _, ?_, ?_⟩
        · rw [chainStep_fixed]
          simp
        · intro q hq hne
          rw [chainStep_fixed] at hq
          rcases mem_insert.mp hq with rfl | hq
          · exact cv_mem_opD (by simp)
          · rcases mem_insert.mp hq with rfl | hq
            · exact absurd rfl hne
            · split_ifs at hq with hsm
              · exact absurd hq (notMem_empty _)
              · rw [mem_singleton.mp hq]
                exact prec_mem_opD hs hsm

theorem op_chain {ρ : ℕ} {a u : ℕ}
    (h : Walk (opCNF n) (fun l : Fin ρ → Bool => opEnd 0 (num l)) a u) :
    ∀ t ≤ n + 1, Walk (opCNF n) (fun l : Fin ρ → Bool => opEnd t (num l)) a (u + t) := by
  intro t
  induction t with
  | zero => exact fun _ => h
  | succ t ih => exact fun ht => op_chain_step (by omega) (ih (by omega))

/-- **The walk of the ordering principle.** With `2 ^ ρ ≥ n + 1` labels, at most
`2 · 2 ^ ρ + 2 n²` jumps and `n² + n + 3` unit steps kill every label. -/
theorem op_walk {ρ : ℕ} (hn : 1 ≤ n) (hρ : n + 1 ≤ 2 ^ ρ) :
    ∃ a u, a ≤ 2 * 2 ^ ρ + 2 * n ^ 2 ∧ u ≤ n ^ 2 + n + 3 ∧
      Walk (opCNF n) (fun _ => none : Config (opN n) ρ) a u := by
  have e0 : 0 < n := hn
  have x0 : Fin (opN n) := cv ⟨0, e0⟩ 0
  -- collect
  have h0 := op_collect (n := n) (ρ := ρ) x0 (2 ^ ρ - 2) (by omega)
  have h1 := op_collect_step x0 (by omega) (by omega) h0
  -- the label `0` knows that `0` is first among the first element
  have h2 : Walk (opCNF n) (fun l : Fin ρ → Bool => opT 1 0 false none (num l))
      (2 * (2 ^ ρ - 2) + 2) (0 + 1) := by
    refine Walk.unitNum (Cf := opK (2 ^ ρ - 2 + 1) none) (Cf' := opT 1 0 false none) h1 ?_
    intro ℓ D hℓ hD
    right
    have hℓ0 : ℓ = 0 := by
      by_contra hne
      unfold opK at hD
      by_cases ha : ℓ = 2 ^ ρ - 2 + 1
      · rw [if_pos ha] at hD
        cases hD
      · rw [if_neg ha, if_neg (by omega)] at hD
        cases hD
    subst hℓ0
    refine ⟨opD 1 0 ⟨0, e0⟩, ?_, ?_⟩
    · have h3 := opT_elt 1 0 false none (⟨0, e0⟩ : Fin n)
      rw [if_pos (Or.inl (by simp))] at h3
      have hlev : opLev 1 0 (⟨0, e0⟩ : Fin n) = 1 := by
        unfold opLev
        rw [if_neg (by simp)]
      rw [hlev] at h3
      exact h3
    · intro e b he
      exfalso
      rcases opD_cases he with ⟨k, hk, hkm, -⟩ | ⟨t', ht', -⟩
      · exact hkm (Fin.ext (by
          show k.val = 0
          omega))
      · omega
  -- add the elements
  obtain ⟨a', u', ha, hu, h3⟩ := op_stages hρ h2 n hn le_rfl
  rw [opT_end] at h3
  -- the chains, and the last clause of each chain
  have h4 := op_chain h3 (n + 1) le_rfl
  refine ⟨a', u' + (n + 1) + 1, by omega, by omega, ?_⟩
  refine Walk.unitNum (Cf := opEnd (n + 1)) (Cf' := fun _ => none) h4 ?_
  intro ℓ D _ hD
  left
  obtain ⟨m, rfl, hm⟩ := onElt_some hD
  obtain rfl := Option.some.inj hm
  refine ⟨chainEnd m, chainEnd_mem m, ?_⟩
  rw [chainEnd_fixed]
  intro q hq
  rw [mem_singleton.mp hq]
  exact cv_mem_opD (by simp)

/-! ### The lifted ordering principle: few spare variables, polynomial length -/

/-- **The XOR-lifted ordering principle** on `opN n · 2` names. -/
noncomputable def opLift (n : ℕ) : Finset (Pattern (opN n * 2)) := xorLift (opCNF n)

theorem opN_eq (n : ℕ) : opN n = (n + 1).choose 2 + n * (n + 1) := by
  simp [opN, Sym2.card]

theorem opN_le (n : ℕ) : opN n ≤ 2 * (n + 1) ^ 2 := by
  rw [opN_eq, Nat.choose_two_right]
  have h1 : (n + 1) * (n + 1 - 1) / 2 ≤ (n + 1) * (n + 1 - 1) := Nat.div_le_self _ _
  have h2 : (n + 1) * (n + 1 - 1) = n * (n + 1) := by
    rw [Nat.add_sub_cancel, mul_comm]
  have h3 : (n + 1) ^ 2 = n * (n + 1) + (n + 1) := by ring
  omega

theorem lt_opN {n : ℕ} (hn : 1 ≤ n) : n * (n + 1) < opN n := by
  rw [opN_eq]
  have := Nat.choose_pos (n := n + 1) (k := 2) (by omega)
  omega

theorem card_opLift_le (n : ℕ) : (opLift n).card ≤ 64 * (n + 1) ^ 3 := by
  have h := card_xorLift_le (F := opCNF n) (w := 3) opCNF_width
  have h2 := Nat.mul_le_mul_right (2 ^ (2 * 3)) (card_opCNF_le n)
  unfold opLift
  omega

/-- The number of labels: `2 ^ ρ` with `ρ = ⌈log₂ (n + 1)⌉`. -/
theorem op_rho {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) ∧ 2 ^ Nat.clog 2 (n + 1) ≤ 2 * n + 1 ∧
      1 ≤ Nat.clog 2 (n + 1) ∧ Nat.clog 2 (n + 1) ≤ n + 1 := by
  have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
  have h2 : 1 ≤ Nat.clog 2 (n + 1) := Nat.clog_pos (by norm_num) (by omega)
  have h3 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n + 1) (by omega)
  have h6 : (Nat.clog 2 (n + 1)).pred + 1 = Nat.clog 2 (n + 1) := Nat.succ_pred_eq_of_pos h2
  have h4 : 2 ^ Nat.clog 2 (n + 1) = 2 * 2 ^ (Nat.clog 2 (n + 1)).pred := by
    rw [← pow_succ', h6]
  have h5 := Nat.lt_two_pow_self (n := (Nat.clog 2 (n + 1)).pred)
  refine ⟨h1, by omega, h2, by omega⟩

/-- The steps of the refutation are polynomial: the cost of the walk is at most
`2 ^ 17 (n + 1) ^ 7`. -/
theorem op_cost_le {n a u : ℕ} (hn : 1 ≤ n) (ha : a ≤ 2 * 2 ^ Nat.clog 2 (n + 1) + 2 * n ^ 2)
    (hu : u ≤ n ^ 2 + n + 3) :
    a * jumpCost (opLift n).card (opN n * 2 + (2 * Nat.clog 2 (n + 1) + 3)) (opN n)
        (Nat.clog 2 (n + 1)) +
      u * unitCost (opLift n).card (opN n) (Nat.clog 2 (n + 1)) 3 +
        2 ^ (Nat.clog 2 (n + 1) + 1) ≤ 2 ^ 17 * (n + 1) ^ 7 := by
  obtain ⟨-, hR, hρ1, hρ⟩ := op_rho hn
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = Nat.clog 2 (n + 1) := ⟨_, rfl⟩
  rw [← hρe] at hR hρ ha ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = n + 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  obtain ⟨R, hRe⟩ : ∃ R, R = 2 ^ ρ := ⟨_, rfl⟩
  obtain ⟨c, hce⟩ : ∃ c, c = (opLift n).card := ⟨_, rfl⟩
  obtain ⟨N₀, hNe⟩ : ∃ N₀, N₀ = opN n := ⟨_, rfl⟩
  have hc : c ≤ 64 * q ^ 3 := by
    rw [hce, hq]
    exact card_opLift_le n
  have hN : N₀ ≤ 2 * q ^ 2 := by
    rw [hNe, hq]
    exact opN_le n
  rw [← hq, ← hce, ← hNe]
  rw [← hRe] at hR ha
  have hRq : R ≤ 2 * q := by omega
  have hρq : ρ ≤ q := by omega
  -- powers of `q`
  have p12 : q ≤ q ^ 2 := by
    simpa using Nat.pow_le_pow_right hq1 (show 1 ≤ 2 by norm_num)
  have p23 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq1 (by norm_num)
  have p34 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq1 (by norm_num)
  have p45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right hq1 (by norm_num)
  have p03 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq1
  have p2q : 2 * q ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right q hq2
  -- the pieces
  have e1 : 2 ^ (ρ + 2) = 4 * R := by rw [hRe]; ring
  have e2 : 2 ^ (2 * ρ + 6) = 64 * (R * R) := by rw [hRe]; ring
  have e3 : 2 ^ (ρ + 1) = 2 * R := by rw [hRe]; ring
  have hRR : R * R ≤ 2 * q * (2 * q) := Nat.mul_le_mul hRq hRq
  have hI : (N₀ + 1) * 2 ^ (ρ + 2) ≤ 24 * q ^ 3 := by
    rw [e1]
    have h1 : (N₀ + 1) * (4 * R) ≤ (3 * q ^ 2) * (4 * (2 * q)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (3 * q ^ 2) * (4 * (2 * q)) = 24 * q ^ 3 := by ring
    omega
  have hP : 2 ^ (2 * ρ + 6) ≤ 256 * q ^ 2 := by
    rw [e2]
    have h2 : 2 * q * (2 * q) = 4 * q ^ 2 := by ring
    omega
  obtain ⟨I, hIe⟩ : ∃ I, I = (N₀ + 1) * 2 ^ (ρ + 2) := ⟨_, rfl⟩
  rw [← hIe] at hI
  have hIP : I * 2 ^ (2 * ρ + 6) ≤ 6144 * q ^ 5 := by
    have h1 := Nat.mul_le_mul hI hP
    have h2 : 24 * q ^ 3 * (256 * q ^ 2) = 6144 * q ^ 5 := by ring
    omega
  have hmid : (ρ + 2) * (c + I + 4 + 3 * (N₀ * 2 + (2 * ρ + 3)) + 20) ≤ 400 * q ^ 4 := by
    have h1 : (ρ + 2) * (c + I + 4 + 3 * (N₀ * 2 + (2 * ρ + 3)) + 20) ≤
        (2 * q) * (200 * q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * q) * (200 * q ^ 3) = 400 * q ^ 4 := by ring
    omega
  have hjc : jumpCost c (N₀ * 2 + (2 * ρ + 3)) N₀ ρ ≤ 2 ^ 14 * q ^ 5 := by
    unfold jumpCost
    rw [← hIe]
    generalize I * 2 ^ (2 * ρ + 6) = z1 at *
    generalize (ρ + 2) * (c + I + 4 + 3 * (N₀ * 2 + (2 * ρ + 3)) + 20) = z2 at *
    omega
  have hIU : I * 2 ^ (2 * 3 + 1) ≤ 3072 * q ^ 3 := by
    norm_num
    omega
  have huc : unitCost c N₀ ρ 3 ≤ 2 ^ 13 * q ^ 3 := by
    unfold unitCost
    rw [← hIe]
    generalize I * 2 ^ (2 * 3 + 1) = z1 at *
    omega
  have ha' : a ≤ 4 * q ^ 2 := by
    have h1 : n ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hu' : u ≤ 2 * q ^ 2 := by
    have h1 : q ^ 2 = n ^ 2 + 2 * n + 1 := by rw [hq]; ring
    omega
  have t1 : a * jumpCost c (N₀ * 2 + (2 * ρ + 3)) N₀ ρ ≤ 2 ^ 16 * q ^ 7 := by
    have h1 := Nat.mul_le_mul ha' hjc
    have h2 : 4 * q ^ 2 * (2 ^ 14 * q ^ 5) = 2 ^ 16 * q ^ 7 := by ring
    omega
  have t2 : u * unitCost c N₀ ρ 3 ≤ 2 ^ 14 * q ^ 7 := by
    have h1 := Nat.mul_le_mul hu' huc
    have h2 : 2 * q ^ 2 * (2 ^ 13 * q ^ 3) = 2 ^ 14 * q ^ 5 := by ring
    have h3 : q ^ 5 ≤ q ^ 7 := Nat.pow_le_pow_right hq1 (by norm_num)
    omega
  have t3 : 2 ^ (ρ + 1) ≤ 4 * q ^ 7 := by
    rw [e3]
    have h3 : q ≤ q ^ 7 := by
      simpa using Nat.pow_le_pow_right hq1 (show 1 ≤ 7 by norm_num)
    omega
  omega

/-- **The lifted ordering principle in the slot model**: `2 ⌈log₂ (n + 1)⌉ + 3` spare names
and at most `2 ^ 17 (n + 1) ^ 7` steps. -/
theorem opLift_slotSize {n : ℕ} (hn : 1 ≤ n) :
    SlotSize (opLift n) (2 * Nat.clog 2 (n + 1) + 3) (2 ^ 17 * (n + 1) ^ 7) := by
  obtain ⟨hρ, -⟩ := op_rho hn
  obtain ⟨a, u, ha, hu, hw⟩ := op_walk hn hρ
  exact (slotSize_xorLift_of_walk opCNF_width hw).mono (op_cost_le hn ha hu)

/-- The number of spare names is at most `log₂ N + 4`, `N = opN n · 2` the number of names of
the lifted formula. -/
theorem op_registers_le_log {n : ℕ} (hn : 1 ≤ n) :
    2 * Nat.clog 2 (n + 1) + 3 ≤ Nat.log 2 (opN n * 2) + 4 := by
  obtain ⟨-, hR, hρ1, -⟩ := op_rho hn
  have hN := lt_opN hn
  have h1 : 2 ^ (2 * Nat.clog 2 (n + 1)) ≤ (2 * n + 1) ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hR 2
  have h2 : (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
  have h3 : 2 ^ (2 * Nat.clog 2 (n + 1)) = 2 * 2 ^ (2 * Nat.clog 2 (n + 1) - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h4 : 2 ^ (2 * Nat.clog 2 (n + 1) - 1) ≤ opN n * 2 := by omega
  have h5 := Nat.le_log_of_pow_le (by norm_num) h4
  omega

/-- **Log-many spare variables refute the lifted ordering principle in polynomial length.** The
XOR-lifted ordering principle, placed in the cube with `2 ⌈log₂ (n + 1)⌉ + 3` more names, has
an in-place ER refutation that defines at most `log₂ N + 4` names, `N = opN n · 2` the number
of its own names, and has at most `2 ^ 17 (n + 1) ^ 7 ≤ 2 ^ 17 N ^ 4` steps. -/
theorem liftedOrdering_inPlace_upperBound {n : ℕ} (hn : 1 ≤ n) :
    RegSize ((opLift n).image (Pattern.lift (cubeEmb
        (Nat.le_add_right (opN n * 2) (2 * Nat.clog 2 (n + 1) + 3)))))
      (Nat.log 2 (opN n * 2) + 4) (2 ^ 17 * (n + 1) ^ 7) :=
  (opLift_slotSize hn).regSize.mono (op_registers_le_log hn) le_rfl

end LiftedOrdering

end Redundancy
