import Redundancy.Separation.WalkFacts

/-!
# Unique neighbours on walk systems

The structure of variable sets without a unique neighbour and the count of such sets. Serves
Proposition 10.
-/

/-! ## Sets without a unique neighbour, and arc covers

On a walk system, a nonempty variable set `D` met by no constraint in exactly
one variable splits as `D = A ∪ S` (cycle variables `A`, labels `S`). Let `Q` be the occurrences
of the labels of `S`. Constraint `u` meets `D` in `[u ∈ A] + [u + 1 ∈ A] + [u ∈ Q]` variables,
so: every `u ∈ Q` touches `A`, and every `u ∉ Q` has `u ∈ A ↔ u + 1 ∈ A` (`Adm A Q`, "`A` is
an arc cover of `Q`"). Hence the boundary edges of `A` lie in `Q`, and `Q` minus those lies
inside `A`.
* `exists_adm`: if `t < m`, no unique neighbour up to `t` gives a nonempty label set
  `S` and an arc cover `A` of its occurrences with `|A| + |S| ≤ t`.
* `bd A` (the edges `u` with exactly one of `u, u + 1` in `A`); `card_bd`:
  `|bd A| = 2 |ends A|`; `card_adm_le`: for fixed `A`, at most `C(|A|, s - |bd A|)` sets `Q`
  of size `s` have `Adm A Q`, and none unless `|bd A| ≤ s`.
* **Runs.** `runlen A s`: the length of the run of `A` starting at `s`;
  `eq_biUnion_runs`: `A` is the disjoint union of its runs (`A ≠ univ`); `card_runs_le`: at
  most `C(m, r) · C(c + r, r)` sets `A ≠ univ` with `|A| ≤ c` have `r` starts (a set of starts
  and a composition of `|A|`; `card_bounded_sum` is stars and bars).
* `card_admPairs_le`: at most `∑_{r ≤ s/2} C(m, r) C(c + r, r) C(c, s - 2 r)` pairs
  `(A, Q)` with `Adm A Q`, `A ≠ univ`, `|A| ≤ c`, `|Q| = s`.
-/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR
open Fin.NatCast Fin.CommRing

section Adm

variable {M : ℕ} [NeZero M]

/-- **`A` is an arc cover of `Q`**: every `u ∈ Q` touches `A` (`u ∈ A` or `u + 1 ∈ A`), and
every `u ∉ Q` has both or neither of `u, u + 1` in `A`. -/
def Adm (A Q : Finset (Fin M)) : Prop :=
  (∀ u ∈ Q, u ∈ A ∨ u + 1 ∈ A) ∧ ∀ u, u ∉ Q → (u ∈ A ↔ u + 1 ∈ A)

instance (A Q : Finset (Fin M)) : Decidable (Adm A Q) := by
  unfold Adm
  infer_instance

/-- The boundary edges of `A`: exactly one of `u, u + 1` lies in `A`. -/
def bd (A : Finset (Fin M)) : Finset (Fin M) := univ.filter fun u => ¬ (u ∈ A ↔ u + 1 ∈ A)

theorem bd_sub {A Q : Finset (Fin M)} (h : Adm A Q) : bd A ⊆ Q := by
  intro u hu
  rw [bd, mem_filter] at hu
  by_contra hq
  exact hu.2 (h.2 u hq)

theorem sdiff_bd_sub {A Q : Finset (Fin M)} (h : Adm A Q) : Q \ bd A ⊆ A := by
  intro u hu
  rw [mem_sdiff, bd, mem_filter] at hu
  push Not at hu
  rcases h.1 u hu.1 with h1 | h1
  · exact h1
  · exact (hu.2 (mem_univ _)).mpr h1

/-- The predecessors of `A`'s starts: `u ∉ A`, `u + 1 ∈ A`. -/
def pre (A : Finset (Fin M)) : Finset (Fin M) := univ.filter fun u => u ∉ A ∧ u + 1 ∈ A

theorem card_pre (A : Finset (Fin M)) : (pre A).card = (ends A).card := by
  have h1 := card_filter_add_card_filter_not (s := A) (fun u => u + 1 ∈ A)
  have h2 := card_filter_add_card_filter_not (s := univ.filter fun u : Fin M => u + 1 ∈ A)
    (fun u => u ∈ A)
  have e1 : (univ.filter fun u : Fin M => u + 1 ∈ A).card = A.card := by
    have : (univ.filter fun u : Fin M => u + 1 ∈ A) = A.image (· - 1) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        exact ⟨u + 1, h, by ring⟩
      · rintro ⟨v, hv, rfl⟩
        rwa [sub_add_cancel]
    rw [this, card_image_of_injective _ (sub_left_injective)]
  have e2 : ((univ.filter fun u : Fin M => u + 1 ∈ A).filter fun u => u ∈ A) =
      A.filter fun u => u + 1 ∈ A := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    tauto
  have e3 : ((univ.filter fun u : Fin M => u + 1 ∈ A).filter fun u => ¬ u ∈ A) = pre A := by
    ext u
    simp only [pre, mem_filter, mem_univ, true_and]
    tauto
  rw [e1, e2, e3] at h2
  change _ + (ends A).card = A.card at h1
  omega

/-- **`|bd A| = 2 |ends A|`** (on a cycle every run has one start and one end). -/
theorem card_bd (A : Finset (Fin M)) : (bd A).card = 2 * (ends A).card := by
  have : bd A = ends A ∪ pre A := by
    ext u
    simp only [bd, ends, pre, mem_filter, mem_univ, true_and, mem_union]
    tauto
  rw [this, card_union_of_disjoint, card_pre]
  · ring
  · rw [disjoint_left]
    intro u h1 h2
    exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).1

/-- **For fixed `A`, few `Q` are covered by `A`.** -/
theorem card_adm_le (A : Finset (Fin M)) (s : ℕ) :
    ((univ : Finset (Finset (Fin M))).filter fun Q => Adm A Q ∧ Q.card = s).card ≤
      if (bd A).card ≤ s then A.card.choose (s - (bd A).card) else 0 := by
  classical
  split_ifs with hs
  · rw [← card_powersetCard]
    refine card_le_card_of_injOn (fun Q => Q \ bd A) ?_ ?_
    · intro Q hQ
      have hQ := (mem_filter.mp (mem_coe.mp hQ)).2
      rw [mem_coe, mem_powersetCard]
      refine ⟨sdiff_bd_sub hQ.1, ?_⟩
      rw [card_sdiff_of_subset (bd_sub hQ.1), hQ.2]
    · intro Q hQ Q' hQ' h
      have hQ := (mem_filter.mp (mem_coe.mp hQ)).2
      have hQ' := (mem_filter.mp (mem_coe.mp hQ')).2
      have e1 := sdiff_union_of_subset (bd_sub hQ.1)
      have e2 := sdiff_union_of_subset (bd_sub hQ'.1)
      simp only at h
      rw [← e1, ← e2, h]
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    rintro Q - ⟨hQ, hc⟩
    exact hs (hc ▸ card_le_card (bd_sub hQ))

end Adm

/-! ### The structure of sets without a unique neighbour -/

section Regular

variable {ℓ d : ℕ} (W : Walk ℓ d)

theorem card_triple_inter {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (D : Finset α) :
    (({a, b, c} : Finset α) ∩ D).card =
      (if a ∈ D then 1 else 0) + (if b ∈ D then 1 else 0) + (if c ∈ D then 1 else 0) := by
  by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;> by_cases hc : c ∈ D <;>
    simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, ha, hb, hc, hab, hac, hbc]

theorem card_vars_inter (D : Finset (Fin (ℓ + 2 + d))) (u : Fin (ℓ + 2)) :
    (vars W.toBoard u ∩ D).card =
      (if W.cyc u ∈ D then 1 else 0) + (if W.cyc (u + 1) ∈ D then 1 else 0) +
        (if W.lbl (W.lab u) ∈ D then 1 else 0) := by
  change (({W.cyc u, W.cyc (u + 1), W.lbl (W.lab u)} : Finset _) ∩ D).card = _
  refine card_triple_inter ?_ (W.cyc_ne_lbl _ _) (W.cyc_ne_lbl _ _) D
  intro h
  exact Walk.fin_ne_add_one u (W.cyc_inj.mp h)

/-- **No unique neighbour gives a label set with a small arc cover of its occurrences.** -/
theorem exists_adm {t : ℕ} (ht : t < ℓ + 2) (h : ¬ HasUniqueNbr W.toBoard t) :
    ∃ S : Finset (Fin d), S.Nonempty ∧ ∃ A : Finset (Fin (ℓ + 2)),
      A.card + S.card ≤ t ∧ Adm A (univ.filter fun u => W.lab u ∈ S) := by
  classical
  unfold HasUniqueNbr at h
  push Not at h
  obtain ⟨D, hD, hDt, hno⟩ := h
  set A := univ.filter fun x => W.cyc x ∈ D with hA
  set S := univ.filter fun s => W.lbl s ∈ D with hS
  have hDeq : D = A.image W.cyc ∪ S.image W.lbl := by
    ext x
    simp only [mem_union, mem_image, hA, hS, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      rcases W.cyc_or_lbl x with ⟨y, rfl⟩ | ⟨s, rfl⟩
      · exact Or.inl ⟨y, hx, rfl⟩
      · exact Or.inr ⟨s, hx, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨s, hs, rfl⟩) <;> assumption
  have hcard : D.card = A.card + S.card := by
    rw [hDeq, card_union_of_disjoint, card_image_of_injective _ (fun _ _ h => W.cyc_inj.mp h),
      card_image_of_injective _ (fun _ _ h => W.lbl_inj.mp h)]
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, -, rfl⟩ := mem_image.mp hx
    obtain ⟨s, -, hs⟩ := mem_image.mp hx'
    exact W.cyc_ne_lbl _ _ hs.symm
  have hadm : Adm A (univ.filter fun u => W.lab u ∈ S) := by
    constructor
    · intro u hu
      have := hno u
      rw [card_vars_inter] at this
      simp only [mem_filter, mem_univ, true_and, hS] at hu
      simp only [hA, mem_filter, mem_univ, true_and]
      by_contra hc
      push Not at hc
      rw [if_neg hc.1, if_neg hc.2, if_pos hu] at this
      exact this rfl
    · intro u hu
      have := hno u
      rw [card_vars_inter] at this
      simp only [mem_filter, mem_univ, true_and, hS] at hu
      simp only [hA, mem_filter, mem_univ, true_and]
      rw [if_neg hu] at this
      by_cases h1 : W.cyc u ∈ D <;> by_cases h2 : W.cyc (u + 1) ∈ D
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [if_pos h1, if_neg h2] at this
        exact absurd rfl this
      · rw [if_neg h1, if_pos h2] at this
        exact absurd rfl this
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  refine ⟨S, ?_, A, hcard ▸ hDt, hadm⟩
  by_contra hSe
  rw [not_nonempty_iff_eq_empty] at hSe
  have hclosed : ∀ u ∈ A, u + 1 ∈ A := by
    intro u hu
    refine (hadm.2 u ?_).mp hu
    simp [hSe]
  rcases A.eq_empty_or_nonempty with hAe | ⟨x, hx⟩
  · rw [hDeq, hAe, hSe] at hD
    simp at hD
  · have hAu : A = univ := by
      ext y
      simp only [mem_univ, iff_true]
      have := add_natCast_mem hclosed hx (y - x).val
      rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
    have : A.card ≤ t := by omega
    rw [hAu, card_univ, Fintype.card_fin] at this
    omega

end Regular

/-! ### Runs and their count -/

section RunCount

variable {M : ℕ} [NeZero M]

theorem exists_notMem_add {A : Finset (Fin M)} (hu : A ≠ univ) (s : Fin M) :
    ∃ j : ℕ, s + (j : Fin M) ∉ A := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    exact hu (eq_univ_iff_forall.mpr h)
  exact ⟨(y - s).val, by rwa [Fin.cast_val_eq_self, add_sub_cancel]⟩

theorem exists_notMem_sub {A : Finset (Fin M)} (hu : A ≠ univ) (x : Fin M) :
    ∃ j : ℕ, x - ((j + 1 : ℕ) : Fin M) ∉ A := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    exact hu (eq_univ_iff_forall.mpr h)
  by_cases hxy : x = y
  · refine ⟨M - 1, ?_⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne M)), Fin.natCast_self, sub_zero,
      hxy]
    exact hy
  · have hpos : 0 < (x - y).val := by
      rcases Nat.eq_zero_or_pos (x - y).val with h0 | h0
      · exact absurd (sub_eq_zero.mp (Fin.ext h0)) hxy
      · exact h0
    refine ⟨(x - y).val - 1, ?_⟩
    rw [Nat.sub_add_cancel hpos, Fin.cast_val_eq_self, sub_sub_cancel]
    exact hy

open Classical in
/-- The length of the run of `A` from `s`: the least `j` with `s + j ∉ A`. -/
noncomputable def runlen (A : Finset (Fin M)) (s : Fin M) : ℕ :=
  if h : A ≠ univ then Nat.find (exists_notMem_add h s) else 0

/-- The run of `A` from `s`. -/
noncomputable def run (A : Finset (Fin M)) (s : Fin M) : Finset (Fin M) :=
  (range (runlen A s)).image fun j : ℕ => s + (j : Fin M)

theorem mem_of_lt_runlen {A : Finset (Fin M)} (hu : A ≠ univ) {s : Fin M} {j : ℕ}
    (hj : j < runlen A s) : s + (j : Fin M) ∈ A := by
  classical
  rw [runlen, dif_pos hu] at hj
  have := Nat.find_min (exists_notMem_add hu s) hj
  push Not at this
  exact this

theorem runlen_lt {A : Finset (Fin M)} (hu : A ≠ univ) (s : Fin M) : runlen A s < M := by
  classical
  rw [runlen, dif_pos hu]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    exact hu (eq_univ_iff_forall.mpr h)
  have : s + (((y - s).val : ℕ) : Fin M) ∉ A := by rwa [Fin.cast_val_eq_self, add_sub_cancel]
  exact lt_of_le_of_lt (Nat.find_min' (exists_notMem_add hu s) this) (y - s).isLt

theorem le_runlen {A : Finset (Fin M)} (hu : A ≠ univ) {s : Fin M} {n : ℕ}
    (h : ∀ i < n, s + (i : Fin M) ∈ A) : n ≤ runlen A s := by
  classical
  rw [runlen, dif_pos hu, Nat.le_find_iff]
  intro i hi
  push Not
  exact h i hi

theorem run_sub {A : Finset (Fin M)} (hu : A ≠ univ) (s : Fin M) : run A s ⊆ A := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  exact mem_of_lt_runlen hu (mem_range.mp hj)

theorem card_run {A : Finset (Fin M)} (hu : A ≠ univ) (s : Fin M) :
    (run A s).card = runlen A s := by
  rw [run, card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have hl := runlen_lt hu s
  exact natCast_inj_of_lt (by omega) (by omega) (add_left_cancel h)

/-- Every element of `A ≠ univ` lies in the run of some start. -/
theorem mem_run_of_mem {A : Finset (Fin M)} (hu : A ≠ univ) {x : Fin M} (hx : x ∈ A) :
    ∃ s ∈ starts A, x ∈ run A s := by
  classical
  have hex := exists_notMem_sub hu x
  set j0 := Nat.find hex
  have hspec : x - ((j0 + 1 : ℕ) : Fin M) ∉ A := Nat.find_spec hex
  have hin : ∀ i ≤ j0, x - (i : Fin M) ∈ A := by
    intro i hi
    rcases i with _ | i
    · simpa using hx
    · have := Nat.find_min hex (show i < j0 by omega)
      push Not at this
      exact this
  refine ⟨x - (j0 : Fin M), ?_, ?_⟩
  · rw [starts, mem_filter]
    refine ⟨hin j0 le_rfl, ?_⟩
    rwa [sub_sub, ← Nat.cast_succ]
  · refine mem_image.mpr ⟨j0, mem_range.mpr ?_, by ring⟩
    refine Nat.lt_of_succ_le (le_runlen hu fun i hi => ?_)
    have : x - (j0 : Fin M) + (i : Fin M) = x - ((j0 - i : ℕ) : Fin M) := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [this]
    exact hin _ (by omega)

theorem eq_biUnion_runs {A : Finset (Fin M)} (hu : A ≠ univ) :
    A = (starts A).biUnion (run A) := by
  ext x
  rw [mem_biUnion]
  constructor
  · exact mem_run_of_mem hu
  · rintro ⟨s, -, hs⟩
    exact run_sub hu s hs

theorem runs_disjoint {A : Finset (Fin M)} (hu : A ≠ univ) {s s' : Fin M} (hs : s ∈ starts A)
    (hs' : s' ∈ starts A) (hne : s ≠ s') : Disjoint (run A s) (run A s') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  obtain ⟨j', hj', hjj⟩ := mem_image.mp hx'
  rw [mem_range] at hj hj'
  have key : ∀ {a b : Fin M} {i i' : ℕ}, a ∈ starts A → i' < runlen A b → i < i' →
      a + (i : Fin M) = b + (i' : Fin M) → False := by
    intro a b i i' ha hi' hii h
    have hb : b + ((i' - i - 1 : ℕ) : Fin M) ∈ A := mem_of_lt_runlen hu (by omega)
    have : b + ((i' - i - 1 : ℕ) : Fin M) = a - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      linear_combination -h
    rw [this] at hb
    exact (mem_filter.mp ha).2 hb
  rcases lt_trichotomy j j' with h | h | h
  · exact key hs hj' h hjj.symm
  · subst h
    exact hne (add_right_cancel hjj).symm
  · exact key hs' hj h hjj

theorem sum_runlen {A : Finset (Fin M)} (hu : A ≠ univ) :
    ∑ s ∈ starts A, runlen A s = A.card := by
  conv_rhs => rw [eq_biUnion_runs hu]
  rw [card_biUnion]
  · exact sum_congr rfl fun s _ => (card_run hu s).symm
  · intro s hs s' hs' hne
    exact runs_disjoint hu hs hs' hne

omit [NeZero M] in
/-- **Stars and bars**: at most `C(c + |S|, |S|)` functions supported on `S` have sum `≤ c`. -/
theorem card_bounded_sum (c' : ℕ) (S : Finset (Fin M)) :
    ∀ c ≤ c', (univ.filter fun g : Fin M → Fin (c' + 1) =>
      (∀ x ∉ S, g x = 0) ∧ ∑ x ∈ S, (g x : ℕ) ≤ c).card ≤ (c + S.card).choose S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro c _
    rw [card_empty, add_zero, Nat.choose_zero_right]
    refine card_le_one.mpr fun g hg g' hg' => ?_
    funext x
    rw [(mem_filter.mp hg).2.1 x (notMem_empty x), (mem_filter.mp hg').2.1 x (notMem_empty x)]
  | insert a T ha ih =>
    intro c hc
    rw [card_insert_of_notMem ha]
    have hsub : (univ.filter fun g : Fin M → Fin (c' + 1) =>
        (∀ x ∉ insert a T, g x = 0) ∧ ∑ x ∈ insert a T, (g x : ℕ) ≤ c) ⊆
        (range (c + 1)).biUnion fun j => (univ.filter fun g : Fin M → Fin (c' + 1) =>
          (∀ x ∉ T, g x = 0) ∧ ∑ x ∈ T, (g x : ℕ) ≤ c - j).image
            fun g => Function.update g a (j : Fin (c' + 1)) := by
      intro g hg
      rw [mem_filter] at hg
      obtain ⟨-, h0, hsum⟩ := hg
      rw [sum_insert ha] at hsum
      rw [mem_biUnion]
      refine ⟨(g a).val, mem_range.mpr (by omega), mem_image.mpr ⟨Function.update g a 0, ?_, ?_⟩⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, fun x hx => ?_, ?_⟩
        · by_cases hxa : x = a
          · rw [hxa, Function.update_self]
          · rw [Function.update_of_ne hxa]
            exact h0 x (by simp [hxa, hx])
        · have e : ∑ x ∈ T, ((Function.update g a 0 x : Fin (c' + 1)) : ℕ) =
              ∑ x ∈ T, (g x : ℕ) :=
            sum_congr rfl fun x hx => by rw [Function.update_of_ne (fun h : x = a => ha (h ▸ hx))]
          rw [e]
          omega
      · funext x
        by_cases hxa : x = a
        · rw [hxa, Function.update_self, Fin.cast_val_eq_self]
        · rw [Function.update_of_ne hxa, Function.update_of_ne hxa]
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun j hj => card_image_le.trans
      (ih (c - j) (by have := mem_range.mp hj; omega))).trans ?_
    have := Nat.sum_range_add_choose c T.card
    rw [← sum_range_reflect] at this
    rw [show c + (T.card + 1) = c + T.card + 1 by ring]
    rw [← this]
    refine le_of_eq (sum_congr rfl fun j hj => ?_)
    have := mem_range.mp hj
    congr 2

/-- **The number of sets with `r` runs**: at most `C(m, r) C(c + r, r)` sets `A ≠ univ` with
`|A| ≤ c` have `r` starts. -/
theorem card_runs_le (c r : ℕ) :
    (univ.filter fun A : Finset (Fin M) => A ≠ univ ∧ A.card ≤ c ∧ (starts A).card = r).card ≤
      M.choose r * (c + r).choose r := by
  classical
  let code : Finset (Fin M) → (Σ _ : Finset (Fin M), Fin M → Fin (c + 1)) := fun A =>
    ⟨starts A, fun x => ((if x ∈ starts A then runlen A x else 0 : ℕ) : Fin (c + 1))⟩
  let P := (powersetCard r (univ : Finset (Fin M))).sigma fun S =>
    univ.filter fun g : Fin M → Fin (c + 1) => (∀ x ∉ S, g x = 0) ∧ ∑ x ∈ S, (g x : ℕ) ≤ c
  have hle : ∀ A : Finset (Fin M), A ≠ univ → A.card ≤ c → ∀ x ∈ starts A, runlen A x ≤ c :=
    fun A hu hc x _ => (card_run hu x ▸ card_le_card (run_sub hu x)).trans hc
  have hval : ∀ A : Finset (Fin M), A ≠ univ → A.card ≤ c → ∀ x ∈ starts A,
      (((runlen A x : ℕ) : Fin (c + 1)) : ℕ) = runlen A x := by
    intro A hu hc x hx
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by have := hle A hu hc x hx; omega)]
  have hmaps : ∀ A ∈ (univ.filter fun A : Finset (Fin M) =>
      A ≠ univ ∧ A.card ≤ c ∧ (starts A).card = r), code A ∈ P := by
    intro A hA
    obtain ⟨-, hu, hc, hr⟩ := mem_filter.mp hA
    rw [mem_sigma, mem_powersetCard, mem_filter]
    refine ⟨⟨subset_univ _, hr⟩, mem_univ _, fun x hx => ?_, ?_⟩
    · simp only [code, if_neg hx, Nat.cast_zero]
    · simp only [code]
      rw [sum_congr rfl fun x hx => by rw [if_pos hx, hval A hu hc x hx], sum_runlen hu]
      exact hc
  have hinj : Set.InjOn code (univ.filter fun A : Finset (Fin M) =>
      A ≠ univ ∧ A.card ≤ c ∧ (starts A).card = r) := by
    intro A hA A' hA' h
    obtain ⟨-, hu, hc, -⟩ := mem_filter.mp (mem_coe.mp hA)
    obtain ⟨-, hu', hc', -⟩ := mem_filter.mp (mem_coe.mp hA')
    simp only [code, Sigma.mk.injEq] at h
    obtain ⟨hs, hg⟩ := h
    have hg' := (heq_iff_eq.mp hg)
    have hrl : ∀ x ∈ starts A, runlen A x = runlen A' x := by
      intro x hx
      have := congrFun hg' x
      have hx' : x ∈ starts A' := hs ▸ hx
      rw [if_pos hx, if_pos hx'] at this
      have := congrArg Fin.val this
      rwa [hval A hu hc x hx, hval A' hu' hc' x hx'] at this
    rw [eq_biUnion_runs hu, eq_biUnion_runs hu', ← hs]
    refine biUnion_congr rfl fun x hx => ?_
    simp only [run, hrl x hx]
  refine (card_le_card_of_injOn code hmaps hinj).trans ?_
  rw [card_sigma]
  refine (sum_le_card_nsmul _ _ ((c + r).choose r) fun S hS => ?_).trans ?_
  · have hS' := (mem_powersetCard.mp hS).2
    have := card_bounded_sum c S c le_rfl
    rwa [hS'] at this
  · rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end RunCount

/-! ### The count of arc covers -/

section PairCount

variable {M : ℕ} [NeZero M]

theorem card_starts (A : Finset (Fin M)) : (starts A).card = (ends A).card := by
  have : starts A = (pre A).image (· + 1) := by
    ext u
    simp only [starts, pre, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨u - 1, ⟨h2, by rwa [sub_add_cancel]⟩, by ring⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, by rwa [add_sub_cancel_right]⟩
  rw [this, card_image_of_injective _ (add_left_injective 1), card_pre]

/-- **The count of arc covers.** At most `∑_{r ≤ s/2} C(m, r) C(c + r, r) C(c, s - 2r)` pairs
`(A, Q)` have `Adm A Q`, `A ≠ univ`, `|A| ≤ c` and `|Q| = s`. -/
theorem card_admPairs_le (c s : ℕ) :
    ((univ : Finset (Finset (Fin M) × Finset (Fin M))).filter fun p =>
      Adm p.1 p.2 ∧ p.1 ≠ univ ∧ p.1.card ≤ c ∧ p.2.card = s).card ≤
      ∑ r ∈ range (s / 2 + 1), M.choose r * (c + r).choose r * c.choose (s - 2 * r) := by
  classical
  set 𝒜 := (univ : Finset (Finset (Fin M))).filter fun A => A ≠ univ ∧ A.card ≤ c
  set f : ℕ → ℕ := fun r => if 2 * r ≤ s then c.choose (s - 2 * r) else 0
  have hsub : ((univ : Finset (Finset (Fin M) × Finset (Fin M))).filter fun p =>
      Adm p.1 p.2 ∧ p.1 ≠ univ ∧ p.1.card ≤ c ∧ p.2.card = s) ⊆
      𝒜.biUnion fun A => ((univ : Finset (Finset (Fin M))).filter fun Q =>
        Adm A Q ∧ Q.card = s).image fun Q => (A, Q) := by
    intro p hp
    obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.mp hp
    rw [mem_biUnion]
    exact ⟨p.1, mem_filter.mpr ⟨mem_univ _, h2, h3⟩,
      mem_image.mpr ⟨p.2, mem_filter.mpr ⟨mem_univ _, h1, h4⟩, rfl⟩⟩
  have hfib : ∀ A ∈ 𝒜, ((univ : Finset (Finset (Fin M))).filter fun Q =>
      Adm A Q ∧ Q.card = s).card ≤ f (starts A).card := by
    intro A hA
    obtain ⟨-, -, hc⟩ := mem_filter.mp hA
    refine (card_adm_le A s).trans ?_
    rw [card_bd, card_starts]
    simp only [f]
    split_ifs
    · exact Nat.choose_le_choose _ hc
    · exact le_rfl
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun A hA => card_image_le.trans (hfib A hA)).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := fun A => (starts A).card) (t := range (M + 1))
    (fun A _ => mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ _).trans
      (Fintype.card_fin M).le)))]
  have hterm : ∀ r ∈ range (M + 1), ∑ A ∈ 𝒜.filter (fun A => (starts A).card = r),
      f (starts A).card ≤ M.choose r * (c + r).choose r * f r := by
    intro r _
    rw [sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2], sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_le_card ?_).trans (card_runs_le c r))
    intro A hA
    obtain ⟨hA1, hA2⟩ := mem_filter.mp hA
    obtain ⟨-, hu, hc⟩ := mem_filter.mp hA1
    exact mem_filter.mpr ⟨mem_univ _, hu, hc, hA2⟩
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter_add_sum_filter_not (range (M + 1)) (fun r => 2 * r ≤ s)]
  have hzero : ∑ r ∈ (range (M + 1)).filter (fun r => ¬ 2 * r ≤ s),
      M.choose r * (c + r).choose r * f r = 0 := by
    refine sum_eq_zero fun r hr => ?_
    simp only [f, if_neg (mem_filter.mp hr).2, mul_zero]
  rw [hzero, add_zero]
  calc ∑ r ∈ (range (M + 1)).filter (fun r => 2 * r ≤ s), M.choose r * (c + r).choose r * f r
      = ∑ r ∈ (range (M + 1)).filter (fun r => 2 * r ≤ s),
          M.choose r * (c + r).choose r * c.choose (s - 2 * r) :=
        sum_congr rfl fun r hr => by simp only [f, if_pos (mem_filter.mp hr).2]
    _ ≤ ∑ r ∈ range (s / 2 + 1), M.choose r * (c + r).choose r * c.choose (s - 2 * r) := by
        refine sum_le_sum_of_subset ?_
        intro r hr
        have := (mem_filter.mp hr).2
        exact mem_range.mpr (by omega)

end PairCount

end WalkFacts

end Redundancy
