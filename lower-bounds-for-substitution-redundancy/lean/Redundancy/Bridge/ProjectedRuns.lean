import Redundancy.Bridge.BoundedDefinitions
import Redundancy.Bridge.RestrictionGadget
import Redundancy.Deletion.WeightedDRATRestriction
import Redundancy.Hosting.EvacuateRestore

/-!
# Projecting in-place ER onto low-degree definitions: a `Res(PC_d)` refutation

Proposition 13 (`RandomRegular3CnfProjectedLowerBound`, `AffineKRun`): the projection of an
in-place extended resolution run onto its low-degree definitions. The translation to the
statements of `Statement.lean` is at the end of the file.

**Kept and eliminated names.** Every name carries its current meaning `Φ_x`, a Boolean function
of the original variables. At a definition `z ↔ g(a, b)` the run declares `z`

* `kept` — allowed only if `a`, `b` are kept and the new meaning `Φ_z` has `𝔽₂`-degree `≤ d`;
* `high` (eliminated) — always allowed; `z` is pushed onto the list `T`.

The canonical choice (keep whenever allowed) makes `T` the names whose definition is
*hereditarily* of degree `> d`: degree `> d`, or built from such a name at definition time.

**Projection.** `dpList T Γ` (Davis–Putnam elimination of the eliminated names, newest first),
read through `Φ` (a kept literal `(y, b)` becomes the equation `Φ_y = b`), is a set of lines of
the library's `Res(PC_d)` over `𝔽₂` (`DegreeSize.PChecked d (3d)`), derivable from `F`:

* RUP lines lift through elimination (`rup_lift`), then each lifted RUP clause is
  replayed by resolution on the polynomials `Φ_y` along the unit-propagation trail
  (`prop_sim`, `rup_sim`): `≤ 2m + 1` lines each, `m` = number of names;
* definitions of eliminated names are free (`dp_define`);
* definitions of kept names: all three names are kept, so the (`≤ 4`, `card_defClauses_le`)
  definition clauses survive the projection unchanged; read through the new `Φ` they have no
  common zero, so each is one Nullstellensatz line of degree `≤ 2d ≤ 3d` (`def_null`);
* a redefined name is never mentioned at its redefinition, so `Φ` may change under the clauses
  without changing their lines (`line_upd`), and removing `z` from `T` changes nothing
  (`dpList_filter_ne`);
* deletions are free (`dpList_mono`).

**Results.**
* `krun_refutes`: a run reaching `⊥` with `≤ t` eliminated names occurring and `≤ M` clauses
  after every RUP line gives a `PRefutation d (3d)` with `≤ |Lp₀| + k ((2m+1) dpCard^[t] M + 1)`
  lines (`dpCard^[t] M ≤ (3M)^(2^t)/3`).
* `affine_krun`: every affine in-place run (in-place Gaussian elimination) is a
  `KRun` at `d = 1` with `T = []` throughout: it eliminates nothing, so its count is `0`.
* `randomRegular3Cnf_projectedLowerBound` (w.h.p., `P ≥ 8`, `1 ≤ d`, `8d ≤ D`):
  `exp(⌊D/4d⌋ / (2 C_P^d)) ≤ 2|F| + k((2(3N+s)+1) dpCard^[t] M + 1)`.
  Hence a refutation with `k, M, s ≤ poly(n)` has, at some moment,
  `t ≥ log₂ n − d·log₂ C_P − log₂ d − log₂ log(kMn) − O_P(1)` hereditarily-high names in the
  database, while Gaussian elimination on random 3-XOR has `t = 0` throughout.
-/

namespace ResPCProj

open Redundancy Redundancy.SpareElimination Finset

variable {n : ℕ}
/-! ### Iterated Davis–Putnam elimination -/

/-- `dpList [x₁, …, x_m] Γ = DP_{x_m}(⋯ DP_{x₁}(Γ))`: the head is eliminated first. -/
noncomputable def dpList : List (Fin n) → CNF n → CNF n
  | [], Γ => Γ
  | x :: xs, Γ => dpList xs (DP x Γ)

theorem dpList_mono : ∀ (xs : List (Fin n)) {Γ Γ' : CNF n}, Γ ⊆ Γ' → dpList xs Γ ⊆ dpList xs Γ'
  | [], _, _, h => h
  | x :: xs, _, _, h => dpList_mono xs (DP_mono (p := x) h)

theorem dpList_tautFree : ∀ (xs : List (Fin n)) {Γ : CNF n}, TautFree Γ → TautFree (dpList xs Γ)
  | [], _, h => h
  | _ :: xs, _, h => dpList_tautFree xs (DP_tautFree h)

theorem dpList_varsIn {V : Fin n → Prop} :
    ∀ (xs : List (Fin n)) {Γ : CNF n}, TautFree Γ → VarsIn V Γ → VarsIn V (dpList xs Γ)
  | [], _, _, h => h
  | x :: xs, _, hT, hV => dpList_varsIn xs (DP_tautFree hT)
      (fun C hC l hl => (DP_varsIn (p := x) hT hV C hC l hl).1)

/-- No eliminated name occurs in `dpList xs Γ`. -/
theorem dpList_free : ∀ (xs : List (Fin n)) {Γ : CNF n}, TautFree Γ →
    ∀ x ∈ xs, ∀ C ∈ dpList xs Γ, ∀ l ∈ C, l.1 ≠ x
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | y :: xs, Γ, hT, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dpList_varsIn (V := fun z => z ≠ x) xs (DP_tautFree hT) (DP_free hT)
    · exact dpList_free xs (DP_tautFree hT) x hx

theorem empty_mem_dpList : ∀ (xs : List (Fin n)) {Γ : CNF n}, (∅ : Clause n) ∈ Γ →
    (∅ : Clause n) ∈ dpList xs Γ
  | [], _, h => h
  | _ :: xs, _, h => empty_mem_dpList xs (empty_mem_DP h)

theorem dpList_eq_self : ∀ (xs : List (Fin n)) {Γ : CNF n},
    (∀ x ∈ xs, ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ x) → dpList xs Γ = Γ
  | [], _, _ => rfl
  | x :: xs, Γ, h => by
    show dpList xs (DP x Γ) = Γ
    rw [DP_eq_self (h x List.mem_cons_self)]
    exact dpList_eq_self xs fun y hy => h y (List.mem_cons_of_mem _ hy)

/-! ### Definitions vanish -/

theorem mem_defClauses {z a b : Fin n} {g : Bool → Bool → Bool} {A : Clause n} :
    A ∈ defClauses z a b g ↔
      ∃ v : Fin n → Bool, v z ≠ g (v a) (v b) ∧
        A = ({z, a, b} : Finset (Fin n)).image fun i => (i, !v i) := by
  unfold defClauses
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

theorem mem_defClause {z a b i : Fin n} {v : Fin n → Bool} {c : Bool} :
    (i, c) ∈ (({z, a, b} : Finset (Fin n)).image fun i => (i, !v i)) ↔
      (i = z ∨ i = a ∨ i = b) ∧ c = !v i := by
  simp only [mem_image, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨hj, rfl⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨i, hj, rfl, rfl⟩

theorem defClauses_tautFree (z a b : Fin n) (g : Bool → Bool → Bool) :
    TautFree (defClauses z a b g) := by
  intro A hA hT
  obtain ⟨v, -, rfl⟩ := mem_defClauses.mp hA
  obtain ⟨x, h1, h2⟩ := hT
  have e1 := (mem_defClause.mp h1).2
  have e2 := (mem_defClause.mp h2).2
  rw [← e1] at e2
  exact Bool.noConfusion e2

theorem defClauses_mentions {z a b : Fin n} {g : Bool → Bool → Bool} {A : Clause n}
    (hA : A ∈ defClauses z a b g) : ∃ l ∈ A, l.1 = z := by
  obtain ⟨v, -, rfl⟩ := mem_defClauses.mp hA
  exact ⟨(z, !v z), mem_defClause.mpr ⟨Or.inl rfl, rfl⟩, rfl⟩

/-- **Eliminating a freshly defined name removes its definition and nothing else.** -/
theorem dp_define {Γ : CNF n} {z a b : Fin n} {g : Bool → Bool → Bool} (ha : a ≠ z) (hb : b ≠ z)
    (hz : ¬ Occurs Γ z) : DP z (Γ ∪ defClauses z a b g) = Γ := by
  have hfree : ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ z := by
    intro C hC l hl e
    exact hz ⟨C, hC, l.2, by rw [← e]; exact hl⟩
  have hdef : ∀ A ∈ Γ ∪ defClauses z a b g, ∀ q : Lit n, q.1 = z → q ∈ A →
      A ∈ defClauses z a b g := by
    intro A hA q hq hqA
    rcases mem_union.mp hA with hA | hA
    · exact absurd hq (hfree A hA q hqA)
    · exact hA
  ext C
  rw [mem_DP]
  constructor
  · rintro (⟨hC, hCf⟩ | ⟨q, A, B, hq, hA, hB, hqA, hqB, ht, rfl⟩)
    · rcases mem_union.mp hC with hC | hC
      · exact hC
      · obtain ⟨l, hl, e⟩ := defClauses_mentions hC
        exact absurd e (hCf l hl)
    · exfalso
      apply ht
      obtain ⟨v, hv, rfl⟩ := mem_defClauses.mp (hdef A hA q hq hqA)
      obtain ⟨w, hw, rfl⟩ := mem_defClauses.mp (hdef B hB q.neg hq hqB)
      obtain ⟨q1, q2⟩ := q
      simp only at hq
      subst hq
      have e1 := (mem_defClause.mp hqA).2
      have e2 := (mem_defClause.mp hqB).2
      simp only at e2
      -- `w q1 = !v q1`, so `g` takes different values at `(v a, v b)` and `(w a, w b)`
      have hvw : w q1 = !v q1 := by
        subst e1
        cases h : v q1 <;> cases h' : w q1 <;> simp_all
      have hg : g (v a) (v b) ≠ g (w a) (w b) := by
        intro e
        rw [hvw] at hw
        cases h1 : v q1 <;> cases h2 : g (v a) (v b) <;> simp_all
      have hab : v a ≠ w a ∨ v b ≠ w b := by
        by_contra hc
        push Not at hc
        exact hg (by rw [hc.1, hc.2])
      have key : ∀ i, i ≠ q1 → (i = a ∨ i = b) → v i ≠ w i →
          Taut (((({q1, a, b} : Finset (Fin n)).image fun i => (i, !v i)).erase (q1, q2)) ∪
            ((({q1, a, b} : Finset (Fin n)).image fun i => (i, !w i)).erase (Lit.neg (q1, q2)))) := by
        intro i hi hab' hne
        have mA : (i, !v i) ∈ ((({q1, a, b} : Finset (Fin n)).image fun i => (i, !v i)).erase
            (q1, q2)) :=
          mem_erase.mpr ⟨fun e => hi (Prod.mk.inj e).1, mem_defClause.mpr ⟨Or.inr hab', rfl⟩⟩
        have mB : (i, !w i) ∈ ((({q1, a, b} : Finset (Fin n)).image fun i => (i, !w i)).erase
            (Lit.neg (q1, q2))) :=
          mem_erase.mpr ⟨fun e => hi (Prod.mk.inj e).1, mem_defClause.mpr ⟨Or.inr hab', rfl⟩⟩
        cases h1 : v i <;> cases h2 : w i
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1] at mA; rw [h2] at mB
          exact ⟨i, mem_union_left _ mA, mem_union_right _ mB⟩
        · rw [h1] at mA; rw [h2] at mB
          exact ⟨i, mem_union_right _ mB, mem_union_left _ mA⟩
        · exact absurd (h1.trans h2.symm) hne
      rcases hab with hab | hab
      · exact key a ha (Or.inl rfl) hab
      · exact key b hb (Or.inr rfl) hab
  · intro hC
    exact Or.inl ⟨mem_union_left _ hC, hfree C hC⟩

/-! ### RUP additions lift through elimination -/

/-- **Lifting one RUP line.** If `Γ ⊢₁ C`, every clause of `DP_x(Γ ∪ {C})` is RUP with respect
to `DP_x(Γ)`. -/
theorem rup_lift {x : Fin n} {Γ : CNF n} {C : Clause n} (hΓ : TautFree Γ) (hC : ¬ Taut C)
    (h : RUP Γ C) : ∀ D ∈ DP x (insert C Γ), RUP (DP x Γ) D := by
  intro D hD
  have h1 : RUP Γ D := rup_of_mem_DP_insert hC (fun _ => h)
    (fun _ _ _ B hB _ _ => rup_res_of_rup_union hB (rup_superset h subset_union_left)) D hD
  exact rup_DP h1 (DP_free (hΓ.insert hC) D hD)

/-- `Adds Γ Γ' a`: `Γ'` is reached from `Γ` by `a` additions of non-tautological RUP clauses. -/
inductive Adds : CNF n → CNF n → ℕ → Prop where
  | refl (Γ : CNF n) : Adds Γ Γ 0
  | step {Γ Γ' : CNF n} {a : ℕ} {C : Clause n} : Adds Γ Γ' a → ¬ Taut C → RUP Γ' C →
      Adds Γ (insert C Γ') (a + 1)

theorem Adds.subset {Γ Γ' : CNF n} {a : ℕ} (h : Adds Γ Γ' a) : Γ ⊆ Γ' := by
  induction h with
  | refl => exact subset_rfl
  | step _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem Adds.tautFree {Γ Γ' : CNF n} {a : ℕ} (h : Adds Γ Γ' a) (hΓ : TautFree Γ) :
    TautFree Γ' := by
  induction h with
  | refl => exact hΓ
  | step _ hC _ ih => exact ih.insert hC

theorem Adds.trans {Γ Γ' Γ'' : CNF n} {a b : ℕ} (h : Adds Γ Γ' a) (h' : Adds Γ' Γ'' b) :
    Adds Γ Γ'' (a + b) := by
  induction h' with
  | refl => exact h
  | step _ hC hr ih => exact ih.step hC hr

/-- Adding a finite set of clauses each RUP with respect to the starting set. -/
theorem adds_finset (Pi : CNF n) (S : Finset (Clause n))
    (h : ∀ D ∈ S, ¬ Taut D ∧ RUP Pi D) : ∃ a, Adds Pi (Pi ∪ S) a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by rw [union_empty]; exact Adds.refl _⟩
  | insert D S _ ih =>
    obtain ⟨a, ha⟩ := ih fun E hE => h E (mem_insert_of_mem hE)
    obtain ⟨h1, h2⟩ := h D (mem_insert_self _ _)
    refine ⟨a + 1, ?_⟩
    rw [union_insert]
    exact ha.step h1 (SpareElimination.rup_mono subset_union_left h2)

/-- **Replaying additions on top of a larger set** costs at most the number of new clauses. -/
theorem Adds.absorb {Δ Δ' Pi : CNF n} {a : ℕ} (h : Adds Δ Δ' a) (hs : Δ ⊆ Pi) :
    ∃ b, b ≤ (Δ' \ Pi).card ∧ Adds Pi (Pi ∪ Δ') b := by
  classical
  induction h with
  | refl =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [union_eq_left.mpr hs]
    exact Adds.refl _
  | @step Δ'' b' C _ hC hr ih =>
    obtain ⟨b, hb, hA⟩ := ih
    by_cases hm : C ∈ Pi ∪ Δ''
    · refine ⟨b, hb.trans (card_le_card (sdiff_subset_sdiff (subset_insert _ _) subset_rfl)), ?_⟩
      have : Pi ∪ insert C Δ'' = Pi ∪ Δ'' := by
        rw [union_insert]
        exact insert_eq_of_mem hm
      rw [this]
      exact hA
    · refine ⟨b + 1, ?_, ?_⟩
      · have hn : C ∉ Pi := fun h => hm (mem_union_left _ h)
        have hn' : C ∉ Δ'' \ Pi := fun h => hm (mem_union_right _ (mem_sdiff.mp h).1)
        rw [insert_sdiff_of_notMem _ hn, card_insert_of_notMem hn']
        omega
      · rw [union_insert]
        exact hA.step hC (SpareElimination.rup_mono subset_union_right hr)

theorem adds_DP (x : Fin n) {Δ Δ' : CNF n} {a : ℕ} (hΔ : TautFree Δ) (h : Adds Δ Δ' a) :
    ∃ a', Adds (DP x Δ) (DP x Δ') a' := by
  induction h with
  | refl => exact ⟨0, Adds.refl _⟩
  | @step Δ'' b C hA hC hr ih =>
    obtain ⟨a', ha'⟩ := ih
    have hT : TautFree Δ'' := hA.tautFree hΔ
    obtain ⟨c, hc⟩ := adds_finset (DP x Δ'') (DP x (insert C Δ'')) fun D hD =>
      ⟨DP_tautFree (hT.insert hC) D hD, rup_lift hT hC hr D hD⟩
    rw [union_eq_right.mpr (DP_mono (subset_insert _ _))] at hc
    exact ⟨a' + c, ha'.trans hc⟩

theorem adds_dpList : ∀ (xs : List (Fin n)) {Δ Δ' : CNF n} {a : ℕ}, TautFree Δ → Adds Δ Δ' a →
    ∃ a', Adds (dpList xs Δ) (dpList xs Δ') a'
  | [], _, _, a, _, h => ⟨a, h⟩
  | x :: xs, _, _, _, hΔ, h => by
    obtain ⟨a', h'⟩ := adds_DP x hΔ h
    exact adds_dpList xs (DP_tautFree hΔ) h'

/-! ### Size of the projected database -/

theorem le_dpCard (K : ℕ) : K ≤ dpCard K := by unfold dpCard; omega

theorem dpCard_iter_mono_arg : ∀ (m : ℕ) {K K' : ℕ}, K ≤ K' → dpCard^[m] K ≤ dpCard^[m] K'
  | 0, _, _, h => h
  | m + 1, _, _, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact dpCard_iter_mono_arg m (dpCard_mono h)

theorem dpCard_iter_mono_count {m m' : ℕ} (h : m ≤ m') (K : ℕ) : dpCard^[m] K ≤ dpCard^[m'] K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  refine dpCard_iter_mono_arg m ?_
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_dpCard _)

/-- `3 · dpCard^[t] K ≤ (3K)^(2^t)`. -/
theorem dpCard_iter_le (K : ℕ) : ∀ t : ℕ, 3 * dpCard^[t] K ≤ (3 * K) ^ 2 ^ t
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := dpCard_iter_le K t
    set y := dpCard^[t] K
    have h1 : y ≤ y * y := Nat.le_mul_self y
    have h2 : 3 * dpCard y ≤ (3 * y) * (3 * y) := by unfold dpCard; nlinarith
    calc 3 * dpCard y ≤ (3 * y) * (3 * y) := h2
      _ ≤ (3 * K) ^ 2 ^ t * (3 * K) ^ 2 ^ t := Nat.mul_le_mul ih ih
      _ = (3 * K) ^ 2 ^ (t + 1) := by rw [← pow_add, pow_succ, mul_two]

open Classical in
/-- **The tower.** If at most `t` names of `xs` occur in `Γ`, then
`|dpList xs Γ| ≤ dpCard^[t] |Γ|`. -/
theorem card_dpList_le : ∀ (xs : List (Fin n)) {Γ : CNF n} {t : ℕ}, TautFree Γ →
    (xs.toFinset.filter fun x => Occurs Γ x).card ≤ t → (dpList xs Γ).card ≤ dpCard^[t] Γ.card
  | [], Γ, t, _, _ => by
    show Γ.card ≤ _
    exact dpCard_iter_mono_count (Nat.zero_le t) _
  | x :: xs, Γ, t, hT, ht => by
    show (dpList xs (DP x Γ)).card ≤ _
    have hsub : (xs.toFinset.filter fun y => Occurs Γ y) ⊆
        ((x :: xs).toFinset.filter fun y => Occurs Γ y) := by
      intro y hy
      simp only [mem_filter, List.mem_toFinset, List.mem_cons] at hy ⊢
      exact ⟨Or.inr hy.1, hy.2⟩
    by_cases hx : Occurs Γ x
    · -- `x` occurs: one squaring, and `x` no longer counts
      have hocc : ∀ y, Occurs (DP x Γ) y → Occurs Γ y ∧ y ≠ x := by
        rintro y ⟨C, hC, c, hc⟩
        have := DP_varsIn (V := fun z => Occurs Γ z) (p := x) hT
          (fun D hD l hl => ⟨D, hD, l.2, hl⟩) C hC (y, c) hc
        exact this
      have hcount : (xs.toFinset.filter fun y => Occurs (DP x Γ) y).card + 1 ≤ t := by
        have hs : (xs.toFinset.filter fun y => Occurs (DP x Γ) y) ⊆
            ((x :: xs).toFinset.filter fun y => Occurs Γ y).erase x := by
          intro y hy
          simp only [mem_filter, List.mem_toFinset] at hy
          obtain ⟨h1, h2⟩ := hocc y hy.2
          simp only [mem_erase, mem_filter, List.mem_toFinset, List.mem_cons]
          exact ⟨h2, Or.inr hy.1, h1⟩
        have hxm : x ∈ ((x :: xs).toFinset.filter fun y => Occurs Γ y) := by
          simp [hx]
        have := card_le_card hs
        rw [card_erase_of_mem hxm] at this
        have := card_pos.mpr ⟨x, hxm⟩
        omega
      have ih := card_dpList_le xs (DP_tautFree (p := x) hT) (le_refl _)
      calc (dpList xs (DP x Γ)).card
          ≤ dpCard^[(xs.toFinset.filter fun y => Occurs (DP x Γ) y).card] (DP x Γ).card := ih
        _ ≤ dpCard^[(xs.toFinset.filter fun y => Occurs (DP x Γ) y).card] (dpCard Γ.card) :=
          dpCard_iter_mono_arg _ (card_DP_le x Γ)
        _ = dpCard^[(xs.toFinset.filter fun y => Occurs (DP x Γ) y).card + 1] Γ.card := by
          rw [Function.iterate_succ_apply]
        _ ≤ dpCard^[t] Γ.card := dpCard_iter_mono_count hcount _
    · have hfree : ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ x := by
        intro C hC l hl e
        exact hx ⟨C, hC, l.2, by rw [← e]; exact hl⟩
      rw [DP_eq_self hfree]
      exact card_dpList_le xs hT ((card_le_card hsub).trans ht)

/-! ### In-place extended resolution with RUP lines and tainted names -/

open Classical in
/-- At most `t` of the tainted names `T` occur in `Γ`, and `|Γ| ≤ M`. -/
def Bounded (t M : ℕ) (Γ : CNF n) (T : List (Fin n)) : Prop :=
  (T.toFinset.filter fun x => Occurs Γ x).card ≤ t ∧ Γ.card ≤ M


/-- Resolution and weakening steps are RUP steps. -/
theorem rup_of_resStep {Γ : CNF n} {C : Clause n} (h : ResStep Γ C) : RUP Γ C := by
  rcases h.2 with ⟨B, hB, hBC⟩ | ⟨p, B₀, h₀, B₁, h₁, hp, hq, s₀, s₁⟩
  · exact SpareElimination.rup_of_subset hB hBC
  · exact Hosting.rup_of_res h₀ h₁ hp hq s₀ s₁

/-! ### Two more facts about elimination -/

/-- Eliminating a name that does not occur is a no-op, wherever it sits in the list. -/
theorem dpList_filter_ne : ∀ (T : List (Fin n)) {Γ : CNF n} {z : Fin n}, TautFree Γ →
    ¬ Occurs Γ z → dpList (T.filter fun x => x ≠ z) Γ = dpList T Γ
  | [], _, _, _, _ => rfl
  | x :: xs, Γ, z, hT, hz => by
    have hfree : ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ z := by
      intro C hC l hl e
      exact hz ⟨C, hC, l.2, by rw [← e]; exact hl⟩
    by_cases hx : x = z
    · subst hx
      rw [List.filter_cons_of_neg (by simp)]
      show _ = dpList xs (DP x Γ)
      rw [DP_eq_self hfree]
      exact dpList_filter_ne xs hT hz
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      show dpList _ (DP x Γ) = dpList xs (DP x Γ)
      refine dpList_filter_ne xs (DP_tautFree hT) ?_
      rintro ⟨C, hC, c, hc⟩
      exact (DP_varsIn (V := fun y => y ≠ z) (p := x) hT (fun D hD l hl => hfree D hD l hl)
        C hC (z, c) hc).1 rfl

/-- Clauses avoiding the eliminated name pass through elimination unchanged. -/
theorem DP_union_free {x : Fin n} {Γ Δ : CNF n} (h : ∀ D ∈ Δ, ∀ l ∈ D, l.1 ≠ x) :
    DP x (Γ ∪ Δ) = DP x Γ ∪ Δ := by
  ext C
  simp only [mem_union, mem_DP]
  constructor
  · rintro (⟨hC | hC, hCf⟩ | ⟨q, A, B, hq, hA, hB, hqA, hqB, rest⟩)
    · exact Or.inl (Or.inl ⟨hC, hCf⟩)
    · exact Or.inr hC
    · rcases hA with hA | hA
      swap
      · exact absurd hq (h A hA q hqA)
      rcases hB with hB | hB
      swap
      · exact absurd (show q.neg.1 = x from hq) (h B hB q.neg hqB)
      exact Or.inl (Or.inr ⟨q, A, B, hq, hA, hB, hqA, hqB, rest⟩)
  · rintro ((⟨hC, hCf⟩ | ⟨q, A, B, hq, hA, hB, rest⟩) | hC)
    · exact Or.inl ⟨Or.inl hC, hCf⟩
    · exact Or.inr ⟨q, A, B, hq, Or.inl hA, Or.inl hB, rest⟩
    · exact Or.inl ⟨Or.inr hC, h C hC⟩

theorem dpList_union_free : ∀ (T : List (Fin n)) {Γ Δ : CNF n},
    (∀ D ∈ Δ, ∀ l ∈ D, l.1 ∉ T) → dpList T (Γ ∪ Δ) = dpList T Γ ∪ Δ
  | [], _, _, _ => rfl
  | x :: xs, Γ, Δ, h => by
    show dpList xs (DP x (Γ ∪ Δ)) = dpList xs (DP x Γ) ∪ Δ
    rw [DP_union_free fun D hD l hl e => h D hD l hl (e ▸ List.mem_cons_self)]
    exact dpList_union_free xs fun D hD l hl hm => h D hD l hl (List.mem_cons_of_mem _ hm)

/-! ### Clauses read through a meaning map as `Res(PC_d)` lines -/

section Sim

open DegreeSize ERDepth DRATNonlin

variable {n₀ : ℕ}

/-- **The line of a clause** read through the meaning map `Φ`: the failure indicators of its
falsifying literals, `Φ_x = !b` for `(x, b) ∈ C`. -/
noncomputable def line (Φ : Vertex n₀ → Vertex n) (C : Clause n) : PLine n₀ :=
  litLG Φ (Clausal.negate C)

/-- The coordinate `x` of `Φ` has degree `≤ d`. -/
def Good (d : ℕ) (Φ : Vertex n₀ → Vertex n) (x : Fin n) : Prop := DegLE (ZMod 2) d (coordG Φ x)

theorem card_lits_le (s : Finset (Lit n)) : s.card ≤ 2 * n := by
  have := Finset.card_le_univ s
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

theorem litG_add_neg (Φ : Vertex n₀ → Vertex n) (x : Lit n) :
    litG Φ x + litG Φ x.neg = 1 := by
  obtain ⟨i, b⟩ := x
  rw [show Lit.neg (i, b) = (i, !b) from rfl, litG_not Φ i b, add_assoc,
    DegreeSize.f2_add_self, add_zero]

theorem litG_neg (Φ : Vertex n₀ → Vertex n) (x : Lit n) : litG Φ x.neg = 1 + litG Φ x := by
  obtain ⟨i, b⟩ := x
  have := litG_not Φ i (!b)
  rw [Bool.not_not] at this
  exact this

theorem line_empty (Φ : Vertex n₀ → Vertex n) : line Φ ∅ = [] := by
  simp [line, Clausal.negate, litLG_empty]

variable {d E : ℕ} {G : Finset (Pattern n₀)}

/-- **Unit propagation, replayed in `Res(PC_d)`.** If propagation on `S ∪ units c` from the trail
`a` reaches a conflict, the line of the face `a ∪ c` is derivable from the lines of `S`, with at
most `2n + 1 − |a ∪ c|` new lines (one per newly set literal, plus one). -/
theorem prop_sim (Φ : Vertex n₀ → Vertex n) (S : CNF n) (c : Finset (Lit n))
    (hSd : ∀ K ∈ S, ∀ l ∈ K, Good d Φ l.1) (hcd : ∀ l ∈ c, Good d Φ l.1) :
    ∀ a : Finset (Lit n), Clausal.Propagate (S ∪ Clausal.units c) a → (∀ l ∈ a, Good d Φ l.1) →
      ∀ Lp : List (PLine n₀), PChecked d E G Lp → (∀ K ∈ S, line Φ K ∈ Lp) →
      ∃ Lp' : List (PLine n₀), PChecked d E G Lp' ∧ litLG Φ (a ∪ c) ∈ Lp' ∧
        (∀ A ∈ Lp, A ∈ Lp') ∧ Lp'.length + (a ∪ c).card ≤ Lp.length + 2 * n + 1 := by
  intro a h
  induction h with
  | @conflict a K hK hall =>
    intro ha Lp hL hS
    have hdeg : ∀ g ∈ litLG Φ (a ∪ c), DegLE (ZMod 2) d g := fun g hg => by
      obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
      exact degLE_litG (by rcases mem_union.mp hib with h | h; exacts [ha _ h, hcd _ h])
    have hcard := card_lits_le (a ∪ c)
    rcases mem_union.mp hK with hK | hK
    · refine ⟨_ :: Lp, hL.weak (hS K hK) (fun g hg => ?_) hdeg, List.mem_cons_self,
        fun A hA => List.mem_cons_of_mem _ hA, by simp; omega⟩
      obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
      have h2 := hall _ (Clausal.mem_negate.mp hib)
      rw [Clausal.neg_neg] at h2
      exact mem_errSpan_of_mem E (litG_mem_litLG (mem_union_left _ h2))
    · obtain ⟨x, hx, rfl⟩ := Clausal.mem_units.mp hK
      have hxa : x.neg ∈ a := hall x (mem_singleton_self x)
      refine ⟨_ :: Lp, hL.null ?_ hdeg, List.mem_cons_self,
        fun A hA => List.mem_cons_of_mem _ hA, by simp; omega⟩
      have h1 := mem_errSpan_of_mem E (litG_mem_litLG (Φ := Φ) (mem_union_right a hx))
      have h2 := mem_errSpan_of_mem E (litG_mem_litLG (Φ := Φ) (mem_union_left c hxa))
      have := Submodule.add_mem _ h1 h2
      rwa [litG_add_neg] at this
  | @unit a K l hK hl hall _ ih =>
    intro ha Lp hL hS
    have hdeg : ∀ g ∈ litLG Φ (a ∪ c), DegLE (ZMod 2) d g := fun g hg => by
      obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
      exact degLE_litG (by rcases mem_union.mp hib with h | h; exacts [ha _ h, hcd _ h])
    have hgl : Good d Φ l.1 := by
      rcases mem_union.mp hK with hK | hK
      · exact hSd K hK l hl
      · obtain ⟨x, hx, rfl⟩ := Clausal.mem_units.mp hK
        rw [mem_singleton.mp hl]
        exact hcd x hx
    have ha' : ∀ l' ∈ insert l a, Good d Φ l'.1 := fun l' hl' => by
      rcases mem_insert.mp hl' with rfl | h
      exacts [hgl, ha l' h]
    by_cases hin : l ∈ a ∪ c
    · have e : insert l a ∪ c = a ∪ c := by rw [insert_union]; exact insert_eq_of_mem hin
      obtain ⟨Lp', h1, h2, h3, h4⟩ := ih ha' Lp hL hS
      rw [e] at h2 h4
      exact ⟨Lp', h1, h2, h3, h4⟩
    have hKS : K ∈ S := by
      rcases mem_union.mp hK with hK | hK
      · exact hK
      · obtain ⟨x, hx, rfl⟩ := Clausal.mem_units.mp hK
        rw [mem_singleton.mp hl] at hin
        exact absurd (mem_union_right a hx) hin
    by_cases hneg : l.neg ∈ a ∪ c
    · have hcard := card_lits_le (a ∪ c)
      refine ⟨_ :: Lp, hL.weak (hS K hKS) (fun g hg => ?_) hdeg, List.mem_cons_self,
        fun A hA => List.mem_cons_of_mem _ hA, by simp; omega⟩
      obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
      have hib' := Clausal.mem_negate.mp hib
      by_cases e : Lit.neg ib = l
      · have : ib = l.neg := by rw [← e, Clausal.neg_neg]
        rw [this]
        exact mem_errSpan_of_mem E (litG_mem_litLG hneg)
      · have h2 := hall _ hib' e
        rw [Clausal.neg_neg] at h2
        exact mem_errSpan_of_mem E (litG_mem_litLG (mem_union_left _ h2))
    · obtain ⟨Lp', h1, h2, h3, h4⟩ := ih ha' Lp hL hS
      rw [insert_union, card_insert_of_notMem hin] at h4
      rw [insert_union] at h2
      refine ⟨_ :: Lp', h1.res (u := litG Φ l) (degLE_litG hgl) h2 (h3 _ (hS K hKS))
        (fun g hg => ?_) (fun g hg => ?_) hdeg, List.mem_cons_self,
        fun A hA => List.mem_cons_of_mem _ (h3 A hA), by simp; omega⟩
      · obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
        rcases mem_insert.mp hib with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (litG_mem_litLG h)
      · obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg
        have hib' := Clausal.mem_negate.mp hib
        by_cases e : Lit.neg ib = l
        · left
          have : ib = l.neg := by rw [← e, Clausal.neg_neg]
          rw [this, litG_neg]
        · right
          have h2 := hall _ hib' e
          rw [Clausal.neg_neg] at h2
          exact litG_mem_litLG (mem_union_left _ h2)

/-- **A RUP line costs at most `2n + 1` lines of `Res(PC_d)`.** -/
theorem rup_sim (Φ : Vertex n₀ → Vertex n) {S : CNF n} {C : Clause n}
    (hSd : ∀ K ∈ S, ∀ l ∈ K, Good d Φ l.1) (hCd : ∀ l ∈ C, Good d Φ l.1) (h : RUP S C)
    {Lp : List (PLine n₀)} (hL : PChecked d E G Lp) (hS : ∀ K ∈ S, line Φ K ∈ Lp) :
    ∃ Lp' : List (PLine n₀), PChecked d E G Lp' ∧ line Φ C ∈ Lp' ∧ (∀ A ∈ Lp, A ∈ Lp') ∧
      Lp'.length ≤ Lp.length + (2 * n + 1) := by
  have hp := Clausal.rup_iff_propagate.mp h
  obtain ⟨Lp', h1, h2, h3, h4⟩ := prop_sim Φ S (Clausal.negate C) hSd
    (fun l hl => hCd (Lit.neg l) (Clausal.mem_negate.mp hl)) ∅ hp (by simp) Lp hL hS
  rw [empty_union] at h2
  exact ⟨Lp', h1, h2, h3, by omega⟩

/-- **RUP additions, replayed.** -/
theorem adds_sim (Φ : Vertex n₀ → Vertex n) {Δ X : CNF n} {b : ℕ} (h : Adds Δ X b)
    (hXd : ∀ D ∈ X, ∀ l ∈ D, Good d Φ l.1) {Lp : List (PLine n₀)} (hL : PChecked d E G Lp)
    (hΔ : ∀ D ∈ Δ, line Φ D ∈ Lp) :
    ∃ Lp' : List (PLine n₀), PChecked d E G Lp' ∧ (∀ D ∈ X, line Φ D ∈ Lp') ∧
      Lp'.length ≤ Lp.length + b * (2 * n + 1) := by
  induction h with
  | refl => exact ⟨Lp, hL, hΔ, by simp⟩
  | @step Δ'' b C _ _ hr ih =>
    obtain ⟨Lp', h1, h2, h3⟩ := ih fun D hD => hXd D (mem_insert_of_mem hD)
    obtain ⟨Lp'', g1, g2, g3, g4⟩ := rup_sim Φ (fun K hK => hXd K (mem_insert_of_mem hK))
      (hXd C (mem_insert_self _ _)) hr h1 h2
    refine ⟨Lp'', g1, fun D hD => ?_, by rw [Nat.succ_mul]; omega⟩
    rcases mem_insert.mp hD with rfl | hD
    exacts [g2, g3 _ (h2 D hD)]

/-! ### Definitions -/

/-- The meaning map after the definition `z ↔ g(a, b)`. -/
def upd (Φ : Vertex n₀ → Vertex n) (z a b : Fin n) (g : Bool → Bool → Bool) :
    Vertex n₀ → Vertex n :=
  fun v => Function.update (Φ v) z (g (Φ v a) (Φ v b))

theorem upd_ne {Φ : Vertex n₀ → Vertex n} {z a b i : Fin n} {g : Bool → Bool → Bool}
    (h : i ≠ z) (v : Vertex n₀) : upd Φ z a b g v i = Φ v i := by
  simp [upd, Function.update_of_ne h]

theorem coordG_upd_ne {Φ : Vertex n₀ → Vertex n} {z a b i : Fin n} {g : Bool → Bool → Bool}
    (h : i ≠ z) : coordG (upd Φ z a b g) i = coordG Φ i := by
  funext v
  simp only [coordG, upd_ne h]

/-- A clause not mentioning `z` reads the same line before and after redefining `z`. -/
theorem line_upd {Φ : Vertex n₀ → Vertex n} {z a b : Fin n} {g : Bool → Bool → Bool}
    {C : Clause n} (hC : ∀ l ∈ C, l.1 ≠ z) : line (upd Φ z a b g) C = line Φ C := by
  refine litLG_congr fun ib hib v => upd_ne ?_ v
  exact hC (Lit.neg ib) (Clausal.mem_negate.mp hib)

theorem card_defClauses_le (z a b : Fin n) (g : Bool → Bool → Bool) :
    (defClauses z a b g).card ≤ 4 := by
  classical
  let f : Bool × Bool → Clause n := fun p => ({z, a, b} : Finset (Fin n)).image
    fun i => (i, !(if i = z then !g p.1 p.2 else if i = a then p.1 else p.2))
  have hsub : defClauses z a b g ⊆ (univ : Finset (Bool × Bool)).image f := by
    intro A hA
    obtain ⟨v, hv, rfl⟩ := mem_defClauses.mp hA
    refine mem_image.mpr ⟨(v a, v b), mem_univ _, ?_⟩
    refine Finset.image_congr fun i hi => ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi
    simp only [Prod.mk.injEq, true_and]
    by_cases hz : i = z
    · subst hz
      simp only [if_true]
      cases h1 : v i <;> cases h2 : g (v a) (v b) <;> simp_all
    · rw [if_neg hz]
      by_cases ha : i = a
      · subst ha; simp
      · rw [if_neg ha]
        rcases hi with h | h | h
        · exact absurd h hz
        · exact absurd h ha
        · subst h; rfl
  calc (defClauses z a b g).card ≤ ((univ : Finset (Bool × Bool)).image f).card :=
        card_le_card hsub
    _ ≤ (univ : Finset (Bool × Bool)).card := card_image_le
    _ = 4 := rfl

/-- **The clauses of a kept definition have no common zero** under the new map: one
Nullstellensatz line of degree `≤ 3d` each. -/
theorem def_null (hE : 3 * d ≤ E) {Φ : Vertex n₀ → Vertex n} {z a b : Fin n}
    {g : Bool → Bool → Bool} (ha : a ≠ z) (hb : b ≠ z) {D : Clause n}
    (hD : D ∈ defClauses z a b g)
    (hdeg : ∀ g' ∈ line (upd Φ z a b g) D, DegLE (ZMod 2) d g') :
    (1 : Vertex n₀ → ZMod 2) ∈ errSpan (line (upd Φ z a b g) D) E := by
  classical
  set Φ' := upd Φ z a b g with hΦ'
  set l := line Φ' D with hl
  obtain ⟨w, hw, rfl⟩ := mem_defClauses.mp hD
  have hnot : ∀ v, ¬ l.Sol v := by
    intro v hv
    have hs := (sol_litLG Φ' _ v).mp hv
    have key : ∀ i, (i = z ∨ i = a ∨ i = b) → Φ' v i = w i := by
      intro i hi
      have hm : (i, w i) ∈ Clausal.negate
          (({z, a, b} : Finset (Fin n)).image fun i => (i, !w i)) := by
        rw [Clausal.mem_negate]
        exact mem_defClause.mpr ⟨hi, rfl⟩
      exact hs _ hm
    have hz := key z (Or.inl rfl)
    have ha' := key a (Or.inr (Or.inl rfl))
    have hb' := key b (Or.inr (Or.inr rfl))
    rw [hΦ', upd_ne ha] at ha'
    rw [hΦ', upd_ne hb] at hb'
    simp only [hΦ', upd, Function.update_self] at hz
    rw [ha', hb'] at hz
    exact hw hz.symm
  have hprod : (l.map fun g => 1 + g).prod = 0 := by
    funext v
    rw [DRATDeg.prod_one_add, if_neg (hnot v)]
    rfl
  have h1 := DRATDeg.one_add_prod_mem_errSpanR l hdeg
  rw [hprod, add_zero] at h1
  have hlen : l.length ≤ 3 := by
    rw [hl, line, length_litLG]
    exact (card_image_le.trans card_image_le).trans Finset.card_le_three
  exact errSpan_mono _ (by nlinarith) h1

end Sim

/-! ### In-place ER with kept and eliminated names -/

section Run

open DegreeSize ERDepth DRATNonlin

variable {n₀ : ℕ}

/-- **In-place extended resolution with RUP lines, kept and eliminated names.**
`KRun d B F Φ₀ Γ T Φ k`: the database `Γ` is reached from `F` in `k` steps; `Φ` is the current
meaning of every name as a function of the `n₀` original variables (`Φ₀` at the start); `T`
lists the *eliminated* names (newest first). Steps:

* a RUP line (then `B` must hold of the new database and `T`);
* deletion of a present clause;
* `high`: a definition `z ↔ g(a, b)` of a name occurring in no present clause, any gate, any
  arguments; `z` becomes eliminated;
* `kept`: the same, provided `a`, `b` are not eliminated and the new meaning of `z` has
  `𝔽₂`-degree `≤ d`; `z` becomes kept. -/
inductive KRun (d : ℕ) (B : CNF n → List (Fin n) → Prop) (F : CNF n)
    (Φ₀ : Vertex n₀ → Vertex n) : CNF n → List (Fin n) → (Vertex n₀ → Vertex n) → ℕ → Prop where
  | start : KRun d B F Φ₀ F [] Φ₀ 0
  | rup {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex n₀ → Vertex n} {k : ℕ} {C : Clause n} :
      KRun d B F Φ₀ Γ T Φ k → ¬ Taut C → RUP Γ C → B (insert C Γ) T →
      KRun d B F Φ₀ (insert C Γ) T Φ (k + 1)
  | del {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex n₀ → Vertex n} {k : ℕ} (C : Clause n) :
      KRun d B F Φ₀ Γ T Φ k → C ∈ Γ → KRun d B F Φ₀ (Γ.erase C) T Φ (k + 1)
  | high {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex n₀ → Vertex n} {k : ℕ} (z a b : Fin n)
      (g : Bool → Bool → Bool) : KRun d B F Φ₀ Γ T Φ k → a ≠ z → b ≠ z → ¬ Occurs Γ z →
      KRun d B F Φ₀ (Γ ∪ defClauses z a b g) (z :: T) (upd Φ z a b g) (k + 4)
  | kept {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex n₀ → Vertex n} {k : ℕ} (z a b : Fin n)
      (g : Bool → Bool → Bool) : KRun d B F Φ₀ Γ T Φ k → a ≠ z → b ≠ z → ¬ Occurs Γ z →
      a ∉ T → b ∉ T → DegLE (ZMod 2) d (coordG (upd Φ z a b g) z) →
      KRun d B F Φ₀ (Γ ∪ defClauses z a b g) (T.filter fun x => x ≠ z) (upd Φ z a b g) (k + 4)

/-- **The invariant.** Along a run, the database is tautology-free, every kept name has a meaning
of degree `≤ d`, and every clause of the projected database `dpList T Γ`, read through `Φ`, is a
line of a `Res(PC_d)` derivation from `G` (multipliers of degree `≤ 3d`) with at most
`|Lp₀| + k ((2n + 1) dpCard^[t] M + 1)` lines. -/
theorem krun_translate {d t M : ℕ} {B : CNF n → List (Fin n) → Prop} {F : CNF n}
    {Φ₀ : Vertex n₀ → Vertex n} {G : Finset (Pattern n₀)} {Lp₀ : List (PLine n₀)}
    (hF : TautFree F) (hΦ₀ : ∀ i, Good d Φ₀ i) (hL₀ : PChecked d (3 * d) G Lp₀)
    (hF₀ : ∀ C ∈ F, line Φ₀ C ∈ Lp₀) (hB : ∀ Γ T, B Γ T → Bounded t M Γ T)
    {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex n₀ → Vertex n} {k : ℕ}
    (H : KRun d B F Φ₀ Γ T Φ k) :
    TautFree Γ ∧ (∀ i, i ∉ T → Good d Φ i) ∧ ∃ Lp : List (PLine n₀),
      PChecked d (3 * d) G Lp ∧ (∀ C ∈ dpList T Γ, line Φ C ∈ Lp) ∧
      Lp.length ≤ Lp₀.length + k * ((2 * n + 1) * dpCard^[t] M + 1) := by
  induction H with
  | start => exact ⟨hF, fun i _ => hΦ₀ i, Lp₀, hL₀, hF₀, by simp⟩
  | @rup Γ T Φ k C _ hC hr hBd ih =>
    obtain ⟨hT, hgood, Lp, hL, hlines, hlen⟩ := ih
    obtain ⟨a', ha'⟩ := adds_dpList T hT (Adds.step (Adds.refl Γ) hC hr)
    obtain ⟨b, hb, hAb⟩ := ha'.absorb (subset_refl (dpList T Γ))
    have hT' : TautFree (insert C Γ) := hT.insert hC
    have hXd : ∀ D ∈ dpList T Γ ∪ dpList T (insert C Γ), ∀ l ∈ D, Good d Φ l.1 := by
      intro D hD l hl
      refine hgood _ fun hm => ?_
      rcases mem_union.mp hD with hD | hD
      · exact dpList_free T hT l.1 hm D hD l hl rfl
      · exact dpList_free T hT' l.1 hm D hD l hl rfl
    obtain ⟨Lp', h1, h2, h3⟩ := adds_sim Φ hAb hXd hL hlines
    have hcard : (dpList T (insert C Γ)).card ≤ dpCard^[t] M :=
      (card_dpList_le T hT' (hB _ _ hBd).1).trans (dpCard_iter_mono_arg t (hB _ _ hBd).2)
    have hbD : b ≤ dpCard^[t] M := (hb.trans (card_le_card sdiff_subset)).trans hcard
    have hb' : b * (2 * n + 1) ≤ (2 * n + 1) * dpCard^[t] M := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hbD
    refine ⟨hT', hgood, Lp', h1, fun D hD => h2 D (mem_union_right _ hD), ?_⟩
    rw [Nat.succ_mul]
    omega
  | @del Γ T Φ k C _ _ ih =>
    obtain ⟨hT, hgood, Lp, hL, hlines, hlen⟩ := ih
    refine ⟨fun D hD => hT D (mem_of_mem_erase hD), hgood, Lp, hL,
      fun D hD => hlines D (dpList_mono T (erase_subset _ _) hD), ?_⟩
    rw [Nat.succ_mul]
    omega
  | @high Γ T Φ k z a b g _ ha hb hz ih =>
    obtain ⟨hT, hgood, Lp, hL, hlines, hlen⟩ := ih
    have hfree : ∀ D ∈ Γ, ∀ l ∈ D, l.1 ≠ z := fun D hD l hl e =>
      hz ⟨D, hD, l.2, by rw [← e]; exact hl⟩
    refine ⟨?_, fun i hi => ?_, Lp, hL, fun D hD => ?_, ?_⟩
    · intro D hD
      rcases mem_union.mp hD with hD | hD
      exacts [hT D hD, defClauses_tautFree z a b g D hD]
    · have hiz : i ≠ z := fun e => hi (e ▸ List.mem_cons_self)
      unfold Good
      rw [coordG_upd_ne hiz]
      exact hgood i fun hm => hi (List.mem_cons_of_mem _ hm)
    · have e : dpList (z :: T) (Γ ∪ defClauses z a b g) = dpList T Γ := by
        show dpList T (DP z (Γ ∪ defClauses z a b g)) = _
        rw [dp_define ha hb hz]
      rw [e] at hD
      rw [line_upd (dpList_varsIn (V := fun x => x ≠ z) T hT hfree D hD)]
      exact hlines D hD
    · have : k * ((2 * n + 1) * dpCard^[t] M + 1) ≤
          (k + 4) * ((2 * n + 1) * dpCard^[t] M + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  | @kept Γ T Φ k z a b g _ ha hb hz haT hbT hdz ih =>
    classical
    obtain ⟨hT, hgood, Lp, hL, hlines, hlen⟩ := ih
    have hfree : ∀ D ∈ Γ, ∀ l ∈ D, l.1 ≠ z := fun D hD l hl e =>
      hz ⟨D, hD, l.2, by rw [← e]; exact hl⟩
    set T' := T.filter fun x => x ≠ z with hT'def
    set Φ' := upd Φ z a b g with hΦ'
    have hmemT' : ∀ i, i ∈ T' ↔ i ∈ T ∧ i ≠ z := fun i => by simp [hT'def, List.mem_filter]
    have hgood' : ∀ i, i ∉ T' → Good d Φ' i := by
      intro i hi
      by_cases hiz : i = z
      · rw [hiz]; exact hdz
      · unfold Good
        rw [hΦ', coordG_upd_ne hiz]
        exact hgood i fun hm => hi ((hmemT' i).mpr ⟨hm, hiz⟩)
    have hdefvars : ∀ D ∈ defClauses z a b g, ∀ l ∈ D, l.1 = z ∨ l.1 = a ∨ l.1 = b := by
      intro D hD l hl
      obtain ⟨w, -, rfl⟩ := mem_defClauses.mp hD
      exact (mem_defClause.mp hl).1
    have e : dpList T' (Γ ∪ defClauses z a b g) = dpList T Γ ∪ defClauses z a b g := by
      rw [dpList_union_free T' fun D hD l hl hm => ?_, dpList_filter_ne T hT hz]
      have := (hmemT' _).mp hm
      rcases hdefvars D hD l hl with h | h | h
      · exact this.2 h
      · exact haT (h ▸ this.1)
      · exact hbT (h ▸ this.1)
    set l := (defClauses z a b g).toList.map fun D => line Φ' D with hl
    have hcheck : PChecked d (3 * d) G (l ++ Lp) := by
      refine pChecked_append_of hL l fun A hA => ?_
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hA
      have hD' := Finset.mem_toList.mp hD
      have hd : ∀ g' ∈ line Φ' D, DegLE (ZMod 2) d g' := by
        intro g' hg'
        obtain ⟨ib, hib, rfl⟩ := mem_litLG.mp hg'
        refine degLE_litG ?_
        have hv := hdefvars D hD' _ (Clausal.mem_negate.mp hib)
        refine hgood' _ fun hm => ?_
        have := (hmemT' _).mp hm
        rcases hv with h | h | h
        · exact this.2 h
        · exact haT (h ▸ this.1)
        · exact hbT (h ▸ this.1)
      exact ⟨hd, Or.inr (Or.inl (def_null le_rfl ha hb hD' hd))⟩
    refine ⟨?_, hgood', l ++ Lp, hcheck, fun D hD => ?_, ?_⟩
    · intro D hD
      rcases mem_union.mp hD with hD | hD
      exacts [hT D hD, defClauses_tautFree z a b g D hD]
    · rw [e] at hD
      rcases mem_union.mp hD with hD | hD
      · refine List.mem_append_right _ ?_
        rw [hΦ', line_upd (dpList_varsIn (V := fun x => x ≠ z) T hT hfree D hD)]
        exact hlines D hD
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨D, Finset.mem_toList.mpr hD, rfl⟩)
    · have h4 : l.length ≤ 4 := by
        rw [hl, List.length_map, Finset.length_toList]
        exact card_defClauses_le z a b g
      have : k * ((2 * n + 1) * dpCard^[t] M + 1) + 4 ≤
          (k + 4) * ((2 * n + 1) * dpCard^[t] M + 1) := by nlinarith
      rw [List.length_append]
      omega

/-- **Main theorem.** A run reaching the empty clause, with at most `t` eliminated names
occurring and at most `M` clauses after every RUP line, gives a `Res(PC_d)` refutation of `G`
over `𝔽₂` (the library's `PRefutation d (3d)`) with at most
`|Lp₀| + k ((2n + 1) dpCard^[t] M + 1)` lines. -/
theorem krun_refutes {d t M : ℕ} {B : CNF n → List (Fin n) → Prop} {F : CNF n}
    {Φ₀ : Vertex n₀ → Vertex n} {G : Finset (Pattern n₀)} {Lp₀ : List (PLine n₀)}
    (hF : TautFree F) (hΦ₀ : ∀ i, Good d Φ₀ i) (hL₀ : PChecked d (3 * d) G Lp₀)
    (hF₀ : ∀ C ∈ F, line Φ₀ C ∈ Lp₀) (hB : ∀ Γ T, B Γ T → Bounded t M Γ T)
    {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex n₀ → Vertex n} {k : ℕ}
    (H : KRun d B F Φ₀ Γ T Φ k) (he : (∅ : Clause n) ∈ Γ) :
    ∃ Lp : List (PLine n₀), PRefutation d (3 * d) G Lp ∧
      Lp.length ≤ Lp₀.length + k * ((2 * n + 1) * dpCard^[t] M + 1) := by
  obtain ⟨_, _, Lp, hL, hlines, hlen⟩ := krun_translate hF hΦ₀ hL₀ hF₀ hB H
  have := hlines _ (empty_mem_dpList T he)
  rw [line_empty] at this
  exact ⟨Lp, ⟨hL, this⟩, hlen⟩

end Run

/-! ### Sanity: in-place Gaussian elimination eliminates nothing -/

section Affine

open DegreeSize ERDepth DRATNonlin

variable {n₀ : ℕ}

/-- **Every affine in-place run (in-place Gaussian elimination) is a `KRun` at `d = 1` in which no name is
ever eliminated**: `T = []` throughout, so the count `t` of eliminated names is `0`. -/
theorem affine_krun {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ} (Φ₀ : Vertex n₀ → Vertex n)
    (hΦ₀ : ∀ i, Good 1 Φ₀ i) (h : InPlaceERAffine X F Γ k) :
    ∃ Φ, KRun 1 (fun _ T => T = []) F Φ₀ Γ [] Φ k ∧ ∀ i, Good 1 Φ i := by
  induction h with
  | start => exact ⟨Φ₀, .start, hΦ₀⟩
  | res _ hs ih =>
    obtain ⟨Φ, hK, hg⟩ := ih
    exact ⟨Φ, .rup hK hs.1 (rup_of_resStep hs) rfl, hg⟩
  | del C _ hC ih =>
    obtain ⟨Φ, hK, hg⟩ := ih
    exact ⟨Φ, .del C hK hC, hg⟩
  | @define Γ k z a b g _ _ ha hb hzΓ hgate ih =>
    obtain ⟨Φ, hK, hg⟩ := ih
    have hdeg : DegLE (ZMod 2) 1 (coordG (upd Φ z a b g) z) := by
      have e : coordG (upd Φ z a b g) z = fun v => SolverCertificates.bitVal (g (Φ v a) (Φ v b)) := by
        funext v
        simp [coordG, upd]
      rw [e]
      exact BoundedDefinitions.degLE_gate_of_lin (isAffineGate_gateLin hgate) (hg a) (hg b)
    have h' := KRun.kept z a b g hK ha hb hzΓ (by simp) (by simp) hdeg
    refine ⟨upd Φ z a b g, h', fun i => ?_⟩
    by_cases hi : i = z
    · rw [hi]; exact hdeg
    · unfold Good; rw [coordG_upd_ne hi]; exact hg i

end Affine

/-! ### Random regular 3-CNF -/

section Regular

open DegreeSize ERDepth DRATNonlin

/-- The starting lines: the clauses of the placed formula, read through the starting map, are
`2 |G|` lines of `Res(PC_d)`. -/
theorem start_lines {N s d : ℕ} (hd : 1 ≤ d) (G : Finset (Pattern (N * 3))) :
    ∃ Lp : List (PLine (N * 3)), PChecked d (3 * d) G Lp ∧
      (∀ C ∈ embed (Nat.le_add_right (N * 3) s) (Systems.cnfOf G),
        line (initMap (cubeEmb (Nat.le_add_right (N * 3) s))) C ∈ Lp) ∧
      Lp.length = 2 * G.card := by
  set hle := Nat.le_add_right (N * 3) s
  obtain ⟨Lp, h1, h2, h3⟩ := init_lines (E := 3 * d) hd (cubeEmb hle) G
    (fun P _ ib _ => (ERDegree.degLE_initMap (cubeEmb hle) ib.1).mono hd)
  refine ⟨Lp, h1, fun C hC => ?_, h3⟩
  rw [Systems.embed_cnfOf] at hC
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hC
  have e : Clausal.negate (Clausal.clauseOf P) = P.fixed := Clausal.negate_negate _
  rw [line, e]
  exact h2 P hP

open Classical in
/-- **The projected lower bound.** For `P ≥ 8`, every `ε > 0` and all large `N`: simple regular
formulas exist, and at least a `1 − ε` fraction of them is unsatisfiable and satisfies: for every
number `s` of spare names, every `1 ≤ d` with `8d ≤ D`, and every in-place ER run with RUP lines
(`KRun`) reaching `⊥` in `k` steps in which, after each RUP line, at most `t` eliminated names
occur and at most `M` clauses are present,
`exp (⌊D/4d⌋ / (2 C_P^d)) ≤ 2|F| + k ((2(3N + s) + 1) dpCard^[t] M + 1)`. -/
def RandomRegular3CnfProjectedLowerBound : Prop := ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in Filter.atTop, (∃ F : CNF (N * 3), SimpleRegular P N F) ∧
    (1 - ε) * ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F).card : ℝ) ≤
      ((univ.filter fun F : CNF (N * 3) => SimpleRegular P N F ∧ Unsat F ∧
        ∀ (s d t M k : ℕ) (B : CNF (N * 3 + s) → List (Fin (N * 3 + s)) → Prop)
          (Γ : CNF (N * 3 + s)) (T : List (Fin (N * 3 + s)))
          (Φ : Vertex (N * 3) → Vertex (N * 3 + s)),
          1 ≤ d → 8 * d ≤ boundedERDegree P N → (∀ Γ T, B Γ T → Bounded t M Γ T) →
          KRun d B (embed (Nat.le_add_right (N * 3) s) F)
            (initMap (cubeEmb (Nat.le_add_right (N * 3) s))) Γ T Φ k →
          (∅ : Clause (N * 3 + s)) ∈ Γ →
          Real.exp (((boundedERDegree P N / (4 * d) : ℕ) : ℝ) /
              (2 * ((boundedERBase P : ℕ) : ℝ) ^ d)) ≤
            ((2 * F.card + k * ((2 * (N * 3 + s) + 1) * dpCard^[t] M + 1) : ℕ) : ℝ)).card : ℝ)

open Classical in
theorem randomRegular3Cnf_projectedLowerBound : RandomRegular3CnfProjectedLowerBound := by
  intro P hP ε hε
  filter_upwards [ResPC.uniform_simpleRegular_pcr_size hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hmem : ∀ G ∈ Redundancy.Regular.fSimpleSet P N,
      SimpleRegular P N (Systems.cnfOf G) := fun G hG =>
    Systems.mem_simpleRegularSet.mp (Finset.mem_image_of_mem _ hG)
  obtain ⟨⟨G₀, hG₀⟩, hN2⟩ := hN
  refine ⟨⟨_, hmem G₀ hG₀⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  exact_mod_cast Finset.card_le_card_of_injOn Systems.cnfOf
    (fun G hG => by
      obtain ⟨hG1, hu, hfl⟩ := mem_filter.mp hG
      refine mem_filter.mpr ⟨mem_univ _, hmem G hG1,
        fun v => Systems.unsat_cnfOf_of_not_satF hu v, ?_⟩
      intro s d t M k B Γ T Φ hd h8 hB H he
      set hle := Nat.le_add_right (N * 3) s
      obtain ⟨Lp₀, hL₀, hF₀, hlen₀⟩ := start_lines (s := s) hd G
      have hTF : TautFree (embed hle (Systems.cnfOf G)) := by
        rw [Systems.embed_cnfOf]
        exact Systems.not_tautology_cnfOf _
      obtain ⟨Lp, hLp, hlen⟩ := krun_refutes hTF
        (fun i => (ERDegree.degLE_initMap (cubeEmb hle) i).mono hd) hL₀ hF₀ hB H he
      have hcard : (Systems.cnfOf G).card = G.card :=
        Finset.card_image_of_injective _ Clausal.clauseOf_injective
      have h1 := hfl d (3 * d) Lp hd le_rfl h8 hLp
      refine h1.trans ?_
      rw [hcard]
      exact_mod_cast (by omega : Lp.length ≤ 2 * G.card +
        k * ((2 * (N * 3 + s) + 1) * dpCard^[t] M + 1)))
    (fun _ _ _ _ h => Systems.cnfOf_injective h)

end Regular

end ResPCProj

namespace Redundancy

open Finset DRATNonlin

variable {n : ℕ}

/-- The starting map of the library is `padFalse`. -/
theorem initMap_eq_padFalse {N : ℕ} (h : n ≤ N) :
    (ERDepth.initMap (cubeEmb h) : Vertex n → Vertex N) = padFalse := by
  funext v x
  by_cases hx : (x : ℕ) < n
  · have e : cubeEmb h ⟨x, hx⟩ = x := Fin.ext rfl
    rw [ERDepth.initMap]
    conv_lhs => rw [← e]
    rw [(cubeEmb h).injective.extend_apply]
    simp only [padFalse, dif_pos hx]
  · rw [ERDepth.initMap, Function.extend_apply']
    · simp [padFalse, hx]
    · rintro ⟨y, hy⟩
      exact hx (by rw [← hy]; exact y.isLt)

/-- A `KRun` of `PaperDefinitions.lean` is a run of the library (`ResPCProj.KRun`). -/
theorem kRun_toLib {m d : ℕ} {B : CNF n → List (Fin n) → Prop} {F : CNF n}
    {Φ₀ : Vertex m → Vertex n} {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex m → Vertex n} {k : ℕ}
    (H : KRun d B F Φ₀ Γ T Φ k) : ResPCProj.KRun d B F Φ₀ Γ T Φ k := by
  induction H with
  | start => exact .start
  | rup _ hC hr hB ih => exact .rup ih hC hr hB
  | del C _ hC ih => exact .del C ih hC
  | high z a b g _ ha hb hz ih => exact .high z a b g ih ha hb hz
  | kept z a b g _ ha hb hz haT hbT hdeg ih => exact .kept z a b g ih ha hb hz haT hbT hdeg

/-- A run of the library is a `KRun` of `PaperDefinitions.lean`. -/
theorem kRun_ofLib {m d : ℕ} {B : CNF n → List (Fin n) → Prop} {F : CNF n}
    {Φ₀ : Vertex m → Vertex n} {Γ : CNF n} {T : List (Fin n)} {Φ : Vertex m → Vertex n} {k : ℕ}
    (H : ResPCProj.KRun d B F Φ₀ Γ T Φ k) : KRun d B F Φ₀ Γ T Φ k := by
  induction H with
  | start => exact .start
  | rup _ hC hr hB ih => exact .rup ih hC hr hB
  | del C _ hC ih => exact .del C ih hC
  | high z a b g _ ha hb hz ih => exact .high z a b g ih ha hb hz
  | kept z a b g _ ha hb hz haT hbT hdeg ih => exact .kept z a b g ih ha hb hz haT hbT hdeg

open Classical in
/-- **Proposition 13** (`ResPCProj.randomRegular3Cnf_projectedLowerBound`, with
`dpCard^[t] M ≤ (3M)^(2^t)`, `ResPCProj.dpCard_iter_le`). -/
theorem Bridge.randomRegular3Cnf_projectedLowerBound : RandomRegular3CnfProjectedLowerBound := by
  intro P hP ε hε
  filter_upwards [ResPCProj.randomRegular3Cnf_projectedLowerBound P hP ε hε] with N hN
  obtain ⟨h1, h2⟩ := hN
  refine ⟨h1, h2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    have hF' := (mem_filter.mp hF).2
    refine mem_filter.mpr ⟨mem_univ _, hF'.1, hF'.2.1, ?_⟩
    intro s d t M k B Γ T Φ hd h8 hB H he
    have h := hF'.2.2 s d t M k B Γ T Φ hd h8 hB
      (by rw [initMap_eq_padFalse]; exact kRun_toLib H) he
    refine h.trans ?_
    have hc : SpareElimination.dpCard^[t] M ≤ (3 * M) ^ 2 ^ t :=
      (Nat.le_mul_of_pos_left _ (by norm_num)).trans (ResPCProj.dpCard_iter_le M t)
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left k
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) 1)) _

/-- **Proposition 13, the 3-XOR refutation** (`ResPCProj.affine_krun`). -/
theorem Bridge.affine_krun : AffineKRun := by
  intro m n X F Γ k Φ₀ hΦ₀ h
  obtain ⟨Φ, H, -⟩ := ResPCProj.affine_krun Φ₀ hΦ₀ h
  exact ⟨Φ, kRun_ofLib H⟩

end Redundancy
