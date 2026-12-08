import Redundancy.Separation.WalkFactsLift
import Redundancy.Separation.WalkUniqueNeighbours

/-!
# Unique neighbours: the first moment

The random lifted walk system and the first moment of sets without a unique neighbour. Serves
Proposition 10.
-/

/-! ## The first moment for unique neighbours

The sample space is `Ω = (Perm (Fin N))^{1986}`, uniform. The random walk
system `Wr φ` is the lift of the base sequence by the row permutations `ψ_i = φ_i` for the
classes `i ≥ 331` and `ψ_i = id` for the round-zero classes `i < 331` (every base label has
exactly one round-zero class `rep i = bf i`). A lifted label `(a, y)` thus occurs at row `y` of
its round-zero class and at row `φ_i⁻¹ y` of its five other classes.
* `card_perm_map_le`: at most `|R|! (N - |R|)!` permutations map a row set `R` onto a
  given set (restrictions to `R` and to its complement are injections).
  `pow_le_pow_mul_choose`: `N^j ≤ j^j C(N, j)` for `j ≤ N`.
* `Fev Q`: the `φ` mapping the rows of `Q` in every class `i ≥ 331` onto the rows of `Q`
  in `rep i`. `mem_Fev_of_occ`: if `Q` is the set of occurrences of a label set on `Wr φ`,
  then `φ ∈ Fev Q`. `card_Fev_le`: `|Fev Q| · N^{5k} ≤ |Ω| · (6k)^{5k}` where `|Q| = 6k`
  (each of the five non-representative classes of a label costs a factor `C(N, j)`).
* `card_bad_le`: if `t < m`, the number of `φ` without unique neighbours up to `t` is
  at most `∑_{k = 1}^{t} #(arc covers (A, Q), |A| ≤ t, |Q| = 6k) · |Ω| (6k)^{5k} / N^{5k}`.
-/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions
open Fin.NatCast Fin.CommRing

/-! ### Counting permutations -/

section PermCount

variable {N : ℕ}

/-- **At most `|R|! (N - |R|)!` permutations map `R` onto `T`.** -/
theorem card_perm_map_le (R T : Finset (Fin N)) :
    (univ.filter fun σ : Equiv.Perm (Fin N) => R.map σ.toEmbedding = T).card ≤
      R.card.factorial * (N - R.card).factorial := by
  classical
  by_cases hne : (univ.filter fun σ : Equiv.Perm (Fin N) => R.map σ.toEmbedding = T).Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne
    have hT : T.card = R.card := by rw [← (mem_filter.mp hσ₀).2, card_map]
    let X := {σ : Equiv.Perm (Fin N) // R.map σ.toEmbedding = T}
    have hX : (univ.filter fun σ : Equiv.Perm (Fin N) => R.map σ.toEmbedding = T).card =
        Fintype.card X := (Fintype.card_subtype _).symm
    have h1' : ∀ σ : Equiv.Perm (Fin N), R.map σ.toEmbedding = T → ∀ x ∈ R, σ x ∈ T := by
      intro σ hσ x hx
      rw [← hσ]
      exact mem_map_of_mem _ hx
    have h2' : ∀ σ : Equiv.Perm (Fin N), R.map σ.toEmbedding = T → ∀ x ∈ Rᶜ, σ x ∈ Tᶜ := by
      intro σ hσ x hx
      rw [mem_compl] at hx ⊢
      rw [← hσ, mem_map]
      rintro ⟨y, hy, hxy⟩
      exact hx (σ.injective hxy ▸ hy)
    have h1 : ∀ σ : X, ∀ x ∈ R, σ.1 x ∈ T := fun σ => h1' σ.1 σ.2
    have h2 : ∀ σ : X, ∀ x ∈ Rᶜ, σ.1 x ∈ Tᶜ := fun σ => h2' σ.1 σ.2
    let F : X → (↥R ↪ ↥T) × (↥(Rᶜ) ↪ ↥(Tᶜ)) := fun σ =>
      (⟨fun x => ⟨σ.1 x, h1 σ x x.2⟩, fun x y h => Subtype.ext (σ.1.injective
        (congrArg Subtype.val h))⟩,
       ⟨fun x => ⟨σ.1 x, h2 σ x x.2⟩, fun x y h => Subtype.ext (σ.1.injective
        (congrArg Subtype.val h))⟩)
    have hF : Function.Injective F := by
      intro σ σ' h
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ R
      · have := congrArg (fun e => (e.1 ⟨x, hx⟩ : Fin N)) h
        exact this
      · have hx' : x ∈ Rᶜ := mem_compl.mpr hx
        have := congrArg (fun e => (e.2 ⟨x, hx'⟩ : Fin N)) h
        exact this
    rw [hX]
    refine (Fintype.card_le_of_injective F hF).trans ?_
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, card_compl,
      card_compl, Fintype.card_fin, hT, Nat.descFactorial_self, Nat.descFactorial_self]
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty]
    exact Nat.zero_le _

/-- **`N^j ≤ j^j C(N, j)`** for `j ≤ N`. -/
theorem pow_le_pow_mul_choose {j : ℕ} (hj : j ≤ N) : N ^ j ≤ j ^ j * N.choose j := by
  have hfact : ∏ i ∈ range j, (j - i) = j.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial, ← prod_range_reflect (fun i => i + 1) j]
    exact prod_congr rfl fun i hi => by have := mem_range.mp hi; omega
  have key : N ^ j * j.factorial ≤ j ^ j * N.descFactorial j := by
    rw [Nat.descFactorial_eq_prod_range, ← hfact]
    have eN : N ^ j = ∏ _i ∈ range j, N := by rw [prod_const, card_range]
    have ej : j ^ j = ∏ _i ∈ range j, j := by rw [prod_const, card_range]
    rw [eN, ej, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod' fun i hi => ?_
    have hij := mem_range.mp hi
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left, show i + p + q - i = p + q by omega]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose] at key
  have hpos := j.factorial_pos
  have : N ^ j * j.factorial ≤ (j ^ j * N.choose j) * j.factorial := by
    calc N ^ j * j.factorial ≤ j ^ j * (j.factorial * N.choose j) := key
      _ = (j ^ j * N.choose j) * j.factorial := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- `j! (N - j)! N^j ≤ N! j^j` for `j ≤ N`. -/
theorem fact_mul_pow_le {j : ℕ} (hj : j ≤ N) :
    j.factorial * (N - j).factorial * N ^ j ≤ N.factorial * j ^ j := by
  have h := pow_le_pow_mul_choose hj
  have e := Nat.choose_mul_factorial_mul_factorial hj
  calc j.factorial * (N - j).factorial * N ^ j
      ≤ j.factorial * (N - j).factorial * (j ^ j * N.choose j) := Nat.mul_le_mul_left _ h
    _ = N.choose j * j.factorial * (N - j).factorial * j ^ j := by ring
    _ = N.factorial * j ^ j := by rw [e]

end PermCount

/-! ### The random walk system and the events `Fev Q` -/

section Model

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N)

/-- The row permutations: identity on the round-zero classes. -/
def psi (φ : Fin 1986 → Equiv.Perm (Fin N)) : Fin 1986 → Equiv.Perm (Fin N) :=
  fun i => if i.val < 331 then 1 else φ i

/-- **The random lifted walk system.** -/
abbrev Wr (φ : Fin 1986 → Equiv.Perm (Fin N)) : Walk ℓ (331 * N) := liftW hM (psi φ)

/-- The round-zero class with the same base label. -/
def rep (i : Fin 1986) : Fin 1986 := ⟨bf i, lt_trans (bf_lt _) (by norm_num)⟩

theorem bf_of_lt {x : ℕ} (hx : x < 331) : bf x = x := by
  unfold bf
  rw [Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, zero_add, one_mul, Nat.mod_eq_of_lt hx]

theorem rep_lt (i : Fin 1986) : (rep i).val < 331 := bf_lt _

theorem base_rep (i : Fin 1986) : base (rep i) = base i := by
  ext
  simp only [base, rep]
  exact bf_of_lt (bf_lt _)

theorem rep_of_lt {i : Fin 1986} (hi : i.val < 331) : rep i = i := by
  ext
  exact bf_of_lt hi

include hM in
theorem pos_lt (i : Fin 1986) (r : Fin N) : 1986 * r.val + i.val < ℓ + 2 := by
  rw [hM]
  have := r.isLt
  have := i.isLt
  nlinarith

/-- The position of row `r` in class `i`. -/
def pos (i : Fin 1986) (r : Fin N) : Fin (ℓ + 2) := ⟨1986 * r.val + i.val, pos_lt hM i r⟩

theorem cls_pos (i : Fin 1986) (r : Fin N) : cls hM (pos hM i r) = i := by
  ext
  simp only [cls, pos]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

theorem row_pos (i : Fin 1986) (r : Fin N) : row hM (pos hM i r) = r := by
  ext
  simp only [row, pos]
  rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt i.isLt, add_zero]

theorem pos_cls_row (p : Fin (ℓ + 2)) : pos hM (cls hM p) (row hM p) = p :=
  eq_of_row_cls hM (cls_pos hM _ _) (row_pos hM _ _)

theorem lab_pos (φ : Fin 1986 → Equiv.Perm (Fin N)) (i : Fin 1986) (r : Fin N) :
    (Wr hM φ).lab (pos hM i r) = finProdFinEquiv (base i, psi φ i r) := by
  simp only [lift, cls_pos, row_pos]

/-- The rows of `Q` in class `i`. -/
def rows (Q : Finset (Fin (ℓ + 2))) (i : Fin 1986) : Finset (Fin N) :=
  univ.filter fun r => pos hM i r ∈ Q

/-- **The event `Fev Q`**: in every class `i ≥ 331`, `φ_i` maps the rows of `Q` onto the rows
of `Q` in `rep i`. -/
def Fev (Q : Finset (Fin (ℓ + 2))) : Finset (Fin 1986 → Equiv.Perm (Fin N)) :=
  Fintype.piFinset fun i => if i.val < 331 then univ else
    univ.filter fun σ => (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)

/-- **A union of label classes lies in `Fev`** (pointwise form). -/
theorem mem_Fev_of_occ (φ : Fin 1986 → Equiv.Perm (Fin N)) (S : Finset (Fin (331 * N)))
    (i : Fin 1986) : φ i ∈ (if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
      univ.filter fun σ : Equiv.Perm (Fin N) =>
        (rows hM (univ.filter fun p => (Wr hM φ).lab p ∈ S) i).map σ.toEmbedding =
          rows hM (univ.filter fun p => (Wr hM φ).lab p ∈ S) (rep i)) := by
  split_ifs with hi
  · exact mem_univ _
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    ext y
    simp only [rows, mem_map, mem_filter, mem_univ, true_and, lab_pos, Equiv.toEmbedding_apply,
      base_rep]
    have hpr : psi φ (rep i) = 1 := by simp only [psi, if_pos (rep_lt i)]
    have hpi : psi φ i = φ i := by simp only [psi, if_neg hi]
    rw [hpr, hpi, Equiv.Perm.one_apply]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hy
      exact ⟨(φ i).symm y, by rwa [Equiv.apply_symm_apply], Equiv.apply_symm_apply _ _⟩

theorem card_rows_eq (Q : Finset (Fin (ℓ + 2))) (i : Fin 1986) :
    (rows hM Q i).card = (Q.filter fun p => cls hM p = i).card := by
  refine card_nbij' (fun r => pos hM i r) (fun p => row hM p) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [rows, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    exact ⟨hr, cls_pos hM i r⟩
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, rows, mem_univ, true_and] at hp ⊢
    rw [← hp.2, pos_cls_row]
    exact hp.1
  · intro r _
    exact row_pos hM i r
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq] at hp
    show pos hM i (row hM p) = p
    rw [← hp.2]
    exact pos_cls_row hM p

theorem sum_card_rows (Q : Finset (Fin (ℓ + 2))) :
    ∑ i, (rows hM Q i).card = Q.card := by
  rw [card_eq_sum_card_fiberwise (f := cls hM) (t := univ) (fun _ _ => mem_univ _)]
  exact sum_congr rfl fun i _ => card_rows_eq hM Q i

theorem card_rows_le (Q : Finset (Fin (ℓ + 2))) (i : Fin 1986) :
    (rows hM Q i).card ≤ Q.card := by
  rw [card_rows_eq]
  exact card_filter_le _ _

omit hM in
theorem card_rep_fiber {j : Fin 1986} (hj : j.val < 331) :
    (univ.filter fun i => rep i = j).card = 6 := by
  have e : (univ.filter fun i => rep i = j) = univ.filter fun i => base i = ⟨j.val, hj⟩ := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have h' := congrArg Fin.val h
      exact Fin.ext h'
    · intro h
      have h' := congrArg Fin.val h
      exact Fin.ext h'
  rw [e]
  exact base_occ _

omit hM in
theorem sum_rep (f : Fin 1986 → ℕ) :
    ∑ i, f (rep i) = 6 * ∑ j ∈ univ.filter (fun j : Fin 1986 => j.val < 331), f j := by
  rw [← sum_fiberwise_of_maps_to (g := rep) (t := univ.filter fun j : Fin 1986 => j.val < 331)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, rep_lt i⟩), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, smul_eq_mul]
  rw [card_rep_fiber (mem_filter.mp hj).2]

/-- **The first-moment weight of `Fev Q`**: `|Fev Q| · N^{5k} ≤ (N!)^{1986} (6k)^{5k}` when
`|Q| = 6k`. -/
theorem card_Fev_le (Q : Finset (Fin (ℓ + 2))) {k : ℕ} (hQ : Q.card = 6 * k) :
    (Fev hM Q).card * N ^ (5 * k) ≤ N.factorial ^ 1986 * (6 * k) ^ (5 * k) := by
  rw [Fev, Fintype.card_piFinset]
  by_cases hall : ∀ i, (if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
      univ.filter fun σ : Equiv.Perm (Fin N) =>
        (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).Nonempty
  swap
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [prod_eq_zero (mem_univ i) (by rw [hi, card_empty]), zero_mul]
    exact Nat.zero_le _
  have hcons : ∀ i, (rows hM Q i).card = (rows hM Q (rep i)).card := by
    intro i
    by_cases hi : i.val < 331
    · exact congrArg (fun j => (rows hM Q j).card) (rep_of_lt hi).symm
    · obtain ⟨σ, hσ⟩ := hall i
      rw [if_neg hi, mem_filter] at hσ
      rw [← hσ.2, card_map]
  set K0 := ∑ j ∈ univ.filter (fun j : Fin 1986 => j.val < 331), (rows hM Q j).card with hK0
  have hsum6 : Q.card = 6 * K0 := by
    rw [← sum_card_rows hM Q, sum_congr rfl fun i _ => hcons i,
      sum_rep (fun j => (rows hM Q j).card)]
  have hK : K0 = k := by omega
  set e : Fin 1986 → ℕ := fun i => if i.val < 331 then 0 else (rows hM Q i).card with he
  have hesum : ∑ i, e i = 5 * k := by
    have h1 := sum_card_rows hM Q
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 1986 => i.val < 331)] at h1
    have h2 : ∑ i, e i = ∑ i ∈ univ.filter (fun i : Fin 1986 => ¬ i.val < 331),
        (rows hM Q i).card := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 1986 => i.val < 331)]
      rw [sum_eq_zero fun i hi => by simp only [he, if_pos (mem_filter.mp hi).2], zero_add]
      exact sum_congr rfl fun i hi => by simp only [he, if_neg (mem_filter.mp hi).2]
    rw [h2]
    rw [← hK0] at h1
    omega
  have hle : ∀ i, (if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
      univ.filter fun σ : Equiv.Perm (Fin N) =>
        (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card * N ^ e i ≤
      N.factorial * (6 * k) ^ e i := by
    intro i
    by_cases hi : i.val < 331
    · simp only [if_pos hi, he, pow_zero, mul_one, card_univ, Fintype.card_perm,
        Fintype.card_fin, le_refl]
    · simp only [if_neg hi, he]
      have hj : (rows hM Q i).card ≤ N := (card_le_univ _).trans (Fintype.card_fin N).le
      calc (univ.filter fun σ : Equiv.Perm (Fin N) =>
            (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card * N ^ (rows hM Q i).card
          ≤ (rows hM Q i).card.factorial * (N - (rows hM Q i).card).factorial *
              N ^ (rows hM Q i).card :=
            Nat.mul_le_mul_right _ (card_perm_map_le _ _)
        _ ≤ N.factorial * (rows hM Q i).card ^ (rows hM Q i).card := fact_mul_pow_le hj
        _ ≤ N.factorial * (6 * k) ^ (rows hM Q i).card :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hQ ▸ card_rows_le hM Q i) _)
  rw [← hesum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  calc ∏ i, ((if i.val < 331 then (univ : Finset (Equiv.Perm (Fin N))) else
          univ.filter fun σ : Equiv.Perm (Fin N) =>
            (rows hM Q i).map σ.toEmbedding = rows hM Q (rep i)).card * N ^ e i)
      ≤ ∏ i : Fin 1986, (N.factorial * (6 * k) ^ e i) := prod_le_prod' fun i _ => hle i
    _ = N.factorial ^ 1986 * ∏ i, (6 * k) ^ e i := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-! ### The first-moment bound -/

omit hM in
instance decHasUniqueNbr {n : ℕ} {ι : Type*} [Fintype ι] (T : ParityBoard n ι) (s : ℕ) :
    Decidable (HasUniqueNbr T s) := by
  unfold HasUniqueNbr
  infer_instance

omit hM in
theorem univ_filter_sub_of {α : Type*} [Fintype α] [DecidableEq α] {p : α → Prop}
    [DecidablePred p] {t : Finset α} (h : ∀ x, p x → x ∈ t) : univ.filter p ⊆ t :=
  fun x hx => h x (mem_filter.mp hx).2

/-- The arc covers `(A, Q)` with `A ≠ univ`, `|A| ≤ c`, `|Q| = s`. -/
def admPairs (M c s : ℕ) [NeZero M] : Finset (Finset (Fin M) × Finset (Fin M)) :=
  (univ : Finset (Finset (Fin M) × Finset (Fin M))).filter fun p =>
    Adm p.1 p.2 ∧ p.1 ≠ univ ∧ p.1.card ≤ c ∧ p.2.card = s

theorem card_occSet (φ : Fin 1986 → Equiv.Perm (Fin N)) (S : Finset (Fin (331 * N))) :
    (univ.filter fun p => (Wr hM φ).lab p ∈ S).card = 6 * S.card := by
  have : (univ.filter fun p => (Wr hM φ).lab p ∈ S) = S.biUnion fun s => (Wr hM φ).occ s := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, Walk.occ]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨s, hs, h⟩ => h ▸ hs⟩
  rw [this, card_biUnion, sum_congr rfl fun s _ => liftW_occ hM (psi φ) s, sum_const,
    smul_eq_mul, mul_comm]
  intro s _ s' _ hne
  rw [Function.onFun, disjoint_left]
  intro p hp hp'
  simp only [Walk.occ, mem_filter, mem_univ, true_and] at hp hp'
  exact hne (hp ▸ hp')

/-- **The bad `φ` lie in few events `Fev`.** -/
theorem bad_sub {t : ℕ} (ht : t < ℓ + 2) :
    (univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ HasUniqueNbr (Wr hM φ).toBoard t) ⊆
      (Icc 1 t).biUnion fun k => (admPairs (ℓ + 2) t (6 * k)).biUnion fun p => Fev hM p.2 := by
  refine univ_filter_sub_of fun φ hbad => ?_
  obtain ⟨S, hS, A, hAS, hadm⟩ := exists_adm (Wr hM φ) ht hbad
  rw [mem_biUnion]
  refine ⟨S.card, mem_Icc.mpr ⟨hS.card_pos, by omega⟩, mem_biUnion.mpr
    ⟨(A, univ.filter fun p => (Wr hM φ).lab p ∈ S), ?_, ?_⟩⟩
  · rw [admPairs, mem_filter]
    dsimp only
    exact ⟨mem_univ _, hadm, ne_univ_of_card_lt (by omega), by omega, card_occSet hM φ S⟩
  · rw [Fev, Fintype.mem_piFinset]
    exact mem_Fev_of_occ hM φ S

/-- **The first-moment bound for unique neighbours.** If `t < m`, the number of `φ` whose
walk system lacks unique neighbours up to `t` is at most
`∑_{k=1}^{t} #admPairs(t, 6k) · (N!)^{1986} (6k)^{5k} / N^{5k}`. -/
theorem card_bad_le {t : ℕ} (ht : t < ℓ + 2) :
    ((univ.filter fun φ : Fin 1986 → Equiv.Perm (Fin N) =>
      ¬ HasUniqueNbr (Wr hM φ).toBoard t).card : ℝ) ≤
      ∑ k ∈ Icc 1 t, ((admPairs (ℓ + 2) t (6 * k)).card : ℝ) *
        ((N.factorial : ℝ) ^ 1986 * (6 * k : ℝ) ^ (5 * k) / (N : ℝ) ^ (5 * k)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast pos_of_hM hM
  refine (Nat.cast_le.mpr ((card_le_card (bad_sub hM ht)).trans card_biUnion_le)).trans ?_
  push_cast
  refine sum_le_sum fun k _ => ?_
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  push_cast
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  have hQ := (mem_filter.mp hp).2.2.2.2
  have h := card_Fev_le hM p.2 hQ
  rw [le_div_iff₀ (pow_pos hN _)]
  exact_mod_cast h

end Model

end WalkFacts

end Redundancy
