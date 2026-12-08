import Redundancy.Cnf.SafeRestrictionsChain
import Redundancy.Separation.WalkFacts

/-!
# Lifted walk systems

A fixed base label sequence lifted by independent permutations of the rows; the local facts hold for
every lift. Serves Proposition 10.
-/

/-! ## Lifted walk systems

Local label coincidences (a label repeated within distance three, or an
adjacent pair of labels repeated) have a constant expected number in any locally uniform random
labelling, so local sparsity cannot hold with high probability. Instead the local structure is
fixed and only the long-range structure is random.
* **The base.** `bf x = ((x / 331 + 1) · (x mod 331)) mod 331` on `0 ≤ x < 1986`: six
  rounds of `331` positions, round `j` reads the labels `0, c, 2c, …` (`c = j + 1`) modulo
  `331`. `base_spread`: labels at cyclic distance `1 .. 26` differ; `base_pairInj`: an ordered
  adjacent pair determines its position (the difference of the pair is `c`, the round's stride)
  and never occurs reversed (`c + c' ≢ 0`); `base_occ`: every base label occurs six times.
* `liftFacts`: for the base above and any permutations `φ`, the lifted walk system has
  even labels, odd charge, degree at most six, the odd dependency `univ`, local sparsity at
  four and three boundary variables on every nonempty set of fewer than `28` constraints — the
  four deterministic facts of `PRFactsScaled`.
-/

namespace Redundancy

namespace WalkFacts

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR SafeRestrictions
open Fin.NatCast Fin.CommRing

/-! ### The base sequence -/

/-- The base label of position `x < 1986`: round `x / 331` with stride `x / 331 + 1`. -/
def bf (x : ℕ) : ℕ := (x / 331 + 1) * (x % 331) % 331

theorem bf_lt (x : ℕ) : bf x < 331 := Nat.mod_lt _ (by norm_num)

theorem bf_succ (x : ℕ) (hx : x < 1986) :
    bf ((x + 1) % 1986) = (bf x + (x / 331 + 1)) % 331 := by
  unfold bf
  have hj : x / 331 < 6 := by omega
  generalize hJ : x / 331 = j at *
  interval_cases j
  all_goals
    rcases Nat.lt_or_ge (x % 331) 330 with h | h
    · have e1 : (x + 1) % 1986 / 331 = x / 331 := by omega
      have e2 : (x + 1) % 1986 % 331 = x % 331 + 1 := by omega
      rw [e1, e2, hJ]; omega
    · have e2 : (x + 1) % 1986 % 331 = 0 := by omega
      rw [e2, mul_zero]; omega

theorem mod_aux (c a : ℕ) (hc1 : 1 ≤ c) (hc : c ≤ 6) (ha1 : 1 ≤ a) (ha : a ≤ 26) :
    c * (331 - a) % 331 = 331 - c * a := by
  interval_cases c <;> omega

theorem spread_core (j j' q q' δ : ℕ) (hj : j < 6) (hj' : j' < 6) (hq : q < 331)
    (hq' : q' < 331) (h1 : 1 ≤ δ) (h2 : δ ≤ 26)
    (hcase : (j' = j ∧ q' = q + δ) ∨ q' + 331 = q + δ) :
    (j + 1) * q % 331 ≠ (j' + 1) * q' % 331 := by
  rcases hcase with ⟨hj1, hq1⟩ | hc
  · rw [hj1, hq1]
    interval_cases j <;> omega
  · have hq331 : q = 331 - (331 - q) := by omega
    rw [hq331, mod_aux (j + 1) (331 - q) (by omega) (by omega) (by omega) (by omega)]
    have hb : q' ≤ 25 := by omega
    have hlt : (j' + 1) * q' < 331 := by nlinarith
    rw [Nat.mod_eq_of_lt hlt]
    have hca : (j + 1) * (331 - q) ≤ 6 * 26 :=
      Nat.mul_le_mul (by omega) (by omega)
    interval_cases j <;> interval_cases j' <;> omega

theorem bf_spread (x δ : ℕ) (hx : x < 1986) (h1 : 1 ≤ δ) (h2 : δ ≤ 26) :
    bf x ≠ bf ((x + δ) % 1986) := by
  unfold bf
  exact spread_core _ _ _ _ δ (by omega) (by omega) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) h1 h2 (by omega)

theorem bf_cancel (q q' c : ℕ) (hq : q < 331) (hq' : q' < 331) (hc1 : 1 ≤ c) (hc : c ≤ 6)
    (h : c * q % 331 = c * q' % 331) : q = q' := by
  interval_cases c <;> omega

/-- The base label sequence. -/
def base : Fin 1986 → Fin 331 := fun i => ⟨bf i, bf_lt _⟩

theorem val_add_natCast (i : Fin 1986) {δ : ℕ} (hδ : δ < 1986) :
    (i + (δ : Fin 1986)).val = (i.val + δ) % 1986 := by
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hδ]

/-- **Base spread**: labels at cyclic distance `1 .. 26` differ. -/
theorem base_spread (i : Fin 1986) (δ : ℕ) (h1 : 1 ≤ δ) (h2 : δ ≤ 26) :
    base i ≠ base (i + (δ : Fin 1986)) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [base] at h'
  rw [val_add_natCast i (by omega)] at h'
  exact bf_spread i δ i.isLt h1 h2 h'

theorem base_val_succ (i : Fin 1986) : (base (i + 1)).val = (bf i + (i.val / 331 + 1)) % 331 := by
  simp only [base]
  rw [show (i + 1 : Fin 1986) = i + ((1 : ℕ) : Fin 1986) by rw [Nat.cast_one],
    val_add_natCast i (by norm_num)]
  exact bf_succ i i.isLt

/-- **Base pair injectivity.** -/
theorem base_pairInj :
    (∀ i i' : Fin 1986, base i = base i' → base (i + 1) = base (i' + 1) → i = i') ∧
      ∀ i i' : Fin 1986, base i = base (i' + 1) → base (i + 1) = base i' → False := by
  refine ⟨fun i i' h1 h2 => ?_, fun i i' h1 h2 => ?_⟩
  · have e1 := congrArg Fin.val h1
    have e2 := congrArg Fin.val h2
    rw [base_val_succ, base_val_succ] at e2
    simp only [base] at e1
    have hb := bf_lt i
    rw [e1] at e2
    have hj : i.val / 331 < 6 := by omega
    have hj' : i'.val / 331 < 6 := by omega
    have hjj : i.val / 331 = i'.val / 331 := by omega
    unfold bf at e1
    rw [hjj] at e1
    have hq := bf_cancel _ _ _ (Nat.mod_lt i.val (by norm_num)) (Nat.mod_lt i'.val (by norm_num))
      (by omega) (by omega) e1
    ext
    omega
  · have e1 := congrArg Fin.val h1
    have e2 := congrArg Fin.val h2
    rw [base_val_succ] at e1 e2
    simp only [base] at e1 e2
    have hb := bf_lt i
    have hb' := bf_lt i'
    have hj : i.val / 331 < 6 := by omega
    have hj' : i'.val / 331 < 6 := by omega
    omega

/-- The stride inverses modulo `331`. -/
def strideInv : ℕ → ℕ
  | 0 => 1
  | 1 => 166
  | 2 => 221
  | 3 => 83
  | 4 => 265
  | _ => 276

theorem stride_inv (j v : ℕ) (hj : j < 6) (hv : v < 331) :
    (j + 1) * (strideInv j * v % 331) % 331 = v := by
  interval_cases j <;> simp only [strideInv] <;> omega

theorem stride_inv' (j v q : ℕ) (hj : j < 6) (hq : q < 331)
    (h : (j + 1) * q % 331 = v) : q = strideInv j * v % 331 := by
  interval_cases j <;> simp only [strideInv] <;> omega

/-- **Every base label occurs six times.** -/
theorem base_occ (v : Fin 331) : (univ.filter fun i => base i = v).card = 6 := by
  have key : (univ.filter fun i => base i = v) =
      (univ : Finset (Fin 6)).image (fun j : Fin 6 =>
        (⟨331 * j.val + strideInv j.val * v.val % 331, by
          have := j.isLt
          have := Nat.mod_lt (strideInv j.val * v.val) (show 0 < 331 by norm_num)
          omega⟩ : Fin 1986)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      have e := congrArg Fin.val h
      simp only [base, bf] at e
      have hj : i.val / 331 < 6 := by omega
      refine ⟨⟨i.val / 331, hj⟩, ?_⟩
      ext
      simp only
      have := stride_inv' _ _ _ hj (Nat.mod_lt i.val (by norm_num)) e
      omega
    · rintro ⟨j, rfl⟩
      ext
      simp only [base, bf]
      have hr := Nat.mod_lt (strideInv j.val * v.val) (show 0 < 331 by norm_num)
      have e1 : (331 * j.val + strideInv j.val * v.val % 331) / 331 = j.val := by omega
      have e2 : (331 * j.val + strideInv j.val * v.val % 331) % 331 =
          strideInv j.val * v.val % 331 := by omega
      rw [e1, e2]
      exact stride_inv _ _ j.isLt v.isLt
  rw [key, card_image_of_injective, card_univ, Fintype.card_fin]
  intro j j' h
  have e := congrArg Fin.val h
  simp only at e
  have := Nat.mod_lt (strideInv j.val * v.val) (show 0 < 331 by norm_num)
  have := Nat.mod_lt (strideInv j'.val * v.val) (show 0 < 331 by norm_num)
  ext
  omega

/-! ### The lift -/

section Lift

variable {m₀ d₀ N ℓ : ℕ} [NeZero m₀]

omit [NeZero m₀] in
theorem pos_of_hM (hM : ℓ + 2 = m₀ * N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h, mul_zero] at hM; omega
  · exact h

/-- The class `p mod m₀` of a position. -/
def cls (_hM : ℓ + 2 = m₀ * N) (p : Fin (ℓ + 2)) : Fin m₀ :=
  ⟨p.val % m₀, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m₀))⟩

/-- The row `p / m₀` of a position. -/
def row (hM : ℓ + 2 = m₀ * N) (p : Fin (ℓ + 2)) : Fin N :=
  ⟨p.val / m₀, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m₀))).mpr
    (lt_of_lt_of_eq p.isLt (hM.trans (mul_comm _ _)))⟩

theorem val_eq_row_cls (hM : ℓ + 2 = m₀ * N) (p : Fin (ℓ + 2)) :
    p.val = m₀ * (row hM p).val + (cls hM p).val := (Nat.div_add_mod p.val m₀).symm

theorem eq_of_row_cls (hM : ℓ + 2 = m₀ * N) {p p' : Fin (ℓ + 2)}
    (h1 : cls hM p = cls hM p') (h2 : row hM p = row hM p') : p = p' := by
  ext
  rw [val_eq_row_cls hM p, val_eq_row_cls hM p', h1, h2]

theorem cls_add (hM : ℓ + 2 = m₀ * N) (p : Fin (ℓ + 2)) (δ : ℕ) :
    cls hM (p + (δ : Fin (ℓ + 2))) = cls hM p + (δ : Fin m₀) := by
  have hdvd : m₀ ∣ ℓ + 2 := ⟨N, hM⟩
  ext
  simp only [cls, Fin.val_add, Fin.val_natCast]
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod,
    Nat.add_mod p.val δ m₀]

theorem cls_add_one (hM : ℓ + 2 = m₀ * N) (p : Fin (ℓ + 2)) :
    cls hM (p + 1) = cls hM p + 1 := by
  have := cls_add hM p 1
  rwa [Nat.cast_one, Nat.cast_one] at this

/-- **The lift** of a base labelling `b` by row permutations `φ`; the charge forbids the even
parity at position `0` only. -/
def lift (hM : ℓ + 2 = m₀ * N) (b : Fin m₀ → Fin d₀) (φ : Fin m₀ → Equiv.Perm (Fin N)) :
    Walk ℓ (d₀ * N) where
  lab p := finProdFinEquiv (b (cls hM p), φ (cls hM p) (row hM p))
  charge p := decide (p.val ≠ 0)

variable (hM : ℓ + 2 = m₀ * N) (b : Fin m₀ → Fin d₀) (φ : Fin m₀ → Equiv.Perm (Fin N))

theorem lift_lab_eq {p p' : Fin (ℓ + 2)} :
    (lift hM b φ).lab p = (lift hM b φ).lab p' ↔
      b (cls hM p) = b (cls hM p') ∧ φ (cls hM p) (row hM p) = φ (cls hM p') (row hM p') := by
  simp only [lift, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

/-- **Spread passes to every lift.** -/
theorem lift_spread {g : ℕ}
    (hb : ∀ i : Fin m₀, ∀ δ : ℕ, 1 ≤ δ → δ ≤ g → b i ≠ b (i + (δ : Fin m₀))) :
    Spread (lift hM b φ) g := by
  intro p δ h1 h2 h
  rw [lift_lab_eq, cls_add] at h
  exact hb _ δ h1 h2 h.1

/-- **Pair injectivity passes to every lift.** -/
theorem lift_pairInj
    (hb : (∀ i i' : Fin m₀, b i = b i' → b (i + 1) = b (i' + 1) → i = i') ∧
      ∀ i i' : Fin m₀, b i = b (i' + 1) → b (i + 1) = b i' → False) :
    PairInj (lift hM b φ) := by
  refine ⟨fun p p' h1 h2 => ?_, fun p p' h1 h2 => ?_⟩
  · rw [lift_lab_eq] at h1 h2
    rw [cls_add_one, cls_add_one] at h2
    have hc := hb.1 _ _ h1.1 h2.1
    have h3 := h1.2
    rw [hc] at h3
    exact eq_of_row_cls hM hc ((φ _).injective h3)
  · rw [lift_lab_eq] at h1 h2
    rw [cls_add_one] at h1 h2
    exact hb.2 _ _ h1.1 h2.1

/-- **A lifted label occurs as often as its base label.** -/
theorem lift_occ (v : Fin (d₀ * N)) :
    ((lift hM b φ).occ v).card = (univ.filter fun i => b i = (finProdFinEquiv.symm v).1).card := by
  set a := (finProdFinEquiv.symm v).1
  set y := (finProdFinEquiv.symm v).2
  have hv : v = finProdFinEquiv (a, y) := by
    simp only [a, y, Prod.mk.eta, Equiv.apply_symm_apply]
  have hpos : ∀ (i : Fin m₀) (r : Fin N), m₀ * r.val + i.val < ℓ + 2 := by
    intro i r
    rw [hM]
    have := r.isLt
    have := i.isLt
    nlinarith
  refine card_nbij' (fun p => cls hM p)
    (fun i => ⟨m₀ * ((φ i).symm y).val + i.val, hpos _ _⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Walk.occ, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hv, lift,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hp ⊢
    exact hp.1
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    have hc : cls hM ⟨m₀ * ((φ i).symm y).val + i.val, hpos _ _⟩ = i := by
      ext
      simp only [cls]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    have hr : row hM ⟨m₀ * ((φ i).symm y).val + i.val, hpos _ _⟩ = (φ i).symm y := by
      ext
      simp only [row]
      rw [Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne m₀)), Nat.div_eq_of_lt i.isLt, add_zero]
    simp only [Walk.occ, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hv, lift,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rw [hc, hr]
    exact ⟨hi, by simp⟩
  · intro p hp
    simp only [Walk.occ, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hv, lift,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hp
    apply eq_of_row_cls hM
    · ext
      simp only [cls, Nat.mul_add_mod, Nat.mod_mod]
    · ext
      simp only [row]
      rw [Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne m₀)), Nat.div_eq_of_lt (cls hM p).isLt,
        add_zero, ← hp.2, Equiv.symm_apply_apply]
      rfl
  · intro i _
    ext
    simp only [cls]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

theorem lift_oddCharge : (lift hM b φ).OddCharge := by
  have h : (univ.filter fun t : Fin (ℓ + 2) => (lift hM b φ).charge t = false) = {0} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, lift, decide_eq_false_iff_not,
      not_not]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  rw [Walk.OddCharge, h, card_singleton]
  exact odd_one

end Lift

/-! ### The deterministic facts of every lift -/

section Facts

variable {N ℓ : ℕ} (hM : ℓ + 2 = 1986 * N) (φ : Fin 1986 → Equiv.Perm (Fin N))

/-- The lifted walk system of the base sequence. -/
abbrev liftW : Walk ℓ (331 * N) := lift hM base φ

theorem liftW_occ (v : Fin (331 * N)) : ((liftW hM φ).occ v).card = 6 := by
  rw [liftW, lift_occ, base_occ]

theorem liftW_evenLabels : (liftW hM φ).EvenLabels := by
  intro s
  have := liftW_occ hM φ s
  rw [Walk.occ] at this
  rw [this]
  exact ⟨3, rfl⟩

theorem liftW_spread : Spread (liftW hM φ) 26 := lift_spread hM base φ base_spread

theorem liftW_pairInj : PairInj (liftW hM φ) := lift_pairInj hM base φ base_pairInj

omit φ in
theorem liftW_len (hM : ℓ + 2 = 1986 * N) : 1986 ≤ ℓ + 2 := by
  have := pos_of_hM hM
  rw [hM]
  exact Nat.le_mul_of_pos_right _ this

/-- **The four deterministic facts of `PRFactsScaled` hold on every lift**, together with even
labels and odd charge. -/
theorem liftFacts :
    (liftW hM φ).EvenLabels ∧ (liftW hM φ).OddCharge ∧
      (∀ p, (univ.filter fun u => p ∈ vars (liftW hM φ).toBoard u).card ≤ 6) ∧
      OddDependency (liftW hM φ).toBoard univ ∧ LocallySparse (liftW hM φ).toBoard 4 ∧
      (∀ K : Finset (Fin (ℓ + 2)), K.Nonempty → K.card < 28 →
        3 ≤ (bdry (liftW hM φ).toBoard K).card) := by
  have hl := liftW_len hM
  refine ⟨liftW_evenLabels hM φ, lift_oddCharge hM base φ,
    deg_le_six _ (fun s => (liftW_occ hM φ s).le),
    oddDependency_univ _ (liftW_evenLabels hM φ) (lift_oddCharge hM base φ),
    locallySparse_of _ ((liftW_spread hM φ).mono _ (by norm_num)) (liftW_pairInj hM φ)
      (by omega),
    bdry_of _ (liftW_spread hM φ) (by omega)⟩

end Facts

end WalkFacts

end Redundancy
