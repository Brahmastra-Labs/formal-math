import Redundancy.Models.Regular.ConfigurationCount
import Redundancy.Cnf.MapBound.LightMapsCount

/-!
# The configuration model: light vertex maps

Outside a small fraction of the samples, every vertex map with bounded fibres explains few
positions. Used for the map bound of Theorem 2.
-/

/-! ## The light event in the configuration model

As, with the clauses `t < 2PN` of a sample `π : CSample P N` as
hyperedges (all of them, deleted ones included; a clause may repeat a variable).

* `chitSet`, `cfoldSet`, `cexplSet`, `cLightBad`: as `lhitSet`, …, `lLightBad`.
* `card_equivAgree_mul_pow_le`: the bijections agreeing with a given one on `a` points number
  at most `3^a m! / m^a`.
* `card_cpinEx_mul_le`: prescribing the variables of `z` clauses costs `(3/n)^{3z}`: there are
  `(2P)^{3z}` choices of signs and copy numbers, and `m = 2P · n`. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold _root_.Redundancy.Cnf.MapBound

variable {P N : ℕ}

theorem mem_crv {π : CSample P N} {k : Fin (2 * P * N)} {p : Fin (N * 3)} :
    p ∈ crv π k ↔ ∃ c, cvar π k c = p := by
  simp [crv]

/-! ### Hit, folded and explained positions -/

open Classical in
/-- **The positions hit by `p`**: they meet the moved vertices and `p` sends their three
vertices onto the three vertices of a position. -/
noncomputable def chitSet (π : CSample P N) (p : Fin (N * 3) → Fin (N * 3)) : Finset (Fin (2 * P *
    N)) :=
  univ.filter fun r => (crv π r ∩ movedSet p).Nonempty ∧ ∃ k', crv π k' = (crv π r).image p

open Classical in
/-- **The positions folded by `p`**: they meet the moved vertices and two of their vertices
have the same image. -/
noncomputable def cfoldSet (π : CSample P N) (p : Fin (N * 3) → Fin (N * 3)) :
    Finset (Fin (2 * P * N)) :=
  univ.filter fun r => (crv π r ∩ movedSet p).Nonempty ∧
    ∃ y ∈ crv π r, ∃ y' ∈ crv π r, y ≠ y' ∧ p y = p y'

/-- The explained positions: hit or folded. -/
noncomputable def cexplSet (π : CSample P N) (p : Fin (N * 3) → Fin (N * 3)) :
    Finset (Fin (2 * P * N)) :=
  chitSet π p ∪ cfoldSet π p

theorem mem_chitSet {π : CSample P N} {p : Fin (N * 3) → Fin (N * 3)} {r : Fin (2 * P * N)} :
    r ∈ chitSet π p ↔ (crv π r ∩ movedSet p).Nonempty ∧ ∃ k', crv π k' = (crv π r).image p := by
  simp [chitSet]

theorem mem_cfoldSet {π : CSample P N} {p : Fin (N * 3) → Fin (N * 3)} {r : Fin (2 * P * N)} :
    r ∈ cfoldSet π p ↔ (crv π r ∩ movedSet p).Nonempty ∧
      ∃ y ∈ crv π r, ∃ y' ∈ crv π r, y ≠ y' ∧ p y = p y' := by
  simp [cfoldSet]

theorem mem_cexplSet {π : CSample P N} {p : Fin (N * 3) → Fin (N * 3)} {r : Fin (2 * P * N)} :
    r ∈ cexplSet π p ↔ r ∈ chitSet π p ∨ r ∈ cfoldSet π p := mem_union

theorem chitSet_subset_cexplSet (π : CSample P N) (p : Fin (N * 3) → Fin (N * 3)) :
    chitSet π p ⊆ cexplSet π p := subset_union_left

open Classical in
/-- **The light event**: some map with fibres of at most `g` vertices explains at least
`(3/2)(|movedSet p| + m)` positions. -/
noncomputable def cLightBad (P N g m : ℕ) : Finset (CSample P N) :=
  univ.filter fun π => ∃ p : Fin (N * 3) → Fin (N * 3),
    (∀ a, (fibre p a).card ≤ g) ∧ 3 * ((movedSet p).card + m) ≤ 2 * (cexplSet π p).card

theorem mem_cLightBad {g m : ℕ} {π : CSample P N} :
    π ∈ cLightBad P N g m ↔ ∃ p : Fin (N * 3) → Fin (N * 3),
      (∀ a, (fibre p a).card ≤ g) ∧ 3 * ((movedSet p).card + m) ≤ 2 * (cexplSet π p).card := by
  simp [cLightBad]

/-- **Outside the light event every light map hits few positions.** -/
theorem chit_bound_of_not_mem {g m : ℕ} {π : CSample P N} (hπ : π ∉ cLightBad P N g m)
    (p : Fin (N * 3) → Fin (N * 3)) (hp : ∀ a, (fibre p a).card ≤ g) :
    2 * (chitSet π p).card < 3 * ((movedSet p).card + m) := by
  by_contra h
  push Not at h
  exact hπ (mem_cLightBad.mpr ⟨p, hp, h.trans (Nat.mul_le_mul_left _
    (card_le_card (chitSet_subset_cexplSet π p)))⟩)

/-! ### Pinned clauses -/

/-- **Bijections agreeing with `e₀` on `A`**: at most `3^{|A|} m! / m^{|A|}`. -/
theorem card_equivAgree_mul_pow_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {m : ℕ} (hα : Fintype.card α = m) (hβ : Fintype.card β = m)
    (A : Finset α) (e₀ : α ≃ β) :
    (univ.filter fun e : α ≃ β => ∀ a ∈ A, e a = e₀ a).card * m ^ A.card ≤
      3 ^ A.card * m.factorial := by
  classical
  let ea : α ≃ Fin m := Fintype.equivFinOfCardEq hα
  let eb : β ≃ Fin m := Fintype.equivFinOfCardEq hβ
  have hinj : Function.Injective
      fun e : α ≃ β => (ea.symm.trans (e.trans eb) : Equiv.Perm (Fin m)) := by
    intro e e' h
    ext a
    have := congrArg (fun p : Equiv.Perm (Fin m) => eb.symm (p (ea a))) h
    simpa using this
  have hsub : (univ.filter fun e : α ≃ β => ∀ a ∈ A, e a = e₀ a).image
      (fun e : α ≃ β => (ea.symm.trans (e.trans eb) : Equiv.Perm (Fin m))) ⊆
      agreeSet (A.map ea.toEmbedding) (ea.symm.trans (e₀.trans eb)) := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    have he' := (mem_filter.mp he).2
    refine mem_agreeSet.mpr fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    simp [he' a ha]
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ hinj] at h1
  have h2 := card_agree_mul_pow_le (A.map ea.toEmbedding) (ea.symm.trans (e₀.trans eb))
  rw [card_map] at h2
  exact (Nat.mul_le_mul_right _ h1).trans h2

/-- The samples reading `G` at the clauses of `Z`. -/
def cpinEx (Z : Finset (Fin (2 * P * N))) (G : Fin (2 * P * N) → Fin 3 → Fin (N * 3)) :
    Finset (CSample P N) :=
  univ.filter fun π => ∀ k ∈ Z, ∀ c, cvar π k c = G k c

/-- **Pinning `z` clauses costs `(3/n)^{3z}`**, in whole numbers. -/
theorem card_cpinEx_mul_le (Z : Finset (Fin (2 * P * N)))
    (G : Fin (2 * P * N) → Fin 3 → Fin (N * 3)) :
    (cpinEx Z G).card * (N * 3) ^ (3 * Z.card) ≤
      3 ^ (3 * Z.card) * (6 * P * N).factorial := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (CSlot P N), A = Z ×ˢ (univ : Finset (Fin 3)) := ⟨_, rfl⟩
  have hAc : A.card = 3 * Z.card := by
    rw [hA, card_product, card_univ, Fintype.card_fin, mul_comm]
  have hpos : 0 < (2 * P) ^ A.card := by
    rcases Nat.eq_zero_or_pos P with h0 | hP
    · have hz : Z.card = 0 := by
        have h1 := card_le_univ Z
        rw [Fintype.card_fin] at h1
        have h2 : 2 * P * N = 0 := by rw [h0]; simp
        omega
      rw [hAc, hz]; simp
    · positivity
  have hsub : cpinEx Z G ⊆ (univ : Finset ({a // a ∈ A} → Bool × Fin P)).biUnion fun g =>
      univ.filter fun π : CSample P N => ∀ a (ha : a ∈ A), π a = (G a.1 a.2, g ⟨a, ha⟩) := by
    intro π hπ
    have h := (mem_filter.mp hπ).2
    refine mem_biUnion.mpr ⟨fun a => (π a.1).2, mem_univ _, mem_filter.mpr ⟨mem_univ _,
      fun a ha => ?_⟩⟩
    have hk : a.1 ∈ Z := by rw [hA] at ha; exact (mem_product.mp ha).1
    exact Prod.ext (h a.1 hk a.2) rfl
  have hone : ∀ g : {a // a ∈ A} → Bool × Fin P,
      (univ.filter fun π : CSample P N =>
        ∀ a (ha : a ∈ A), π a = (G a.1 a.2, g ⟨a, ha⟩)).card * (6 * P * N) ^ A.card ≤
        3 ^ A.card * (6 * P * N).factorial := by
    intro g
    rcases (univ.filter fun π : CSample P N =>
        ∀ a (ha : a ∈ A), π a = (G a.1 a.2, g ⟨a, ha⟩)).eq_empty_or_nonempty with he | ⟨π₀, h₀⟩
    · rw [he, card_empty, zero_mul]; exact Nat.zero_le _
    have h0 := (mem_filter.mp h₀).2
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun π hπ => ?_))
      (card_equivAgree_mul_pow_le (card_cslot P N) (card_cpoint P N) A π₀)
    have h := (mem_filter.mp hπ).2
    exact mem_filter.mpr ⟨mem_univ _, fun a ha => (h a ha).trans (h0 a ha).symm⟩
  have h1 := (Nat.mul_le_mul_right ((6 * P * N) ^ A.card) (card_le_card hsub)).trans
    (card_biUnion_mul_le _ _ _ _ fun g _ => hone g)
  have hcg : (univ : Finset ({a // a ∈ A} → Bool × Fin P)).card = (2 * P) ^ A.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe]
    simp [Fintype.card_prod]
  have hm : (6 * P * N) ^ A.card = (2 * P) ^ A.card * (N * 3) ^ A.card := by
    rw [← mul_pow]; congr 1; ring
  rw [hcg, hm] at h1
  rw [← hAc]
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (2 * P) ^ A.card * ((cpinEx Z G).card * (N * 3) ^ A.card)
      = (cpinEx Z G).card * ((2 * P) ^ A.card * (N * 3) ^ A.card) := by ring
    _ ≤ _ := h1

/-! ### Code sets on the positions -/

/-- The candidate image maps. -/
def cpsiSet (R Q : Finset (Fin (2 * P * N))) : Finset (Fin (2 * P * N) → Fin (2 * P * N)) :=
  Fintype.piFinset fun r => if r ∈ R then Q else {r}

/-- The candidate corner maps. -/
def ctauSet (R : Finset (Fin (2 * P * N))) : Finset (Fin (2 * P * N) → Fin 3 → Fin 3) :=
  Fintype.piFinset fun r => if r ∈ R then univ else {id}

/-- The candidate vertex assignments: the corners of `r ∈ R` lie in the fibres of the
matching corners of `ψ r`. -/
def ccodeSet (p : Fin (N * 3) → Fin (N * 3)) (R : Finset (Fin (2 * P * N))) (ψ : Fin (2 * P * N) →
    Fin (2 * P * N))
    (τ : Fin (2 * P * N) → Fin 3 → Fin 3) (GQ : Fin (2 * P * N) → Fin 3 → Fin (N * 3)) :
    Finset (Fin (2 * P * N) → Fin 3 → Fin (N * 3)) :=
  Fintype.piFinset fun r =>
    if r ∈ R then Fintype.piFinset (fun c => fibre p (GQ (ψ r) (τ r c))) else {GQ r}

/-- The candidate vertices of the self-explained positions `W` and of the other images `Q`. -/
def cbaseSet (p : Fin (N * 3) → Fin (N * 3)) (j₀ : Fin (N * 3)) (W Q : Finset (Fin (2 * P * N))) :
    Finset (Fin (2 * P * N) → Fin 3 → Fin (N * 3)) :=
  Fintype.piFinset fun r => if r ∈ W then selfSet p else if r ∈ Q then univ else {fun _ => j₀}

theorem card_cpsiSet (R Q : Finset (Fin (2 * P * N))) : (cpsiSet R Q).card = Q.card ^ R.card := by
  rw [cpsiSet, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, card_singleton]
  exact prod_ite_const R _

theorem card_ctauSet (R : Finset (Fin (2 * P * N))) : (ctauSet R).card = 27 ^ R.card := by
  rw [ctauSet, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, card_singleton]
  rw [prod_ite_const]
  simp

theorem card_ccodeSet_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ}
    (hg : ∀ a, (fibre p a).card ≤ g) (R : Finset (Fin (2 * P * N))) (ψ : Fin (2 * P * N) → Fin (2 *
        P * N))
    (τ : Fin (2 * P * N) → Fin 3 → Fin 3) (GQ : Fin (2 * P * N) → Fin 3 → Fin (N * 3)) :
    (ccodeSet p R ψ τ GQ).card ≤ (g ^ 3) ^ R.card := by
  rw [ccodeSet, Fintype.card_piFinset, ← prod_ite_const R (g ^ 3)]
  refine prod_le_prod' fun r _ => ?_
  split_ifs with h
  · rw [Fintype.card_piFinset, Fin.prod_univ_three, pow_three']
    exact Nat.mul_le_mul (Nat.mul_le_mul (hg _) (hg _)) (hg _)
  · rw [card_singleton]

theorem card_cbaseSet_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hg : ∀ a, (fibre p a).card ≤ g) (j₀ : Fin (N * 3)) (W Q : Finset (Fin (2 * P * N))) :
    (cbaseSet p j₀ W Q).card ≤
      (9 * (N * 3 * (N * 3) * (g + 1))) ^ W.card * ((N * 3) ^ 3) ^ Q.card := by
  rw [cbaseSet, Fintype.card_piFinset, ← prod_ite_const W, ← prod_ite_const Q,
    ← prod_mul_distrib]
  refine prod_le_prod' fun r _ => ?_
  have h1 : 1 ≤ (N * 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
  by_cases hW : r ∈ W
  · rw [if_pos hW, if_pos hW]
    refine (card_selfSet_le hg).trans (Nat.le_mul_of_pos_right _ ?_)
    split_ifs <;> omega
  · rw [if_neg hW, if_neg hW, one_mul]
    by_cases hQ : r ∈ Q
    · rw [if_pos hQ, if_pos hQ]; simp
    · rw [if_neg hQ, if_neg hQ, card_singleton]

/-! ### Codes -/

/-- The tuples matching some code: `R` sent onto positions of `W ∪ Q`, `W` self-explained. -/
def cCodeEv (p : Fin (N * 3) → Fin (N * 3)) (j₀ : Fin (N * 3)) (R W Q : Finset (Fin (2 * P * N))) :
    Finset (CSample P N) :=
  (cpsiSet R univ).biUnion fun ψ => (ctauSet R).biUnion fun τ =>
    (cbaseSet p j₀ W Q).biUnion fun GQ =>
      (ccodeSet p R ψ τ GQ).biUnion fun G => cpinEx (R ∪ (W ∪ Q)) G

/-- **The codes on `R`, `W` and `Q`**: a gain of `n²` per position of `R` and of `n` per
position of `W`. -/
theorem card_cCodeEv_mul_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hg : ∀ a, (fibre p a).card ≤ g) (j₀ : Fin (N * 3)) {R W Q : Finset (Fin (2 * P * N))}
    (hR : Disjoint R (W ∪ Q)) (hWQ : Disjoint W Q) :
    (cCodeEv p j₀ R W Q).card * (N * 3) ^ (2 * R.card + W.card) ≤
      hB P g ^ (2 * P * N) * (6 * P * N).factorial := by
  have hn0 : 0 < N * 3 := by omega
  obtain ⟨F, hF⟩ : ∃ F, F = (6 * P * N).factorial := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R.card := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = W.card := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = Q.card := ⟨_, rfl⟩
  rw [← hF, ← hρ, ← hw]
  have hz : (R ∪ (W ∪ Q)).card = ρ + w + q := by
    rw [card_union_of_disjoint hR, card_union_of_disjoint hWQ, hρ, hw, hq']; omega
  have hq : ρ + w + q ≤ 2 * P * N := by
    have := card_le_univ (R ∪ (W ∪ Q))
    rwa [Fintype.card_fin, hz] at this
  have h1 : (cCodeEv p j₀ R W Q).card * (N * 3) ^ (3 * (ρ + w + q)) ≤
      ((P + 1) * (N * 3)) ^ ρ * (27 ^ ρ * ((9 * (N * 3 * (N * 3) * (g + 1))) ^ w *
        ((N * 3) ^ 3) ^ q * ((g ^ 3) ^ ρ * (3 ^ (3 * (ρ + w + q)) * F)))) := by
    obtain ⟨B, hB'⟩ : ∃ B, B = 3 ^ (3 * (ρ + w + q)) * F := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (N * 3) ^ (3 * (ρ + w + q)) := ⟨_, rfl⟩
    rw [← hB', ← hm]
    have hG : ∀ G, (cpinEx (R ∪ (W ∪ Q)) G).card * m ≤ B := by
      intro G
      have := card_cpinEx_mul_le (R ∪ (W ∪ Q)) G
      rwa [hz, ← hF, ← hB', ← hm] at this
    have h4 : ∀ ψ τ GQ, ((ccodeSet p R ψ τ GQ).biUnion fun G =>
        cpinEx (R ∪ (W ∪ Q)) G).card * m ≤ (g ^ 3) ^ ρ * B := by
      intro ψ τ GQ
      have hc := card_ccodeSet_le hg R ψ τ GQ
      rw [← hρ] at hc
      exact (card_biUnion_mul_le (ccodeSet p R ψ τ GQ) (fun G => cpinEx (R ∪ (W ∪ Q)) G) m B
        fun G _ => hG G).trans (Nat.mul_le_mul_right B hc)
    have hb := card_cbaseSet_le hN hg j₀ W Q
    rw [← hw, ← hq'] at hb
    have h3 : ∀ ψ τ, ((cbaseSet p j₀ W Q).biUnion fun GQ =>
        (ccodeSet p R ψ τ GQ).biUnion fun G => cpinEx (R ∪ (W ∪ Q)) G).card * m ≤
        (9 * (N * 3 * (N * 3) * (g + 1))) ^ w * ((N * 3) ^ 3) ^ q * ((g ^ 3) ^ ρ * B) :=
      fun ψ τ => (card_biUnion_mul_le _ _ m _ fun GQ _ => h4 ψ τ GQ).trans
        (Nat.mul_le_mul_right _ hb)
    have h2 : ∀ ψ, ((ctauSet R).biUnion fun τ => (cbaseSet p j₀ W Q).biUnion fun GQ =>
        (ccodeSet p R ψ τ GQ).biUnion fun G => cpinEx (R ∪ (W ∪ Q)) G).card * m ≤
        27 ^ ρ * ((9 * (N * 3 * (N * 3) * (g + 1))) ^ w * ((N * 3) ^ 3) ^ q *
          ((g ^ 3) ^ ρ * B)) := fun ψ =>
      (card_biUnion_mul_le _ _ m _ fun τ _ => h3 ψ τ).trans
        (le_of_eq (by rw [card_ctauSet, hρ]))
    have hpos : (univ : Finset (Fin (2 * P * N))).card ≤ (P + 1) * (N * 3) := by
      rw [card_univ, Fintype.card_fin]
      nlinarith
    exact (card_biUnion_mul_le _ _ m _ fun ψ _ => h2 ψ).trans
      (by rw [card_cpsiSet, ← hρ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpos _))
  have h5 := h_arith hn0 h1
  have hg3 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hb1 : 729 * (P + 1) * g ^ 3 ≤ hB P g :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have hb2 : 243 * (g + 1) ≤ hB P g := by
    have : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    unfold hB
    nlinarith
  have hb3 : 27 ≤ hB P g := by unfold hB; nlinarith
  have hb0 : 1 ≤ hB P g := one_le_hB P g
  calc (cCodeEv p j₀ R W Q).card * (N * 3) ^ (2 * ρ + w)
      ≤ (729 * (P + 1) * g ^ 3) ^ ρ * (243 * (g + 1)) ^ w * 27 ^ q * F := h5
    _ ≤ hB P g ^ ρ * hB P g ^ w * hB P g ^ q * F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb1 _)
          (Nat.pow_le_pow_left hb2 _)) (Nat.pow_le_pow_left hb3 _))
    _ = hB P g ^ (ρ + w + q) * F := by rw [pow_add, pow_add]
    _ ≤ hB P g ^ (2 * P * N) * F := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb0 hq)

/-! ### One map -/

/-- **An explained position is self-explained or sent onto another position.** -/
theorem cself_or_other {π : CSample P N} {p : Fin (N * 3) → Fin (N * 3)} {r : Fin (2 * P * N)}
    (hr : r ∈ cexplSet π p) :
    cvar π r ∈ selfSet p ∨ ∃ r', r' ≠ r ∧ crv π r' = (crv π r).image p := by
  classical
  rcases mem_cexplSet.mp hr with h | h
  · obtain ⟨⟨a, ha⟩, k', hk'⟩ := mem_chitSet.mp h
    by_cases hk : k' = r
    · left
      rw [hk] at hk'
      obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
      obtain ⟨c, rfl⟩ := mem_crv.mp ha1
      have hmem : p (cvar π r c) ∈ crv π r := by
        rw [hk']; exact mem_image_of_mem p ha1
      obtain ⟨c', hc'⟩ := mem_crv.mp hmem
      refine mem_filter.mpr ⟨mem_univ _, c, c', ?_, Or.inr hc'⟩
      rintro rfl
      exact (mem_filter.mp ha2).2 hc'.symm
    · exact Or.inr ⟨k', hk, hk'⟩
  · obtain ⟨-, y, hy, y', hy', hne, he⟩ := mem_cfoldSet.mp h
    obtain ⟨c, rfl⟩ := mem_crv.mp hy
    obtain ⟨c', rfl⟩ := mem_crv.mp hy'
    exact Or.inl (mem_filter.mpr ⟨mem_univ _, c, c', fun h => hne (by rw [h]), Or.inl he.symm⟩)

open Classical in
/-- The tuples on which `p` explains at least `E` positions. -/
noncomputable def cexplBad (p : Fin (N * 3) → Fin (N * 3)) (E : ℕ) : Finset (CSample P N) :=
  univ.filter fun π => E ≤ (cexplSet π p).card

open Classical in
/-- The admissible triples `(R, W, Q)` of a code for `E` explained positions. -/
noncomputable def cTriples (P N E : ℕ) :
    Finset (Finset (Fin (2 * P * N)) × Finset (Fin (2 * P * N)) × Finset (Fin (2 * P * N))) :=
  univ.filter fun t => Disjoint t.1 (t.2.1 ∪ t.2.2) ∧ Disjoint t.2.1 t.2.2 ∧
    2 * E ≤ 3 * (2 * t.1.card + t.2.1.card)

theorem card_cTriples_le (P N E : ℕ) : (cTriples P N E).card ≤ (2 ^ (2 * P * N)) ^ 3 := by
  classical
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  ring

theorem cexplBad_subset (j₀ : Fin (N * 3)) (p : Fin (N * 3) → Fin (N * 3)) (E : ℕ) :
    cexplBad (P := P) p E ⊆ (cTriples P N E).biUnion fun t => cCodeEv p j₀ t.1 t.2.1 t.2.2 := by
  classical
  intro π hπ
  have hE := (mem_filter.mp hπ).2
  obtain ⟨W, hW⟩ : ∃ W, W = (cexplSet π p).filter fun r => cvar π r ∈ selfSet p := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (cexplSet π p).filter fun r => ¬ cvar π r ∈ selfSet p := ⟨_, rfl⟩
  have hcard : W.card + H.card = (cexplSet π p).card := by
    rw [hW, hH]; exact card_filter_add_card_filter_not _
  have hWs : ∀ r ∈ W, cvar π r ∈ selfSet p := fun r hr => by
    rw [hW] at hr; exact (mem_filter.mp hr).2
  have hHs : ∀ r ∈ H, cvar π r ∉ selfSet p := fun r hr => by
    rw [hH] at hr; exact (mem_filter.mp hr).2
  have hHex : ∀ r ∈ H, ∃ r', r' ≠ r ∧ crv π r' = (crv π r).image p := by
    intro r hr
    have hr' := hr
    rw [hH] at hr'
    exact (cself_or_other (mem_filter.mp hr').1).resolve_left (hHs r hr)
  let ψ₀ : Fin (2 * P * N) → Fin (2 * P * N) := fun r => if h : r ∈ H then (hHex r h).choose else r
  have hψ₀ : ∀ r ∈ H, ψ₀ r ≠ r ∧ crv π (ψ₀ r) = (crv π r).image p := by
    intro r hr
    simp only [ψ₀, dif_pos hr]
    exact (hHex r hr).choose_spec
  obtain ⟨R, hRH, hRd, hR3⟩ := exists_disjoint_image_of_ne H ψ₀ fun r hr => (hψ₀ r hr).1
  let ψ : Fin (2 * P * N) → Fin (2 * P * N) := fun r => if r ∈ R then ψ₀ r else r
  have hψR : ∀ r ∈ R, ψ r = ψ₀ r := fun r hr => by simp only [ψ, if_pos hr]
  have himg : R.image ψ = R.image ψ₀ := image_congr fun r hr => hψR r hr
  rw [← himg] at hRd
  have hψ : ∀ r ∈ R, ψ r ≠ r ∧ crv π (ψ r) = (crv π r).image p := fun r hr => by
    rw [hψR r hr]; exact hψ₀ r (hRH hr)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = R.image ψ \ W := ⟨_, rfl⟩
  have hRW : ∀ r ∈ R, r ∉ W := fun r hr hrW => hHs r (hRH hr) (hWs r hrW)
  have hRQ : ∀ r ∈ R, r ∉ Q := fun r hr hrQ => by
    rw [hQ] at hrQ
    exact disjoint_left.mp hRd hr (mem_sdiff.mp hrQ).1
  have hRWQ : ∀ r ∈ R, r ∉ W ∪ Q := fun r hr h => by
    rcases mem_union.mp h with h | h
    · exact hRW r hr h
    · exact hRQ r hr h
  have hψWQ : ∀ r ∈ R, ψ r ∈ W ∪ Q := by
    intro r hr
    by_cases h : ψ r ∈ W
    · exact mem_union_left _ h
    · rw [hQ]
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem ψ hr, h⟩)
  have hτex : ∀ r ∈ R, ∀ c, ∃ c', cvar π (ψ r) c' = p (cvar π r c) := by
    intro r hr c
    have : p (cvar π r c) ∈ crv π (ψ r) := by
      rw [(hψ r hr).2]; exact mem_image_of_mem p (mem_crv.mpr ⟨c, rfl⟩)
    exact mem_crv.mp this
  let τ : Fin (2 * P * N) → Fin 3 → Fin 3 := fun r =>
    if h : r ∈ R then fun c => (hτex r h c).choose else id
  have hτ : ∀ r ∈ R, ∀ c, cvar π (ψ r) (τ r c) = p (cvar π r c) := by
    intro r hr c
    simp only [τ, dif_pos hr]
    exact (hτex r hr c).choose_spec
  let GQ : Fin (2 * P * N) → Fin 3 → Fin (N * 3) := fun q =>
    if q ∈ W ∪ Q then cvar π q else fun _ => j₀
  let G : Fin (2 * P * N) → Fin 3 → Fin (N * 3) := fun r => if r ∈ R then cvar π r else GQ r
  refine mem_biUnion.mpr ⟨(R, W, Q), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
  · exact disjoint_left.mpr hRWQ
  · rw [hQ]; exact disjoint_sdiff
  · show 2 * E ≤ 3 * (2 * R.card + W.card)
    omega
  refine mem_biUnion.mpr ⟨ψ, Fintype.mem_piFinset.mpr fun r => ?_, mem_biUnion.mpr
    ⟨τ, Fintype.mem_piFinset.mpr fun r => ?_, mem_biUnion.mpr
    ⟨GQ, Fintype.mem_piFinset.mpr fun q => ?_, mem_biUnion.mpr
    ⟨G, Fintype.mem_piFinset.mpr fun r => ?_, mem_filter.mpr ⟨mem_univ _, fun k hk c => ?_⟩⟩⟩⟩⟩
  · by_cases hr : r ∈ R
    · rw [if_pos hr]; exact mem_univ _
    · rw [if_neg hr]; simp [ψ, hr]
  · by_cases hr : r ∈ R
    · rw [if_pos hr]; exact mem_univ _
    · rw [if_neg hr]; simp [τ, hr]
  · by_cases hqW : q ∈ W
    · rw [if_pos hqW]
      simp only [GQ, if_pos (mem_union_left Q hqW)]
      exact hWs q hqW
    · rw [if_neg hqW]
      by_cases hqQ : q ∈ Q
      · rw [if_pos hqQ]; exact mem_univ _
      · rw [if_neg hqQ]
        have : q ∉ W ∪ Q := fun h => (mem_union.mp h).elim hqW hqQ
        simp only [GQ, if_neg this, mem_singleton]
  · by_cases hr : r ∈ R
    · rw [if_pos hr]
      refine Fintype.mem_piFinset.mpr fun c => mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [G, GQ, if_pos hr, if_pos (hψWQ r hr)]
      exact (hτ r hr c).symm
    · rw [if_neg hr]; simp [G, hr]
  · rcases mem_union.mp hk with hk | hk
    · simp [G, hk]
    · have hk' : k ∈ W ∪ Q := hk
      have hkR : k ∉ R := fun h => hRWQ k h hk'
      simp only [G, GQ, if_neg hkR, if_pos hk']

/-- **One map**: at most a `8^{2PN} hB^{2PN} n^{-e}` fraction of the tuples have `E`
positions explained by `p`, whenever `3e ≤ 2E`. -/
theorem card_cexplBad_mul_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hg : ∀ a, (fibre p a).card ≤ g) {E e : ℕ} (he : 3 * e ≤ 2 * E) :
    (cexplBad (P := P) p E).card * (N * 3) ^ e ≤
      (2 ^ (2 * P * N)) ^ 3 * (hB P g ^ (2 * P * N) * (6 * P * N).factorial) := by
  classical
  have j₀ : Fin (N * 3) := ⟨0, by omega⟩
  refine (Nat.mul_le_mul_right _ (card_le_card (cexplBad_subset j₀ p E))).trans ?_
  refine (card_biUnion_mul_le _ _ _ _ fun t ht => ?_).trans
    (Nat.mul_le_mul_right _ (card_cTriples_le P N E))
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp ht
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (card_cCodeEv_mul_le hN hg j₀ h1 h2)

/-! ### All maps -/

/-- **The light event is rare**:
`|cLightBad P N g m| · n^m ≤ (n+1) 2^n 8^{2PN} hB^{2PN} (n!)^{2P}`. -/
theorem card_cLightBad_mul_le (hN : 0 < N) (g m : ℕ) :
    (cLightBad P N g m).card * (N * 3) ^ m ≤
      (N * 3 + 1) * (2 ^ (N * 3) * ((2 ^ (2 * P * N)) ^ 3 *
        (hB P g ^ (2 * P * N) * (6 * P * N).factorial))) := by
  classical
  set n := N * 3 with hn
  have hn0 : 0 < n := by omega
  set c := (2 ^ (2 * P * N)) ^ 3 * (hB P g ^ (2 * P * N) * (6 * P * N).factorial) with hc
  have hsub : cLightBad P N g m ⊆ (range (n + 1)).biUnion fun k =>
      (movMaps N g k).biUnion fun p => cexplBad (P := P) p ((3 * (k + m) + 1) / 2) := by
    intro π hπ
    obtain ⟨p, hpf, hex⟩ := mem_cLightBad.mp hπ
    have hkn : (movedSet p).card ≤ n := by
      have := card_le_univ (movedSet p)
      rwa [Fintype.card_fin] at this
    exact mem_biUnion.mpr ⟨(movedSet p).card, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_univ _, hpf, rfl⟩, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩⟩
  have hone : ∀ k ∈ range (n + 1), ((movMaps N g k).biUnion fun p =>
      cexplBad (P := P) p ((3 * (k + m) + 1) / 2)).card * n ^ m ≤ 2 ^ n * c := by
    intro k _
    have h1 : ((movMaps N g k).biUnion fun p =>
        cexplBad (P := P) p ((3 * (k + m) + 1) / 2)).card * n ^ (k + m) ≤
          (2 ^ n * n ^ k) * c := by
      refine (card_biUnion_mul_le _ _ _ _ fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (card_movMaps_le N g k))
      obtain ⟨hpf, -⟩ := (mem_filter.mp hp).2
      exact card_cexplBad_mul_le hN hpf (by omega)
    have h2 : ((movMaps N g k).biUnion fun p =>
        cexplBad (P := P) p ((3 * (k + m) + 1) / 2)).card * n ^ m * n ^ k ≤
          (2 ^ n * c) * n ^ k := by
      calc _ = ((movMaps N g k).biUnion fun p =>
            cexplBad (P := P) p ((3 * (k + m) + 1) / 2)).card * n ^ (k + m) := by ring
        _ ≤ (2 ^ n * n ^ k) * c := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos hn0 _)
  refine (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
    ((card_biUnion_mul_le _ _ _ _ hone).trans (le_of_eq ?_))
  rw [card_range]

/-! ### The mass -/

/-- The junk factor of the light count is at most `(n+1) hC^n`. -/
theorem cjunk_le (P N g : ℕ) :
    (N * 3 + 1) * (2 ^ (N * 3) * ((2 ^ (2 * P * N)) ^ 3 *
        (hB P g ^ (2 * P * N) * (6 * P * N).factorial))) ≤
      ((N * 3 + 1) * hC P g ^ (N * 3)) * (6 * P * N).factorial := by
  have h1 : hB P g ^ (2 * P * N) ≤ (hB P g ^ P) ^ (N * 3) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (one_le_hB P g) (by nlinarith)
  have h2 : (2 ^ (2 * P * N)) ^ 3 = (2 ^ (2 * P)) ^ (N * 3) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  have h3 : hC P g ^ (N * 3) = 2 ^ (N * 3) * ((2 ^ (2 * P)) ^ (N * 3) * (hB P g ^ P) ^ (N * 3)) :=
      by
    rw [hC, mul_pow, mul_pow]; ring
  rw [h3, h2]
  have := Nat.mul_le_mul_left ((2 ^ (2 * P)) ^ (N * 3)) h1
  calc (N * 3 + 1) * (2 ^ (N * 3) * ((2 ^ (2 * P)) ^ (N * 3) *
        (hB P g ^ (2 * P * N) * (6 * P * N).factorial)))
      = (N * 3 + 1) * 2 ^ (N * 3) * ((2 ^ (2 * P)) ^ (N * 3) * hB P g ^ (2 * P * N)) *
          (6 * P * N).factorial := by ring
    _ ≤ (N * 3 + 1) * 2 ^ (N * 3) * ((2 ^ (2 * P)) ^ (N * 3) * (hB P g ^ P) ^ (N * 3)) *
          (6 * P * N).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    _ = _ := by ring

end Regular

end Redundancy
