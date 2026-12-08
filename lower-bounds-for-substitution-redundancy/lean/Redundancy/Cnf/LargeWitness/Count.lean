import Redundancy.Cnf.LargeWitness.Finite

/-!
# Counting witnesses with union-closed sets

Nested closures, locality and the adaptive chain that count union-closed witnesses. Used for the
case of many moved variables in Theorem 2.
-/

/-! ## The count (deterministic core)

* `robust_transfer`: robustness of `x` only reads the centres whose neighbourhood meets
  `nbhd x` and the blocked variables in `nbhd x`.
* `Nest F B E₀ E`: `E` is obtained from `E₀` by adding sets all of whose centres are non-robust
  at the moment they enter. `exists_closedU_from`: a `ClosedU` set nested over a given one.
* `nest_subset_of_closed`: if `E'` is closed for `B'` and `E''` is nested over `E'` for
  `B ⊇ B'`, every new centre is linked to a new blocked variable by a chain of new centres.
* `zone F r W`: the `r`-fold neighbourhood of `W`. `nest_far`: at most `s` new centres, new
  blocked variables outside `zone (2s+2) W` ⟹ no new centre in `cenN W`.
* `glue_corner`: a block-satisfying corner of `E'` and a local solution on the new centres
  glue to a block-satisfying corner of `E''`.
* **`count_forced_values`**: a pool of candidate settings, each variable outside `B₀` read by at
  most
  `θ` of them, each locally block-satisfiable (this is where (L3) enters). If the pool is
  larger than `θ ·` (zone size), one candidate has a union-closed witness. The candidates are
  chosen one at a time, far from everything built so far; a step either ends with a witness
  or adds more than `s` centres, and the token count bounds the number of such steps. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Locality of robustness -/

theorem nbhd_symm {F : Finset (Pattern n)} {u y : Fin n} (h : u ∈ nbhd F y) : y ∈ nbhd F u := by
  rcases mem_nbhd_iff.mp h with rfl | ⟨R, hR, hy, hu⟩
  · exact mem_nbhd_self F _
  · exact mem_nbhd_iff.mpr (Or.inr ⟨R, hR, hu, hy⟩)

theorem mem_cenN {F : Finset (Pattern n)} {E : Finset (Fin n)} {u : Fin n} :
    u ∈ cenN F E ↔ ∃ x ∈ E, u ∈ nbhd F x := by
  unfold cenN
  exact mem_biUnion

/-- **Robustness is local**: it reads the centres adjacent to `x` and the blocked variables in
`nbhd x`. -/
theorem robust_transfer {F : Finset (Pattern n)} {E E' B B' : Finset (Fin n)} {x : Fin n}
    (hB : ∀ u ∈ nbhd F x, u ∈ B' → u ∈ B)
    (h1 : ∀ y ∈ E', y ≠ x → ∀ u ∈ nbhd F x, u ∈ nbhd F y → y ∈ E)
    (h2 : ∀ y ∈ E, y ≠ x → y ∈ nbhd F x → y ∈ E')
    (h : Robust F E B x) : Robust F E' B' x :=
  robust_of_local
    (fun u hu hp => ⟨fun hb => hp.1 (hB u hu hb),
      fun y hy hyx hyu => hp.2 y (h1 y hy hyx u hu hyu) hyx hyu⟩)
    (fun _ hQ hxQ ⟨y, hy, hyx, hyQ⟩ =>
      ⟨y, h2 y hy hyx (support_subset_nbhd hQ hxQ hyQ), hyx, hyQ⟩) h

/-! ### Nested closures -/

/-- **`E` is nested over `E₀`**: obtained by adding sets of centres that are all non-robust
when they enter. -/
inductive Nest (F : Finset (Pattern n)) (B E₀ : Finset (Fin n)) : Finset (Fin n) → Prop
  | base : Nest F B E₀ E₀
  | step {E Y : Finset (Fin n)} : Nest F B E₀ E → (∀ x ∈ Y, ¬ Robust F (E ∪ Y) B x) →
      Nest F B E₀ (E ∪ Y)

theorem Nest.subset {F : Finset (Pattern n)} {B E₀ E : Finset (Fin n)} (h : Nest F B E₀ E) :
    E₀ ⊆ E := by
  induction h with
  | base => exact Subset.refl _
  | step _ _ ih => exact ih.trans subset_union_left

theorem Nest.tokInv {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    {B E₀ E : Finset (Fin n)} (hT : TokInv F B E₀) (h : Nest F B E₀ E) : TokInv F B E := by
  induction h with
  | base => exact hT
  | step _ hY ih => exact tokInv_step h3 hlit ih hY

/-- The token invariant survives enlarging the blocked set. -/
theorem tokInv_mono {F : Finset (Pattern n)} {B B' E : Finset (Fin n)} (hBB : B ⊆ B')
    (h : TokInv F B E) : TokInv F B' E := by
  obtain ⟨t, h1, h2⟩ := h
  refine ⟨t, fun x hx hxB => (h1 x hx fun hb => hxB (hBB hb)).trans
    (sum_le_sum fun Q _ => Nat.add_le_add_left ?_ _), h2⟩
  unfold tokB
  refine card_le_card fun u hu => ?_
  rw [mem_filter] at hu ⊢
  exact ⟨hu.1, hBB hu.2⟩

open Classical in
/-- **A union-closed set nested over a given set with the token invariant.** -/
theorem exists_closedU_from {F : Finset (Pattern n)} {D d R R' : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * D < d) {B E₀ : Finset (Fin n)} (hT : TokInv F B E₀)
    (hE₀ : E₀.card ≤ d * (3 * D + 3) * B.card)
    (hR : D * (d * (3 * D + 3) * B.card + R') ≤ R) :
    ∃ E : Finset (Fin n), Nest F B E₀ E ∧ ClosedU F R' B E ∧
      E.card ≤ d * (3 * D + 3) * B.card := by
  have hsmall : ∀ E : Finset (Fin n), TokInv F B E → D * E.card ≤ R →
      E.card ≤ d * (3 * D + 3) * B.card := by
    intro E hT hER
    have h := card_le_of_tokInv h3 hdeg hexp hER hT
    have h1 : E.card ≤ (d - 2 * D) * E.card := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (d - 2 * D) * E.card + 2 * D * E.card = d * E.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd.le]
    omega
  obtain ⟨E, hE, hmax⟩ := ((univ : Finset (Finset (Fin n))).filter fun E =>
      Nest F B E₀ E ∧ E.card ≤ d * (3 * D + 3) * B.card).exists_max_image card
    ⟨E₀, mem_filter.mpr ⟨mem_univ _, Nest.base, hE₀⟩⟩
  obtain ⟨-, hEN, hEc⟩ := mem_filter.mp hE
  refine ⟨E, hEN, fun Y hY hYE hYR => ?_, hEc⟩
  by_contra hno
  push Not at hno
  have hN' : Nest F B E₀ (E ∪ Y) := Nest.step hEN hno
  have hT' := hN'.tokInv h3 hlit hT
  have hcard : (E ∪ Y).card = E.card + Y.card := card_union_of_disjoint hYE.symm
  have hc' : (E ∪ Y).card ≤ d * (3 * D + 3) * B.card :=
    hsmall _ hT' ((Nat.mul_le_mul_left D (by omega)).trans hR)
  have := hmax (E ∪ Y) (mem_filter.mpr ⟨mem_univ _, hN', hc'⟩)
  have := card_pos.mpr hY
  omega

/-- **New centres are linked to new blocked variables.** -/
theorem nest_subset_of_closed {F : Finset (Pattern n)} {R' : ℕ} {B' B E' E'' : Finset (Fin n)}
    (hcl : ClosedU F R' B' E') (S : Finset (Fin n)) (hN : Nest F B E' E'') :
    (∀ x ∈ E'' \ E', (∃ u ∈ nbhd F x, u ∈ B ∧ u ∉ B') → x ∈ S) →
    (∀ x ∈ E'' \ E', ∀ y ∈ E'' \ E', y ∈ S → (∃ u ∈ nbhd F x, u ∈ nbhd F y) → x ∈ S) →
    (E'' \ E').card ≤ R' → E'' \ E' ⊆ S := by
  induction hN with
  | base =>
    intro _ _ _
    simp
  | @step E Y hN' hY ih =>
    intro h1 h2 hR
    have hsub : E \ E' ⊆ (E ∪ Y) \ E' := sdiff_subset_sdiff subset_union_left (Subset.refl _)
    have ihS : E \ E' ⊆ S := ih (fun x hx => h1 x (hsub hx))
      (fun x hx y hy => h2 x (hsub hx) y (hsub hy)) ((card_le_card hsub).trans hR)
    by_contra hnot
    have hne : (((E ∪ Y) \ E') \ S).Nonempty := by
      obtain ⟨x, hx, hxS⟩ := not_subset.mp hnot
      exact ⟨x, mem_sdiff.mpr ⟨hx, hxS⟩⟩
    have hdisj : Disjoint (((E ∪ Y) \ E') \ S) E' := by
      rw [disjoint_left]
      intro x hx hxE
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hxE
    obtain ⟨x, hx, hr⟩ := hcl _ hne hdisj ((card_le_card sdiff_subset).trans hR)
    obtain ⟨hx1, hxS⟩ := mem_sdiff.mp hx
    have hxY : x ∈ Y := by
      rcases mem_union.mp (mem_sdiff.mp hx1).1 with h | h
      · exact absurd (ihS (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hx1).2⟩)) hxS
      · exact h
    refine hY x hxY (robust_transfer ?_ ?_ ?_ hr)
    · intro u hu hb
      by_contra hb'
      exact hxS (h1 x hx1 ⟨u, hu, hb, hb'⟩)
    · intro y hy _ u hu hyu
      by_cases hyE : y ∈ E'
      · exact mem_union_left _ hyE
      · have hy1 : y ∈ (E ∪ Y) \ E' := mem_sdiff.mpr ⟨hy, hyE⟩
        exact mem_union_right _ (mem_sdiff.mpr
          ⟨hy1, fun hyS => hxS (h2 x hx1 y hy1 hyS ⟨u, hu, hyu⟩)⟩)
    · intro y hy _ _
      rcases mem_union.mp hy with h | h
      · exact mem_union_left _ (hN'.subset h)
      · exact (mem_sdiff.mp (mem_sdiff.mp h).1).1

/-! ### Zones -/

/-- The `r`-fold neighbourhood of `W`. -/
noncomputable def zone (F : Finset (Pattern n)) (r : ℕ) (W : Finset (Fin n)) : Finset (Fin n) :=
  (cenN F)^[r] W

theorem zone_succ (F : Finset (Pattern n)) (r : ℕ) (W : Finset (Fin n)) :
    zone F (r + 1) W = cenN F (zone F r W) := Function.iterate_succ_apply' _ _ _

theorem subset_cenN_self (F : Finset (Pattern n)) (W : Finset (Fin n)) : W ⊆ cenN F W :=
  fun u hu => mem_cenN.mpr ⟨u, hu, mem_nbhd_self F u⟩

theorem zone_mono (F : Finset (Pattern n)) (W : Finset (Fin n)) {a b : ℕ} (h : a ≤ b) :
    zone F a W ⊆ zone F b W := by
  induction b, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ m _ ih =>
    rw [zone_succ]
    exact ih.trans (subset_cenN_self F _)

theorem card_cenN_le_nu {F : Finset (Pattern n)} {ν : ℕ} (hν : ∀ x, (nbhd F x).card ≤ ν)
    (W : Finset (Fin n)) : (cenN F W).card ≤ ν * W.card := by
  unfold cenN
  refine card_biUnion_le.trans ((sum_le_sum fun x _ => hν x).trans ?_)
  rw [sum_const, smul_eq_mul, mul_comm]

theorem card_zone_le {F : Finset (Pattern n)} {ν : ℕ} (hν : ∀ x, (nbhd F x).card ≤ ν) (r : ℕ)
    (W : Finset (Fin n)) : (zone F r W).card ≤ ν ^ r * W.card := by
  induction r with
  | zero => simp [zone]
  | succ r ih =>
    rw [zone_succ, pow_succ]
    calc (cenN F (zone F r W)).card ≤ ν * (zone F r W).card := card_cenN_le_nu hν _
      _ ≤ ν * (ν ^ r * W.card) := Nat.mul_le_mul_left _ ih
      _ = ν ^ r * ν * W.card := by ring

/-- **An empty annulus**: a set of at most `s` variables misses one of `s + 1` disjoint
annuli. -/
theorem exists_gap (F : Finset (Pattern n)) (W N : Finset (Fin n)) {s : ℕ} (hN : N.card ≤ s) :
    ∃ i ≤ s, ∀ x ∈ N, x ∈ zone F (2 * i + 3) W → x ∈ zone F (2 * i + 1) W := by
  by_contra hno
  push Not at hno
  have h' : ∀ i : Fin (s + 1), ∃ x ∈ N, x ∈ zone F (2 * i.1 + 3) W ∧
      x ∉ zone F (2 * i.1 + 1) W := fun i => hno i.1 (Nat.lt_succ_iff.mp i.2)
  choose g hgN hg1 hg2 using h'
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · have := zone_mono F W (show 2 * i.1 + 3 ≤ 2 * j.1 + 1 by omega) (hg1 i)
      rw [hij] at this
      exact hg2 j this
    · have := zone_mono F W (show 2 * j.1 + 3 ≤ 2 * i.1 + 1 by omega) (hg1 j)
      rw [← hij] at this
      exact hg2 i this
  have := card_le_card_of_injOn g (s := univ) (t := N) (fun i _ => hgN i) hinj.injOn
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- **Few new centres far from `W` stay off `cenN W`.** -/
theorem nest_far {F : Finset (Pattern n)} {R' s : ℕ} {B' B E' E'' W : Finset (Fin n)}
    (hcl : ClosedU F R' B' E') (hN : Nest F B E' E'') (hs : (E'' \ E').card ≤ s) (hsR : s ≤ R')
    (hfar : ∀ u ∈ B, u ∉ B' → u ∉ zone F (2 * s + 2) W) :
    ∀ x ∈ E'' \ E', x ∉ cenN F W := by
  classical
  obtain ⟨i, hi, hgap⟩ := exists_gap F W (E'' \ E') hs
  have h1 : ∀ x ∈ E'' \ E', (∃ u ∈ nbhd F x, u ∈ B ∧ u ∉ B') →
      x ∈ (E'' \ E').filter fun x => x ∉ zone F (2 * i + 1) W := by
    rintro x hx ⟨u, hu, huB, huB'⟩
    refine mem_filter.mpr ⟨hx, fun hxz => hfar u huB huB'
      (zone_mono F W (show 2 * i + 1 + 1 ≤ 2 * s + 2 by omega) ?_)⟩
    rw [zone_succ]
    exact mem_cenN.mpr ⟨x, hxz, hu⟩
  have h2 : ∀ x ∈ E'' \ E', ∀ y ∈ E'' \ E',
      y ∈ (E'' \ E').filter (fun x => x ∉ zone F (2 * i + 1) W) →
      (∃ u ∈ nbhd F x, u ∈ nbhd F y) →
      x ∈ (E'' \ E').filter fun x => x ∉ zone F (2 * i + 1) W := by
    rintro x hx y hy hyS ⟨u, hu, hyu⟩
    refine mem_filter.mpr ⟨hx, fun hxz => (mem_filter.mp hyS).2 (hgap y hy ?_)⟩
    rw [show 2 * i + 3 = 2 * i + 1 + 1 + 1 from rfl, zone_succ, zone_succ]
    exact mem_cenN.mpr ⟨u, mem_cenN.mpr ⟨x, hxz, hu⟩, nbhd_symm hyu⟩
  have key := nest_subset_of_closed hcl _ hN h1 h2 (hs.trans hsR)
  intro x hx hxW
  refine (mem_filter.mp (key hx)).2 (zone_mono F W (show 0 + 1 ≤ 2 * i + 1 by omega) ?_)
  rw [zone_succ]
  exact hxW

/-! ### Gluing -/

/-- **A corner for the old centres and a local solution for the new ones glue.** -/
theorem glue_corner {F : Finset (Pattern n)} {R' s : ℕ} {B' E' E'' : Finset (Fin n)}
    {s₀ : Finset (Fin n × Bool)} {τ : Pattern n} {v₀ : Vertex n}
    (hcl : ClosedU F R' B' E') (hs₀ : litVars s₀ ⊆ B')
    (hv₀ : ∀ ib ∈ s₀, v₀ ib.1 = ib.2) (hv₀E : ∀ y ∈ E', Blk F y v₀)
    (hτ : ∀ ib ∈ τ.fixed, ib.1 ∈ B' → ib ∈ s₀)
    (hN : Nest F (B' ∪ τ.support) E' E'') (hs : (E'' \ E').card ≤ s) (hsR : s ≤ R')
    (hfar : ∀ u ∈ τ.support, u ∉ B' → u ∉ zone F (2 * s + 2) (B' ∪ cenN F E'))
    (hL : BSat F (E'' \ E') τ.fixed) :
    ∃ v : Vertex n, (∀ ib ∈ s₀, v ib.1 = ib.2) ∧ (∀ y ∈ E'', Blk F y v) ∧
      ∀ ib ∈ τ.fixed, v ib.1 = ib.2 := by
  classical
  obtain ⟨v₁, hv₁, hv₁N⟩ := hL
  have hNfar := nest_far hcl hN hs hsR (W := B' ∪ cenN F E')
    (fun u hu hu' => hfar u ((mem_union.mp hu).resolve_left hu') hu')
  have hLoc : ∀ i, (i ∈ cenN F (E'' \ E') ∨ (i ∈ τ.support ∧ i ∉ B')) →
      i ∉ B' ∪ cenN F E' := by
    rintro i (hi | ⟨hi, hi'⟩) hW
    · obtain ⟨x, hx, hix⟩ := mem_cenN.mp hi
      exact hNfar x hx (mem_cenN.mpr ⟨i, hW, nbhd_symm hix⟩)
    · exact hfar i hi hi' (zone_mono F _ (Nat.zero_le _) hW)
  refine ⟨fun i => if (i ∈ cenN F (E'' \ E') ∨ (i ∈ τ.support ∧ i ∉ B')) then v₁ i else v₀ i,
    ?_, ?_, ?_⟩
  · intro ib hib
    have : ¬ (ib.1 ∈ cenN F (E'' \ E') ∨ (ib.1 ∈ τ.support ∧ ib.1 ∉ B')) := fun h =>
      hLoc _ h (mem_union_left _ (hs₀ (mem_image_of_mem _ hib)))
    simp only [if_neg this]
    exact hv₀ ib hib
  · intro y hy
    by_cases hyE : y ∈ E'
    · refine blk_congr (fun u hu => ?_) (hv₀E y hyE)
      have : ¬ (u ∈ cenN F (E'' \ E') ∨ (u ∈ τ.support ∧ u ∉ B')) := fun h =>
        hLoc _ h (mem_union_right _ (mem_cenN.mpr ⟨y, hyE, hu⟩))
      simp only [if_neg this]
    · have hyN : y ∈ E'' \ E' := mem_sdiff.mpr ⟨hy, hyE⟩
      refine blk_congr (fun u hu => ?_) (hv₁N y hyN)
      have : u ∈ cenN F (E'' \ E') ∨ (u ∈ τ.support ∧ u ∉ B') :=
        Or.inl (mem_cenN.mpr ⟨y, hyN, hu⟩)
      simp only [if_pos this]
  · intro ib hib
    by_cases hb : ib.1 ∈ B'
    · have : ¬ (ib.1 ∈ cenN F (E'' \ E') ∨ (ib.1 ∈ τ.support ∧ ib.1 ∉ B')) := fun h =>
        hLoc _ h (mem_union_left _ hb)
      simp only [if_neg this]
      exact hv₀ ib (hτ ib hib hb)
    · have : ib.1 ∈ cenN F (E'' \ E') ∨ (ib.1 ∈ τ.support ∧ ib.1 ∉ B') :=
        Or.inr ⟨mem_support_of_fixed (b := ib.2) hib, hb⟩
      simp only [if_pos this]
      exact hv₁ ib hib

/-! ### The adaptive chain -/

/-- **A candidate that avoids a small set** outside `B₀`. -/
theorem exists_pool_avoid {α : Type*} {pool : Finset α} {pat : α → Pattern n}
    {B₀ X : Finset (Fin n)} {θ : ℕ}
    (hθ : ∀ y, y ∉ B₀ → (pool.filter fun a => y ∈ (pat a).support).card ≤ θ)
    (hX : θ * X.card < pool.card) :
    ∃ a ∈ pool, ∀ u ∈ (pat a).support, u ∉ B₀ → u ∉ X := by
  classical
  by_contra hno
  push Not at hno
  have hsub : pool ⊆ (X \ B₀).biUnion fun y => pool.filter fun a => y ∈ (pat a).support := by
    intro a ha
    obtain ⟨u, hu, huB, huX⟩ := hno a ha
    exact mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨huX, huB⟩, mem_filter.mpr ⟨ha, hu⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ y ∈ X \ B₀, (pool.filter fun a => y ∈ (pat a).support).card ≤ θ * X.card := by
    calc ∑ y ∈ X \ B₀, (pool.filter fun a => y ∈ (pat a).support).card
        ≤ ∑ _y ∈ X \ B₀, θ := sum_le_sum fun y hy => hθ y (mem_sdiff.mp hy).2
      _ = θ * (X \ B₀).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ θ * X.card := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
  omega

/-- **The count.** A large pool of candidate settings, each agreeing with `s₀` on `B₀`, each
variable outside `B₀` read by at most `θ` candidates, each block-satisfiable on every set of at
most `s` centres: some candidate has a union-closed set, relative to a set containing `B₀` and
its variables, and a corner with `s₀`, the candidate and the blocks. -/
theorem count_forced_values {F : Finset (Pattern n)} {D d R R' ν s θ b₀ m : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * D < d) (hν : ∀ x, (nbhd F x).card ≤ ν) (hsR : s ≤ R')
    {B₀ : Finset (Fin n)} {s₀ : Finset (Fin n × Bool)} (hs₀ : litVars s₀ ⊆ B₀)
    (hB₀ : B₀.card ≤ b₀)
    (hmem : ∀ E : Finset (Fin n), E.card ≤ d * (3 * D + 3) * (b₀ + 3 * m) → BSat F E s₀)
    (hR : D * (d * (3 * D + 3) * (b₀ + 3 * m) + R') ≤ R)
    {α : Type*} {pool : Finset α} {pat : α → Pattern n}
    (hw3 : ∀ a ∈ pool, (pat a).support.card ≤ 3)
    (hagree : ∀ a ∈ pool, ∀ ib ∈ (pat a).fixed, ib.1 ∈ B₀ → ib ∈ s₀)
    (hθ : ∀ y, y ∉ B₀ → (pool.filter fun a => y ∈ (pat a).support).card ≤ θ)
    (hL3 : ∀ a ∈ pool, ∀ N : Finset (Fin n), N.card ≤ s → BSat F N (pat a).fixed)
    (hpool : θ * (ν ^ (2 * s + 2) * ((1 + ν * (d * (3 * D + 3))) * (b₀ + 3 * m))) < pool.card)
    (hm : d * (3 * D + 3) * (b₀ + 3 * m) < m * (s + 1)) :
    ∃ a ∈ pool, ∃ (B E : Finset (Fin n)) (v : Vertex n), ClosedU F R' B E ∧
      (∀ ib ∈ s₀, v ib.1 = ib.2) ∧ (∀ y ∈ E, Blk F y v) ∧
      (∀ ib ∈ (pat a).fixed, v ib.1 = ib.2) ∧ B₀ ∪ (pat a).support ⊆ B := by
  classical
  by_contra hG
  have key : ∀ j, j ≤ m → ∃ B E : Finset (Fin n), B₀ ⊆ B ∧ B.card ≤ b₀ + 3 * j ∧
      ClosedU F R' B E ∧ TokInv F B E ∧ E.card ≤ d * (3 * D + 3) * B.card ∧
      j * (s + 1) ≤ E.card := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨E, hcl, hc, hT⟩ := exists_closedU (R' := R') h3 hdeg hlit hexp hd B₀
        ((Nat.mul_le_mul_left D (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (by omega)) R')).trans hR)
      exact ⟨B₀, E, Subset.refl _, by omega, hcl, hT, hc, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨B, E, hB₀B, hBc, hcl, hT, hEc, hEj⟩ := ih (by omega)
      have hBm : B.card ≤ b₀ + 3 * m := by omega
      have hEm : E.card ≤ d * (3 * D + 3) * (b₀ + 3 * m) :=
        hEc.trans (Nat.mul_le_mul_left _ hBm)
      -- the zone
      have hW : (B ∪ cenN F E).card ≤ (1 + ν * (d * (3 * D + 3))) * (b₀ + 3 * m) := by
        calc (B ∪ cenN F E).card ≤ B.card + (cenN F E).card := card_union_le _ _
          _ ≤ B.card + ν * E.card := Nat.add_le_add_left (card_cenN_le_nu hν E) _
          _ ≤ B.card + ν * (d * (3 * D + 3) * B.card) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hEc) _
          _ = (1 + ν * (d * (3 * D + 3))) * B.card := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hBm
      have hX : (zone F (2 * s + 2) (B ∪ cenN F E)).card ≤
          ν ^ (2 * s + 2) * ((1 + ν * (d * (3 * D + 3))) * (b₀ + 3 * m)) :=
        (card_zone_le hν _ _).trans (Nat.mul_le_mul_left _ hW)
      obtain ⟨a₀, hτ, hτfar⟩ := exists_pool_avoid hθ
        (lt_of_le_of_lt (Nat.mul_le_mul_left θ hX) hpool)
      set τ := pat a₀ with hτdef
      have hτB : ∀ ib ∈ τ.fixed, ib.1 ∈ B → ib ∈ s₀ := by
        intro ib hib hb
        by_cases hb0 : ib.1 ∈ B₀
        · exact hagree a₀ hτ ib hib hb0
        · exact absurd (zone_mono F _ (Nat.zero_le _) (mem_union_left _ hb))
            (hτfar ib.1 (mem_support_of_fixed (b := ib.2) hib) hb0)
      have hBn : (B ∪ τ.support).card ≤ b₀ + 3 * (j + 1) := by
        have := card_union_le B τ.support
        have : τ.support.card ≤ 3 := hw3 a₀ hτ
        omega
      have hBnm : (B ∪ τ.support).card ≤ b₀ + 3 * m := by omega
      have hTn : TokInv F (B ∪ τ.support) E := tokInv_mono subset_union_left hT
      obtain ⟨E'', hNest, hcl'', hc''⟩ := exists_closedU_from (R' := R') h3 hdeg hlit hexp hd hTn
        (hEc.trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left)))
        ((Nat.mul_le_mul_left D (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ hBnm) R')).trans hR)
      by_cases hsmall : (E'' \ E).card ≤ s
      · exfalso
        apply hG
        obtain ⟨v₀, hv₀, hv₀E⟩ := hmem E hEm
        obtain ⟨v, ha, hb, hc⟩ := glue_corner hcl (hs₀.trans hB₀B) hv₀ hv₀E hτB hNest hsmall
          hsR (fun u hu hu' => hτfar u hu fun h => hu' (hB₀B h)) (hL3 a₀ hτ _ hsmall)
        exact ⟨a₀, hτ, B ∪ τ.support, E'', v, hcl'', ha, hb, hc,
          union_subset_union hB₀B (Subset.refl _)⟩
      · refine ⟨B ∪ τ.support, E'', hB₀B.trans subset_union_left, hBn, hcl'',
          hNest.tokInv h3 hlit hTn, hc'', ?_⟩
        have := card_sdiff_add_card_eq_card hNest.subset
        have e : (j + 1) * (s + 1) = j * (s + 1) + (s + 1) := by ring
        omega
  obtain ⟨B, E, -, hBc, -, -, hEc, hEm⟩ := key m le_rfl
  have := hEc.trans (Nat.mul_le_mul_left (d * (3 * D + 3)) hBc)
  omega

end Critical

end Cnf

end Redundancy
