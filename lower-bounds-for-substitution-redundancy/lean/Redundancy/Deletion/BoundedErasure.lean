import Redundancy.Deletion.DeletionBudget
import Redundancy.Cnf.LargeWitness.CountFinite

/-!
# Deletion of boundedly many input clauses: the families

Consistency families restricted to sub-formulas and to small widths, and membership of settings far
from the deleted clauses. Used for Theorem 3(c).
-/

/-! ## Late erasure: the pinned two-fold-critical Duplicator

`F` is a 3-CNF (clauses as forbidden faces), `Er ⊆ F` the clauses that a
derivation erases (at any time), `H = dupFamily F ρ` the two-fold-critical Duplicator .

* `weaken`, `cap`: a consistency family for `F` is one for every sub-formula, and may be cut
  down to a smaller width.
* `peelRel_prune`: **`PeelRel` survives removing settings from the restriction.** So the
  restrictions of the package may be pruned off any bounded zone; `compat_prune`,
  `width_prune_ge`: the spread only loses the size of the zone in width.
* `mem_dupFamily_of_far`: a setting `τ` that is block-satisfiable on small centre sets is a
  member of the Duplicator at every restriction whose support is far from `τ` (an empty annulus
  separates the small unsatisfiable core into a part near `τ` and a part near `ρ`).
* `DblHit τ Q`: `τ` gives two variables of `Q` the values `Q` does not forbid. A clause that is
  critical at a member containing `τ` has exactly one true literal, so it is not doubly hit:
  `mCritRespecting_pinCap` — the Duplicator for `F`, pinned to `τ` and cut to width
  `k − (T + ν)`, **respects two-fold criticality for `F \ Er`** when `τ` doubly hits `Er`.
  (Unpinned this is false at `|Er| = 2`: erase the two critical clauses of a variable.)
* `closedWitnessU_avoid`: the union-closed witness of with the clause **outside `Er`**;
  the `≤ dd` candidates of `Er` are removed from the pool and paid for in line width. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Sub-formulas and width caps -/

/-- A consistency family for `F` is one for every sub-formula. -/
def weaken {F F' : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k) (hF' : F' ⊆ F) :
    ConsistencyFamily F' k where
  mem := H.mem
  empty_mem := H.empty_mem
  down := H.down
  extend := H.extend
  avoids := fun P hP => H.avoids P (hF' hP)

theorem adaptedTo_weaken {F F' : Finset (Pattern n)} {k : ℕ} {H : ConsistencyFamily F k}
    {ρ : Pattern n} (had : AdaptedTo F ρ H) (hF' : F' ⊆ F) : AdaptedTo F' ρ (weaken H hF') :=
  ⟨had.clash, had.sat⟩

/-- The members of width at most `k' ≤ k` form a `k'`-consistency family. -/
def cap {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k) (k' : ℕ) (hk : k' ≤ k) :
    ConsistencyFamily F k' where
  mem β := H.mem β ∧ β.width ≤ k'
  empty_mem := ⟨H.empty_mem, by simp [Pattern.width, Pattern.empty]⟩
  down := fun h hle => ⟨H.down h.1 hle, (card_le_card hle).trans h.2⟩
  extend := by
    rintro β ⟨hβ, -⟩ hw i hi
    obtain ⟨b, hb⟩ := H.extend hβ (lt_of_lt_of_le hw hk) i hi
    refine ⟨b, hb, ?_⟩
    change (insert (i, b) β.fixed).card ≤ k'
    have := card_insert_le (i, b) β.fixed
    unfold Pattern.width at hw
    omega
  avoids := fun P hP h => H.avoids P hP h.1

theorem adaptedTo_cap {F : Finset (Pattern n)} {k : ℕ} {H : ConsistencyFamily F k}
    {ρ : Pattern n} (had : AdaptedTo F ρ H) (k' : ℕ) (hk : k' ≤ k) :
    AdaptedTo F ρ (cap H k' hk) :=
  ⟨fun P hP => had.clash P hP.1,
    fun β P hβ hsub hw => ⟨had.sat β P hβ.1 hsub (hw.trans hk), hw⟩⟩

/-! ### Pruning a restriction -/

/-- **`PeelRel` survives removing settings from the restriction.** -/
theorem peelRel_prune {F : Finset (Pattern n)} {ρ ρ' : Pattern n} {R c : ℕ}
    (h : PeelRel F ρ R c) (hle : ρ'.support ⊆ ρ.support) : PeelRel F ρ' R c := by
  classical
  intro E hE hER B _ hnr
  have h1 := h E hE hER (B ∪ ρ.support) subset_union_right fun x hx hr =>
    hnr x hx (robust_of_local (fun u _ hp => ⟨fun hb => hp.1 (mem_union_left _ hb), hp.2⟩)
      (fun _ _ _ h => h) hr)
  refine h1.trans (Nat.mul_le_mul_left _ (card_le_card fun u hu => ?_))
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hu
  rcases mem_union.mp h1 with h1 | h1
  · exact mem_sdiff.mpr ⟨h1, fun h' => h2 (hle h')⟩
  · exact absurd h1 h2

/-- The restriction `ρ` with the settings on `Z` removed. -/
def prune (ρ : Pattern n) (Z : Finset (Fin n)) : Pattern n :=
  subPat ρ (ρ.fixed.filter fun ib => ib.1 ∉ Z) (filter_subset _ _)

theorem prune_support_subset (ρ : Pattern n) (Z : Finset (Fin n)) :
    (prune ρ Z).support ⊆ ρ.support :=
  support_mono (subPat_le _ _ _)

theorem prune_support_notMem {ρ : Pattern n} {Z : Finset (Fin n)} {u : Fin n}
    (hu : u ∈ (prune ρ Z).support) : u ∉ Z := by
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff _ u).mp hu
  exact (mem_filter.mp hb).2

/-- A face compatible with the pruned restriction is, off `Z`, compatible with the restriction. -/
theorem compat_prune {ρ A : Pattern n} {Z : Finset (Fin n)} (h : Compat (prune ρ Z) A) :
    Compat ρ (prune A Z) := by
  intro ib hib hρ
  obtain ⟨hA, hZ⟩ := mem_filter.mp hib
  exact h ib hA (mem_filter.mpr ⟨hρ, hZ⟩)

/-- Pruning costs at most `|Z|` in width. -/
theorem width_prune_ge (A : Pattern n) (Z : Finset (Fin n)) :
    A.width ≤ (prune A Z).width + Z.card := by
  classical
  rw [width_eq_card_support, width_eq_card_support]
  have hsub : A.support \ Z ⊆ (prune A Z).support := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hu
    obtain ⟨b, hb⟩ := (Pattern.mem_support_iff A u).mp h1
    exact (Pattern.mem_support_iff _ u).mpr ⟨b, mem_filter.mpr ⟨hb, h2⟩⟩
  have := card_le_card_sdiff_add_card (s := A.support) (t := Z)
  have := card_le_card hsub
  omega

/-! ### A locally satisfiable setting far from the restriction is a member -/

open Classical in
/-- **Membership of a far setting.** If `τ` (width `≤ T`) is block-satisfiable on every set of
at most `c T` centres and the support of `ρ` avoids the zone of radius `2 c T + 3` around `τ`,
then `τ` is a member of the Duplicator at `ρ`. -/
theorem mem_dupFamily_of_far {F : Finset (Pattern n)} (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) {ρ : Pattern n} {R c k : ℕ} (hP : PeelRel F ρ R c)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) {τ : Pattern n} {T : ℕ} (hτT : τ.width ≤ T)
    (hTk : T ≤ k) (hloc : ∀ E : Finset (Fin n), E.card ≤ c * T → BSat F E τ.fixed)
    (hfar : ∀ u ∈ ρ.support, u ∉ zone F (2 * (c * T) + 3) τ.support) :
    (dupFamily F hm hne ρ hP hk hck).mem τ := by
  refine ⟨hτT.trans hTk, fun E hE => ?_⟩
  by_contra hno
  obtain ⟨E', hE'E, hE', hc⟩ := small_coreB hm hP (by omega) subset_union_right hno
  have hE'T : E'.card ≤ c * T :=
    hc.trans (Nat.mul_le_mul_left _ ((litVars_sdiff_card_le τ ρ).trans hτT))
  obtain ⟨i, hi, hgap⟩ := exists_gap F τ.support E' hE'T
  obtain ⟨v₁, hv₁, hv₁E⟩ := hloc E' hE'T
  obtain ⟨-, hs0⟩ := (dupFamily F hm hne ρ hP hk hck).empty_mem
  obtain ⟨v₀, hv₀, hv₀E⟩ := hs0 E' ((card_le_card hE'E).trans hE)
  refine hE' ⟨fun u => if u ∈ zone F (2 * i + 2) τ.support then v₁ u else v₀ u, ?_, ?_⟩
  · intro ib hib
    rcases mem_union.mp hib with h | h
    · have hz : ib.1 ∈ zone F (2 * i + 2) τ.support :=
        zone_mono F τ.support (Nat.zero_le _)
          (show ib.1 ∈ zone F 0 τ.support from mem_support_of_fixed (b := ib.2) h)
      simp only [if_pos hz]
      exact hv₁ ib h
    · have hz : ib.1 ∉ zone F (2 * i + 2) τ.support := fun hz =>
        hfar ib.1 (mem_support_of_fixed (b := ib.2) h)
          (zone_mono F τ.support (by omega) hz)
      simp only [if_neg hz]
      exact hv₀ ib (mem_union_right _ h)
  · intro y hy
    by_cases hyz : y ∈ zone F (2 * i + 1) τ.support
    · refine blk_congr (fun u hu => ?_) (hv₁E y hy)
      have hz : u ∈ zone F (2 * i + 2) τ.support := by
        rw [show 2 * i + 2 = 2 * i + 1 + 1 from rfl, zone_succ]
        exact mem_cenN.mpr ⟨y, hyz, hu⟩
      simp only [if_pos hz]
    · refine blk_congr (fun u hu => ?_) (hv₀E y hy)
      have hz : u ∉ zone F (2 * i + 2) τ.support := fun hz => hyz (hgap y hy (by
        rw [show 2 * i + 3 = 2 * i + 2 + 1 from rfl, zone_succ]
        exact mem_cenN.mpr ⟨u, hz, nbhd_symm hu⟩))
      simp only [if_neg hz]

/-! ### Double hits and criticality outside the erased clauses -/

/-- **`τ` satisfies the clause `Q` twice**: two variables of `Q` get the value `Q` does not
forbid. -/
def DblHit (τ Q : Pattern n) : Prop :=
  ∃ ib ∈ Q.fixed, ∃ jb ∈ Q.fixed, ib.1 ≠ jb.1 ∧ (ib.1, !ib.2) ∈ τ.fixed ∧
    (jb.1, !jb.2) ∈ τ.fixed

theorem nbhd_mono {F F' : Finset (Pattern n)} (h : F' ⊆ F) (x : Fin n) :
    nbhd F' x ⊆ nbhd F x := by
  intro u hu
  rcases mem_nbhd_iff.mp hu with rfl | ⟨R, hR, hy, hu⟩
  · exact mem_nbhd_self F _
  · exact mem_nbhd_iff.mpr (Or.inr ⟨R, h hR, hy, hu⟩)

/-- **The pinned, capped family**: the faces of width `≤ k − t` lying with `τ` inside a member
of `H`, as a consistency family for `F \ Er`. -/
def pinCap {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k) (Er : Finset (Pattern n))
    (τ : Pattern n) (hτ : H.mem τ) (t : ℕ) (hτw : τ.width ≤
        t) : ConsistencyFamily (F \ Er) (k - t) :=
  cap ((weaken H (sdiff_subset (t := Er))).pin τ hτ t hτw) (k - t) le_rfl

/-- The pinned, capped family rejects every clause of `F`, in particular the erased ones. -/
theorem pinCap_not_mem {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k)
    (Er : Finset (Pattern n)) (τ : Pattern n) (hτ : H.mem τ) (t : ℕ) (hτw : τ.width ≤ t)
    {Q : Pattern n} (hQ : Q ∈ F) : ¬ (pinCap H Er τ hτ t hτw).mem Q := by
  rintro ⟨⟨γ, hγ, h1, -⟩, -⟩
  exact H.avoids Q hQ (H.down hγ h1)

theorem adaptedTo_pinCap {F : Finset (Pattern n)} {k : ℕ} {H : ConsistencyFamily F k}
    {ρ : Pattern n} (had : AdaptedTo F ρ H) (Er : Finset (Pattern n)) (τ : Pattern n)
    (hτ : H.mem τ) (t : ℕ) (hτw : τ.width ≤ t) (htk : t ≤ k) :
    AdaptedTo (F \ Er) ρ (pinCap H Er τ hτ t hτw) :=
  adaptedTo_cap (ConsistencyFamily.pin_adapted _ (adaptedTo_weaken had sdiff_subset) τ hτ t hτw htk)
    _ le_rfl

/-- **Two-fold criticality outside the erased clauses.** If `H` respects two-fold criticality
for `F` and `τ` doubly hits every clause of `Er`, the family pinned to `τ` and cut to width
`k − (T + ν)` respects two-fold criticality for `F \ Er`. -/
theorem mCritRespecting_pinCap {F : Finset (Pattern n)} {k ν T : ℕ} (H : ConsistencyFamily F k)
    (hcr : MCritRespecting F H 2) (hν : ∀ x, (nbhd F x).card ≤ ν) (Er : Finset (Pattern n))
    {τ : Pattern n} (hτ : H.mem τ) (hτT : τ.width ≤ T) (hdbl : ∀ Q ∈ Er, DblHit τ Q)
    (hTk : T + ν ≤ k) :
    MCritRespecting (F \ Er)
      (pinCap H Er τ hτ (T + ν) (hτT.trans (Nat.le_add_right _ _))) 2 := by
  classical
  rintro β x b ⟨⟨γ, hγ, hβγ, hτγ⟩, hβw⟩ hxb hN
  set γ0 := subPat γ (β.fixed ∪ τ.fixed) (union_subset hβγ hτγ) with hγ0
  have hγ0m : H.mem γ0 := H.down hγ (subPat_le _ _ _)
  have hγ0w : γ0.width + (nbhd F x).card ≤ k := by
    have h1 : γ0.width ≤ β.fixed.card + τ.fixed.card := card_union_le _ _
    have h2 : β.fixed.card ≤ k - (T + ν) := hβw
    have h3 : τ.fixed.card ≤ T := hτT
    have h4 := hν x
    omega
  obtain ⟨γ', hγ', hle, -, hNγ'⟩ := H.extend_to (nbhd F x) hγ0m hγ0w
  have hβγ' : β.fixed ⊆ γ'.fixed := fun ib hib => hle (mem_union_left _ hib)
  have hτγ' : τ.fixed ⊆ γ'.fixed := fun ib hib => hle (mem_union_right _ hib)
  obtain ⟨S, hSF, hSc, hS⟩ := hcr γ' x b hγ' (hβγ' hxb) hNγ'
  have hSEr : ∀ Q ∈ S, Q ∉ Er := by
    intro Q hQ hQEr
    obtain ⟨hxQ, hfil⟩ := hS Q hQ
    obtain ⟨ib, hib, jb, hjb, hne, hib', hjb'⟩ := hdbl Q hQEr
    by_cases hix : ib.1 = x
    · have hjx : jb.1 ≠ x := fun h => hne (hix.trans h.symm)
      exact not_both_fixed (Q := γ') (x := jb.1) (b := jb.2)
        (hfil (mem_filter.mpr ⟨hjb, hjx⟩)) (hτγ' hjb')
    · exact not_both_fixed (Q := γ') (x := ib.1) (b := ib.2)
        (hfil (mem_filter.mpr ⟨hib, hix⟩)) (hτγ' hib')
  refine ⟨S, fun Q hQ => mem_sdiff.mpr ⟨hSF hQ, hSEr Q hQ⟩, hSc, fun Q hQ => ?_⟩
  obtain ⟨hxQ, hfil⟩ := hS Q hQ
  refine ⟨hxQ, fun ib hib => ?_⟩
  obtain ⟨hibQ, hne⟩ := mem_filter.mp hib
  have hQF' : Q ∈ F \ Er := mem_sdiff.mpr ⟨hSF hQ, hSEr Q hQ⟩
  obtain ⟨c, hc⟩ := (Pattern.mem_support_iff β ib.1).mp
    (hN (support_subset_nbhd hQF' (mem_support_of_fixed hxQ)
      (mem_support_of_fixed (b := ib.2) hibQ)))
  have hcg : (ib.1, c) ∈ γ'.fixed := hβγ' hc
  have hig : (ib.1, ib.2) ∈ γ'.fixed := hfil hib
  by_cases hcb : c = ib.2
  · rw [hcb] at hc
    exact hc
  · exfalso
    have hc' : c = !ib.2 := by
      cases c <;> cases h : ib.2 <;> simp_all
    rw [hc'] at hcg
    exact not_both_fixed hig hcg

/-! ### The union-closed witness outside the erased clauses -/

open Classical in
/-- **The union-closed witness with the clause outside a small set `Er`**: the proof of
`closedWitnessU_of_cand` with the candidates in `Er` removed from the pool; the loss `|Er| ≤ dd`
is paid in line width (`A.width + dd ≤ w`). -/
theorem closedWitnessU_avoid {F : Finset (Pattern n)} (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) (h3 : ∀ Q ∈ F, Q.support.card = 3) {D d R ν : ℕ}
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * D < d) (hν : ∀ x, (nbhd F x).card ≤ ν) (hD0 : 0 < D)
    {ρ : Pattern n} {Rp k : ℕ} (hP : PeelRel F ρ Rp (2 * (d * (3 * D + 3))))
    (hk : 2 * (2 * (d * (3 * D + 3)) * k) ≤ Rp) (hck : 1 ≤ 2 * (d * (3 * D + 3)) * k)
    {Er : Finset (Pattern n)} {dd : ℕ} (hEr : Er.card ≤ dd)
    {A : Pattern n} {σ : LitSubst n} {w : ℕ} (hAw : A.width + dd ≤ w)
    (hρw : ρ.support.card ≤ w + 1)
    (hmem : ∀ E : Finset (Fin n), E.card ≤ 2 * (d * (3 * D + 3)) * k →
      BSat F E (A.fixed ∪ ρ.fixed))
    {Js L θ₁ s : ℕ} (hJs : 0 < Js) (hθ₁ : 1 ≤ θ₁)
    (hL3 : BlockSat3 F s) (hs4 : 4 * (d * (3 * D + 3)) ≤ s)
    (hsR : s ≤ 2 * (d * (3 * D + 3)) * k)
    (hRR : D * (4 * (d * (3 * D + 3) * k)) ≤ R)
    (hcand : ∀ (B₀ : Finset (Fin n)) (s₀ : Finset (Fin n × Bool)), B₀ ⊆ litVars s₀ →
      (∀ E : Finset (Fin n), E.card ≤ 2 * (d * (3 * D + 3)) * k → BSat F E s₀) →
      ν ^ Js * B₀.card ≤ 2 * (d * (3 * D + 3)) * k →
      (nrMovedSet σ).card ≤ Js * (candSet F σ B₀ s₀).card + Js * (D * (ν ^ Js * B₀.card)))
    (hL1 : 16 * Js * D * ν ^ Js ≤ L)
    (hL2 : 64 * Js * D * (ν ^ (2 * s + 2) * (1 + ν * (d * (3 * D + 3)))) ≤ L)
    (hX7 : 7 ≤ ν ^ Js) (hwk : ν ^ Js * (2 * w + 1) ≤ k)
    (hhub : 16 * n * ν ^ Js ≤ L * θ₁ * k)
    (hN1 : (56 * Js * D * (θ₁ * L ^ (8 * D * Js)) *
        (ν ^ (2 * s + 2) * (1 + ν * (d * (3 * D + 3)))) + 8 * Js * D * ν ^ Js) * (2 * w + 1) <
      4 * (nrMovedSet σ).card) :
    ∃ (B E : Finset (Fin n)) (v : Vertex n) (Q : Pattern n),
      ClosedU F (2 * (d * (3 * D + 3)) * k) B E ∧
      (∀ ib ∈ ρ.fixed, v ib.1 = ib.2) ∧ (∀ y ∈ E, Blk F y v) ∧
      (∀ ib ∈ A.fixed, v ib.1 = ib.2) ∧ (Q ∈ F ∧ Q ∉ Er) ∧ Q.Covers (σ.apply v) ∧
      A.support ∪ litVars (σ.pull Q.fixed) ∪ ρ.support ⊆ B := by
  have hL0 : 0 < L := by
    have : 0 < 16 * Js * D * ν ^ Js := by positivity
    omega
  have hc1 : 1 ≤ d * (3 * D + 3) := Nat.mul_pos (by omega) (by omega)
  -- hubs and bands
  obtain ⟨t, ht1, ht2, hband, hhubs⟩ := exists_band σ hθ₁ hL0 (J := 8 * D * Js) (by positivity)
  have ht0 : 1 ≤ t := hθ₁.trans ht1
  set band := univ.filter (fun y => t < (preim σ y).card ∧ (preim σ y).card ≤ L * t) with hbd
  set Hs := univ.filter (fun y => L * t < (preim σ y).card) with hHs
  have hMn : (nrMovedSet σ).card ≤ n := by
    simpa using card_le_univ (nrMovedSet σ)
  have k7 : 7 * (2 * w + 1) ≤ k := (Nat.mul_le_mul_right _ hX7).trans hwk
  have hh8 : 8 * ν ^ Js * Hs.card ≤ k := by
    have h1 : L * θ₁ * Hs.card ≤ 2 * n :=
      calc L * θ₁ * Hs.card ≤ L * t * Hs.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht1)
        _ ≤ 2 * (nrMovedSet σ).card := hhubs
        _ ≤ 2 * n := by omega
    have h2 : L * θ₁ * (8 * ν ^ Js * Hs.card) ≤ L * θ₁ * k :=
      calc L * θ₁ * (8 * ν ^ Js * Hs.card) = 8 * ν ^ Js * (L * θ₁ * Hs.card) := by ring
        _ ≤ 8 * ν ^ Js * (2 * n) := Nat.mul_le_mul_left _ h1
        _ = 16 * n * ν ^ Js := by ring
        _ ≤ L * θ₁ * k := hhub
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hL0 hθ₁)
  have hh56 : 56 * Hs.card ≤ k := by
    have : 8 * 7 * Hs.card ≤ 8 * ν ^ Js * Hs.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX7)
    omega
  -- the hubs are fixed inside the family
  set fam := dupFamily F hm hne ρ hP hk hck with hfam
  have hAmem : fam.mem A := ⟨by omega, hmem⟩
  obtain ⟨β, hβ, hAβ, hβw, hHβ⟩ := fam.extend_to Hs hAmem (by omega)
  obtain ⟨-, hβsat⟩ := hβ
  set s₀ := β.fixed ∪ ρ.fixed with hs₀
  set B₀ := β.support ∪ ρ.support with hB₀
  have hlv : litVars s₀ = B₀ := by
    simp only [hs₀, hB₀, litVars, Pattern.support, image_union]
  have hβc : β.support.card ≤ β.width := card_image_le
  have hB₀d : B₀.card + dd ≤ 2 * w + 1 + Hs.card := by
    have : B₀.card ≤ β.support.card + ρ.support.card := card_union_le _ _
    omega
  have hB₀c : B₀.card ≤ 2 * w + 1 + Hs.card := by omega
  have hXB : ν ^ Js * B₀.card ≤ 2 * (d * (3 * D + 3)) * k := by
    have h1 : ν ^ Js * B₀.card ≤ ν ^ Js * (2 * w + 1) + ν ^ Js * Hs.card := by
      calc ν ^ Js * B₀.card ≤ ν ^ Js * (2 * w + 1 + Hs.card) := Nat.mul_le_mul_left _ hB₀c
        _ = _ := by ring
    have h2 : 2 * 1 * k ≤ 2 * (d * (3 * D + 3)) * k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc1)
    have h3 : 1 * (ν ^ Js * Hs.card) ≤ 8 * (ν ^ Js * Hs.card) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 8 * (ν ^ Js * Hs.card) = 8 * ν ^ Js * Hs.card := by ring
    omega
  have hstar := hcand B₀ s₀ hlv.ge hβsat hXB
  -- the pool
  set pat : Pattern n → Pattern n := fun Q =>
    if h : Contra (σ.pull Q.fixed) then Pattern.empty n else ofLits (σ.pull Q.fixed) h with hpatdef
  have hpat : ∀ Q ∈ excSet F σ, (pat Q).fixed = σ.pull Q.fixed := by
    intro Q hQ
    have hnc : ¬ Contra (σ.pull Q.fixed) := fun h => (mem_excSet.mp hQ).2 (Or.inr (Or.inl h))
    simp only [hpatdef, dif_neg hnc, ofLits_fixed]
  set pool := (candSet F σ B₀ s₀).filter
    (fun Q => (¬ ∃ y ∈ band, y ∈ litVars (σ.pull Q.fixed)) ∧ Q ∉ Er) with hpool
  have hpe : ∀ Q ∈ pool, Q ∈ excSet F σ := fun Q hQ => (mem_candSet.mp (mem_filter.mp hQ).1).1
  have hcdpl0 : (candSet F σ B₀ s₀).card ≤ pool.card +
      (F.filter fun Q => ∃ y ∈ band, y ∈ litVars (σ.pull Q.fixed)).card + Er.card := by
    refine (card_le_card fun Q hQ => ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    by_cases hb : ∃ y ∈ band, y ∈ litVars (σ.pull Q.fixed)
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨(mem_excSet.mp (mem_candSet.mp hQ).1).1, hb⟩))
    · by_cases hE : Q ∈ Er
      · exact mem_union_right _ hE
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hQ, hb, hE⟩))
  have hX1 : 1 ≤ ν ^ Js := le_trans (by norm_num) hX7
  have hdd : dd ≤ D * (ν ^ Js * dd) :=
    calc dd = 1 * (1 * dd) := by ring
      _ ≤ D * (ν ^ Js * dd) := Nat.mul_le_mul hD0 (Nat.mul_le_mul_right _ hX1)
  obtain ⟨cd, hcd1, hcd2⟩ : ∃ cd, (candSet F σ B₀ s₀).card ≤ cd + dd ∧ cd ≤ pool.card +
      (F.filter fun Q => ∃ y ∈ band, y ∈ litVars (σ.pull Q.fixed)).card :=
    ⟨(candSet F σ B₀ s₀).card - dd, by omega, by omega⟩
  have hcdpl := hcd2
  have hstar' : (nrMovedSet σ).card ≤ Js * cd + Js * (D * (ν ^ Js * (B₀.card + dd))) :=
    calc (nrMovedSet σ).card
        ≤ Js * (candSet F σ B₀ s₀).card + Js * (D * (ν ^ Js * B₀.card)) := hstar
      _ ≤ Js * (cd + dd) + Js * (D * (ν ^ Js * B₀.card)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hcd1) _
      _ = Js * cd + Js * dd + Js * (D * (ν ^ Js * B₀.card)) := by ring
      _ ≤ Js * cd + Js * (D * (ν ^ Js * dd)) + Js * (D * (ν ^ Js * B₀.card)) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hdd) _) _
      _ = Js * cd + Js * (D * (ν ^ Js * (B₀.card + dd))) := by ring
  have hbc := card_readers_le hdeg σ band
  have hpl := pool_arith (X := ν ^ Js) (w := w) hD0 hhubs hband hbc hcdpl hstar' hB₀d ht0 ht2
    hL1 hL2 hN1
  -- the count
  have hb4 : 4 * (2 * w + 1 + Hs.card) + 3 ≤ 2 * k := by omega
  have hcm : d * (3 * D + 3) * (2 * w + 1 + Hs.card + 3 * (2 * w + 1 + Hs.card + 1)) ≤
      2 * (d * (3 * D + 3)) * k := by
    calc d * (3 * D + 3) * (2 * w + 1 + Hs.card + 3 * (2 * w + 1 + Hs.card + 1))
        = d * (3 * D + 3) * (4 * (2 * w + 1 + Hs.card) + 3) := by ring
      _ ≤ d * (3 * D + 3) * (2 * k) := Nat.mul_le_mul_left _ hb4
      _ = _ := by ring
  obtain ⟨Q, hQ, B, E, v, hcl, hvs, hvE, hvτ, hsub⟩ := count_forced_values
    (R' := 2 * (d * (3 * D + 3)) * k) (s := s) (θ := D * t)
    (b₀ := 2 * w + 1 + Hs.card) (m := 2 * w + 1 + Hs.card + 1) (pool := pool) (pat := pat)
    h3 hdeg hlit hexp hd hν hsR hlv.le hB₀c
    (fun E hE => hβsat E (hE.trans hcm))
    (by
      refine le_trans (Nat.mul_le_mul_left D (Nat.add_le_add_right hcm _)) (le_trans
          (le_of_eq ?_) hRR)
      ring)
    (fun Q hQ => by
      have h1 : (pat Q).support.card ≤ (pat Q).fixed.card := card_image_le
      rw [hpat Q (hpe Q hQ)] at h1
      have h2 := card_pull_le σ Q.fixed
      have h3' := fixed_card_eq (h3 Q (mem_excSet.mp (hpe Q hQ)).1)
      omega)
    (fun Q hQ ib hib hiB => by
      rw [hpat Q (hpe Q hQ)] at hib
      exact (mem_candSet.mp (mem_filter.mp hQ).1).2 ib hib hiB)
    (fun y hyB => by
      by_cases hyt : t < (preim σ y).card
      · have hyH : ¬ L * t < (preim σ y).card := fun hh =>
          hyB (mem_union_left _ (hHβ (mem_filter.mpr ⟨mem_univ _, hh⟩)))
        have hyband : y ∈ band := mem_filter.mpr ⟨mem_univ _, hyt, not_lt.mp hyH⟩
        have : pool.filter (fun Q => y ∈ (pat Q).support) = ∅ := by
          refine filter_eq_empty_iff.mpr fun Q hQ hy => (mem_filter.mp hQ).2.1 ⟨y, hyband, ?_⟩
          rw [← hpat Q (hpe Q hQ)]
          exact hy
        rw [this]
        simp
      · have hsub : pool.filter (fun Q => y ∈ (pat Q).support) ⊆
            F.filter fun Q => ∃ y' ∈ ({y} : Finset (Fin n)), y' ∈ litVars (σ.pull Q.fixed) := by
          intro Q hQ
          obtain ⟨hQp, hy⟩ := mem_filter.mp hQ
          refine mem_filter.mpr ⟨(mem_excSet.mp (hpe Q hQp)).1, y, mem_singleton_self y, ?_⟩
          rw [← hpat Q (hpe Q hQp)]
          exact hy
        have h1 := (card_le_card hsub).trans (card_readers_le hdeg σ {y})
        rw [sum_singleton] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (not_lt.mp hyt)))
    (fun Q hQ N hN => by
      have hQe := hpe Q hQ
      refine hL3 (pat Q) ?_ (fun Q' hQ' hsub' => (mem_excSet.mp hQe).2
        (Or.inr (Or.inr ⟨Q', hQ', by rw [← hpat Q hQe]; exact hsub'⟩))) N hN
      rw [hpat Q hQe]
      exact (card_pull_le σ Q.fixed).trans (fixed_card_eq (h3 Q (mem_excSet.mp hQe).1)).le)
    (by
      refine lt_of_le_of_lt (le_of_eq ?_) hpl
      ring)
    (by
      have h1 : d * (3 * D + 3) * (2 * w + 1 + Hs.card + 3 * (2 * w + 1 + Hs.card + 1)) <
          (2 * w + 1 + Hs.card + 1) * (4 * (d * (3 * D + 3)) + 1) := by
        generalize d * (3 * D + 3) = c
        generalize 2 * w + 1 + Hs.card = b
        have : (b + 1) * (4 * c + 1) = c * (b + 3 * (b + 1)) + (b + c + 1) := by ring
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega)))
  have hQe := hpe Q hQ
  obtain ⟨hQF, hnok⟩ := mem_excSet.mp hQe
  rw [hpat Q hQe] at hvτ
  refine ⟨B, E, v, Q, hcl, fun ib hib => hvs ib (mem_union_right _ hib), hvE,
    fun ib hib => hvs ib (mem_union_left _ (hAβ hib)), ⟨hQF, (mem_filter.mp hQ).2.2⟩,
    covers_apply_of_pull (fun hK => hnok (Or.inl hK)) hvτ, ?_⟩
  have hpsup : litVars (σ.pull Q.fixed) = (pat Q).support := by
    unfold Pattern.support litVars
    rw [hpat Q hQe]
  rw [hpsup]
  refine union_subset (union_subset ?_ (subset_union_right.trans hsub)) ?_
  · exact (support_mono hAβ).trans (subset_union_left.trans (subset_union_left.trans hsub))
  · exact subset_union_right.trans (subset_union_left.trans hsub)

end Critical

end Cnf

end Redundancy
