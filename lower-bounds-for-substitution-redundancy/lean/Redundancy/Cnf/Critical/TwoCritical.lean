import Redundancy.OtherSystems.BCClosure
import Redundancy.Cnf.LocalDeficit.NearRigidLarge

/-!
# Two critical clauses: the SR⁻ lower bound

In a consistency family that respects two-fold criticality, every witness moving few variables is
rigid at every member, as soon as small sets of clauses read enough variables. With the counting of
Section 4 this gives the SR⁻ lower bound `sr_lowerBound_of_twoCritical` of Theorem 2.
-/

/-! ## Small witnesses are rigid in crit-respecting families

Fix a 3-CNF `F` (clauses as forbidden faces).

* `MSparse F m J`: every nonempty set `C` of at most `J` clauses reads more than
  `(m + 1) |C| / m` variables. For `m = 1`: more than `2 |C|` (no cycle among `J` clauses; the
  cleanup of the layered model gives `J = 4`, `Sparse.sparse_ls`). For `m = 2`: more than
  `1.5 |C|`, which is plain expansion.
* **The flip lemma** (`exists_isolated_crit`). Let `β` assign a nonempty set `D` with every
  variable of `D` `m`-fold critical at `β`, and `m |D| ≤ J`. Then some `x ∈ D` has a critical
  clause that meets `D` only in `x`. Proof: critical clauses of distinct variables are distinct
  (one true literal each), so otherwise `m |D|` clauses read at most `|D| + m |D|` variables.
* **Small witnesses are rigid** (`rigid_of_twoCritical`). Let `A` be a member and `σ` any
  substitution (constants, renamings, sign flips) moving at most `t` variables. Extend `A` over
  the neighbourhoods and sources of the moved variables to `β`, and let `v` be its corner.
  - If `σ(v)` lies in `A`, then `A ∪ σ*A ⊆ β`.
  - Otherwise the set `D` of variables whose value `σ` changes at `v` is nonempty; the flip
    lemma gives a clause `Q` critical for some `x ∈ D` and meeting `D` only in `x`. Then
    `σ(v)` falsifies `Q` and `A ∪ σ*Q ⊆ β`.
* `le_excSet_of_moved`: under `NRHyp`, the local deficit and the map bound (local deficit, map
  bound), a witness
  moving at least `t₀` variables has at least `g` exceptional clauses. So the large case can be
  stated for witnesses with at least `g` exceptional clauses. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### `m`-fold criticality -/

/-- **`x` is `m`-fold critical at `β` against the value `b`**: `m` clauses forbidding `x = b` have
all their other settings in `β`. -/
def MCritAt (F : Finset (Pattern n)) (β : Pattern n) (x : Fin n) (b : Bool) (m : ℕ) : Prop :=
  ∃ S : Finset (Pattern n), S ⊆ F ∧ S.card = m ∧
    ∀ Q ∈ S, (x, b) ∈ Q.fixed ∧ Q.fixed.filter (fun ib => ib.1 ≠ x) ⊆ β.fixed

/-- **An `m`-crit-respecting family**: a member assigning the whole neighbourhood of `x` makes
`x` `m`-fold critical at its value. -/
def MCritRespecting (F : Finset (Pattern n)) {k : ℕ} (H : ConsistencyFamily F k) (m : ℕ) : Prop :=
  ∀ (β : Pattern n) (x : Fin n) (b : Bool), H.mem β → (x, !b) ∈ β.fixed →
    nbhd F x ⊆ β.support → MCritAt F β x b m

/-- **Sparsity at ratio `(m + 1) / m`**: a nonempty set `C` of at most `J` clauses reads more
than `(m + 1) |C| / m` variables. -/
def MSparse (F : Finset (Pattern n)) (m J : ℕ) : Prop :=
  ∀ C ⊆ F, C.Nonempty → C.card ≤ J → (m + 1) * C.card < m * (C.biUnion Pattern.support).card

/-- **The flip lemma.** If every variable of a nonempty `D` is assigned and `m`-fold critical at
`β`, some critical clause of some `x ∈ D` meets `D` only in `x`. -/
theorem exists_isolated_crit {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {m J : ℕ} (hm : 1 ≤ m) (hsp : MSparse F m J) {β : Pattern n} {D : Finset (Fin n)}
    (hD : D.Nonempty) (hDJ : m * D.card ≤ J) (hDβ : D ⊆ β.support)
    (hcrit : ∀ x ∈ D, MCritAt F β x (!vtx β x) m) :
    ∃ x ∈ D, ∃ Q ∈ F, (x, !vtx β x) ∈ Q.fixed ∧
      Q.fixed.filter (fun ib => ib.1 ≠ x) ⊆ β.fixed ∧ ∀ y ∈ Q.support, y ∈ D → y = x := by
  classical
  by_contra hno
  push Not at hno
  choose! S hSF hSc hS using hcrit
  set C := D.biUnion S with hC
  have hdisj : (D : Set (Fin n)).PairwiseDisjoint S := by
    intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro Q hQx hQy
    have h1 := (hS x hx Q hQx).1
    have h2 := (hS y hy Q hQy).2 (mem_filter.mpr ⟨h1, hxy⟩)
    have h3' := mem_fixed_vtx (hDβ hx)
    exact β.consistent x (by cases hv : vtx β x <;> simp_all)
  have hCc : C.card = m * D.card := by
    rw [hC, card_biUnion hdisj, sum_congr rfl hSc, sum_const, smul_eq_mul, mul_comm]
  have hCF : C ⊆ F := fun Q hQ => by
    obtain ⟨x, hx, hQx⟩ := mem_biUnion.mp hQ
    exact hSF x hx hQx
  have hCne : C.Nonempty := by
    rw [← card_pos, hCc]
    exact Nat.mul_pos hm hD.card_pos
  have hout : ∀ Q ∈ C, (Q.support \ D).card ≤ 1 := by
    intro Q hQ
    obtain ⟨x, hx, hQx⟩ := mem_biUnion.mp hQ
    have hQF := hSF x hx hQx
    have hxQ : x ∈ Q.support := mem_support_of_fixed (hS x hx Q hQx).1
    obtain ⟨y, hyQ, hyD, hyx⟩ := hno x hx Q hQF (hS x hx Q hQx).1 (hS x hx Q hQx).2
    have hsub : Q.support \ D ⊆ (Q.support.erase x).erase y := by
      intro u hu
      obtain ⟨huQ, huD⟩ := mem_sdiff.mp hu
      refine mem_erase.mpr ⟨fun h => huD (h ▸ hyD), mem_erase.mpr ⟨fun h => huD (h ▸ hx), huQ⟩⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyQ⟩), card_erase_of_mem hxQ, h3 Q hQF] at h1
    exact h1
  have hV : (C.biUnion Pattern.support).card ≤ D.card + C.card := by
    have hsub : C.biUnion Pattern.support ⊆ D ∪ C.biUnion fun Q => Q.support \ D := by
      intro u hu
      obtain ⟨Q, hQ, huQ⟩ := mem_biUnion.mp hu
      by_cases huD : u ∈ D
      · exact mem_union_left _ huD
      · exact mem_union_right _ (mem_biUnion.mpr ⟨Q, hQ, mem_sdiff.mpr ⟨huQ, huD⟩⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans ?_
    calc ∑ Q ∈ C, (Q.support \ D).card ≤ ∑ _Q ∈ C, 1 := sum_le_sum hout
      _ = C.card := by simp
  have h := hsp C hCF hCne (hCc ▸ hDJ)
  have h2 : m * (C.biUnion Pattern.support).card ≤ m * (D.card + C.card) :=
    Nat.mul_le_mul_left _ hV
  rw [Nat.mul_add, ← hCc] at h2
  have : (m + 1) * C.card = C.card + m * C.card := by ring
  omega

/-! ### Small witnesses are rigid -/

theorem apply_of_not_moved {σ : LitSubst n} {x : Fin n} (h : x ∉ nrMovedSet σ) (v : Vertex n) :
    σ.apply v x = v x := by
  have hx : σ x = .inr (x, false) := by
    by_contra hne
    exact h (mem_nrMovedSet.mpr hne)
  simp [LitSubst.apply, LitSubst.eval, hx]

theorem srcVar_of_not_moved {σ : LitSubst n} {x : Fin n} (h : x ∉ nrMovedSet σ) :
    srcVar (σ x) = {x} := by
  have hx : σ x = .inr (x, false) := by
    by_contra hne
    exact h (mem_nrMovedSet.mpr hne)
  simp [srcVar, hx]

theorem card_srcVar_le_one (z : Bool ⊕ (Fin n × Bool)) : (srcVar z).card ≤ 1 := by
  cases z <;> simp [srcVar]

/-- **Every witness moving at most `t` variables is rigid at every member of an
`m`-crit-respecting family**, under `MSparse F m (m t)` and room `|A| + t (ν + 1) ≤ k`. -/
theorem rigid_of_twoCritical {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {m J ν k t : ℕ} (hm : 1 ≤ m) (hsp : MSparse F m J) (hν : ∀ x, (nbhd F x).card ≤ ν)
    (H : ConsistencyFamily F k) (hcr : MCritRespecting F H m) {A : Pattern n} (hA : H.mem A)
    {σ : LitSubst n} (hσ : (nrMovedSet σ).card ≤ t) (hJ : m * t ≤ J)
    (hroom : A.width + t * (ν + 1) ≤ k) : RigidAt F H A σ := by
  classical
  set M := nrMovedSet σ with hM
  set Y := M.biUnion fun x => nbhd F x ∪ srcVar (σ x) with hY
  have hYc : Y.card ≤ t * (ν + 1) := by
    refine card_biUnion_le.trans ?_
    calc ∑ x ∈ M, (nbhd F x ∪ srcVar (σ x)).card ≤ ∑ _x ∈ M, (ν + 1) :=
          sum_le_sum fun x _ => (card_union_le _ _).trans
            (Nat.add_le_add (hν x) (card_srcVar_le_one _))
      _ = M.card * (ν + 1) := by simp
      _ ≤ t * (ν + 1) := Nat.mul_le_mul_right _ hσ
  obtain ⟨β, hβ, hle, -, hYβ⟩ := H.extend_to Y hA (by omega)
  have hnb : ∀ x ∈ M, nbhd F x ⊆ β.support := fun x hx u hu =>
    hYβ (mem_biUnion.mpr ⟨x, hx, mem_union_left _ hu⟩)
  have hsrcM : ∀ x ∈ M, srcVar (σ x) ⊆ β.support := fun x hx u hu =>
    hYβ (mem_biUnion.mpr ⟨x, hx, mem_union_right _ hu⟩)
  have hvβ : ∀ ib ∈ β.fixed, vtx β ib.1 = ib.2 := fun ib hib => covers_vtx β ib hib
  by_cases hcov : A.Covers (σ.apply (vtx β))
  · obtain ⟨hK, hpull⟩ := pull_subset β σ A hcov fun ib hib => by
      by_cases hx : ib.1 ∈ M
      · exact hsrcM _ hx
      · rw [srcVar_of_not_moved hx]
        exact singleton_subset_iff.mpr (mem_support_of_fixed (hle hib))
    exact ⟨A, mem_insert_self _ _, hK, β, hβ, union_subset hle hpull⟩
  · have hex : ∃ ib ∈ A.fixed, σ.apply (vtx β) ib.1 ≠ ib.2 := by
      by_contra hno
      push Not at hno
      exact hcov fun ib hib => hno ib hib
    obtain ⟨ib₀, hib₀, hne₀⟩ := hex
    set D := M.filter fun x => σ.apply (vtx β) x ≠ vtx β x with hD
    have hDne : D.Nonempty := by
      refine ⟨ib₀.1, mem_filter.mpr ⟨?_, ?_⟩⟩
      · by_contra hx
        exact hne₀ ((apply_of_not_moved hx _).trans (hvβ _ (hle hib₀)))
      · rw [hvβ _ (hle hib₀)]
        exact hne₀
    have hDM : D ⊆ M := filter_subset _ _
    have hDβ : D ⊆ β.support := fun x hx => hnb x (hDM hx) (mem_nbhd_self F x)
    have hcrit : ∀ x ∈ D, MCritAt F β x (!vtx β x) m := fun x hx =>
      hcr β x (!vtx β x) hβ (by rw [Bool.not_not]; exact mem_fixed_vtx (hDβ hx))
        (hnb x (hDM hx))
    obtain ⟨x, hxD, Q, hQ, hxQ, hfil, hiso⟩ := exists_isolated_crit h3 hm hsp hDne
      ((Nat.mul_le_mul_left m ((card_le_card hDM).trans hσ)).trans hJ) hDβ hcrit
    have hflip : σ.apply (vtx β) x = !vtx β x := by
      have := (mem_filter.mp hxD).2
      cases h1 : σ.apply (vtx β) x <;> cases h2 : vtx β x <;> simp_all
    have hQcov : Q.Covers (σ.apply (vtx β)) := by
      intro ib hib
      by_cases hix : ib.1 = x
      · obtain ⟨i, e⟩ := ib
        simp only at hix
        subst hix
        show σ.apply (vtx β) i = e
        rw [hflip]
        by_contra hne
        exact Q.consistent i (by cases e <;> cases h2 : vtx β i <;> simp_all)
      · have hb := hvβ ib (hfil (mem_filter.mpr ⟨hib, hix⟩))
        have hnD : ib.1 ∉ D := fun h => hix (hiso _ (mem_support_of_fixed hib) h)
        show σ.apply (vtx β) ib.1 = ib.2
        by_cases hiM : ib.1 ∈ M
        · have : ¬ σ.apply (vtx β) ib.1 ≠ vtx β ib.1 := fun h => hnD (mem_filter.mpr ⟨hiM, h⟩)
          rw [not_not] at this
          rw [this, hb]
        · rw [apply_of_not_moved hiM, hb]
    obtain ⟨hK, hpull⟩ := pull_subset β σ Q hQcov fun ib hib => by
      by_cases hiM : ib.1 ∈ M
      · exact hsrcM _ hiM
      · rw [srcVar_of_not_moved hiM]
        exact singleton_subset_iff.mpr (hnb x (hDM hxD)
          (support_subset_nbhd hQ (mem_support_of_fixed hxQ) (mem_support_of_fixed hib)))
    exact ⟨Q, mem_insert_of_mem hQ, hK, β, hβ, union_subset hle hpull⟩

/-! ### The merged lower bound -/

open Classical in
/-- **The merged SR⁻ lower bound.** Adapted `m`-crit-respecting families at spread restrictions
absorb
every witness moving at most `t` variables; averaged rigidity is only needed for the witnesses
moving more than `t` variables. -/
theorem sr_lowerBound_of_twoCritical {F : Finset (Pattern n)} {q k w b N m J ν t : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {ρ : Fin N → Pattern n} {fam : Fin N → ConsistencyFamily F k}
    (hN : 0 < N) (had : ∀ i, AdaptedTo F (ρ i) (fam i))
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k) (hm : 1 ≤ m) (hsp : MSparse F m J)
    (hν : ∀ x, (nbhd F x).card ≤ ν) (hcr : ∀ i, MCritRespecting F (fam i) m)
    (hJ : m * t ≤ J) (hroom : w + t * (ν + 1) ≤ k)
    {S : Pattern n → LitSubst n → Prop}
    (hlarge : AvgRigidAt F fam w b fun A σ => S A σ ∧ t < (nrMovedSet σ).card)
    {L : List (Pattern n)} (hL : LineCheckedBy S F L)
    (href : RedundancyRefutes F L) : 2 ^ b ≤ 2 * L.length := by
  refine size_lowerBound_of_averageRigid hq hFw hN had hspread hk2 ?_ hL href
  intro A σ hS hAw
  by_cases ht : (nrMovedSet σ).card ≤ t
  · rw [filter_false_of_mem fun i _ hi => hi.2
      (rigid_of_twoCritical h3 hm hsp hν (fam i) (hcr i) hi.1 ht hJ (by omega))]
    simp
  · exact hlarge A σ ⟨hS, not_le.mp ht⟩ hAw

/-- **Many moved variables give many exceptional clauses** (the arithmetic of
`Sparse.cnfAvgRigid_of_nearRigid_large_pv`, without the family). -/
theorem le_excSet_of_moved {F : Finset (Pattern n)} {R Δ h : ℕ} {δ : Fin n → ℕ}
    (H : NRHyp F R Δ h δ) (hδ : ∀ x, δ x ≤ 1) {γn γd μn μd T : ℕ} (hγd : 0 < γd) (hμd : 0 < μd)
    (hD : LocalDeficit F γn γd T) (hM : MapBound F μn μd T) (hT : T ≤ R / Δ + 1) {t₀ g : ℕ}
    (hg1 : g ≤ (h - 4) * t₀)
    (hg2 : 8 * γd * μd * g ≤ (8 * γn * μd - γd * μn) * (R / Δ + 1)) {σ : LitSubst n}
    (hS : t₀ ≤ (nrMovedSet σ).card) : g ≤ (excSet F σ).card := by
  by_cases hL : Δ * (nrMovedSet σ).card ≤ R
  · have h1 := card_excSet_ge H σ hL
    have h2 : ∑ x ∈ nrMovedSet σ, δ x ≤ (nrMovedSet σ).card := by
      calc ∑ x ∈ nrMovedSet σ, δ x ≤ ∑ _x ∈ nrMovedSet σ, 1 := sum_le_sum fun x _ => hδ x
        _ = (nrMovedSet σ).card := by simp
    have h3 : (h - 4) * t₀ ≤ (h - 4) * (nrMovedSet σ).card := Nat.mul_le_mul_left _ hS
    rcases Nat.lt_or_ge h 4 with hh | hh
    · have : h - 4 = 0 := by omega
      rw [this, zero_mul] at hg1
      omega
    have h4 : (h - 4) * (nrMovedSet σ).card + (nrMovedSet σ).card ≤
        (h - 3) * (nrMovedSet σ).card := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · push Not at hL
    have hΔ : 0 < Δ := by
      rcases Nat.eq_zero_or_pos Δ with h0 | h0
      · rw [h0] at hL; omega
      · exact h0
    have hRM : R / Δ + 1 ≤ (nrMovedSet σ).card := by
      have := (Nat.div_lt_iff_lt_mul hΔ).mpr (by rw [mul_comm]; exact hL)
      omega
    have h1 := exc_large_of_mapBound H.supp3 hD hM σ (hT.trans hRM)
    have h2 := Nat.mul_le_mul_left (8 * γn * μd - γd * μn) hRM
    have hpos : 0 < 8 * γd * μd := by positivity
    have h3 : 8 * γd * μd * g ≤ 8 * γd * μd * (excSet F σ).card := hg2.trans (h2.trans h1)
    exact Nat.le_of_mul_le_mul_left h3 hpos

/-! ### The exact obstruction: absorbed lines -/

end Cnf

end Redundancy
