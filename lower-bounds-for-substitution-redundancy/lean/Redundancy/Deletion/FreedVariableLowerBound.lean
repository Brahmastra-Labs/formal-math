import Redundancy.Deletion.FreedVariable
import Redundancy.Deletion.BoundedErasure
import Redundancy.Models.Regular.Uniform
import Redundancy.Deletion.KeepInputSystems

/-!
# Released variables and far-apart deleted clauses

The flip lemma with deleted clusters: when the deleted clauses lie in clusters that are pairwise far
apart, the families survive. Used for Theorem 4.
-/

/-! ## Releasing variables, and erasing far-apart clauses

`F` is a 3-CNF with the structure . The system
is `DelBud Sc ok F G L D`: sieve lines and substitution-redundant lines checked against
the current family, derived lines erased freely, clauses of `F` erased at any time and recorded
in `D`. The erased clauses of `F` must lie in *clusters* that are pairwise far apart
(`ClustersFar F X Es`): a cluster is the **star of a released variable** `x ∈ X` (all clauses
containing `x`; after their erasure `x` occurs in no clause of the formula and may be given new
meanings by redundant lines, any number of times) or a **single clause** of `Es`. Far apart:
two released variables at distance at least five in the graph in which two variables are
adjacent when a clause contains both; no variable adjacent to (or in) two clauses of `Es`; no
variable adjacent to a clause of `Es` and to a neighbour of a released variable. For one
released variable and `Es = ∅` there is no condition.

* `exists_isolated_crit_clusters`, `exists_isolated_crit_release`: **the flip lemma with erased
  clusters.** If every variable of a nonempty set `D` disjoint from `X` is two-fold critical at
  `β`, some critical clause of some `y ∈ D` **is not erased** and meets `D` only in `y`. Proof:
  a variable has at most one erased critical clause; if no critical clause outside `Er` is
  isolated, each cluster containing a critical clause has a variable `y ∈ D` in its ball and
  `y` a neighbour `y' ∈ D`, and these `2 t'` variables are distinct because the clusters are
  far apart; so the `2|D|` critical clauses read at most `3|D| + t' ≤ 7|D|/2` variables,
  against `(2 − 1/d)` expansion.
* `rigidAt_release`: so in a two-fold crit-respecting family for `F`, a witness that **fixes
  `X`** and moves few variables is rigid *for `F` minus the erased clusters*. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### The flip lemma with erased clusters -/

/-- No variable is adjacent to (or equal to) both a variable of `U` and a variable of `U'`. -/
def FarSets (F : Finset (Pattern n)) (U U' : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U', ∀ z ∈ nbhd F u, z ∉ nbhd F u'

theorem FarSets.symm {F : Finset (Pattern n)} {U U' : Finset (Fin n)} (h : FarSets F U U') :
    FarSets F U' U := fun u' hu' u hu z hz hz' => h u hu u' hu' z hz' hz

/-- **The erased clusters are pairwise far apart.** The clusters are the stars of the released
variables `X` (all clauses through `x`) and the single clauses of `Es`: two released variables
have no neighbours with a common neighbour (distance at least five); two clauses of `Es` have
no variables with a common neighbour (in particular they are disjoint); and no variable of a
clause of `Es` has a common neighbour with a neighbour of a released variable. -/
structure ClustersFar (F : Finset (Pattern n)) (X : Finset (Fin n)) (Es : Finset (Pattern n)) :
    Prop where
  xx : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → FarSets F (nbhd F x) (nbhd F x')
  ee : ∀ E ∈ Es, ∀ E' ∈ Es, E ≠ E' → FarSets F E.support E'.support
  xe : ∀ x ∈ X, ∀ E ∈ Es, FarSets F (nbhd F x) E.support

/-- **The flip lemma with erased clusters, abstractly.** Every erased clause has a cluster
`cl Q` with a ball `B (cl Q)` containing its variables; balls of distinct clusters are far
apart; two clauses of a cluster share no variable of `D`; and each cluster has at most one
anchor variable outside `D` such that every clause of the cluster meeting `D` has at most one
further variable outside `D`. If every variable of the nonempty set `D` is two-fold critical at
`β`, some critical clause of some `y ∈ D` is **not erased** and meets `D` only in `y`. -/
theorem exists_isolated_crit_clusters {ι : Type*} {F : Finset (Pattern n)}
    (h3 : ∀ Q ∈ F, Q.support.card = 3) {d J : ℕ} (hd : 5 ≤ d)
    (hexp : ∀ C ⊆ F, C.card ≤ J → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    {β : Pattern n} {D : Finset (Fin n)} (hD : D.Nonempty) (hDJ : 2 * D.card ≤ J)
    (hDβ : D ⊆ β.support) {Er : Finset (Pattern n)} (cl : Pattern n → ι)
    (B : ι → Finset (Fin n)) (hB : ∀ Q ∈ Er, Q.support ⊆ B (cl Q))
    (hfar : ∀ Q ∈ Er, ∀ Q' ∈ Er, cl Q ≠ cl Q' → FarSets F (B (cl Q)) (B (cl Q')))
    (hone : ∀ Q ∈ Er, ∀ Q' ∈ Er, cl Q = cl Q' → Q ≠ Q' → ∀ y ∈ D, y ∈ Q.support →
      y ∉ Q'.support)
    (hanch : ∀ i : ι, ∃ a : Finset (Fin n), a.card ≤ 1 ∧ ∀ Q ∈ Er, cl Q = i → ∀ y ∈ D,
      y ∈ Q.support → (Q.support \ (a ∪ D)).card ≤ 1)
    (hcrit : ∀ x ∈ D, MCritAt F β x (!vtx β x) 2) :
    ∃ x ∈ D, ∃ Q ∈ F, Q ∉ Er ∧ (x, !vtx β x) ∈ Q.fixed ∧
      Q.fixed.filter (fun ib => ib.1 ≠ x) ⊆ β.fixed ∧ ∀ y ∈ Q.support, y ∈ D → y = x := by
  classical
  by_contra hno
  push Not at hno
  have : Nonempty (Fin n) := ⟨hD.choose⟩
  choose! S hSF hSc hS using hcrit
  choose af hafc haf using hanch
  set C := D.biUnion S with hC
  have hdisj : (D : Set (Fin n)).PairwiseDisjoint S := by
    intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro Q hQx hQy
    have h1 := (hS x hx Q hQx).1
    have h2 := (hS y hy Q hQy).2 (mem_filter.mpr ⟨h1, hxy⟩)
    have h3' := mem_fixed_vtx (hDβ hx)
    exact β.consistent x (by cases hv : vtx β x <;> simp_all)
  have hCc : C.card = 2 * D.card := by
    rw [hC, card_biUnion hdisj, sum_congr rfl hSc, sum_const, smul_eq_mul, mul_comm]
  have hCF : C ⊆ F := fun Q hQ => by
    obtain ⟨x, hx, hQx⟩ := mem_biUnion.mp hQ
    exact hSF x hx hQx
  set I' := (C.filter fun Q => Q ∈ Er).image cl with hI'
  set A' := I'.biUnion af with hA'
  have hA'c : A'.card ≤ I'.card := by
    refine card_biUnion_le.trans ?_
    calc ∑ i ∈ I', (af i).card ≤ ∑ _i ∈ I', 1 := sum_le_sum fun i _ => hafc i
      _ = I'.card := by simp
  have hout : ∀ Q ∈ C, (Q.support \ (A' ∪ D)).card ≤ 1 := by
    intro Q hQ
    obtain ⟨x, hx, hQx⟩ := mem_biUnion.mp hQ
    have hQF := hSF x hx hQx
    have hxQ : x ∈ Q.support := mem_support_of_fixed (hS x hx Q hQx).1
    by_cases hQE : Q ∈ Er
    · refine (card_le_card fun u hu => ?_).trans (haf (cl Q) Q hQE rfl x hx hxQ)
      obtain ⟨huQ, huD⟩ := mem_sdiff.mp hu
      refine mem_sdiff.mpr ⟨huQ, fun h => huD ?_⟩
      rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_biUnion.mpr
          ⟨cl Q, mem_image.mpr ⟨Q, mem_filter.mpr ⟨hQ, hQE⟩, rfl⟩, h⟩)
      · exact mem_union_right _ h
    · obtain ⟨y, hyQ, hyD, hyx⟩ := hno x hx Q hQF hQE (hS x hx Q hQx).1 (hS x hx Q hQx).2
      have hsub : Q.support \ (A' ∪ D) ⊆ (Q.support.erase x).erase y := by
        intro u hu
        obtain ⟨huQ, huD⟩ := mem_sdiff.mp hu
        exact mem_erase.mpr ⟨fun h => huD (h ▸ mem_union_right _ hyD),
          mem_erase.mpr ⟨fun h => huD (h ▸ mem_union_right _ hx), huQ⟩⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyQ⟩), card_erase_of_mem hxQ, h3 Q hQF] at h1
      exact h1
  have hV : (C.biUnion Pattern.support).card ≤ A'.card + D.card + C.card := by
    have hsub : C.biUnion Pattern.support ⊆
        (A' ∪ D) ∪ C.biUnion fun Q => Q.support \ (A' ∪ D) := by
      intro u hu
      obtain ⟨Q, hQ, huQ⟩ := mem_biUnion.mp hu
      by_cases huD : u ∈ A' ∪ D
      · exact mem_union_left _ huD
      · exact mem_union_right _ (mem_biUnion.mpr ⟨Q, hQ, mem_sdiff.mpr ⟨huQ, huD⟩⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (card_union_le _ _) ?_))
    refine card_biUnion_le.trans ?_
    calc ∑ Q ∈ C, (Q.support \ (A' ∪ D)).card ≤ ∑ _Q ∈ C, 1 := sum_le_sum hout
      _ = C.card := by simp
  -- every cluster with an erased critical clause has a variable of `D` in its ball, and that
  -- variable a neighbour in `D`
  have hpick : ∀ i ∈ I', ∃ y y' : Fin n, y ∈ D ∧ y' ∈ D ∧ y' ≠ y ∧ y ∈ B i ∧
      y' ∈ nbhd F y ∧ ∃ Q ∈ Er, cl Q = i := by
    intro i hi
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hi
    obtain ⟨hQC, hQE⟩ := mem_filter.mp hQ
    obtain ⟨y, hy, hQy⟩ := mem_biUnion.mp hQC
    have hQF := hSF y hy hQy
    have hyQ : y ∈ Q.support := mem_support_of_fixed (hS y hy Q hQy).1
    have hne : ((S y).erase Q).Nonempty := by
      rw [← card_pos, card_erase_of_mem hQy, hSc y hy]
      norm_num
    obtain ⟨Q', hQ'⟩ := hne
    obtain ⟨hQQ, hQ'y⟩ := mem_erase.mp hQ'
    have hQ'F := hSF y hy hQ'y
    have hyQ' : y ∈ Q'.support := mem_support_of_fixed (hS y hy Q' hQ'y).1
    have hQ'E : Q' ∉ Er := by
      intro hQ'E
      by_cases hxx : cl Q' = cl Q
      · exact hone Q' hQ'E Q hQE hxx hQQ y hy hyQ' hyQ
      · exact hfar Q' hQ'E Q hQE hxx y (hB Q' hQ'E hyQ') y (hB Q hQE hyQ) y
          (mem_nbhd_self F y) (mem_nbhd_self F y)
    obtain ⟨y', hy'Q, hy'D, hy'y⟩ := hno y hy Q' hQ'F hQ'E (hS y hy Q' hQ'y).1
      (hS y hy Q' hQ'y).2
    exact ⟨y, y', hy, hy'D, hy'y, hB Q hQE hyQ, support_subset_nbhd hQ'F hyQ' hy'Q, Q, hQE,
      rfl⟩
  choose! yf y'f hyD hy'D hyy hyB hy'y hrep using hpick
  have hfar' : ∀ a ∈ I', ∀ b ∈ I', a ≠ b → FarSets F (B a) (B b) := by
    intro a ha b hb hab
    obtain ⟨Q, hQ, rfl⟩ := hrep a ha
    obtain ⟨Q', hQ', rfl⟩ := hrep b hb
    exact hfar Q hQ Q' hQ' hab
  have hX2 : 2 * I'.card ≤ D.card := by
    have hinj1 : Set.InjOn yf (I' : Set ι) := by
      intro a ha b hb hab
      by_contra hne
      exact hfar' a ha b hb hne (yf a) (hyB a ha) (yf b) (hyB b hb) (yf a)
        (mem_nbhd_self F _) (hab ▸ mem_nbhd_self F _)
    have hinj2 : Set.InjOn y'f (I' : Set ι) := by
      intro a ha b hb hab
      by_contra hne
      exact hfar' a ha b hb hne (yf a) (hyB a ha) (yf b) (hyB b hb) (y'f a)
        (hy'y a ha) (hab ▸ hy'y b hb)
    have hdj : Disjoint (I'.image yf) (I'.image y'f) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
      obtain ⟨b, hb, hab⟩ := mem_image.mp hz2
      by_cases hne : a = b
      · subst hne
        exact hyy a ha hab
      · exact hfar' a ha b hb hne (yf a) (hyB a ha) (yf b) (hyB b hb) (yf a)
          (mem_nbhd_self F _) (hab ▸ hy'y b hb)
    have hsub : I'.image yf ∪ I'.image y'f ⊆ D := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        exact hyD a ha
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        exact hy'D a ha
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdj, card_image_of_injOn hinj1, card_image_of_injOn hinj2] at h1
    omega
  have h := hexp C hCF (hCc ▸ hDJ)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  have e1 : 2 * (5 + e) - 1 = 9 + 2 * e := by omega
  rw [e1, hCc] at h
  have h2 : (5 + e) * (C.biUnion Pattern.support).card ≤
      (5 + e) * (A'.card + D.card + C.card) := Nat.mul_le_mul_left _ hV
  rw [hCc] at h2
  have h4 : e * (2 * I'.card) ≤ e * D.card := Nat.mul_le_mul_left e hX2
  have h6 : e * A'.card ≤ e * I'.card := Nat.mul_le_mul_left e hA'c
  have h5 := hD.card_pos
  nlinarith [h, h2, h4, h6]

open Classical in
/-- The cluster of a clause: the star of a released variable it contains, or itself. -/
noncomputable def clOf (X : Finset (Fin n)) (Q : Pattern n) : Fin n ⊕ Pattern n :=
  if h : ∃ x ∈ X, x ∈ Q.support then Sum.inl h.choose else Sum.inr Q

theorem clOf_cases (X : Finset (Fin n)) (Q : Pattern n) :
    (∃ x, clOf X Q = Sum.inl x ∧ x ∈ X ∧ x ∈ Q.support) ∨
      (clOf X Q = Sum.inr Q ∧ ¬ ∃ x ∈ X, x ∈ Q.support) := by
  unfold clOf
  split_ifs with h
  · exact Or.inl ⟨h.choose, rfl, h.choose_spec.1, h.choose_spec.2⟩
  · exact Or.inr ⟨rfl, h⟩

/-- The ball of a cluster. -/
noncomputable def clBall (F : Finset (Pattern n)) : Fin n ⊕ Pattern n → Finset (Fin n)
  | .inl x => nbhd F x
  | .inr E => E.support

/-- **The flip lemma with released variables and far-apart erased clauses.** `Er` consists of
clauses of `F` that contain a variable of `X` or belong to `Es`, the clusters are pairwise far
apart, and `D` is disjoint from `X`. -/
theorem exists_isolated_crit_release {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    {d J : ℕ} (hd : 5 ≤ d)
    (hexp : ∀ C ⊆ F, C.card ≤ J → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    {β : Pattern n} {D : Finset (Fin n)} (hD : D.Nonempty) (hDJ : 2 * D.card ≤ J)
    (hDβ : D ⊆ β.support) {X : Finset (Fin n)} {Es : Finset (Pattern n)}
    (hXD : ∀ x ∈ X, x ∉ D) (hfar : ClustersFar F X Es)
    {Er : Finset (Pattern n)} (hEr : ∀ Q ∈ Er, Q ∈ F ∧ ((∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es))
    (hcrit : ∀ x ∈ D, MCritAt F β x (!vtx β x) 2) :
    ∃ x ∈ D, ∃ Q ∈ F, Q ∉ Er ∧ (x, !vtx β x) ∈ Q.fixed ∧
      Q.fixed.filter (fun ib => ib.1 ≠ x) ⊆ β.fixed ∧ ∀ y ∈ Q.support, y ∈ D → y = x := by
  classical
  have hEs : ∀ Q ∈ Er, clOf X Q = Sum.inr Q → Q ∈ Es := by
    intro Q hQ hc
    rcases (hEr Q hQ).2 with h | h
    · rcases clOf_cases X Q with ⟨x, hx, -, -⟩ | ⟨-, hn⟩
      · rw [hx] at hc
        exact absurd hc (by simp)
      · exact absurd h hn
    · exact h
  refine exists_isolated_crit_clusters h3 hd hexp hD hDJ hDβ (clOf X) (clBall F) ?_ ?_ ?_ ?_
    hcrit
  · intro Q hQ
    rcases clOf_cases X Q with ⟨x, hx, -, hxQ⟩ | ⟨hx, -⟩
    · rw [hx]
      exact support_subset_nbhd (hEr Q hQ).1 hxQ
    · rw [hx]
      exact subset_rfl
  · intro Q hQ Q' hQ' hne
    rcases clOf_cases X Q with ⟨x, hx, hxX, -⟩ | ⟨hx, -⟩ <;>
      rcases clOf_cases X Q' with ⟨x', hx', hxX', -⟩ | ⟨hx', -⟩
    · rw [hx, hx'] at hne ⊢
      exact hfar.xx x hxX x' hxX' fun h => hne (by rw [h])
    · rw [hx, hx']
      exact hfar.xe x hxX Q' (hEs Q' hQ' hx')
    · rw [hx, hx']
      exact (hfar.xe x' hxX' Q (hEs Q hQ hx)).symm
    · rw [hx, hx'] at hne ⊢
      exact hfar.ee Q (hEs Q hQ hx) Q' (hEs Q' hQ' hx') fun h => hne (by rw [h])
  · intro Q hQ Q' hQ' heq hne y hy hyQ hyQ'
    rcases clOf_cases X Q with ⟨x, hx, hxX, hxQ⟩ | ⟨hx, -⟩
    · rcases clOf_cases X Q' with ⟨x', hx', -, hxQ'⟩ | ⟨hx', -⟩
      · have hxx : x = x' := Sum.inl.inj (hx.symm.trans (heq.trans hx'))
        subst hxx
        have hxy : x ≠ y := fun h => hXD x hxX (h ▸ hy)
        have h2 : 1 < (Q.support ∩ Q'.support).card := one_lt_card.mpr
          ⟨x, mem_inter.mpr ⟨hxQ, hxQ'⟩, y, mem_inter.mpr ⟨hyQ, hyQ'⟩, hxy⟩
        have := hpair Q (hEr Q hQ).1 Q' (hEr Q' hQ').1 hne
        omega
      · rw [hx, hx'] at heq
        exact absurd heq (by simp)
    · rcases clOf_cases X Q' with ⟨x', hx', -, -⟩ | ⟨hx', -⟩
      · rw [hx, hx'] at heq
        exact absurd heq (by simp)
      · rw [hx, hx'] at heq
        exact hne (Sum.inr.inj heq)
  · rintro (x | E)
    · by_cases hxX : x ∈ X
      · refine ⟨{x}, by simp, fun Q hQ hc y hy hyQ => ?_⟩
        have hxQ : x ∈ Q.support := by
          rcases clOf_cases X Q with ⟨x', hx', -, hxQ⟩ | ⟨hx', -⟩
          · rw [hx'] at hc
            exact Sum.inl.inj hc ▸ hxQ
          · rw [hx'] at hc
            exact absurd hc (by simp)
        have hxy : x ≠ y := fun h => hXD x hxX (h ▸ hy)
        have hsub : Q.support \ ({x} ∪ D) ⊆ (Q.support.erase y).erase x := by
          intro u hu
          obtain ⟨huQ, huD⟩ := mem_sdiff.mp hu
          exact mem_erase.mpr ⟨fun h => huD (h ▸ mem_union_left _ (mem_singleton_self _)),
            mem_erase.mpr ⟨fun h => huD (h ▸ mem_union_right _ hy), huQ⟩⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy, hxQ⟩), card_erase_of_mem hyQ,
          h3 Q (hEr Q hQ).1] at h1
        exact h1
      · refine ⟨∅, by simp, fun Q hQ hc => ?_⟩
        rcases clOf_cases X Q with ⟨x', hx', hx'X, -⟩ | ⟨hx', -⟩
        · rw [hx'] at hc
          exact absurd (Sum.inl.inj hc ▸ hx'X) hxX
        · rw [hx'] at hc
          exact absurd hc (by simp)
    · by_cases hne : (E.support \ D).Nonempty
      · refine ⟨{hne.choose}, by simp, fun Q hQ hc y hy hyQ => ?_⟩
        have hQE : Q = E := by
          rcases clOf_cases X Q with ⟨x', hx', -, -⟩ | ⟨hx', -⟩
          · rw [hx'] at hc
            exact absurd hc (by simp)
          · rw [hx'] at hc
            exact Sum.inr.inj hc
        subst hQE
        obtain ⟨hcQ, hcD⟩ := mem_sdiff.mp hne.choose_spec
        have hcy : hne.choose ≠ y := fun h => hcD (h ▸ hy)
        have hsub : Q.support \ ({hne.choose} ∪ D) ⊆ (Q.support.erase y).erase hne.choose := by
          intro u hu
          obtain ⟨huQ, huD⟩ := mem_sdiff.mp hu
          exact mem_erase.mpr ⟨fun h => huD (h ▸ mem_union_left _ (mem_singleton_self _)),
            mem_erase.mpr ⟨fun h => huD (h ▸ mem_union_right _ hy), huQ⟩⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hcy, hcQ⟩), card_erase_of_mem hyQ,
          h3 Q (hEr Q hQ).1] at h1
        exact h1
      · refine ⟨∅, by simp, fun Q hQ hc y hy hyQ => ?_⟩
        have hQE : Q = E := by
          rcases clOf_cases X Q with ⟨x', hx', -, -⟩ | ⟨hx', -⟩
          · rw [hx'] at hc
            exact absurd hc (by simp)
          · rw [hx'] at hc
            exact Sum.inr.inj hc
        subst hQE
        rw [empty_union, not_nonempty_iff_eq_empty.mp hne]
        simp

/-! ### Witnesses fixing the released variables and moving few variables -/

/-- **A witness that fixes the released variables `X` and moves at most `t` variables is rigid,
for `F` minus the erased clusters, at every member of a two-fold crit-respecting family for
`F`.** -/
theorem rigidAt_release {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    {d J ν k t : ℕ} (hd : 5 ≤ d)
    (hexp : ∀ C ⊆ F, C.card ≤ J → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hν : ∀ x, (nbhd F x).card ≤ ν)
    (H : ConsistencyFamily F k) (hcr : MCritRespecting F H 2)
    {X : Finset (Fin n)} {Es : Finset (Pattern n)} (hfar : ClustersFar F X Es)
    {Er : Finset (Pattern n)} (hEr : ∀ Q ∈ Er, Q ∈ F ∧ ((∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es))
    {A : Pattern n}
    (hA : H.mem A) {σ : LitSubst n} (hX : ∀ x ∈ X, x ∉ nrMovedSet σ) (hσ : (nrMovedSet σ).card ≤
        t) (hJ : 2 * t ≤ J)
    (hroom : A.width + t * (ν + 1) ≤ k) :
    RigidAt (F \ Er) (weaken H (sdiff_subset (t := Er))) A σ := by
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
  have hβ' : (weaken H (sdiff_subset (t := Er))).mem β := hβ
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
    exact ⟨A, mem_insert_self _ _, hK, β, hβ', union_subset hle hpull⟩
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
    have hcrit : ∀ x ∈ D, MCritAt F β x (!vtx β x) 2 := fun x hx =>
      hcr β x (!vtx β x) hβ (by rw [Bool.not_not]; exact mem_fixed_vtx (hDβ hx))
        (hnb x (hDM hx))
    obtain ⟨x, hxD, Q, hQ, hQEr, hxQ, hfil, hiso⟩ := exists_isolated_crit_release h3 hpair hd
      hexp hDne ((Nat.mul_le_mul_left 2 ((card_le_card hDM).trans hσ)).trans hJ) hDβ
      (fun x hx h => hX x hx (hDM h)) hfar hEr hcrit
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
    exact ⟨Q, mem_insert_of_mem (mem_sdiff.mpr ⟨hQ, hQEr⟩), hK, β, hβ',
      union_subset hle hpull⟩

end Critical

end Cnf

end Redundancy

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.Cnf.Sparse Redundancy.Cnf.Critical.Sparse Redundancy.Cnf.Critical
open Regular RandomClauses.FixedClauseThreshold
open Finset Filter

variable {P N : ℕ}

theorem blowR_mono (r k : ℕ) {a b : ℕ} (h : a ≤ b) :
    Release.blowR r k a ≤ Release.blowR r k b := by
  induction k with
  | zero => simpa [Release.blowR] using h
  | succ k ih =>
    simp only [Release.blowR]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right ih r) 2
    omega

end Redundancy.Systems
