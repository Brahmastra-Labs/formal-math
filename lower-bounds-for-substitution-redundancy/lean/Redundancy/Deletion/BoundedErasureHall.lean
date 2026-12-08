import Redundancy.Deletion.BoundedErasureLocal

/-!
# Hall's condition for few deleted clauses

A setting of few variables is block-satisfiable from Hall's condition, and the local hitting
statement follows from local sparsity. Used for Theorem 3(c).
-/

/-! ## Double hits from distinct representatives

`F` is a 3-CNF whose clauses meet in at most one variable, with degree
`≤ D`, neighbourhoods of at most `ν` variables, every literal in at least `2 dd + 5` clauses,
and every set `C` of a bounded number of clauses reading at least `2 |C|` variables.

* `bSat_of_hall`: (L3) of for a setting `τ` of at most `Tw` variables, with Hall's
  condition for the clauses that `τ` does not satisfy as a hypothesis.
* **`dblHitLocal_of_sparse`**. Let `Er` be at most `dd` clauses. Take the clauses `C` meeting
  the zone of radius `12 dd + 1` around the variables of `Er`. Sparsity gives every clause of
  `C` **two** private variables (Hall's theorem for the family with each clause taken twice).
  `τ` gives the two private variables of each clause of `Er` the values that clause does not
  forbid. Hall's condition for a set `Tc` of clauses that `τ` does not satisfy: if
  `|Tc| ≥ 2 dd`, sparsity; otherwise an empty annulus splits `Tc` into clauses inside the zone,
  which keep their private variables (not used by `τ`), and clauses far from `τ`, where
  sparsity applies. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### from Hall's condition -/

open Classical in
/-- **(L3) for a setting of at most `Tw` variables, from Hall's condition**: the proof of
`bSat_three_of_sparse` with `3` replaced by `Tw` (every literal in at least `Tw + 5` clauses) and
Hall's condition for the clauses not satisfied by `τ` as a hypothesis. -/
theorem bSat_of_hall {F : Finset (Pattern n)} (hm : TwoMeet F) {D s Tw : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), Tw + 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hsp : ∀ C ⊆ F, C.card ≤ D * s → 2 * C.card ≤ (C.biUnion Pattern.support).card)
    (τ : Pattern n) (hτ3 : τ.fixed.card ≤ Tw)
    (hall : ∀ Tc ⊆ F, Tc.card ≤ D * s → (∀ Q ∈ Tc, ¬ TSat τ Q) →
      Tc.card ≤ (Tc.biUnion Pattern.support \ τ.support).card)
    (N : Finset (Fin n)) (hN : N.card ≤ s) : BSat F N τ.fixed := by
  by_contra hno
  obtain ⟨E, hEN, hE, hmin⟩ := exists_minimal_unsatB hno
  have hnr := nonrobust_of_minimal hm hE hmin
  set B := litVars τ.fixed with hB
  have hB3 : B.card ≤ Tw := card_image_le.trans hτ3
  have hEs : E.card ≤ s := (card_le_card hEN).trans hN
  have hCt : (cenCl F E).card ≤ D * E.card := by
    have : cenCl F E ⊆ E.biUnion (clThrough F) := by
      intro Q hQ
      obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQ
      exact mem_biUnion.mpr ⟨x, hx, mem_clThrough.mpr ⟨hQF, hxQ⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    calc ∑ x ∈ E, (clThrough F x).card ≤ ∑ _x ∈ E, D := sum_le_sum fun x _ => by
          unfold clThrough; exact hdeg x
      _ = D * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hCs : (cenCl F E).card ≤ D * s := hCt.trans (Nat.mul_le_mul_left D hEs)
  have hCF : cenCl F E ⊆ F := fun Q hQ => (mem_cenCl.mp hQ).1
  have hV := hsp (cenCl F E) hCF hCs
  have hcount := tokP_le_excess F h3 E B
  have hγ : ((B \ E) ∩ cenN F E).card ≤ Tw :=
    (card_le_card (inter_subset_left.trans sdiff_subset)).trans hB3
  have hlit5 : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card :=
    fun x b => le_trans (by omega) (hlit x b)
  -- every centre has at most `Tw + 2` tokens
  have htok : ∀ x ∈ E, ∑ Q ∈ clThrough F x, tokP F E B x Q ≤ Tw + 2 := by
    intro x hx
    have h2 : 2 * (E.erase x).card ≤ ∑ y ∈ E.erase x, ∑ Q ∈ clThrough F y, tokP F E B y Q := by
      calc 2 * (E.erase x).card = ∑ _y ∈ E.erase x, 2 := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun y hy =>
            (tokP_lower h3 hlit5 (hnr y (mem_of_mem_erase hy))).1
    rw [← add_sum_erase E _ hx] at hcount
    rw [card_erase_of_mem hx] at h2
    have hpos : 1 ≤ E.card := card_pos.mpr ⟨x, hx⟩
    omega
  -- two clean clauses per sign
  have hcl : ∀ x ∈ E, ∀ b : Bool, ∃ Q ∈ F, ∃ Q' ∈ F, Q ≠ Q' ∧
      ((x, b) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u) ∧
      ((x, b) ∈ Q'.fixed ∧ ∀ u ∈ Q'.support, u ≠ x → Priv F E B x u) := by
    intro x hx b
    set A := F.filter fun Q => (x, b) ∈ Q.fixed with hA
    have hsplit := card_filter_add_card_filter_not (s := A)
      (fun Q => ∀ u ∈ Q.support, u ≠ x → Priv F E B x u)
    have hbad : (A.filter fun Q => ¬ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u).card ≤
        Tw + 2 := by
      refine le_trans ?_ (htok x hx)
      have hsub : (A.filter fun Q => ¬ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u) ⊆
          clThrough F x := fun Q hQ => by
        have hQA := (mem_filter.mp hQ).1
        exact mem_clThrough.mpr ⟨(mem_filter.mp hQA).1,
          mem_support_of_fixed (mem_filter.mp hQA).2⟩
      refine le_trans ?_ (sum_le_sum_of_subset (f := fun Q => tokP F E B x Q) hsub)
      have := card_nsmul_le_sum
        (A.filter fun Q => ¬ ∀ u ∈ Q.support, u ≠ x → Priv F E B x u)
        (fun Q => tokP F E B x Q) 1 fun Q hQ => by
          have hQ' := (mem_filter.mp hQ).2
          push Not at hQ'
          obtain ⟨u, hu, hux, hup⟩ := hQ'
          exact one_le_tokP (Or.inr ⟨u, hu, hux, hup⟩)
      simpa using this
    have h7 : Tw + 5 ≤ A.card := hlit x b
    have h2 : 1 < (A.filter fun Q => ∀ u ∈ Q.support, u ≠ x → Priv F E B x u).card := by
      omega
    obtain ⟨Q, hQ, Q', hQ', hne⟩ := one_lt_card.mp h2
    obtain ⟨hQA, hQp⟩ := mem_filter.mp hQ
    obtain ⟨hQA', hQp'⟩ := mem_filter.mp hQ'
    exact ⟨Q, (mem_filter.mp hQA).1, Q', (mem_filter.mp hQA').1, hne,
      ⟨(mem_filter.mp hQA).2, hQp⟩, (mem_filter.mp hQA').2, hQp'⟩
  -- one corner for all clauses through the centres
  obtain ⟨v₀, hv₀, hsat⟩ := exists_sat_of_hall (cenCl F E) τ fun T hT hns =>
    hall T (hT.trans hCF) ((card_le_card hT).trans hCs) hns
  exact hE (bSat_of_clean hm hcl v₀ hv₀ fun x hx Q hQ hxQ _ =>
    hsat Q (mem_cenCl.mpr ⟨hQ, x, hx, hxQ⟩))

/-! ### The setting and Hall's condition -/

open Classical in
/-- **The local statement from sparsity.** -/
theorem dblHitLocal_of_sparse {F : Finset (Pattern n)} (hm : TwoMeet F) {D ν c dd : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hν : ∀ x, (nbhd F x).card ≤ ν)
    (hlit : ∀ (x : Fin n) (b : Bool),
      2 * dd + 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hsp : ∀ C ⊆ F, C.card ≤ D * (c * (2 * dd)) + D * (ν ^ (12 * dd + 1) * (3 * dd)) →
      2 * C.card ≤ (C.biUnion Pattern.support).card) :
    DblHitLocal F c dd := by
  intro Er hErF hEr
  set V0 := Er.biUnion Pattern.support with hV0def
  have hV0 : V0.card ≤ 3 * dd := by
    refine card_biUnion_le.trans ?_
    calc ∑ Q ∈ Er, Q.support.card = ∑ _Q ∈ Er, 3 := sum_congr rfl fun Q hQ => h3 Q (hErF hQ)
      _ = 3 * Er.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * dd := Nat.mul_le_mul_left _ hEr
  set Zr := zone F (12 * dd + 1) V0 with hZr
  have hZc : Zr.card ≤ ν ^ (12 * dd + 1) * (3 * dd) :=
    (card_zone_le hν _ _).trans (Nat.mul_le_mul_left _ hV0)
  set C := F.filter fun Q => ¬ Disjoint Q.support Zr with hC
  have hCF : C ⊆ F := filter_subset _ _
  have hCc : C.card ≤ D * (ν ^ (12 * dd + 1) * (3 * dd)) := by
    have hsub : C ⊆ Zr.biUnion fun x => F.filter fun Q => x ∈ Q.support := by
      intro Q hQ
      obtain ⟨hQF, hnd⟩ := mem_filter.mp hQ
      obtain ⟨x, hx, hxZ⟩ := not_disjoint_iff.mp hnd
      exact mem_biUnion.mpr ⟨x, hxZ, mem_filter.mpr ⟨hQF, hx⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ x ∈ Zr, (F.filter fun Q => x ∈ Q.support).card ≤ ∑ _x ∈ Zr, D :=
          sum_le_sum fun x _ => hdeg x
      _ = D * Zr.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hZc
  have hV0Z : ∀ a, V0 ⊆ zone F a V0 := fun a => zone_mono F V0 (Nat.zero_le a)
  have hErC : Er ⊆ C := by
    intro Q hQ
    have hne : Q.support.Nonempty := by rw [← card_pos, h3 Q (hErF hQ)]; norm_num
    obtain ⟨x, hx⟩ := hne
    exact mem_filter.mpr ⟨hErF hQ, not_disjoint_iff.mpr
      ⟨x, hx, hV0Z _ (mem_biUnion.mpr ⟨Q, hQ, hx⟩)⟩⟩
  -- two private variables for every clause of `C`
  let t : {Q // Q ∈ C} × Bool → Finset (Fin n) := fun i => i.1.1.support
  have hH : ∀ s : Finset ({Q // Q ∈ C} × Bool), s.card ≤ (s.biUnion t).card := by
    intro s
    set A := s.image (fun i : {Q // Q ∈ C} × Bool => i.1.1) with hA
    have hAC : A ⊆ C := fun Q hQ => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hQ
      exact i.1.2
    have h1 : s.card ≤ 2 * A.card := by
      refine card_le_mul_card_image s 2 fun a _ => ?_
      have hinj : Set.InjOn (Prod.snd : {Q // Q ∈ C} × Bool → Bool)
          (s.filter fun i => i.1.1 = a : Finset ({Q // Q ∈ C} × Bool)) := by
        intro i hi j hj hij
        have hi' := (mem_filter.mp (mem_coe.mp hi)).2
        have hj' := (mem_filter.mp (mem_coe.mp hj)).2
        exact Prod.ext (Subtype.ext (hi'.trans hj'.symm)) hij
      have := card_le_card_of_injOn (s := s.filter fun i => i.1.1 = a) (t := univ) Prod.snd
        (fun _ _ => mem_univ _) hinj
      simpa using this
    have h2 := hsp A (hAC.trans hCF) (((card_le_card hAC).trans hCc).trans (Nat.le_add_left _ _))
    have h4 : A.biUnion Pattern.support ⊆ s.biUnion t := by
      intro u hu
      obtain ⟨Q, hQ, huQ⟩ := mem_biUnion.mp hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
      exact mem_biUnion.mpr ⟨i, hi, huQ⟩
    have := card_le_card h4
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
  -- the setting
  let idx : {Q // Q ∈ Er} × Bool → {Q // Q ∈ C} × Bool := fun i => (⟨i.1.1, hErC i.1.2⟩, i.2)
  have hidx : Function.Injective idx := by
    intro a b hab
    have h1 : a.1.1 = b.1.1 := congrArg (fun i : {Q // Q ∈ C} × Bool => i.1.1) hab
    have h2 : (idx a).2 = (idx b).2 := congrArg Prod.snd hab
    exact Prod.ext (Subtype.ext h1) h2
  let g : {Q // Q ∈ Er} × Bool → Fin n × Bool := fun i => (f (idx i), !vtx i.1.1 (f (idx i)))
  have hcons : ∀ i : Fin n,
      ¬ ((i, true) ∈ (univ : Finset ({Q // Q ∈ Er} × Bool)).image g ∧
        (i, false) ∈ (univ : Finset ({Q // Q ∈ Er} × Bool)).image g) := by
    rintro i ⟨h1, h2⟩
    obtain ⟨a, -, ha⟩ := mem_image.mp h1
    obtain ⟨b, -, hb⟩ := mem_image.mp h2
    have ha1 : f (idx a) = i := congrArg Prod.fst ha
    have hb1 : f (idx b) = i := congrArg Prod.fst hb
    have hab : a = b := hidx (hf (ha1.trans hb1.symm))
    subst hab
    have ha2 : (!vtx a.1.1 (f (idx a))) = true := congrArg Prod.snd ha
    have hb2 : (!vtx a.1.1 (f (idx a))) = false := congrArg Prod.snd hb
    rw [ha2] at hb2
    exact Bool.noConfusion hb2
  set τ : Pattern n := ⟨(univ : Finset ({Q // Q ∈ Er} × Bool)).image g, hcons⟩ with hτ
  have hτw : τ.fixed.card ≤ 2 * dd := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    omega
  have hτs : τ.support.card ≤ 2 * dd := card_image_le.trans hτw
  have hmemτ : ∀ (Q : Pattern n) (hQ : Q ∈ Er) (j : Bool),
      (f (idx (⟨Q, hQ⟩, j)), !vtx Q (f (idx (⟨Q, hQ⟩, j)))) ∈ τ.fixed := fun Q hQ j =>
    mem_image.mpr ⟨(⟨Q, hQ⟩, j), mem_univ _, rfl⟩
  have hrepQ : ∀ (Q : Pattern n) (hQ : Q ∈ Er) (j : Bool),
      (f (idx (⟨Q, hQ⟩, j)), vtx Q (f (idx (⟨Q, hQ⟩, j)))) ∈ Q.fixed := fun Q hQ j =>
    mem_fixed_vtx (hft (idx (⟨Q, hQ⟩, j)))
  have hτV0 : τ.support ⊆ V0 := by
    intro u hu
    obtain ⟨b, hb⟩ := (Pattern.mem_support_iff τ u).mp hu
    obtain ⟨a, -, ha⟩ := mem_image.mp hb
    have ha1 : f (idx a) = u := congrArg Prod.fst ha
    rw [← ha1]
    exact mem_biUnion.mpr ⟨a.1.1, a.1.2, hft (idx a)⟩
  have hdbl : ∀ Q ∈ Er, DblHit τ Q := fun Q hQ =>
    ⟨_, hrepQ Q hQ false, _, hrepQ Q hQ true,
      fun h => Bool.noConfusion (congrArg Prod.snd (hidx (hf h))), hmemτ Q hQ false,
      hmemτ Q hQ true⟩
  have hsatEr : ∀ Q ∈ Er, TSat τ Q := fun Q hQ =>
    ⟨_, hmemτ Q hQ false, by simpa using hrepQ Q hQ false⟩
  -- a private variable of a clause of `C` outside `Er` is not set by `τ`
  have hpriv : ∀ (Q : Pattern n) (hQ : Q ∈ C), Q ∉ Er → f (⟨Q, hQ⟩, false) ∉ τ.support := by
    intro Q hQ hQEr hu
    obtain ⟨b, hb⟩ := (Pattern.mem_support_iff τ _).mp hu
    obtain ⟨a, -, ha⟩ := mem_image.mp hb
    have ha1 : f (idx a) = f (⟨Q, hQ⟩, false) := congrArg Prod.fst ha
    have h1 : a.1.1 = Q := congrArg (fun i : {Q // Q ∈ C} × Bool => i.1.1) (hf ha1)
    exact hQEr (h1 ▸ a.1.2)
  refine ⟨τ, hτw, hdbl, fun E hE => bSat_of_hall hm h3 hdeg hlit
    (fun C' hC' hc => hsp C' hC' (hc.trans (Nat.le_add_right _ _))) τ hτw ?_ E hE⟩
  -- Hall's condition
  intro Tc hTF hTc hns
  have hTsp : ∀ T' ⊆ Tc, 2 * T'.card ≤ (T'.biUnion Pattern.support).card := fun T' hT' =>
    hsp T' (hT'.trans hTF) (((card_le_card hT').trans hTc).trans (Nat.le_add_right _ _))
  by_cases hbig : 2 * dd ≤ Tc.card
  · have h1 := hTsp Tc subset_rfl
    have h2 := card_le_card_sdiff_add_card (s := Tc.biUnion Pattern.support) (t := τ.support)
    omega
  push Not at hbig
  set U := Tc.biUnion Pattern.support with hU
  have hUc : U.card ≤ 6 * dd := by
    have : U.card ≤ 3 * Tc.card := by
      refine card_biUnion_le.trans (le_of_eq ?_)
      calc ∑ Q ∈ Tc, Q.support.card = ∑ _Q ∈ Tc, 3 := sum_congr rfl fun Q hQ => h3 Q (hTF hQ)
        _ = 3 * Tc.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨i, hi, hgap⟩ := exists_gap F V0 U hUc
  set Tin := Tc.filter fun Q => ∃ y ∈ Q.support, y ∈ zone F (2 * i + 1) V0 with hTin
  set Tout := Tc.filter fun Q => ¬ ∃ y ∈ Q.support, y ∈ zone F (2 * i + 1) V0 with hTout
  have hsplit : Tin.card + Tout.card = Tc.card :=
    card_filter_add_card_filter_not (s := Tc) fun Q => ∃ y ∈ Q.support, y ∈ zone F (2 * i + 1) V0
  have hTinC : ∀ Q ∈ Tin, Q ∈ C := by
    intro Q hQ
    obtain ⟨hQT, y, hy, hyz⟩ := mem_filter.mp hQ
    exact mem_filter.mpr ⟨hTF hQT, not_disjoint_iff.mpr
      ⟨y, hy, zone_mono F V0 (by omega) hyz⟩⟩
  have hTinEr : ∀ Q ∈ Tin, Q ∉ Er := fun Q hQ hQEr =>
    hns Q (mem_filter.mp hQ).1 (hsatEr Q hQEr)
  set R1 := Tin.attach.image fun Q => f (⟨Q.1, hTinC Q.1 Q.2⟩, false) with hR1
  have hR1c : R1.card = Tin.card := by
    rw [hR1, card_image_of_injective, card_attach]
    intro a b hab
    have h1 : a.1 = b.1 := congrArg (fun i : {Q // Q ∈ C} × Bool => i.1.1) (hf hab)
    exact Subtype.ext h1
  set R2 := Tout.biUnion Pattern.support with hR2
  have hR1in : ∀ u ∈ R1, u ∈ U ∧ u ∉ τ.support ∧ u ∈ zone F (2 * i + 1) V0 := by
    intro u hu
    obtain ⟨Q, -, rfl⟩ := mem_image.mp hu
    obtain ⟨hQT, y, hy, hyz⟩ := mem_filter.mp Q.2
    have hfs : f (⟨Q.1, hTinC Q.1 Q.2⟩, false) ∈ Q.1.support := hft (⟨Q.1, hTinC Q.1 Q.2⟩, false)
    have hfU : f (⟨Q.1, hTinC Q.1 Q.2⟩, false) ∈ U := mem_biUnion.mpr ⟨Q.1, hQT, hfs⟩
    refine ⟨hfU, hpriv Q.1 _ (hTinEr Q.1 Q.2), hgap _ hfU ?_⟩
    refine zone_mono F V0 (show 2 * i + 1 + 1 ≤ 2 * i + 3 by omega) ?_
    rw [zone_succ]
    exact mem_cenN.mpr ⟨y, hyz, support_subset_nbhd (hTF hQT) hy hfs⟩
  have hR2out : ∀ u ∈ R2, u ∈ U ∧ u ∉ zone F (2 * i + 1) V0 := by
    intro u hu
    obtain ⟨Q, hQ, huQ⟩ := mem_biUnion.mp hu
    obtain ⟨hQT, hno⟩ := mem_filter.mp hQ
    exact ⟨mem_biUnion.mpr ⟨Q, hQT, huQ⟩, fun hz => hno ⟨u, huQ, hz⟩⟩
  have hdisj : Disjoint R1 R2 := by
    rw [disjoint_left]
    exact fun u h1 h2 => (hR2out u h2).2 (hR1in u h1).2.2
  have hsub : R1 ∪ R2 ⊆ U \ τ.support := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact mem_sdiff.mpr ⟨(hR1in u h).1, (hR1in u h).2.1⟩
    · exact mem_sdiff.mpr ⟨(hR2out u h).1, fun hτu =>
        (hR2out u h).2 (hV0Z _ (hτV0 hτu))⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hR1c] at h1
  have h2 : 2 * Tout.card ≤ R2.card := hTsp Tout (filter_subset _ _)
  omega

end Critical

end Cnf

end Redundancy
