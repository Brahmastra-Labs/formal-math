import Redundancy.Hosting.HostedRuns

/-!
# Changing hosts

Moving an extension variable in use to another clear host inside DRAT⁻ (`reach_swap`,
`sim_rehost`), and the simulation of hosted runs with changes of host (`rrun_sim`,
`rehosted_dratMinus`). Serves the supporting statements on hosted
extended resolution (not in the paper).
-/

namespace Redundancy

namespace Hosting

open Redundancy Finset

variable {n N : ℕ}

theorem vars_resolvents {Γ : CNF n} {x u : Fin n} {D : Clause n} (hD : D ∈ Hosting.resolvents Γ x)
    (hu : u ∈ clauseVars D) : ∃ C ∈ Γ, x ∈ clauseVars C ∧ u ∈ clauseVars C := by
  obtain ⟨_, A, hA, B, hB, rfl⟩ := mem_resPN.mp hD
  rcases vars_union hu with h | h
  · exact ⟨A, (mem_filter.mp hA).1, fst_mem_clauseVars (mem_filter.mp hA).2, vars_erase h⟩
  · exact ⟨B, (mem_filter.mp hB).1, fst_mem_clauseVars (mem_filter.mp hB).2, vars_erase h⟩

theorem resolvents_subset {Γ : CNF n} {x : Fin n} : Hosting.resolvents Γ x ⊆ dp Γ x :=
  fun _ h => mem_dp.mpr (.inr h)

/-- **Swap.** Let no clause of `T` contain both `x ≠ y`, let `T` and `Z` have no tautologies,
and let `y` occur in no clause of `Z`. Then DRAT⁻ goes from `DP_x(T) ∪ Z` to
`DP_y(T) ∪ Z[y/x]` within `|T_y|² + |T_y| + 2|Z| + 4 + 2|T_x| + |T_x|²` steps. -/
theorem reach_swap {F : CNF n} (hocc : ∀ x, Occurs F x) (T Z : CNF n) (x y : Fin n)
    (hxy : x ≠ y) (hind : ∀ D ∈ T, x ∈ clauseVars D → y ∉ clauseVars D)
    (hT : ∀ D ∈ T, ¬ Taut D) (hZy : ∀ D ∈ Z, y ∉ clauseVars D) (hZT : ∀ D ∈ Z, ¬ Taut D) :
    ∃ k ≤ (xcl T y).card * (xcl T y).card + (xcl T y).card + 2 * Z.card + 4 +
        2 * (xcl T x).card + (xcl T x).card * (xcl T x).card,
      Reach F (dp T x ∪ Z) (dp T y ∪ Z.image (ren x y)) k := by
  have hTx : ∀ C ∈ T, x ∈ clauseVars C → ¬ Taut C := fun C hC _ => hT C hC
  have hTy : ∀ C ∈ T, y ∈ clauseVars C → ¬ Taut C := fun C hC _ => hT C hC
  have hind' : ∀ D ∈ T, y ∈ clauseVars D → x ∉ clauseVars D := fun D hD hy hx => hind D hD hx hy
  set S := dp T x ∪ Z with hS
  have hdpT : ∀ D ∈ dp T x, ¬ Taut D := fun D hD => by
    rcases mem_dp.mp hD with ⟨h, _⟩ | h
    · exact hT D h
    · exact (mem_resPN.mp h).1
  have hST : ∀ D ∈ S, ¬ Taut D := fun D hD => by
    rcases mem_union.mp hD with h | h
    · exact hdpT D h
    · exact hZT D h
  have hfreex := not_mem_vars_dp hTx
  -- the clauses of `y` in `S` are those of `T`
  have hxclS : xcl S y = xcl T y := by
    ext D
    rw [mem_xcl, mem_xcl, hS, mem_union, mem_dp]
    constructor
    · rintro ⟨(⟨h, _⟩ | h) | h, hy⟩
      · exact ⟨h, hy⟩
      · exfalso
        obtain ⟨C, hC, hxC, hyC⟩ := vars_resolvents h hy
        exact hind C hC hxC hyC
      · exact absurd hy (hZy D h)
    · rintro ⟨h, hy⟩
      exact ⟨.inl (.inl ⟨h, hind' D h hy⟩), hy⟩
  have hresS : Hosting.resolvents S y = Hosting.resolvents T y := by
    rw [← resolvents_xcl, hxclS, resolvents_xcl]
  -- step 1: evacuate `y`
  have r1 := reach_evacuate (F := F) hocc S y fun C hC _ => hST C hC
  set Γ₂ := dp S y with hΓ₂
  have hΓ₂y : ∀ C ∈ Γ₂, y ∉ clauseVars C := not_mem_vars_dp fun C hC _ => hST C hC
  have hΓ₂T : ∀ C ∈ Γ₂, ¬ Taut C := fun C hC => by
    rcases mem_dp.mp hC with ⟨h, _⟩ | h
    · exact hST C h
    · exact (mem_resPN.mp h).1
  have hRy_x : ∀ D ∈ Hosting.resolvents T y, x ∉ clauseVars D := fun D hD hx => by
    obtain ⟨C, hC, hyC, hxC⟩ := vars_resolvents hD hx
    exact hind C hC hxC hyC
  have hxclΓ₂ : xcl Γ₂ x ⊆ Z := fun D hD => by
    obtain ⟨hD, hx⟩ := mem_xcl.mp hD
    rcases mem_dp.mp hD with ⟨h, _⟩ | h
    · rcases mem_union.mp h with h | h
      · exact absurd hx (hfreex D h)
      · exact h
    · rw [hresS] at h; exact absurd hx (hRy_x D h)
  -- step 2: migrate `x` to `y`
  obtain ⟨k₂, hk₂, r2⟩ := reach_migrate (F := F) hocc Γ₂ x y (Ne.symm hxy) hΓ₂y
    fun C hC _ => hΓ₂T C hC
  set Γ₃ := Γ₂.image (ren x y) with hΓ₃
  have hΓ₃x : ∀ C ∈ Γ₃, x ∉ clauseVars C := fun C hC => by
    obtain ⟨D, _, rfl⟩ := mem_image.mp hC
    exact not_mem_vars_ren (Ne.symm hxy) D
  -- the resolvents on `x` survive
  have hRx_y : ∀ D ∈ Hosting.resolvents T x, y ∉ clauseVars D := fun D hD hy => by
    obtain ⟨C, hC, hxC, hyC⟩ := vars_resolvents hD hy
    exact hind C hC hxC hyC
  have hRxΓ₂ : ∀ D ∈ Hosting.resolvents T x, D ∈ Γ₂ := fun D hD =>
    mem_dp.mpr (.inl ⟨mem_union_left _ (resolvents_subset hD), hRx_y D hD⟩)
  have hRxΓ₃ : resPN (posCl T x) (negCl T x) x ⊆ Γ₃ := fun D hD => by
    have hD' : D ∈ Hosting.resolvents T x := hD
    exact mem_image.mpr ⟨D, hRxΓ₂ D hD', ren_of_not_mem (not_mem_vars_resolvents hTx hD')⟩
  -- step 3: restore `x`
  have r3 := reach_restore (F := F) hocc Γ₃ (posCl T x) (negCl T x) x (posCl_spec hTx)
    (negCl_spec hTx) hΓ₃x hRxΓ₃
  set tgt := dp T y ∪ Z.image (ren x y) with htgt
  set A := Γ₃ ∪ posCl T x ∪ negCl T x with hA
  have hPN : ∀ D, D ∈ posCl T x ∨ D ∈ negCl T x → D ∈ T ∧ x ∈ clauseVars D := by
    rintro D (h | h)
    · exact ⟨(mem_filter.mp h).1, fst_mem_clauseVars (mem_filter.mp h).2⟩
    · exact ⟨(mem_filter.mp h).1, fst_mem_clauseVars (mem_filter.mp h).2⟩
  have hA1 : A ⊆ tgt ∪ Hosting.resolvents T x := by
    intro D hD
    rw [hA, mem_union, mem_union] at hD
    rcases hD with (hD | hD) | hD
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
      rcases mem_dp.mp hC with ⟨hC, hyC⟩ | hC
      · rcases mem_union.mp hC with hC | hC
        · rw [ren_of_not_mem (hfreex C hC)]
          rcases mem_dp.mp hC with ⟨hC, _⟩ | hC
          · exact mem_union_left _ (mem_union_left _ (mem_dp.mpr (.inl ⟨hC, hyC⟩)))
          · exact mem_union_right _ hC
        · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hC))
      · rw [hresS] at hC
        rw [ren_of_not_mem (hRy_x C hC)]
        exact mem_union_left _ (mem_union_left _ (mem_dp.mpr (.inr hC)))
    · obtain ⟨h1, h2⟩ := hPN D (.inl hD)
      exact mem_union_left _ (mem_union_left _ (mem_dp.mpr (.inl ⟨h1, hind D h1 h2⟩)))
    · obtain ⟨h1, h2⟩ := hPN D (.inr hD)
      exact mem_union_left _ (mem_union_left _ (mem_dp.mpr (.inl ⟨h1, hind D h1 h2⟩)))
  have hA2 : tgt ⊆ A := by
    intro D hD
    rw [htgt, mem_union] at hD
    rcases hD with hD | hD
    · rcases mem_dp.mp hD with ⟨hD, hyD⟩ | hD
      · by_cases hxD : x ∈ clauseVars D
        · obtain ⟨b, hb⟩ := mem_clauseVars.mp hxD
          cases b
          · exact mem_union_right _ (mem_filter.mpr ⟨hD, hb⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hD, hb⟩))
        · refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨D, ?_, ren_of_not_mem hxD⟩))
          exact mem_dp.mpr (.inl ⟨mem_union_left _ (mem_dp.mpr (.inl ⟨hD, hxD⟩)), hyD⟩)
      · refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨D, ?_,
          ren_of_not_mem (hRy_x D hD)⟩))
        exact mem_dp.mpr (.inr (hresS ▸ hD))
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _
        (mem_dp.mpr (.inl ⟨mem_union_right _ hC, hZy C hC⟩))))
  -- step 4: delete the resolvents on `x` that are not in the target
  have r4 := Reach.delSet (F := F) A (Hosting.resolvents T x \ tgt) fun D hD => by
    have := (mem_sdiff.mp hD).1
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨D, hRxΓ₂ D this,
      ren_of_not_mem (not_mem_vars_resolvents hTx this)⟩))
  have hend : A \ (Hosting.resolvents T x \ tgt) = tgt := by
    ext D
    simp only [mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases mem_union.mp (hA1 h1) with h | h
      · exact h
      · by_contra h'; exact h2 ⟨h, h'⟩
    · intro h; exact ⟨hA2 h, fun h' => h'.2 h⟩
  refine ⟨_, ?_, (((r1.trans r2).trans r3).trans r4).cast hend rfl⟩
  have c1 : (Hosting.resolvents S y).card ≤ (xcl T y).card * (xcl T y).card := by
    rw [hresS]; exact card_resolvents_le _ _
  have c2 : (xcl Γ₂ x).card ≤ Z.card := card_le_card hxclΓ₂
  have c3 : (posCl T x).card + (negCl T x).card ≤ 2 * (xcl T x).card := by
    have a : (posCl T x).card ≤ (xcl T x).card := card_le_card fun D hD =>
      mem_xcl.mpr ⟨(mem_filter.mp hD).1, fst_mem_clauseVars (mem_filter.mp hD).2⟩
    have b : (negCl T x).card ≤ (xcl T x).card := card_le_card fun D hD =>
      mem_xcl.mpr ⟨(mem_filter.mp hD).1, fst_mem_clauseVars (mem_filter.mp hD).2⟩
    omega
  have c4 : (Hosting.resolvents T x \ tgt).card ≤ (xcl T x).card * (xcl T x).card :=
    (card_le_card sdiff_subset).trans (card_resolvents_le _ _)
  rw [hxclS] at *
  omega

namespace Host

/-- `H` with the host of `z` set to `y`. -/
def upd (H : Host n N) (z : Fin N) (y : Fin n) : Host n N := ⟨H.le, Function.update H.host z y⟩

theorem upd_host_self (H : Host n N) (z : Fin N) (y : Fin n) : (H.upd z y).host z = y := by
  simp [upd]

theorem upd_host_ne (H : Host n N) {z w : Fin N} (y : Fin n) (h : w ≠ z) :
    (H.upd z y).host w = H.host w := by
  simp [upd, Function.update_of_ne h]

theorem sv_congr {H H' : Host n N} {v : Fin N} (h : n ≤ v.val → H.host v = H'.host v) :
    H.sv v = H'.sv v := by
  unfold sv
  by_cases hv : v.val < n
  · rw [dif_pos hv, dif_pos hv]
  · rw [dif_neg hv, dif_neg hv]; exact h (by omega)

theorem sc_congr {H H' : Host n N} {C : Clause N}
    (h : ∀ v ∈ clauseVars C, n ≤ v.val → H.host v = H'.host v) : H.sc C = H'.sc C := by
  unfold sc
  refine image_congr fun l hl => ?_
  unfold sl
  rw [sv_congr (h l.1 (fst_mem_clauseVars (mem_coe.mp hl)))]

theorem isOut_congr {H H' : Host n N} {L : Finset (Fin N)} (h : ∀ z ∈ L, H.host z = H'.host z)
    (C : Clause N) : H.IsOut L C ↔ H'.IsOut L C := by
  unfold IsOut bv
  constructor
  · rintro ⟨z, hz, hC⟩; exact ⟨z, hz, by rw [← h z hz]; exact hC⟩
  · rintro ⟨z, hz, hC⟩; exact ⟨z, hz, by rw [h z hz]; exact hC⟩

theorem good_congr {H H' : Host n N} {Γ : CNF N} {L : Finset (Fin N)}
    (h : ∀ z ∈ L, H.host z = H'.host z) (hG : H.Good Γ L) : H'.Good Γ L := by
  refine ⟨fun z hz z' hz' e => hG.inj z hz z' hz' (by rw [h z hz, h z' hz', e]), hG.ext,
    fun z hz C hC hx v hv => ?_, hG.taut, hG.big⟩
  have hx' : H.bv (H.host z) ∈ clauseVars C := by unfold bv; rw [h z hz]; exact hx
  obtain ⟨h1, h2⟩ := hG.indep z hz C hC hx' v hv
  refine ⟨h1, fun z' hz' hne => ?_⟩
  have := h2 z' hz' hne
  unfold bv at this ⊢; rwa [← h z' hz']

/-- The simulated database depends only on the hosts of the live names. -/
theorem simDB_congr {H H' : Host n N} {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L)
    (h : ∀ z ∈ L, H.host z = H'.host z) : H.SimDB Γ L = H'.SimDB Γ L := by
  have hsc : ∀ C ∈ Γ, H.sc C = H'.sc C := fun C hC => sc_congr fun v hv hn =>
    h v (hG.ext C hC v hv hn)
  unfold SimDB
  congr 1
  · rw [show (Γ.filter fun C => ¬ H.IsOut L C) = Γ.filter fun C => ¬ H'.IsOut L C from
      filter_congr fun C _ => not_congr (isOut_congr h C)]
    exact image_congr fun C hC => hsc C (mem_filter.mp hC).1
  · refine biUnion_congr rfl fun w hw => ?_
    have hhc : H.hostCl Γ w = H'.hostCl Γ w := by
      unfold hostCl bv; rw [h w hw]
    unfold Rz Xz
    rw [h w hw, hhc]
    congr 1
    exact image_congr fun C hC => hsc C (mem_filter.mp hC).1

variable (H : Host n N)

/-- **Split.** With the invariant and `z` live on `x`: removing `z` and its clauses gives a
database `T` whose clauses of `x` are `X_z`, and the simulated database is
`DP_x(T) ∪ σ(clauses of z)`. -/
theorem split {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z : Fin N} (hz : z ∈ L) :
    xcl (H.SimDB (Γ.filter fun C => z ∉ clauseVars C) (L.erase z)) (H.host z) = H.Xz Γ z ∧
    H.SimDB Γ L = dp (H.SimDB (Γ.filter fun C => z ∉ clauseVars C) (L.erase z)) (H.host z) ∪
      (Γ.filter fun C => z ∈ clauseVars C).image H.sc := by
  set x := H.host z with hxdef
  set Γ' := Γ.filter fun C => z ∉ clauseVars C
  have r1 : ∀ C ∈ Γ, ¬ H.IsOut L C → (x ∈ clauseVars (H.sc C) ↔ z ∈ clauseVars C) := by
    intro C hC ho
    rw [H.vars_sc]
    constructor
    · rintro ⟨v, hv, he⟩
      rcases H.fine_of_notOut hG hC ho hv with ⟨hb, hL⟩ | hv'
      · exact absurd (show v = H.bv (H.host z) by rw [← H.sv_base hb, he]) (hL z hz)
      · rw [H.sv_ext (hG.big v hv')] at he
        rwa [← hG.inj v hv' z hz he]
    · intro h; exact ⟨z, h, H.sv_ext (hG.big z hz)⟩
  have r2 : ∀ w ∈ L, w ≠ z → ∀ D ∈ H.Rz Γ w, x ∉ clauseVars D := by
    intro w hw hwz D hD hx
    obtain ⟨C, hC, v, hv, hsv⟩ := H.vars_Rz hD hx
    have hb := H.base_of_hostCl hG hw hC hv
    obtain ⟨hCΓ, hCw⟩ := H.mem_hostCl.mp hC
    exact (hG.indep w hw C hCΓ hCw v hv).2 z hz (fun h => hwz h.symm)
      (by rw [← H.sv_base hb, hsv])
  have r4 : ∀ w ∈ L, H.hostCl Γ' w = H.hostCl Γ w := by
    intro w hw
    unfold hostCl
    simp only [Γ', filter_filter]
    exact filter_congr fun C hC => ⟨fun h => h.2, fun h =>
      ⟨fun hzC => (hG.indep w hw C hC h z hzC).1 hz, h⟩⟩
  set A := (Γ.filter fun C => ¬ H.IsOut L C ∧ z ∉ clauseVars C).image H.sc with hAdef
  set R' := (L.erase z).biUnion (H.Rz Γ) with hR'
  have hT : H.SimDB Γ' (L.erase z) = A ∪ H.Xz Γ z ∪ R' := by
    simp only [SimDB, hAdef, hR']
    congr 1
    · unfold Xz
      rw [← image_union]
      congr 1
      ext C
      simp only [Γ', mem_filter, mem_union, H.mem_hostCl]
      constructor
      · rintro ⟨⟨hC, hzC⟩, ho⟩
        by_cases hx : H.bv x ∈ clauseVars C
        · exact .inr ⟨hC, hx⟩
        · refine .inl ⟨hC, fun ⟨w, hw, hw'⟩ => ?_, hzC⟩
          by_cases hwz : w = z
          · exact hx (hwz ▸ hw' : H.bv (H.host z) ∈ clauseVars C)
          · exact ho ⟨w, mem_erase.mpr ⟨hwz, hw⟩, hw'⟩
      · rintro (⟨hC, ho, hzC⟩ | ⟨hC, hx⟩)
        · exact ⟨⟨hC, hzC⟩, fun ⟨w, hw, hw'⟩ => ho ⟨w, mem_of_mem_erase hw, hw'⟩⟩
        · refine ⟨⟨hC, fun hzC => (hG.indep z hz C hC hx z hzC).1 hz⟩,
            fun ⟨w, hw, hw'⟩ => ?_⟩
          obtain ⟨hwz, hw⟩ := mem_erase.mp hw
          exact (hG.indep z hz C hC hx _ hw').2 w hw hwz rfl
    · refine biUnion_congr rfl fun w hw => ?_
      unfold Rz Xz
      rw [r4 w (mem_of_mem_erase hw)]
  have hAx : ∀ D ∈ A, x ∉ clauseVars D := fun D hD hx => by
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    obtain ⟨hC, ho, hzC⟩ := mem_filter.mp hC
    exact hzC ((r1 C hC ho).mp hx)
  have hR'x : ∀ D ∈ R', x ∉ clauseVars D := fun D hD => by
    obtain ⟨w, hw, hD⟩ := mem_biUnion.mp hD
    exact r2 w (mem_of_mem_erase hw) (ne_of_mem_erase hw) D hD
  have hxcl : xcl (H.SimDB Γ' (L.erase z)) x = H.Xz Γ z := by
    rw [hT]
    ext D
    rw [mem_xcl]
    simp only [mem_union]
    constructor
    · rintro ⟨(h | h) | h, hx⟩
      · exact absurd hx (hAx D h)
      · exact h
      · exact absurd hx (hR'x D h)
    · intro h; exact ⟨.inl (.inr h), H.host_mem_Xz h⟩
  refine ⟨hxcl, ?_⟩
  have hres : Hosting.resolvents (H.SimDB Γ' (L.erase z)) x = H.Rz Γ z := by
    rw [← resolvents_xcl, hxcl]; rfl
  have hzout : ∀ C ∈ Γ, z ∈ clauseVars C → ¬ H.IsOut L C := by
    rintro C hC hzC ⟨w, hw, hx⟩
    exact (hG.indep w hw C hC hx z hzC).1 hz
  have hsplit : L.biUnion (H.Rz Γ) = H.Rz Γ z ∪ R' := by
    conv_lhs => rw [← insert_erase hz]
    rw [biUnion_insert]
  unfold dp
  rw [hres, hT]
  unfold SimDB
  rw [hsplit]
  ext D
  simp only [mem_union, mem_filter, mem_image, hAdef]
  constructor
  · rintro (⟨C, ⟨hC, ho⟩, rfl⟩ | h | h)
    · by_cases hzC : z ∈ clauseVars C
      · exact .inr ⟨C, ⟨hC, hzC⟩, rfl⟩
      · exact .inl (.inl ⟨.inl (.inl ⟨C, ⟨hC, ho, hzC⟩, rfl⟩), fun hx => hzC ((r1 C hC ho).mp hx)⟩)
    · exact .inl (.inr h)
    · exact .inl (.inl ⟨.inr h, hR'x D h⟩)
  · rintro ((⟨(⟨C, ⟨hC, ho, _⟩, rfl⟩ | h) | h, hx⟩ | h) | ⟨C, ⟨hC, hzC⟩, rfl⟩)
    · exact .inl ⟨C, ⟨hC, ho⟩, rfl⟩
    · exact absurd (H.host_mem_Xz h) hx
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · exact .inl ⟨C, ⟨hC, hzout C hC hzC⟩, rfl⟩

/-- A base `y` is **clear** for `(Γ, L)`: it hosts no live name, and no clause of `Γ` contains
`y` together with a live extension name or a live host. -/
def Clear (Γ : CNF N) (L : Finset (Fin N)) (y : Fin n) : Prop :=
  (∀ z ∈ L, H.host z ≠ y) ∧
    ∀ C ∈ Γ, H.bv y ∈ clauseVars C → ∀ v ∈ clauseVars C, v ∉ L ∧ ∀ z ∈ L, v ≠ H.bv (H.host z)

theorem good_retire_part {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) (z : Fin N) : H.Good
    (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) := by
  refine ⟨fun w hw w' hw' h => hG.inj w (mem_of_mem_erase hw) w' (mem_of_mem_erase hw') h,
    fun C hC v hv hn => ?_, fun w hw C hC hx v hv => ?_, fun C hC => hG.taut C
    (mem_filter.mp hC).1, fun w hw => hG.big w (mem_of_mem_erase hw)⟩
  · obtain ⟨hC, hzC⟩ := mem_filter.mp hC
    exact mem_erase.mpr ⟨fun h => hzC (h ▸ hv), hG.ext C hC v hv hn⟩
  · obtain ⟨h1, h2⟩ := hG.indep w (mem_of_mem_erase hw) C (mem_filter.mp hC).1 hx v hv
    exact ⟨fun h => h1 (mem_of_mem_erase h), fun z' hz' hne => h2 z' (mem_of_mem_erase hz') hne⟩

/-- The invariant after rehosting a live `z` on a clear base `y`. -/
theorem good_upd {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) (z : Fin N)
    {y : Fin n} (hy : H.Clear Γ L y) : (H.upd z y).Good Γ L := by
  have hb : ∀ w, (H.upd z y).bv w = H.bv w := fun _ => rfl
  have hh : ∀ w, (H.upd z y).host w = if w = z then y else H.host w := fun w => by
    by_cases hwz : w = z
    · rw [if_pos hwz, hwz, upd_host_self]
    · rw [if_neg hwz, upd_host_ne _ _ hwz]
  refine ⟨fun w hw w' hw' e => ?_, hG.ext, fun w hw C hC hx v hv => ?_, hG.taut, hG.big⟩
  · rw [hh, hh] at e
    by_cases h1 : w = z <;> by_cases h2 : w' = z
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at e; exact absurd e.symm (hy.1 w' hw')
    · rw [if_neg h1, if_pos h2] at e; exact absurd e (hy.1 w hw)
    · rw [if_neg h1, if_neg h2] at e; exact hG.inj w hw w' hw' e
  · rw [hb, hh] at hx
    by_cases hwz : w = z
    · rw [if_pos hwz] at hx
      obtain ⟨h1, h2⟩ := hy.2 C hC hx v hv
      refine ⟨h1, fun z' hz' hne => ?_⟩
      rw [hb, hh, if_neg (fun e => hne (e.trans hwz.symm))]
      exact h2 z' hz'
    · rw [if_neg hwz] at hx
      obtain ⟨h1, h2⟩ := hG.indep w hw C hC hx v hv
      refine ⟨h1, fun z' hz' hne => ?_⟩
      rw [hb, hh]
      by_cases hz'z : z' = z
      · rw [if_pos hz'z]
        intro hvy
        exact (hy.2 C hC (hvy ▸ hv) _ hx).2 w hw rfl
      · rw [if_neg hz'z]; exact h2 z' hz' hne

/-- **Rehosting.** A live `z` on `x` moves to a clear base `y`: evacuate `y`, migrate `x` to
`y`, restore `x`, delete the unused resolvents on `x`. Cost `≤ 2|Γ|² + 5|Γ| + 4 ≤
2·evCost |Γ|`; the abstract database and live set do not change. -/
theorem sim_rehost {F : CNF n} (hocc : ∀ x, Occurs F x) {Γ : CNF N} {L : Finset (Fin N)}
    (hG : H.Good Γ L) {z : Fin N} (hz : z ∈ L) {y : Fin n} (hy : H.Clear Γ L y) :
    (∃ k ≤ 2 * evCost Γ.card, Reach F (H.SimDB Γ L) ((H.upd z y).SimDB Γ L) k) ∧
      (H.upd z y).Good Γ L := by
  set H' := H.upd z y with hH'
  have hG' : H'.Good Γ L := H.good_upd hG z hy
  set x := H.host z with hxdef
  have hxy : x ≠ y := hy.1 z hz
  set Γ' := Γ.filter fun C => z ∉ clauseVars C
  have hGT := H.good_retire_part hG z
  have hagree : ∀ w ∈ L.erase z, H.host w = H'.host w := fun w hw =>
    (upd_host_ne H y (ne_of_mem_erase hw)).symm
  have hTT : H.SimDB Γ' (L.erase z) = H'.SimDB Γ' (L.erase z) := simDB_congr hGT hagree
  obtain ⟨hx1, hx2⟩ := H.split hG hz
  obtain ⟨hy1, hy2⟩ := H'.split hG' hz
  rw [← hTT, upd_host_self] at hy1 hy2
  set T := H.SimDB Γ' (L.erase z)
  set Zx := (Γ.filter fun C => z ∈ clauseVars C).image H.sc
  have hren : (Γ.filter fun C => z ∈ clauseVars C).image H'.sc = Zx.image (ren x y) := by
    rw [image_image]
    refine image_congr fun C hC => ?_
    obtain ⟨hCΓ, hzC⟩ := mem_filter.mp (mem_coe.mp hC)
    have hfine : ∀ v ∈ clauseVars C, (H.sv v = x ↔ v = z) ∧ (v ≠ z → H'.sv v = H.sv v) := by
      intro v hv
      by_cases hn : v.val < n
      · refine ⟨⟨fun he => ?_, fun he => absurd (he ▸ hn) (by have := hG.big z hz; omega)⟩,
          fun _ => by unfold sv; rw [dif_pos hn, dif_pos hn]⟩
        exfalso
        have : v = H.bv (H.host z) := by rw [← H.sv_base hn, he]
        exact (hG.indep z hz C hCΓ (this ▸ hv) z hzC).1 hz
      · have hvL := hG.ext C hCΓ v hv (by omega)
        refine ⟨⟨fun he => ?_, fun he => by rw [he, H.sv_ext (hG.big z hz)]⟩, fun hne => ?_⟩
        · rw [H.sv_ext (by omega)] at he; exact hG.inj v hvL z hz he
        · rw [H'.sv_ext (by omega), H.sv_ext (by omega)]; exact upd_host_ne H y hne
    change H'.sc C = ren x y (H.sc C)
    unfold sc ren
    rw [image_image]
    refine image_congr fun l hl => ?_
    have hl' := fst_mem_clauseVars (mem_coe.mp hl)
    obtain ⟨h1, h2⟩ := hfine l.1 hl'
    show H'.sl l = (fun l : Lit n => if l.1 = x then (y, l.2) else l) (H.sl l)
    dsimp only
    by_cases hc : (H.sl l).1 = x
    · rw [if_pos hc]
      have hlz : l.1 = z := h1.mp hc
      exact Prod.ext (by
        change H'.sv l.1 = y
        rw [hlz, H'.sv_ext (hG.big z hz), hH', upd_host_self]) rfl
    · rw [if_neg hc]
      exact Prod.ext (h2 (fun e => hc (h1.mpr e))) rfl
  have hind : ∀ D ∈ T, x ∈ clauseVars D → y ∉ clauseVars D := by
    intro D hD hxD hyD
    have hD' : D ∈ H.Xz Γ z := by rw [← hx1]; exact mem_xcl.mpr ⟨hD, hxD⟩
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD'
    obtain ⟨hCΓ, hCx⟩ := H.mem_hostCl.mp hC
    obtain ⟨v, hv, hsv⟩ := H.vars_sc.mp hyD
    by_cases hn : v.val < n
    · have : v = H.bv y := by rw [← H.sv_base hn, hsv]
      exact (hy.2 C hCΓ (this ▸ hv) _ hCx).2 z hz rfl
    · exact (hG.indep z hz C hCΓ hCx v hv).1 (hG.ext C hCΓ v hv (by omega))
  have hTt : ∀ D ∈ T, ¬ Taut D := H.simDB_taut hGT
  have hZsub : Zx ⊆ H.SimDB Γ L := fun D hD => by
    rw [hx2]; exact mem_union_right _ hD
  have hZt : ∀ D ∈ Zx, ¬ Taut D := fun D hD => H.simDB_taut hG D (hZsub hD)
  have hZy : ∀ D ∈ Zx, y ∉ clauseVars D := by
    intro D hD hyD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    obtain ⟨hCΓ, hzC⟩ := mem_filter.mp hC
    obtain ⟨v, hv, hsv⟩ := H.vars_sc.mp hyD
    by_cases hn : v.val < n
    · have : v = H.bv y := by rw [← H.sv_base hn, hsv]
      exact (hy.2 C hCΓ (this ▸ hv) z hzC).1 hz
    · have hvL := hG.ext C hCΓ v hv (by omega)
      rw [H.sv_ext (by omega)] at hsv
      exact hy.1 v hvL hsv
  obtain ⟨k, hk, hr⟩ := reach_swap (F := F) hocc T Zx x y hxy hind hTt hZy hZt
  refine ⟨⟨k, ?_, by rw [hx2, hy2, hren]; exact hr⟩, hG'⟩
  have c1 : (xcl T y).card ≤ Γ.card := by rw [hy1]; exact H'.card_Xz_le Γ z
  have c2 : (xcl T x).card ≤ Γ.card := by rw [hx1]; exact H.card_Xz_le Γ z
  have c3 : Zx.card ≤ Γ.card := card_image_le.trans (card_filter_le _ _)
  have m1 := Nat.mul_le_mul c1 c1
  have m2 := Nat.mul_le_mul c2 c2
  unfold evCost
  omega

/-- An admissible argument of an extension hosted on `x`: a base name other than `x` and the
live hosts, or a live extension name. -/
def ArgOk (L : Finset (Fin N)) (x : Fin n) (v : Fin N) : Prop :=
  (v.val < n ∧ v ≠ H.bv x ∧ ∀ z ∈ L, v ≠ H.bv (H.host z)) ∨ v ∈ L

end Host

open Hosting.Host in
/-- **A hosted ER run with rehosting.** The state is the database `Γ`, the live extension names
`L` and the current host map `host`. Events: textbook `line` avoiding the live hosts; `ext z a c x`
(textbook extension, hosted on a clear base `x`, arguments admissible); `rehost z y` (a live `z`
moves to a clear base `y`); `retire z`; `del C` (avoiding the live hosts). -/
inductive RRun (le : n ≤ N) (Γ₀ : CNF N) : CNF N → Finset (Fin N) → (Fin N → Fin n) → ℕ → Prop
  | start (host : Fin N → Fin n) : RRun le Γ₀ Γ₀ ∅ host 0
  | line {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ} {B₀ B₁ : Clause N}
      {p : Lit N} : RRun le Γ₀ Γ L host s → B₀ ∈ Γ → B₁ ∈ Γ → p ∈ B₀ → p.neg ∈ B₁ →
      ¬ Taut (B₀.erase p ∪ B₁.erase p.neg) →
      (∀ z ∈ L, Fin.castLE le (host z) ∉ clauseVars (B₀.erase p ∪ B₁.erase p.neg)) →
      RRun le Γ₀ (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L host (s + 1)
  | ext {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ} (z : Fin N) (a c : Lit N)
      (x : Fin n) : RRun le Γ₀ Γ L host s → n ≤ z.val → z ∉ L → (∀ C ∈ Γ, z ∉ clauseVars C) →
      a.1 ≠ z → c.1 ≠ z → a ≠ c.neg → Clear ⟨le, host⟩ Γ L x →
      ArgOk ⟨le, host⟩ L x a.1 → ArgOk ⟨le, host⟩ L x c.1 →
      RRun le Γ₀ (Γ ∪ extCl z a c) (insert z L) (Function.update host z x) (s + 1)
  | rehost {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ} (z : Fin N)
      (y : Fin n) : RRun le Γ₀ Γ L host s → z ∈ L → Clear ⟨le, host⟩ Γ L y →
      RRun le Γ₀ Γ L (Function.update host z y) (s + 1)
  | retire {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ} (z : Fin N) :
      RRun le Γ₀ Γ L host s → z ∈ L →
      RRun le Γ₀ (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) host (s + 1)
  | del {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ} (C : Clause N) :
      RRun le Γ₀ Γ L host s → C ∈ Γ → (∀ z ∈ L, Fin.castLE le (host z) ∉ clauseVars C) →
      RRun le Γ₀ (Γ.erase C) L host (s + 1)

namespace Host

/-- **Extension on a chosen clear host**: `sim_ext` for the host map updated at `z`. -/
theorem sim_ext_at (H : Host n N) {F : CNF n} (hocc : ∀ x, Occurs F x) {Γ : CNF N}
    {L : Finset (Fin N)} (hG : H.Good Γ L) (z : Fin N) (a c : Lit N) (x : Fin n)
    (hz : n ≤ z.val) (hzL : z ∉ L) (hzΓ : ∀ C ∈ Γ, z ∉ clauseVars C) (ha : a.1 ≠ z)
    (hc : c.1 ≠ z) (hac : a ≠ c.neg) (hx : H.Clear Γ L x) (oka : H.ArgOk L x a.1)
    (okc : H.ArgOk L x c.1) :
    (∃ k ≤ evCost Γ.card, Reach F (H.SimDB Γ L) ((H.upd z x).SimDB (Γ ∪ extCl z a c)
      (insert z L)) k) ∧ (H.upd z x).Good (Γ ∪ extCl z a c) (insert z L) := by
  set H₁ := H.upd z x
  have hag : ∀ w ∈ L, H.host w = H₁.host w := fun w hw =>
    (upd_host_ne H x (by rintro rfl; exact hzL hw)).symm
  have hG₁ : H₁.Good Γ L := good_congr hag hG
  have hdb : H.SimDB Γ L = H₁.SimDB Γ L := simDB_congr hG hag
  have hx1 : H₁.host z = x := upd_host_self H z x
  have hb : ∀ w, H₁.bv w = H.bv w := fun _ => rfl
  have cv : ∀ v, H.ArgOk L x v → H₁.OkArg L z v := by
    rintro v (⟨h1, h2, h3⟩ | h)
    · refine .inl ⟨h1, by rw [hx1, hb]; exact h2, fun w hw => ?_⟩
      rw [← hag w hw, hb]; exact h3 w hw
    · exact .inr h
  rw [hdb]
  refine H₁.sim_ext hocc hG₁ z a c hz hzL hzΓ ha hc hac (fun w hw => ?_) (cv _ oka) (cv _ okc)
    (fun C hC hxC v hv => ?_)
  · rw [← hag w hw, hx1]; exact hx.1 w hw
  · rw [hx1, hb] at hxC
    obtain ⟨h1, h2⟩ := hx.2 C hC hxC v hv
    exact ⟨h1, fun w hw => by rw [hb, ← hag w hw]; exact h2 w hw⟩

/-- **The simulation with rehosting.** Along a hosted run with rehosting of `s` events from
`Γ₀` (with the invariant at the start), DRAT⁻ reaches the simulated database from that of `Γ₀`
in at most `2s · evCost (|Γ₀| + 3s)` steps. -/
theorem rrun_sim {F : CNF n} (hocc : ∀ x, Occurs F x) (H₀ : Host n N) {Γ₀ : CNF N}
    (h0 : H₀.Good Γ₀ ∅) {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ}
    (h : RRun H₀.le Γ₀ Γ L host s) :
    (⟨H₀.le, host⟩ : Host n N).Good Γ L ∧ Γ.card ≤ Γ₀.card + 3 * s ∧
      ∃ k ≤ 2 * s * evCost (Γ₀.card + 3 * s),
        Reach F (H₀.SimDB Γ₀ ∅) ((⟨H₀.le, host⟩ : Host n N).SimDB Γ L) k := by
  have step : ∀ {s k j c : ℕ}, k ≤ 2 * s * evCost (Γ₀.card + 3 * s) → j ≤ 2 * evCost c →
      c ≤ Γ₀.card + 3 * (s + 1) → k + j ≤ 2 * (s + 1) * evCost (Γ₀.card + 3 * (s + 1)) := by
    intro s k j c hk hj hc
    have m := evCost_mono (show Γ₀.card + 3 * s ≤ Γ₀.card + 3 * (s + 1) by omega)
    have m2 := evCost_mono hc
    have := Nat.mul_le_mul_left (2 * s) m
    rw [show 2 * (s + 1) * evCost (Γ₀.card + 3 * (s + 1)) =
      2 * s * evCost (Γ₀.card + 3 * (s + 1)) + 2 * evCost (Γ₀.card + 3 * (s + 1)) by ring]
    omega
  have one : ∀ c, 1 ≤ 2 * evCost c := fun c => by unfold evCost; omega
  induction h with
  | start host =>
    have hag : ∀ z ∈ (∅ : Finset (Fin N)), H₀.host z = host z := by simp
    exact ⟨good_congr hag h0, by omega, 0, Nat.zero_le _, (simDB_congr (H' := ⟨H₀.le, host⟩) h0
        hag) ▸ Reach.refl⟩
  | @line Γ L host s B₀ B₁ p _ h₀ h₁ hp hq ht hA ih =>
    obtain ⟨hG, hc, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := sim_line ⟨H₀.le, host⟩ hocc hG h₀ h₁ hp hq ht hA
    exact ⟨hG', (card_insert_le _ _).trans (by omega), k + j,
      step hk (hj.trans (one Γ.card)) (by omega), hr.trans hr'⟩
  | @ext Γ L host s z a c x _ hz hzL hzΓ ha hc hac hx oka okc ih =>
    obtain ⟨hG, hcard, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := sim_ext_at ⟨H₀.le, host⟩ hocc hG z a c x hz hzL hzΓ ha hc hac
      hx oka okc
    have hc3 : (extCl z a c).card ≤ 3 := by
      unfold extCl
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (by rw [card_singleton])))
    refine ⟨hG', (card_union_le _ _).trans (by omega), k + j,
      step (c := Γ.card) hk (hj.trans (by omega)) (by omega), hr.trans hr'⟩
  | @rehost Γ L host s z y _ hz hy ih =>
    obtain ⟨hG, hcard, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := sim_rehost ⟨H₀.le, host⟩ hocc hG hz hy
    exact ⟨hG', by omega, k + j, step hk hj (by omega), hr.trans hr'⟩
  | @retire Γ L host s z _ hz ih =>
    obtain ⟨hG, hcard, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := sim_retire ⟨H₀.le, host⟩ hocc hG z hz
    exact ⟨hG', (card_filter_le _ _).trans (by omega), k + j,
      step (c := Γ.card) hk (hj.trans (by omega)) (by omega), hr.trans hr'⟩
  | @del Γ L host s C _ hC hA ih =>
    obtain ⟨hG, hcard, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := sim_del (F := F) ⟨H₀.le, host⟩ hG C hC hA
    exact ⟨hG', (card_erase_le).trans (by omega), k + j,
      step hk (hj.trans (one Γ.card)) (by omega), hr.trans hr'⟩

/-- **Hosting theorem with rehosting.** A hosted ER refutation of `F` with rehosting and `s`
events gives a DRAT⁻ refutation of `F`, on its own `n` variables, with at most
`2s · ((|F| + 3s)² + 3(|F| + 3s) + 3)` steps. -/
theorem rehosted_dratMinus {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    (le : n ≤ N) {Γ : CNF N} {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ}
    (h : RRun le (embed le F) Γ L host s) (he : (∅ : Clause N) ∈ Γ) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ 2 * s * evCost (F.card + 3 * s) := by
  set H₀ : Host n N := ⟨le, host⟩
  obtain ⟨_, _, k, hk, hr⟩ := rrun_sim hocc H₀ (H₀.good_embed hF) h
  rw [H₀.simDB_embed] at hr
  have hmem : (∅ : Clause n) ∈ (⟨le, host⟩ : Host n N).SimDB Γ L := by
    unfold SimDB
    refine mem_union_left _ (mem_image.mpr ⟨∅, mem_filter.mpr ⟨he, fun ⟨z, _, hz⟩ => ?_⟩, ?_⟩)
    · simp [clauseVars] at hz
    · simp [sc]
  obtain ⟨E, hE, hlen⟩ := hr.dRefutes hmem
  refine ⟨E, hE, hlen ▸ hk.trans (Nat.mul_le_mul_left _ (evCost_mono ?_))⟩
  have : (embed le F).card ≤ F.card := card_image_le
  omega

/-- Along a run with rehosting (from a start satisfying the invariant), the invariant holds. -/
theorem rrun_good (H₀ : Host n N) {Γ₀ : CNF N} (h0 : H₀.Good Γ₀ ∅) {Γ : CNF N}
    {L : Finset (Fin N)} {host : Fin N → Fin n} {s : ℕ} (h : RRun H₀.le Γ₀ Γ L host s) :
    (⟨H₀.le, host⟩ : Host n N).Good Γ L :=
  (rrun_sim (F := Redundancy.full n) (fun x => ⟨{(x, true)}, mem_image.mpr ⟨x, mem_univ _, rfl⟩,
    true, mem_singleton_self _⟩) H₀ h0 h).1

end Host

end Hosting

end Redundancy
