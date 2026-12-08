import Redundancy.OtherSystems.ParityER
import Redundancy.Systems.SubstitutionRedundancy

/-!
# Small contradictory subsystems

An unsatisfiable parity system on `n` variables has a contradictory subsystem of at most `n + 1`
equations, which gives extended resolution refutations of size `O(n²)`. Serves Proposition 11(a).
-/

namespace Redundancy

section SmallSubsystem

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row of equation `u` in `𝔽₂^{n+1}`: the indicator of its three variables, and its
right-hand side in the extra coordinate `none`. -/
def ParityBoard.qAugRow (T : ParityBoard n ι) (u : ι) : Option (Fin n) → ZMod 2 :=
  fun o => o.elim (T.rhs u) fun x => if T.Reads u x then 1 else 0

/-- **A weighted sum that reads `0 = 1`.** The weights `y` add the rows up to zero on every
variable and to one on the right-hand side. -/
def ParityBoard.QContradicts (T : ParityBoard n ι) (y : ι → ZMod 2) : Prop :=
  ∀ o : Option (Fin n), ∑ u, y u * T.qAugRow u o = o.elim 1 fun _ => 0

omit [DecidableEq ι] in
/-- A weighted contradiction gives a contradictory subsystem in the sense . -/
theorem ParityBoard.QContradicts.sub {T : ParityBoard n ι} {y : ι → ZMod 2}
    (h : T.QContradicts y) :
    (∀ x, Even ((T.sub fun u => y u = 1).readers x).card) ∧
      Odd (T.sub fun u => y u = 1).oddVertices.card := by
  refine ⟨fun x => ?_, ?_⟩
  · have hx := h (some x)
    simp only [ParityBoard.qAugRow, Option.elim_some] at hx
    rw [zmod2_sum_mul_eq_sum_subtype y (fun u => if T.Reads u x then 1 else 0)] at hx
    rw [← ZMod.natCast_eq_zero_iff_even, ← hx, ParityBoard.readers, ← zmod2_sum_ite_eq_card]
    rfl
  · have h0 := h none
    simp only [ParityBoard.qAugRow, Option.elim_none] at h0
    rw [zmod2_sum_mul_eq_sum_subtype y T.rhs] at h0
    have hc : ((T.sub fun u => y u = 1).oddVertices.card : ZMod 2) =
        ∑ u : {u // y u = 1}, T.rhs u.1 := by
      rw [ParityBoard.oddVertices, ← zmod2_sum_ite_eq_card]
      rfl
    rw [← hc] at h0
    rcases Nat.even_or_odd (T.sub fun u => y u = 1).oddVertices.card with he | ho
    · rw [(ZMod.natCast_eq_zero_iff_even).mpr he] at h0
      exact absurd h0 (by decide)
    · exact ho

omit [DecidableEq ι] in
/-- The contradictory subsystem, as a weighted contradiction. -/
theorem ParityBoard.exists_qContradicts (T : ParityBoard n ι)
    (h : FullCoverBlockers T.blockers) : ∃ y : ι → ZMod 2, T.QContradicts y := by
  classical
  obtain ⟨y, hev, hodd⟩ := T.exists_contradictory_subsystem h
  refine ⟨y, fun o => ?_⟩
  cases o with
  | none =>
    simp only [ParityBoard.qAugRow, Option.elim_none]
    rw [zmod2_sum_mul_eq_sum_subtype y T.rhs]
    have hc : ((T.sub fun u => y u = 1).oddVertices.card : ZMod 2) =
        ∑ u : {u // y u = 1}, T.rhs u.1 := by
      rw [ParityBoard.oddVertices, ← zmod2_sum_ite_eq_card]
      rfl
    rw [← hc]
    exact (ZMod.natCast_eq_one_iff_odd).mpr hodd
  | some x =>
    simp only [ParityBoard.qAugRow, Option.elim_some]
    rw [zmod2_sum_mul_eq_sum_subtype y (fun u => if T.Reads u x then 1 else 0)]
    have hc : (((T.sub fun u => y u = 1).readers x).card : ZMod 2) =
        ∑ u : {u // y u = 1}, (if T.Reads u.1 x then 1 else 0 : ZMod 2) := by
      rw [ParityBoard.readers, ← zmod2_sum_ite_eq_card]
      rfl
    rw [← hc]
    exact (ZMod.natCast_eq_zero_iff_even).mpr (hev x)

omit [DecidableEq ι] in
/-- Weights supported inside `{y = 1}` sum over that subtype. -/
theorem zmod2_sum_mul_eq_sum_subtype_of_supportQ (y y' c : ι → ZMod 2)
    (hy : ∀ u, y u ≠ 1 → y' u = 0) :
    ∑ u, y' u * c u = ∑ u : {u // y u = 1}, y' u.1 * c u.1 := by
  have h1 : ∑ u, y' u * c u = ∑ u ∈ Finset.univ.filter (fun u => y u = 1), y' u * c u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : y u = 1
    · simp [h]
    · simp [h, hy u h]
  rw [h1]
  exact Finset.sum_subtype _ (fun u => by simp) _

omit [DecidableEq ι] in
/-- **Shrinking step.** A weighted contradiction on more than `n + 1` equations can be replaced
by one on strictly fewer. -/
theorem ParityBoard.QContradicts.exists_smaller {T : ParityBoard n ι} {y : ι → ZMod 2}
    (h : T.QContradicts y) (hbig : n + 1 < Fintype.card {u // y u = 1}) :
    ∃ y' : ι → ZMod 2, T.QContradicts y' ∧
      Fintype.card {u // y' u = 1} < Fintype.card {u // y u = 1} := by
  classical
  have hrank : Module.finrank (ZMod 2) (Option (Fin n) → ZMod 2) = n + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]
  have hnot : ¬ LinearIndependent (ZMod 2) fun u : {u // y u = 1} => T.qAugRow u.1 := by
    intro hli
    have := hli.fintype_card_le_finrank
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  let y' : ι → ZMod 2 := fun u => if hu : y u = 1 then 1 + g ⟨u, hu⟩ else 0
  have hy' : ∀ u, y u ≠ 1 → y' u = 0 := fun u hu => dif_neg hu
  have hy'sub : ∀ u : {u // y u = 1}, y' u.1 = 1 + g u := fun u => dif_pos u.2
  refine ⟨y', fun o => ?_, ?_⟩
  · rw [zmod2_sum_mul_eq_sum_subtype_of_supportQ y y' _ hy']
    have hgo : ∑ u : {u // y u = 1}, g u * T.qAugRow u.1 o = 0 := by
      have := congrFun hg o
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hyo := h o
    rw [zmod2_sum_mul_eq_sum_subtype y] at hyo
    simp_rw [hy'sub, add_mul, one_mul]
    rw [Finset.sum_add_distrib, hgo, add_zero, hyo]
  · have hsub : (Finset.univ.filter fun u => y' u = 1) ⊂ Finset.univ.filter fun u => y u = 1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hne
        rw [hy' u hne] at hu
        exact absurd hu.2 (by decide)
      · have hmem : i₀.1 ∈ Finset.univ.filter fun u => y' u = 1 := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀.2⟩
        have h1 := (Finset.mem_filter.mp hmem).2
        rw [hy'sub i₀] at h1
        rcases h01 (g i₀) with h0 | h0
        · exact hi₀ h0
        · rw [h0] at h1
          exact absurd h1 (by decide)
    have := Finset.card_lt_card hsub
    rwa [← Fintype.card_subtype, ← Fintype.card_subtype] at this

omit [DecidableEq ι] in
/-- **A contradictory subsystem with at most `n + 1` equations.** If the blankets of a parity
system on `n` variables cover the cube, there are weights `y : ι → 𝔽₂`, with at most `n + 1`
equations of weight one, such that the subsystem of those equations reads every variable an even
number of times and has an odd number of equations asking for an odd sum. -/
theorem ParityBoard.exists_small_contradictory_subsystemQ (T : ParityBoard n ι)
    (h : FullCoverBlockers T.blockers) :
    ∃ y : ι → ZMod 2, Fintype.card {u // y u = 1} ≤ n + 1 ∧
      (∀ x, Even ((T.sub fun u => y u = 1).readers x).card) ∧
      Odd (T.sub fun u => y u = 1).oddVertices.card := by
  classical
  have hex : ∃ k, ∃ y : ι → ZMod 2, T.QContradicts y ∧ Fintype.card {u // y u = 1} = k := by
    obtain ⟨y, hy⟩ := T.exists_qContradicts h
    exact ⟨_, y, hy, rfl⟩
  obtain ⟨y, hy, hk⟩ := Nat.find_spec hex
  refine ⟨y, ?_, hy.sub⟩
  by_contra hbig
  obtain ⟨y', hy', hlt⟩ := hy.exists_smaller (by omega)
  exact Nat.find_min hex (hk ▸ hlt) ⟨y', hy', rfl⟩

omit [DecidableEq ι] in
/-- **ER refutes every unsatisfiable parity system in `O(n²)` lines, whatever the number of
equations.** As `ParityBoard.exists_erRefutation_of_fullCover`, run on a contradictory
subsystem of at most `n + 1` equations: at most `(n + 2)(n + 1)` new variables and
`612 (n + 2)(n + 1)` lines. -/
theorem ParityBoard.exists_erRefutation_quadraticQ (T : ParityBoard n ι)
    (h : FullCoverBlockers T.blockers) :
    ∃ (N : ℕ) (hN : n ≤ N) (L : List (FaceERStep N)),
      FaceERRefutes ((T.blockers.image Blocker.toPattern).image (Pattern.lift (cubeEmb hN))) L ∧
        erExtCount L ≤ (n + 2) * (n + 1) ∧
        faceERSize L ≤ 612 * ((n + 2) * (n + 1)) := by
  obtain ⟨y, hcard, hev, hodd⟩ := T.exists_small_contradictory_subsystemQ h
  set T' := T.sub fun u => y u = 1
  have hF : T'.erBoard ⊆
      (T.blockers.image Blocker.toPattern).image
        (Pattern.lift (cubeEmb (le_tseitinERDim n (Fintype.card {u // y u = 1})))) :=
    Finset.image_subset_image (Finset.image_subset_image (T.sub_blockers_subset _))
  have hFs : ∀ P ∈ (T.blockers.image Blocker.toPattern).image
      (Pattern.lift (cubeEmb (le_tseitinERDim n (Fintype.card {u // y u = 1})))),
      ∀ i ∈ P.support, i.val < n := by
    intro P hP i hi
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨z, -, rfl⟩ := Pattern.exists_of_mem_support_lift hi
    exact z.isLt
  obtain ⟨L, hL, hk, hs⟩ := T'.exists_erRefutation_of_superset
    (fun _ hj => (T'.erC_card_eq_false_iff hj).mpr (hev _)) hodd hF hFs
  have hm : (Fintype.card {u // y u = 1} + 1) * (n + 1) ≤ (n + 2) * (n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨_, le_tseitinERDim n (Fintype.card {u // y u = 1}), L, hL, hk ▸ hm,
    hs.trans (Nat.mul_le_mul_left _ hm)⟩

omit [DecidableEq ι] in
/-- **Encoding glue.** The faces refuted by PR⁻/SR⁻ (`NearAutomorphism.board`) are the faces of the
blankets `T.blockers` refuted by ER. -/
theorem board_eq_image_blockersQ (T : ParityBoard n ι) :
    NearAutomorphism.board T = T.blockers.image Blocker.toPattern := by
  classical
  ext P
  simp only [NearAutomorphism.board, List.mem_toFinset, List.mem_map, Finset.mem_image,
    ← T.blockerList_toFinset]

omit [DecidableEq ι] in
/-- **The ER side, in the encoding of the PR⁻ side.** If the faces `NearAutomorphism.board T` cover
the
cube (for instance by an odd dependency), then, placed in a larger cube, they have an ER
refutation of at most `612 (n + 2)(n + 1)` lines. -/
theorem parityBoard_er_quadraticQ (T : ParityBoard n ι) (h : FullCoverBlockers T.blockers) :
    ∃ (N : ℕ) (hN : n ≤ N) (L : List (FaceERStep N)),
      FaceERRefutes ((NearAutomorphism.board T).image (Pattern.lift (cubeEmb hN))) L ∧
        faceERSize L ≤ 612 * ((n + 2) * (n + 1)) := by
  obtain ⟨N, hN, L, hL, -, hs⟩ := T.exists_erRefutation_quadraticQ h
  exact ⟨N, hN, L, board_eq_image_blockersQ T ▸ hL, hs⟩

end SmallSubsystem

end Redundancy
