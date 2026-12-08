import Redundancy.Foundations.Resolution

/-!
# Extended resolution refutes parity systems

Every unsatisfiable parity system has a polynomial extended resolution refutation, by Gaussian
elimination. Serves Proposition 11(a).
-/

namespace Redundancy

section ParityER

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The run from a larger starting family -/

omit [DecidableEq ι] in
/-- **Phase one from a larger family.** As `ParityBoard.exists_erBase`, starting from any family
`F` that contains the placed system and uses only the first `n` variables. -/
theorem ParityBoard.exists_erBase_of_superset (T : ParityBoard n ι) (hn : 0 < n)
    {F : Finset (Pattern (tseitinERDim n (Fintype.card ι)))} (hF : T.erBoard ⊆ F)
    (hFs : ∀ P ∈ F, ∀ i ∈ P.support, i.val < n) :
    ∃ G, ERReach F ((Fintype.card ι + 1) * (n + 1))
      (4 * ((Fintype.card ι + 1) * (n + 1))) G ∧ T.ERBase G := by
  have _hn := hn
  obtain ⟨G, hr, -, hdefs⟩ := ERReach.define_many (G := F) n T.erGate hFs
    ((Fintype.card ι + 1) * (n + 1)) le_rfl
    (by
      intro m _
      have hdm := Nat.div_add_mod' m (n + 1)
      have hml := Nat.mod_le m (n + 1)
      by_cases h0 : m % (n + 1) = 0
      · have h1 := erSw_val_le n (Fintype.card ι) 0
        rw [ParityBoard.erGate, if_pos h0]
        refine ⟨?_, ?_⟩ <;> dsimp only <;> omega
      · have h1 : (erTs n (Fintype.card ι) (m / (n + 1)) (m % (n + 1) - 1)).val ≤
            n + (m / (n + 1) * (n + 1) + (m % (n + 1) - 1)) := erSw_val_le _ _ _
        have h2 := erSw_val_le n (Fintype.card ι) (m % (n + 1) - 1)
        rw [ParityBoard.erGate, if_neg h0]
        refine ⟨?_, ?_⟩ <;> dsimp only <;> omega)
  have hlt : ∀ k ≤ Fintype.card ι, ∀ j ≤ n,
      k * (n + 1) + j < (Fintype.card ι + 1) * (n + 1) := by
    intro k hk j hj
    have := Nat.mul_le_mul_right (n + 1) hk
    rw [Nat.succ_mul]
    omega
  refine ⟨G, hr, ⟨fun u w hw => ?_, fun k hk => ?_, fun k hk j hj => ?_⟩⟩
  · obtain ⟨P, hP, hh⟩ := T.erBoard_board u w hw
    exact ⟨P, hr.subset (hF hP), hh⟩
  · have h := hdefs (k * (n + 1) + 0) (hlt k hk 0 (Nat.zero_le n))
    rw [T.erGate_zero k] at h
    rw [erTs_eq n (Fintype.card ι) k 0 (by
      have := hlt k hk 0 (Nat.zero_le n)
      unfold tseitinERDim
      omega)]
    exact h
  · have h := hdefs (k * (n + 1) + (j + 1)) (hlt k hk (j + 1) hj)
    rw [T.erGate_succ k hj] at h
    rw [erTs_eq n (Fintype.card ι) k (j + 1) (by
      have := hlt k hk (j + 1) hj
      unfold tseitinERDim
      omega)]
    exact h

omit [DecidableEq ι] in
/-- **The run on a contradictory system.** If every variable is counted an even number of times in
the sum of all equations (`erC (card ι) j = false`) and the total charge is odd, then from any
family `F` containing the placed system and using only the first `n` variables, extended
resolution writes down the whole cube, defining `(m + 1)(n + 1)` variables in at most
`612 (m + 1)(n + 1)` lines (`m` the number of equations). This is the run with the
Tseitin hypothesis replaced by the only consequence of it the run uses. -/
theorem ParityBoard.exists_erRefutation_of_superset (T : ParityBoard n ι)
    (hC : ∀ j < n, T.erC (Fintype.card ι) j = false) (hodd : Odd T.oddVertices.card)
    {F : Finset (Pattern (tseitinERDim n (Fintype.card ι)))} (hF : T.erBoard ⊆ F)
    (hFs : ∀ P ∈ F, ∀ i ∈ P.support, i.val < n) :
    ∃ L : List (FaceERStep (tseitinERDim n (Fintype.card ι))), FaceERRefutes F L ∧
      erExtCount L = (Fintype.card ι + 1) * (n + 1) ∧
      faceERSize L ≤ 612 * ((Fintype.card ι + 1) * (n + 1)) := by
  obtain ⟨u, -⟩ := Finset.card_pos.mp hodd.pos
  have hn : 0 < n := (T.i u).pos
  obtain ⟨G₀, hr₀, hB⟩ := T.exists_erBase_of_superset hn hF hFs
  obtain ⟨G₁, hr₁, hK₁⟩ := hB.parityChain (Fintype.card ι) le_rfl
  obtain ⟨G₂, hr₂, hK₂⟩ := (hB.mono hr₁.subset).zeroChain le_rfl hC n le_rfl
  have hP1 := hK₂ (fun _ => true) (by simp)
  have hP0 := hK₁.mono hr₂.subset (fun _ => false) (by rw [T.erP_card hodd]; rfl)
  have hstep : FamilySieveStep G₂ (Pattern.empty (tseitinERDim n (Fintype.card ι))) :=
    Or.inr ⟨erTs n (Fintype.card ι) (Fintype.card ι) n, _, hP0, _, hP1,
      fun v hv => (Pattern.slice_covers_iff _ _ _).mpr fun i hi => by
        rw [Finset.mem_singleton.mp hi]; exact hv.2,
      fun v hv => (Pattern.slice_covers_iff _ _ _).mpr fun i hi => by
        rw [Finset.mem_singleton.mp hi]; exact hv.2⟩
  obtain ⟨L, hL, hk, hs⟩ := (((hr₀.trans hr₁).trans hr₂).trans
    (ERReach.sieve hstep)).exists_refutation (Finset.mem_insert_self _ _)
  refine ⟨L, hL, by simpa using hk, hs.trans ?_⟩
  have e1 : (Fintype.card ι + 1) * (n + 1) = Fintype.card ι * (n + 1) + (n + 1) := by ring
  have e2 : Fintype.card ι * (512 * (n + 1) + 64) =
      512 * (Fintype.card ι * (n + 1)) + 64 * Fintype.card ι := by ring
  have h1 : Fintype.card ι ≤ Fintype.card ι * (n + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  omega

omit [DecidableEq ι] in
/-- `erC (card ι) j` is the parity of the number of equations reading the variable `j`. -/
theorem ParityBoard.erC_card_eq_false_iff (T : ParityBoard n ι) {j : ℕ} (hj : j < n) :
    T.erC (Fintype.card ι) j = false ↔ Even (T.readers ⟨j, hj⟩).card := by
  unfold ParityBoard.erC
  rw [erPrefixCount_card]
  have hset : (Finset.univ.filter fun u : ι =>
      j = (T.i u).val ∨ j = (T.j u).val ∨ j = (T.k u).val) = T.readers ⟨j, hj⟩ := by
    ext u
    simp [ParityBoard.readers, ParityBoard.Reads, Fin.ext_iff]
  rw [hset, decide_eq_false_iff_not, ← Nat.odd_iff, Nat.not_odd_iff_even]

/-! ### Linear algebra: an unsatisfiable system contains a contradictory subsystem -/

/-- The left-hand side of the system as a linear map over `𝔽₂`. -/
def ParityBoard.lhsMap (T : ParityBoard n ι) : (Fin n → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun v u := v (T.i u) + v (T.j u) + v (T.k u)
  map_add' v w := by
    funext u
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The right-hand side: `1` for the equations asking for an odd sum. -/
def ParityBoard.rhs (T : ParityBoard n ι) : ι → ZMod 2 :=
  fun u => if T.charge u = false then 1 else 0

omit [DecidableEq ι] in
/-- An `𝔽₂` solution of the system gives a corner that no blanket covers. -/
theorem ParityBoard.not_fullCover_of_solution (T : ParityBoard n ι) (v : Fin n → ZMod 2)
    (hv : T.lhsMap v = T.rhs) : ¬ FullCoverBlockers T.blockers := by
  intro hcov
  obtain ⟨B, hB, hBc⟩ := hcov fun x => decide (v x = 1)
  obtain ⟨u, -, hBu⟩ := Finset.mem_biUnion.mp hB
  have key : ∀ a b c : ZMod 2, ∀ ch : Bool, a + b + c = (if ch = false then 1 else 0) →
      ((decide (a = 1) ^^ decide (b = 1)) ^^ decide (c = 1)) = !ch := by decide
  have hu := congrFun hv u
  have hsat := key _ _ _ _ hu
  exact (T.avoids_group_iff u _).mpr hsat B hBu hBc

omit [DecidableEq ι] in
/-- A `0`/`1` weighted sum over `𝔽₂` is a sum over the support of the weights. -/
theorem zmod2_sum_mul_eq_sum_subtype (y c : ι → ZMod 2) :
    ∑ u, y u * c u = ∑ u : {u // y u = 1}, c u.1 := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h1 : ∑ u, y u * c u = ∑ u ∈ Finset.univ.filter (fun u => y u = 1), c u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases h01 (y u) with h | h <;> simp [h]
  rw [h1]
  exact Finset.sum_subtype _ (fun u => by simp) _

theorem zmod2_sum_ite_eq_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a, (if p a then 1 else 0 : ZMod 2)) = ((Finset.univ.filter p).card : ZMod 2) := by
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **The subsystem of the equations with `y u = 1`.** -/
def ParityBoard.sub (T : ParityBoard n ι) (p : ι → Prop) : ParityBoard n {u // p u} where
  i u := T.i u.1
  j u := T.j u.1
  k u := T.k u.1
  hij u := T.hij u.1
  hik u := T.hik u.1
  hjk u := T.hjk u.1
  charge u := T.charge u.1

omit [Fintype ι] [DecidableEq ι] in
theorem ParityBoard.sub_blockers_subset (T : ParityBoard n ι) [Fintype ι] (p : ι → Prop)
    [DecidablePred p] : (T.sub p).blockers ⊆ T.blockers := by
  intro B hB
  obtain ⟨u, -, hBu⟩ := Finset.mem_biUnion.mp hB
  exact Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_univ _, hBu⟩

/-- **An unsatisfiable parity system contains a contradictory subsystem.** If the blankets of a
parity system cover the cube, there are weights `y : ι → 𝔽₂` such that the subsystem of the
equations with `y u = 1` reads every variable an even number of times and has an odd number of
equations asking for an odd sum: those equations add up to `0 = 1`. -/
theorem ParityBoard.exists_contradictory_subsystem (T : ParityBoard n ι)
    (h : FullCoverBlockers T.blockers) :
    ∃ y : ι → ZMod 2, (∀ x, Even ((T.sub fun u => y u = 1).readers x).card) ∧
      Odd (T.sub fun u => y u = 1).oddVertices.card := by
  have hnot : T.rhs ∉ LinearMap.range T.lhsMap := by
    rintro ⟨v, hv⟩
    exact T.not_fullCover_of_solution v hv h
  obtain ⟨f, hfb, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let y : ι → ZMod 2 := fun u => f fun w => if u = w then 1 else 0
  have hfeval : ∀ z : ι → ZMod 2, f z = ∑ u, z u * y u := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ f z]
    rfl
  have hzero : ∀ z ∈ LinearMap.range T.lhsMap, f z = 0 := by
    intro z hz
    have : f z ∈ (LinearMap.range T.lhsMap).map f := Submodule.mem_map_of_mem hz
    rw [hf0] at this
    exact this
  refine ⟨y, fun x => ?_, ?_⟩
  · -- the column of `x`
    have hcol := hzero _ (LinearMap.mem_range_self T.lhsMap fun w => if w = x then 1 else 0)
    rw [hfeval] at hcol
    have hc : ∀ u, T.lhsMap (fun w => if w = x then 1 else 0) u =
        if T.Reads u x then 1 else 0 := by
      intro u
      change (if T.i u = x then (1 : ZMod 2) else 0) + (if T.j u = x then 1 else 0) +
        (if T.k u = x then 1 else 0) = _
      have := T.hij u
      have := T.hik u
      have := T.hjk u
      unfold ParityBoard.Reads
      by_cases h1 : T.i u = x <;> by_cases h2 : T.j u = x <;> by_cases h3 : T.k u = x <;>
        (simp_all; try grind)
    simp_rw [hc, mul_comm _ (y _)] at hcol
    rw [zmod2_sum_mul_eq_sum_subtype y (fun u => if T.Reads u x then 1 else 0)] at hcol
    rw [← ZMod.natCast_eq_zero_iff_even]
    rw [← hcol, ParityBoard.readers, ← zmod2_sum_ite_eq_card]
    rfl
  · rw [hfeval] at hfb
    simp_rw [mul_comm (T.rhs _) (y _)] at hfb
    rw [zmod2_sum_mul_eq_sum_subtype y T.rhs] at hfb
    have hc : ((T.sub fun u => y u = 1).oddVertices.card : ZMod 2) =
        ∑ u : {u // y u = 1}, T.rhs u.1 := by
      rw [ParityBoard.oddVertices, ← zmod2_sum_ite_eq_card]
      rfl
    rw [← hc] at hfb
    rcases Nat.even_or_odd (T.sub fun u => y u = 1).oddVertices.card with he | ho
    · exact absurd ((ZMod.natCast_eq_zero_iff_even).mpr he) hfb
    · exact ho

/-! ### The theorem -/

end ParityER

end Redundancy
