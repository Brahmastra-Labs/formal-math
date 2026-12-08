import Redundancy.Deletion.DRATTight
import Redundancy.Deletion.DRATXorChain

/-!
# Tight XOR systems

Systems of XOR equations as finite sets of constraints, and the linear algebra of tight (minimally
unsatisfiable) systems. Serves Theorem 6.
-/

/-! ## Tight XOR systems

* `Eqn n = Finset (Fin n) × Bool`: the equation `⊕_{x ∈ S} x = c`. `mult S x`: the number of
  equations of `S` reading `x`; `ntrue S`: the number with right-hand side `1`.
* `Dep S`: every `mult S x` is even and `ntrue S` is odd. `not_sat_of_dep`: such a system has no
  solution (the equations add up to `0 = 1`).
* `exists_dep_of_unsat`: an unsatisfiable system contains a sub-system `R` with `Dep R`
  (duality over `𝔽₂`).
* `Tight S`: unsatisfiable, every proper sub-system satisfiable. `Tight.dep`: `Dep S`.
  `Tight.card_le`: `|S| ≤ n + 1` (the rows of `S` minus one equation are linearly independent).
* `tight_of_tightBoard`: the equations `(vars u, ¬charge u)`, `u ∈ D`, of a tight set `D` of
  constraints of a parity system form a tight system; `mem_patternHoles_subFaces_iff`. -/

namespace Redundancy

namespace XorTight

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf
open DRATvsER DelEasy DRATXor DRATGlobal DRATTight

open scoped symmDiff

variable {n : ℕ}

/-- An XOR equation `⊕_{x ∈ S} x = c`. -/
abbrev Eqn (n : ℕ) := Finset (Fin n) × Bool

/-- The number of equations reading `x`. -/
def mult (S : Finset (Eqn n)) (x : Fin n) : ℕ := (S.filter fun q => x ∈ q.1).card

/-- The number of equations with right-hand side `1`. -/
def ntrue (S : Finset (Eqn n)) : ℕ := (S.filter fun q => q.2 = true).card

/-- A corner solves every equation of `S`. -/
def Sat (S : Finset (Eqn n)) (w : Vertex n) : Prop := ∀ q ∈ S, xpar q.1 w = q.2

/-- **An odd dependency**: the equations add up to `0 = 1`. -/
structure Dep (S : Finset (Eqn n)) : Prop where
  even : ∀ x, Even (mult S x)
  odd : Odd (ntrue S)

/-- **Tight**: unsatisfiable, and every proper sub-system is satisfiable. -/
def Tight (S : Finset (Eqn n)) : Prop :=
  (∀ w, ¬ Sat S w) ∧ ∀ S', S' ⊂ S → ∃ w, Sat S' w

/-! ### Odd dependencies are unsatisfiable -/

theorem sum_card_filter_mem (S : Finset (Eqn n)) (p : Fin n → Prop) [DecidablePred p] :
    ∑ q ∈ S, (q.1.filter p).card = ∑ x ∈ univ.filter p, mult S x := by
  have e1 : ∀ q : Eqn n, (q.1.filter p).card =
      ∑ x ∈ univ.filter p, if x ∈ q.1 then 1 else 0 := by
    intro q
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    tauto
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mult, card_filter]

theorem sum_mod_two_eq_ntrue (S : Finset (Eqn n)) (f : Eqn n → ℕ)
    (hf : ∀ q ∈ S, (Odd (f q) ↔ q.2 = true)) : (∑ q ∈ S, f q) % 2 = ntrue S % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [ntrue]
  | @insert q S hq ih =>
    rw [sum_insert hq, ntrue, filter_insert]
    have ih' := ih fun r hr => hf r (mem_insert_of_mem hr)
    rw [ntrue] at ih'
    have hq' := hf q (mem_insert_self _ _)
    by_cases h : q.2 = true
    · rw [if_pos h, card_insert_of_notMem (fun h' => hq (mem_filter.mp h').1)]
      have := hq'.mpr h
      rw [Nat.odd_iff] at this
      omega
    · rw [if_neg h]
      have : ¬ Odd (f q) := fun h' => h (hq'.mp h')
      rw [Nat.not_odd_iff_even, Nat.even_iff] at this
      omega

/-- **An odd dependency has no solution.** -/
theorem not_sat_of_dep {S : Finset (Eqn n)} (hS : Dep S) (w : Vertex n) : ¬ Sat S w := by
  intro hw
  have h1 := sum_mod_two_eq_ntrue S (fun q => (q.1.filter fun x => w x = true).card)
    (fun q hq => by
      have := hw q hq
      unfold xpar at this
      rw [← this]
      simp)
  rw [sum_card_filter_mem] at h1
  have h2 : Even (∑ x ∈ univ.filter (fun x => w x = true), mult S x) :=
    Finset.even_sum _ fun x _ => hS.even x
  have h3 := hS.odd
  rw [Nat.even_iff] at h2
  rw [Nat.odd_iff] at h3
  omega

/-- Every corner violates some equation of an odd dependency. -/
theorem exists_violated_of_dep {S : Finset (Eqn n)} (hS : Dep S) (w : Vertex n) :
    ∃ q ∈ S, xpar q.1 w ≠ q.2 := by
  by_contra h
  push Not at h
  exact not_sat_of_dep hS w h

/-! ### Duality: an unsatisfiable system contains an odd dependency -/

/-- The left-hand sides as a linear map over `𝔽₂`. -/
def lhsMap (S : Finset (Eqn n)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) where
  toFun v q := ∑ x ∈ q.1.1, v x
  map_add' v v' := by
    funext q
    simp [sum_add_distrib]
  map_smul' c v := by
    funext q
    simp [mul_sum]

/-- The right-hand sides. -/
def rhsV (S : Finset (Eqn n)) : S → ZMod 2 := fun q => if q.1.2 then 1 else 0

theorem xpar_decide (A : Finset (Fin n)) (v : Fin n → ZMod 2) :
    xpar A (fun x => decide (v x = 1)) = decide (∑ x ∈ A, v x = 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [xpar_insert ha, ih, sum_insert ha]
    generalize v a = s
    generalize ∑ x ∈ A, v x = t
    revert s t
    decide

theorem sat_of_lhs_eq {S : Finset (Eqn n)} {v : Fin n → ZMod 2} (hv : lhsMap S v = rhsV S) :
    Sat S (fun x => decide (v x = 1)) := by
  intro q hq
  have h := congrFun hv ⟨q, hq⟩
  change ∑ x ∈ q.1, v x = (if q.2 then 1 else 0) at h
  rw [xpar_decide, h]
  cases q.2 <;> decide

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- A `0/1` weighted sum over `𝔽₂` counts the equations of weight `1`. -/
theorem cast_card_filter {S : Finset (Eqn n)} (yy : Eqn n → ZMod 2) (p : Eqn n → Prop)
    [DecidablePred p] :
    ((S.filter fun q => yy q = 1 ∧ p q).card : ZMod 2) =
      ∑ q ∈ S, (if p q then (1 : ZMod 2) else 0) * yy q := by
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun q _ => ?_
  rcases zmod2_cases (yy q) with h | h <;> by_cases hp : p q <;> simp [h, hp]

/-- **Duality.** An unsatisfiable system contains an odd dependency. -/
theorem exists_dep_of_unsat {S : Finset (Eqn n)} (h : ∀ w, ¬ Sat S w) :
    ∃ R ⊆ S, Dep R := by
  classical
  have hnot : rhsV S ∉ LinearMap.range (lhsMap S) := by
    rintro ⟨v, hv⟩
    exact h _ (sat_of_lhs_eq hv)
  obtain ⟨f, hfb, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let y : S → ZMod 2 := fun q => f fun r => if q = r then 1 else 0
  have hfeval : ∀ z : S → ZMod 2, f z = ∑ q, z q * y q := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ f z]
    rfl
  have hzero : ∀ z ∈ LinearMap.range (lhsMap S), f z = 0 := by
    intro z hz
    have : f z ∈ (LinearMap.range (lhsMap S)).map f := Submodule.mem_map_of_mem hz
    rw [hf0] at this
    exact this
  let yy : Eqn n → ZMod 2 := fun q => if hq : q ∈ S then y ⟨q, hq⟩ else 0
  have hsum : ∀ g : Eqn n → ZMod 2, ∑ q : S, g q.1 * y q = ∑ q ∈ S, g q * yy q := by
    intro g
    rw [← sum_coe_sort S]
    refine sum_congr rfl fun q _ => ?_
    simp [yy]
  refine ⟨S.filter fun q => yy q = 1, filter_subset _ _, ⟨fun x => ?_, ?_⟩⟩
  · have hcol := hzero _ (LinearMap.mem_range_self (lhsMap S) fun w => if w = x then 1 else 0)
    rw [hfeval] at hcol
    have hc : ∀ q : S, lhsMap S (fun w => if w = x then 1 else 0) q =
        if x ∈ q.1.1 then 1 else 0 := by
      intro q
      change ∑ w ∈ q.1.1, (if w = x then (1 : ZMod 2) else 0) = _
      rw [sum_ite_eq']
    simp_rw [hc] at hcol
    rw [hsum (fun q => if x ∈ q.1 then 1 else 0)] at hcol
    rw [← ZMod.natCast_eq_zero_iff_even, mult, filter_filter, cast_card_filter yy
      (fun q => x ∈ q.1)]
    exact hcol
  · rw [hfeval] at hfb
    have e1 : ∑ q : S, rhsV S q * y q = ∑ q ∈ S, (if q.2 = true then 1 else 0) * yy q := by
      rw [← hsum]
      refine sum_congr rfl fun q _ => ?_
      simp [rhsV]
    rw [e1, ← cast_card_filter yy (fun q => q.2 = true)] at hfb
    rw [ntrue, filter_filter]
    rcases Nat.even_or_odd ((S.filter fun q => yy q = 1 ∧ q.2 = true).card) with he | ho
    · exact absurd ((ZMod.natCast_eq_zero_iff_even).mpr he) hfb
    · exact ho

/-! ### Tight systems -/

theorem Tight.dep {S : Finset (Eqn n)} (hS : Tight S) : Dep S := by
  obtain ⟨R, hRS, hR⟩ := exists_dep_of_unsat hS.1
  rcases eq_or_ssubset_of_subset hRS with rfl | hlt
  · exact hR
  · obtain ⟨w, hw⟩ := hS.2 R hlt
    exact absurd hw (not_sat_of_dep hR w)

theorem filter_sdiff_eq {S R : Finset (Eqn n)} (P : Eqn n → Prop) [DecidablePred P] :
    (S \ R).filter P = S.filter P \ R.filter P := by
  ext q
  simp only [mem_filter, mem_sdiff]
  tauto

theorem mult_sdiff {S R : Finset (Eqn n)} (h : R ⊆ S) (x : Fin n) :
    mult (S \ R) x + mult R x = mult S x := by
  unfold mult
  rw [filter_sdiff_eq (fun q => x ∈ q.1)]
  exact card_sdiff_add_card_eq_card (filter_subset_filter (fun q => x ∈ q.1) h)

theorem ntrue_sdiff {S R : Finset (Eqn n)} (h : R ⊆ S) :
    ntrue (S \ R) + ntrue R = ntrue S := by
  unfold ntrue
  rw [filter_sdiff_eq (fun q => q.2 = true)]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

/-- **A tight system has at most `n + 1` equations.** -/
theorem Tight.card_le {S : Finset (Eqn n)} (hS : Tight S) : S.card ≤ n + 1 := by
  classical
  by_contra hlt
  push Not at hlt
  have hD := hS.dep
  obtain ⟨q₀, hq₀⟩ : S.Nonempty := card_pos.mp (by omega)
  set S₁ := S.erase q₀ with hS₁
  have hc1 : n < S₁.card := by rw [card_erase_of_mem hq₀]; omega
  let vec : S₁ → (Fin n → ZMod 2) := fun q x => if x ∈ q.1.1 then 1 else 0
  have hnli : ¬ LinearIndependent (ZMod 2) vec := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
  let gg : Eqn n → ZMod 2 := fun q => if hq : q ∈ S₁ then g ⟨q, hq⟩ else 0
  set R := S₁.filter fun q => gg q = 1 with hR
  have hRS : R ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have hRne : R.Nonempty := by
    refine ⟨i.1, mem_filter.mpr ⟨i.2, ?_⟩⟩
    have : gg i.1 = g i := by simp [gg]
    rw [this]
    rcases zmod2_cases (g i) with h | h
    · exact absurd h hi
    · exact h
  have hRev : ∀ x, Even (mult R x) := by
    intro x
    have hx := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    have e1 : ∑ q : S₁, g q * vec q x = ∑ q ∈ S₁, (if x ∈ q.1 then (1 : ZMod 2) else 0) * gg q := by
      rw [← sum_coe_sort S₁]
      refine sum_congr rfl fun q _ => ?_
      simp [gg, vec, mul_comm]
    rw [e1, ← cast_card_filter gg (fun q => x ∈ q.1)] at hx
    rw [← ZMod.natCast_eq_zero_iff_even, mult, hR, filter_filter]
    exact hx
  have hlt' : R ⊂ S := by
    refine ssubset_of_subset_of_ne hRS fun h => ?_
    have : q₀ ∈ R := h ▸ hq₀
    exact (notMem_erase q₀ S) (mem_filter.mp this).1
  rcases Nat.even_or_odd (ntrue R) with he | ho
  · -- the complement is an odd dependency
    have hdep : Dep (S \ R) := by
      refine ⟨fun x => ?_, ?_⟩
      · have := mult_sdiff hRS x
        have h1 := hD.even x
        have h2 := hRev x
        rw [Nat.even_iff] at *
        omega
      · have := ntrue_sdiff hRS
        have h1 := hD.odd
        rw [Nat.even_iff] at he
        rw [Nat.odd_iff] at *
        omega
    have hlt2 : S \ R ⊂ S := by
      refine ssubset_of_subset_of_ne sdiff_subset fun h => ?_
      obtain ⟨r, hr⟩ := hRne
      have : r ∈ S \ R := by rw [h]; exact hRS hr
      exact (mem_sdiff.mp this).2 hr
    obtain ⟨w, hw⟩ := hS.2 _ hlt2
    exact not_sat_of_dep hdep w hw
  · obtain ⟨w, hw⟩ := hS.2 R hlt'
    exact not_sat_of_dep ⟨hRev, ho⟩ w hw

/-! ### Parity systems -/

section Board

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The equation of a constraint: `x_i ⊕ x_j ⊕ x_k = ¬charge`. -/
def eqOf (T : ParityBoard n ι) (u : ι) : Eqn n := ({T.i u, T.j u, T.k u}, !T.charge u)

omit [DecidableEq ι] in
theorem violated_iff (T : ParityBoard n ι) (u : ι) (w : Vertex n) :
    u ∈ T.violated w ↔ xpar (eqOf T u).1 w ≠ (eqOf T u).2 := by
  simp only [ParityBoard.violated, mem_filter, mem_univ, true_and, eqOf]
  rw [xpar_triple (T.hij u) (T.hik u) (T.hjk u)]
  cases w (T.i u) <;> cases w (T.j u) <;> cases w (T.k u) <;> cases T.charge u <;> decide

omit [DecidableEq ι] in
/-- **Holes are solutions.** -/
theorem mem_patternHoles_subFaces_iff (T : ParityBoard n ι) (D : Finset ι) (w : Vertex n) :
    w ∈ patternHoles (subFaces T D) ↔ Sat (D.image (eqOf T)) w := by
  classical
  constructor
  · intro hw q hq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    by_contra hne
    have hv := (violated_iff T u w).mpr hne
    obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff w u).mp hv
    exact mem_patternHoles.mp hw _ (mem_image.mpr ⟨B, mem_biUnion.mpr ⟨u, hu, hB⟩, rfl⟩)
      ((B.toPattern_covers_iff w).mpr hBc)
  · intro hw
    refine mem_patternHoles.mpr fun P hP hPc => ?_
    obtain ⟨u, hu, B, hB, rfl⟩ := mem_subFaces hP
    have hv : u ∈ T.violated w :=
      (T.mem_violated_iff w u).mpr ⟨B, hB, (B.toPattern_covers_iff w).mp hPc⟩
    exact (violated_iff T u w).mp hv (hw _ (mem_image_of_mem _ hu))

omit [DecidableEq ι] in
/-- **The equations of a tight set of constraints form a tight system.** -/
theorem tight_of_tightBoard {T : ParityBoard n ι} {D : Finset ι} (h : TightBoard T D) :
    Tight (D.image (eqOf T)) := by
  classical
  refine ⟨fun w hw => ?_, fun S' hS' => ?_⟩
  · have := (mem_patternHoles_subFaces_iff T D w).mpr hw
    rw [h.1] at this
    exact notMem_empty _ this
  · set D' := D.filter fun u => eqOf T u ∈ S' with hD'
    have hD'D : D' ⊂ D := by
      refine ssubset_of_subset_of_ne (filter_subset _ _) fun he => ?_
      obtain ⟨q, hq, hqS'⟩ := exists_of_ssubset hS'
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
      have : u ∈ D' := he ▸ hu
      exact hqS' (mem_filter.mp this).2
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (h.2 D' hD'D)
    refine ⟨w, fun q hq => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (hS'.1 hq)
    exact (mem_patternHoles_subFaces_iff T D' w).mp hw _
      (mem_image_of_mem _ (mem_filter.mpr ⟨hu, hq⟩))

end Board

end XorTight

end Redundancy
