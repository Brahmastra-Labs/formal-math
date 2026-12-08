import Redundancy.Foundations.WitnessImage
import Redundancy.Foundations.Certificates
import Redundancy.Xor.Charge
import Redundancy.Systems.DeletionLowerBound
import Redundancy.Xor.TightBase

/-!
# The linear generator of a parity system

The 3-XOR generator of a parity system and the Fredholm alternative: a parity system is
unsatisfiable exactly when it has an odd dependency.
-/

namespace Redundancy

section XorSymmetry

open SolverCertificates Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace NearAutomorphism

/-- **The equation of a constraint**: `x_i + x_j + x_k = 1 + charge u` over `𝔽₂`. -/
def rowEq (T : ParityBoard n ι) (u : ι) : XorEq n :=
  ⟨fun x => if x ∈ vars T u then 1 else 0, bitVal (!T.charge u)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sum_vars (T : ParityBoard n ι) (u : ι) (g : Fin n → ZMod 2) :
    ∑ x, (if x ∈ vars T u then (1 : ZMod 2) else 0) * g x = g (T.i u) + g (T.j u) + g (T.k u) := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, vars,
    Finset.sum_insert (by simp [T.hij u, T.hik u]), Finset.sum_insert (by simp [T.hjk u]),
    Finset.sum_singleton, add_assoc]

omit [DecidableEq ι] in
/-- A corner satisfies the equation of `u` iff it does not violate `u`. -/
theorem rowEq_holds_iff {T : ParityBoard n ι} {u : ι} {v : Vertex n} :
    (rowEq T u).Holds v ↔ u ∉ T.violated v := by
  show ∑ x, (if x ∈ vars T u then (1 : ZMod 2) else 0) * bitVal (v x) = bitVal (!T.charge u) ↔ _
  rw [sum_vars, mem_violated]
  cases v (T.i u) <;> cases v (T.j u) <;> cases v (T.k u) <;> cases T.charge u <;> decide

omit [DecidableEq ι] in
/-- **The holes of a parity system are the solutions of its XOR system.** -/
theorem mem_patternHoles_board {T : ParityBoard n ι} {v : Vertex n} :
    v ∈ patternHoles (board T) ↔ ∀ u, u ∉ T.violated v := by
  rw [mem_patternHoles]
  constructor
  · intro h u hu
    obtain ⟨B, hB, hc⟩ := (T.mem_violated_iff v u).mp hu
    exact h _ (mem_board.mpr ⟨u, B, hB, rfl⟩) ((B.toPattern_covers_iff v).mpr hc)
  · intro h P hP hc
    obtain ⟨u, B, hB, rfl⟩ := mem_board.mp hP
    exact h u ((T.mem_violated_iff v u).mpr ⟨B, hB, (B.toPattern_covers_iff v).mp hc⟩)

end NearAutomorphism

end XorSymmetry

end Redundancy

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The system `T` with its charges replaced by `χ` (same switches). -/
def withCharge (T : ParityBoard n ι) (χ : ι → Bool) : ParityBoard n ι :=
  { T with charge := χ }

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem charge_withCharge (T : ParityBoard n ι) (χ : ι → Bool) (u : ι) :
    (withCharge T χ).charge u = χ u := rfl

end XorRigidity

end Redundancy

namespace Redundancy

namespace XorGenerators

open Finset NearAutomorphism XorRigidity SolverCertificates

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The linear 3-XOR generator** of a parity system (charges ignored):
`xorGen T x u = x_{i u} ⊕ x_{j u} ⊕ x_{k u}`. -/
def xorGen (T : ParityBoard n ι) (x : Vertex n) : ι → Bool :=
  fun u => (x (T.i u) ^^ x (T.j u)) ^^ x (T.k u)

/-- **The τ-formula `τ(xorGen T)_b`**: the 3-XOR CNF stating `xorGen T x = b` (each equation as
its four forbidden width-3 clauses; the forbidden parity of equation `u` is `¬ b u`). -/
noncomputable def genTau (T : ParityBoard n ι) (b : ι → Bool) : Finset (Pattern n) :=
  board (withCharge T fun u => !b u)

omit [Fintype ι] [DecidableEq ι] in
/-- The generator does not read the charges. -/
@[simp] theorem xorGen_withCharge (T : ParityBoard n ι) (χ : ι → Bool) :
    xorGen (withCharge T χ) = xorGen T := rfl

omit [DecidableEq ι] in
/-- **The holes of `τ(g)_b` are the preimages of `b`.** -/
theorem mem_patternHoles_genTau {T : ParityBoard n ι} {b : ι → Bool} {x : Vertex n} :
    x ∈ patternHoles (genTau T b) ↔ xorGen T x = b := by
  unfold genTau
  rw [mem_patternHoles_board]
  have key : ∀ u, u ∈ (withCharge T fun u => !b u).violated x ↔
      ((x (T.i u) ^^ x (T.j u)) ^^ x (T.k u)) = !b u := fun u => mem_violated
  constructor
  · intro h
    funext u
    have hu := (key u).not.mp (h u)
    show ((x (T.i u) ^^ x (T.j u)) ^^ x (T.k u)) = b u
    revert hu
    cases ((x (T.i u) ^^ x (T.j u)) ^^ x (T.k u)) <;> cases b u <;> simp
  · intro h u hu
    rw [key] at hu
    have h' : ((x (T.i u) ^^ x (T.j u)) ^^ x (T.k u)) = b u := congrFun h u
    rw [h'] at hu
    cases b u <;> simp at hu

omit [DecidableEq ι] in
/-- **`τ(g)_b` is unsatisfiable iff `b` is outside the range of the generator.** -/
theorem patternHoles_genTau_eq_empty_iff {T : ParityBoard n ι} {b : ι → Bool} :
    patternHoles (genTau T b) = ∅ ↔ b ∉ Set.range (xorGen T) := by
  rw [eq_empty_iff_forall_notMem]
  simp only [mem_patternHoles_genTau, Set.mem_range, not_exists]

theorem zmod2_eq_bitVal (z : ZMod 2) : z = bitVal (decide (z = 1)) := by
  revert z; decide

omit [DecidableEq ι] in
theorem sum_ite_mul_eq_card (P : ι → Prop) [DecidablePred P] (y : ι → ZMod 2) :
    ∑ u, (if P u then (1 : ZMod 2) else 0) * y u =
      ((univ.filter fun u => y u = 1 ∧ P u).card : ZMod 2) := by
  rw [Finset.natCast_card_filter]
  refine sum_congr rfl fun u _ => ?_
  rcases XorTight.zmod2_cases (y u) with h | h <;> by_cases hP : P u <;> simp [h, hP]

/-- The 0/1 incidence matrix of the system (rows = constraints, columns = switches). -/
def incMat (T : ParityBoard n ι) : Matrix ι (Fin n) (ZMod 2) :=
  fun u x => if x ∈ vars T u then 1 else 0

/-- **Fredholm alternative.** If `b` is outside the range of the generator, the system
`withCharge T (¬ b)` has an odd dependency. -/
theorem exists_oddDependency_of_notMem_range {T : ParityBoard n ι} {b : ι → Bool}
    (hb : b ∉ Set.range (xorGen T)) :
    ∃ D : Finset ι, OddDependency (withCharge T fun u => !b u) D := by
  classical
  set A := Matrix.mulVecLin (incMat T)
  set bv : ι → ZMod 2 := fun u => bitVal (b u)
  have hbv : bv ∉ LinearMap.range A := by
    rintro ⟨z, hz⟩
    apply hb
    refine ⟨fun p => decide (z p = 1), ?_⟩
    rw [← mem_patternHoles_genTau, genTau, mem_patternHoles_board]
    intro u
    rw [← rowEq_holds_iff]
    have hzu := congrFun hz u
    show ∑ x, (if x ∈ vars T u then (1 : ZMod 2) else 0) * bitVal (decide (z x = 1)) =
      bitVal (!!b u)
    rw [Bool.not_not, show bitVal (b u) = bv u from rfl, ← hzu]
    show _ = ∑ x, incMat T u x * z x
    refine sum_congr rfl fun x _ => ?_
    rw [← zmod2_eq_bitVal]
    rfl
  obtain ⟨f, hfb, hker⟩ := Submodule.exists_le_ker_of_notMem hbv
  set y : ι → ZMod 2 := fun u => f fun j => if u = j then 1 else 0
  have hf : ∀ w : ι → ZMod 2, f w = ∑ u, w u * y u := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ]
    rfl
  refine ⟨univ.filter fun u => y u = 1, ?_, ?_⟩
  · intro p
    have h0 : f (A fun q => if p = q then 1 else 0) = 0 :=
      LinearMap.mem_ker.mp (hker (LinearMap.mem_range_self A _))
    rw [hf] at h0
    have hA : ∀ u, (A fun q => if p = q then (1 : ZMod 2) else 0) u =
        if p ∈ vars T u then 1 else 0 := by
      intro u
      show ∑ q, incMat T u q * (if p = q then (1 : ZMod 2) else 0) = _
      simp [incMat]
    simp only [hA] at h0
    rw [sum_ite_mul_eq_card, ZMod.natCast_eq_zero_iff_even, ← filter_filter] at h0
    exact h0
  · have h1 := hfb
    rw [hf] at h1
    have hbv' : ∀ u, bv u = if b u = true then 1 else 0 := by
      intro u; show bitVal (b u) = _; cases b u <;> rfl
    simp only [hbv'] at h1
    rw [sum_ite_mul_eq_card, ZMod.natCast_ne_zero_iff_odd, ← filter_filter] at h1
    convert h1 using 3
    simp

omit [DecidableEq ι] in
/-- The converse: an odd dependency makes `τ(g)_b` unsatisfiable. -/
theorem notMem_range_of_oddDependency {T : ParityBoard n ι} {b : ι → Bool} {D : Finset ι}
    (hD : OddDependency (withCharge T fun u => !b u) D) : b ∉ Set.range (xorGen T) := by
  classical
  rw [← patternHoles_genTau_eq_empty_iff]
  exact DSRLowerBound.patternHoles_board_eq_empty hD

/-- **`b ∉ Range (xorGen T)` iff `withCharge T (¬ b)` has an odd dependency.** -/
theorem exists_oddDependency_iff_notMem_range {T : ParityBoard n ι} {b : ι → Bool} :
    (∃ D, OddDependency (withCharge T fun u => !b u) D) ↔ b ∉ Set.range (xorGen T) :=
  ⟨fun ⟨_, hD⟩ => notMem_range_of_oddDependency hD, exists_oddDependency_of_notMem_range⟩

omit [DecidableEq ι] in
/-- **Every system is a τ-formula of its own generator**: `system T = τ(xorGen T)_{¬ charge}`. -/
theorem genTau_not_charge (T : ParityBoard n ι) :
    genTau T (fun u => !T.charge u) = board T := by
  unfold genTau
  congr 1
  cases T
  simp [withCharge]

end XorGenerators

end Redundancy

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-- **A system is unsatisfiable iff it has an odd dependency** (Fredholm alternative):
no vertex of the cube is left uncovered by the faces of the system iff some set of constraints
reads every switch evenly and has an odd number of false charges. -/
theorem exists_oddDependency_iff_unsat {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ParityBoard n ι) : (∃ D, OddDependency T D) ↔ patternHoles (board T) = ∅ := by
  have hT : withCharge T (fun u => !!T.charge u) = T := by
    cases T
    simp [withCharge]
  have h := XorGenerators.exists_oddDependency_iff_notMem_range (T := T) (b := fun u => !T.charge u)
  rw [← XorGenerators.patternHoles_genTau_eq_empty_iff, XorGenerators.genTau_not_charge] at h
  simp only [hT] at h
  exact h

end RandomXor

end Redundancy
