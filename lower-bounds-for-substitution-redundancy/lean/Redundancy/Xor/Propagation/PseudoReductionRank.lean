import Redundancy.OtherSystems.DegreeSizeKernel

/-!
# Pseudo-reduction operators with rank

The definition and the dimension count that finds a common annihilator outside the kernel. Used for
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Pseudo-reduction operators and their rank

Alekseev, Gryaznov, Itsykson, Pitassi, Robere, Tzameret, "Hard instances for
strong semantic proof systems" (ECCC TR26-316), Section 4. A degree-`B` pseudo-reduction operator
for a set of generators is a linear map that kills the generators of degree `≤ B` and whose
kernel is closed under multiplication by a variable inside degree `B`. A nonzero operator gives
a polynomial calculus degree lower bound; a size lower bound for semantic `ΣΠΣ`-PC needs its *rank*
on
degree `≤ k`.

* `PseudoRed`: the operator (their Definition 4.1 with `F₀ = ∅`, on functions on the cube).
* `PseudoRed.rank`: `dim R (V_k)`.
* `exists_small_inter`: subspaces `Z A` that each cost `U` at most `c A` dimensions cost, on a
  list, at most the sum.
* **`exists_annihilator_not_ker`** (their Lemma 4.8, as linear algebra): if the costs sum to
  less than `dim L (U)`, some `f ∈ U` lies in every `Z A` and has `L f ≠ 0`.
* `PseudoRed.exists_annihilator`: the same for `U = V_k` and the operator.

**Not claimed.** Only the linear algebra is here. The size bound (their Theorem 4.4) and its
ingredients are, the rank of the expansion operators, and the instances . -/

namespace Redundancy

namespace PRRank

open Finset ARLowerBound DRATNonlin Module DegreeSize

variable {n : ℕ} {K : Type*} [Field K]

/-! ### The operator -/

/-- **A degree-`B` pseudo-reduction operator** for the generators `gens`: it kills the
generators of degree `≤ B`, and its kernel is closed under multiplication by a variable within
degree `B`. -/
structure PseudoRed (K : Type*) [Field K] (gens : Set (Vertex n → K)) (B : ℕ)
    (W : Type*) [AddCommGroup W] [Module K W] where
  /-- The operator. -/
  R : (Vertex n → K) →ₗ[K] W
  gen : ∀ g ∈ gens, DegLE K B g → R g = 0
  mul : ∀ (i : Fin n) (f : Vertex n → K) (a : ℕ), DegLE K a f → a + 1 ≤ B → R f = 0 →
    R ((fun v : Vertex n => cubePoint K v i) * f) = 0

/-- **The rank of the operator on degree `≤ k`.** -/
noncomputable def PseudoRed.rank {gens : Set (Vertex n → K)} {B : ℕ} {W : Type*}
    [AddCommGroup W] [Module K W] (ρ : PseudoRed K gens B W) (k : ℕ) : ℕ :=
  finrank K ↥((degSub K n k).map ρ.R)

/-! ### The dimension count -/

/-- Subspaces that each cost `U` at most `c A` dimensions cost, on a list, at most the sum. -/
theorem exists_small_inter {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} (U : Submodule K V) (Z : ι → Submodule K V) (c : ι → ℕ)
    (hZ : ∀ A, finrank K U ≤ finrank K ↥(Z A ⊓ U) + c A) (ls : List ι) :
    ∃ M : Submodule K V, M ≤ U ∧ (∀ A ∈ ls, M ≤ Z A) ∧
      finrank K U ≤ finrank K M + (ls.map c).sum := by
  induction ls with
  | nil => exact ⟨U, le_rfl, fun A hA => absurd hA List.not_mem_nil, by simp⟩
  | cons A ls ih =>
    obtain ⟨M, hMU, hMZ, hM⟩ := ih
    refine ⟨Z A ⊓ M, inf_le_right.trans hMU, fun B hB => ?_, ?_⟩
    · rcases List.mem_cons.mp hB with hBA | hB
      · rw [hBA]
        exact inf_le_left
      · exact inf_le_right.trans (hMZ B hB)
    · rw [List.map_cons, List.sum_cons]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Z A ⊓ U) M
      have h2 : finrank K ↥(Z A ⊓ U ⊔ M) ≤ finrank K U :=
        Submodule.finrank_mono (sup_le inf_le_right hMU)
      have h3 : finrank K ↥(Z A ⊓ U ⊓ M) ≤ finrank K ↥(Z A ⊓ M) :=
        Submodule.finrank_mono (inf_le_inf_right M inf_le_left)
      have h4 := hZ A
      omega

/-- **A common annihilator outside the kernel** (TR26-316, Lemma 4.8): if the conditions cost
less than the rank of `L` on `U`, some `f ∈ U` satisfies all of them and has `L f ≠ 0`. -/
theorem exists_annihilator_not_ker {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] {ι : Type*} (L : V →ₗ[K] W)
    (U : Submodule K V) (Z : ι → Submodule K V) (c : ι → ℕ)
    (hZ : ∀ A, finrank K U ≤ finrank K ↥(Z A ⊓ U) + c A) (ls : List ι)
    (hsum : (ls.map c).sum < finrank K ↥(U.map L)) :
    ∃ f ∈ U, L f ≠ 0 ∧ ∀ A ∈ ls, f ∈ Z A := by
  obtain ⟨M, hMU, hMZ, hM⟩ := exists_small_inter U Z c hZ ls
  by_contra hcon
  have hle : M ≤ U ⊓ LinearMap.ker L := fun f hf =>
    ⟨hMU hf, by
      by_contra hLf
      exact hcon ⟨f, hMU hf, fun h => hLf (LinearMap.mem_ker.mpr h), fun A hA => hMZ A hA hf⟩⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_map_add_finrank_inf_ker L U
  omega

/-- The count for a pseudo-reduction operator on degree `≤ k`: conditions costing less than its
rank leave a multiplier `f` of degree `≤ k` with `R f ≠ 0`. -/
theorem PseudoRed.exists_annihilator {gens : Set (Vertex n → K)} {B : ℕ} {W : Type*}
    [AddCommGroup W] [Module K W] (ρ : PseudoRed K gens B W) (k : ℕ) {ι : Type*}
    (Z : ι → Submodule K (Vertex n → K)) (c : ι → ℕ)
    (hZ : ∀ A, finrank K (degSub K n k) ≤ finrank K ↥(Z A ⊓ degSub K n k) + c A) (ls : List ι)
    (hsum : (ls.map c).sum < ρ.rank k) :
    ∃ f : Vertex n → K, DegLE K k f ∧ ρ.R f ≠ 0 ∧ ∀ A ∈ ls, f ∈ Z A := by
  obtain ⟨f, hf, hR, hA⟩ := exists_annihilator_not_ker ρ.R (degSub K n k) Z c hZ ls hsum
  exact ⟨f, degLE_iff_mem_degSub.mpr hf, hR, hA⟩

end PRRank

end Redundancy
