import Redundancy.Foundations.Expanders
import Redundancy.Foundations.RigidLarge

/-!
# Reindexing sparse families

Reindexing a family of constraints along an equivalence preserves local sparsity. Used for the
random models.
-/

/-! ## The configuration model for a rigid family; width-one blocking

* **Two readers, proved** (`degreeEstimate`). A variable with at most one kept reader lies
  in two deleted positions, and the union of their minimal short configurations is a dense
  configuration of excess one more (`dense_union_of_deleted`), of expected number `O(1/n)`.

**What remains (open, stated as named propositions).**
* `FarExpansionEstimate`: for all large `n`, at most a sixth of the samples fail
  `IsFarUNExpander B'' x (⌊0.938 n⌋ − 1)` at some `x`. On paper: (E3′) P1 for `|M| ≤ εn`,
  `ε = 1/(2e³Δ²)`, and (E4) the R-with-exceptions first moment on `[ε, α₀]`, whose Stirling
  exponent `fR` has maximum `−0.00244` (`budget2.out`); the margin is small and the polynomial
  factors are absorbed only for very large `n` (about `10^{10}`), so crude factorial bounds do
  not obviously suffice there. -/

namespace Redundancy

namespace NearAutomorphism

open Finset

/-! ### Width-one blocking from robust rigidity -/

/-! ### The configuration model, as finite counting -/

/-! ### Renaming the constraints -/

section Reindex

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The same system with its constraints renamed along `e`. -/
def reindex (T : ParityBoard n ι) (e : κ ≃ ι) : ParityBoard n κ where
  i u := T.i (e u)
  j u := T.j (e u)
  k u := T.k (e u)
  hij u := T.hij (e u)
  hik u := T.hik (e u)
  hjk u := T.hjk (e u)
  charge u := T.charge (e u)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem vars_reindex (T : ParityBoard n ι) (e : κ ≃ ι) (u : κ) :
    vars (reindex T e) u = vars T (e u) := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem locallySparse_reindex {T : ParityBoard n ι} (e : κ ≃ ι) {g : ℕ}
    (h : LocallySparse T g) : LocallySparse (reindex T e) g := by
  intro E hE hc
  have h1 := h (E.map e.toEmbedding) hE.map (by rwa [Finset.card_map])
  rw [Finset.card_map] at h1
  have : (E.map e.toEmbedding).biUnion (vars T) = E.biUnion (vars (reindex T e)) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_map_equiv, vars_reindex]
    exact ⟨fun ⟨a, ha, hp⟩ => ⟨e.symm a, ha, by simpa using hp⟩,
      fun ⟨a, ha, hp⟩ => ⟨e a, by simpa using ha, hp⟩⟩
  rwa [this] at h1

end Reindex

/-! ### The system facts, the Δ = 60 model, and the remaining estimates -/

/-! ### Counting dense configurations (the short-configuration first moments) -/

section DenseCount

variable {n : ℕ}

theorem sum_card_filter_comm {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ A, (B.filter fun b => R a b).card = ∑ b ∈ B, (A.filter fun a => R a b).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

end DenseCount

/-! ### The deletions are few, and the system is unsatisfiable (E1′ in crude form, E5) -/

/-! ### Two readers per variable (E2′ in crude form) -/

/-! ### The charge factor of a triangular system, and the remaining estimates -/

end NearAutomorphism

end Redundancy
