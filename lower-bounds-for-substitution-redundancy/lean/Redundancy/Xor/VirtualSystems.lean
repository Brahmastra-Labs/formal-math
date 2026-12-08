import Redundancy.Xor.UniqueNeighboursCount
import Redundancy.Xor.Virtual
import Redundancy.Xor.VirtualCount

/-!
# Systems without excess up to nine constraints

On the random systems with unique neighbours and no excess up to nine constraints, the virtual case
is void. Used for Theorem 1.
-/

/-! ## No virtual constraints on the PR-safe systems

  - (proved) no virtual constraints: no set of `2 ≤ |K| < 42` constraints has its boundary among
    at most three variables;
  - (proved) `NearInert T 42 X σ ↔ InertOutside T X σ` for every `X` and `σ`;
  - (proved) `AvgRigid` of the non-PR residual class `↔ InertOutsideRemainder`, and
    `NearInertRemainder ↔ InertOutsideRemainder`;
  - under `InertOutsideRemainder`  every full SR⁻ refutation has `2^{n / 2^3060} ≤ 2 |L|`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-! ### A good sample without excess up to nine -/

/-! ### The systems -/

theorem kept_noExcessUpTo {N J : ℕ} {ω : Sample N} (hx : NoExcessUpTo ω J) (χ : Kept ω → Bool) :
    ∀ E : Finset (Kept ω), E.Nonempty → E.card ≤ J →
      2 * E.card ≤ (E.biUnion (vars (keptBoard ω χ))).card := by
  intro E hE hJ
  have := hx (E.map (Function.Embedding.subtype _)) (by rw [card_map]; exact hE.card_pos)
    (by rwa [card_map])
  rwa [card_map, ← biUnion_kept ω χ] at this

theorem noExcessUpTo_reindex {n J : ℕ} {ι κ : Type*} {T : ParityBoard n ι} (e : κ ≃ ι)
    (h : ∀ E : Finset ι, E.Nonempty → E.card ≤ J → 2 * E.card ≤ (E.biUnion (vars T)).card) :
    ∀ E : Finset κ, E.Nonempty → E.card ≤ J →
      2 * E.card ≤ (E.biUnion (vars (reindex T e))).card := by
  classical
  intro E hE hc
  have := h (E.map e.toEmbedding) hE.map (by rwa [card_map])
  rwa [card_map, ← biUnion_reindex] at this

/-! ### The remainder without virtual images -/

open Classical in
/-- **The remainder of the non-PR residual class, inert version** : as
`NearInertRemainder`, with `InertOutside` (no virtual disjunct) in place of `NearInert`. -/
def InertOutsideRemainder {n m : ℕ} (T : ParityBoard n (Fin m)) {N : ℕ} (ρ : Fin N → Pattern n)
    (c k w b t R : ℕ) : Prop :=
  ∀ (A : Pattern n) (σ : LitSubst n), Residual T t A σ → ¬ PRWidthAtMost n σ → A.width ≤ w →
    2 ^ b * (univ.filter fun i => RelMem T (ρ i) c k A ∧
      InertOutside T (nearSet T (ρ i) A c R) σ ∧
      ¬ RelRigidConclusion T (ρ i) c k A σ).card ≤ N

open Classical in
/-- Where near-inert and inert-outside agree, so do the two remainders. -/
theorem nearInertRemainder_iff {n m : ℕ} {T : ParityBoard n (Fin m)} {N : ℕ}
    {ρ : Fin N → Pattern n} {c k w b t R : ℕ}
    (h : ∀ (X : Finset (Fin n)) (σ : LitSubst n), NearInert T (2 * c * 3) X σ ↔
        InertOutside T X σ) :
    NearInertRemainder T ρ c k w b t R ↔ InertOutsideRemainder T ρ c k w b t R := by
  constructor
  · intro H A σ hres hpr hA
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_)) (H A σ hres hpr hA)
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, h1, (h _ σ).mpr h2, h3⟩
  · intro H A σ hres hpr hA
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_)) (H A σ hres hpr hA)
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, h1, (h _ σ).mp h2, h3⟩

end RandomXor

end Redundancy
