import Redundancy.Xor.Propagation.SPRReduction
import Redundancy.Models.LayeredXor.Basic

/-!
# Boundary variables of small constraint sets

The random 3-XOR systems keeping the no-excess event: small sets of constraints have at least three
boundary variables. Used for Theorem 1 and Proposition 10.
-/

/-! ## Boundaries of small sets on the layered systems

`three_le_bdry` (any system): local sparsity at four, no excess up to eight
(`j ≤ 8` constraints read at least `2j` variables) and `5/3` expansion up to `27` give at least
three boundary variables to every nonempty set of fewer than `28` constraints (from
`2 |vars E| ≤ 3 |E| + |∂E|`). `prBoardFamily` reruns `tkBoardFamily_cut` and also keeps
`NoExcess`, the variable bound `m ≤ 2n`, and cut expansion avoiding a set. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **Three boundary variables on small sets.** -/
theorem three_le_bdry {T : ParityBoard n ι} (hLS : LocallySparse T 4)
    (hX : ∀ E : Finset ι, E.Nonempty → E.card ≤ 8 → 2 * E.card ≤ (E.biUnion (vars T)).card)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ 27 → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (K : Finset ι) (hK : K.Nonempty) (hK28 : K.card < 28) : 3 ≤ (bdry T K).card := by
  classical
  have h2 := two_mul_card_biUnion_le T K
  have hpos := hK.card_pos
  by_cases h4 : K.card ≤ 4
  · have := hLS K hK h4
    omega
  by_cases h8 : K.card ≤ 8
  · have := hX K hK h8
    omega
  · have := hG K hK (by omega)
    omega

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

theorem kept_noExcess {N : ℕ} {ω : Sample N} (hx : NoExcess ω) (χ : Kept ω → Bool) :
    ∀ E : Finset (Kept ω), E.Nonempty → E.card ≤ 8 →
      2 * E.card ≤ (E.biUnion (vars (keptBoard ω χ))).card := by
  intro E hE h8
  have := hx (E.map (Function.Embedding.subtype _)) (by rw [card_map]; exact hE.card_pos)
    (by rwa [card_map])
  rwa [card_map, ← biUnion_kept ω χ] at this

theorem noExcess_reindex {n : ℕ} {ι κ : Type*} {T : ParityBoard n ι} (e : κ ≃ ι)
    (h : ∀ E : Finset ι, E.Nonempty → E.card ≤ 8 → 2 * E.card ≤ (E.biUnion (vars T)).card) :
    ∀ E : Finset κ, E.Nonempty → E.card ≤ 8 →
      2 * E.card ≤ (E.biUnion (vars (reindex T e))).card := by
  classical
  intro E hE hc
  have := h (E.map e.toEmbedding) hE.map (by rwa [card_map])
  rwa [card_map, ← biUnion_reindex] at this

end RandomXor

end Redundancy
