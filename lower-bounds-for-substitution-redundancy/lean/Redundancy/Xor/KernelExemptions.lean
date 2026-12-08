import Redundancy.Xor.DefectCore
import Redundancy.Xor.KernelExemptionsCount

/-!
# The kernel with exemptions

The kernel statement with exemptions on the kept system of a good sample. Used for Theorem 1.
-/

/-! ## Exemptions and five readers on the kept system

Outside `kerExBad M` the sample has `TKOK ω (M / 256 + delL) (18 M)`.

* `TKOK.mono`: fewer exemptions and larger sets are weaker.
* `kept_kerEx`, `kept_kerEx_reindex`: with at most `d` deleted positions, `TKOK ω (L + d) s₀`
  gives the kernel statement of `movesAtMost_of_core_small` on the kept system, with `L`
  exempt constraints, under every indexing of the constraints.
* `kept_five_readers_reindex`: every variable has at least five readers on the reindexed kept
  system (from `five_le_card_readers`).
* `SRKerExProps T`: five readers per variable, and every set of at least `6 (n / tkA)` variables
  is read oddly by a constraint outside any `n / 2^40` given ones. `GoodSample.kerExProps`: the
  reindexed kept system of a good sample outside `kerExBad M` has it; `SRKerExProps.withCharge`.
* `movesAtMost_of_core_small_board`: `movesAtMost_of_core_small` with every system hypothesis
  supplied by `SRBoardProps` and `SRKerExProps`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter

variable {N : ℕ}

/-! ### The sample level -/

/-- Fewer exemptions and larger sets are weaker. -/
theorem TKOK.mono {ω : Sample N} {L L' s₀ s₀' : ℕ} (h : TKOK ω L s₀) (hL : L' ≤ L)
    (hs : s₀ ≤ s₀') : TKOK ω L' s₀' :=
  fun S hS O hO => h S (hs.trans hS) O (hO.trans hL)

/-! ### The kept system -/

/-- **Exemptions on the kept system.** With at most `d` deleted positions, the sample-level
statement with `L + d` exemptions gives the system-level one with `L`. -/
theorem kept_kerEx {ω : Sample N} {L d s₀ : ℕ} (hd : DelOK ω d) (htk : TKOK ω (L + d) s₀)
    (χ : Kept ω → Bool) :
    ∀ S : Finset (Fin (N * 3)), s₀ ≤ S.card → ∀ O : Finset (Kept ω), O.card ≤ L →
      ∃ u, u ∉ O ∧ Odd (vars (keptBoard ω χ) u ∩ S).card := by
  classical
  intro S hS O hO
  obtain ⟨k, hk, hodd⟩ := htk S hS (O.map (Function.Embedding.subtype _) ∪ deleted (rv ω)) (by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map]
    exact Nat.add_le_add hO hd)
  rw [Finset.mem_union, not_or] at hk
  refine ⟨⟨k, hk.2⟩, fun hu => hk.1 ?_, hodd⟩
  exact Finset.mem_map.mpr ⟨⟨k, hk.2⟩, hu, rfl⟩

/-- The same under every indexing of the constraints. -/
theorem kept_kerEx_reindex {ω : Sample N} {L d s₀ : ℕ} (hd : DelOK ω d)
    (htk : TKOK ω (L + d) s₀) (χ : Kept ω → Bool) {m : ℕ} (e : Fin m ≃ Kept ω) :
    ∀ S : Finset (Fin (N * 3)), s₀ ≤ S.card → ∀ O : Finset (Fin m), O.card ≤ L →
      ∃ u, u ∉ O ∧ Odd (vars (reindex (keptBoard ω χ) e) u ∩ S).card := by
  classical
  intro S hS O hO
  obtain ⟨w, hw, hodd⟩ := kept_kerEx hd htk χ S hS (O.map e.toEmbedding) (by
    rwa [Finset.card_map])
  refine ⟨e.symm w, fun hu => hw ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨e.symm w, hu, by simp⟩
  · rw [vars_reindex, Equiv.apply_symm_apply]
    exact hodd

/-- **Five readers per variable** on the reindexed kept system. -/
theorem kept_five_readers_reindex {ω : Sample N} (hx : NoExcess ω) (χ : Kept ω → Bool) {m : ℕ}
    (e : Fin m ≃ Kept ω) (p : Fin (N * 3)) :
    5 ≤ (univ.filter fun u => p ∈ vars (reindex (keptBoard ω χ) e) u).card := by
  rw [readers_reindex]
  exact five_le_card_readers hx χ p

/-! ### The companion system property -/

/-- **The companion of `SRBoardProps`**: five readers per variable, and every set of at least
`6 (n / tkA)` variables is read oddly by a constraint outside any `n / 2^40` given ones. -/
def SRKerExProps {n m : ℕ} (T : ParityBoard n (Fin m)) : Prop :=
  (∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card) ∧
    ∀ S : Finset (Fin n), 6 * (n / tkA) ≤ S.card → ∀ O : Finset (Fin m), O.card ≤ n / 2 ^ 40 →
      ∃ u, u ∉ O ∧ Odd (vars T u ∩ S).card

end RandomXor

namespace XorRigidity

open NearAutomorphism XorExpansion Finset RandomXor

/-- **The small-core branch on the systems**: `movesAtMost_of_core_small` with the system
hypotheses supplied by `SRBoardProps` and `SRKerExProps`. A substitution with the two rules
whose core has at most `7 (n / tkA) + 18` variables moves at most `216 · 19^r |A|` variables, as
soon as `1296 · 19^r |A| ≤ n / 2^40`. -/
theorem movesAtMost_of_core_small_board {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (hB : SRBoardProps T D) (hK : SRKerExProps T) {r : ℕ}
    {A : Finset (Fin n)} {σ : LitSubst n} (h1 : OntoRule T σ) (h2 : FoldRule T r A σ)
    (hcore : (coreMoved σ).card ≤ 7 * (n / tkA) + 18)
    (hL : 1296 * (19 ^ r * A.card) ≤ n / 2 ^ 40) :
    MovesAtMost (216 * (19 ^ r * A.card)) σ := by
  obtain ⟨-, -, -, -, hdeg, hexp, hLS, -⟩ := hB
  have hle : n / 2 ^ 40 ≤ n / tkA :=
    Nat.div_le_div_left (by unfold tkA; norm_num) (by unfold tkA; norm_num)
  exact movesAtMost_of_core_small (hLS.mono (by norm_num)) hdeg hK.1 hexp h1 h2 hK.2
    (s₁ := 7 * (n / tkA) + 18) (by omega) hcore hL (by omega)

end XorRigidity

end Redundancy
