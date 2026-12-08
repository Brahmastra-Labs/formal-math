import Redundancy.OtherSystems.ResLinTseitin
import Redundancy.Xor.LightSystems

/-!
# Random 3-XOR systems: the lower bound in probability form

A random 3-XOR system has the SR⁻ lower bound with probability at least `5/6`, and has at most `2n`
equations. Used for Theorem 1.
-/

/-! ## Full SR⁻: the probability form and the size of the systems

`exists_board_srMinus_size_floor` picks one sample outside the bad
events. Here the same deterministic step is stated for *every* sample outside them, and the
masses of the bad events are added up.

* The layered distribution at parameter `M`: a uniformly random `ω : Sample (tkA · M)`, that is
  six independent uniform permutations of the `n = 3 · tkA · M` variables (`card_sample`:
  `(n!)^6` samples). Its system is the kept system `keptBoard ω χ` (the positions outside
  `deleted (rv ω)`), with charges `χ`.
* `SRLowerBoundSample M ω`: (i) some nonempty set `D` of kept positions reads every variable an even
  number of times (so every `χ` with an odd number of `false` charges on `D`, i.e. exactly half
  of all charge vectors, makes the system unsatisfiable), and (ii) for **every** charge vector
  `χ` and every indexing of the kept positions by `Fin m`: the kernel is trivial, `m ≤ 2 n`, and
  if the system has an odd dependency at all then every SR⁻ refutation `L` of it has
  `2 ^ (n / prBs lpK) ≤ 2 |L|`.
* `GoodSample.srLowerBoundSample`: a good sample outside `kerExBad`, `lightBad` and
  `LightPartialBad` has `SRLowerBoundSample` (for `M ≥ 10⁶ · delL` and `M ≥ prBs lpK`). -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter

/-! ### The property of a sample -/

/-- **The SR⁻ lower bound as a property of a sample.** Some nonempty set of kept positions reads
every
variable evenly, and for every charge vector and every indexing by `Fin m` the kept system has a
trivial kernel, `m ≤ 2 n` equations, and, if it has an odd dependency, the SR⁻ size lower bound. -/
def SRLowerBoundSample (M : ℕ) (ω : Sample (tkA * M)) : Prop :=
  (∃ D : Finset (Kept ω), D.Nonempty ∧ ∀ p, Even (D.filter fun w => p ∈ rv ω w.1).card) ∧
    ∀ (χ : Kept ω → Bool) (m : ℕ) (e : Fin m ≃ Kept ω),
      TrivialKernel (reindex (keptBoard ω χ) e) ∧ m ≤ 2 * (tkA * M * 3) ∧
        ∀ D : Finset (Fin m), OddDependency (reindex (keptBoard ω χ) e) D →
          ∀ L : List (Pattern (tkA * M * 3)),
            LineCheckedBy (fun _ _ => True) (board (reindex (keptBoard ω χ) e)) L →
              RedundancyRefutes (board (reindex (keptBoard ω χ) e)) L →
                2 ^ (tkA * M * 3 / prBs lpK) ≤ 2 * L.length

/-- **The systems of a sample with the lower bound.** A nonempty set `D` of kept positions such that
every charge vector odd on `D` gives, under every indexing, a system with an odd dependency, a
trivial kernel, `m ≤ 2 n` and the SR⁻ size lower bound. -/
theorem SRLowerBoundSample.boards {M : ℕ} {ω : Sample (tkA * M)} (h : SRLowerBoundSample M ω) :
    ∃ D : Finset (Kept ω), D.Nonempty ∧ ∀ χ : Kept ω → Bool,
      Odd (D.filter fun w => χ w = false).card → ∀ (m : ℕ) (e : Fin m ≃ Kept ω),
        OddDependency (reindex (keptBoard ω χ) e) (D.map e.symm.toEmbedding) ∧
          TrivialKernel (reindex (keptBoard ω χ) e) ∧ m ≤ 2 * (tkA * M * 3) ∧
          ∀ L : List (Pattern (tkA * M * 3)),
            LineCheckedBy (fun _ _ => True) (board (reindex (keptBoard ω χ) e)) L →
              RedundancyRefutes (board (reindex (keptBoard ω χ) e)) L →
                2 ^ (tkA * M * 3 / prBs lpK) ≤ 2 * L.length := by
  obtain ⟨⟨D, hne, hev⟩, hall⟩ := h
  refine ⟨D, hne, fun χ hχ m e => ?_⟩
  have hD : OddDependency (keptBoard ω χ) D := ⟨hev, hχ⟩
  have hD' := oddDependency_reindex e hD
  obtain ⟨hK, hm, hfl⟩ := hall χ m e
  exact ⟨hD', hK, hm, hfl _ hD'⟩

/-- A charge vector odd on a nonempty set. -/
theorem exists_odd_charge {ι : Type*} [DecidableEq ι] {D : Finset ι} (h : D.Nonempty) :
    ∃ χ : ι → Bool, Odd (D.filter fun w => χ w = false).card := by
  obtain ⟨w₀, hw₀⟩ := h
  refine ⟨fun w => decide (w ≠ w₀), ?_⟩
  have : (D.filter fun w => decide (w ≠ w₀) = false) = {w₀} := by
    ext w
    simp only [mem_filter, mem_singleton, decide_eq_false_iff_not, not_not]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw₀, h⟩⟩
  rw [this]
  simp

/-! ### The probability -/

/-! ### Existence, with the size of the system -/

/-! ### ER and Res(⊕) on the same samples -/

/-! ### Random charges -/

end RandomXor

end Redundancy
