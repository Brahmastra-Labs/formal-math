import Redundancy.Cnf.Sparse.Signs
import Redundancy.Cnf.LocalDeficit.NearRigidLarge

/-!
# Local deficit from paired signs

For every choice of the variable sets of the clauses, all but an exponentially small fraction of the
sign vectors give local deficit. Used for Theorem 2.
-/

/-! ## The local deficit of the layered CNF

Fix the permutations `π`, a corner `v` and a set `K` of positions.

  `#{s : ¬ LocalDeficit (layF (π, s)) γn γd T} ≤ 8^{NP} · 4 a^{−D} z^{−γd} 2^{−T}`,

  for **every** permutation tuple `π` with at most `D` deleted positions. The union is over
  all sets `M` with `|M| ≥ T` (adversarial `M`), and `LocalDeficit` quantifies over all local
  recolourings, so decorations and any other map shape are covered.

**Constants.**
* **γ = 1/4**, so `8γ = 2 > μ = 3/2 + δ` for `δ < 1/2`. With `T = ε n` the side condition is
  `72 e (575/648)^{⌊2P/3⌋} ≤ ε`, i.e. `⌊2P/3⌋ ≥ ln(72e/ε) / ln(648/575)`, where
  `ln(648/575) ≈ 0.1195` and `ln(72e) ≈ 5.277`. So `P₀ = 125` for `ε = 10⁻²` and
  `P₀ = 153` for `ε = 10⁻³`.
* **γ as an increasing function of `P`.** Keep `y = 1/81`, let `z = 81^{−1/γd}`, and take any
  `γ = γn/γd` with `γ ≤ (0.1195 ⌊2P/3⌋ − ln(8e/ε)) / (2 ln 81)`, where `2 ln 81 ≈ 8.79`. This is
  linear in `P`.
* **Failure fraction.** `4 · 81^{…}` times `(648/575)^D 2^{−εn}`; it tends to `0` when
  `D ≤ 5 ε n`, say.

* `γ` is far from the truth. The deficit per variable is about `P/12` (one eighth of the
  clauses meeting `M`), and this bound only uses `⌊2P/3⌋` positions per variable together with
  a crude `y`.
* The number `D` of deleted positions is a hypothesis about `π`. -/

namespace Redundancy

namespace Cnf

/-! ### Markov over corners (any CNF) -/

open Finset

variable {n : ℕ}

/-- Corners agreeing with `a` off `M`: at most `2^{|M|}`. -/
theorem card_agree_le (M : Finset (Fin n)) (a : Vertex n) :
    ((univ : Finset (Vertex n)).filter fun w => ∀ i ∉ M, w i = a i).card ≤ 2 ^ M.card := by
  classical
  have h := card_le_card_of_injOn (s := (univ : Finset (Vertex n)).filter
      fun w => ∀ i ∉ M, w i = a i) (t := (univ : Finset (M → Bool)))
    (fun w => fun i : M => w i) (fun _ _ => mem_univ _) (by
      intro w hw w' hw' h
      funext i
      by_cases hi : i ∈ M
      · exact congrFun h ⟨i, hi⟩
      · rw [(mem_filter.mp hw).2 i hi, (mem_filter.mp hw').2 i hi])
  simpa [Fintype.card_fun, Fintype.card_bool] using h

end Cnf

end Redundancy
