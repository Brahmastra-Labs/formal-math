import Redundancy.Xor.AssembleGood
import Redundancy.Xor.RetractionsCount

/-!
# No large retractions

Good samples have no retraction moving more than `n/128` variables, with high probability. Used for
Theorem 1.
-/

/-! ## No large retractions on the layered systems

With `N = tkA · M`, `n = 3N`, `t = 3M`, `L = delL`:

* **Parameters.** `g₀ = retrG0 = 21600 · tkA` (heavy targets: at most `M/7200`), scale ratio and
  number of scales `K = m = retrK = 10⁶ · tkA`, fibre bound `retrG = g₀ K^K`, and `k₀ = M/800`
  light variables. For `1200 · delL ≤ M` the side conditions of `mem_lightBad_of_retr` hold
  (`GoodSample.card_movedSet_le`).
* **Good samples** (`GoodSample.noLargeRetr_of_not_lightBad`): the kept system of a good sample
  outside `lightBad (tkA·M) retrG (M/800)` has `NoLargeRetr … (n/128)`, for every charge vector. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-! ### Parameters and the deterministic step on good samples -/

/-- The first light scale: `21600 · tkA`. -/
def retrG0 : ℕ := 21600 * tkA

theorem exists_retrK : ∃ K : ℕ, K = 1000000 * tkA := ⟨_, rfl⟩

/-- The ratio and the number of scales: `10⁶ · tkA`. (Chosen, not defined by the numeral, so
that the tower `retrK ^ retrK` is never evaluated.) -/
noncomputable def retrK : ℕ := exists_retrK.choose

theorem retrK_eq : retrK = 1000000 * tkA := exists_retrK.choose_spec

/-- The fibre bound of the light witness: `retrG0 · retrK ^ retrK`. -/
noncomputable def retrG : ℕ := retrG0 * retrK ^ retrK

theorem retrK_pos : 0 < retrK := by rw [retrK_eq]; unfold tkA; norm_num

theorem one_le_retrG : 1 ≤ retrG :=
  Nat.mul_pos (by unfold retrG0 tkA; norm_num) (pow_pos retrK_pos _)

theorem one_le_lightC {g : ℕ} (hg : 1 ≤ g) : 1 ≤ lightC g := by
  have h3 : 0 < g ^ 3 := pow_pos hg 3
  exact Nat.mul_pos (by norm_num)
    (pow_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) h3)) 2)

/-! ### The mass of the light event -/

theorem light_arith {C E n k : ℕ} (hC : 1 ≤ C) (hk : 2 ≤ k) (hnE : n ≤ E * (k + 1))
    (hn : (C ^ E) ^ 2 ≤ n) (hn' : 101 ≤ n) : 100 * ((n + 1) * C ^ n) ≤ n ^ (2 * k) := by
  obtain ⟨B, hB⟩ : ∃ B, B = C ^ E := ⟨_, rfl⟩
  rw [← hB] at hn
  have hB1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow _ _ hC
  have h1 : C ^ n ≤ B ^ (k + 1) := by
    rw [hB, ← pow_mul]; exact Nat.pow_le_pow_right hC hnE
  have h2 : B ^ (k + 1) ≤ n ^ k := by
    calc B ^ (k + 1) ≤ B ^ (2 * k) := Nat.pow_le_pow_right hB1 (by omega)
      _ = (B ^ 2) ^ k := by rw [pow_mul]
      _ ≤ n ^ k := Nat.pow_le_pow_left hn k
  have h3 : 100 * (n + 1) ≤ n ^ k := by
    calc 100 * (n + 1) ≤ n ^ 2 := by nlinarith
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  calc 100 * ((n + 1) * C ^ n) = (100 * (n + 1)) * C ^ n := by ring
    _ ≤ n ^ k * n ^ k := Nat.mul_le_mul h3 (h1.trans h2)
    _ = n ^ (2 * k) := by rw [two_mul, pow_add]

theorem exists_retrE : ∃ E : ℕ, E = 2400 * tkA := ⟨_, rfl⟩

/-- The exponent `2400 · tkA` (chosen, so that no power with this exponent is evaluated). -/
noncomputable def retrE : ℕ := exists_retrE.choose

theorem retrE_eq : retrE = 2400 * tkA := exists_retrE.choose_spec

/-! ### The retraction event -/

/-! ### The residual of full SR⁻ without case (b1) -/

end RandomXor

end Redundancy
