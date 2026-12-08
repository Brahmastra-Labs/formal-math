import Redundancy.Cnf.Critical.Parameters

/-!
# Width parameters of the two-critical-clause argument

The line-width threshold and the width of the restrictions at which the families of Theorem 2 are
applied, with the inequalities between them.
-/

/-! ## The merged lower bound with two-fold criticality

* `mgT P N = w / (restrM P + 1)`: the number of moved variables that is absorbed. Linear in `n`.
* The large-witness condition: there are restrictions with adapted `2`-crit-respecting families,
  spread at
  exponent `b`, at which every witness with at least `g` exceptional clauses and no small core
  is rigid on average. Its first three clauses hold with high probability by the package; the
  content is the last clause.

**How local deficit / map bound enter.** A witness moving more than `mgT` variables has at least `g`
exceptional
clauses (`le_excSet_of_moved`): up to `sparseR / 2P` moved variables by near-rigidity alone
(`card_excSet_ge`, no local deficit / map bound), above by local deficit and map bound
(`exc_large_of_mapBound`). -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset

open _root_.Redundancy.Cnf.Sparse

variable {n : ℕ}

namespace Sparse

open Redundancy.Cnf.Sparse

open Filter

variable {P N : ℕ}

/-! ### The absorbed range -/

/-- **The absorbed number of moved variables**, linear in `n`. -/
def mgT (P N : ℕ) : ℕ := restrWd P N / (restrM P + 1)

theorem mgT_room (P N : ℕ) : restrWd P N + mgT P N * (restrM P + 1) ≤ restrK P N := by
  have h := Nat.div_mul_le_self (restrWd P N) (restrM P + 1)
  unfold mgT
  unfold restrWd at h ⊢
  omega

theorem two_mgT_le (P N : ℕ) : 2 * mgT P N ≤ bcDupRexp P N := by
  have h1 : mgT P N ≤ restrWd P N := Nat.div_le_self _ _
  have h2 : restrK P N ≤ bcDupR P N := Nat.div_le_self _ _
  have h3 : bcDupR P N ≤ bcDupRexp P N := Nat.div_le_self _ _
  unfold restrWd at h1
  omega

/-! ### Full SR⁻ from a large-witness hypothesis -/

/-- **The linear number of exceptional clauses** of a witness moving more than `mgT P N`
variables. -/
def mgG (P N γd μd : ℕ) : ℕ :=
  min ((P - 4) * (mgT P N + 1)) ((sparseR (2 * P) (N * 3) / (2 * P) + 1) / (8 * γd * μd))

end Sparse

end Critical

end Cnf

end Redundancy
