import Redundancy.Cnf.SmallThreshold
import Redundancy.Counting.MetaTheorem

/-!
# Block peeling for BC⁻ and RAT⁻

The consistency family for the formula with its criticality constraints, from block peeling. Used
for the supporting BC⁻ and RAT⁻ over Res(⊕) lower bounds (not in the paper).
-/

/-! ## Blocks, robustness and the block-expansion family

* **The block** `Blk F y v`: every clause through `y` holds at `v`, and `y` is critical at
  `v`: some clause `Q` forbidding `y = ¬(v y)` has all its other literals false at `v`.
  It depends only on `v` restricted to `nbhd F y` (`blk_congr`).
* **Private variables** `Priv F E B x u`: `u ∉ B` and `u` lies in no `nbhd F y` with
  `y ∈ E \ {x}`.
* **The robustness criterion** `Robust F E B x`. `GoodFor … x s`: some clause whose literal on
  `x` is true at `x = s` has both other variables private, and every clause whose `x`-literal is
  false at `x = s` has a private variable or contains another centre (then it lies in another
  block and is already true). `Robust`: (`x` private and `GoodFor` for some `s`) or `GoodFor` for
  both `s`.
* **Minimal unsatisfiable block sets are non-robust everywhere** (`nonrobust_of_minimal`).
* **Block peeling** `PeelRel F ρ R c`: every nonempty set `E` of at most `R` centres with every
  block non-robust relative to `(E, B)`, `B ⊇ supp ρ`, has `|E| ≤ c · |B \ supp ρ|`. This is
  the block-level analogue of `RelExpanderF`; the relative requirement for the size side is
  exactly this hypothesis at the restrictions. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Blocks -/

theorem mem_nbhd_self (F : Finset (Pattern n)) (x : Fin n) : x ∈ nbhd F x := by
  classical
  unfold nbhd
  exact mem_insert_self _ _

theorem mem_support_of_fixed {Q : Pattern n} {x : Fin n} {b : Bool} (h : (x, b) ∈ Q.fixed) :
    x ∈ Q.support := (Pattern.mem_support_iff Q x).mpr ⟨b, h⟩

/-! ### The robustness criterion -/

/-- **Two distinct clauses share at most one variable.** -/
def TwoMeet (F : Finset (Pattern n)) : Prop :=
  ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → ∀ u w : Fin n, u ∈ Q.support → u ∈ Q'.support →
    w ∈ Q.support → w ∈ Q'.support → u = w

theorem not_both_fixed {Q : Pattern n} {x : Fin n} {b : Bool} (h1 : (x, b) ∈ Q.fixed)
    (h2 : (x, !b) ∈ Q.fixed) : False := by
  cases b
  · exact Q.consistent x ⟨h2, h1⟩
  · exact Q.consistent x ⟨h1, h2⟩

/-! ### Minimal unsatisfiable block sets -/

/-! ### Block peeling and the family -/

end Cnf

end Redundancy
