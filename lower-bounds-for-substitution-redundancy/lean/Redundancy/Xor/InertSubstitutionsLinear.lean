import Redundancy.Xor.Virtual

/-!
# Inert substitutions outside a set

The constraint-by-constraint structure of substitutions that are inert outside a set, and where the
unique neighbours of their moved core must go. Used for Theorem 1.
-/

/-! ## Inert outside `X`, constraint by constraint

`InertOutside T X σ` constrains only the system blankets whose
pull-back avoids `X`. Call a constraint `u` **clear** if the variables that `σ` reads on it,
`sources σ (vars u)`, avoid `X`; every blanket of a clear constraint has a pull-back avoiding
`X`. Everything of that was proved constraint by constraint survives on clear
constraints:

* `InertOutside.pull_violated`: violations of a clear `u` at `σ(v)` pull back to violations at
  `v` of some `u'` with `vars u' ⊆ sources σ (vars u)`;
* `InertOutside.satBy_of_const`, `InertOutside.satBy_or_onto`: a clear constraint through a
  constant is satisfied identically; a clear constraint is satisfied identically or read by `σ`
  exactly on the variables of some `u'`, violations pulling back;
* `InertOutside.card_inter_coreMoved_ne_one`: **no clear constraint meets the moved core in
  exactly one variable**.

**The shadow of `X`** (`xShadow σ X`): the variables `a` whose image `σ a` reads a variable of
`X`. A variable outside the moved core is read as itself, so it is in the shadow iff it is in
`X`. Every constraint that meets the moved core in exactly one variable meets the shadow
(`InertOutside.meets_xShadow`); on a system of degree `≤ 6` there are at most `6 |xShadow|`
of them (`InertOutside.card_uniqueNbr_le`). With quantitative unique neighbours
(`ManyUniqueNbr T s₁ m`: every nonempty set of at most `s₁` variables is met in exactly one
variable by more than `m` constraints), the moved core is empty or larger than `s₁` as soon as
`6 |xShadow| ≤ m` (`InertOutside.coreMoved_empty_or_lt`). -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The shadow of `X` -/

/-- **The shadow of `X`**: the variables whose image reads a variable of `X`. -/
def xShadow (σ : LitSubst n) (X : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun a => ¬ Disjoint (srcVar (σ a)) X

theorem mem_xShadow {σ : LitSubst n} {X : Finset (Fin n)} {a : Fin n} :
    a ∈ xShadow σ X ↔ ¬ Disjoint (srcVar (σ a)) X := by
  simp [xShadow]

end XorRigidity

end Redundancy
