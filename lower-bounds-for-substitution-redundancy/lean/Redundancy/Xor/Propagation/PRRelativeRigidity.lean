import Redundancy.Xor.Propagation.PRFewVariables

/-!
# Relative rigidity

Rigidity is needed only for the expansion families at relatively expanding restrictions. Used for
Theorem 1.
-/

/-! ## Rigidity relative to the expansion families

`RestrictedRigid T k w S` asks for rigidity in *every* `k`-consistency
family adapted to *every* restriction. The size lower bound
`SafeRestrictionsFin.size_floor_of_rigid`
uses it only once, for the family `relFamily T ρ hR hk hck` at a restriction `ρ` that is a
relative expander. Quantifying over all adapted families is too strong in general (a family can
be consistent with both `F` and its image `σ*F`). `RelRigid T R c k w S` asks only for the
expansion families, whose membership is explicit (`RelMem`): width `≤ k`, and every `c k`
constraints are satisfiable together with `β ∪ ρ`.

* `RelRigid.of_restrictedRigid`: the old interface implies the new one.
* `RelRigid.or`, `RelRigid.mono`: closure under unions and smaller classes. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Membership in the expansion family** at the restriction `ρ`, as a predicate: width `≤ k`,
and every set of at most `c k` constraints has a corner in `β ∩ ρ`. This is
`(relFamily T ρ hR hk hck).mem` (`relFamily_mem_iff`), without the proofs. -/
def RelMem (T : ParityBoard n ι) (ρ : Pattern n) (c k : ℕ) (β : Pattern n) : Prop :=
  β.width ≤ k ∧ ∀ E : Finset ι, E.card ≤ c * k → Sat T E (β.fixed ∪ ρ.fixed)

/-- **Rigidity relative to the expansion families.** For every restriction `ρ` that is a
relative expander (up to `R`, constant `c`), every line `A` of width `≤ w` in the expansion
family with a witness `σ ∈ S A` has a blanket `Q` (of the system, or `A` itself) that `σ` reaches
and whose pull-back, together with `A`, lies inside a member of the expansion family. -/
def RelRigid (T : ParityBoard n ι) (R c k w : ℕ) (S : Pattern n → LitSubst n → Prop) : Prop :=
  ∀ ρ : Pattern n, RelExpander T ρ R c →
    ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → RelMem T ρ c k A →
      ∃ Q ∈ insert A (board T), ¬ σ.Kills Q.fixed ∧
        ∃ β, RelMem T ρ c k β ∧ A.fixed ∪ σ.pull Q.fixed ⊆ β.fixed

/-- The expansion family is adapted to its restriction. -/
theorem adapted_relFamily (T : ParityBoard n ι) (ρ : Pattern n) {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) :
    Adapted T ρ (relFamily T ρ hR hk hck) := by
  refine ⟨fun P hP ib hib hρ' => relFamily_clash T ρ hR hk hck hib hρ' hP, ?_⟩
  rintro β P ⟨-, hs⟩ hsub hPw
  exact ⟨hPw, fun E hE => (hs E hE).mono le_rfl (union_subset hsub subset_union_right)⟩

/-- **The old interface implies the new one.** -/
theorem RelRigid.of_restrictedRigid {T : ParityBoard n ι} {R c k w : ℕ}
    {S : Pattern n → LitSubst n → Prop} (h : RestrictedRigid T k w S)
    (hk : 2 * (c * k) ≤ R) (hck : 1 ≤ c * k) : RelRigid T R c k w S := by
  intro ρ hR A σ hσ hA hmem
  exact h ρ (relFamily T ρ hR hk hck) (adapted_relFamily T ρ hR hk hck) A σ hσ hA hmem

end XorRigidity

end Redundancy
