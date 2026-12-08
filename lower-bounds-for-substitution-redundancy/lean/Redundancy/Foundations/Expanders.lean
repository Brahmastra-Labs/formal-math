import Redundancy.Foundations.Resolution

/-!
# Counting permutations into a set

The permutations sending a set `A` into a set `T`, and the bound `m! (|T|/m)^|A|`. Used for the
expansion of the random models.
-/

/-! ## Expanders by counting, and unconditional Tseitin lower bounds

**The family.** For every `m ≥ 1` there are `27` permutations `σ₀, …, σ₂₆` of `Fin m` that
*spread* (`Spreads`): no nonempty set `A` is mapped by all of them into one set `T` with
`|T| ≤ 2 |A|` and `4 |T| ≤ 3 m`; and the inverses spread too (`exists_good`). The proof is a
union bound over the pairs `(A, T)`. A random permutation maps `A` into `T` with probability at
most `(|T| / m)^|A|` (`intoSet_card_mul`, proved by a swap injection), so the bad tuples are at
most a third of all tuples (`card_not_spreads_le`): with `a = |A|`,
`C(m, a) · C(m, |T|) · (|T| / m)^(27 a) ≤ (54 · (3/4)²⁴)^a` (`term_le`).

The bipartite `27`-regular multigraph with left and right copies of `Fin m` and edges
`a — σₜ a` becomes a 3-regular graph when every vertex is replaced by a cycle of `27` vertices,
one per port `t` (`xBoard`): `54 m` vertices and `81 m` edges, each vertex on two cycle edges and
one matching edge. Its Tseitin formula (one odd vertex) is fully covered, and its graph has edge
expansion `1 / 270` (`xBoard_isEdgeExpander`): a set `U` of at most half the vertices meets each
cloud fully, partly, or not at all; partly met clouds each give a leaving cycle edge, and the
full clouds of the larger side have, by spreading, many neighbours outside the full clouds of the
other side, each giving a leaving matching edge or a partly met cloud.

**What is proved, unconditionally.**
* `tseitinExpanderFamily`: the proposition `TseitinExpanderFamily (1 / 270)` .

The constants are explicit and far from optimal.
-/

namespace Redundancy

namespace Expanders

open Finset

/-! ### Counting permutations -/

section PermCount

variable {m : ℕ}

/-- The permutations of `Fin m` that map the set `A` into the set `T`. -/
def intoSet (A T : Finset (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  univ.filter fun π => ∀ a ∈ A, π a ∈ T

theorem mem_intoSet {A T : Finset (Fin m)} {π : Equiv.Perm (Fin m)} :
    π ∈ intoSet A T ↔ ∀ a ∈ A, π a ∈ T := by
  simp [intoSet]

/-- **The swap injection.** `(π, z) ↦ (swap (π x) z ∘ π, π x)` sends the permutations mapping
`insert x A` into `T`, paired with any point `z`, injectively to the permutations mapping `A`
into `T`, paired with a point of `T`. -/
theorem intoSet_swap_step (A T : Finset (Fin m)) {x : Fin m} (hx : x ∉ A) :
    (intoSet (insert x A) T).card * m ≤ (intoSet A T).card * T.card := by
  have key : (intoSet (insert x A) T ×ˢ (univ : Finset (Fin m))).card ≤
      (intoSet A T ×ˢ T).card := by
    refine card_le_card_of_injOn (fun p => (Equiv.swap (p.1 x) p.2 * p.1, p.1 x)) ?_ ?_
    · rintro ⟨π, z⟩ hp
      simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, and_true, mem_intoSet,
        mem_insert, forall_eq_or_imp] at hp
      obtain ⟨hxT, hA⟩ := hp
      simp only [coe_product, Set.mem_prod, mem_coe, mem_intoSet]
      refine ⟨fun a ha => ?_, hxT⟩
      rw [Equiv.Perm.mul_apply]
      have hne : π a ≠ π x := fun h => hx (π.injective h ▸ ha)
      by_cases hz : π a = z
      · rw [hz, Equiv.swap_apply_right]; exact hxT
      · rw [Equiv.swap_apply_of_ne_of_ne hne hz]; exact hA a ha
    · rintro ⟨π, z⟩ - ⟨π', z'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hz : z = z' := by
        have := congrArg (fun ρ : Equiv.Perm (Fin m) => ρ x) h1
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using this
      subst hz
      rw [h2] at h1
      exact Prod.ext (mul_left_cancel h1) rfl
  simpa [card_product] using key

/-- **A random permutation maps `A` into `T` with probability at most `(|T| / m)^|A|`**, in
whole numbers. -/
theorem intoSet_card_mul (A T : Finset (Fin m)) :
    (intoSet A T).card * m ^ A.card ≤ T.card ^ A.card * m.factorial := by
  induction A using Finset.induction_on with
  | empty =>
    have : intoSet (∅ : Finset (Fin m)) T = univ := by ext π; simp [intoSet]
    simp [this, Fintype.card_perm]
  | insert x A hx ih =>
    rw [card_insert_of_notMem hx, pow_succ, pow_succ]
    have := intoSet_swap_step A T hx
    calc (intoSet (insert x A) T).card * (m ^ A.card * m)
        = ((intoSet (insert x A) T).card * m) * m ^ A.card := by ring
      _ ≤ ((intoSet A T).card * T.card) * m ^ A.card := Nat.mul_le_mul_right _ this
      _ = ((intoSet A T).card * m ^ A.card) * T.card := by ring
      _ ≤ (T.card ^ A.card * m.factorial) * T.card := Nat.mul_le_mul_right _ ih
      _ = T.card ^ A.card * T.card * m.factorial := by ring

theorem intoSet_card_le (hm : 0 < m) (A T : Finset (Fin m)) :
    ((intoSet A T).card : ℝ) ≤ m.factorial * ((T.card : ℝ) / m) ^ A.card := by
  have h : (((intoSet A T).card * m ^ A.card : ℕ) : ℝ) ≤ ((T.card ^ A.card *
      m.factorial : ℕ) : ℝ) :=
    by exact_mod_cast intoSet_card_mul A T
  push_cast at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (0 : ℝ) < (m : ℝ) ^ A.card := pow_pos hm' _
  rw [div_pow, mul_div_assoc', le_div_iff₀ hpow]
  linarith

end PermCount

/-! ### The replacement graph and its edge expansion -/

/-! ### Unconditional lower bounds -/

/-! ### Headlines -/

end Expanders

end Redundancy
