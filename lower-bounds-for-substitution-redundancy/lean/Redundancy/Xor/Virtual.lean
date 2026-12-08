import Redundancy.Xor.NearAutomorphisms

/-!
# Virtual constraints

Inertness outside a set, and the exclusion of virtual constraints on systems without excess up to
nine constraints. Used for Theorem 1.
-/

/-! ## No virtual constraints without excess up to nine

* `InertOutside T X σ` is `NearInert T r X σ` **minus the virtual disjunct**: every
  system blanket whose pull-back avoids `X` is killed, pulls back to a contradictory set, or onto
  a superset of a system blanket.
* `no_virtual` (**arithmetic**). Interior variables of `K` are read at least twice, so
  `2 |vars K| ≤ 3 |K| + |bdry K|` (`two_mul_card_biUnion_le`). If `|bdry K| ≤ 3` and `K` has no
  excess (`2 |K| ≤ |vars K|`), then `4 |K| ≤ 3 |K| + 3`, i.e. `|K| ≤ 3`. By `virtual_shape`
  (local sparsity at four, three boundary variables below `28`, `5/3` expansion up to `41`), a
  virtual constraint has `5 ≤ |K| ≤ 9`; so no excess up to nine excludes it. The check, for each
  `|K| = 5, …, 9`: `|vars K| ≤ ⌊(3|K| + 3)/2⌋ = 9, 10, 12, 13, 15 ≤ 2|K| − 1 = 9, 11, 13, 15, 17`.
* `nearInert_iff_inertOutside`: on such systems `NearInert T r X σ ↔ InertOutside T X σ` for all
  `r ≤ 42`, `X`, `σ`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Inert outside `X`.** Every system blanket whose pull-back avoids `X` is killed, pulls back
to a contradictory set, or onto a superset of a system blanket. This is `NearInert` without the
virtual disjunct. -/
def InertOutside (T : ParityBoard n ι) (X : Finset (Fin n)) (σ : LitSubst n) : Prop :=
  ∀ Q ∈ board T, Disjoint (litVars (σ.pull Q.fixed)) X →
    σ.Kills Q.fixed ∨ Contra (σ.pull Q.fixed) ∨ (∃ Q' ∈ board T, Q'.fixed ⊆ σ.pull Q.fixed)

omit [DecidableEq ι] in
/-- Inert outside a set implies near-inert outside it, for every radius. -/
theorem InertOutside.nearInert {T : ParityBoard n ι} {X : Finset (Fin n)} {σ : LitSubst n}
    (h : InertOutside T X σ) (r : ℕ) : NearInert T r X σ := by
  intro Q hQ hd
  rcases h Q hQ hd with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

omit [DecidableEq ι] in
/-- **Without virtual constraints of fewer than `r` constraints on at most three variables,
near-inert is inert outside.** -/
theorem nearInert_iff_inertOutside_of_noVirtual {T : ParityBoard n ι} {r : ℕ}
    (hV : ∀ (K : Finset ι) (Y : Finset (Fin n)), 2 ≤ K.card → K.card < r → Y.card ≤ 3 →
      ¬ bdry T K ⊆ Y)
    (X : Finset (Fin n)) (σ : LitSubst n) : NearInert T r X σ ↔ InertOutside T X σ := by
  refine ⟨fun h Q hQ hd => ?_, fun h => h.nearInert r⟩
  rcases h Q hQ hd with h | h | h | ⟨K, h2, hr, hsub⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd hsub (hV K _ h2 hr (card_litVars_pull_le hQ σ))

omit [Fintype ι] [DecidableEq ι] in
/-- **No virtual constraints without excess up to nine.** On systems with local sparsity at
four, three boundary variables below `28`, `5/3` expansion up to `41` and no excess up to nine
constraints, no set of `2 ≤ |K| < 42` constraints has its boundary among three variables. -/
theorem no_virtual {T : ParityBoard n ι} (hLS : LocallySparse T 4)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ 41 → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hX : ∀ E : Finset ι, E.Nonempty → E.card ≤ 9 → 2 * E.card ≤ (E.biUnion (vars T)).card)
    {K : Finset ι} {Y : Finset (Fin n)} (h2 : 2 ≤ K.card) (h42 : K.card < 42) (hY : Y.card ≤ 3) :
    ¬ bdry T K ⊆ Y := by
  classical
  intro hsub
  obtain ⟨hbY, h5, h9⟩ := virtual_shape hLS hLB hG h2 h42 hY hsub
  have hne : K.Nonempty := card_pos.mp (by omega)
  have hv := two_mul_card_biUnion_le T K
  have hx := hX K hne h9
  have hb : (bdry T K).card ≤ 3 := hbY ▸ hY
  omega

omit [DecidableEq ι] in
/-- **The virtual disjunct is void** on systems without excess up to nine (and the hypotheses of
`virtual_shape`): `NearInert T r X σ ↔ InertOutside T X σ` for every `r ≤ 42`. -/
theorem nearInert_iff_inertOutside {T : ParityBoard n ι} (hLS : LocallySparse T 4)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ 41 → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hX : ∀ E : Finset ι, E.Nonempty → E.card ≤ 9 → 2 * E.card ≤ (E.biUnion (vars T)).card)
    {r : ℕ} (hr : r ≤ 42) (X : Finset (Fin n)) (σ : LitSubst n) :
    NearInert T r X σ ↔ InertOutside T X σ := by
  classical
  exact nearInert_iff_inertOutside_of_noVirtual
    (fun K Y h2 hK hY => no_virtual hLS hLB hG hX h2 (by omega) hY) X σ

end XorRigidity

end Redundancy
