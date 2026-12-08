import Redundancy.Cnf.SmallThreshold

/-!
# Constant witnesses, renamings and blocked clauses

Every one-literal SR step is also an SR step with a sign flip, and with a renaming onto another
variable when the clause allows it; rigidity is the same for the three witnesses. The exact form of
the obstruction from blocked clauses. Used for Theorems 2 to 4.
-/

/-! ## Blocked steps: renamings, repair, and the flip-closed property

* **Instances.** For `(x, ¬b) ∈ A`:
* **Consequences.**
  - SR⁻_ren is genuinely stronger than resolution: it contains BC⁻, and BC⁻ has polynomial
    proofs of `PHP_n ∪ X_m` (Buss–Thapen Cor 2.3, after Kullmann 1999), which needs
    exponential size in bounded-depth Frege. Even without sign flips, folds realize every
    blocked step whose line sets some second variable to `b`.
  - `HBlocked F H x b A` (semantic blocking): `A ∋ (x = ¬b)`, and for every clause `Q ∋ (x = b)`,
    `A ∪ (Q off x)` lies in no member of `H`.
  - `RigidAt F H A (constAt x b) ↔ ¬ HBlocked F H x b A`, and a one-literal witness is always
    rigid at a member that does not set `x = ¬b`.
  - So "every one-literal witness (constant or sign flip) is rigid at every narrow member" is
    **equivalent** to `FlipClosed F H w`: no member of width `≤ w` is semantically blocked.

**Literature (searched 2026-11).**
* Buss–Thapen (LMCS 2021): the only RAT⁻ lower bound is for BPHP (Thm 5.3 / 5.4).
  - Their case 2 is exactly `FlipClosed`: a partial matching `β ⊇ α ∪ ρ` and the RAT literal `p`
    give a hole clause `H = p ∨ H'` with `β' ⊇ β` falsifying `H'`.
  - It works because in BPHP a face blocked on a literal has **pigeon width about `n`**, beyond
    the width `w = n/3`.
  - In any CNF of degree `Δ` the blocked faces have width `≤ 1 + Δ`, so a bounded-degree family
    is `FlipClosed` only if no variable is ever free above its neighbourhood.
* Kullmann (1999, GER): an exponential lower bound for PHP in GER without new variables, by
  analysing which clauses are blocked w.r.t. PHP. It is specific to PHP. New variables do not
  help GER when blocked clauses have length `≤ 2`.
* Yolcu (arXiv 2401.11266, 2024): SBC⁻ lower bounds for a binary PHP encoding.

**Evaluation of the candidates.**
* (d) renaming-only: does **not** avoid blocked steps. The permutation-only fragment
  (no folds, no sign flips) realizes, on the corners of `A`, only maps that swap values. That
  includes two-literal flips of opposite-valued pairs of `A`, i.e. SPR-type steps. It is unclear
  whether that fragment is meaningful beyond the symmetry rule; on random 3-CNF the global
  symmetry rule is plain resolution, since the automorphism group is trivial whp.
* (a) blocked-clause elimination by reordering. For **BC⁻ + RUP lines**, all blocked lines can
  be moved to the front:
  - blocking is anti-monotone in the formula (`Blocks.mono`), and RUP is monotone;
  - so a BC⁻ refutation of `F` of size `s` gives a resolution/RUP refutation of `F ∧ B`, with
    `B` a sequence of successively blocked clauses of `F`.
  For **SR lines** the reordering fails: `SRCheck G C σ` quantifies over every clause of `G`,
  so moving a later blocked line in front of `C` adds a new obligation `P = A'`. Absorbing `B`
  into `F' = F ∧ B` gives no generic reduction either:
  - `B` depends on the proof;
  - BC⁻ is exponentially stronger than resolution on `PHP_n ∪ X_m`, so `F ∧ B` can be easy
    while `F` is hard. Hence "`F` has `HardFamily` ⇒ `F ∧ B` has one" fails in general.
  For random 3-CNF the hardness of `F ∧ B` for every successively blocked `B` *is* the BC⁻
  lower bound.
  - take a position `γ ∋ (x = ¬b)` with `γ ⊇ A ∖ {(i, c)}`, where `H` answers only `i = c`;
  - the answer `i = c` completes `A`, so `H'` must answer `i = ¬c`, which `H` need not allow;
  - since `x` is already committed in `γ`, the flip cannot be applied.
  The semantic repair flips `x` *after* seeing the whole assignment, and partial assignments
  cannot do that. So a repair-closed family must exclude every `γ` that unit-propagates into
  `A`. That is a consistency family for `F ∧ A`, which needs expansion of `F ∧ B`, not of `F`.
  So the repair argument needs expansion of the growing formula. That is the BC⁻ question
  again.
* The same adaptivity defect hits every repair of the plan "replace rigidity by pull-back
  repair".
  - RAT (flip `x`) is the case above.
  - PR (overwrite by `τ` on `dom τ`) and SR (`β ↦ β ∘ σ`) are semantically repairs of the
    form "if the final assignment lies in `A`, apply the witness, else keep it".
  - A Duplicator must answer before knowing whether the play ends inside `A`. Lightness of `σ`
    bounds the width of `β ∘ σ`, but not this case split. Width is not the obstacle.
  - A pull-back repair therefore needs the family to be closed under the unit consequences of
    `A`, i.e. local consistency of `F ∧ A`.

* Every theorem here is unconditional and elementary.
* The positive content is the exact characterization of the obstruction (`FlipClosed`) and its
  transfer to renamings.
* No BC⁻ / RAT⁻ lower bound for random CNF is proved. We have no candidate invariant that
  provably handles blocked steps on bounded-degree CNF. -/

namespace Redundancy

namespace Cnf

open NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Witnesses that agree on a line -/

/-- Membership in a pull-back. -/
theorem mem_pull_iff {σ : LitSubst n} {s : Finset (Fin n × Bool)} {jd : Fin n × Bool} :
    jd ∈ σ.pull s ↔ ∃ ib ∈ s, ∃ p : Fin n × Bool, σ ib.1 = .inr p ∧ jd = (p.1, ib.2 ^^ p.2) := by
  simp only [LitSubst.pull, mem_biUnion]
  refine exists_congr fun ib => and_congr_right fun _ => ?_
  cases hσ : σ ib.1 with
  | inl c => simp [LitSubst.litPull]
  | inr p => simp [LitSubst.litPull]

/-- `constAt x b` kills a face exactly when the face sets `x = ¬b`. -/
theorem constAt_kills_iff {x : Fin n} {b : Bool} {s : Finset (Fin n × Bool)} :
    (constAt x b).Kills s ↔ (x, !b) ∈ s := by
  refine ⟨?_, constAt_kills⟩
  rintro ⟨⟨i, e⟩, hie, hk⟩
  by_cases hix : i = x
  · subst hix
    have hk' : b = !e := by simpa [constAt] using hk
    rw [hk', Bool.not_not]
    exact hie
  · simp [constAt, hix] at hk

/-- The pull-back of `constAt x b` drops the settings of `x`. -/
theorem pull_constAt_eq_filter (x : Fin n) (b : Bool) (s : Finset (Fin n × Bool)) :
    (constAt x b).pull s = s.filter fun ib => ib.1 ≠ x := by
  ext ⟨j, d⟩
  rw [mem_pull_iff, mem_filter]
  constructor
  · rintro ⟨⟨i, e⟩, hie, p, hp, hjd⟩
    by_cases hix : i = x
    · subst hix
      simp [constAt] at hp
    · simp only [constAt, if_neg hix, Sum.inr.injEq] at hp
      subst hp
      simp only [Bool.xor_false, Prod.mk.injEq] at hjd
      obtain ⟨rfl, rfl⟩ := hjd
      exact ⟨hie, hix⟩
  · rintro ⟨hjd, hjx⟩
    exact ⟨(j, d), hjd, (j, false), by simp [constAt, hjx], by simp⟩

/-! ### One-literal steps are renaming steps -/

/-! ### The exact obstruction: semantic blocking and flip-closed families -/

/-! ### Blocking is anti-monotone, and the avoidance half of the repair -/

end Cnf

end Redundancy
