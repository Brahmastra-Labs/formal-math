import Redundancy.Spare.PermissiveSteps
import Redundancy.Bridge.LowerBounds
import Redundancy.Deletion.KeepInputSystems
import Redundancy.Bridge.Spare

/-!
# Theorem 9 with the rule of Buss and Thapen in the hypothesis

A lower bound for DSR⁻ refutations that keep the input gives the lower bound for derivations
by the permissive rule, with the exponent lowered by `⌈log₂(n + 1)⌉`, and hence the lower bound
with spare variables of Theorem 9.
-/

namespace Redundancy

namespace PermissiveSteps

open Clausal Systems Finset Redundancy Cnf KeepInput

variable {n : ℕ}

/-- **A `DelKeep` derivation on faces is a `Keep` derivation by the permissive rule**, with as
many additions; the witness `σ` of a step becomes `ofLit σ`. -/
theorem keep_of_delKeep {base : Finset (Pattern n)} {S : Pattern n → LitSubst n → Prop}
    {W : Subst n → Prop} (hS : ∀ A σ, S A σ → W (ofLit σ)) {G : Finset (Pattern n)}
    {L : List (Pattern n)} (h : DelKeep S base G L) :
    Keep (fun _ => True) (Perm W) (cnfOf base) (cnfOf G) L.length := by
  induction h with
  | start => exact .start
  | @sieve G L A _ hs ih =>
    rw [cnfOf_insert, List.length_cons]
    exact .add ih (not_tautology_clauseOf A) trivial (Or.inl (rup_of_sieve hs))
  | @subst G L A σ hσ _ hc ih =>
    rw [cnfOf_insert, List.length_cons]
    refine .add ih (not_tautology_clauseOf A) trivial (Or.inr ⟨ofLit σ, hS A σ hσ, ?_⟩)
    refine sr_of_srCheck (not_tautology_cnfOf G) ?_
    rwa [pats_cnfOf]
  | @del G L P _ hP ih =>
    rw [cnfOf_erase]
    refine .del _ ih fun hm => hP ?_
    obtain ⟨Q, hQ, e⟩ := mem_image.mp hm
    rwa [← clauseOf_injective e]

/-- **A `Keep` derivation is a refutation with deletion that keeps the input.** `V` only says
which variables the added clauses may use; here all of them. -/
theorem dRefutation_of_keep {line : Clause n → Prop} {I : CNF n → Clause n → Prop}
    {F V : CNF n} (hV : ∀ x, Occurs V x) {Γ : CNF n} {k : ℕ} (h : Keep line I F Γ k) :
    ∀ E', DRefutationOf I V Γ E' → KeepsInput F E' →
      ∃ E, DRefutationOf I V F E ∧ KeepsInput F E ∧ addCount E = k + addCount E' := by
  induction h with
  | start => exact fun E' hE hk => ⟨E', hE, hk, by simp⟩
  | @add Γ k C _ ht _ hi ih =>
    intro E' hE hk
    obtain ⟨E, h1, h2, h3⟩ := ih (.add C :: E') ⟨ht, fun l _ => hV l.1, hi, hE⟩
      fun D hD hm => by
        rcases List.mem_cons.mp hm with e | hm
        · cases e
        · exact hk D hD hm
    refine ⟨E, h1, h2, ?_⟩
    rw [h3]
    simp only [addCount]
    omega
  | @del Γ k C _ hC ih =>
    intro E' hE hk
    by_cases hCΓ : C ∈ Γ
    · obtain ⟨E, h1, h2, h3⟩ := ih (.del C :: E') ⟨hCΓ, hE⟩ fun D hD hm => by
        rcases List.mem_cons.mp hm with e | hm
        · cases e
          exact hC hD
        · exact hk D hD hm
      exact ⟨E, h1, h2, by rw [h3]; rfl⟩
    · rw [erase_eq_of_notMem hCΓ] at hE
      exact ih E' hE hk

theorem pow_sub_clog_le {b k : ℕ} (h : 2 ^ b ≤ 2 * ((n + 1) * k)) :
    2 ^ (b - Nat.clog 2 (n + 1)) ≤ 2 * k := by
  set c := Nat.clog 2 (n + 1)
  have hc : n + 1 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at h
    · exact hk
  by_cases hbc : c ≤ b
  · have e : 2 ^ b = 2 ^ (b - c) * 2 ^ c := by rw [← pow_add, Nat.sub_add_cancel hbc]
    have h' : 2 ^ (b - c) * 2 ^ c ≤ (2 * k) * 2 ^ c := by
      rw [← e]
      calc 2 ^ b ≤ 2 * ((n + 1) * k) := h
        _ ≤ 2 * (2 ^ c * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
        _ = 2 * k * 2 ^ c := by ring
    exact Nat.le_of_mul_le_mul_right h' (by positivity)
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    omega

/-- **Theorem 9, the hypothesis with Buss–Thapen's rule.** Suppose every DSR⁻ refutation of
`F` (Buss and Thapen's Definition 1.13 or RUP; added clauses may use every variable, `V` being any
formula in
which every variable occurs) that never deletes a clause of `F` makes at least `2^b / 2`
additions. Then `F` has the lower bound `KeepLowerBound` of the permissive rule (on the faces of
`F`) with
the exponent lowered by `⌈log₂(n + 1)⌉`: a permissive step costs at most `n + 1` steps of Buss and
Thapen's
rule. -/
theorem keepLowerBound_of_btLowerBound {F V : CNF n} (hF : ∀ D ∈ F, ¬ Taut D)
    (hV : ∀ x, Occurs V x) {b : ℕ}
    (h : ∀ E, DRefutationOf (Redundancy.Step .SR) V F E → KeepsInput F E →
      2 ^ b ≤ 2 * addCount E) :
    KeepLowerBound (pats F) (b - Nat.clog 2 (n + 1)) := by
  intro G L hL href
  obtain ⟨G', L', h1, h2, h3⟩ := exists_refuting_prefix hL href
  have hk := PermissiveSteps.keep_of_delKeep (W := fun _ => True) (fun _ _ _ => trivial) h1
  rw [Systems.cnfOf_pats hF] at hk
  obtain ⟨k', hk', hbt⟩ := sim (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) hF hk
  obtain ⟨E, hE, hkE, hc⟩ := dRefutation_of_keep hV
    (hbt.mono (fun _ h => h) fun _ _ h => h.inference) [] (empty_mem_cnfOf h2)
    (by simp [KeepsInput])
  have h4 := h E hE hkE
  rw [hc] at h4
  simp only [addCount, add_zero] at h4
  exact (pow_sub_clog_le (h4.trans (Nat.mul_le_mul_left _ hk'))).trans
    (Nat.mul_le_mul_left _ h3)

/-- **Theorem 9 with Buss–Thapen's rule in the hypothesis.** If every DSR⁻ refutation of `F`
that never deletes a clause of `F` makes at least `2^b / 2` additions, then every refutation of
`F` read over `n + t` variables, in any of DBC … DSR, that keeps every clause of `F` subsumed
makes `a` additions with `2^(b - ⌈log₂(n+1)⌉ + 1) ≤ (4a)^(2^t)`. -/
theorem regLowerBoundCNF_of_btLowerBound {F V : CNF n} (hF : ∀ D ∈ F, ¬ Taut D)
    (hV : ∀ x, Occurs V x) {b : ℕ}
    (h : ∀ E, DRefutationOf (Redundancy.Step .SR) V F E → KeepsInput F E →
      2 ^ b ≤ 2 * addCount E) :
    RegLowerBoundCNF F (b - Nat.clog 2 (n + 1)) := by
  have := regLowerBoundCNF_of_keepLowerBound (keepLowerBound_of_btLowerBound hF hV h)
  rwa [Systems.cnfOf_pats hF] at this

end PermissiveSteps

end Redundancy
