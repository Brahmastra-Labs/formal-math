import Redundancy.Xor.AssembleGood
import Redundancy.Xor.Fold
import Redundancy.Xor.NearFree
import Redundancy.Xor.PRMiddleWidthFamily
import Redundancy.Xor.SmallExemptBudget

/-!
# The SR⁻ lower bound on random 3-XOR systems: assembly

The final composition of the SR⁻ lower bound at the explicit constants: the permutation case is
discharged and the remaining case is reduced to a statement on inert substitutions. Serves Theorem
1.
-/

/-! ## The SR⁻ composition

reduces full SR⁻ to `NoNormInertRuin T 28 (n / 2^63) (n / 2^30)`.
shows that statement is false on every system, and repairs it: the deterministic step only
needs `NoNormInertRuinC` (bound blankets carry a constant, `InertModC`). proves the
permutation case on the systems without large automorphisms. This section composes them.

* `srMinus_lowerBound_of_remainder` (**deterministic, target-independent**): any system with
  `SRBoardProps` on `n ≥ prBs K` variables (`K ≥ 30`) on which every relatively expanding family
  of small restrictions with small near sets has `InertOutsideRemainder` has
  `2^{n / prBs K} ≤ 2 |L|`. A further repair of the normalised form plugs in here. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter Topology

/-! ### The deterministic composition -/

/-- **Full SR⁻ from `InertOutsideRemainder`, deterministically** (the target-independent
step). Let `T` be a system with the facts on `n ≥ prBs K` variables, `K ≥ 30`. Suppose
that every indexed family of restrictions `ρ` that is relatively expanding, of support at most
`n / prWs K` and with near sets of at most `n / 2^{K+6}` variables has `InertOutsideRemainder`.
Then every full SR⁻ refutation `L` of the system has `2^{n / prBs K} ≤ 2 |L|`. Any repair of the
normalised form only has to supply this hypothesis. -/
theorem srMinus_lowerBound_of_remainder {n m : ℕ} {T : ParityBoard n (Fin m)}
    {D : Finset (Fin m)} (K : ℕ) (hK : 30 ≤ K) (hn : prBs K ≤ n) (hP : SRBoardProps T D)
    (hR : ∀ (N : ℕ) (ρ : Fin N → Pattern n),
      (∀ i, RelExpander T (ρ i) (2 * (7 * (3 * (n / tkA) + 8))) 7) →
      (∀ i, (ρ i).support.card ≤ n / prWs K) →
      (∀ i (A : Pattern n), A.width ≤ n / prWs K →
        (nearSet T (ρ i) A 7 (2 * (7 * (3 * (n / tkA) + 8)))).card ≤ n / 2 ^ (K + 6)) →
      InertOutsideRemainder T ρ 7 (3 * (n / tkA) + 8) (n / prWs K) (n / prBs K) (n / tkA)
        (2 * (7 * (3 * (n / tkA) + 8)))) :
    ∀ L : List (Pattern n), LineCheckedBy (fun _ _ => True) (board T) L →
      RedundancyRefutes (board T) L → 2 ^ (n / prBs K) ≤ 2 * L.length := by
  obtain ⟨hD, hK', ht3, hU, hdeg, hG, hLS, hm, hLB, hcut, -, hX9, -⟩ := hP
  obtain ⟨hp1, hp2, hp3⟩ := prParams_small K hm hn
  obtain ⟨N, ρ, hN, hexp, hsupp, hspread⟩ := smallSafeRestrictions T hdeg hG hLS
    (theta_four_le (by unfold prTs; omega)) hp1 hp2 hp3
  set t := n / tkA with htdef
  set R := 2 * (7 * (3 * t + 8)) with hRdef
  obtain ⟨hb1, hb2, hb3⟩ := divK_bounds n hK
  have hnear : ∀ i (A : Pattern n), A.width ≤ n / prWs K →
      (nearSet T (ρ i) A 7 R).card ≤ n / 2 ^ (K + 6) := by
    intro i A hA
    refine (card_nearSet_le13 (hexp i) hdeg).trans (le_trans ?_ (nearSet_smallK n K))
    refine Nat.mul_le_mul_left _ ?_
    have := hsupp i
    have : 43 * A.width ≤ 43 * (n / prWs K) := Nat.mul_le_mul_left _ hA
    omega
  have hrem : InertOutsideRemainder T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K) t R :=
    hR N ρ hexp hsupp hnear
  have hG41 : ∀ E : Finset (Fin m), E.Nonempty → E.card ≤ 41 →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card := fun E hE hc => hG E hE (by omega)
  have hiffI : ∀ (X : Finset (Fin n)) (σ : LitSubst n),
      NearInert T (2 * 7 * 3) X σ ↔ InertOutside T X σ :=
    nearInert_iff_inertOutside hLS hLB hG41 hX9 (by norm_num)
  have hwt : n / prWs K ≤ t := by omega
  have hspread' : ∀ A : Pattern n, n / prWs K < A.width →
      2 ^ (n / prBs K) * (univ.filter fun i => Compat (ρ i) A).card ≤ N := by
    intro A hA
    have h := hspread A hA
    rw [pow_succ] at h
    generalize 2 ^ (n / prBs K) = P at h ⊢
    have e : P * 2 * (univ.filter fun i => Compat (ρ i) A).card =
        2 * (P * (univ.filter fun i => Compat (ρ i) A).card) := by ring
    omega
  have hpr : ∀ i (A : Pattern n) (σ : LitSubst n), PRWidthAtMost n σ → A.width ≤ n / prWs K →
      RelMem T (ρ i) 7 (3 * t + 8) A → RelRigidConclusion T (ρ i) 7 (3 * t + 8) A σ := by
    intro i A σ hσ hA hmem
    have hsm := prMid_smallK n hK
    exact relRigidConclusion_prMinus hD hU hdeg hLB hcut hwt (hexp i)
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := hsupp i; omega)))
        hsm) hσ hA hmem
  have hk : 7 * (3 * t + 8) ≤ R := by omega
  have hkw : 3 * (n / prWs K) + 3 ≤ 3 * t + 8 := by omega
  have hRw : 2 * 7 * (n / prWs K) + 7 * (n / prWs K + 3) ≤ R := by omega
  have hiff := avgRigid_nonPR_iff_nearInert (b := n / prBs K) hexp hk hkw hRw ht3
  have hiff' : AvgRigid T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K)
      (fun A σ => Residual T t A σ ∧ ¬ PRWidthAtMost n σ) ↔
        InertOutsideRemainder T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K) t R :=
    hiff.trans (nearInertRemainder_iff hiffI)
  intro L hL href
  have hrig := hiff'.mpr hrem
  have hck : 1 ≤ 7 * (3 * t + 8) := by omega
  have hk2 : 2 * (7 * (3 * t + 8)) ≤ R := le_rfl
  have hmv : RestrictedRigid T (3 * t + 8) (n / prWs K) (fun _ σ => MovesAtMost t σ) :=
    restrictedRigid_movesAtMost T hU (by omega) fun _ _ h _ => h
  have hlc : RestrictedRigid T (3 * t + 8) (n / prWs K) (fun _ σ => LocalCoreAtMost T t σ) :=
    restrictedRigid_localCoreAtMost T (by omega) fun _ _ h _ => h
  have hall' : AvgRigid T ρ 7 (3 * t + 8) (n / prWs K) (n / prBs K) (fun _ _ => True) := by
    refine (((((RelRigid.of_restrictedRigid hmv hk2 hck).avgRigid hexp).or
      ((RelRigid.of_restrictedRigid hlc hk2 hck).avgRigid hexp)).or
      (avgRigid_prMinus hpr)).or hrig).mono fun A σ _ _ => ?_
    by_cases h1 : MovesAtMost t σ
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : LocalCoreAtMost T t σ
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : PRWidthAtMost n σ
        · exact Or.inl (Or.inr h3)
        · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  exact size_lowerBound_of_avgRigid hN hexp hspread' hk2 hck (by omega) hall' hL href

/-! ### The systems of at the constants of -/

/-! ### The plug-in -/

end RandomXor

end Redundancy
