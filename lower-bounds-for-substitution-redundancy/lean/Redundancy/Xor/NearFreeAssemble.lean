import Redundancy.Xor.InertRemainder

/-!
# The remainder from a relative form

The remainder statement from a normalised relative form of the absence of inert substitutions, on
the random 3-XOR systems. Used for Theorem 1.
-/

/-! ## The remainder from the normalised relative `NoInertRuin`

* **The normalised relative form** (`NoNormInertRuin T r s t`). Every substitution that reads
  no variable of a set `S` of at most `s` variables (`xShadow σ S = ∅`) and is inert modulo `S`
  moves at most `t` variables. With `S = ∅` this gives "every inert substitution moves at most
  `t` variables", hence plain `NoInertRuin` (`NoNormInertRuin.noInertRuin`).

- Plain `NoInertRuin` alone is not shown to suffice. The step from "inert modulo `supp β`" to
  "inert" is a local-to-global rigidity statement about the system, not a deterministic
  consequence of the exported properties.
- Nothing here bounds systems with new variables, and nothing decides NP versus coNP. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Inert modulo a set -/

/-! ### Fake constants on a closed member -/

/-- Fake constants do not change a substitution on a set whose pull-back avoids `supp P`. -/
theorem fake_agree {σ : LitSubst n} {P : Pattern n} {s : Finset (Fin n × Bool)}
    (hd : Disjoint (litVars (σ.pull s)) P.support) :
    ∀ ib ∈ s, (fakeSubst σ P.fixed) ib.1 = σ ib.1 := by
  rintro ⟨x, b⟩ hib
  simp only [fakeSubst]
  cases hσ : σ x with
  | inl c => rfl
  | inr p =>
    obtain ⟨y, f⟩ := p
    have hy : y ∉ P.support := fun hyP =>
      disjoint_left.mp hd (mem_image.mpr ⟨_, LitSubst.mem_pull hib hσ, rfl⟩) hyP
    have h1 : (y, true) ∉ P.fixed := fun h => hy ((Pattern.mem_support_iff _ _).mpr ⟨_, h⟩)
    have h2 : (y, false) ∉ P.fixed := fun h => hy ((Pattern.mem_support_iff _ _).mpr ⟨_, h⟩)
    simp [fakeVal, h1, h2]

/-- After fake constants on `P`, every pull-back avoids `supp P`. -/
theorem litVars_pull_fake_disjoint (σ : LitSubst n) (P : Pattern n) (s : Finset (Fin n × Bool)) :
    Disjoint (litVars ((fakeSubst σ P.fixed).pull s)) P.support := by
  classical
  have h0 := xShadow_fake_eq_empty σ P
  refine disjoint_left.mpr fun q hq hqP => ?_
  obtain ⟨a, -, hqa⟩ := mem_biUnion.mp (litVars_pull_subset _ s hq)
  have : a ∈ xShadow (fakeSubst σ P.fixed) P.support :=
    mem_xShadow.mpr (not_disjoint_iff.mpr ⟨q, hqa, hqP⟩)
  rw [h0] at this
  exact notMem_empty _ this

omit [DecidableEq ι] in
/-- **A blanket whose pull-back meets `supp P` has at most two fake-pulled variables.** -/
theorem card_litVars_pull_fake_le_two {T : ParityBoard n ι} {σ : LitSubst n} {P : Pattern n}
    {Q : Pattern n} (hQ : Q ∈ board T) (hd : ¬ Disjoint (litVars (σ.pull Q.fixed)) P.support) :
    (litVars ((fakeSubst σ P.fixed).pull Q.fixed)).card ≤ 2 := by
  classical
  obtain ⟨q, hq, hqP⟩ := not_disjoint_iff.mp hd
  obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hq
  obtain ⟨⟨x, b⟩, hib, hlit⟩ := mem_biUnion.mp hjb
  have hconst : ∃ c', fakeSubst σ P.fixed x = .inl c' := by
    simp only [fakeSubst]
    cases hσ : σ x with
    | inl c => rw [hσ] at hlit; simp [LitSubst.litPull] at hlit
    | inr p =>
      rw [hσ] at hlit
      obtain ⟨y, f⟩ := p
      simp only [LitSubst.litPull, mem_singleton] at hlit
      subst hlit
      obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff _ _).mp hqP
      simp only at hb'
      cases b' with
      | true => exact ⟨!f, by simp [fakeVal, hb']⟩
      | false =>
        by_cases ht : (y, true) ∈ P.fixed
        · exact ⟨!f, by simp [fakeVal, ht]⟩
        · exact ⟨f, by simp [fakeVal, ht, hb']⟩
  obtain ⟨c', hc'⟩ := hconst
  set σ' := fakeSubst σ P.fixed
  have hsub : σ'.pull Q.fixed ⊆ σ'.pull (Q.fixed.erase (x, b)) := by
    intro kb hkb
    obtain ⟨ib, hib', hk⟩ := mem_biUnion.mp hkb
    by_cases he : ib = (x, b)
    · subst he
      simp only at hk
      rw [hc'] at hk
      simp [LitSubst.litPull] at hk
    · exact mem_biUnion.mpr ⟨ib, mem_erase.mpr ⟨he, hib'⟩, hk⟩
  have h1 : (litVars (σ'.pull Q.fixed)).card ≤
      (litVars (σ'.pull (Q.fixed.erase (x, b)))).card := card_le_card (image_subset_image hsub)
  have h2 := (card_le_card (litVars_pull_subset σ' (Q.fixed.erase (x, b)))).trans
    ((card_sources_le _ _).trans card_image_le)
  have h3 := card_fixed_le_three_of_board hQ
  rw [card_erase_of_mem hib] at h2
  omega

end XorRigidity

end Redundancy
