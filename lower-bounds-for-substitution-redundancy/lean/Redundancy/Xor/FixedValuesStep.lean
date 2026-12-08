import Redundancy.Xor.FixedValues
import Redundancy.Xor.Fold
import Redundancy.Xor.NearFreeAssemble

/-!
# The value-sensitive extension step

The value-sensitive extension lemma and the reduction to the remainder statement. Used for Theorem
1.
-/

/-! ## The fake step, value-sensitively

* **The fake step** (`inertModV_fake_of_not_conclusion`). Same hypotheses as
  . Then `fakeSubst σ β` is `InertModV` modulo `β` itself, with radius `4c`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Value-sensitive local freeness -/

/-- **Value-sensitive local freeness next to a closed member.** -/
theorem relMem_extend_near_val {T : ParityBoard n ι} {ρ β : Pattern n} {R c k y : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hβ : RelMem T ρ c k β)
    (hρβ : ρ.fixed ⊆ β.fixed) {G : Finset ι} (hGv : G.biUnion (vars T) ⊆ β.support)
    (hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (β.width + y) → K.card < 2 * c * (bdry T K \ β.support).card)
    (hGk : G.card + c * (β.width + y) ≤ c * k)
    {x : Finset (Fin n × Bool)} (hxy : (litVars x).card ≤ y)
    (hxβ : Disjoint (litVars x) β.support)
    (hH : ∀ K : Finset ι, K.Nonempty → K.card < 2 * c * y →
      oddBdry T K ⊆ β.support ∪ litVars x → ¬ Disjoint (oddBdry T K) (litVars x) →
      ¬ ∀ v : Vertex n, β.Covers v → (∀ jb ∈ x, v jb.1 = jb.2) → defect T K v ≠ 0)
    {v₀ : Vertex n} (hxv : ∀ ib ∈ x, v₀ ib.1 = ib.2) (hkx : β.width + y ≤ k) :
    ∃ β' : Pattern n, RelMem T ρ c k β' ∧ β.fixed ∪ x ⊆ β'.fixed := by
  classical
  set Y := litVars x with hY'
  have hβS : ∀ ib ∈ β.fixed, ib.1 ∈ β.support := fun ib hib =>
    (Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩
  have hmemY : ∀ ib ∈ x, ib.1 ∈ Y := fun ib hib => mem_image.mpr ⟨ib, hib, rfl⟩
  have hcons : ∀ i : Fin n, ¬ ((i, true) ∈ β.fixed ∪ x ∧ (i, false) ∈ β.fixed ∪ x) := by
    rintro i ⟨h1, h2⟩
    rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
    · exact β.consistent i ⟨h1, h2⟩
    · exact disjoint_left.mp hxβ (hmemY _ h2) (hβS (i, true) h1)
    · exact disjoint_left.mp hxβ (hmemY _ h1) (hβS (i, false) h2)
    · have e1 := hxv _ h1
      have e2 := hxv _ h2
      simp only at e1 e2
      rw [e1] at e2
      exact Bool.noConfusion e2
  have hxc : x.card ≤ Y.card := by
    refine le_of_eq (card_image_of_injOn ?_).symm
    rintro ⟨i, b⟩ hib ⟨j, b'⟩ hjb' (hij : i = j)
    subst hij
    have h1 := hxv _ hib
    have h2 := hxv _ hjb'
    simp only at h1 h2
    rw [h1] at h2
    rw [h2]
  let β' : Pattern n := ⟨β.fixed ∪ x, hcons⟩
  refine ⟨β', ⟨?_, fun E hE => ?_⟩, subset_rfl⟩
  · change (β.fixed ∪ x).card ≤ k
    have := card_union_le β.fixed x
    unfold Pattern.width at hkx
    omega
  by_contra hno
  change ¬ Sat T E ((β.fixed ∪ x) ∪ ρ.fixed) at hno
  obtain ⟨E', hE'E, hE', hE'c⟩ := small_core hR (hE.trans hk) subset_union_right hno
  have hE'w : E'.card ≤ c * (β.width + y) := by
    have := litVars_union_sdiff_card_le β ρ x
    rw [← hY'] at this
    exact hE'c.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨v, hv, hvE⟩ := hβ.2 (E' ∪ G) ((card_union_le _ _).trans (by omega))
  set v₁ : Vertex n := fun p => if p ∈ Y then v₀ p else v p with hv₁
  set F := (E' \ G).filter fun u => ¬ Settled T ρ u with hFdef
  obtain ⟨v', hv'P, hv'F⟩ : ∃ v' : Vertex n, (∀ p ∈ β.support ∪ Y, v' p = v₁ p) ∧
      ∀ u ∈ F, u ∉ T.violated v' := by
    rcases exists_sat_or_defect T F (β.support ∪ Y) v₁ with h | ⟨K, hKF, hKP, hKd⟩
    · exact h
    exfalso
    have hKne : K.Nonempty := by
      rcases K.eq_empty_or_nonempty with h0 | h0
      · exact absurd (by simp [defect, h0]) hKd
      · exact h0
    have hKs : ∀ u ∈ K, ¬ Settled T ρ u := fun u hu => (mem_filter.mp (hKF hu)).2
    have hKE : K ⊆ E' := hKF.trans ((filter_subset _ _).trans sdiff_subset)
    have hKG : Disjoint K G := disjoint_left.mpr fun u hu huG =>
      (mem_sdiff.mp (mem_filter.mp (hKF hu)).1).2 huG
    have hlt := hGmax K hKs hKG hKne ((card_le_card hKE).trans hE'w)
    have hsubY : bdry T K \ β.support ⊆ Y := by
      intro p hp
      rcases mem_union.mp (hKP (bdry_subset_oddBdry T K (mem_sdiff.mp hp).1)) with h | h
      · exact absurd h (mem_sdiff.mp hp).2
      · exact h
    have hKy : K.card < 2 * c * y := by
      have h1 := Nat.mul_le_mul_left (2 * c) ((card_le_card hsubY).trans hxy)
      omega
    have hv₁v : ∀ p ∈ β.support, v₁ p = v p := by
      intro p hp
      simp only [hv₁]
      rw [if_neg (fun h => disjoint_left.mp hxβ h hp)]
    have hmeet : ¬ Disjoint (oddBdry T K) Y := by
      intro hdisj
      have hKβ : oddBdry T K ⊆ β.support := by
        intro p hp
        rcases mem_union.mp (hKP hp) with h | h
        · exact h
        · exact absurd h (disjoint_left.mp hdisj hp)
      refine hKd ?_
      rw [defect_congr T K (v' := v) fun p hp => hv₁v p (hKβ hp)]
      exact defect_eq_zero_of_sat T fun u hu => hvE u (mem_union_left _ (hKE hu))
    refine hH K hKne hKy hKP hmeet fun w hwβ hwx => ?_
    rw [defect_congr T K (v' := v₁) fun p hp => ?_]
    · exact hKd
    rcases mem_union.mp (hKP hp) with h | h
    · obtain ⟨b, hb⟩ := (Pattern.mem_support_iff _ _).mp h
      rw [hv₁v p h, hwβ _ hb]
      exact (hv _ (mem_union_left _ hb)).symm
    · obtain ⟨ib, hib, rfl⟩ := mem_image.mp h
      simp only [hv₁]
      rw [if_pos h, hwx ib hib, hxv ib hib]
  have hv'v : ∀ p ∈ β.support, v' p = v p := by
    intro p hp
    rw [hv'P p (mem_union_left _ hp), hv₁]
    simp only
    rw [if_neg (fun h => disjoint_left.mp hxβ h hp)]
  have hv'β : β.Covers v' := fun ib hib => by
    rw [hv'v _ (hβS _ hib)]
    exact hv ib (mem_union_left _ hib)
  have hv'ρ : ρ.Covers v' := fun ib hib => hv'β ib (hρβ hib)
  apply hE'
  refine ⟨v', fun ib hib => ?_, fun u hu => ?_⟩
  · rcases mem_union.mp hib with h | h
    · rcases mem_union.mp h with h | h
      · exact hv'β ib h
      · rw [hv'P _ (mem_union_right _ (hmemY _ h)), hv₁]
        simp only
        rw [if_pos (hmemY _ h)]
        exact hxv ib h
    · exact hv'ρ ib h
  · by_cases huG : u ∈ G
    · rw [NearAutomorphism.violated_congr (fun p hp => hv'v p (hGv (mem_biUnion.mpr ⟨u, huG, hp⟩)))]
      exact hvE u (mem_union_right _ huG)
    · by_cases hS : Settled T ρ u
      · exact hS v' hv'ρ
      · exact hv'F u (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu, huG⟩, hS⟩)

/-! ### The fake step -/

/-- **The deterministic step, value-sensitively.** Same hypotheses as
`inertMod_fake_of_not_conclusion`; the conclusion is `InertModV` modulo `β`. -/
theorem inertModV_fake_of_not_conclusion {T : ParityBoard n ι} {ρ A β : Pattern n} {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hβ : RelMem T ρ c k β)
    (hAβ : A.fixed ⊆ β.fixed) (hρβ : ρ.fixed ⊆ β.fixed) {G : Finset ι}
    (hGv : G.biUnion (vars T) ⊆ β.support)
    (hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (β.width + 2) → K.card < 2 * c * (bdry T K \ β.support).card)
    (hGk : G.card + c * (β.width + 2) ≤ c * k) (hkx : β.width + 2 ≤ k)
    {X : Finset (Fin n)} (hX : X ⊆ β.support) {σ : LitSubst n} (hI : InertOutside T X σ)
    (hnc : ¬ RelRigidConclusion T ρ c k A σ) :
    InertModV T (2 * c * 2) β (fakeSubst σ β.fixed) := by
  classical
  have hnc' := (not_relRigidConclusion_fake_member hAβ hnc).1
  set σ' := fakeSubst σ β.fixed
  intro Q hQ
  by_cases hd : Disjoint (litVars (σ.pull Q.fixed)) β.support
  · obtain ⟨hp, hkk⟩ := pull_kills_congr (fake_agree hd)
    rcases hI Q hQ (disjoint_of_subset_right hX hd) with h | h | h
    · exact Or.inl (hkk.mpr h)
    · exact Or.inr (Or.inl (hp ▸ h))
    · exact Or.inr (Or.inr (Or.inl (hp ▸ h)))
  have h2 := card_litVars_pull_fake_le_two (σ := σ) (P := β) hQ hd
  by_cases hK : σ'.Kills Q.fixed
  · exact Or.inl hK
  by_cases hC : Contra (σ'.pull Q.fixed)
  · exact Or.inr (Or.inl hC)
  by_cases hO : ∃ Q' ∈ board T, Q'.fixed ⊆ σ'.pull Q.fixed
  · exact Or.inr (Or.inr (Or.inl hO))
  refine Or.inr (Or.inr (Or.inr ⟨exists_const_fake hd, h2,
    litVars_pull_fake_disjoint σ β Q.fixed, ?_⟩))
  by_contra hB
  push Not at hB
  obtain ⟨v₀, hv₀⟩ := exists_vertex_of_not_contra hC
  obtain ⟨β', hβ', hsub⟩ := relMem_extend_near_val hR hk hβ hρβ hGv hGmax hGk h2
    (litVars_pull_fake_disjoint σ β Q.fixed)
    (fun K hKne hKc hKs hKm hall => by
      obtain ⟨v, hvβ, hvx, hv0⟩ := hB K hKne hKc hKs hKm
      exact hall v hvβ hvx hv0) hv₀ hkx
  exact hnc' ⟨Q, mem_insert_of_mem hQ, hK, β', hβ', hsub⟩

/-- **A member is locally consistent** at every radius up to `c k`. -/
theorem locConsistent_of_relMem {T : ParityBoard n ι} {ρ β : Pattern n} {c k r : ℕ}
    (hβ : RelMem T ρ c k β) (hr : r ≤ c * k + 1) : LocConsistent T r β := by
  classical
  intro K hK hKβ v hv
  obtain ⟨v', hv', hv'K⟩ := hβ.2 K (by omega)
  rw [defect_congr T K (v' := v') fun p hp => ?_]
  · exact defect_eq_zero_of_sat T hv'K
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff _ _).mp (hKβ hp)
  rw [hv _ hb, hv' _ (mem_union_left _ hb)]

end XorRigidity

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The collapse counterexamples are excluded -/

omit [DecidableEq ι] in
theorem violated_nonempty_of_oddDependency {T : ParityBoard n ι} {D : Finset ι}
    (hD : OddDependency T D) (v : Vertex n) : (T.violated v).Nonempty := by
  classical
  obtain ⟨u, hu⟩ := card_pos.mp (hD.odd_violated v).pos
  exact ⟨u, (mem_filter.mp hu).2⟩

/-! ### Mostly-constant substitutions, value-sensitively -/

end XorRigidity

end Redundancy
