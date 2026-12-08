import Redundancy.Spare.OneSpare

/-!
# A spare variable of bounded occurrence

When at most `r` clauses contain the spare variable at each addition, the elimination is linear:
`(8r + 4)s` additions. Serves Proposition 17.
-/

/-! ## The footprint of a spare variable

The square of is paid only for faces that read the spare variable: a face
of the current family that does not read `p` is its own product face. `foot p G` is the set of
faces of `G` reading `p`. `DelKeepFoot S base p r G L` is `DelKeep S base G L` in which every
line is added at a time when at most `r` faces read `p` (the line itself not counted).

* `eliminate_spare_variable_of_bounded_occurrence`: such a derivation is simulated with witnesses
  fixing `p`, the exact
  eliminated family, and at most `(8 r + 4) |L|` added lines. -/

namespace Redundancy

namespace SpareVariable

open Finset FreshVariables XorRigidity FreshProduct Cnf

variable {N : ℕ}

/-- **The footprint of the spare variable**: the faces reading `p`. -/
def foot (p : Fin N) (G : Finset (Pattern N)) : Finset (Pattern N) :=
  G.filter fun R => p ∈ R.support

/-- **Derivations with deletion of derived lines in which the spare variable has footprint at most
`r` whenever a line is added.** -/
inductive DelKeepFoot (S : Pattern N → LitSubst N → Prop) (base : Finset (Pattern N))
    (p : Fin N) (r : ℕ) : Finset (Pattern N) → List (Pattern N) → Prop where
  | start : DelKeepFoot S base p r base []
  | sieve {G : Finset (Pattern N)} {L : List (Pattern N)} {A : Pattern N} :
      DelKeepFoot S base p r G L → (foot p G).card ≤ r → FamilySieveStep G A →
      DelKeepFoot S base p r (insert A G) (A :: L)
  | subst {G : Finset (Pattern N)} {L : List (Pattern N)} {A : Pattern N} (σ : LitSubst N) :
      S A σ → DelKeepFoot S base p r G L → (foot p G).card ≤ r → SRCheck G A σ →
      DelKeepFoot S base p r (insert A G) (A :: L)
  | del {G : Finset (Pattern N)} {L : List (Pattern N)} (P : Pattern N) :
      DelKeepFoot S base p r G L → P ∉ base → DelKeepFoot S base p r (G.erase P) L

theorem DelKeepFoot.delKeep {S : Pattern N → LitSubst N → Prop} {base G : Finset (Pattern N)}
    {p : Fin N} {r : ℕ} {L : List (Pattern N)} (h : DelKeepFoot S base p r G L) :
    DelKeep S base G L := by
  induction h with
  | start => exact .start
  | sieve _ _ hs ih => exact .sieve ih hs
  | subst σ hσ _ _ hc ih => exact .subst σ hσ ih hc
  | del P _ hP ih => exact .del P ih hP

/-- **An added line, at footprint `≤ r`.** -/
theorem product_del_add_foot {S₀ : Pattern N → LitSubst N → Prop} {S : LitSubst N → Prop}
    {base G K : Finset (Pattern N)} {L L' : List (Pattern N)} {C : Pattern N} {p : Fin N}
    {r c : ℕ} (hbase : ∀ P ∈ base, ∀ a, (p, a) ∉ P.fixed) (hG : DelKeep S₀ base G L)
    (hr : (foot p G).card ≤ r)
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hK : DelKeep (fun _ => S) base K L') (hlen : L'.length ≤ c)
    (hKG : ∀ Q, Q ∈ K ↔ InPhi p G Q) :
    ∃ (K₂ : Finset (Pattern N)) (L₂ : List (Pattern N)), DelKeep (fun _ => S) base K₂ L₂ ∧
      L₂.length ≤ c + (8 * r + 4) ∧ ∀ Q, Q ∈ K₂ ↔ InPhi p (insert C G) Q := by
  classical
  have hnb : ∀ R ∈ G, ∀ a, (p, a) ∈ R.fixed → R ∈ foot p G := fun R hR a ha =>
    mem_filter.mpr ⟨hR, (R.mem_support_iff p).mpr ⟨a, ha⟩⟩
  obtain ⟨ext, hext, hel, -, hc⟩ := step_del hstep (fun Q hQ => ((hKG Q).mp hQ).form)
    (cov_of_inPhi fun Q hQ => (hKG Q).mpr hQ) (foot p G).toList
    (fun R hR => (mem_filter.mp (mem_toList.mp hR)).1)
    (fun R hR hn => by
      have hf : ∀ a, (p, a) ∉ R.fixed := fun a ha => hn (mem_toList.mpr (hnb R hR a ha))
      exact ⟨(hKG R).mpr (Or.inl ⟨hR, hf⟩), hf⟩)
  rw [length_toList] at hel
  have h1 := delKeep_append_checked hK hext
  set cand : Finset (Pattern N) :=
    insert C ((foot p G).image (pf p C) ∪ (foot p G).image fun R => pf p R C) with hcand
  set news : List (Pattern N) := (cand.filter (InPhi p (insert C G))).toList with hnews
  have hnl : news.length ≤ 2 * r + 1 := by
    rw [hnews, length_toList]
    refine (card_filter_le _ _).trans ?_
    rw [hcand]
    refine (card_insert_le _ _).trans ?_
    have h2 := card_union_le ((foot p G).image (pf p C)) ((foot p G).image fun R => pf p R C)
    have h3 := card_image_le (s := foot p G) (f := pf p C)
    have h4 := card_image_le (s := foot p G) (f := fun R => pf p R C)
    omega
  have h2 := delKeep_add_covered h1 news fun X hX => by
    rw [hnews, mem_toList, mem_filter] at hX
    exact covered_of_inPhi hc hX.2
  have hbsub : base ⊆ ((K ∪ ext.toFinset) ∪ news.toFinset).filter (InPhi p (insert C G)) := by
    intro Q hQ
    exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ (hK.base_subset hQ)),
      Or.inl ⟨mem_insert_of_mem (hG.base_subset hQ), hbase Q hQ⟩⟩
  refine ⟨_, _, delKeep_shrink h2 hbsub (filter_subset _ _), ?_, fun Q => ⟨fun h =>
    (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩⟩
  · simp only [List.length_append]
    omega
  · by_cases hQK : Q ∈ K
    · exact mem_union_left _ (mem_union_left _ hQK)
    refine mem_union_right _ ?_
    rw [hnews, List.mem_toFinset, mem_toList, mem_filter]
    refine ⟨?_, h⟩
    rw [hcand]
    rcases h with ⟨h1, h2⟩ | ⟨R0, h0, R1, h1, h2, h3, h4⟩
    · rcases mem_insert.mp h1 with rfl | h1
      · exact mem_insert_self _ _
      · exact absurd ((hKG Q).mpr (Or.inl ⟨h1, h2⟩)) hQK
    · rcases mem_insert.mp h0 with e0 | h0
      · rcases mem_insert.mp h1 with e1 | h1
        · rw [e0] at h2
          rw [e1] at h3
          exact absurd ⟨h3, h2⟩ (C.consistent p)
        · rw [e0] at h4
          exact mem_insert_of_mem (mem_union_left _
            (mem_image.mpr ⟨R1, hnb R1 h1 _ h3, pf_eq h4⟩))
      · rcases mem_insert.mp h1 with e1 | h1
        · rw [e1] at h4
          exact mem_insert_of_mem (mem_union_right _
            (mem_image.mpr ⟨R0, hnb R0 h0 _ h2, pf_eq h4⟩))
        · exact absurd ((hKG Q).mpr (Or.inr ⟨R0, h0, R1, h1, h2, h3, h4⟩)) hQK

/-- **The product simulation at footprint `≤ r`: linear.** -/
theorem eliminate_spare_variable_of_bounded_occurrence {S₀ : Pattern N → LitSubst N →
    Prop} {S : LitSubst N → Prop}
    {base : Finset (Pattern N)} {p : Fin N} {r : ℕ}
    (hS : ∀ A σ, S₀ A σ → ∀ b, S (tauW p b σ))
    (hbase : ∀ P ∈ base, ∀ a, (p, a) ∉ P.fixed)
    {G : Finset (Pattern N)} {L : List (Pattern N)} (h : DelKeepFoot S₀ base p r G L) :
    ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)), DelKeep (fun _ => S) base K L' ∧
      L'.length ≤ (8 * r + 4) * L.length ∧ ∀ Q, Q ∈ K ↔ InPhi p G Q := by
  induction h with
  | start =>
    refine ⟨base, [], .start, by simp, fun Q => ⟨fun hQ => Or.inl ⟨hQ, hbase Q hQ⟩, ?_⟩⟩
    rintro (⟨h1, -⟩ | ⟨R0, h0, -, -, h2, -⟩)
    · exact h1
    · exact absurd h2 (hbase R0 h0 _)
  | sieve hd hr hs ih =>
    obtain ⟨K, L', h1, h2, h3⟩ := ih
    obtain ⟨K₂, L₂, h4, h5, h6⟩ :=
      product_del_add_foot hbase hd.delKeep hr (Or.inl hs) h1 h2 h3
    refine ⟨K₂, L₂, h4, h5.trans ?_, h6⟩
    rw [List.length_cons, Nat.mul_succ]
  | subst σ hσ hd hr hc ih =>
    obtain ⟨K, L', h1, h2, h3⟩ := ih
    obtain ⟨K₂, L₂, h4, h5, h6⟩ :=
      product_del_add_foot hbase hd.delKeep hr (Or.inr ⟨σ, hc, hS _ σ hσ⟩) h1 h2 h3
    refine ⟨K₂, L₂, h4, h5.trans ?_, h6⟩
    rw [List.length_cons, Nat.mul_succ]
  | @del G L P hd hP ih =>
    classical
    obtain ⟨K, L', h1, h2, h3⟩ := ih
    refine ⟨K.filter (InPhi p (G.erase P)), L', delKeep_shrink h1 ?_ (filter_subset _ _), h2,
      fun Q => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
        ⟨(h3 Q).mpr (h.mono (erase_subset _ _)), h⟩⟩⟩
    intro Q hQ
    exact mem_filter.mpr ⟨h1.base_subset hQ,
      Or.inl ⟨(DelKeep.del P hd.delKeep hP).base_subset hQ, hbase Q hQ⟩⟩

end SpareVariable

end Redundancy
