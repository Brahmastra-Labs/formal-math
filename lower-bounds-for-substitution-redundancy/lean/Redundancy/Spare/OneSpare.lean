import Redundancy.Deletion.DRATSizeKeep
import Redundancy.Spare.FreshMany

/-!
# Eliminating one spare variable

Derivations that keep the input, and the family with the spare variable eliminated: the simulation
that removes one spare variable with a quadratic blow-up (`eliminate_spare_variable`). Serves
Proposition 17.
-/

/-! ## The product simulation with deletion of derived lines

The system is `Cnf.DelKeep S₀ base G L` on a cube with a variable `p` that no
face of `base` reads: sieve lines and SR lines with arbitrary witnesses, checked against the
*current* family `G`; any face that is not a face of `base` may be erased at any time; `L` lists
the lines added. The variable `p` is a *spare variable*: lines may read it, witnesses may move it,
send
it to a literal of the formula or send variables of the formula to `±p`, and, since every face
reading `p` is a derived face, all of them may be erased and `p` used again with another
meaning, any number of times.

`InPhi p G Q`: `Q` is a face of `G` that does not read `p`, or the union of the world-0 part of
a face of `G` reading `p = 0` and the world-1 part of a face of `G` reading `p = 1` (the
resolvents on `p`, in clause language: the Davis–Putnam elimination of `p` from `G`).

* `step_del`: the step of for an arbitrary current family `G` and an arbitrary covering
  family `K` with the two invariants `Form` and `Cov`.
* **`eliminate_spare_variable`**: every `DelKeep` derivation with the spare variable gives a
  `DelKeep` derivation
  from the same `base` whose witnesses are world witnesses (`tauW p b σ`, they fix `p`), whose
  current family is *exactly* `{Q | InPhi p G Q}`, and which adds at most `4 |L|²` lines.
  Because the simulating family is a function of `G`, an erasure in `G` is answered by erasures
  only: `InPhi` is monotone in `G`, and the faces of `base` do not read `p`, so they are never
  erased.
* `product_del_refutes`: the refutation form.
* **`many_del`**: the same for a list of `t` spare variables, with `blow4 t |L|` lines,
  `4 · blow4 t ℓ = (4 ℓ)^(2^t)`. -/

namespace Redundancy

namespace SpareVariable

open Finset FreshVariables XorRigidity FreshProduct Cnf

variable {N : ℕ}

/-! ### Three moves of `DelKeep` -/

/-- **Erasing down to any family between `base` and the current one.** -/
theorem delKeep_shrink {S : Pattern N → LitSubst N → Prop} {base G G₂ : Finset (Pattern N)}
    {L : List (Pattern N)} (h : DelKeep S base G L) (hb : base ⊆ G₂) (hG : G₂ ⊆ G) :
    DelKeep S base G₂ L := by
  have key : ∀ s : Finset (Pattern N), Disjoint s base → DelKeep S base (G \ s) L := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert a s ha ih =>
      intro hd
      rw [disjoint_insert_left] at hd
      have e : G \ insert a s = (G \ s).erase a := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [e]
      exact .del a (ih hd.2) hd.1
  have h1 := key (G \ G₂) (by
    rw [disjoint_left]
    intro x hx hxb
    exact (mem_sdiff.mp hx).2 (hb hxb))
  rwa [Finset.sdiff_sdiff_eq_self hG] at h1

/-- **Running a derivation without deletion from the current family.** -/
theorem delKeep_append_checked {S : LitSubst N → Prop} {base K : Finset (Pattern N)}
    {L' ext : List (Pattern N)} (h : DelKeep (fun _ => S) base K L')
    (he : RedundancyCheckedBy S K ext) :
    DelKeep (fun _ => S) base (K ∪ ext.toFinset) (ext ++ L') := by
  induction he with
  | nil => simpa using h
  | sieve _ hs ih =>
    rw [union_toFinset_cons, List.cons_append]
    exact .sieve ih hs
  | subst σ hσ _ hc ih =>
    rw [union_toFinset_cons, List.cons_append]
    exact .subst σ hσ ih hc

/-- **Adding faces that lie inside faces of the current family.** -/
theorem delKeep_add_covered {S : Pattern N → LitSubst N → Prop} {base K : Finset (Pattern N)}
    {L' : List (Pattern N)} (h : DelKeep S base K L') :
    ∀ Xs : List (Pattern N), (∀ X ∈ Xs, ∃ Q ∈ K, Q.fixed ⊆ X.fixed) →
      DelKeep S base (K ∪ Xs.toFinset) (Xs ++ L')
  | [], _ => by simpa using h
  | X :: Xs, hX => by
    have ih := delKeep_add_covered h Xs fun Y hY => hX Y (List.mem_cons_of_mem _ hY)
    obtain ⟨Q, hQ, hQX⟩ := hX X List.mem_cons_self
    rw [union_toFinset_cons, List.cons_append]
    exact .sieve ih (Or.inl ⟨Q, mem_union_left _ hQ, hQX⟩)

/-! ### The eliminated family -/

/-- **The family with the spare variable eliminated.** A face of `G` that does not read `p`, or the
union of a world-0 part and a world-1 part of two faces of `G` that read `p`. -/
def InPhi (p : Fin N) (G : Finset (Pattern N)) (Q : Pattern N) : Prop :=
  (Q ∈ G ∧ ∀ a, (p, a) ∉ Q.fixed) ∨
  ∃ R0 ∈ G, ∃ R1 ∈ G, (p, false) ∈ R0.fixed ∧ (p, true) ∈ R1.fixed ∧
    Q.fixed = R0.fixed \ {(p, false)} ∪ R1.fixed \ {(p, true)}

theorem InPhi.mono {p : Fin N} {G G' : Finset (Pattern N)} {Q : Pattern N} (h : InPhi p G Q)
    (hG : G ⊆ G') : InPhi p G' Q := by
  rcases h with ⟨h1, h2⟩ | ⟨R0, h0, R1, h1, h2, h3, h4⟩
  · exact Or.inl ⟨hG h1, h2⟩
  · exact Or.inr ⟨R0, hG h0, R1, hG h1, h2, h3, h4⟩

theorem InPhi.form {p : Fin N} {G : Finset (Pattern N)} {Q : Pattern N} (h : InPhi p G Q) :
    Form p G Q := by
  intro c
  rcases h with ⟨h1, h2⟩ | ⟨R0, h0, R1, h1, h2, h3, h4⟩
  · exact ⟨Q, h1, h2 _, sdiff_subset⟩
  · cases c
    · exact ⟨R0, h0, fun ht => R0.consistent p ⟨ht, h2⟩, by rw [h4]; exact subset_union_left⟩
    · exact ⟨R1, h1, fun hf => R1.consistent p ⟨h3, hf⟩, by rw [h4]; exact subset_union_right⟩

/-- A family containing the eliminated family covers every product face. -/
theorem cov_of_inPhi {p : Fin N} {G K : Finset (Pattern N)} (h : ∀ Q, InPhi p G Q → Q ∈ K) :
    Cov p G K := by
  intro R0 hR0 R1 hR1 h0 h1
  by_cases hf : (p, false) ∈ R0.fixed
  · by_cases ht : (p, true) ∈ R1.fixed
    · by_cases hinc : Incons (R0.fixed \ {(p, false)} ∪ R1.fixed \ {(p, true)})
      · exact Or.inl hinc
      · exact Or.inr ⟨ofSet _ hinc, h _ (Or.inr ⟨R0, hR0, R1, hR1, hf, ht, rfl⟩), subset_rfl⟩
    · refine Or.inr ⟨R1, h _ (Or.inl ⟨hR1, fun a => ?_⟩), fun x hx =>
        mem_union_right _ (mem_sdiff.mpr ⟨hx, ?_⟩)⟩
      · cases a
        · exact h1
        · exact ht
      · rw [mem_singleton]
        rintro rfl
        exact ht hx
  · refine Or.inr ⟨R0, h _ (Or.inl ⟨hR0, fun a => ?_⟩), fun x hx =>
      mem_union_left _ (mem_sdiff.mpr ⟨hx, ?_⟩)⟩
    · cases a
      · exact hf
      · exact h0
    · rw [mem_singleton]
      rintro rfl
      exact hf hx

/-- A covering family has a face inside every face of the eliminated family. -/
theorem covered_of_inPhi {p : Fin N} {G K : Finset (Pattern N)} (hc : Cov p G K)
    {Q : Pattern N} (h : InPhi p G Q) : ∃ X ∈ K, X.fixed ⊆ Q.fixed := by
  rcases h with ⟨h1, h2⟩ | ⟨R0, h0, R1, h1, h2, h3, h4⟩
  · rcases hc Q h1 Q h1 (h2 _) (h2 _) with hi | ⟨X, hX, hXs⟩
    · exact absurd (incons_mono hi (union_subset sdiff_subset sdiff_subset)) (not_incons Q)
    · exact ⟨X, hX, hXs.trans (union_subset sdiff_subset sdiff_subset)⟩
  · rcases hc R0 h0 R1 h1 (fun ht => R0.consistent p ⟨ht, h2⟩)
      (fun hf => R1.consistent p ⟨h3, hf⟩) with hi | ⟨X, hX, hXs⟩
    · rw [← h4] at hi
      exact absurd hi (not_incons Q)
    · exact ⟨X, hX, by rw [h4]; exact hXs⟩

open Classical in
/-- The product face of two faces (the first one when the union is inconsistent). -/
noncomputable def pf (p : Fin N) (A B : Pattern N) : Pattern N :=
  if h : Incons (A.fixed \ {(p, false)} ∪ B.fixed \ {(p, true)}) then A else ofSet _ h

theorem pf_eq {p : Fin N} {A B Q : Pattern N}
    (h : Q.fixed = A.fixed \ {(p, false)} ∪ B.fixed \ {(p, true)}) : pf p A B = Q := by
  have hn : ¬ Incons (A.fixed \ {(p, false)} ∪ B.fixed \ {(p, true)}) := by
    rw [← h]
    exact not_incons Q
  unfold pf
  rw [dif_neg hn]
  exact Pattern.eq_of_fixed_eq (by rw [ofSet_fixed, h])

/-! ### One step, for an arbitrary current family -/

/-- **One step of the product simulation**, for an arbitrary current family `G` and covering
family `K`. `Ps` lists the faces of `G` that are not faces of `K` avoiding `p`. -/
theorem step_del {S : LitSubst N → Prop} {G K : Finset (Pattern N)} {C : Pattern N} {p : Fin N}
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hform : ∀ Q ∈ K, Form p G Q) (hcov : Cov p G K)
    (Ps : List (Pattern N)) (hPsG : ∀ R ∈ Ps, R ∈ G)
    (hPs : ∀ R ∈ G, R ∉ Ps → R ∈ K ∧ ∀ a, (p, a) ∉ R.fixed) :
    ∃ ext : List (Pattern N), RedundancyCheckedBy S K ext ∧ ext.length ≤ 6 * Ps.length + 3 ∧
      (∀ Q ∈ K ∪ ext.toFinset, Form p (insert C G) Q) ∧
      Cov p (insert C G) (K ∪ ext.toFinset) := by
  have hform' : ∀ Q ∈ K ∪ ([] : List (Pattern N)).toFinset, Form p (insert C G) Q := by
    intro Q hQ
    exact (hform Q (by simpa using hQ)).mono (subset_insert _ _) subset_rfl
  have hself : ∀ R ∈ G, R ∉ Ps → ∀ (a : Bool) (t : Finset (Fin N × Bool))
      (K' : Finset (Pattern N)), K ⊆ K' →
      Incons (R.fixed \ {(p, a)} ∪ t) ∨ ∃ Q ∈ K', Q.fixed ⊆ R.fixed \ {(p, a)} ∪ t := by
    intro R hR hn a t K' hK
    obtain ⟨h1, h2⟩ := hPs R hR hn
    refine Or.inr ⟨R, hK h1, fun x hx => mem_union_left _ (mem_sdiff.mpr ⟨hx, ?_⟩)⟩
    rw [mem_singleton]
    rintro rfl
    exact h2 a hx
  -- world 0
  obtain ⟨e0, he0, hl0, hf0, hc0⟩ : ∃ e0 : List (Pattern N),
      RedundancyCheckedBy S K e0 ∧ e0.length ≤ 3 * Ps.length ∧
      (∀ Q ∈ K ∪ e0.toFinset, Form p (insert C G) Q) ∧
      ((p, true) ∉ C.fixed → ∀ R ∈ G, (p, false) ∉ R.fixed →
        Incons (C.fixed \ {(p, false)} ∪ R.fixed \ {(p, true)}) ∨
        ∃ Q ∈ K ∪ e0.toFinset, Q.fixed ⊆ C.fixed \ {(p, false)} ∪ R.fixed \ {(p, true)}) := by
    by_cases h0 : (p, true) ∉ C.fixed
    · obtain ⟨ext, hext, hlen0, hfx, hcx⟩ := batch hstep (b := false) (by simpa using h0)
        (Ps.filter fun R => decide ((p, false) ∉ R.fixed)) []
        (fun R hR => by
          rw [List.mem_filter] at hR
          exact ⟨mem_insert_of_mem (hPsG R hR.1), by simpa using hR.2⟩)
        .nil hform'
        (fun R hR R' hR' hb => by
          rw [List.mem_filter] at hR
          simpa using hcov R' hR' R (hPsG R hR.1) (by simpa using hb) (by simpa using hR.2))
      rw [List.append_nil] at hext hfx hcx
      refine ⟨ext, hext, hlen0.trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _)), hfx, ?_⟩
      intro _ R hR hRf
      by_cases hRP : R ∈ Ps
      · simpa using hcx R (List.mem_filter.mpr ⟨hRP, by simpa using hRf⟩)
      · exact cov_or_comm (hself R hR hRP true _ _ subset_union_left)
    · exact ⟨[], .nil, by simp, hform', fun h => absurd h h0⟩
  -- world 1
  obtain ⟨e1, he1, hl1, hf1, hc1⟩ : ∃ e1 : List (Pattern N),
      RedundancyCheckedBy S K (e1 ++ e0) ∧ e1.length ≤ 3 * (Ps.length + 1) ∧
      (∀ Q ∈ K ∪ (e1 ++ e0).toFinset, Form p (insert C G) Q) ∧
      ((p, false) ∉ C.fixed → ∀ R ∈ C :: Ps, (p, true) ∉ R.fixed →
        Incons (C.fixed \ {(p, true)} ∪ R.fixed \ {(p, false)}) ∨
        ∃ Q ∈ K ∪ (e1 ++ e0).toFinset,
          Q.fixed ⊆ C.fixed \ {(p, true)} ∪ R.fixed \ {(p, false)}) := by
    by_cases h1 : (p, false) ∉ C.fixed
    · obtain ⟨ext, hext, hlen1, hfx, hcx⟩ := batch hstep (b := true) (by simpa using h1)
        ((C :: Ps).filter fun R => decide ((p, true) ∉ R.fixed)) e0
        (fun R hR => by
          rw [List.mem_filter] at hR
          refine ⟨?_, by simpa using hR.2⟩
          rcases List.mem_cons.mp hR.1 with rfl | h
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (hPsG R h))
        he0 hf0
        (fun R hR R' hR' hb => by
          rw [List.mem_filter] at hR
          have hRt : (p, true) ∉ R.fixed := by simpa using hR.2
          have hb' : (p, false) ∉ R'.fixed := by simpa using hb
          simp only [Bool.not_true]
          rcases List.mem_cons.mp hR.1 with rfl | h
          · exact cov_or_comm (hc0 hRt R' hR' hb')
          · exact cov_or_comm (cov_or_mono subset_union_left
              (hcov R (hPsG R h) R' hR' hRt hb')))
      refine ⟨ext, hext, hlen1.trans (Nat.mul_le_mul_left _ ?_), hfx, ?_⟩
      · simpa using List.length_filter_le _ (C :: Ps)
      · intro _ R hR hRt
        simpa using hcx R (List.mem_filter.mpr ⟨hR, by simpa using hRt⟩)
    · exact ⟨[], by simpa using he0, by simp, by simpa using hf0, fun h => absurd h h1⟩
  refine ⟨e1 ++ e0, he1, ?_, hf1, ?_⟩
  · rw [List.length_append]
    omega
  · intro R0 hR0 R1 hR1 h0 h1
    have hKK : K ∪ e0.toFinset ⊆ K ∪ (e1 ++ e0).toFinset := kmono _ _ _
    have hKK' : K ⊆ K ∪ (e1 ++ e0).toFinset := subset_union_left
    rcases mem_insert.mp hR1 with hRC | hR1
    · rw [hRC] at h1 ⊢
      rcases mem_insert.mp hR0 with hR0C | hR0
      · rw [hR0C] at h0 ⊢
        exact cov_or_comm (hc1 h1 C List.mem_cons_self h0)
      · by_cases hRP : R0 ∈ Ps
        · exact cov_or_comm (hc1 h1 R0 (List.mem_cons_of_mem _ hRP) h0)
        · exact hself R0 hR0 hRP false _ _ hKK'
    · rcases mem_insert.mp hR0 with hR0C | hR0
      · rw [hR0C] at h0 ⊢
        exact cov_or_mono hKK (hc0 h0 R1 hR1 h1)
      · exact cov_or_mono hKK' (hcov R0 hR0 R1 hR1 h0 h1)

/-! ### The simulation -/

/-- **An added line.** -/
theorem product_del_add {S₀ : Pattern N → LitSubst N → Prop} {S : LitSubst N → Prop}
    {base G K : Finset (Pattern N)} {L L' : List (Pattern N)} {C : Pattern N} {p : Fin N}
    (hbase : ∀ P ∈ base, ∀ a, (p, a) ∉ P.fixed) (hG : DelKeep S₀ base G L)
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hK : DelKeep (fun _ => S) base K L') (hlen : L'.length ≤ 4 * L.length ^ 2)
    (hKG : ∀ Q, Q ∈ K ↔ InPhi p G Q) :
    ∃ (K₂ : Finset (Pattern N)) (L₂ : List (Pattern N)), DelKeep (fun _ => S) base K₂ L₂ ∧
      L₂.length ≤ 4 * (L.length + 1) ^ 2 ∧ ∀ Q, Q ∈ K₂ ↔ InPhi p (insert C G) Q := by
  classical
  have hcard : (G \ base).card ≤ L.length := by
    have h1 : G \ base ⊆ L.toFinset := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      rcases mem_union.mp (hG.subset hx1) with h | h
      · exact absurd h hx2
      · exact h
    exact (card_le_card h1).trans (List.toFinset_card_le L)
  obtain ⟨ext, hext, hel, -, hc⟩ := step_del hstep (fun Q hQ => ((hKG Q).mp hQ).form)
    (cov_of_inPhi fun Q hQ => (hKG Q).mpr hQ) (G \ base).toList
    (fun R hR => (mem_sdiff.mp (mem_toList.mp hR)).1)
    (fun R hR hn => by
      have hb : R ∈ base := by
        by_contra hb
        exact hn (mem_toList.mpr (mem_sdiff.mpr ⟨hR, hb⟩))
      exact ⟨hK.base_subset hb, hbase R hb⟩)
  rw [length_toList] at hel
  have h1 := delKeep_append_checked hK hext
  set cand : Finset (Pattern N) :=
    insert C ((G \ base).image (pf p C) ∪ (G \ base).image fun R => pf p R C) with hcand
  set news : List (Pattern N) := (cand.filter (InPhi p (insert C G))).toList with hnews
  have hnl : news.length ≤ 2 * L.length + 1 := by
    rw [hnews, length_toList]
    refine (card_filter_le _ _).trans ?_
    rw [hcand]
    refine (card_insert_le _ _).trans ?_
    have h2 := card_union_le ((G \ base).image (pf p C)) ((G \ base).image fun R => pf p R C)
    have h3 := card_image_le (s := G \ base) (f := pf p C)
    have h4 := card_image_le (s := G \ base) (f := fun R => pf p R C)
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
    have e : 4 * (L.length + 1) ^ 2 = 4 * L.length ^ 2 + 8 * L.length + 4 := by ring
    omega
  · by_cases hQK : Q ∈ K
    · exact mem_union_left _ (mem_union_left _ hQK)
    refine mem_union_right _ ?_
    rw [hnews, List.mem_toFinset, mem_toList, mem_filter]
    refine ⟨?_, h⟩
    have hnb : ∀ R ∈ G, ∀ a, (p, a) ∈ R.fixed → R ∈ G \ base := fun R hR a ha =>
      mem_sdiff.mpr ⟨hR, fun hb => hbase R hb a ha⟩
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

/-- **The product simulation with deletion (one spare variable).** Let `p` be a variable that no
face of
`base` reads. Every derivation from `base` with deletion of derived lines and witnesses in a
class `S₀` (e.g. all witnesses) gives a derivation from `base` with deletion of derived lines
whose witnesses are world witnesses `tauW p b σ` (they fix `p`), with at most `4 |L|²` added
lines, and whose current family is exactly the current family of the original with `p`
eliminated. -/
theorem eliminate_spare_variable {S₀ : Pattern N → LitSubst N → Prop} {S : LitSubst N → Prop}
    {base : Finset (Pattern N)} {p : Fin N}
    (hS : ∀ A σ, S₀ A σ → ∀ b, S (tauW p b σ))
    (hbase : ∀ P ∈ base, ∀ a, (p, a) ∉ P.fixed)
    {G : Finset (Pattern N)} {L : List (Pattern N)} (h : DelKeep S₀ base G L) :
    ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)), DelKeep (fun _ => S) base K L' ∧
      L'.length ≤ 4 * L.length ^ 2 ∧ ∀ Q, Q ∈ K ↔ InPhi p G Q := by
  induction h with
  | start =>
    refine ⟨base, [], .start, by simp, fun Q => ⟨fun hQ => Or.inl ⟨hQ, hbase Q hQ⟩, ?_⟩⟩
    rintro (⟨h1, -⟩ | ⟨R0, h0, -, -, h2, -⟩)
    · exact h1
    · exact absurd h2 (hbase R0 h0 _)
  | sieve hd hs ih =>
    obtain ⟨K, L', h1, h2, h3⟩ := ih
    simpa only [List.length_cons] using product_del_add hbase hd (Or.inl hs) h1 h2 h3
  | subst σ hσ hd hc ih =>
    obtain ⟨K, L', h1, h2, h3⟩ := ih
    simpa only [List.length_cons] using
      product_del_add hbase hd (Or.inr ⟨σ, hc, hS _ σ hσ⟩) h1 h2 h3
  | @del G L P hd hP ih =>
    classical
    obtain ⟨K, L', h1, h2, h3⟩ := ih
    refine ⟨K.filter (InPhi p (G.erase P)), L', delKeep_shrink h1 ?_ (filter_subset _ _), h2,
      fun Q => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
        ⟨(h3 Q).mpr (h.mono (erase_subset _ _)), h⟩⟩⟩
    intro Q hQ
    exact mem_filter.mpr ⟨h1.base_subset hQ,
      Or.inl ⟨(DelKeep.del P hd hP).base_subset hQ, hbase Q hQ⟩⟩

/-- **The refutation form.** -/
theorem product_del_refutes {S₀ : Pattern N → LitSubst N → Prop} {S : LitSubst N → Prop}
    {base : Finset (Pattern N)} {p : Fin N}
    (hS : ∀ A σ, S₀ A σ → ∀ b, S (tauW p b σ))
    (hbase : ∀ P ∈ base, ∀ a, (p, a) ∉ P.fixed)
    {G : Finset (Pattern N)} {L : List (Pattern N)} (h : DelKeep S₀ base G L)
    (hemp : Pattern.empty N ∈ G) :
    ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)), DelKeep (fun _ => S) base K L' ∧
      L'.length ≤ 4 * L.length ^ 2 ∧ Pattern.empty N ∈ K := by
  obtain ⟨K, L', h1, h2, h3⟩ := eliminate_spare_variable hS hbase h
  exact ⟨K, L', h1, h2, (h3 _).mpr (Or.inl ⟨hemp, by simp [Pattern.empty]⟩)⟩

/-! ### Several spare variables -/

/-- The number of added lines after eliminating `k` spare variables. -/
def blow4 : ℕ → ℕ → ℕ
  | 0, ℓ => ℓ
  | k + 1, ℓ => 4 * blow4 k ℓ ^ 2

theorem four_mul_blow4 (k ℓ : ℕ) : 4 * blow4 k ℓ = (4 * ℓ) ^ (2 ^ k) := by
  induction k with
  | zero => simp [blow4]
  | succ k ih =>
    simp only [blow4, pow_succ, pow_mul]
    rw [← ih]
    ring

/-- **The product simulation with deletion, for a list of spare variables.** -/
theorem many_del {S₀ : Pattern N → LitSubst N → Prop} {base : Finset (Pattern N)} :
    ∀ (qs : List (Fin N)), qs.Nodup → (∀ P ∈ base, ∀ q ∈ qs, ∀ a, (q, a) ∉ P.fixed) →
      ∀ {G : Finset (Pattern N)} {L : List (Pattern N)}, DelKeep S₀ base G L →
      Pattern.empty N ∈ G →
      ∃ (K : Finset (Pattern N)) (L' : List (Pattern N)),
        DelKeep (fun _ τ => ∀ q ∈ qs, FixP q τ) base K L' ∧
        L'.length ≤ blow4 qs.length L.length ∧ Pattern.empty N ∈ K := by
  intro qs
  induction qs with
  | nil =>
    intro _ _ G L h hemp
    exact ⟨G, L, h.mono_witness (by simp), by simp [blow4], hemp⟩
  | cons q qs ih =>
    intro hnd hbase G L h hemp
    obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨K1, L1, h1, hl1, he1⟩ :=
      ih hnd' (fun P hP q' hq' => hbase P hP q' (by simp [hq'])) h hemp
    obtain ⟨K2, L2, h2, hl2, he2⟩ := product_del_refutes
      (S := fun τ => ∀ q' ∈ q :: qs, FixP q' τ) (p := q)
      (fun _ σ hσ b q' hq' => by
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact tauW_self _ b σ
        · exact tauW_fix (hσ q' hq') (fun he => hq (he ▸ hq')))
      (fun P hP => hbase P hP q (by simp)) h1 he1
    refine ⟨K2, L2, h2, hl2.trans ?_, he2⟩
    simp only [List.length_cons, blow4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl1 _)

end SpareVariable

end Redundancy
