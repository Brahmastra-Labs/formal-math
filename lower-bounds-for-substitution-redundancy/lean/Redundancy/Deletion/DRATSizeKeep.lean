import Redundancy.OtherSystems.BCClosureRandom
import Redundancy.OtherSystems.BCLower

/-!
# DRAT⁻ that keeps the input

An exponential size lower bound for DRAT⁻ in which the clauses of the formula are never deleted, on
sparse random-like 3-CNF formulas. Used for Theorem 3(a).
-/

/-! ## DRAT⁻ that keeps the formula

Erasure helps a RAT line in two ways: a clause *of the formula* that would
fail the check is erased (this is what frees a variable, and what the Gaussian-elimination
refutations of use), or a *derived* line that would fail the check is erased. The
second kind is harmless for the lower bound for a reason visible in its proof: the
invariant "no member of the Duplicator is a line" (`Counting.not_mem_of_rigidAt`) handles a RAT
line `A` on `x := c` by rigidity, which produces a clause `Q` *of the formula* through `x` and
a member containing `A ∪ Q∖x`; the only checks of `A` that are used are the one against `Q` and
unit propagation from the current family. Lines that were erased are never looked at, and a
line that is not there cannot be a member.

* `DelKeep S base G L`: sieve steps and redundant lines with witnesses in `S`, checked against
  the *current* family `G`, with erasure of any face not in `base`; `L` is the list of lines
  added. `DelKeep.of_lineCheckedBy`: it contains the system without erasure;
  `DelKeep.delChecked`: it is a fragment of the deletion system `DelChecked` .
* `DelKeep.not_mem_of_rigidAt`, `size_lowerBound_of_avgRigidAt_keep`: the invariant and the counting
  of for `DelKeep`.
* The chain, with `LineCheckedBy` replaced by `DelKeep`
  (the statements are the same and the proofs pass the derivation down unchanged).

* Not a lower bound for DRAT⁻: erasing clauses of the formula is exactly what is excluded, and by
  Buss–Thapen (LMCS 2021, arXiv:1909.00520, Theorems 3.3, 4.4, 5.4; numbering not re-checked)
  that is where the strength of DRAT⁻ is: on the
  bit pigeonhole principle DRAT⁻ without erasure of initial clauses needs `2^{n/60}` lines
  (their Theorem 5.4, the statement mirrored here on random 3-CNF) while unrestricted DRAT⁻ is
  polynomial. A Davis–Putnam elimination erases clauses of the formula and is outside
  `DelKeep`.
* The proofs of the wrappers are those of verbatim; only the invariant
  (`DelKeep.not_mem_of_rigidAt`) is new, and it is the old one with the family `F ∪ L` replaced
  by the current family.
* The containment of RAT⁻ is strict as a relation on steps only (after erasing a derived line a
  RAT line can pass that failed before); whether `DelKeep` is stronger than RAT⁻ as a proof
  system is not known to us. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Filter Sparse

variable {n : ℕ}

/-! ### The system -/

/-- **A checked derivation with erasure of derived lines.** `DelKeep S base G L`: from `base`,
the current family is `G` and `L` is the list of lines added (newest first). Additions are
checked against the current family; any face not in `base` may be erased. -/
inductive DelKeep (S : Pattern n → LitSubst n → Prop) (base : Finset (Pattern n)) :
    Finset (Pattern n) → List (Pattern n) → Prop where
  | start : DelKeep S base base []
  | sieve {G : Finset (Pattern n)} {L : List (Pattern n)} {A : Pattern n} : DelKeep S base G L →
      FamilySieveStep G A → DelKeep S base (insert A G) (A :: L)
  | subst {G : Finset (Pattern n)} {L : List (Pattern n)} {A : Pattern n} (σ : LitSubst n) :
      S A σ → DelKeep S base G L → SRCheck G A σ → DelKeep S base (insert A G) (A :: L)
  | del {G : Finset (Pattern n)} {L : List (Pattern n)} (P : Pattern n) : DelKeep S base G L →
      P ∉ base → DelKeep S base (G.erase P) L

theorem DelKeep.base_subset {S : Pattern n → LitSubst n → Prop} {base G : Finset (Pattern n)}
    {L : List (Pattern n)} (h : DelKeep S base G L) : base ⊆ G := by
  induction h with
  | start => exact subset_rfl
  | sieve _ _ ih => exact ih.trans (subset_insert _ _)
  | subst _ _ _ _ ih => exact ih.trans (subset_insert _ _)
  | del P _ hP ih =>
    exact fun Q hQ => mem_erase.mpr ⟨fun e => hP (e ▸ hQ), ih hQ⟩

theorem DelKeep.subset {S : Pattern n → LitSubst n → Prop} {base G : Finset (Pattern n)}
    {L : List (Pattern n)} (h : DelKeep S base G L) : G ⊆ base ∪ L.toFinset := by
  induction h with
  | start => exact subset_union_left
  | sieve _ _ ih =>
    rw [union_toFinset_cons]
    exact insert_subset_insert _ ih
  | subst _ _ _ _ ih =>
    rw [union_toFinset_cons]
    exact insert_subset_insert _ ih
  | del P _ _ ih => exact (erase_subset _ _).trans ih

theorem DelKeep.mono_witness {S S' : Pattern n → LitSubst n → Prop}
    (hS : ∀ A σ, S A σ → S' A σ) {base G : Finset (Pattern n)} {L : List (Pattern n)}
    (h : DelKeep S base G L) : DelKeep S' base G L := by
  induction h with
  | start => exact .start
  | sieve _ hs ih => exact .sieve ih hs
  | subst σ hσ _ hc ih => exact .subst σ (hS _ _ hσ) ih hc
  | del P _ hP ih => exact .del P ih hP

/-- **The system without erasure is inside.** -/
theorem DelKeep.of_lineCheckedBy {S : Pattern n → LitSubst n → Prop} {base : Finset (Pattern n)}
    {L : List (Pattern n)} (h : LineCheckedBy S base L) :
    DelKeep S base (base ∪ L.toFinset) L := by
  induction h with
  | nil => simpa using (DelKeep.start (S := S) (base := base))
  | sieve _ hs ih =>
    rw [union_toFinset_cons]
    exact .sieve ih hs
  | subst σ hσ _ hc ih =>
    rw [union_toFinset_cons]
    exact .subst σ hσ ih hc

/-- The witnesses of a derivation, as a finite class. -/
theorem DelKeep.exists_witnesses {S : Pattern n → LitSubst n → Prop}
    {base G : Finset (Pattern n)} {L : List (Pattern n)} (h : DelKeep S base G L) :
    ∃ W : Finset (Pattern n × LitSubst n), W.card ≤ L.length ∧ (∀ p ∈ W, S p.1 p.2) ∧
      DelKeep (fun A σ => (A, σ) ∈ W) base G L := by
  classical
  induction h with
  | start => exact ⟨∅, by simp, by simp, .start⟩
  | sieve _ hstep ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    exact ⟨W, by simp only [List.length_cons]; omega, hWS, .sieve hW hstep⟩
  | @subst G L A σ hσ _ hcheck ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    refine ⟨insert (A, σ) W, ?_, ?_, .subst σ (mem_insert_self _ _)
      (hW.mono_witness fun _ _ h => mem_insert_of_mem h) hcheck⟩
    · have := card_insert_le (A, σ) W
      simp only [List.length_cons]
      omega
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hσ
      · exact hWS p hp
  | del P _ hP ih =>
    obtain ⟨W, hWc, hWS, hW⟩ := ih
    exact ⟨W, hWc, hWS, .del P hW hP⟩

/-! ### The invariant and the counting -/

/-- **The invariant with erasure of derived lines.** `Counting.not_mem_of_rigidAt` for `DelKeep`:
no member of the family is a face of the current family. The step for a redundant line uses its
check against a clause of the base only, and the base is never erased. -/
theorem DelKeep.not_mem_of_rigidAt {F : Finset (Pattern n)} {q k w : ℕ} {ρ : Pattern n}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q)
    (H : ConsistencyFamily F k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hsat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P)
    (hk2 : w + 2 * max w q + 1 < k) {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → H.mem A →
      RigidAt F H A σ)
    {G : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelKeep S F G L)
    (hLw : ∀ A ∈ L, Compat ρ A → A.width ≤ w) :
    ∀ P ∈ G, ¬ H.mem P := by
  induction hL with
  | start => exact fun P hP => H.avoids P hP
  | @sieve G L A _ hstep ih =>
    have ih' := ih fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hA
      have hAw := hLw P List.mem_cons_self (hclash P hA)
      rcases hstep with ⟨Q, hQ, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
      · exact ih' Q hQ (H.down hA hle)
      · obtain ⟨β, hβ, hle, -, hi⟩ := H.exists_fixing hA (by omega) i
        obtain ⟨c, hc'⟩ := (Pattern.mem_support_iff β i).mp hi
        have hcov : ∀ v, β.Covers v → P.Covers v ∧ v i = c := fun v hv =>
          ⟨Pattern.covers_of_le hle v hv, hv _ hc'⟩
        cases c
        · exact ih' P0 hP0 (H.down hβ (le_of_covers fun v hv => h0 v (hcov v hv)))
        · exact ih' P1 hP1 (H.down hβ (le_of_covers fun v hv => h1 v (hcov v hv)))
    · exact ih' P hP
  | @subst G L A σ hσ h' hcheck ih =>
    have hLw' : ∀ B ∈ L, Compat ρ B → B.width ≤ w := fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    have ih' := ih hLw'
    have hbase := h'.base_subset
    have hsubG := h'.subset
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hmem
      have hA : P.width ≤ w := hLw P List.mem_cons_self (hclash P hmem)
      obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hrig P σ hσ hA hmem
      have hQ' : Q ∈ insert P G := by
        rcases mem_insert.mp hQ with rfl | hQ
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hbase hQ)
      have hQw : Q.width ≤ max w q := by
        rcases mem_insert.mp hQ with rfl | hQ
        · exact hA.trans (le_max_left _ _)
        · exact (hFw Q hQ).trans (le_max_right _ _)
      rcases hcheck Q hQ' with hk' | hup
      · exact hkill hk'
      · set C' := subPat β _ hsub
        have hC'w : C'.width ≤ w + max w q := by
          change (P.fixed ∪ σ.pull Q.fixed).card ≤ _
          have h1 := card_union_le P.fixed (σ.pull Q.fixed)
          have h2 := card_pull_le σ Q.fixed
          have h3 : P.fixed.card ≤ w := hA
          have h4 : Q.fixed.card ≤ max w q := hQw
          omega
        have hup' : UnitRefutable (restrictFam ρ G) C'.fixed :=
          unitRefutable_of_union (unitRefutable_restrict hup)
        have hGw : ∀ B ∈ G, Compat ρ B → B.width ≤ max w q := by
          intro B hB hc
          rcases mem_union.mp (hsubG hB) with h | h
          · exact (hFw B h).trans (le_max_right _ _)
          · exact (hLw' B (List.mem_toFinset.mp h) hc).trans (le_max_left _ _)
        have hG : ∀ B ∈ restrictFam ρ G, ¬ H.mem B := by
          intro B hB hBm
          rcases mem_union.mp hB with h | h
          · obtain ⟨B0, hB0, rfl⟩ := mem_image.mp h
            obtain ⟨hB0G, hc⟩ := mem_filter.mp hB0
            refine ih' B0 hB0G (hsat _ B0 hBm ?_ ?_)
            · intro ib hib
              by_cases hr : ib ∈ ρ.fixed
              · exact mem_union_right _ hr
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hib, hr⟩)
            · have := hGw B0 hB0G hc
              have : max w q ≤ k := by omega
              omega
          · obtain ⟨ib, hib, rfl⟩ := mem_image.mp h
            have := hclash _ hBm (ib.1, !ib.2) (by simp [negUnit])
            simp only [Bool.not_not] at this
            exact this hib
        have hGw' : ∀ B ∈ restrictFam ρ G, B.width ≤ max w q := by
          intro B hB
          rcases mem_union.mp hB with h | h
          · obtain ⟨B0, hB0, rfl⟩ := mem_image.mp h
            obtain ⟨hB0G, hc⟩ := mem_filter.mp hB0
            exact (card_le_card sdiff_subset).trans (hGw B0 hB0G hc)
          · obtain ⟨ib, -, rfl⟩ := mem_image.mp h
            change ({(ib.1, !ib.2)} : Finset (Fin n × Bool)).card ≤ _
            rw [card_singleton]
            exact hq.trans (le_max_right _ _)
        have hkC : C'.width + max w q + 1 < k := by
          have hm := le_max_left w q
          generalize max w q = M at hC'w hk2 hm ⊢
          omega
        exact H.not_mem_of_unitRefutable hG hGw' (C := C') hup' hkC
          (H.down hβ (subPat_le β _ hsub))
    · exact ih' P hP
  | @del G L P _ _ ih => exact fun Q hQ => ih hLw Q (mem_of_mem_erase hQ)

open Classical in

/-- **The size lower bound from averaged rigidity, with erasure of derived lines.**
`Counting.size_lowerBound_of_averageRigid` for `DelKeep`; the size is the number of lines added. -/
theorem size_lowerBound_of_avgRigidAt_keep {F : Finset (Pattern n)} {q k w b N : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) {ρ : Fin N → Pattern n}
    {fam : Fin N → ConsistencyFamily F k}
    (hN : 0 < N) (had : ∀ i, AdaptedTo F (ρ i) (fam i))
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop} (hrig : AvgRigidAt F fam w b S)
    {G : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelKeep S F G L)
    (href : Pattern.empty n ∈ G) : 2 ^ b ≤ 2 * L.length := by
  classical
  obtain ⟨W, hWc, hWS, hLW⟩ := hL.exists_witnesses
  by_contra hlt
  push Not at hlt
  set Wide := L.toFinset.filter fun A => w < A.width with hWide
  set Nar := W.filter fun p => p.1.width ≤ w with hNar
  set Bad1 := Wide.biUnion fun A => (univ : Finset (Fin N)).filter fun i => Compat (ρ i) A
  set Bad2 := Nar.biUnion fun p => (univ : Finset (Fin N)).filter fun i =>
    (fam i).mem p.1 ∧ ¬ RigidAt F (fam i) p.1 p.2
  have hWidec : Wide.card ≤ L.length := (card_filter_le _ _).trans (List.toFinset_card_le L)
  have hNarc : Nar.card ≤ L.length := (card_filter_le _ _).trans hWc
  have h1 : 2 ^ b * Bad1.card ≤ Wide.card * N := by
    calc 2 ^ b * Bad1.card ≤ 2 ^ b * ∑ A ∈ Wide,
          ((univ : Finset (Fin N)).filter fun i => Compat (ρ i) A).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ A ∈ Wide, 2 ^ b * ((univ : Finset (Fin N)).filter fun i => Compat (ρ i) A).card := by
          rw [mul_sum]
      _ ≤ ∑ _A ∈ Wide, N := sum_le_sum fun A hA => hspread A (mem_filter.mp hA).2
      _ = Wide.card * N := by rw [sum_const, smul_eq_mul]
  have h2 : 2 ^ b * Bad2.card ≤ Nar.card * N := by
    calc 2 ^ b * Bad2.card ≤ 2 ^ b * ∑ p ∈ Nar, ((univ : Finset (Fin N)).filter fun i =>
          (fam i).mem p.1 ∧ ¬ RigidAt F (fam i) p.1 p.2).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Nar, 2 ^ b * ((univ : Finset (Fin N)).filter fun i =>
          (fam i).mem p.1 ∧ ¬ RigidAt F (fam i) p.1 p.2).card := by
          rw [mul_sum]
      _ ≤ ∑ _p ∈ Nar, N := sum_le_sum fun p hp => by
          obtain ⟨hpW, hpw⟩ := mem_filter.mp hp
          convert hrig p.1 p.2 (hWS p hpW) hpw using 3
      _ = Nar.card * N := by rw [sum_const, smul_eq_mul]
  have hlt2 : (Bad1 ∪ Bad2).card < N := by
    by_contra hge
    push Not at hge
    have hu := card_union_le Bad1 Bad2
    have : 2 ^ b * N ≤ (Wide.card + Nar.card) * N := by
      calc 2 ^ b * N ≤ 2 ^ b * (Bad1 ∪ Bad2).card := Nat.mul_le_mul_left _ hge
        _ ≤ 2 ^ b * (Bad1.card + Bad2.card) := Nat.mul_le_mul_left _ hu
        _ = 2 ^ b * Bad1.card + 2 ^ b * Bad2.card := by ring
        _ ≤ Wide.card * N + Nar.card * N := Nat.add_le_add h1 h2
        _ = (Wide.card + Nar.card) * N := by ring
    have := Nat.le_of_mul_le_mul_right this hN
    omega
  obtain ⟨i, hiBad⟩ : ∃ i : Fin N, i ∉ Bad1 ∪ Bad2 := by
    by_contra hno
    push Not at hno
    have : (univ : Finset (Fin N)).card ≤ (Bad1 ∪ Bad2).card := card_le_card fun i _ => hno i
    rw [card_univ, Fintype.card_fin] at this
    omega
  have hLw : ∀ A ∈ L, Compat (ρ i) A → A.width ≤ w := by
    intro A hA hc
    by_contra hw
    push Not at hw
    exact hiBad (mem_union_left _ (mem_biUnion.mpr ⟨A, mem_filter.mpr
      ⟨List.mem_toFinset.mpr hA, hw⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩))
  refine DelKeep.not_mem_of_rigidAt hq hFw (fam i) (had i).clash (had i).sat hk2
    (fun A σ hp hA hmem => ?_) hLW hLw _ href (fam i).empty_mem
  by_contra hno
  exact hiBad (mem_union_right _ (mem_biUnion.mpr ⟨(A, σ), mem_filter.mpr ⟨hp, hA⟩,
    mem_filter.mpr ⟨mem_univ _, hmem, hno⟩⟩))

/-! ### The chain, -/

end Cnf

end Redundancy
