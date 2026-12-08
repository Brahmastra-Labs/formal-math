import Redundancy.Deletion.DRATRestrictionTradeoff

/-!
# Rigidity for the residual formula

The invariant and the counting for a residual formula after deletions, and the lower bound from
averaged rigidity. Used for Theorem 3.
-/

/-! ## The residual-family lower bound for SR⁻ with erasure of clauses of the formula

The system is `DelBud S ok F G L D` : lines are added by a sieve step
or as substitution-redundant lines with a witness in the class `S` (any class: full SR⁻ for
`S = fun _ _ => True`), each **checked against the current family**; derived lines are erased
freely; clauses of `F` may be erased too, and `D` records which were.

Fix `F' ⊆ F` and suppose the derivation never erases a clause of `F'` (`∀ Q ∈ D, Q ∉ F'`; take
`F' = F \ D` for the final `D`). Take a consistency family `H` **for `F'`**, adapted to a
restriction `ρ`, rigid for `F'`, in which no clause of `F \ F'` is a member (for instance because
`ρ` satisfies each of them). Then no current line is ever a member of `H`:

* at the start, clauses of `F'` are avoided by `H` and the others are rejected by hypothesis;
  the erasable clauses are treated as *derived lines that happen to be present at time 0*;
* a redundant line `A` with witness `σ` that is a member has, by rigidity **for `F'`**, an
  obstruction clause `Q ∈ insert A F'`. `Q` is in the current family because clauses of `F'` are
  never erased, so the check against `Q` was made; the unit refutation it produced contradicts
  the invariant (`upContra`);
* the *time* of an erasure does not matter: a clause erased late was a non-member all along.

Compared : no condition on the steps, any witness class (not only
one-literal), and the erased clauses need only be **rejected** (one hit by `ρ` suffices, not two).
The price is that the Duplicator must be one for `F \ D`, not for `F`.

* `DelBud.not_mem_of_rigidAt_resid`: the invariant.
* **`budget_tradeoff_core`**: the counting, over any finite index type `ι`:
  `2^b · |ι| ≤ 2 · |L| · N` when wide lines survive, and narrow members fail rigidity, at no
  more than `N / 2^b` indices.

* Nothing here is a DRAT⁻ or DSR⁻ lower bound. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity
open RandomXor Finset Filter DeletionLemmas Sparse

variable {n : ℕ}

/-! ### The invariant -/

/-- **The invariant for the residual formula.** `H` is a consistency family for `F' ⊆ F`, adapted
to `ρ`, rigid for `F'`, and rejects the clauses of `F` outside `F'`. A derivation from `F` that
never erases a clause of `F'` never has a member of `H` among its current lines. -/
theorem DelBud.not_mem_of_rigidAt_resid {F F' : Finset (Pattern n)} {q k w : ℕ} {ρ : Pattern n}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    (H : ConsistencyFamily F' k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hsat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P)
    (hout : ∀ Q ∈ F, Q ∉ F' → ¬ H.mem Q)
    (hk2 : w + 2 * max w q + 1 < k) {S : Pattern n → LitSubst n → Prop}
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → H.mem A →
      RigidAt F' H A σ)
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (hLw : ∀ A ∈ L, Compat ρ A → A.width ≤ w) :
    ∀ P ∈ G, ¬ H.mem P := by
  induction hL with
  | start =>
    intro P hP
    by_cases h : P ∈ F'
    · exact H.avoids P h
    · exact hout P hP h
  | @sieve G L D A _ hstep ih =>
    have ih' := ih hD fun B hB => hLw B (List.mem_cons_of_mem _ hB)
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
  | @subst G L D A σ hσ h' hcheck _ ih =>
    have hLw' : ∀ B ∈ L, Compat ρ B → B.width ≤ w := fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    have ih' := ih hD hLw'
    have hbase := h'.base_subset
    have hsubG := h'.subset
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hmem
      have hA : P.width ≤ w := hLw P List.mem_cons_self (hclash P hmem)
      have hGw : ∀ B ∈ G, Compat ρ B → B.width ≤ max w q := by
        intro B hB hc
        rcases mem_union.mp (hsubG hB) with h | h
        · exact (hFw B h).trans (le_max_right _ _)
        · exact (hLw' B (List.mem_toFinset.mp h) hc).trans (le_max_left _ _)
      have hMk : max w q ≤ k := by omega
      obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hrig P σ hσ hA hmem
      have hQG : Q ∈ insert P G := by
        rcases mem_insert.mp hQ with rfl | hQF
        · exact mem_insert_self _ _
        · rcases mem_union.mp (hbase (hF' hQF)) with h | h
          · exact mem_insert_of_mem h
          · exact absurd hQF (hD Q h)
      have hQw : Q.width ≤ max w q := by
        rcases mem_insert.mp hQ with rfl | hQ
        · exact hA.trans (le_max_left _ _)
        · exact (hFw Q (hF' hQ)).trans (le_max_right _ _)
      have hsk : (P.fixed ∪ σ.pull Q.fixed).card + max w q + 1 < k := by
        have h1 := card_union_le P.fixed (σ.pull Q.fixed)
        have h2 := card_pull_le σ Q.fixed
        have h3 : P.fixed.card ≤ w := hA
        have h4 : Q.fixed.card ≤ max w q := hQw
        omega
      rcases hcheck Q hQG with hk' | hup
      · exact hkill hk'
      · exact upContra hq H hclash hsat (fun B hB => ih' B hB) (le_max_right _ _) hMk hGw hβ
          hsub hsk hup
    · exact ih' P hP
  | @delDerived G L D P _ _ ih => exact fun Q hQ => ih hD hLw Q (mem_of_mem_erase hQ)
  | @delInit G L D P _ _ ih =>
    exact fun Q hQ => ih (fun Q hQ => hD Q (mem_insert_of_mem hQ)) hLw Q (mem_of_mem_erase hQ)

/-! ### The counting -/

open Classical in
/-- **The counting for the residual formula**, over any finite index type. If a face wider than
`w` is compatible with at most `N / 2^b` restrictions and a narrow line with a witness in `S`
is a non-rigid member at at most `N / 2^b` indices, every refutation from `F` that never erases
a clause of `F'` has `2^b · |ι| ≤ 2 · |L| · N`. -/
theorem budget_tradeoff_core {ι : Type} [Fintype ι] {F F' : Finset (Pattern n)}
    {q k w b N : ℕ} (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    {ρ : ι → Pattern n} {fam : ι → ConsistencyFamily F' k}
    (had : ∀ i, AdaptedTo F' (ρ i) (fam i))
    (hout : ∀ i, ∀ Q ∈ F, Q ∉ F' → ¬ (fam i).mem Q)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w →
      2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ).card ≤ N)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (href : Pattern.empty n ∈ G) :
    2 ^ b * Fintype.card ι ≤ 2 * L.length * N := by
  classical
  obtain ⟨W, hWc, hWS, hLW⟩ := hL.exists_witnesses
  by_contra hlt
  push Not at hlt
  set Wide := L.toFinset.filter fun A => w < A.width with hWide
  set Nar := W.filter fun p => p.1.width ≤ w with hNar
  set Bad1 := Wide.biUnion fun A => (univ : Finset ι).filter fun i => Compat (ρ i) A
  set Bad2 := Nar.biUnion fun p => (univ : Finset ι).filter fun i =>
    (fam i).mem p.1 ∧ ¬ RigidAt F' (fam i) p.1 p.2
  have hWidec : Wide.card ≤ L.length := (card_filter_le _ _).trans (List.toFinset_card_le L)
  have hNarc : Nar.card ≤ L.length := (card_filter_le _ _).trans hWc
  have h1 : 2 ^ b * Bad1.card ≤ Wide.card * N := by
    calc 2 ^ b * Bad1.card ≤ 2 ^ b * ∑ A ∈ Wide,
          ((univ : Finset ι).filter fun i => Compat (ρ i) A).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ A ∈ Wide, 2 ^ b * ((univ : Finset ι).filter fun i => Compat (ρ i) A).card := by
          rw [mul_sum]
      _ ≤ ∑ _A ∈ Wide, N := sum_le_sum fun A hA => hspread A (mem_filter.mp hA).2
      _ = Wide.card * N := by rw [sum_const, smul_eq_mul]
  have h2 : 2 ^ b * Bad2.card ≤ Nar.card * N := by
    calc 2 ^ b * Bad2.card ≤ 2 ^ b * ∑ p ∈ Nar, ((univ : Finset ι).filter fun i =>
          (fam i).mem p.1 ∧ ¬ RigidAt F' (fam i) p.1 p.2).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Nar, 2 ^ b * ((univ : Finset ι).filter fun i =>
          (fam i).mem p.1 ∧ ¬ RigidAt F' (fam i) p.1 p.2).card := by
          rw [mul_sum]
      _ ≤ ∑ _p ∈ Nar, N := sum_le_sum fun p hp => by
          obtain ⟨hpW, hpw⟩ := mem_filter.mp hp
          convert hrig p.1 p.2 (hWS p hpW) hpw using 3
      _ = Nar.card * N := by rw [sum_const, smul_eq_mul]
  have hlt2 : (Bad1 ∪ Bad2).card < Fintype.card ι := by
    by_contra hge
    push Not at hge
    have hu := card_union_le Bad1 Bad2
    have : 2 ^ b * Fintype.card ι ≤ 2 * L.length * N := by
      calc 2 ^ b * Fintype.card ι ≤ 2 ^ b * (Bad1 ∪ Bad2).card := Nat.mul_le_mul_left _ hge
        _ ≤ 2 ^ b * (Bad1.card + Bad2.card) := Nat.mul_le_mul_left _ hu
        _ = 2 ^ b * Bad1.card + 2 ^ b * Bad2.card := by ring
        _ ≤ Wide.card * N + Nar.card * N := Nat.add_le_add h1 h2
        _ = (Wide.card + Nar.card) * N := by ring
        _ ≤ (2 * L.length) * N := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨i, hiBad⟩ : ∃ i, i ∉ Bad1 ∪ Bad2 := by
    by_contra hno
    push Not at hno
    have : Fintype.card ι ≤ (Bad1 ∪ Bad2).card := by
      rw [← card_univ]
      exact card_le_card fun i _ => hno i
    omega
  have hLw : ∀ A ∈ L, Compat (ρ i) A → A.width ≤ w := by
    intro A hA hc
    by_contra hw
    push Not at hw
    exact hiBad (mem_union_left _ (mem_biUnion.mpr ⟨A, mem_filter.mpr
      ⟨List.mem_toFinset.mpr hA, hw⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩))
  refine DelBud.not_mem_of_rigidAt_resid hq hFw hF' (fam i) (had i).clash (had i).sat (hout i)
    hk2 (fun A σ hp hA hmem => ?_) hLW hD hLw _ href (fam i).empty_mem
  by_contra hno
  exact hiBad (mem_union_right _ (mem_biUnion.mpr ⟨(A, σ), mem_filter.mpr ⟨hp, hA⟩,
    mem_filter.mpr ⟨mem_univ _, hmem, hno⟩⟩))

open Classical in
/-- **The residual-family lower bound from averaged rigidity.** Families for `F' ⊆ F` indexed by
`Fin N`, adapted, spread, averaged-rigid for `F'`, all rejecting the clauses of `F \ F'`: every
SR⁻ refutation from `F` (witness class `S`, erasure of derived lines, erasure of clauses of
`F` outside `F'` at any time) has `2^b ≤ 2 |L|`. -/
theorem budget_lowerBound_of_avgRigidAt {F F' : Finset (Pattern n)} {q k w b N : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    {ρ : Fin N → Pattern n} {fam : Fin N → ConsistencyFamily F' k} (hN : 0 < N)
    (had : ∀ i, AdaptedTo F' (ρ i) (fam i))
    (hout : ∀ i, ∀ Q ∈ F, Q ∉ F' → ¬ (fam i).mem Q)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop} (hrig : AvgRigidAt F' fam w b S)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (href : Pattern.empty n ∈ G) : 2 ^ b ≤ 2 * L.length := by
  have h := budget_tradeoff_core hq hFw hF' had hout hspread hk2
    (fun A σ hS hA => by convert hrig A σ hS hA using 3) hL hD href
  rw [Fintype.card_fin] at h
  exact Nat.le_of_mul_le_mul_right h hN

/-! ### Pinning a member -/

/-- **Pinning.** For a member `τ` of width `≤ t`, the faces lying with `τ` inside a common member
form a `(k - t)`-consistency family. -/
def _root_.Redundancy.XorExpansion.ConsistencyFamily.pin {F : Finset (Pattern n)} {k : ℕ}
    (H : ConsistencyFamily F k)
    (τ : Pattern n) (hτ : H.mem τ) (t : ℕ) (hτw : τ.width ≤ t) : ConsistencyFamily F (k - t) where
  mem β := ∃ γ, H.mem γ ∧ β.fixed ⊆ γ.fixed ∧ τ.fixed ⊆ γ.fixed
  empty_mem := ⟨τ, hτ, by simp [Pattern.empty], subset_rfl⟩
  down := fun ⟨γ, hγ, h1, h2⟩ hle => ⟨γ, hγ, Finset.Subset.trans hle h1, h2⟩
  extend := by
    rintro β ⟨γ, hγ, h1, h2⟩ hw i hi
    set γ' := subPat γ (β.fixed ∪ τ.fixed) (union_subset h1 h2) with hγ'def
    have hγ' : H.mem γ' := H.down hγ (subPat_le _ _ _)
    have hw' : γ'.width < k := by
      have hc := card_union_le β.fixed τ.fixed
      have hb : β.fixed.card < k - t := hw
      have ht : τ.fixed.card ≤ t := hτw
      change (β.fixed ∪ τ.fixed).card < k
      omega
    by_cases hfree : γ'.Free i
    · obtain ⟨c, hc⟩ := H.extend hγ' hw' i hfree
      refine ⟨c, γ'.assign i c hfree, hc, ?_, ?_⟩
      · change insert (i, c) β.fixed ⊆ insert (i, c) (β.fixed ∪ τ.fixed)
        exact insert_subset_insert _ subset_union_left
      · change τ.fixed ⊆ insert (i, c) (β.fixed ∪ τ.fixed)
        exact subset_union_right.trans (subset_insert _ _)
    · have hex : ∃ c, (i, c) ∈ τ.fixed := by
        unfold Pattern.Free at hfree hi
        by_contra hno
        push Not at hno
        refine hfree ⟨fun h => ?_, fun h => ?_⟩
        · rcases mem_union.mp h with h | h
          · exact hi.1 h
          · exact hno true h
        · rcases mem_union.mp h with h | h
          · exact hi.2 h
          · exact hno false h
      obtain ⟨c, hc⟩ := hex
      refine ⟨c, γ, hγ, ?_, h2⟩
      change insert (i, c) β.fixed ⊆ γ.fixed
      exact insert_subset (h2 hc) h1
  avoids := fun P hP ⟨γ, hγ, h1, _⟩ => H.avoids P hP (H.down hγ h1)

/-- A pinned member is a member. -/
theorem _root_.Redundancy.XorExpansion.ConsistencyFamily.mem_of_pin_mem {F : Finset (Pattern n)}
    {k : ℕ}
    (H : ConsistencyFamily F k) {τ : Pattern n} {hτ : H.mem τ} {t : ℕ} {hτw : τ.width ≤ t}
    {β : Pattern n} (h : (H.pin τ hτ t hτw).mem β) : H.mem β := by
  obtain ⟨γ, hγ, h1, -⟩ := h
  exact H.down hγ h1

/-- **The pinned family is adapted to the same restriction.** -/
theorem _root_.Redundancy.XorExpansion.ConsistencyFamily.pin_adapted {F : Finset (Pattern n)}
    {k : ℕ}
    (H : ConsistencyFamily F k) {ρ : Pattern n} (had : AdaptedTo F ρ H) (τ : Pattern n)
    (hτ : H.mem τ) (t : ℕ) (hτw : τ.width ≤ t) (htk : t ≤ k) :
    AdaptedTo F ρ (H.pin τ hτ t hτw) where
  clash P hP := had.clash P (H.mem_of_pin_mem hP)
  sat β P := by
    rintro ⟨γ, hγ, h1, h2⟩ hsub hw
    have hin : P.fixed ∪ τ.fixed ⊆ γ.fixed ∪ ρ.fixed := by
      refine union_subset (fun ib hib => ?_) (h2.trans subset_union_left)
      rcases mem_union.mp (hsub hib) with h | h
      · exact mem_union_left _ (h1 h)
      · exact mem_union_right _ h
    have hcl := had.clash γ hγ
    have hcons : ∀ i : Fin n, ¬ ((i, true) ∈ P.fixed ∪ τ.fixed ∧
        (i, false) ∈ P.fixed ∪ τ.fixed) := by
      rintro i ⟨ht, hf⟩
      rcases mem_union.mp (hin ht) with ht | ht <;> rcases mem_union.mp (hin hf) with hf | hf
      · exact γ.consistent i ⟨ht, hf⟩
      · exact hcl (i, true) ht (by simpa using hf)
      · exact hcl (i, false) hf (by simpa using ht)
      · exact ρ.consistent i ⟨ht, hf⟩
    set P' : Pattern n := ⟨P.fixed ∪ τ.fixed, hcons⟩ with hP'
    have hP'w : P'.width ≤ k := by
      have hc := card_union_le P.fixed τ.fixed
      have h3 : P.fixed.card ≤ k - t := hw
      have h4 : τ.fixed.card ≤ t := hτw
      change (P.fixed ∪ τ.fixed).card ≤ k
      omega
    exact ⟨P', had.sat γ P' hγ hin hP'w, subset_union_left, subset_union_right⟩

/-! ### The trade-off with a proof-dependent pinned restriction -/

end Cnf

end Redundancy
