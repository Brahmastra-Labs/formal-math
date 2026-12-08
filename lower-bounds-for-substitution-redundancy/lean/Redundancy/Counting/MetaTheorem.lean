import Redundancy.Xor.Residual

/-!
# Counting over restrictions

A meta-theorem for SR⁻ size lower bounds: a CNF that carries a hard family (consistency families at
spread restrictions, a local extension oracle, rigidity on average) needs exponentially many lines
(`size_lowerBound_of_averageRigid`). This is the counting argument of Section 4, used for Theorems 1
to 4.
-/

namespace Redundancy

namespace Counting

open NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### The rigidity conclusion and adapted families, for any CNF -/

/-- **Rigidity of `(A, σ)` in the family `H`**: some clause `Q` of `F`, or `A` itself, is
reached by `σ`, and `A ∪ σ*Q` lies inside a member. -/
def RigidAt (F : Finset (Pattern n)) {k : ℕ} (H : ConsistencyFamily F k) (A : Pattern n)
    (σ : LitSubst n) : Prop :=
  ∃ Q ∈ insert A F, ¬ σ.Kills Q.fixed ∧ ∃ β, H.mem β ∧ A.fixed ∪ σ.pull Q.fixed ⊆ β.fixed

/-- **A family adapted to a restriction `ρ`**: its members never clash with `ρ`, and a face
inside a member together with `ρ` is a member as soon as it is narrow. -/
structure AdaptedTo (F : Finset (Pattern n)) {k : ℕ} (ρ : Pattern n) (H : ConsistencyFamily F k) :
    Prop where
  clash : ∀ P, H.mem P → Compat ρ P
  sat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P

/-- **The invariant, for any CNF.** `LineCheckedBy.not_mem_restricted_of_rigid` with `board T`
replaced by any `F` with clauses of width `≤ q`. -/
theorem not_mem_of_rigidAt {F : Finset (Pattern n)} {q k w : ℕ} {ρ : Pattern n}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q)
    (H : ConsistencyFamily F k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hsat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P)
    (hk2 : w + 2 * max w q + 1 < k) {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → H.mem A →
      RigidAt F H A σ)
    {L : List (Pattern n)} (hL : LineCheckedBy S F L)
    (hLw : ∀ A ∈ L, Compat ρ A → A.width ≤ w) :
    ∀ P ∈ F ∪ L.toFinset, ¬ H.mem P := by
  induction hL with
  | nil =>
    intro P hP
    exact H.avoids P (by simpa using hP)
  | @sieve A L _ hstep ih =>
    have ih' := ih fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    rw [union_toFinset_cons]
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
  | @subst A L σ hσ _ hcheck ih =>
    have hLw' : ∀ B ∈ L, Compat ρ B → B.width ≤ w := fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    have ih' := ih hLw'
    rw [union_toFinset_cons]
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · intro hmem
      have hA : P.width ≤ w := hLw P List.mem_cons_self (hclash P hmem)
      obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hrig P σ hσ hA hmem
      have hQ' : Q ∈ insert P (F ∪ L.toFinset) := by
        rcases mem_insert.mp hQ with rfl | hQ
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ hQ)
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
        have hup' : UnitRefutable (restrictFam ρ (F ∪ L.toFinset)) C'.fixed :=
          unitRefutable_of_union (unitRefutable_restrict hup)
        have hGw : ∀ B ∈ F ∪ L.toFinset, Compat ρ B → B.width ≤ max w q := by
          intro B hB hc
          rcases mem_union.mp hB with h | h
          · exact (hFw B h).trans (le_max_right _ _)
          · exact (hLw' B (List.mem_toFinset.mp h) hc).trans (le_max_left _ _)
        have hG : ∀ B ∈ restrictFam ρ (F ∪ L.toFinset), ¬ H.mem B := by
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
        have hGw' : ∀ B ∈ restrictFam ρ (F ∪ L.toFinset), B.width ≤ max w q := by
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

open Classical in
/-- **Averaged rigidity, for any CNF and any indexed families**: for each witness `σ` of a line
`A` of width `≤ w` in the class `S`, the indices at which `A` is a member but `(A, σ)` is not
rigid form at most a `2^{-b}` fraction. -/
def AvgRigidAt (F : Finset (Pattern n)) {k N : ℕ} (fam : Fin N → ConsistencyFamily F k)
    (w b : ℕ) (S : Pattern n → LitSubst n → Prop) : Prop :=
  ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w →
    2 ^ b * (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F (fam i) A σ).card ≤ N

/-- **The size lower bound from averaged rigidity, for any CNF.** `size_lowerBound_of_avgRigid`
with the
system replaced by any `F` with clauses of width `≤ q`, and the expansion families by any
adapted families. -/
theorem size_lowerBound_of_averageRigid {F : Finset (Pattern n)} {q k w b N : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) {ρ : Fin N → Pattern n}
    {fam : Fin N → ConsistencyFamily F k}
    (hN : 0 < N) (had : ∀ i, AdaptedTo F (ρ i) (fam i))
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N)
    (hk2 : w + 2 * max w q + 1 < k)
    {S : Pattern n → LitSubst n → Prop} (hrig : AvgRigidAt F fam w b S)
    {L : List (Pattern n)} (hL : LineCheckedBy S F L)
    (href : RedundancyRefutes F L) : 2 ^ b ≤ 2 * L.length := by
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
  refine not_mem_of_rigidAt hq hFw (fam i) (had i).clash (had i).sat hk2
    (fun A σ hp hA hmem => ?_) hLW hLw _ href (fam i).empty_mem
  by_contra hno
  exact hiBad (mem_union_right _ (mem_biUnion.mpr ⟨(A, σ), mem_filter.mpr ⟨hp, hA⟩,
    mem_filter.mpr ⟨mem_univ _, hmem, hno⟩⟩))

/-! ### Witnesses with a small core -/

/-- **A core for a substitution, for any CNF**: at every corner `v`, the image `σ(v)` falls
under a clause of `F` all of whose variables `σ` reads (if at all) from `Y`. (For a parity system
this is `HasCore`, `Redundancy/Xor/Propagation/PRFewVariables.lean`.) -/
def HasCoreF (F : Finset (Pattern n)) (σ : LitSubst n) (Y : Finset (Fin n)) : Prop :=
  ∀ v : Vertex n, ∃ Q ∈ F, Q.Covers (σ.apply v) ∧ ∀ ib ∈ Q.fixed, srcVar (σ ib.1) ⊆ Y

/-- **`σ` has a core of at most `r` variables.** -/
def SmallCore (F : Finset (Pattern n)) (r : ℕ) (σ : LitSubst n) : Prop :=
  ∃ Y : Finset (Fin n), HasCoreF F σ Y ∧ Y.card ≤ r

/-- **Rigidity from a small core, in any consistency family.** Extend `A` over the core inside
the family to `β`; the image of the corner `vtx β` falls under a clause read only through the
core, and its pull-back lies in `β`. -/
theorem rigidAt_of_core {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k)
    {A : Pattern n} (hA : H.mem A) {σ : LitSubst n} {Y : Finset (Fin n)} (hY : HasCoreF F σ Y)
    (hk : A.width + Y.card ≤ k) : RigidAt F H A σ := by
  obtain ⟨β, hβ, hAβ, -, hYβ⟩ := H.extend_to Y hA hk
  obtain ⟨Q, hQ, hcov, hsrc⟩ := hY (vtx β)
  obtain ⟨hK, hpull⟩ := pull_subset β σ Q hcov fun ib hib => (hsrc ib hib).trans hYβ
  exact ⟨Q, mem_insert_of_mem hQ, hK, β, hβ, union_subset hAβ hpull⟩

theorem rigidAt_of_smallCore {F : Finset (Pattern n)} {k w : ℕ} (H : ConsistencyFamily F k)
    {A : Pattern n} (hA : H.mem A) (hAw : A.width ≤ w) (hwk : w ≤ k) {σ : LitSubst n}
    (hσ : SmallCore F (k - w) σ) : RigidAt F H A σ := by
  obtain ⟨Y, hY, hYc⟩ := hσ
  exact rigidAt_of_core H hA hY (by omega)

/-! ### Inert modulo an oracle -/

/-- **Inert at the member `β` modulo the oracle `Obstr`**: every clause of `F`, and `A` itself, is
killed by `σ`, or pulls back inconsistently with `β`, or its pull-back is obstructed at `β`.
(For parity systems with the 𝔽₂ oracle this is the shape of `InertModV`.) -/
def InertModOracle (F : Finset (Pattern n)) (Obstr : Pattern n → Finset (Fin n × Bool) → Prop)
    (A β : Pattern n) (σ : LitSubst n) : Prop :=
  ∀ Q ∈ insert A F, σ.Kills Q.fixed ∨ Contra (β.fixed ∪ σ.pull Q.fixed) ∨ Obstr β (σ.pull Q.fixed)

/-- **Inert at a restriction**: `σ` is inert modulo the oracle at every closed member above `A`. -/
def InertAt (F : Finset (Pattern n)) {k : ℕ} (H : ConsistencyFamily F k)
    (Closed : Pattern n → Prop) (Obstr : Pattern n → Finset (Fin n × Bool) → Prop)
    (A : Pattern n) (σ : LitSubst n) : Prop :=
  ∀ β, Closed β → H.mem β → A.fixed ⊆ β.fixed → InertModOracle F Obstr A β σ

/-- **The local step: a non-inert witness is rigid.** If the oracle is sound at closed members
for settings of at most `m` literals, and the clauses of `F` and `A` have width `≤ m`, then a
witness that is not `InertAt` is rigid. -/
theorem rigidAt_of_not_inertAt {F : Finset (Pattern n)} {k m : ℕ} {H : ConsistencyFamily F k}
    {Closed : Pattern n → Prop} {Obstr : Pattern n → Finset (Fin n × Bool) → Prop}
    (hext : ∀ β (x : Finset (Fin n × Bool)), Closed β → H.mem β → x.card ≤ m →
      ¬ Contra (β.fixed ∪ x) → ¬ Obstr β x → ∃ β', H.mem β' ∧ β.fixed ∪ x ⊆ β'.fixed)
    (hFw : ∀ Q ∈ F, Q.width ≤ m) {A : Pattern n} (hAw : A.width ≤ m) {σ : LitSubst n}
    (h : ¬ InertAt F H Closed Obstr A σ) : RigidAt F H A σ := by
  unfold InertAt InertModOracle at h
  push Not at h
  obtain ⟨β, hcl, hβ, hAβ, Q, hQ, hK, hC, hO⟩ := h
  have hQw : Q.width ≤ m := by
    rcases mem_insert.mp hQ with rfl | hQ
    · exact hAw
    · exact hFw Q hQ
  obtain ⟨β', hβ', hsub⟩ := hext β _ hcl hβ ((card_pull_le σ Q.fixed).trans hQw) hC hO
  exact ⟨Q, hQ, hK, β', hβ', union_subset (hAβ.trans (subset_union_left.trans hsub))
    (subset_union_right.trans hsub)⟩

/-! ### The interface and the meta-theorem -/

open Classical in
/-- **A CNF that is hard for SR⁻.** `F` is the CNF (clauses as forbidden faces), `q` bounds the
clause width, `k` is the width of the consistency families, `w` the line width below which
rigidity is needed, and `b` the exponent of the size lower bound. See the module docstring for the
meaning of each field and for which fields are open on a new family. -/
structure HardFamily (F : Finset (Pattern n)) (q k w b : ℕ) where
  /-- Clauses have width at most `q`, and `q ≥ 1`. -/
  width_le : ∀ Q ∈ F, Q.width ≤ q
  q_pos : 1 ≤ q
  /-- Room for one SR step: `w + 2 max(w, q) + 1 < k`. -/
  room : w + 2 * max w q + 1 < k
  /-- The number of restrictions. -/
  N : ℕ
  pos : 0 < N
  /-- The restrictions. -/
  ρ : Fin N → Pattern n
  /-- The (expansion-based) consistency family at each restriction. -/
  fam : Fin N → ConsistencyFamily F k
  /-- Each family is adapted to its restriction. -/
  adapted : ∀ i, AdaptedTo F (ρ i) (fam i)
  /-- **Spread restrictions**: a face wider than `w` is compatible with at most a `2^{-b}`
  fraction of them. -/
  spread : ∀ A : Pattern n, w < A.width →
    2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N
  /-- The closed members at each restriction (where the extension lemma applies). -/
  Closed : Fin N → Pattern n → Prop
  /-- **The extension oracle**: `Obstr i β x` says the setting `x` may fail to extend `β`. -/
  Obstr : Fin N → Pattern n → Finset (Fin n × Bool) → Prop
  /-- **Local consistency extension**: next to a closed member, a consistent, unobstructed
  setting of at most `max(w, q)` literals extends inside the family. -/
  extend : ∀ i β (x : Finset (Fin n × Bool)), Closed i β → (fam i).mem β → x.card ≤ max w q →
    ¬ Contra (β.fixed ∪ x) → ¬ Obstr i β x → ∃ β', (fam i).mem β' ∧ β.fixed ∪ x ⊆ β'.fixed
  /-- **No inert maps**: a witness without a small core is inert modulo the oracle at no more
  than a `2^{-b}` fraction of the restrictions at which the line is a member. -/
  rigid : ∀ (A : Pattern n) (σ : LitSubst n), A.width ≤ w → ¬ SmallCore F (k - w) σ →
    2 ^ b * (univ.filter fun i =>
      (fam i).mem A ∧ InertAt F (fam i) (Closed i) (Obstr i) A σ).card ≤ N

namespace HardFamily

variable {F : Finset (Pattern n)} {q k w b : ℕ}

/-- **The generic chain up to averaged rigidity.** Small cores are rigid; otherwise a non-rigid
index is an `InertAt` index, by the extension oracle. -/
theorem avgRigidAt (h : HardFamily F q k w b) (S : Pattern n → LitSubst n → Prop) :
    AvgRigidAt F h.fam w b S := by
  classical
  intro A σ _ hAw
  have hwk : w ≤ k := by have := h.room; omega
  by_cases hc : SmallCore F (k - w) σ
  · rw [filter_false_of_mem fun i _ hi => hi.2 (rigidAt_of_smallCore (h.fam i) hi.1 hAw hwk hc)]
    simp
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => ?_)) (h.rigid A σ hAw hc)
    obtain ⟨-, hmem, hnr⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _, hmem, ?_⟩
    by_contra hI
    exact hnr (rigidAt_of_not_inertAt (h.extend i)
      (fun Q hQ => (h.width_le Q hQ).trans (le_max_right _ _)) (hAw.trans (le_max_left _ _)) hI)

end HardFamily

/-! ### Inert maps: the rigidity field is necessary -/

end Counting

end Redundancy
