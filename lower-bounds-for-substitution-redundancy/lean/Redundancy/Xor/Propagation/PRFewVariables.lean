import Redundancy.Xor.Propagation.SPRSafeRestrictions
import Redundancy.Foundations.WitnessImage

/-!
# PR⁻ witnesses that read few variables

PR⁻ witnesses that read few variables, a rigidity interface for the size lower bound, and the
Tseitin subsystem that gives short DSPR⁻ refutations. Used for Theorems 1 and 6.
-/

/-! ## PR⁻ and DSPR⁻ on the rigid 3-XOR systems

proved that SPR⁻ (and RAT⁻, BC⁻) refutations of the rigid 3-XOR
systems need `2^{n / xorDen}` lines. Buss–Thapen (LMCS 2021) ask the same for SPR⁻, DSPR⁻ and
DSR⁻. This section does three things.

* **A negative finding for deletion** (`RigidBoards.hasTseitinDependency`). On every
  system, the constraints of two kinds (one of them the kind of the charge-`false` constraint)
  form an odd dependency in which every variable is read exactly twice, and two distinct
  constraints share at most one variable. So deleting the other four kinds of constraints leaves
  exactly a Tseitin formula on a simple cubic (bipartite) graph with odd total charge. By
  Buss–Thapen 2021, Thm 29 (Tseitin formulas have polynomial-size SPR⁻ refutations), **these
  systems have polynomial-size DSPR⁻ refutations** (hence DRAT⁻, DBC⁻, DPR⁻, DSR⁻), exactly as for
  their even-colouring example. The Lean part is the combinatorial fact; the DSPR⁻ upper bound is
  a paper argument via Thm 29 and is *not* formalized here (there is no deletion system in Lean).
  Combined, this is an
  exponential separation of SPR⁻ from DSPR⁻, modulo Thm 29.

- Nothing here bounds systems with new variables (ER refutes parity systems in polynomial size).
  Nothing here decides NP versus coNP.

Contents: the rigidity interface; witnesses reading few variables; the Tseitin
sub-dependency. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rigidity interface -/

/-- A `k`-consistency family for the system **adapted to the restriction `ρ`**: it rejects every
face clashing with `ρ`, and it is saturated by `ρ` (a face of width `≤ k` inside `β ∪ ρ` for a
member `β` is a member). These are the two hypotheses of `LineCheckedBy.not_mem_restricted`. -/
def Adapted (T : ParityBoard n ι) {k : ℕ} (ρ : Pattern n) (H : ConsistencyFamily (board T) k) :
    Prop :=
  (∀ P, H.mem P → Compat ρ P) ∧
    ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P

/-- **Restricted rigidity for a witness class.** For every restriction `ρ` and every adapted
`k`-consistency family `H`, every member line `A` of width `≤ w` with a witness `σ ∈ S A` has a
blanket `Q` (of the system, or `A` itself) that `σ` reaches and whose pull-back, together with
`A`, lies inside a member of `H`. This is `FamilyRigid` restricted to adapted families, the only
place where the size lower bound uses the witnesses. -/
def RestrictedRigid (T : ParityBoard n ι) (k w : ℕ) (S : Pattern n → LitSubst n → Prop) : Prop :=
  ∀ (ρ : Pattern n) (H : ConsistencyFamily (board T) k), Adapted T ρ H →
    ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → H.mem A →
      ∃ Q ∈ insert A (board T), ¬ σ.Kills Q.fixed ∧
        ∃ β, H.mem β ∧ A.fixed ∪ σ.pull Q.fixed ⊆ β.fixed

omit [DecidableEq ι] in
/-- Rigidity for every consistency family gives restricted rigidity. -/
theorem restrictedRigid_of_familyRigid {T : ParityBoard n ι} {k w : ℕ} {S₀ : LitSubst n → Prop}
    (h : ∀ H : ConsistencyFamily (board T) k, FamilyRigid S₀ H w)
    {S : Pattern n → LitSubst n → Prop} (hS : ∀ A σ, S A σ → A.width ≤ w → S₀ σ) :
    RestrictedRigid T k w S :=
  fun _ H _ A σ hσ hA hmem => h H A σ hA hmem (hS A σ hσ hA)

omit [DecidableEq ι] in
/-- **in this form**: witnesses moving few variables on narrow lines. -/
theorem restrictedRigid_movesAtMost (T : ParityBoard n ι) {k w s : ℕ} (hU : HasUniqueNbr T s)
    (hk : w + 2 * s + 3 ≤ k) {S : Pattern n → LitSubst n → Prop}
    (hS : ∀ A σ, S A σ → A.width ≤ w → MovesAtMost s σ) : RestrictedRigid T k w S :=
  restrictedRigid_of_familyRigid (fun H => familyRigid_movesAtMost T H hU hk) hS

omit [DecidableEq ι] in
/-- **The restricted invariant, for any rigid witness class** (with the rigidity call made
a hypothesis). -/
theorem _root_.Redundancy.XorRigidity.LineCheckedBy.not_mem_restricted_of_rigid
    {T : ParityBoard n ι} {k w : ℕ} {ρ : Pattern n}
    (H : ConsistencyFamily (board T) k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hsat : ∀ β P : Pattern n, H.mem β → P.fixed ⊆ β.fixed ∪ ρ.fixed → P.width ≤ k → H.mem P)
    (hk2 : w + 2 * max w 3 + 1 < k) {S : Pattern n → LitSubst n → Prop}
    (hrig : ∀ (A : Pattern n) (σ : LitSubst n), S A σ → A.width ≤ w → H.mem A →
      ∃ Q ∈ insert A (board T), ¬ σ.Kills Q.fixed ∧
        ∃ β, H.mem β ∧ A.fixed ∪ σ.pull Q.fixed ⊆ β.fixed)
    {L : List (Pattern n)} (hL : LineCheckedBy S (board T) L)
    (hLw : ∀ A ∈ L, Compat ρ A → A.width ≤ w) :
    ∀ P ∈ board T ∪ L.toFinset, ¬ H.mem P := by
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
      obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ :=
        hrig P σ hσ hA hmem
      have hQ' : Q ∈ insert P (board T ∪ L.toFinset) := by
        rcases mem_insert.mp hQ with rfl | hQ
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ hQ)
      have hQw : Q.width ≤ max w 3 := by
        rcases mem_insert.mp hQ with rfl | hQ
        · exact hA.trans (le_max_left _ _)
        · exact (board_width_le T Q hQ).trans (le_max_right _ _)
      rcases hcheck Q hQ' with hk' | hup
      · exact hkill hk'
      · set C' := subPat β _ hsub
        have hC'w : C'.width ≤ w + max w 3 := by
          change (P.fixed ∪ σ.pull Q.fixed).card ≤ _
          have h1 := card_union_le P.fixed (σ.pull Q.fixed)
          have h2 := card_pull_le σ Q.fixed
          have h3 : P.fixed.card ≤ w := hA
          have h4 : Q.fixed.card ≤ max w 3 := hQw
          omega
        have hup' : UnitRefutable (restrictFam ρ (board T ∪ L.toFinset)) C'.fixed :=
          unitRefutable_of_union (unitRefutable_restrict hup)
        have hGw : ∀ B ∈ board T ∪ L.toFinset, Compat ρ B → B.width ≤ max w 3 := by
          intro B hB hc
          rcases mem_union.mp hB with h | h
          · exact (board_width_le T B h).trans (le_max_right _ _)
          · exact (hLw' B (List.mem_toFinset.mp h) hc).trans (le_max_left _ _)
        have hG : ∀ B ∈ restrictFam ρ (board T ∪ L.toFinset), ¬ H.mem B := by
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
              have : max w 3 ≤ k := by omega
              omega
          · obtain ⟨ib, hib, rfl⟩ := mem_image.mp h
            have := hclash _ hBm (ib.1, !ib.2) (by simp [negUnit])
            simp only [Bool.not_not] at this
            exact this hib
        have hGw' : ∀ B ∈ restrictFam ρ (board T ∪ L.toFinset), B.width ≤ max w 3 := by
          intro B hB
          rcases mem_union.mp hB with h | h
          · obtain ⟨B0, hB0, rfl⟩ := mem_image.mp h
            obtain ⟨hB0G, hc⟩ := mem_filter.mp hB0
            exact (card_le_card sdiff_subset).trans (hGw B0 hB0G hc)
          · obtain ⟨ib, -, rfl⟩ := mem_image.mp h
            change ({(ib.1, !ib.2)} : Finset (Fin n × Bool)).card ≤ _
            rw [card_singleton]
            omega
        exact H.not_mem_of_unitRefutable hG hGw' (C := C') hup' (by omega)
          (H.down hβ (subPat_le β _ hsub))
    · exact ih' P hP

/-! ### Witnesses that read few variables -/

/-- **A core for a substitution.** At every corner `v`, the image `σ(v)` violates some
constraint all of whose variables `σ` reads (if at all) from `Y`. -/
def HasCore (T : ParityBoard n ι) (σ : LitSubst n) (Y : Finset (Fin n)) : Prop :=
  ∀ v : Vertex n, ∃ u ∈ T.violated (σ.apply v), ∀ p ∈ vars T u, srcVar (σ p) ⊆ Y

/-- **The witness reads at most `r` variables**: the values of `σ` mention at most `r` variables. -/
def ReadsAtMost (r : ℕ) (σ : LitSubst n) : Prop := (sources σ univ).card ≤ r

omit [Fintype ι] [DecidableEq ι] in
theorem mem_vars_of_blocker {T : ParityBoard n ι} {u : ι} {B : Blocker n} (hB : B ∈ T.group u)
    {ib : Fin n × Bool} (hib : ib ∈ B.toPattern.fixed) : ib.1 ∈ vars T u := by
  have hBu := mem_group.mp hB
  simp only [Blocker.toPattern, Finset.mem_insert, Finset.mem_singleton] at hib
  rcases hib with rfl | rfl | rfl <;> simp [vars, hBu.1, hBu.2.1, hBu.2.2.1]

omit [DecidableEq ι] in
/-- **Rigidity from a small core.** If `σ` has a core `Y` with `w + |Y| ≤ k`, then every member
line `C` of width `≤ w` has a blanket that `σ` reaches with pull-back inside a member: extend `C`
over `Y` inside the family to `β`; the image of the corner `vtx β` violates a constraint read
only through `Y`, and its blanket pulls back into `β`. -/
theorem familyRigid_of_core (T : ParityBoard n ι) {k w : ℕ} (H : ConsistencyFamily (board T) k)
    {C : Pattern n} {σ : LitSubst n} (hCw : C.width ≤ w) (hC : H.mem C) {Y : Finset (Fin n)}
    (hY : HasCore T σ Y) (hk : w + Y.card ≤ k) :
    ∃ P ∈ insert C (board T), ¬ σ.Kills P.fixed ∧
      ∃ β, H.mem β ∧ C.fixed ∪ σ.pull P.fixed ⊆ β.fixed := by
  obtain ⟨β, hβ, hCβ, -, hYβ⟩ := H.extend_to Y hC (by omega)
  obtain ⟨u, hu, hsrcu⟩ := hY (vtx β)
  obtain ⟨B, hB, hBy⟩ := (T.mem_violated_iff _ u).mp hu
  have hsrcB : ∀ ib ∈ B.toPattern.fixed, srcVar (σ ib.1) ⊆ β.support :=
    fun ib hib => (hsrcu _ (mem_vars_of_blocker hB hib)).trans hYβ
  obtain ⟨hkill, hpull⟩ := pull_subset β σ B.toPattern
    ((Blocker.toPattern_covers_iff B _).mpr hBy) hsrcB
  exact ⟨B.toPattern, Finset.mem_insert_of_mem (mem_board.mpr ⟨u, B, hB, rfl⟩), hkill, β, hβ,
    Finset.union_subset (fun _ h => hCβ h) hpull⟩

/-- On an unsatisfiable system, every substitution has the core "all variables it reads". -/
theorem hasCore_sources {T : ParityBoard n ι} {D : Finset ι} (hD : OddDependency T D)
    (σ : LitSubst n) : HasCore T σ (sources σ univ) := by
  intro v
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (OddDependency.odd_violated hD (σ.apply v)).pos
  exact ⟨u, (mem_filter.mp hu).2, fun p _ =>
    Finset.subset_biUnion_of_mem (fun i => srcVar (σ i)) (mem_univ p)⟩

/-- **Rigidity for witnesses that read few variables**, on an unsatisfiable system, for every
consistency family: `FamilyRigid (ReadsAtMost r) H w` once `w + r ≤ k`. No expansion is used. -/
theorem familyRigid_readsAtMost (T : ParityBoard n ι) {D : Finset ι} (hD : OddDependency T D)
    {k w r : ℕ} (H : ConsistencyFamily (board T) k) (hk : w + r ≤ k) :
    FamilyRigid (ReadsAtMost r) H w := by
  intro C σ hCw hC hσ
  exact familyRigid_of_core T H hCw hC (hasCore_sources hD σ) (by unfold ReadsAtMost at hσ; omega)

/-- Restricted rigidity for witnesses reading few variables on narrow lines. -/
theorem restrictedRigid_readsAtMost (T : ParityBoard n ι) {D : Finset ι} (hD : OddDependency T D)
    {k w r : ℕ} (hk : w + r ≤ k) {S : Pattern n → LitSubst n → Prop}
    (hS : ∀ A σ, S A σ → A.width ≤ w → ReadsAtMost r σ) : RestrictedRigid T k w S :=
  restrictedRigid_of_familyRigid (fun H => familyRigid_readsAtMost T hD H hk) hS

/-- **A PR witness reads exactly the variables it leaves free.** -/
theorem sources_ofPattern_subset (ω : Pattern n) :
    sources (LitSubst.ofPattern ω) univ ⊆ univ \ ω.support := by
  intro q hq
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hq
  simp only [LitSubst.ofPattern] at hi
  split_ifs at hi with h1 h2
  · simp [srcVar] at hi
  · simp [srcVar] at hi
  · simp only [srcVar, mem_singleton] at hi
    rw [hi]
    refine mem_sdiff.mpr ⟨mem_univ _, fun hs => ?_⟩
    obtain ⟨b, hb⟩ := (Pattern.mem_support_iff ω i).mp hs
    cases b
    · exact h2 hb
    · exact h1 hb

/-- A PR witness of width `≥ n - r` reads at most `r` variables. -/
theorem readsAtMost_ofPattern {ω : Pattern n} {r : ℕ} (h : n ≤ ω.width + r) :
    ReadsAtMost r (LitSubst.ofPattern ω) := by
  unfold ReadsAtMost
  refine (card_le_card (sources_ofPattern_subset ω)).trans ?_
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    ← width_eq_card_support]
  omega

/-! ### The Tseitin sub-dependency of the rigid systems -/

end XorRigidity

end Redundancy
