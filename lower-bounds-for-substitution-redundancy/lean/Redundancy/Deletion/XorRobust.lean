import Redundancy.Deletion.XorNarrowSystems
import Redundancy.Xor.StarFreeRestriction
import Redundancy.Xor.PRMiddleWidth
import Redundancy.Xor.Generators

/-!
# Rigidity relative to the equations avoiding a set of variables

Partial-assignment witnesses are rigid with an obstruction among the clauses of the equations
that avoid a set `Y` of variables, provided these equations have an odd dependency. Used for
the mixed witnesses of Theorem 5.
-/

namespace Redundancy

namespace XorRobust

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release XorRelease
    XorNarrow Cnf.Critical

variable {n : ℕ}

/-- The pattern of the constants of a substitution. -/
def patOf (σ : LitSubst n) : Pattern n :=
  ⟨univ.filter fun ib => σ ib.1 = .inl ib.2, by
    rintro i ⟨h1, h2⟩
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    simp only at e1 e2
    rw [e1] at e2
    exact Bool.noConfusion (Sum.inl.inj e2)⟩

theorem ofPattern_patOf {r : ℕ} {σ : LitSubst n} (h : AsgW r σ) :
    LitSubst.ofPattern (patOf σ) = σ := by
  funext i
  simp only [LitSubst.ofPattern, patOf, mem_filter, mem_univ, true_and]
  rcases h.1 i with ⟨c, hc⟩ | hc
  · cases c <;> simp [hc]
  · simp [hc]

theorem card_moved_le_width {r : ℕ} {σ : LitSubst n} (h : AsgW r σ) :
    (moved σ).card ≤ (patOf σ).width := by
  classical
  have hsub : moved σ ⊆ (patOf σ).fixed.image Prod.fst := by
    intro i hi
    have hne : σ i ≠ .inr (i, false) := (mem_filter.mp hi).2
    rcases h.1 i with ⟨c, hc⟩ | hc
    · exact mem_image.mpr ⟨(i, c), mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩
    · exact absurd hc hne
  exact (card_le_card hsub).trans card_image_le

theorem asgW_ofPattern (ω : Pattern n) : AsgW n (LitSubst.ofPattern ω) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold LitSubst.ofPattern
    split_ifs
    · exact Or.inl ⟨true, rfl⟩
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inr rfl
  · simpa using card_le_univ (moved (LitSubst.ofPattern ω))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The equations avoiding `Z`**, as a parity system indexed by them. -/
def avoidBoard (T : ParityBoard n ι) (Z : Finset (Fin n)) :
    ParityBoard n {u : ι // Disjoint (vars T u) Z} where
  i u := T.i u.1
  j u := T.j u.1
  k u := T.k u.1
  hij u := T.hij u.1
  hik u := T.hik u.1
  hjk u := T.hjk u.1
  charge u := T.charge u.1

/-- **Unsatisfiable equations avoiding `Z` give an odd dependency avoiding `Z`.** If every
assignment violates an equation that avoids `Z`, some set of equations, each avoiding `Z`, reads
every variable evenly and has an odd number of false charges. -/
theorem oddDependency_avoid (T : ParityBoard n ι) (Z : Finset (Fin n))
    (h : ∀ v : Vertex n, ∃ u, Disjoint (vars T u) Z ∧ u ∈ T.violated v) :
    ∃ D, OddDependency T D ∧ ∀ u ∈ D, Disjoint (vars T u) Z := by
  have hh : patternHoles (board (avoidBoard T Z)) = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨u, hu, hv'⟩ := h v
    refine (mem_patternHoles_board.mp hv) ⟨u, hu⟩ ?_
    simpa [ParityBoard.violated, avoidBoard] using hv'
  obtain ⟨D', hD'⟩ := (RandomXor.exists_oddDependency_iff_unsat _).mpr hh
  refine ⟨D'.map (Function.Embedding.subtype _), ⟨fun p => ?_, ?_⟩, fun u hu => ?_⟩
  · have := hD'.1 p
    rw [filter_map, card_map]
    convert this using 2
    ext w; rw [mem_filter, mem_filter]; exact Iff.rfl
  · have := hD'.2
    rw [filter_map, card_map]
    convert this using 2
    ext w; rw [mem_filter, mem_filter]; simp [avoidBoard]
  · obtain ⟨u', -, rfl⟩ := mem_map.mp hu
    exact u'.2

/-- **Witnesses that read few variables, obstruction in an odd dependency.** For every
consistency family (of any clause set) and every substitution `σ`: extend the line `C` over the
variables `σ` reads; the image of the corner violates an equation `u` of the odd dependency `D`,
and a clause of `u` pulls back into the extension. -/
theorem rigid_reads_avoid {F' : Finset (Pattern n)} (T : ParityBoard n ι) {k : ℕ}
    (H : ConsistencyFamily F' k) {D : Finset ι} (hD : OddDependency T D) {C : Pattern n}
    {σ : LitSubst n} (hC : H.mem C) (hk : C.width + (sources σ univ).card ≤ k) :
    ∃ u ∈ D, ∃ B ∈ T.group u, ¬ σ.Kills B.toPattern.fixed ∧
      ∃ β, H.mem β ∧ C.fixed ∪ σ.pull B.toPattern.fixed ⊆ β.fixed := by
  classical
  obtain ⟨β, hβ, hCβ, -, hYβ⟩ := H.extend_to (sources σ univ) hC hk
  obtain ⟨u, hu⟩ := card_pos.mp (hD.odd_violated (σ.apply (vtx β))).pos
  obtain ⟨huD, huv⟩ := mem_filter.mp hu
  obtain ⟨B, hB, hBy⟩ := (T.mem_violated_iff _ u).mp huv
  have hsrcB : ∀ ib ∈ B.toPattern.fixed, srcVar (σ ib.1) ⊆ β.support := fun ib _ =>
    (subset_biUnion_of_mem (fun i => srcVar (σ i)) (mem_univ ib.1)).trans hYβ
  obtain ⟨hkill, hpull⟩ := pull_subset β σ B.toPattern
    ((Blocker.toPattern_covers_iff B _).mpr hBy) hsrcB
  exact ⟨u, huD, B, hB, hkill, β, hβ, union_subset (fun _ h => hCβ h) hpull⟩

/-- `relRigidConclusion_of_far_straddler` with the obstruction named: a clause of the
straddler `u₀` itself. -/
theorem farStraddler_named {T : ParityBoard n ι} {ρ A : Pattern n} {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A) {G : Finset ι}
    (hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + 2) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card)
    (hGk : G.card + c * (A.width + 2) ≤ c * k)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 4 * c → 3 ≤ (bdry T K).card)
    (hkx : A.width + 2 ≤ k) {ω : Pattern n} {u₀ : ι}
    (h1 : (vars T u₀ ∩ ω.support).Nonempty) (h2 : ¬ vars T u₀ ⊆ ω.support)
    (hfar : Disjoint (vars T u₀) (ball T (4 * c) (ρ.support ∪ A.support ∪ G.biUnion (vars T)))) :
    ∃ B ∈ T.group u₀, ¬ (LitSubst.ofPattern ω).Kills B.toPattern.fixed ∧
      ∃ β, RelMem T ρ c k β ∧ A.fixed ∪ (LitSubst.ofPattern ω).pull B.toPattern.fixed ⊆ β.fixed :=
          by
  classical
  obtain ⟨y, hyu, hyω⟩ := not_subset.mp h2
  set v₀₀ := vtx ω
  set v₀ : Vertex n := if u₀ ∈ T.violated v₀₀ then v₀₀ else flipVertex v₀₀ y with hv₀
  have hviol : u₀ ∈ T.violated v₀ := by
    rw [hv₀]
    split_ifs with h
    · exact h
    · rw [violated_flip_of_mem hyu]
      exact h
  have hv₀ω : ∀ i ∈ ω.support, v₀ i = vtx ω i := by
    intro i hi
    rw [hv₀]
    split_ifs
    · rfl
    · exact flipVertex_ne _ (fun h => hyω (h ▸ hi))
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u₀).mp hviol
  set Q := B.toPattern with hQdef
  have hQc : Q.Covers v₀ := (Blocker.toPattern_covers_iff B v₀).mpr hBc
  have hK : ¬ (LitSubst.ofPattern ω).Kills Q.fixed := by
    rw [ofPattern_kills_iff]
    rintro ⟨ib, hib, hω⟩
    have hi : ib.1 ∈ ω.support := (Pattern.mem_support_iff _ _).mpr ⟨_, hω⟩
    have e1 := hQc ib hib
    have e2 := covers_vtx ω _ hω
    rw [hv₀ω _ hi] at e1
    simp only at e1 e2
    rw [e1] at e2
    cases h : ib.2 <;> simp [h] at e2
  set x := Q.fixed.filter fun ib => ib.1 ∉ ω.support with hx
  have hxu : litVars x ⊆ vars T u₀ := by
    intro i hi
    obtain ⟨ib, hib, rfl⟩ := mem_image.mp hi
    exact mem_vars_of_blocker hB (mem_filter.mp hib).1
  have hx2 : (litVars x).card ≤ 2 := by
    have hsub : litVars x ⊆ vars T u₀ \ ω.support := by
      intro i hi
      obtain ⟨ib, hib, rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨hxu (mem_image.mpr ⟨ib, hib, rfl⟩), (mem_filter.mp hib).2⟩
    have hc := card_sdiff_add_card_inter (vars T u₀) ω.support
    rw [card_vars] at hc
    have := h1.card_pos
    have := card_le_card hsub
    omega
  obtain ⟨β, hβ, hsub⟩ := relMem_extend_far hR hk hA hGmax hGk hLB hfar hxu hx2
    (fun ib hib => hQc ib (mem_filter.mp hib).1) hkx
  refine ⟨B, hB, hK, β, hβ, ?_⟩
  rw [pull_ofPattern]
  exact hsub

/-- **The PR middle range with the obstruction avoiding `Z`.** `relRigidConclusion_prMid`, with
the cut condition applied to the far set enlarged by `Z`: as soon as
`1200 · 19^{4c} (|supp ρ| + (6c+1)|A|) + 1200 |Z| < min(|ω|, n − |ω|)`, some equation `u₀`
avoiding `Z` straddles `supp ω` and a clause of `u₀` gives the rigidity conclusion. -/
theorem prMid_avoid {T : ParityBoard n ι} {ρ A : Pattern n} {R c k t : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 4 * c → 3 ≤ (bdry T K).card)
    (hcut : ∀ W X : Finset (Fin n), t ≤ W.card → t ≤ n - W.card →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
          Disjoint (vars T u) X).card + 1200 * X.card)
    (hkx : 3 * A.width + 2 ≤ k) (hRw : 2 * c * A.width + c * (A.width + 2) ≤ R)
    {ω : Pattern n} (ht1 : t ≤ ω.width) (ht2 : t ≤ n - ω.width) (Z : Finset (Fin n))
    (hsmall : 1200 * (19 ^ (4 * c) * (ρ.support.card + (6 * c + 1) * A.width)) + 1200 * Z.card <
      min ω.width (n - ω.width)) :
    ∃ u₀, Disjoint (vars T u₀) Z ∧ ∃ B ∈ T.group u₀,
      ¬ (LitSubst.ofPattern ω).Kills B.toPattern.fixed ∧
      ∃ β, RelMem T ρ c k β ∧ A.fixed ∪ (LitSubst.ofPattern ω).pull B.toPattern.fixed ⊆ β.fixed :=
          by
  classical
  obtain ⟨G, hG, hmax⟩ := exists_closure T ρ (ρ.support ∪ A.support) c R
  have hGc : G.card ≤ 2 * c * A.support.card := hG.card_le hR le_rfl
  have hAs := A.support_card_le_width
  have hGw : G.card ≤ 2 * c * A.width := hGc.trans (Nat.mul_le_mul_left _ hAs)
  have hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + 2) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card :=
    fun K hKs hKG hKne hKc => closure_max_lt hG hmax hKs hKG hKne (by omega)
  have hGk : G.card + c * (A.width + 2) ≤ c * k := by
    have : c * (3 * A.width + 2) ≤ c * k := Nat.mul_le_mul_left _ hkx
    nlinarith
  set Fix := ρ.support ∪ A.support ∪ G.biUnion (vars T) with hFix
  have hFixc : Fix.card ≤ ρ.support.card + (6 * c + 1) * A.width := by
    have h1 := card_union_le (ρ.support ∪ A.support) (G.biUnion (vars T))
    have h2 := card_union_le ρ.support A.support
    have h3 : (G.biUnion (vars T)).card ≤ 3 * G.card := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun u _ => card_vars T u, sum_const, smul_eq_mul, mul_comm]
    nlinarith
  set X := ball T (4 * c) Fix
  have hXc : X.card ≤ 19 ^ (4 * c) * (ρ.support.card + (6 * c + 1) * A.width) :=
    (card_ball_le hdeg Fix _).trans (Nat.mul_le_mul_left _ hFixc)
  have hW : ω.support.card = ω.width := (width_eq_card_support ω).symm
  have hcw := hcut ω.support (X ∪ Z) (hW ▸ ht1) (hW ▸ ht2)
  rw [hW] at hcw
  have hXZ := card_union_le X Z
  have hpos : (univ.filter fun u => ((vars T u ∩ ω.support).Nonempty ∧
      ¬ vars T u ⊆ ω.support) ∧ Disjoint (vars T u) (X ∪ Z)).Nonempty := by
    rw [← card_pos]
    by_contra h0
    push Not at h0
    rw [Nat.le_zero.mp h0] at hcw
    have := Nat.mul_le_mul_left 1200 hXc
    omega
  obtain ⟨u₀, hu₀⟩ := hpos
  obtain ⟨⟨h1, h2⟩, hfar⟩ := (mem_filter.mp hu₀).2
  obtain ⟨B, hB, hK, β, hβ, hsub⟩ := farStraddler_named hR hk hA hGmax hGk hLB (by omega) h1 h2
    (disjoint_of_subset_right subset_union_left hfar)
  exact ⟨u₀, disjoint_of_subset_right subset_union_right hfar, B, hB, hK, β, hβ, hsub⟩

/-- **Rigidity of every partial-assignment witness relative to `F ∖ star(Y)`.** On a system with
degree `≤ 6`, three boundary switches on clusters of `< 28` equations, and the cut condition at
scale `t`; at a relative expander `ρ` with `1200 · 19^{28} (|supp ρ| + 43 w) ≤ t`; for a
`2t`-kernel-closed `Y` with `1200 |Y| ≤ t` and an odd dependency `D` all of whose equations
avoid `Y`: every partial assignment `σ` fixing `Y`, witness of a line `A` of width `≤ w` in the
expansion family, is rigid at that family with an obstruction in `system T ∖ star(Y)`. -/
theorem rigidAt_widePR {m : ℕ} {T : ParityBoard n (Fin m)} (Y : Finset (Fin n)) {t w : ℕ}
    {ρ : Pattern n}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ K : Finset (Fin m), K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card)
    (hcut : ∀ W X : Finset (Fin n), t ≤ W.card → t ≤ n - W.card →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
          Disjoint (vars T u) X).card + 1200 * X.card)
    (hR : RelExpander T ρ (2 * (7 * (3 * t + 8))) 7) (hck : 1 ≤ 7 * (3 * t + 8))
    (hρ : 1200 * (19 ^ 28 * (ρ.support.card + 43 * w)) ≤ t) (hYc : 1200 * Y.card ≤ t)
    (hY : XorKernel.KernelClosed (vars T) Y (2 * t))
    {D : Finset (Fin m)} (hD : OddDependency T D) (hDY : ∀ u ∈ D, Disjoint (vars T u) Y)
    (hwt : w ≤ t) {A : Pattern n} (hA : A.width ≤ w)
    {σ : LitSubst n} (hσ : AsgW n σ) (hfix : ∀ q ∈ Y, FixP q σ)
    (hmem : RelMem T ρ 7 (3 * t + 8) A) :
    RigidAt (board T \ StarFree.starOf T Y)
      (weaken (relFamily T ρ hR le_rfl hck) sdiff_subset) A σ := by
  classical
  have hmemH : (weaken (relFamily T ρ hR le_rfl hck)
      (sdiff_subset (t := StarFree.starOf T Y))).mem A := hmem
  by_cases h1 : (moved σ).card ≤ 2 * t
  · exact rigidAt_asg_release _ hmemH (by omega) ⟨hσ.1, h1⟩ hY hfix
      (StarFree.keep_of_disjoint T Y)
  have hσω : LitSubst.ofPattern (patOf σ) = σ := ofPattern_patOf hσ
  have hmw := card_moved_le_width hσ
  by_cases h2 : n ≤ (patOf σ).width + 2 * t
  · have hrd : ReadsAtMost (2 * t) σ := hσω ▸ readsAtMost_ofPattern h2
    unfold ReadsAtMost at hrd
    obtain ⟨u, huD, B, hB, hk, β, hβ, hsub⟩ := rigid_reads_avoid (σ := σ) T _ hD hmemH (by omega)
    exact ⟨B.toPattern, mem_insert_of_mem (StarFree.keep_of_disjoint T Y u (hDY u huD) B hB),
      hk, β, hβ, hsub⟩
  · have e28 : (19 : ℕ) ^ (4 * 7) = 19 ^ 28 := by norm_num
    have e1 : 19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width) ≤
        19 ^ 28 * (ρ.support.card + 43 * w) := by
      rw [e28]; exact Nat.mul_le_mul_left _ (by omega)
    have hsm : 1200 * (19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width)) +
        1200 * Y.card < min (patOf σ).width (n - (patOf σ).width) := by
      generalize 19 ^ (4 * 7) * (ρ.support.card + (6 * 7 + 1) * A.width) = a at e1 ⊢
      generalize 19 ^ 28 * (ρ.support.card + 43 * w) = a' at e1 hρ
      have : 2 * t < min (patOf σ).width (n - (patOf σ).width) := by
        rw [lt_min_iff]; omega
      omega
    obtain ⟨u₀, hu₀, B, hB, hk, β, hβ, hsub⟩ := prMid_avoid (c := 7) (k := 3 * t + 8) (t := t)
      hR (by omega) hmem hdeg (fun K hK hK4 => hLB K hK (by omega)) hcut (by omega) (by omega)
      (by omega) (by omega) Y hsm
    rw [hσω] at hk hsub
    exact ⟨B.toPattern, mem_insert_of_mem (StarFree.keep_of_disjoint T Y u₀ hu₀ B hB), hk, β,
      hβ, hsub⟩

end XorRobust

end Redundancy

namespace Redundancy

namespace Systems

open Clausal Redundancy NearAutomorphism XorRigidity XorExpansion

open RandomXor DeletionLemmas Cnf Counting

open XorRelease Release SRversusPR XorNarrow

open XorRobust

open Finset Filter

variable {n : ℕ}

/-- At most `6 |Y|` equations meet `Y` on a system of degree `≤ 6`. -/
theorem card_meet_le {m : ℕ} (T : ParityBoard n (Fin m))
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (Y : Finset (Fin n)) :
    (univ.filter fun u => ¬ Disjoint (vars T u) Y).card ≤ 6 * Y.card := by
  classical
  have hsub : (univ.filter fun u => ¬ Disjoint (vars T u) Y) ⊆
      Y.biUnion fun y => univ.filter fun u => y ∈ vars T u := by
    intro u hu
    obtain ⟨y, hyu, hyY⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨y, hyY, mem_filter.mpr ⟨mem_univ _, hyu⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ y ∈ Y, (univ.filter fun u => y ∈ vars T u).card ≤ ∑ _y ∈ Y, 6 :=
        sum_le_sum fun y _ => hdeg y
    _ = 6 * Y.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem div197_small (n : ℕ) : 3600 * (n / 2 ^ 197) ≤ n / tkA := by
  unfold tkA
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have h := Nat.div_mul_le_self n (2 ^ 197)
  have hc : 3600 * 2 ^ 30 ≤ 2 ^ 197 := by norm_num
  calc 3600 * (n / 2 ^ 197) * 2 ^ 30 = n / 2 ^ 197 * (3600 * 2 ^ 30) := by ring
    _ ≤ n / 2 ^ 197 * 2 ^ 197 := Nat.mul_le_mul_left _ hc
    _ ≤ n := h

/-- **Robust unsatisfiability at depth `d`**: every set of variables met by at most `d`
equations leaves the equations avoiding it unsatisfiable. -/
def RobustUnsat {m : ℕ} (X : Xor3 n m) (d : ℕ) : Prop :=
  ∀ Y : Finset (Fin n),
    (univ.filter fun u => ¬ Disjoint ({X.i u, X.j u, X.k u} : Finset (Fin n)) Y).card ≤ d →
      ∀ v : Fin n → Bool, ∃ u, ¬ X.Holds v u ∧
        Disjoint ({X.i u, X.j u, X.k u} : Finset (Fin n)) Y

theorem not_holds_xorOf_iff {m : ℕ} (T : ParityBoard n (Fin m)) (v : Fin n → Bool) (u : Fin m) :
    ¬ (xorOf T).Holds v u ↔ u ∈ T.violated v := by
  simp only [ParityBoard.violated, mem_filter, mem_univ, true_and]
  change ¬ ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = !T.charge u ↔ _
  cases ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) <;> cases T.charge u <;> simp

theorem rhs_of_robust {m : ℕ} {T : ParityBoard n (Fin m)} {d : ℕ} (h : RobustUnsat (xorOf T) d) :
    ∀ Y : Finset (Fin n), (univ.filter fun u => ¬ Disjoint (vars T u) Y).card ≤ d →
      ∀ v : Vertex n, ∃ u, Disjoint (vars T u) Y ∧ u ∈ T.violated v := by
  intro Y hY v
  obtain ⟨u, hu, hd⟩ := h Y hY v
  exact ⟨u, hd, (not_holds_xorOf_iff T v u).mp hu⟩

end Systems

end Redundancy
