import Redundancy.Xor.Propagation.PRFull

/-!
# Closure and local freeness for PR witnesses

An Alekhnovich–Razborov closure and local freeness for the expansion families, and rigidity for PR
witnesses of middle width. Used for Theorem 1 and Proposition 10.
-/

/-! ## Closure, local freeness, and the PR middle range at one restriction

Fix a restriction `ρ` that is a relative expander (constant `c`), and a line
`A` in the expansion family at `ρ` (`RelMem`). Everything here is deterministic.

* **Peeling** (`exists_sat_of_peel`). If every nonempty subset of a set `F` of constraints has a
  boundary variable outside `P`, then every corner can be changed off `P` so that all of `F` holds:
  repair the constraint that reads a free boundary variable last, by flipping that variable.
* **The closure** (`IsClosureCand`, `exists_closure`). With `Z = supp ρ ∪ supp A`, take a largest
  set `G` of constraints not settled by `ρ`, of size at most `R`, whose boundary outside `Z` has
  at most `|G| / 2c` variables. Relative expansion bounds it: `|G| ≤ 2c |supp A|`
  (`IsClosureCand.card_le`). Maximality says that every other small set `K` of unsettled
  constraints, disjoint from `G`, has more than `|K| / 2c` boundary variables outside
  `Fix = Z ∪ vars G` (`closure_max_lt`).
* **Balls** (`ball`, `card_ball_le`): the variables within `j` constraint steps of a set `X`; on a
  system of degree `≤ 6`, `|ball j X| ≤ 19^j |X|`. A set `K` of at most `j` constraints splits
  into a part inside `ball (j+1) X` and a part away from `X` that shares no variable with it
  (`exists_ball_split`).
* **Local freeness** (`relMem_extend_far`). Suppose every nonempty set of fewer than `4c`
  constraints has at least three boundary variables (`hLB`; on the layered systems this follows
  from local sparsity, no excess, and `5/3` expansion). Let `u₀` be a constraint whose variables
  avoid `ball (4c) Fix`. Then **any** setting `x` of at most two variables of `u₀` can be added to
  `A` inside the expansion family. Proof: a small core `E'` of `A ∪ x ∪ ρ` has at most
  `c (|A| + 2)` constraints; `E' ∪ G` is satisfiable with `A ∪ ρ`; set `x`, and peel the
  constraints of `E'` outside `G`. A peeling failure `K` would have its outside boundary inside
  the two variables of `x`, so `|K| < 4c` by maximality of `G`; the part of `K` away from `Fix`
  then has at most two boundary variables (impossible), and the rest lies in the ball, which `x`
  avoids (then `K` has no outside boundary at all, against maximality).
* **The middle range** (`relRigidConclusion_of_far_straddler`, `relRigidConclusion_prMid`). Let
  `ω` be a PR witness. A constraint `u₀` that straddles `supp ω` (reads a variable of it and one
  outside) has a blanket `Q` compatible with `ω`, and the pull-back of `Q` is the setting of the
  at most two variables of `u₀` outside `supp ω`. If `u₀` avoids the ball, local freeness puts
  `A ∪ pull Q` in the expansion family. Cut expansion avoiding a set (`hcut`) supplies such
  a straddler as soon as `1200 · 19^{4c} (|supp ρ| + 43 |A|) < min(|ω|, n − |ω|)`. This needs
  neither that `ω` clashes with `A` nor anything about `ω` inside its support.

**Where the parameters come from.** The ball has `19^{28}` times as many variables as
`supp ρ ∪ supp A ∪ vars G`, so the line width `w` and the support of `ρ` must be about `2^{-130}`
times the middle threshold `t`. This is the parameter mismatch of the earlier diagnosis; it is
resolved in by a separate line-width threshold `w = n / 2^200` with restrictions of
density `2^{-42 τ}`, `τ = 68`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Boundaries -/

omit [Fintype ι] [DecidableEq ι] in
theorem exists_reader_of_mem_bdry {T : ParityBoard n ι} {E : Finset ι} {p : Fin n}
    (hp : p ∈ bdry T E) : ∃ u ∈ E, p ∈ vars T u ∧ ∀ u' ∈ E, p ∈ vars T u' → u' = u := by
  obtain ⟨u, hu⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have hmem : u ∈ E.filter fun u => p ∈ vars T u := by rw [hu]; exact mem_singleton_self u
  refine ⟨u, (mem_filter.mp hmem).1, (mem_filter.mp hmem).2, fun u' hu' hp' => ?_⟩
  have : u' ∈ E.filter fun u => p ∈ vars T u := mem_filter.mpr ⟨hu', hp'⟩
  rw [hu] at this
  exact mem_singleton.mp this

omit [Fintype ι] [DecidableEq ι] in
theorem mem_bdry_of_unique {T : ParityBoard n ι} {E : Finset ι} {p : Fin n} {u : ι}
    (hu : u ∈ E) (hp : p ∈ vars T u) (huniq : ∀ u' ∈ E, p ∈ vars T u' → u' = u) :
    p ∈ bdry T E := by
  refine mem_filter.mpr ⟨mem_univ _, card_eq_one.mpr ⟨u, ?_⟩⟩
  ext u'
  simp only [mem_filter, mem_singleton]
  exact ⟨fun h => huniq u' h.1 h.2, fun h => h ▸ ⟨hu, hp⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem bdry_subset_biUnion (T : ParityBoard n ι) (E : Finset ι) :
    bdry T E ⊆ E.biUnion (vars T) := by
  intro p hp
  obtain ⟨u, hu, hpu, -⟩ := exists_reader_of_mem_bdry hp
  exact mem_biUnion.mpr ⟨u, hu, hpu⟩

omit [Fintype ι] in
/-- The boundary of a disjoint union, outside `Z`: the boundary of `G`, and the boundary of `F`
away from the variables of `G`. -/
theorem bdry_union_sdiff_subset {T : ParityBoard n ι} {G F : Finset ι} (hd : Disjoint G F)
    (Z : Finset (Fin n)) :
    bdry T (G ∪ F) \ Z ⊆ (bdry T G \ Z) ∪ (bdry T F \ (Z ∪ G.biUnion (vars T))) := by
  intro p hp
  obtain ⟨hpb, hpZ⟩ := mem_sdiff.mp hp
  obtain ⟨u, hu, hpu, huniq⟩ := exists_reader_of_mem_bdry hpb
  rcases mem_union.mp hu with huG | huF
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_bdry_of_unique huG hpu fun u' hu' hp' =>
      huniq u' (mem_union_left _ hu') hp', hpZ⟩)
  · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_bdry_of_unique huF hpu fun u' hu' hp' =>
      huniq u' (mem_union_right _ hu') hp', ?_⟩)
    rw [mem_union, not_or]
    refine ⟨hpZ, fun hpG => ?_⟩
    obtain ⟨u', hu', hpu'⟩ := mem_biUnion.mp hpG
    have := huniq u' (mem_union_left _ hu') hpu'
    subst this
    exact disjoint_left.mp hd hu' huF

omit [Fintype ι] in
/-- A part that shares no variable with the rest keeps its boundary in the union. -/
theorem bdry_subset_of_varDisjoint {T : ParityBoard n ι} {K₁ K₂ : Finset ι}
    (hd : ∀ u ∈ K₁, ∀ u' ∈ K₂, Disjoint (vars T u) (vars T u')) :
    bdry T K₂ ⊆ bdry T (K₁ ∪ K₂) := by
  intro p hp
  obtain ⟨u, hu, hpu, huniq⟩ := exists_reader_of_mem_bdry hp
  refine mem_bdry_of_unique (mem_union_right _ hu) hpu fun u' hu' hp' => ?_
  rcases mem_union.mp hu' with h1 | h2
  · exact absurd hpu (disjoint_left.mp (hd u' h1 u hu) hp')
  · exact huniq u' h2 hp'

/-! ### Peeling -/

/-- **Peeling.** If every nonempty subset of `F` has a boundary variable outside `P`, every corner
can be changed off `P` so that every constraint of `F` holds. -/
theorem exists_sat_of_peel (T : ParityBoard n ι) (P : Finset (Fin n)) (v : Vertex n) :
    ∀ F : Finset ι, (∀ K ⊆ F, K.Nonempty → ∃ p ∈ bdry T K, p ∉ P) →
      ∃ v' : Vertex n, (∀ p ∈ P, v' p = v p) ∧ ∀ u ∈ F, u ∉ T.violated v' := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro h
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨v, fun _ _ => rfl, by simp⟩
    obtain ⟨p, hp, hpP⟩ := h F subset_rfl hne
    obtain ⟨u₀, hu₀, hpu₀, huniq⟩ := exists_reader_of_mem_bdry hp
    obtain ⟨v₁, hv₁P, hv₁F⟩ := ih (F.erase u₀) (erase_ssubset hu₀)
      (fun K hK hKne => h K (hK.trans (erase_subset _ _)) hKne)
    by_cases hviol : u₀ ∈ T.violated v₁
    · refine ⟨flipVertex v₁ p, fun q hq => ?_, fun u hu => ?_⟩
      · rw [flipVertex_ne _ (by rintro rfl; exact hpP hq)]
        exact hv₁P q hq
      · by_cases hu' : u = u₀
        · subst hu'
          rw [violated_flip_of_mem hpu₀]
          exact not_not.mpr hviol
        · rw [violated_flip_of_not_mem (fun hpu => hu' (huniq u hu hpu))]
          exact hv₁F u (mem_erase.mpr ⟨hu', hu⟩)
    · refine ⟨v₁, hv₁P, fun u hu => ?_⟩
      by_cases hu' : u = u₀
      · subst hu'
        exact hviol
      · exact hv₁F u (mem_erase.mpr ⟨hu', hu⟩)

/-! ### The closure -/

/-- **Candidate closures** for `Z`: sets of at most `R` constraints, none settled by `ρ`, whose
boundary outside `Z` has at most `|G| / 2c` variables. -/
def IsClosureCand (T : ParityBoard n ι) (ρ : Pattern n) (Z : Finset (Fin n)) (c R : ℕ)
    (G : Finset ι) : Prop :=
  (∀ u ∈ G, ¬ Settled T ρ u) ∧ G.card ≤ R ∧ 2 * c * (bdry T G \ Z).card ≤ G.card

omit [DecidableEq ι] in
/-- **A largest candidate closure exists** (the empty set is a candidate). -/
theorem exists_closure (T : ParityBoard n ι) (ρ : Pattern n) (Z : Finset (Fin n)) (c R : ℕ) :
    ∃ G, IsClosureCand T ρ Z c R G ∧
      ∀ G', IsClosureCand T ρ Z c R G' → G'.card ≤ G.card := by
  classical
  have h0 : IsClosureCand T ρ Z c R ∅ := by
    refine ⟨by simp, by simp, ?_⟩
    have : bdry T (∅ : Finset ι) = ∅ := by
      ext p
      simp [bdry]
    simp [this]
  obtain ⟨G, hG, hmax⟩ := (univ.filter (IsClosureCand T ρ Z c R)).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  exact ⟨G, (mem_filter.mp hG).2, fun G' hG' => hmax G' (mem_filter.mpr ⟨mem_univ _, hG'⟩)⟩

omit [DecidableEq ι] in
/-- **The closure is small**: `|G| ≤ 2c |S|` for `Z = supp ρ ∪ S`. -/
theorem IsClosureCand.card_le {T : ParityBoard n ι} {ρ : Pattern n} {S : Finset (Fin n)}
    {c R R' : ℕ} {G : Finset ι} (hG : IsClosureCand T ρ (ρ.support ∪ S) c R' G)
    (hR : RelExpander T ρ R c) (hR' : R' ≤ R) : G.card ≤ 2 * c * S.card := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 := hR G hne (hG.2.1.trans hR') hG.1
  have h2 : bdry T G \ ρ.support ⊆ (bdry T G \ (ρ.support ∪ S)) ∪ S := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact mem_union_right _ hpS
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, by
        simp [(mem_sdiff.mp hp).2, hpS]⟩)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := hG.2.2
  have h5 := Nat.mul_le_mul_left c h3
  rw [Nat.mul_add] at h5
  have h6 : 2 * (c * (bdry T G \ (ρ.support ∪ S)).card) ≤ G.card := by
    rw [← mul_assoc]; exact h4
  have h7 : 2 * G.card ≤ G.card + 2 * (c * S.card) := by omega
  rw [mul_assoc]
  omega

omit [DecidableEq ι] in
/-- **Maximality.** Every other small set of unsettled constraints, disjoint from the closure,
has more than `|K| / 2c` boundary variables outside `Z ∪ vars G`. -/
theorem closure_max_lt {T : ParityBoard n ι} {ρ : Pattern n} {Z : Finset (Fin n)} {c R : ℕ}
    {G : Finset ι} (hG : IsClosureCand T ρ Z c R G)
    (hmax : ∀ G', IsClosureCand T ρ Z c R G' → G'.card ≤ G.card) {K : Finset ι}
    (hKs : ∀ u ∈ K, ¬ Settled T ρ u) (hKG : Disjoint K G) (hKne : K.Nonempty)
    (hKR : G.card + K.card ≤ R) :
    K.card < 2 * c * (bdry T K \ (Z ∪ G.biUnion (vars T))).card := by
  classical
  by_contra hle
  push Not at hle
  have hcand : IsClosureCand T ρ Z c R (G ∪ K) := by
    refine ⟨fun u hu => ?_, ?_, ?_⟩
    · rcases mem_union.mp hu with h | h
      · exact hG.1 u h
      · exact hKs u h
    · rw [card_union_of_disjoint hKG.symm]
      exact hKR
    · rw [card_union_of_disjoint hKG.symm]
      have h1 := card_le_card (bdry_union_sdiff_subset (T := T) hKG.symm Z)
      have h2 := card_union_le (bdry T G \ Z) (bdry T K \ (Z ∪ G.biUnion (vars T)))
      have h3 := hG.2.2
      have h4 := Nat.mul_le_mul_left (2 * c) (h1.trans h2)
      rw [Nat.mul_add] at h4
      omega
  have := hmax _ hcand
  rw [card_union_of_disjoint hKG.symm] at this
  have := hKne.card_pos
  omega

/-! ### Balls -/

/-- One step of the ball: `X` and the variables of every constraint meeting `X`. -/
def ballStep (T : ParityBoard n ι) (X : Finset (Fin n)) : Finset (Fin n) :=
  X ∪ (univ.filter fun u => ¬ Disjoint (vars T u) X).biUnion (vars T)

/-- **The ball** of radius `j` around `X`. -/
def ball (T : ParityBoard n ι) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, X => X
  | j + 1, X => ballStep T (ball T j X)

omit [DecidableEq ι] in
theorem subset_ballStep (T : ParityBoard n ι) (X : Finset (Fin n)) : X ⊆ ballStep T X :=
  subset_union_left

omit [DecidableEq ι] in
theorem vars_subset_ballStep {T : ParityBoard n ι} {X : Finset (Fin n)} {u : ι}
    (h : ¬ Disjoint (vars T u) X) : vars T u ⊆ ballStep T X := fun _ hp =>
  mem_union_right _ (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩, hp⟩)

omit [DecidableEq ι] in
theorem ball_mono {T : ParityBoard n ι} {X : Finset (Fin n)} {i j : ℕ} (h : i ≤ j) :
    ball T i X ⊆ ball T j X := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · exact (ih (by omega)).trans (subset_ballStep T _)
    · rw [show i = j + 1 by omega]

omit [DecidableEq ι] in
theorem subset_ball (T : ParityBoard n ι) (X : Finset (Fin n)) (j : ℕ) : X ⊆ ball T j X :=
  ball_mono (Nat.zero_le j)

omit [DecidableEq ι] in
theorem card_ballStep_le {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (X : Finset (Fin n)) :
    (ballStep T X).card ≤ 19 * X.card := by
  classical
  have hF : (univ.filter fun u => ¬ Disjoint (vars T u) X).card ≤ 6 * X.card := by
    have hsub : (univ.filter fun u => ¬ Disjoint (vars T u) X) ⊆
        X.biUnion fun p => univ.filter fun u => p ∈ vars T u := by
      intro u hu
      obtain ⟨p, hpu, hpX⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2
      exact mem_biUnion.mpr ⟨p, hpX, mem_filter.mpr ⟨mem_univ _, hpu⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ p ∈ X, (univ.filter fun u => p ∈ vars T u).card ≤ ∑ _p ∈ X, 6 :=
          sum_le_sum fun p _ => hdeg p
      _ = 6 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hB : ((univ.filter fun u => ¬ Disjoint (vars T u) X).biUnion (vars T)).card ≤
      3 * (6 * X.card) := by
    refine card_biUnion_le.trans ?_
    calc ∑ u ∈ univ.filter (fun u => ¬ Disjoint (vars T u) X), (vars T u).card
        = ∑ _u ∈ univ.filter (fun u => ¬ Disjoint (vars T u) X), 3 :=
          sum_congr rfl fun u _ => card_vars T u
      _ = 3 * (univ.filter fun u => ¬ Disjoint (vars T u) X).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (6 * X.card) := Nat.mul_le_mul_left _ hF
  unfold ballStep
  have := card_union_le X ((univ.filter fun u => ¬ Disjoint (vars T u) X).biUnion (vars T))
  omega

omit [DecidableEq ι] in
/-- **Balls are small** on a system of degree at most six: `|ball j X| ≤ 19^j |X|`. -/
theorem card_ball_le {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (X : Finset (Fin n)) (j : ℕ) :
    (ball T j X).card ≤ 19 ^ j * X.card := by
  induction j with
  | zero => simp [ball]
  | succ j ih =>
    calc (ball T (j + 1) X).card = (ballStep T (ball T j X)).card := rfl
      _ ≤ 19 * (ball T j X).card := card_ballStep_le hdeg _
      _ ≤ 19 * (19 ^ j * X.card) := Nat.mul_le_mul_left _ ih
      _ = 19 ^ (j + 1) * X.card := by ring

omit [DecidableEq ι] in
/-- **Splitting off the far part.** For every set `K` of constraints there is a radius
`j ≤ |K|` such that the constraints of `K` meeting `ball j X` share no variable with the
others. -/
theorem exists_ball_split (T : ParityBoard n ι) (X : Finset (Fin n)) (K : Finset ι) :
    ∃ j ≤ K.card, ∀ u ∈ K, ∀ u' ∈ K, ¬ Disjoint (vars T u) (ball T j X) →
      Disjoint (vars T u') (ball T j X) → Disjoint (vars T u) (vars T u') := by
  classical
  set Kj : ℕ → Finset ι := fun j => K.filter fun u => ¬ Disjoint (vars T u) (ball T j X)
    with hKj
  have hmono : ∀ j, Kj j ⊆ Kj (j + 1) := by
    intro j u hu
    obtain ⟨huK, hu⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨huK, fun hd => hu ?_⟩
    exact disjoint_of_subset_right (subset_ballStep T _) hd
  have hstep : ∃ j ≤ K.card, Kj (j + 1) ⊆ Kj j := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ j ≤ K.card + 1, j ≤ (Kj j).card := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 : (Kj j).card < (Kj (j + 1)).card :=
          card_lt_card ⟨hmono j, hno j (by omega)⟩
        omega
    have h1 := hgrow (K.card + 1) le_rfl
    have h2 : (Kj (K.card + 1)).card ≤ K.card := card_filter_le _ _
    omega
  obtain ⟨j, hj, hsub⟩ := hstep
  refine ⟨j, hj, fun u hu u' hu' hmeet hfar => ?_⟩
  rw [disjoint_left]
  intro p hpu hpu'
  have hpb : p ∈ ball T (j + 1) X := vars_subset_ballStep hmeet hpu
  have hu'1 : u' ∈ Kj (j + 1) :=
    mem_filter.mpr ⟨hu', fun hd => disjoint_left.mp hd hpu' hpb⟩
  exact (mem_filter.mp (hsub hu'1)).2 hfar

/-! ### Local freeness -/

omit [DecidableEq ι] in
/-- The variables of a set of settings, outside `ρ`, of `A ∪ x ∪ ρ`. -/
theorem litVars_union_sdiff_card_le (A ρ : Pattern n) (x : Finset (Fin n × Bool)) :
    (litVars ((A.fixed ∪ x) ∪ ρ.fixed) \ ρ.support).card ≤ A.width + (litVars x).card := by
  classical
  have hsub : litVars ((A.fixed ∪ x) ∪ ρ.fixed) \ ρ.support ⊆ A.support ∪ litVars x := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
    obtain ⟨ib, hib, rfl⟩ := mem_image.mp hi1
    rcases mem_union.mp hib with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_union_left _ ((Pattern.mem_support_iff _ _).mpr ⟨ib.2, h⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨ib, h, rfl⟩)
    · exact absurd ((Pattern.mem_support_iff _ _).mpr ⟨ib.2, h⟩) hi2
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := A.support_card_le_width
  omega

/-- **Local freeness.** Let `G` be a closure for `Z = supp ρ ∪ supp A` (as `hGmax`), with
`Fix = Z ∪ vars G`, and suppose every nonempty set of fewer than `4c` constraints has at least
three boundary variables. If the variables of `u₀` avoid `ball (4c) Fix`, then any consistent
setting `x` of at most two variables of `u₀` can be added to `A` inside the expansion family. -/
theorem relMem_extend_far {T : ParityBoard n ι} {ρ A : Pattern n} {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A) {G : Finset ι}
    (hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + 2) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card)
    (hGk : G.card + c * (A.width + 2) ≤ c * k)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 4 * c → 3 ≤ (bdry T K).card)
    {u₀ : ι}
    (hfar : Disjoint (vars T u₀) (ball T (4 * c) (ρ.support ∪ A.support ∪ G.biUnion (vars T))))
    {x : Finset (Fin n × Bool)} (hxu : litVars x ⊆ vars T u₀) (hx2 : (litVars x).card ≤ 2)
    {v₀ : Vertex n} (hxv : ∀ ib ∈ x, v₀ ib.1 = ib.2) (hkx : A.width + 2 ≤ k) :
    ∃ β : Pattern n, RelMem T ρ c k β ∧ A.fixed ∪ x ⊆ β.fixed := by
  classical
  set Fix := ρ.support ∪ A.support ∪ G.biUnion (vars T) with hFix
  set Y := litVars x with hY
  have hYb : Disjoint Y (ball T (4 * c) Fix) := disjoint_of_subset_left hxu hfar
  have hYF : Disjoint Y Fix := disjoint_of_subset_right (subset_ball T Fix _) hYb
  have hAF : A.support ⊆ Fix := fun i hi => mem_union_left _ (mem_union_right _ hi)
  have hρF : ρ.support ⊆ Fix := fun i hi => mem_union_left _ (mem_union_left _ hi)
  have hGF : G.biUnion (vars T) ⊆ Fix := subset_union_right
  have hmemY : ∀ ib ∈ x, ib.1 ∈ Y := fun ib hib => mem_image.mpr ⟨ib, hib, rfl⟩
  -- `x` has one setting per variable
  have hxc : x.card = Y.card := by
    refine (card_image_of_injOn ?_).symm
    rintro ⟨i, b⟩ hib ⟨j, b'⟩ hjb' (hij : i = j)
    subst hij
    have h1 := hxv _ hib
    have h2 := hxv _ hjb'
    simp only at h1 h2
    rw [h1] at h2
    rw [h2]
  have hcons : ∀ i : Fin n, ¬ ((i, true) ∈ A.fixed ∪ x ∧ (i, false) ∈ A.fixed ∪ x) := by
    rintro i ⟨h1, h2⟩
    rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
    · exact A.consistent i ⟨h1, h2⟩
    · exact disjoint_left.mp hYF (hmemY _ h2) (hAF ((Pattern.mem_support_iff _ _).mpr ⟨_, h1⟩))
    · exact disjoint_left.mp hYF (hmemY _ h1) (hAF ((Pattern.mem_support_iff _ _).mpr ⟨_, h2⟩))
    · have e1 := hxv _ h1
      have e2 := hxv _ h2
      simp only at e1 e2
      rw [e1] at e2
      exact Bool.noConfusion e2
  let β : Pattern n := ⟨A.fixed ∪ x, hcons⟩
  refine ⟨β, ⟨?_, fun E hE => ?_⟩, subset_rfl⟩
  · change (A.fixed ∪ x).card ≤ k
    have := card_union_le A.fixed x
    unfold Pattern.width at hkx
    omega
  by_contra hno
  change ¬ Sat T E ((A.fixed ∪ x) ∪ ρ.fixed) at hno
  obtain ⟨E', hE'E, hE', hE'c⟩ := small_core hR (hE.trans hk) subset_union_right hno
  have hE'w : E'.card ≤ c * (A.width + 2) := by
    have := litVars_union_sdiff_card_le A ρ x
    rw [← hY] at this
    exact hE'c.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨v, hv, hvE⟩ := hA.2 (E' ∪ G) ((card_union_le _ _).trans (by omega))
  set v₁ : Vertex n := fun p => if p ∈ Y then v₀ p else v p with hv₁
  set F := (E' \ G).filter fun u => ¬ Settled T ρ u with hFdef
  have hpeel : ∀ K ⊆ F, K.Nonempty → ∃ p ∈ bdry T K, p ∉ Fix ∪ Y := by
    intro K hKF hKne
    by_contra hall
    push Not at hall
    have hKs : ∀ u ∈ K, ¬ Settled T ρ u := fun u hu => (mem_filter.mp (hKF hu)).2
    have hKE : K ⊆ E' := hKF.trans ((filter_subset _ _).trans sdiff_subset)
    have hKG : Disjoint K G := disjoint_left.mpr fun u hu huG =>
      (mem_sdiff.mp (mem_filter.mp (hKF hu)).1).2 huG
    have hlt := hGmax K hKs hKG hKne ((card_le_card hKE).trans hE'w)
    have hsubY : bdry T K \ Fix ⊆ Y := by
      intro p hp
      rcases mem_union.mp (hall p (mem_sdiff.mp hp).1) with h | h
      · exact absurd h (mem_sdiff.mp hp).2
      · exact h
    have hK4 : K.card < 4 * c := by
      have h1 := Nat.mul_le_mul_left (2 * c) ((card_le_card hsubY).trans hx2)
      omega
    obtain ⟨j, hj, hsplit⟩ := exists_ball_split T Fix K
    set K₁ := K.filter fun u => ¬ Disjoint (vars T u) (ball T j Fix)
    set K₂ := K.filter fun u => Disjoint (vars T u) (ball T j Fix)
    have hK12 : K₁ ∪ K₂ = K := by
      ext u
      simp only [K₁, K₂, mem_union, mem_filter]
      tauto
    rcases K₂.eq_empty_or_nonempty with h2 | h2
    · -- everything lies in the ball, so `K` has no boundary outside `Fix`
      have hin : ∀ u ∈ K, vars T u ⊆ ball T (4 * c) Fix := by
        intro u hu
        have hu1 : ¬ Disjoint (vars T u) (ball T j Fix) := by
          intro hd
          have : u ∈ K₂ := mem_filter.mpr ⟨hu, hd⟩
          rw [h2] at this
          exact absurd this (notMem_empty _)
        exact (vars_subset_ballStep hu1).trans (ball_mono (i := j + 1) (by omega))
      have hnone : bdry T K \ Fix = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨u, hu, hpu⟩ := mem_biUnion.mp (bdry_subset_biUnion T K (mem_sdiff.mp hp).1)
        exact disjoint_left.mp hYb (hsubY hp) (hin u hu hpu)
      rw [hnone, card_empty, mul_zero] at hlt
      omega
    · -- the far part has at most two boundary variables
      have hd : ∀ u ∈ K₁, ∀ u' ∈ K₂, Disjoint (vars T u) (vars T u') := by
        intro u hu u' hu'
        exact hsplit u (mem_filter.mp hu).1 u' (mem_filter.mp hu').1 (mem_filter.mp hu).2
          (mem_filter.mp hu').2
      have hb2 : bdry T K₂ ⊆ Y := by
        intro p hp
        have hpK : p ∈ bdry T K := hK12 ▸ bdry_subset_of_varDisjoint hd hp
        obtain ⟨u', hu', hpu'⟩ := mem_biUnion.mp (bdry_subset_biUnion T K₂ hp)
        have hpF : p ∉ Fix := fun h => disjoint_left.mp (mem_filter.mp hu').2 hpu'
          (subset_ball T Fix j h)
        exact hsubY (mem_sdiff.mpr ⟨hpK, hpF⟩)
      have h3 := hLB K₂ h2 ((card_filter_le _ _).trans_lt hK4)
      have h4 := (card_le_card hb2).trans hx2
      omega
  obtain ⟨v', hv'P, hv'F⟩ := exists_sat_of_peel T (Fix ∪ Y) v₁ F hpeel
  have hv'v : ∀ p ∈ Fix, v' p = v p := by
    intro p hp
    rw [hv'P p (mem_union_left _ hp), hv₁]
    simp only
    rw [if_neg (fun h => disjoint_left.mp hYF h hp)]
  have hv'ρ : ρ.Covers v' := fun ib hib => by
    rw [hv'v _ (hρF ((Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩))]
    exact hv ib (mem_union_right _ hib)
  apply hE'
  refine ⟨v', fun ib hib => ?_, fun u hu => ?_⟩
  · rcases mem_union.mp hib with h | h
    · rcases mem_union.mp h with h | h
      · rw [hv'v _ (hAF ((Pattern.mem_support_iff _ _).mpr ⟨_, h⟩))]
        exact hv ib (mem_union_left _ h)
      · rw [hv'P _ (mem_union_right _ (hmemY _ h)), hv₁]
        simp only
        rw [if_pos (hmemY _ h)]
        exact hxv ib h
    · exact hv'ρ ib h
  · by_cases huG : u ∈ G
    · rw [NearAutomorphism.violated_congr (fun p hp => hv'v p (hGF (mem_biUnion.mpr ⟨u, huG, hp⟩)))]
      exact hvE u (mem_union_right _ huG)
    · by_cases hS : Settled T ρ u
      · exact hS v' hv'ρ
      · exact hv'F u (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu, huG⟩, hS⟩)

/-! ### The middle range at one restriction -/

omit [DecidableEq ι] in
/-- A PR witness kills a set of settings only through a setting it fixes the other way. -/
theorem ofPattern_kills_iff {ω : Pattern n} {s : Finset (Fin n × Bool)} :
    (LitSubst.ofPattern ω).Kills s ↔ ∃ ib ∈ s, (ib.1, !ib.2) ∈ ω.fixed := by
  constructor
  · rintro ⟨ib, hib, h⟩
    refine ⟨ib, hib, ?_⟩
    simp only [LitSubst.ofPattern] at h
    split_ifs at h with h1 h2
    · cases hb : ib.2 <;> simp_all
    · cases hb : ib.2 <;> simp_all
  · rintro ⟨ib, hib, h⟩
    refine ⟨ib, hib, ?_⟩
    simp only [LitSubst.ofPattern]
    cases hb : ib.2
    · rw [hb, Bool.not_false] at h
      simp [h]
    · rw [hb, Bool.not_true] at h
      have hnt : (ib.1, true) ∉ ω.fixed := fun ht => ω.consistent ib.1 ⟨ht, h⟩
      simp [hnt, h]

/-- **A far straddler gives the rigidity conclusion.** If `u₀` reads a variable of `supp ω` and a
variable outside it, and avoids `ball (4c) Fix`, then a blanket of `u₀` compatible with `ω` pulls
back into the expansion family together with `A`. -/
theorem relRigidConclusion_of_far_straddler {T : ParityBoard n ι} {ρ A : Pattern n} {R c k : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A) {G : Finset ι}
    (hGmax : ∀ K : Finset ι, (∀ u ∈ K, ¬ Settled T ρ u) → Disjoint K G → K.Nonempty →
      K.card ≤ c * (A.width + 2) →
        K.card < 2 * c * (bdry T K \ (ρ.support ∪ A.support ∪ G.biUnion (vars T))).card)
    (hGk : G.card + c * (A.width + 2) ≤ c * k)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 4 * c → 3 ≤ (bdry T K).card)
    (hkx : A.width + 2 ≤ k) {ω : Pattern n} {u₀ : ι}
    (h1 : (vars T u₀ ∩ ω.support).Nonempty) (h2 : ¬ vars T u₀ ⊆ ω.support)
    (hfar : Disjoint (vars T u₀) (ball T (4 * c) (ρ.support ∪ A.support ∪ G.biUnion (vars T)))) :
    RelRigidConclusion T ρ c k A (LitSubst.ofPattern ω) := by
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
  have hQ : Q ∈ board T := mem_board.mpr ⟨u₀, B, hB, rfl⟩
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
  refine ⟨Q, mem_insert_of_mem hQ, hK, β, hβ, ?_⟩
  rw [pull_ofPattern]
  exact hsub

/-- **The PR middle range at one restriction.** Let the system have degree at most six, every
nonempty set of fewer than `4c` constraints at least three boundary variables, and cut expansion
avoiding a set (`hcut`, at scale `t`). Let `ρ` be a relative expander. Then every PR witness `ω`
with `t ≤ |ω|`, `t ≤ n − |ω|` gives the rigidity conclusion for every line `A` in the expansion
family, as soon as `1200 · 19^{4c} (|supp ρ| + (6c + 1) |A|) < min(|ω|, n − |ω|)`. -/
theorem relRigidConclusion_prMid {T : ParityBoard n ι} {ρ A : Pattern n} {R c k t : ℕ}
    (hR : RelExpander T ρ R c) (hk : c * k ≤ R) (hA : RelMem T ρ c k A)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hLB : ∀ K : Finset ι, K.Nonempty → K.card < 4 * c → 3 ≤ (bdry T K).card)
    (hcut : ∀ W X : Finset (Fin n), t ≤ W.card → t ≤ n - W.card →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
          Disjoint (vars T u) X).card + 1200 * X.card)
    (hkx : 3 * A.width + 2 ≤ k) (hRw : 2 * c * A.width + c * (A.width + 2) ≤ R)
    {ω : Pattern n} (ht1 : t ≤ ω.width) (ht2 : t ≤ n - ω.width)
    (hsmall : 1200 * (19 ^ (4 * c) * (ρ.support.card + (6 * c + 1) * A.width)) <
      min ω.width (n - ω.width)) :
    RelRigidConclusion T ρ c k A (LitSubst.ofPattern ω) := by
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
  have hcw := hcut ω.support X (hW ▸ ht1) (hW ▸ ht2)
  rw [hW] at hcw
  have hpos : (univ.filter fun u => ((vars T u ∩ ω.support).Nonempty ∧
      ¬ vars T u ⊆ ω.support) ∧ Disjoint (vars T u) X).Nonempty := by
    rw [← card_pos]
    by_contra h0
    push Not at h0
    rw [Nat.le_zero.mp h0] at hcw
    have := Nat.mul_le_mul_left 1200 hXc
    omega
  obtain ⟨u₀, hu₀⟩ := hpos
  obtain ⟨⟨h1, h2⟩, hfar⟩ := (mem_filter.mp hu₀).2
  exact relRigidConclusion_of_far_straddler hR hk hA hGmax hGk hLB (by omega) h1 h2 hfar

end XorRigidity

end Redundancy
