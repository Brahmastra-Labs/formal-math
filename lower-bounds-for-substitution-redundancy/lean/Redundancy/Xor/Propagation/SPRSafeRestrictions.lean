import Redundancy.Xor.Propagation.SPRReduction

/-!
# Safe restrictions for expanding 3-XOR systems

Safe restrictions by a Harris–Kleitman conditioning argument, and the resulting exponential SPR⁻
size lower bound on 3-XOR. Used for Theorem 1.
-/

/-! ## Safe restrictions exist: an exponential SPR⁻ size lower bound on 3-XOR

reduced SPR⁻ size lower bounds on 3-XOR to the existence of *safe
restrictions* (`SafeXorFamily`). Each restriction must keep relative boundary expansion, and every
wide face must survive only a `2^{-b}` fraction of them. This section constructs such a family
on the rigid systems, and so proves the size lower bound unconditionally
(`exists_board_sprMinus_size_floor`).

**The restriction** (no closure is needed).
- Flip `42 τ` fair random choices per variable, and select a variable when all its random choices
  land, so the
  selection
  probability is `p = 2^{-42τ}`. Set the selected variables uniformly at random.
- Condition on the random choice set being *sparse*: no connected set `K` of at most `R`
  constraints is
  dense, where dense means `7 |∂K \ S| < |K|` (`sparseCoins`).

**Why it is safe**.
- A violator of relative expansion contains a connected violator. Split along a maximal connected
  part; boundaries add up over parts that share no variable (`exists_grown_violator`).
- So on sparse random choices every restriction is a relative expander with constant `7`
  (`relExpander_rpat`).

**Why sparse random choices are not rare**.
- Density is a decreasing event in the random choices, so Harris–Kleitman (Mathlib's
  `IsLowerSet.le_card_inter_finset`, iterated in `harris_prod`) gives
  `P[sparse] ≥ ∏ (1 − P[K dense]) ≥ exp(−2 Σ P[K dense])`.
- Connected sets are counted by lazy walks (`card_grown_le`: at most `18^{2(k-1)}` per root).
- A dense `K` of `k` constraints must have selected `j` boundary variables with `42 j ≥ 45 + 4k`
  (`exponent_bound`). This uses `5/3`-expansion and **local sparsity at 4**. Without the latter,
  dense pairs or triples of constraints would be as likely as single selections, and the argument
  would fail.
- So `Σ P[K dense] ≤ m θ^45` with `θ = 2^{-τ}` (`sum_qDense_le`).

**Why it spreads**.
- A face wider than `w` is compatible with a restriction only if the values agree on its selected
  variables.

**Result**.

The family is indexed with repetitions (`SafeRestrictionsFin`, a weighted version of
`SafeRestrictions`). It is fed to the same restricted invariant through
`SafeRestrictionsFin.size_floor`.

- The constants are astronomical:
  - `xorConst2 = 3 · 3^18 · 154 · K · KC`;
  - `xorDen = xorConst2 · 4 · 2^{42 (xorConst2 + 4)}`.
  The bound is `2^{Ω(n)}`, but it is nontrivial only for absurdly large `n`.
- The witness class is SPR-type: a partial-assignment witness fixing at most as many variables as
  its line. **PR⁻ with wide witnesses on narrow lines is not covered**, nor is general SR⁻, nor
  any system with deletion of original clauses.
- The systems are the rigid systems, not uniformly random 3-XOR.
- This is not an ER bound: parity systems have polynomial ER refutations. Nothing here
  decides NP versus coNP.

Contents:
- indexed safe restrictions;
- connected violators;
- walks;
- random choices and Harris;
- dense sets;
- sparse random choices;
- restrictions and spread;
- safe restrictions exist;
- the size lower bound. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Indexed safe restrictions -/

/-! ### Connected sets of constraints, and splitting violators -/

/-- Two constraints are adjacent when they share a variable (every constraint is adjacent to
itself). -/
def Adj (T : ParityBoard n ι) (u v : ι) : Prop := (vars T u ∩ vars T v).Nonempty

instance (T : ParityBoard n ι) (u v : ι) : Decidable (Adj T u v) := by
  unfold Adj
  infer_instance

omit [Fintype ι] [DecidableEq ι] in
theorem Adj.symm {T : ParityBoard n ι} {u v : ι} (h : Adj T u v) : Adj T v u := by
  unfold Adj at *
  rwa [inter_comm]

/-- **Connected sets, grown from a root.** -/
inductive Grown (T : ParityBoard n ι) (u : ι) : Finset ι → Prop where
  | single : Grown T u {u}
  | step {K : Finset ι} {v w : ι} : Grown T u K → w ∈ K → Adj T w v → Grown T u (insert v K)

omit [Fintype ι] in
theorem Grown.root_mem {T : ParityBoard n ι} {u : ι} {K : Finset ι} (h : Grown T u K) :
    u ∈ K := by
  induction h with
  | single => exact mem_singleton_self u
  | step _ _ _ ih => exact mem_insert_of_mem ih

/-- A set `E` violates expansion relative to `S` with constant `c`. -/
def Violates (T : ParityBoard n ι) (S : Finset (Fin n)) (c : ℕ) (E : Finset ι) : Prop :=
  c * (bdry T E \ S).card < E.card

omit [Fintype ι] in
/-- If no constraint of `K` shares a variable with a constraint of `E \ K`, the readers of a
variable in `E` split into those in `K` and those in `E \ K`. -/
theorem card_readers_split (T : ParityBoard n ι) {K E : Finset ι} (hKE : K ⊆ E) (p : Fin n) :
    (E.filter fun u => p ∈ vars T u).card =
      (K.filter fun u => p ∈ vars T u).card + ((E \ K).filter fun u => p ∈ vars T u).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
    union_sdiff_of_subset hKE]

omit [Fintype ι] in
/-- **Boundaries split along a closed part.** -/
theorem card_bdry_split (T : ParityBoard n ι) {K E : Finset ι} (hKE : K ⊆ E)
    (hcl : ∀ u ∈ K, ∀ v ∈ E \ K, ¬ Adj T u v) (S : Finset (Fin n)) :
    (bdry T E \ S).card = (bdry T K \ S).card + (bdry T (E \ K) \ S).card := by
  have hno : ∀ p, (K.filter fun u => p ∈ vars T u).Nonempty →
      ((E \ K).filter fun u => p ∈ vars T u) = ∅ := by
    intro p ⟨u, hu⟩
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
    exact hcl u hu1 v hv1 ⟨p, mem_inter.mpr ⟨hu2, hv2⟩⟩
  have hsplit : bdry T E \ S = (bdry T K \ S) ∪ (bdry T (E \ K) \ S) := by
    ext p
    simp only [bdry, mem_sdiff, mem_union, mem_filter, mem_univ, true_and]
    rw [card_readers_split T hKE p]
    by_cases hK : (K.filter fun u => p ∈ vars T u).Nonempty
    · have h0 : ((E \ K).filter fun u => p ∈ vars T u).card = 0 := by rw [hno p hK, card_empty]
      rw [h0]
      simp
    · rw [not_nonempty_iff_eq_empty.mp hK, card_empty]
      simp
  have hdisj : Disjoint (bdry T K \ S) (bdry T (E \ K) \ S) := by
    rw [disjoint_left]
    intro p hp hp'
    have h1 := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have h2 := (mem_filter.mp (mem_sdiff.mp hp').1).2
    have hK : (K.filter fun u => p ∈ vars T u).Nonempty := card_pos.mp (by omega)
    rw [hno p hK, card_empty] at h2
    omega
  rw [hsplit, card_union_of_disjoint hdisj]

omit [Fintype ι] in
/-- **A maximal connected part.** Every `u ∈ E` lies in a part `K ⊆ E` grown from `u` with no
constraint of `E \ K` adjacent to it. -/
theorem exists_closed_grown (T : ParityBoard n ι) {E : Finset ι} {u : ι} (hu : u ∈ E) :
    ∃ K ⊆ E, Grown T u K ∧ ∀ w ∈ K, ∀ v ∈ E \ K, ¬ Adj T w v := by
  classical
  obtain ⟨K, hK, hmax⟩ := (E.powerset.filter fun K => Grown T u K).exists_max_image card
    ⟨{u}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu), Grown.single⟩⟩
  obtain ⟨hKE, hKg⟩ := mem_filter.mp hK
  rw [mem_powerset] at hKE
  refine ⟨K, hKE, hKg, fun w hw v hv hadj => ?_⟩
  obtain ⟨hvE, hvK⟩ := mem_sdiff.mp hv
  have h := hmax (insert v K) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvE hKE),
    Grown.step hKg hw hadj⟩)
  rw [card_insert_of_notMem hvK] at h
  omega

omit [Fintype ι] in
/-- **Every violator contains a connected violator.** -/
theorem exists_grown_violator (T : ParityBoard n ι) (S : Finset (Fin n)) (c : ℕ) :
    ∀ E : Finset ι, E.Nonempty → Violates T S c E →
      ∃ u K, K ⊆ E ∧ Grown T u K ∧ Violates T S c K := by
  intro E
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hne hv
    obtain ⟨u, hu⟩ := hne
    obtain ⟨K, hKE, hKg, hcl⟩ := exists_closed_grown T hu
    by_cases hK : Violates T S c K
    · exact ⟨u, K, hKE, hKg, hK⟩
    · have hsplit := card_bdry_split T hKE hcl S
      have hcard : E.card = K.card + (E \ K).card := by
        rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hKE]
      have hEK : Violates T S c (E \ K) := by
        unfold Violates at hv hK ⊢
        rw [hsplit] at hv
        rw [mul_add] at hv
        omega
      have hne' : (E \ K).Nonempty := by
        rcases (E \ K).eq_empty_or_nonempty with h | h
        · unfold Violates at hEK; rw [h] at hEK; simp at hEK
        · exact h
      have hss : E \ K ⊂ E := by
        exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hu)).2 hKg.root_mem⟩
      obtain ⟨u', K', hK'E, hK'g, hK'v⟩ := ih (E \ K) hss hne' hEK
      exact ⟨u', K', hK'E.trans sdiff_subset, hK'g, hK'v⟩

/-- **Safety from sparsity.** If no connected set of at most `R` constraints violates
expansion relative to `supp ρ`, the system is a relative expander at `ρ`. -/
theorem relExpander_of_noGrownViolator (T : ParityBoard n ι) (ρ : Pattern n) {R c : ℕ}
    (h : ∀ u K, Grown T u K → K.card ≤ R → ¬ Violates T ρ.support c K) :
    RelExpander T ρ R c := by
  intro E hE hER _
  by_contra hlt
  push Not at hlt
  obtain ⟨u, K, hKE, hKg, hKv⟩ := exists_grown_violator T ρ.support c E hE hlt
  exact h u K hKg ((card_le_card hKE).trans hER) hKv

/-! ### Counting connected sets by walks -/

/-- A list of constraints in which consecutive entries are adjacent (a lazy walk). -/
def IsWalk (T : ParityBoard n ι) : List ι → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => Adj T a b ∧ IsWalk T (b :: l)

omit [Fintype ι] [DecidableEq ι] in
/-- **Splicing a detour into a walk.** -/
theorem isWalk_splice {T : ParityBoard n ι} {w v : ι} (hwv : Adj T w v) :
    ∀ (l1 l2 : List ι), IsWalk T (l1 ++ w :: l2) → IsWalk T (l1 ++ w :: v :: w :: l2)
  | [], _, h => ⟨hwv, hwv.symm, h⟩
  | [_], l2, h => ⟨h.1, isWalk_splice hwv [] l2 h.2⟩
  | _ :: b :: l1, l2, h => ⟨h.1, isWalk_splice hwv (b :: l1) l2 h.2⟩

/-- The constraints adjacent to `u` (including `u`). -/
def nbhd (T : ParityBoard n ι) (u : ι) : Finset ι := univ.filter (Adj T u)

/-- The lazy walks with `L` steps starting at `u`. -/
def walks (T : ParityBoard n ι) : ℕ → ι → Finset (List ι)
  | 0, u => {[u]}
  | L + 1, u => (nbhd T u).biUnion fun v => (walks T L v).image (u :: ·)

theorem card_walks_le (T : ParityBoard n ι) {D : ℕ} (hD : ∀ u, (nbhd T u).card ≤ D) :
    ∀ (L : ℕ) (u : ι), (walks T L u).card ≤ D ^ L
  | 0, u => by simp [walks]
  | L + 1, u => by
    simp only [walks]
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ nbhd T u, ((walks T L v).image (u :: ·)).card
        ≤ ∑ _v ∈ nbhd T u, D ^ L := sum_le_sum fun v _ =>
            card_image_le.trans (card_walks_le T hD L v)
      _ = (nbhd T u).card * D ^ L := by rw [sum_const, smul_eq_mul]
      _ ≤ D * D ^ L := Nat.mul_le_mul_right _ (hD u)
      _ = D ^ (L + 1) := by rw [pow_succ, mul_comm]

theorem mem_walks_of (T : ParityBoard n ι) :
    ∀ (L : ℕ) (u : ι) (l : List ι), l.length = L + 1 → l.head? = some u → IsWalk T l →
      l ∈ walks T L u
  | 0, u, l, hl, hh, _ => by
    match l, hl, hh with
    | [a], _, hh => simp at hh; simp [walks, hh]
  | L + 1, u, l, hl, hh, hw => by
    match l, hl, hh, hw with
    | a :: b :: l', hl, hh, hw =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [walks, mem_biUnion, mem_image]
      refine ⟨b, mem_filter.mpr ⟨mem_univ _, hw.1⟩, b :: l', ?_, rfl⟩
      exact mem_walks_of T L b (b :: l') (by simpa using hl) rfl hw.2

omit [Fintype ι] in
/-- **Every connected set is the range of a short walk from its root.** -/
theorem Grown.exists_walk {T : ParityBoard n ι} {u : ι} {K : Finset ι} (h : Grown T u K) :
    ∃ l : List ι, IsWalk T l ∧ l.head? = some u ∧ l.toFinset = K ∧ l.length + 1 = 2 * K.card := by
  induction h with
  | single => exact ⟨[u], trivial, rfl, by simp, by simp⟩
  | @step K v w _ hw hadj ih =>
    obtain ⟨l, hl, hh, hK, hlen⟩ := ih
    by_cases hv : v ∈ K
    · rw [insert_eq_of_mem hv]
      exact ⟨l, hl, hh, hK, hlen⟩
    · have hwl : w ∈ l := by rw [← List.mem_toFinset, hK]; exact hw
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hwl
      refine ⟨l1 ++ w :: v :: w :: l2, isWalk_splice hadj l1 l2 hl, ?_, ?_, ?_⟩
      · cases l1 <;> simp_all
      · rw [← hK]
        ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, mem_insert]
        tauto
      · rw [card_insert_of_notMem hv]
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega

/-- The connected sets of `k` constraints grown from `u`. -/
noncomputable def grownSets (T : ParityBoard n ι) (u : ι) (k : ℕ) : Finset (Finset ι) := by
  classical
  exact univ.filter fun K : Finset ι => Grown T u K ∧ K.card = k

theorem mem_grownSets {T : ParityBoard n ι} {u : ι} {k : ℕ} {K : Finset ι} :
    K ∈ grownSets T u k ↔ Grown T u K ∧ K.card = k := by
  classical
  unfold grownSets
  convert mem_filter (s := univ) using 1
  simp

/-- **Connected sets are few.** The connected sets of `k` constraints grown from `u` number at
most `D^(2(k-1))`, where `D` bounds the neighbourhoods. -/
theorem card_grown_le (T : ParityBoard n ι) {D : ℕ} (hD : ∀ u, (nbhd T u).card ≤ D) (u : ι)
    (k : ℕ) : (grownSets T u k).card ≤ D ^ (2 * (k - 1)) := by
  classical
  refine le_trans (card_le_card (t := (walks T (2 * (k - 1)) u).image List.toFinset) ?_)
    (card_image_le.trans (card_walks_le T hD (2 * (k - 1)) u))
  intro K hK
  obtain ⟨hKg, hKk⟩ := mem_grownSets.mp hK
  obtain ⟨l, hl, hh, hlK, hlen⟩ := hKg.exists_walk
  have hpos : 0 < K.card := card_pos.mpr ⟨u, hKg.root_mem⟩
  refine mem_image.mpr ⟨l, mem_walks_of T _ u l (by omega) hh hl, hlK⟩

omit [DecidableEq ι] in
/-- Neighbourhoods are small when variables have few readers. -/
theorem card_nbhd_le (T : ParityBoard n ι) [DecidableEq ι] {Δ : ℕ}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ Δ) (u : ι) :
    (nbhd T u).card ≤ 3 * Δ := by
  have hsub : nbhd T u ⊆ (vars T u).biUnion fun p => univ.filter fun v => p ∈ vars T v := by
    intro v hv
    obtain ⟨p, hp⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨p, (mem_inter.mp hp).1, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hp).2⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ p ∈ vars T u, (univ.filter fun v => p ∈ vars T v).card ≤ ∑ _p ∈ vars T u, Δ :=
        sum_le_sum fun p _ => hdeg p
    _ = 3 * Δ := by rw [sum_const, card_vars, smul_eq_mul]

/-! ### Coins, the Harris–Kleitman product, and dense sets -/

section Coins

variable {t : ℕ}

/-- The variables selected by a set of random choices: those whose `t` random choices all landed. A
variable is
selected with probability `2^{-t}`, independently. -/
def sel (c : Finset (Fin n × Fin t)) : Finset (Fin n) := univ.filter fun x => ∀ j, (x, j) ∈ c

theorem sel_mono {c c' : Finset (Fin n × Fin t)} (h : c ⊆ c') : sel c ⊆ sel c' := by
  intro x hx
  simp only [sel, mem_filter, mem_univ, true_and] at hx ⊢
  exact fun j => h (hx j)

/-- A decreasing property of random choice sets gives a lower set. -/
theorem isLowerSet_filter {α : Type*} [Fintype α] [DecidableEq α] (P : Finset α → Prop)
    [DecidablePred P] (hP : ∀ a b : Finset α, b ⊆ a → P a → P b) :
    IsLowerSet (((univ : Finset (Finset α)).filter P : Finset (Finset α)) : Set (Finset α)) := by
  intro a b hba ha
  rw [mem_coe, mem_filter] at ha ⊢
  exact ⟨mem_univ _, hP a b hba ha.2⟩

/-- **Iterated Harris–Kleitman.** Decreasing events are positively correlated: the
probability that all of them hold is at least the product of their probabilities. -/
theorem harris_prod {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]
    (P : κ → Finset α → Prop) [∀ K, DecidablePred (P K)]
    (hP : ∀ K, ∀ a b : Finset α, b ⊆ a → P K a → P K b) (𝒦 : Finset κ) :
    ∏ K ∈ 𝒦, (((univ : Finset (Finset α)).filter (P K)).card : ℝ) / 2 ^ Fintype.card α ≤
      (((univ : Finset (Finset α)).filter fun a => ∀ K ∈ 𝒦, P K a).card : ℝ) /
        2 ^ Fintype.card α := by
  have hN : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  induction 𝒦 using Finset.induction_on with
  | empty =>
    have : ((univ : Finset (Finset α)).filter fun a => ∀ K ∈ (∅ : Finset κ), P K a) = univ := by
      ext a; simp
    rw [prod_empty, this, card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat,
      div_self hN.ne']
  | @insert K 𝒦 hK ih =>
    rw [prod_insert hK]
    have hlow1 := isLowerSet_filter (P K) (hP K)
    have hlow2 := isLowerSet_filter (fun a => ∀ K ∈ 𝒦, P K a)
      (fun a b hba ha K hK => hP K a b hba (ha K hK))
    have hH := hlow1.le_card_inter_finset hlow2
    have heq : (univ.filter (P K)) ∩ (univ.filter fun a => ∀ K ∈ 𝒦, P K a) =
        (univ : Finset (Finset α)).filter fun a => ∀ K' ∈ insert K 𝒦, P K' a := by
      ext a
      simp
    rw [heq] at hH
    have hH' : ((univ.filter (P K)).card : ℝ) * ((univ.filter fun a => ∀ K ∈ 𝒦, P K a).card) ≤
        2 ^ Fintype.card α *
          ((univ : Finset (Finset α)).filter fun a => ∀ K' ∈ insert K 𝒦, P K' a).card := by
      exact_mod_cast hH
    have h0 : (0 : ℝ) ≤ ((univ.filter (P K)).card : ℝ) / 2 ^ Fintype.card α := by positivity
    calc ((univ.filter (P K)).card : ℝ) / 2 ^ Fintype.card α *
          ∏ K ∈ 𝒦, (((univ : Finset (Finset α)).filter (P K)).card : ℝ) / 2 ^ Fintype.card α
        ≤ ((univ.filter (P K)).card : ℝ) / 2 ^ Fintype.card α *
          (((univ : Finset (Finset α)).filter fun a => ∀ K ∈ 𝒦, P K a).card : ℝ) /
            2 ^ Fintype.card α := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ih h0
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hN]
        nlinarith

/-- **Supersets.** A set `B` is contained in exactly `2^{N - |B|}` of the `2^N` subsets. -/
theorem card_supersets {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) :
    ((univ : Finset (Finset α)).filter (B ⊆ ·)).card = 2 ^ (Fintype.card α - B.card) := by
  have h : (univ : Finset (Finset α)).filter (B ⊆ ·) = (Bᶜ).powerset.image (· ∪ B) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hc
      refine ⟨c \ B, fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, sdiff_union_of_subset hc⟩
    · rintro ⟨s, -, rfl⟩
      exact subset_union_right
  rw [h, card_image_of_injOn, card_powerset, card_compl]
  intro s hs s' hs' heq
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hs hs'
  have heq' : s ∪ B = s' ∪ B := heq
  ext x
  constructor
  · intro hx
    have : x ∈ s' ∪ B := heq' ▸ mem_union_left B hx
    rcases mem_union.mp this with h | h
    · exact h
    · exact absurd h (mem_compl.mp (hs hx))
  · intro hx
    have : x ∈ s ∪ B := heq'.symm ▸ mem_union_left B hx
    rcases mem_union.mp this with h | h
    · exact h
    · exact absurd h (mem_compl.mp (hs' hx))

/-- The random choice sets selecting every variable of `Z` number `2^{nt - t |Z|}`. -/
theorem card_sel_supset (Z : Finset (Fin n)) :
    ((univ : Finset (Finset (Fin n × Fin t))).filter fun c => Z ⊆ sel c).card =
      2 ^ (n * t - t * Z.card) := by
  have h : ((univ : Finset (Finset (Fin n × Fin t))).filter fun c => Z ⊆ sel c) =
      (univ : Finset (Finset (Fin n × Fin t))).filter ((Z ×ˢ (univ : Finset (Fin t))) ⊆ ·) := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h p hp
      obtain ⟨hx, -⟩ := mem_product.mp hp
      have := h hx
      simp only [sel, mem_filter, mem_univ, true_and] at this
      exact this p.2
    · intro h x hx
      simp only [sel, mem_filter, mem_univ, true_and]
      exact fun j => h (mem_product.mpr ⟨hx, mem_univ j⟩)
  rw [h, card_supersets, card_product, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm Z.card t]

end Coins

/-! ### Dense connected sets are rare -/

instance (T : ParityBoard n ι) (S : Finset (Fin n)) (c : ℕ) : DecidablePred (Violates T S c) :=
  fun E => by unfold Violates; infer_instance

omit [Fintype ι] [DecidableEq ι] in
/-- **The exponent bound.** For a nonempty set `K` of `k` constraints reading at least `5k/3`
variables, and at least `2k + 1` when `k ≤ 4`, the number `j = |∂K| - ⌊(k-1)/7⌋` of boundary
variables a dense `K` must have selected satisfies `42 j ≥ 45 + 4k`. This is where local
sparsity is used: without it, sets of two or three constraints could have too small a
boundary, and closure-type events would no longer be rarer than selection. -/
theorem exponent_bound (T : ParityBoard n ι) [DecidableEq ι] {K : Finset ι} (hne : K.Nonempty)
    (hG : 5 * K.card ≤ 3 * (K.biUnion (vars T)).card)
    (hLS : K.card ≤ 4 → 2 * K.card + 1 ≤ (K.biUnion (vars T)).card) :
    (K.card - 1) / 7 ≤ (bdry T K).card ∧
      45 + 4 * K.card ≤ 42 * ((bdry T K).card - (K.card - 1) / 7) := by
  have h2 := two_mul_card_biUnion_le T K
  have hpos := hne.card_pos
  generalize K.card = k at *
  generalize (K.biUnion (vars T)).card = v at *
  generalize (bdry T K).card = β at *
  by_cases h9 : k ≤ 9
  · interval_cases k <;> omega
  · omega

omit [Fintype ι] [DecidableEq ι] in
theorem card_bdry_le (T : ParityBoard n ι) [DecidableEq ι] (K : Finset ι) :
    (bdry T K).card ≤ 3 * K.card := by
  have hsub : bdry T K ⊆ K.biUnion (vars T) := by
    intro p hp
    obtain ⟨u, hu⟩ := card_eq_one.mp (mem_filter.mp hp).2
    have : u ∈ K.filter fun u => p ∈ vars T u := by rw [hu]; exact mem_singleton_self u
    exact mem_biUnion.mpr ⟨u, (mem_filter.mp this).1, (mem_filter.mp this).2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  calc ∑ u ∈ K, (vars T u).card = ∑ _u ∈ K, 3 := sum_congr rfl fun u _ => card_vars T u
    _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]

section Dense

variable {t : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- **A dense set is rarely selected (counting form).** -/
theorem card_violates_le (T : ParityBoard n ι) [DecidableEq ι] (K : Finset ι) :
    ((univ : Finset (Finset (Fin n × Fin t))).filter fun c => Violates T (sel c) 7 K).card ≤
      2 ^ (bdry T K).card *
        2 ^ (n * t - t * ((bdry T K).card - (K.card - 1) / 7)) := by
  set j := (bdry T K).card - (K.card - 1) / 7 with hj
  have hsub : ((univ : Finset (Finset (Fin n × Fin t))).filter fun c => Violates T (sel c) 7 K) ⊆
      ((bdry T K).powersetCard j).biUnion fun Z =>
        (univ : Finset (Finset (Fin n × Fin t))).filter fun c => Z ⊆ sel c := by
    intro c hc
    have hv : 7 * (bdry T K \ sel c).card < K.card := (mem_filter.mp hc).2
    have hsplit := card_sdiff_add_card_inter (bdry T K) (sel c)
    have hj' : j ≤ (bdry T K ∩ sel c).card := by omega
    obtain ⟨Z, hZ, hZc⟩ := exists_subset_card_eq hj'
    refine mem_biUnion.mpr ⟨Z, mem_powersetCard.mpr ⟨hZ.trans inter_subset_left, hZc⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, hZ.trans inter_subset_right⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ Z ∈ (bdry T K).powersetCard j,
        ((univ : Finset (Finset (Fin n × Fin t))).filter fun c => Z ⊆ sel c).card
      = ∑ _Z ∈ (bdry T K).powersetCard j, 2 ^ (n * t - t * j) := by
        refine sum_congr rfl fun Z hZ => ?_
        rw [card_sel_supset, (mem_powersetCard.mp hZ).2]
    _ = ((bdry T K).card.choose j) * 2 ^ (n * t - t * j) := by
        rw [sum_const, card_powersetCard, smul_eq_mul]
    _ ≤ 2 ^ (bdry T K).card * 2 ^ (n * t - t * j) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

/-- The probability that the random choices make `K` dense. -/
noncomputable def qDense (T : ParityBoard n ι) (t : ℕ) (K : Finset ι) : ℝ :=
  (((univ : Finset (Finset (Fin n × Fin t))).filter fun c => Violates T (sel c) 7 K).card : ℝ) /
    2 ^ (n * t)

omit [Fintype ι] [DecidableEq ι] in
theorem qDense_nonneg (T : ParityBoard n ι) [DecidableEq ι] (K : Finset ι) : 0 ≤ qDense T t K := by
  unfold qDense; positivity

omit [Fintype ι] in
/-- **A dense set is rarely selected.** With `t = 42 τ` random choices per variable and `θ =
2^{-τ}`,
`P[K dense] ≤ 8^k θ^{45 + 4k}`. -/
theorem qDense_le (T : ParityBoard n ι) {τ : ℕ} {K : Finset ι} (hne : K.Nonempty)
    (hG : 5 * K.card ≤ 3 * (K.biUnion (vars T)).card)
    (hLS : K.card ≤ 4 → 2 * K.card + 1 ≤ (K.biUnion (vars T)).card) :
    qDense T (42 * τ) K ≤ 8 ^ K.card * ((1 / 2 : ℝ) ^ τ) ^ (45 + 4 * K.card) := by
  obtain ⟨hj0, hj⟩ := exponent_bound T hne hG hLS
  set j := (bdry T K).card - (K.card - 1) / 7 with hjdef
  have hbn : (bdry T K).card ≤ n := by
    have := card_le_univ (bdry T K); simpa using this
  have hjn : j ≤ n := by omega
  unfold qDense
  have hc := card_violates_le (t := 42 * τ) T K
  rw [← hjdef] at hc
  have hexp : n * (42 * τ) - 42 * τ * j + 42 * τ * j = n * (42 * τ) := by
    have : 42 * τ * j ≤ n * (42 * τ) := by rw [mul_comm n]; exact Nat.mul_le_mul_left _ hjn
    omega
  have h2pos : (0 : ℝ) < 2 ^ (n * (42 * τ)) := by positivity
  rw [div_le_iff₀ h2pos]
  have hc' : (((univ : Finset (Finset (Fin n × Fin (42 * τ)))).filter
      fun c => Violates T (sel c) 7 K).card : ℝ) ≤
      2 ^ (bdry T K).card * 2 ^ (n * (42 * τ) - 42 * τ * j) := by exact_mod_cast hc
  refine hc'.trans ?_
  have hb3 : (bdry T K).card ≤ 3 * K.card := card_bdry_le T K
  have e1 : (2 : ℝ) ^ (n * (42 * τ)) =
      2 ^ (n * (42 * τ) - 42 * τ * j) * 2 ^ (42 * τ * j) := by
    rw [← pow_add, hexp]
  have e2 : ((1 / 2 : ℝ) ^ τ) ^ (45 + 4 * K.card) * 2 ^ (42 * τ * j) ≥ 1 := by
    rw [← pow_mul, one_div, inv_pow]
    rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have e3 : (2 : ℝ) ^ (bdry T K).card ≤ 8 ^ K.card := by
    calc (2 : ℝ) ^ (bdry T K).card ≤ 2 ^ (3 * K.card) := pow_le_pow_right₀ (by norm_num) hb3
      _ = 8 ^ K.card := by rw [pow_mul]; norm_num
  rw [e1]
  have hA : (0 : ℝ) ≤ 2 ^ (n * (42 * τ) - 42 * τ * j) := by positivity
  calc (2 : ℝ) ^ (bdry T K).card * 2 ^ (n * (42 * τ) - 42 * τ * j)
      ≤ 8 ^ K.card * 2 ^ (n * (42 * τ) - 42 * τ * j) := mul_le_mul_of_nonneg_right e3 hA
    _ ≤ 8 ^ K.card * 2 ^ (n * (42 * τ) - 42 * τ * j) *
          (((1 / 2 : ℝ) ^ τ) ^ (45 + 4 * K.card) * 2 ^ (42 * τ * j)) :=
        le_mul_of_one_le_right (by positivity) e2
    _ = _ := by ring

end Dense

/-! ### Sparse random choice sets are not rare (Harris–Kleitman) -/

/-- The connected sets of at most `R` constraints. -/
noncomputable def connSets (T : ParityBoard n ι) (R : ℕ) : Finset (Finset ι) :=
  univ.biUnion fun u => (Icc 1 R).biUnion (grownSets T u)

theorem mem_connSets_of {T : ParityBoard n ι} {R : ℕ} {u : ι} {K : Finset ι}
    (h : Grown T u K) (hR : K.card ≤ R) : K ∈ connSets T R := by
  have hpos : 1 ≤ K.card := card_pos.mpr ⟨u, h.root_mem⟩
  exact mem_biUnion.mpr ⟨u, mem_univ _, mem_biUnion.mpr ⟨K.card, mem_Icc.mpr ⟨hpos, hR⟩,
    mem_grownSets.mpr ⟨h, rfl⟩⟩⟩

theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have h0 : 0 ≤ ∑ b ∈ g a ∩ s.biUnion g, f b := sum_nonneg fun b _ => hf b
    linarith

/-- **The dense sets have small total probability.** Under the system hypotheses and
`2592 θ⁴ ≤ 1/2` with `θ = 2^{-τ}`, the sum over connected sets of at most `R` constraints of
`P[K dense]` is at most `m θ^45`, where `m` is the number of constraints. -/
theorem sum_qDense_le (T : ParityBoard n ι) {R τ : ℕ}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (hθ : 2592 * ((1 / 2 : ℝ) ^ τ) ^ 4 ≤ 1 / 2) :
    ∑ K ∈ connSets T R, qDense T (42 * τ) K ≤ Fintype.card ι * ((1 / 2 : ℝ) ^ τ) ^ 45 := by
  set θ : ℝ := (1 / 2 : ℝ) ^ τ with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hD : ∀ u, (nbhd T u).card ≤ 18 := fun u => card_nbhd_le T hdeg u
  have h1 := sum_biUnion_le_of_nonneg univ (fun u => (Icc 1 R).biUnion (grownSets T u))
    (qDense T (42 * τ)) (fun K => qDense_nonneg T K)
  refine h1.trans ?_
  have hx : 2592 * θ ^ 4 ≤ 1 / 2 := hθ
  have hper : ∀ u : ι, ∑ K ∈ (Icc 1 R).biUnion (grownSets T u), qDense T (42 * τ) K ≤ θ ^ 45 := by
    intro u
    refine (sum_biUnion_le_of_nonneg _ _ _ fun K => qDense_nonneg T K).trans ?_
    have hk : ∀ k ∈ Icc 1 R, ∑ K ∈ grownSets T u k, qDense T (42 * τ) K ≤
        θ ^ 45 * (2592 * θ ^ 4) ^ k := by
      intro k hk
      obtain ⟨hk1, hkR⟩ := mem_Icc.mp hk
      have hb : ∀ K ∈ grownSets T u k, qDense T (42 * τ) K ≤ 8 ^ k * θ ^ (45 + 4 * k) := by
        intro K hK
        obtain ⟨hKg, hKk⟩ := mem_grownSets.mp hK
        have hne : K.Nonempty := ⟨u, hKg.root_mem⟩
        have := qDense_le T (τ := τ) hne (hG K hne (by omega))
          (fun h4 => hLS K hne h4)
        rwa [hKk] at this
      calc ∑ K ∈ grownSets T u k, qDense T (42 * τ) K
          ≤ ∑ _K ∈ grownSets T u k, 8 ^ k * θ ^ (45 + 4 * k) := sum_le_sum hb
        _ = (grownSets T u k).card * (8 ^ k * θ ^ (45 + 4 * k)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (18 ^ (2 * (k - 1)) : ℕ) * (8 ^ k * θ ^ (45 + 4 * k)) := by
            gcongr
            exact_mod_cast card_grown_le T hD u k
        _ ≤ (324 : ℝ) ^ k * (8 ^ k * θ ^ (45 + 4 * k)) := by
            gcongr
            push_cast
            rw [pow_mul]
            norm_num
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ = θ ^ 45 * (2592 * θ ^ 4) ^ k := by
            rw [show (2592 : ℝ) = 324 * 8 by norm_num, mul_pow, mul_pow, pow_add, pow_mul]
            ring
    refine (sum_le_sum hk).trans ?_
    rw [← mul_sum]
    have hgeo : ∑ k ∈ Icc 1 R, (2592 * θ ^ 4) ^ k ≤ 1 := by
      set x := 2592 * θ ^ 4 with hxdef
      have hx0 : 0 ≤ x := by positivity
      have hsub : Icc 1 R ⊆ range (R + 1) := by
        intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
      calc ∑ k ∈ Icc 1 R, x ^ k = x * ∑ k ∈ Icc 1 R, x ^ (k - 1) := by
            rw [mul_sum]
            refine sum_congr rfl fun k hk => ?_
            obtain ⟨hk1, -⟩ := mem_Icc.mp hk
            rw [← pow_succ']
            congr 1
            omega
        _ ≤ x * ∑ i ∈ range R, x ^ i := by
            gcongr
            rw [show Icc 1 R = (range R).map ⟨(· + 1), add_left_injective 1⟩ by
              ext k; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
              constructor
              · intro h; exact ⟨k - 1, by omega, by omega⟩
              · rintro ⟨i, hi, rfl⟩; omega, sum_map]
            simp
        _ ≤ x * (x ^ 0 / (1 - x)) := by
            gcongr
            have := geom_sum_Ico_le_of_lt_one (x := x) (m := 0) (n := R) hx0 (by linarith)
            rwa [← range_eq_Ico] at this
        _ ≤ 1 := by
            rw [pow_zero]
            rw [mul_one_div, div_le_one (by linarith)]
            linarith
    have h45 : 0 ≤ θ ^ 45 := by positivity
    calc θ ^ 45 * ∑ k ∈ Icc 1 R, (2592 * θ ^ 4) ^ k ≤ θ ^ 45 * 1 :=
          mul_le_mul_of_nonneg_left hgeo h45
      _ = θ ^ 45 := mul_one _
  calc ∑ u, ∑ K ∈ (Icc 1 R).biUnion (grownSets T u), qDense T (42 * τ) K
      ≤ ∑ _u : ι, θ ^ 45 := sum_le_sum fun u _ => hper u
    _ = Fintype.card ι * θ ^ 45 := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- `1 - q ≥ e^{-2q}` for `0 ≤ q ≤ 1/2`. -/
theorem exp_neg_two_mul_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) : Real.exp (-(2 * q)) ≤ 1 - q := by
  have h := Real.add_one_le_exp (2 * q)
  have hpos : 0 < Real.exp (2 * q) := Real.exp_pos _
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
  nlinarith

/-- The sparse random choice sets: no connected set of at most `R` constraints is dense. -/
noncomputable def sparseCoins (T : ParityBoard n ι) (R t : ℕ) : Finset (Finset (Fin n × Fin t)) :=
  univ.filter fun c => ∀ K ∈ connSets T R, ¬ Violates T (sel c) 7 K

/-- **Sparse random choice sets are not rare** (Harris–Kleitman). Their proportion is at least
`exp(-2 m θ^45)`. -/
theorem sparseCoins_ge (T : ParityBoard n ι) {R τ : ℕ}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hG : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hLS : LocallySparse T 4) (hθ : 2592 * ((1 / 2 : ℝ) ^ τ) ^ 4 ≤ 1 / 2) :
    Real.exp (-(2 * (Fintype.card ι * ((1 / 2 : ℝ) ^ τ) ^ 45))) ≤
      ((sparseCoins T R (42 * τ)).card : ℝ) / 2 ^ (n * (42 * τ)) := by
  set θ : ℝ := (1 / 2 : ℝ) ^ τ with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcardα : Fintype.card (Fin n × Fin (42 * τ)) = n * (42 * τ) := by simp
  have hH := harris_prod (α := Fin n × Fin (42 * τ)) (fun K c => ¬ Violates T (sel c) 7 K)
    (fun K a b hba ha hv => ha (by
      unfold Violates at hv ⊢
      have : (bdry T K \ sel a).card ≤ (bdry T K \ sel b).card :=
        card_le_card (sdiff_subset_sdiff le_rfl (sel_mono hba))
      calc 7 * (bdry T K \ sel a).card ≤ 7 * (bdry T K \ sel b).card :=
            Nat.mul_le_mul_left _ this
        _ < K.card := hv)) (connSets T R)
  rw [hcardα] at hH
  have hfac : ∀ K ∈ connSets T R,
      Real.exp (-(2 * qDense T (42 * τ) K)) ≤
        (((univ : Finset (Finset (Fin n × Fin (42 * τ)))).filter
          fun c => ¬ Violates T (sel c) 7 K).card : ℝ) / 2 ^ (n * (42 * τ)) := by
    intro K hK
    have hsplit := card_filter_add_card_filter_not
      (s := (univ : Finset (Finset (Fin n × Fin (42 * τ))))) (fun c => Violates T (sel c) 7 K)
    rw [card_univ, Fintype.card_finset, hcardα] at hsplit
    have hq : (((univ : Finset (Finset (Fin n × Fin (42 * τ)))).filter
        fun c => ¬ Violates T (sel c) 7 K).card : ℝ) / 2 ^ (n * (42 * τ)) =
        1 - qDense T (42 * τ) K := by
      unfold qDense
      have h2 : (0 : ℝ) < 2 ^ (n * (42 * τ)) := by positivity
      field_simp
      have : ((((univ : Finset (Finset (Fin n × Fin (42 * τ)))).filter
          fun c => Violates T (sel c) 7 K).card : ℕ) : ℝ) +
          (((univ : Finset (Finset (Fin n × Fin (42 * τ)))).filter
            fun c => ¬ Violates T (sel c) 7 K).card : ℕ) = ((2 ^ (n * (42 * τ)) : ℕ) : ℝ) := by
        exact_mod_cast hsplit
      push_cast at this
      linarith
    rw [hq]
    refine exp_neg_two_mul_le (qDense_nonneg T K) ?_
    obtain ⟨u, -, hu⟩ := mem_biUnion.mp hK
    obtain ⟨k, hk, hKk⟩ := mem_biUnion.mp hu
    obtain ⟨hKg, hKc⟩ := mem_grownSets.mp hKk
    obtain ⟨hk1, hkR⟩ := mem_Icc.mp hk
    have hne : K.Nonempty := ⟨u, hKg.root_mem⟩
    have hb := qDense_le T (τ := τ) hne (hG K hne (by omega)) (fun h4 => hLS K hne h4)
    rw [← hθdef] at hb
    refine hb.trans ?_
    have hx : 8 * θ ^ 4 ≤ 1 / 2 := by nlinarith [pow_nonneg hθ0 4]
    calc (8 : ℝ) ^ K.card * θ ^ (45 + 4 * K.card) = θ ^ 45 * (8 * θ ^ 4) ^ K.card := by
          rw [mul_pow, pow_add, pow_mul]; ring
      _ ≤ 1 * (1 / 2) ^ K.card := by
          gcongr
          · exact pow_le_one₀ hθ0 hθ1
      _ ≤ 1 / 2 := by
          rw [one_mul]
          calc (1 / 2 : ℝ) ^ K.card ≤ (1 / 2) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 2 := pow_one _
  have hsum := sum_qDense_le T hdeg hG hLS hθ
  rw [← hθdef] at hsum
  calc Real.exp (-(2 * (Fintype.card ι * θ ^ 45)))
      ≤ Real.exp (-(2 * ∑ K ∈ connSets T R, qDense T (42 * τ) K)) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = ∏ K ∈ connSets T R, Real.exp (-(2 * qDense T (42 * τ) K)) := by
        rw [← Real.exp_sum]; congr 1; rw [mul_sum, ← sum_neg_distrib]
    _ ≤ ∏ K ∈ connSets T R, (((univ : Finset (Finset (Fin n × Fin (42 * τ)))).filter
          fun c => ¬ Violates T (sel c) 7 K).card : ℝ) / 2 ^ (n * (42 * τ)) :=
        prod_le_prod (fun K _ => (Real.exp_pos _).le) hfac
    _ ≤ _ := le_of_le_of_eq hH (by
        congr 3
        unfold sparseCoins
        ext c
        simp)

/-! ### The restrictions, safety, and spread -/

section Spread

variable {t : ℕ}

/-- **The restriction of a random choice set and a value vector**: the selected variables, set to
their
values. -/
def rpat (c : Finset (Fin n × Fin t)) (v : Fin n → Bool) : Pattern n where
  fixed := (sel c).image fun x => (x, v x)
  consistent := by
    intro i ⟨h1, h2⟩
    obtain ⟨x, -, hx⟩ := mem_image.mp h1
    obtain ⟨y, -, hy⟩ := mem_image.mp h2
    simp only [Prod.mk.injEq] at hx hy
    obtain ⟨rfl, h1'⟩ := hx
    obtain ⟨rfl, h2'⟩ := hy
    rw [h1'] at h2'
    exact Bool.noConfusion h2'

theorem support_rpat (c : Finset (Fin n × Fin t)) (v : Fin n → Bool) :
    (rpat c v).support = sel c := by
  ext x
  rw [Pattern.mem_support_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hb
    simp only [Prod.mk.injEq] at hxy
    exact hxy.1 ▸ hy
  · intro hx
    exact ⟨v x, mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- **Safety.** On sparse random choices, every restriction is a relative expander. -/
theorem relExpander_rpat (T : ParityBoard n ι) {R : ℕ} {c : Finset (Fin n × Fin t)}
    (hc : c ∈ sparseCoins T R t) (v : Fin n → Bool) : RelExpander T (rpat c v) R 7 := by
  refine relExpander_of_noGrownViolator T _ fun u K hK hKR => ?_
  rw [support_rpat]
  exact (mem_filter.mp hc).2 K (mem_connSets_of hK hKR)

/-- The width of a pattern is the number of variables it fixes. -/
theorem width_eq_card_support (A : Pattern n) : A.width = A.support.card := by
  unfold Pattern.width Pattern.support
  refine (card_image_of_injOn ?_).symm
  rintro ⟨i, b⟩ hib ⟨j, b'⟩ hjb' (hij : i = j)
  subst hij
  have := A.consistent i
  cases b <;> cases b' <;> simp_all

/-- **Few value vectors are compatible with a face.** -/
theorem card_compat_le (c : Finset (Fin n × Fin t)) (A : Pattern n) :
    ((univ : Finset (Fin n → Bool)).filter fun v => Compat (rpat c v) A).card ≤
      2 ^ (n - (A.support ∩ sel c).card) := by
  classical
  set Y := A.support ∩ sel c with hY
  let allowed : Fin n → Finset Bool := fun x =>
    if x ∈ Y then {decide ((x, true) ∈ A.fixed)} else univ
  have hsub : ((univ : Finset (Fin n → Bool)).filter fun v => Compat (rpat c v) A) ⊆
      Fintype.piFinset allowed := by
    intro v hv
    have hc := (mem_filter.mp hv).2
    rw [Fintype.mem_piFinset]
    intro x
    simp only [allowed]
    split_ifs with hx
    · obtain ⟨hxA, hxS⟩ := mem_inter.mp hx
      obtain ⟨b, hb⟩ := (Pattern.mem_support_iff A x).mp hxA
      have hcx := hc (x, b) hb
      have hvx : v x = b := by
        by_contra hne
        apply hcx
        refine mem_image.mpr ⟨x, hxS, ?_⟩
        cases b <;> cases h : v x <;> simp_all
      rw [mem_singleton, hvx]
      cases b
      · have : (x, true) ∉ A.fixed := fun h => A.consistent x ⟨h, hb⟩
        simp [this]
      · simp [hb]
    · exact mem_univ _
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [allowed, apply_ite card, card_singleton, card_univ, Fintype.card_bool]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have : (univ.filter fun x => x ∉ Y) = Yᶜ := by ext; simp
  rw [this, card_compl, Fintype.card_fin]

/-- The random choice sets, as functions from variables to random choice subsets. -/
def coinEquiv : (Fin n → Finset (Fin t)) ≃ Finset (Fin n × Fin t) where
  toFun χ := univ.filter fun p => p.2 ∈ χ p.1
  invFun c := fun x => univ.filter fun j => (x, j) ∈ c
  left_inv χ := by ext x j; simp
  right_inv c := by ext ⟨x, j⟩; simp

theorem sel_coinEquiv (χ : Fin n → Finset (Fin t)) :
    sel (coinEquiv χ) = univ.filter fun x => χ x = univ := by
  ext x
  simp [sel, coinEquiv, eq_univ_iff_forall]

/-- **The selection sum.** `∑_c 2^{-|X ∩ sel c|} = 2^{nt} (1 - 2^{-(t+1)})^{|X|}`. -/
theorem sum_half_pow_sel (X : Finset (Fin n)) :
    ∑ c : Finset (Fin n × Fin t), (1 / 2 : ℝ) ^ (X ∩ sel c).card =
      ((2 : ℝ) ^ t) ^ n * (1 - (1 / 2 : ℝ) ^ (t + 1)) ^ X.card := by
  classical
  rw [← Fintype.sum_equiv coinEquiv (fun χ => (1 / 2 : ℝ) ^ (X ∩ sel (coinEquiv χ)).card) _
    (fun _ => rfl)]
  have hterm : ∀ χ : Fin n → Finset (Fin t), (1 / 2 : ℝ) ^ (X ∩ sel (coinEquiv χ)).card =
      ∏ x, (if x ∈ X ∧ χ x = univ then (1 / 2 : ℝ) else 1) := by
    intro χ
    rw [prod_ite, prod_const, prod_const_one, mul_one, sel_coinEquiv]
    congr 1
    congr 1
    ext x
    simp
  simp_rw [hterm]
  rw [← Fintype.piFinset_univ,
    sum_prod_piFinset univ (fun x s => if x ∈ X ∧ s = univ then (1 / 2 : ℝ) else 1)]
  have hfac : ∀ x : Fin n, ∑ s : Finset (Fin t), (if x ∈ X ∧ s = univ then (1 / 2 : ℝ) else 1) =
      (2 : ℝ) ^ t * (if x ∈ X then 1 - (1 / 2 : ℝ) ^ (t + 1) else 1) := by
    intro x
    by_cases hx : x ∈ X
    · simp only [hx, true_and, if_true]
      have : ∑ s : Finset (Fin t), (if s = univ then (1 / 2 : ℝ) else 1) =
          ∑ s : Finset (Fin t), (1 : ℝ) - 1 / 2 := by
        rw [← sum_erase_add _ _ (mem_univ univ), if_pos rfl,
          ← sum_erase_add (univ : Finset (Finset (Fin t))) (fun _ => (1 : ℝ)) (mem_univ univ)]
        rw [sum_congr rfl fun s hs => if_neg (ne_of_mem_erase hs)]
        ring
      rw [this, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [pow_succ]
      have h : (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
      linear_combination (1 / 2 : ℝ) * h
    · simp [hx, Fintype.card_finset]
  simp_rw [hfac]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite, prod_const,
    prod_const_one, mul_one]
  congr 2
  simp

end Spread

/-! ### Safe restrictions exist -/

/-! ### The unconditional SPR⁻ size lower bound -/

theorem theta_four_le {τ : ℕ} (hτ : 4 ≤ τ) : 2592 * ((1 / 2 : ℝ) ^ τ) ^ 4 ≤ 1 / 2 := by
  rw [← pow_mul]
  have : (1 / 2 : ℝ) ^ (τ * 4) ≤ (1 / 2) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h16 : (1 / 2 : ℝ) ^ 16 = 1 / 65536 := by norm_num
  rw [h16] at this
  linarith

end XorRigidity

end Redundancy
