import Redundancy.Foundations.RigidFamilyProof
import Redundancy.Xor.Expansion
import Redundancy.Foundations.WitnessImage

/-!
# The random 3-XOR model

Six independent uniform partitions of `3N` variables into triples, the deletion of one triple from
each minimal short configuration, and the kept system. This is the model of Theorem 1.
-/

/-! ## The layered model

A *sample* is a list of six permutations `π₀, …, π₅` of the `n = 3N`
variables. Layer `ℓ` cuts the slots `0, …, n − 1` into the `N` consecutive triples
`(t, 0), (t, 1), (t, 2)` and sends slot `(t, c)` to variable `π_ℓ (t, c)`. So every layer is a
uniform partition of the variables into triples, and the *positions* `(ℓ, t)` form a
`3`-uniform hypergraph in which every variable lies in exactly one position of each layer:
degree exactly six, `m = 6N = 2n` positions, no position reading a variable twice, and **no
offsets, shuffles or classes** (unlike ).

* **Short configurations** (`Short`): `1 ≤ j ≤ 4` positions reading at most `2j` variables.
  One position of each inclusion-minimal one is deleted (`deleted`, a choice inside the
  configuration). This is done for an arbitrary family `V : ι → Finset α`, so the facts
  (`not_short_of_disjoint`, `dense_union_of_deleted`, `card_deleted_le_short`) are generic.
* **The kept system** (`keptBoard ω χ`): the kept positions with charges `χ`; it is locally
  sparse at four for every sample (`keptBoard_locallySparse`), every variable is read by at
  most six kept positions (`card_readers_le_six`), and if no configuration of at most eight
  positions has excess (reads at most `2j − 1` variables), every variable keeps at least five
  readers (`five_le_card_readers`).
* **Renaming** (`reindex`) keeps every property used by `TKBoardFamily`
  (`trivialKernel_reindex`, `hasUniqueNbr_reindex`, `oddDependency_reindex`, …).

Nothing in this file is probabilistic; the counting is . -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

/-! ### Short configurations and deletion, for any family of sets -/

section Generic

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (V : ι → Finset α)

/-- **A short configuration**: `1 ≤ j ≤ 4` positions reading at most `2j` points. -/
def Short (E : Finset ι) : Prop :=
  E.Nonempty ∧ E.card ≤ 4 ∧ (E.biUnion V).card ≤ 2 * E.card

/-- An inclusion-minimal short configuration. -/
def MinShort (E : Finset ι) : Prop :=
  Short V E ∧ ∀ E' ⊂ E, ¬ Short V E'

/-- **The deleted positions**: one chosen position of each minimal short configuration. -/
noncomputable def deleted : Finset ι := by
  classical exact univ.filter fun k =>
    ∃ E : Finset ι, ∃ h : E.Nonempty, MinShort V E ∧ h.choose = k

variable {V}

omit [DecidableEq ι] in
theorem mem_deleted {k : ι} :
    k ∈ deleted V ↔ ∃ E : Finset ι, ∃ h : E.Nonempty, MinShort V E ∧ h.choose = k := by
  classical
  simp [deleted]

omit [Fintype ι] [DecidableEq ι] in
theorem exists_minShort {E : Finset ι} (hE : Short V E) : ∃ E0 ⊆ E, MinShort V E0 := by
  classical
  obtain ⟨E0, hE0, hmin⟩ := Finset.exists_min_image (E.powerset.filter (Short V)) Finset.card
    ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self E, hE⟩⟩
  obtain ⟨hsub, hs⟩ := Finset.mem_filter.mp hE0
  refine ⟨E0, Finset.mem_powerset.mp hsub, hs, fun E' hE' hs' => ?_⟩
  have := hmin E' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (hE'.subset.trans (Finset.mem_powerset.mp hsub)), hs'⟩)
  exact absurd (Finset.card_lt_card hE') (not_lt.mpr this)

omit [DecidableEq ι] in
/-- **No short configuration survives the deletion.** -/
theorem not_short_of_disjoint {E : Finset ι} (hE : ∀ k ∈ E, k ∉ deleted V) : ¬ Short V E := by
  intro hs
  obtain ⟨E0, hsub, hmin⟩ := exists_minShort hs
  have hne := hmin.1.1
  exact hE _ (hsub hne.choose_spec) (mem_deleted.mpr ⟨E0, hne, hmin, rfl⟩)

/-- **Two deleted positions through one point give a configuration with excess.** If two
different deleted positions read `p`, the union of their minimal short configurations has
`1 ≤ j ≤ 8` positions reading at most `2j − 1` points. -/
theorem dense_union_of_deleted {p : α} {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (h₁ : k₁ ∈ deleted V)
    (h₂ : k₂ ∈ deleted V) (hp₁ : p ∈ V k₁) (hp₂ : p ∈ V k₂) :
    ∃ F : Finset ι, 1 ≤ F.card ∧ F.card ≤ 8 ∧ (F.biUnion V).card + 1 ≤ 2 * F.card := by
  classical
  obtain ⟨E₁, hn₁, hm₁, rfl⟩ := mem_deleted.mp h₁
  obtain ⟨E₂, hn₂, hm₂, rfl⟩ := mem_deleted.mp h₂
  obtain ⟨-, h41, hs1⟩ := hm₁.1
  obtain ⟨-, h42, hs2⟩ := hm₂.1
  set W : Finset ι → Finset α := fun E => E.biUnion V
  have hVu : W (E₁ ∪ E₂) = W E₁ ∪ W E₂ := Finset.union_biUnion
  have hcV := Finset.card_union_add_card_inter (W E₁) (W E₂)
  have hcE := Finset.card_union_add_card_inter E₁ E₂
  have hinter : 2 * (E₁ ∩ E₂).card + 1 ≤ (W E₁ ∩ W E₂).card := by
    rcases (E₁ ∩ E₂).eq_empty_or_nonempty with h0 | hI
    · rw [h0, Finset.card_empty]
      exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨_, hn₁.choose_spec, hp₁⟩,
          Finset.mem_biUnion.mpr ⟨_, hn₂.choose_spec, hp₂⟩⟩⟩
    · have hssub : E₁ ∩ E₂ ⊂ E₁ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => ?_⟩
        have hsub : E₁ ⊆ E₂ := heq ▸ Finset.inter_subset_right
        rcases hsub.eq_or_ssubset with h | h
        · subst h; exact hne rfl
        · exact hm₂.2 E₁ h hm₁.1
      have hns := hm₁.2 _ hssub
      have hcard : (E₁ ∩ E₂).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans h41
      have hlt : 2 * (E₁ ∩ E₂).card < (W (E₁ ∩ E₂)).card := by
        by_contra hle
        exact hns ⟨hI, hcard, not_lt.mp hle⟩
      have hsubV : W (E₁ ∩ E₂) ⊆ W E₁ ∩ W E₂ := Finset.subset_inter
        (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left)
        (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right)
      have := Finset.card_le_card hsubV
      omega
  have hpos : 1 ≤ E₁.card := Finset.card_pos.mpr hn₁
  refine ⟨E₁ ∪ E₂, Finset.card_pos.mpr (hn₁.mono Finset.subset_union_left), by omega, ?_⟩
  show (W (E₁ ∪ E₂)).card + 1 ≤ _
  rw [hVu]
  change (W E₁).card ≤ 2 * E₁.card at hs1
  change (W E₂).card ≤ 2 * E₂.card at hs2
  omega

omit [DecidableEq ι] in
open Classical in
/-- The deleted positions are at most the short configurations. -/
theorem card_deleted_le_short :
    (deleted V).card ≤ ((univ : Finset ι).powerset.filter (Short V)).card := by
  classical
  rcases (deleted V).eq_empty_or_nonempty with h0 | ⟨k0, -⟩
  · rw [h0, Finset.card_empty]; exact Nat.zero_le _
  have hsurj : Set.SurjOn (fun E : Finset ι => if h : E.Nonempty then h.choose else k0)
      ((univ : Finset ι).powerset.filter (Short V)) (deleted V) := by
    intro k hk
    obtain ⟨E, hne, hmin, rfl⟩ := mem_deleted.mp (Finset.mem_coe.mp hk)
    refine ⟨E, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hmin.1⟩), ?_⟩
    simp only [dif_pos hne]
  exact Finset.card_le_card_of_surjOn _ hsurj

end Generic

/-! ### The layered sample -/

variable {N : ℕ}

/-- **A sample**: six permutations of the `N * 3` variables (one per layer). -/
abbrev Sample (N : ℕ) := Fin 6 → Equiv.Perm (Fin (N * 3))

/-- **A position**: a layer and a triple of that layer. -/
abbrev Pos (N : ℕ) := Fin 6 × Fin N

/-- Slot `(t, c)` of a layer, as a point of `Fin (N * 3)`. -/
def slot (t : Fin N) (c : Fin 3) : Fin (N * 3) := finProdFinEquiv (t, c)

theorem slot_injective : Function.Injective fun p : Fin N × Fin 3 => slot p.1 p.2 :=
  finProdFinEquiv.injective

theorem slot_inj {t t' : Fin N} {c c' : Fin 3} : slot t c = slot t' c' ↔ t = t' ∧ c = c' := by
  constructor
  · intro h
    have := slot_injective (N := N) (a₁ := (t, c)) (a₂ := (t', c')) h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Every point is a slot. -/
theorem exists_slot (x : Fin (N * 3)) : ∃ t c, slot t c = x :=
  ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, by
    show finProdFinEquiv ((finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2) = x
    rw [Prod.mk.eta]; exact Equiv.apply_symm_apply _ _⟩

/-- The variable at corner `c` of position `k`. -/
def sw (ω : Sample N) (k : Pos N) (c : Fin 3) : Fin (N * 3) := ω k.1 (slot k.2 c)

theorem sw_inj {ω : Sample N} {k : Pos N} {c c' : Fin 3} : sw ω k c = sw ω k c' ↔ c = c' := by
  unfold sw
  rw [(ω k.1).injective.eq_iff, slot_inj]
  simp

/-- The three variables of a position. -/
def rv (ω : Sample N) (k : Pos N) : Finset (Fin (N * 3)) := {sw ω k 0, sw ω k 1, sw ω k 2}

theorem mem_rv {ω : Sample N} {k : Pos N} {p : Fin (N * 3)} :
    p ∈ rv ω k ↔ ∃ c, sw ω k c = p := by
  simp only [rv, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h) <;> exact ⟨_, h.symm⟩
  · rintro ⟨c, rfl⟩
    fin_cases c <;> simp

theorem card_rv (ω : Sample N) (k : Pos N) : (rv ω k).card = 3 := by
  have h01 : sw ω k 0 ≠ sw ω k 1 := fun h => absurd (sw_inj.mp h) (by decide)
  have h02 : sw ω k 0 ≠ sw ω k 2 := fun h => absurd (sw_inj.mp h) (by decide)
  have h12 : sw ω k 1 ≠ sw ω k 2 := fun h => absurd (sw_inj.mp h) (by decide)
  simp [rv, h01, h02, h12]

/-- The corners of `k` at variables of `S` correspond to `rv ω k ∩ S`. -/
theorem card_rv_inter (ω : Sample N) (k : Pos N) (S : Finset (Fin (N * 3))) :
    (rv ω k ∩ S).card = (univ.filter fun c : Fin 3 => sw ω k c ∈ S).card := by
  symm
  refine Finset.card_bij (fun c _ => sw ω k c) (fun c hc => ?_) (fun c _ c' _ h => sw_inj.mp h)
    (fun p hp => ?_)
  · exact Finset.mem_inter.mpr ⟨mem_rv.mpr ⟨c, rfl⟩, (Finset.mem_filter.mp hc).2⟩
  · obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
    obtain ⟨c, rfl⟩ := mem_rv.mp hp1
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩, rfl⟩

/-- The triple of layer `ℓ` holding variable `p`. -/
def tri (ω : Sample N) (ℓ : Fin 6) (p : Fin (N * 3)) : Fin N :=
  (finProdFinEquiv.symm ((ω ℓ).symm p)).1

theorem mem_rv_iff_tri {ω : Sample N} {ℓ : Fin 6} {t : Fin N} {p : Fin (N * 3)} :
    p ∈ rv ω (ℓ, t) ↔ t = tri ω ℓ p := by
  rw [mem_rv]
  constructor
  · rintro ⟨c, rfl⟩
    simp [tri, sw, slot]
  · rintro rfl
    refine ⟨(finProdFinEquiv.symm ((ω ℓ).symm p)).2, ?_⟩
    show ω ℓ (finProdFinEquiv ((finProdFinEquiv.symm ((ω ℓ).symm p)).1,
      (finProdFinEquiv.symm ((ω ℓ).symm p)).2)) = p
    rw [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Exactly six positions read each variable**, one per layer. -/
theorem readers_eq (ω : Sample N) (p : Fin (N * 3)) :
    (univ.filter fun k : Pos N => p ∈ rv ω k) = univ.image fun ℓ => (ℓ, tri ω ℓ p) := by
  ext ⟨ℓ, t⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
  rw [mem_rv_iff_tri]
  constructor
  · rintro rfl; exact ⟨ℓ, rfl, rfl⟩
  · rintro ⟨ℓ', rfl, rfl⟩; rfl

theorem card_readers (ω : Sample N) (p : Fin (N * 3)) :
    (univ.filter fun k : Pos N => p ∈ rv ω k).card = 6 := by
  rw [readers_eq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  simp

/-! ### The kept system -/

/-- The kept positions. -/
abbrev Kept (ω : Sample N) : Type := {k : Pos N // k ∉ deleted (rv ω)}

/-- **The kept system** of a sample, with charges `χ`. -/
def keptBoard (ω : Sample N) (χ : Kept ω → Bool) : ParityBoard (N * 3) (Kept ω) where
  i u := sw ω u.1 0
  j u := sw ω u.1 1
  k u := sw ω u.1 2
  hij _ := fun h => absurd (sw_inj.mp h) (by decide)
  hik _ := fun h => absurd (sw_inj.mp h) (by decide)
  hjk _ := fun h => absurd (sw_inj.mp h) (by decide)
  charge := χ

theorem vars_keptBoard (ω : Sample N) (χ : Kept ω → Bool) (u : Kept ω) :
    vars (keptBoard ω χ) u = rv ω u.1 := rfl

theorem biUnion_kept (ω : Sample N) (χ : Kept ω → Bool) (E : Finset (Kept ω)) :
    E.biUnion (vars (keptBoard ω χ)) =
      (E.map (Function.Embedding.subtype _)).biUnion (rv ω) := by
  ext p; simp [vars_keptBoard]

/-- **The kept system is locally sparse at four**, for every sample. -/
theorem keptBoard_locallySparse (ω : Sample N) (χ : Kept ω → Bool) :
    LocallySparse (keptBoard ω χ) 4 := by
  intro E hE hc
  by_contra hlt
  push Not at hlt
  refine not_short_of_disjoint (V := rv ω) (E := E.map (Function.Embedding.subtype _)) ?_
    ⟨hE.map, by rwa [Finset.card_map], ?_⟩
  · intro k hk
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hk
    exact u.2
  · rw [Finset.card_map, ← biUnion_kept ω χ]
    omega

theorem readers_kept_eq (ω : Sample N) (χ : Kept ω → Bool) (p : Fin (N * 3)) :
    ((univ.filter fun u : Kept ω => p ∈ vars (keptBoard ω χ) u).map
      (Function.Embedding.subtype _)) =
      (univ.filter fun k : Pos N => p ∈ rv ω k).filter fun k => k ∉ deleted (rv ω) := by
  ext k
  rw [Finset.mem_map, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, u.2⟩
  · rintro ⟨⟨-, hk⟩, hd⟩
    exact ⟨⟨k, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

/-- **Every variable is read by at most six kept positions.** -/
theorem card_readers_le_six (ω : Sample N) (χ : Kept ω → Bool) (p : Fin (N * 3)) :
    (univ.filter fun u : Kept ω => p ∈ vars (keptBoard ω χ) u).card ≤ 6 := by
  rw [← Finset.card_map (Function.Embedding.subtype _), readers_kept_eq]
  exact (Finset.card_filter_le _ _).trans (card_readers ω p).le

/-- No configuration of at most eight positions has excess. -/
def NoExcess (ω : Sample N) : Prop :=
  ∀ F : Finset (Pos N), 1 ≤ F.card → F.card ≤ 8 → 2 * F.card ≤ (F.biUnion (rv ω)).card

/-- **Five kept readers per variable.** Without excess, two deleted positions never share a
variable (`dense_union_of_deleted`), so at most one of the six readers of a variable is deleted. -/
theorem five_le_card_readers {ω : Sample N} (h : NoExcess ω) (χ : Kept ω → Bool)
    (p : Fin (N * 3)) :
    5 ≤ (univ.filter fun u : Kept ω => p ∈ vars (keptBoard ω χ) u).card := by
  classical
  rw [← Finset.card_map (Function.Embedding.subtype _), readers_kept_eq]
  set R := univ.filter fun k : Pos N => p ∈ rv ω k
  have hdel : (R.filter fun k => k ∈ deleted (rv ω)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k hk k' hk' => ?_
    by_contra hne
    obtain ⟨hkR, hkd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk'R, hk'd⟩ := Finset.mem_filter.mp hk'
    obtain ⟨F, hF1, hF8, hFd⟩ := dense_union_of_deleted hne hkd hk'd
      (Finset.mem_filter.mp hkR).2 (Finset.mem_filter.mp hk'R).2
    have := h F hF1 hF8
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := R) (fun k => k ∈ deleted (rv ω))
  have h6 : R.card = 6 := card_readers ω p
  omega

end RandomXor

/-! ### Renaming keeps every property of `TKBoardFamily` -/

namespace NearAutomorphism

open Finset

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem trivialKernel_reindex {T : ParityBoard n ι} (e : κ ≃ ι) (h : TrivialKernel T) :
    TrivialKernel (reindex T e) := by
  intro S hS
  obtain ⟨u, hu⟩ := h S hS
  exact ⟨e.symm u, by rw [vars_reindex, Equiv.apply_symm_apply]; exact hu⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem hasUniqueNbr_reindex {T : ParityBoard n ι} (e : κ ≃ ι) {s : ℕ}
    (h : XorExpansion.HasUniqueNbr T s) : XorExpansion.HasUniqueNbr (reindex T e) s := by
  intro D hD hc
  obtain ⟨u, hu⟩ := h D hD hc
  exact ⟨e.symm u, by rw [vars_reindex, Equiv.apply_symm_apply]; exact hu⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem biUnion_reindex (T : ParityBoard n ι) (e : κ ≃ ι) (E : Finset κ) :
    E.biUnion (vars (reindex T e)) = (E.map e.toEmbedding).biUnion (vars T) := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_map_equiv, vars_reindex]
  exact ⟨fun ⟨a, ha, hp⟩ => ⟨e a, by simpa using ha, hp⟩,
    fun ⟨a, ha, hp⟩ => ⟨e.symm a, ha, by simpa using hp⟩⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem expansion_reindex {T : ParityBoard n ι} (e : κ ≃ ι) {R : ℕ}
    (h : ∀ E : Finset ι, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion (vars T)).card) :
    ∀ E : Finset κ, E.Nonempty → E.card ≤ R →
      5 * E.card ≤ 3 * (E.biUnion (vars (reindex T e))).card := by
  intro E hE hc
  have := h (E.map e.toEmbedding) hE.map (by rwa [Finset.card_map])
  rwa [Finset.card_map, ← biUnion_reindex] at this

omit [DecidableEq ι] [DecidableEq κ] in
theorem readers_reindex (T : ParityBoard n ι) (e : κ ≃ ι) (p : Fin n) :
    (univ.filter fun u : κ => p ∈ vars (reindex T e) u).card =
      (univ.filter fun u : ι => p ∈ vars T u).card := by
  refine Finset.card_bij (fun u _ => e u) (fun u hu => ?_) (fun u _ u' _ h => e.injective h)
    (fun w hw => ⟨e.symm w, ?_, by simp⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [vars_reindex, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem oddDependency_reindex {T : ParityBoard n ι} (e : κ ≃ ι) {D : Finset ι}
    (h : OddDependency T D) : OddDependency (reindex T e) (D.map e.symm.toEmbedding) := by
  classical
  have key : ∀ P : ι → Prop, [DecidablePred P] →
      ((D.map e.symm.toEmbedding).filter fun w => P (e w)).card = (D.filter P).card := by
    intro P _
    rw [← Finset.card_map e.toEmbedding]
    congr 1
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ⟨⟨b, hb, rfl⟩, ha⟩, rfl⟩
      simp only [Equiv.apply_symm_apply] at ha ⊢
      exact ⟨hb, ha⟩
    · rintro ⟨hw, hP⟩
      exact ⟨e.symm w, ⟨⟨w, hw, rfl⟩, by simpa using hP⟩, by simp⟩
  refine ⟨fun p => ?_, ?_⟩
  · convert h.1 p using 1
    exact key (fun w => p ∈ vars T w)
  · convert h.2 using 1
    exact key (fun w => T.charge w = false)

end NearAutomorphism

end Redundancy
