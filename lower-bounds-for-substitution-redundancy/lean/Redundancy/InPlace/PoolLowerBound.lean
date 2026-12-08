import Redundancy.InPlace.RatSimulation

/-!
# Sieve steps between slices of a corner

Subsumption and merge steps between the slices of a corner, used to bound the size of the pool.
Serves
the supporting statement `PoolLowerBound` on the pool of in-place extended resolution (not in
the paper).
-/

/-! ## Fixed base, no leapfrog: a resolution lower bound for any number of redefinitions

* `Tied O s base G D I k`: an in-place ER run (`Tied.erLive`: it is an `ERLive univ` run with
  the same `k`) with a ledger. `O` is the set of base names. `D z = some (a, b, g)` records the
  current definition `z ↔ g(a, b)` of the name `z`. `I` is a set of names that contains every
  input of a recorded definition. The rules:
  - a sieve step and an erasure are unrestricted (any face may be erased, the faces of a
    definition too, so a defined name may be loose);
  - `define z a b g`: `z ∉ O` (**fixed base**), no present face reads `z`, `z` has no recorded
    definition, **no recorded definition reads `z`** (no leapfrog), and `|I ∪ {a, b}| ≤ s`;
  - `retire z` (free): forget the definition of `z` when no present face reads `z` and no
    recorded definition reads `z`;
  - `drop i` (free): remove `i` from `I` when no recorded definition reads `i`.
  On paper (not formalized): a run with `p` spare names that keeps the faces of a definition for as
  long as the defined
  name is read (a structurally tied run) is of this form with `s = 2p`.
* **`Tied.resolution`**: a `Tied` refutation with `k` steps gives a resolution refutation
  (`DelER` with `0` definitions) of the base with at most `2^s (|base| + k) k + 2^(s+1)` steps.
  Proof: a face `A` stands for the faces `slice ((supp A ∪ I) ∩ O) v`, `v` a corner of `A` that
  satisfies every recorded definition. There are at most `2^|I|` of them. A sieve step on `A`
  is one sieve step on each. A definition and a `drop` re-expand the present faces.

**Reading.** In a pool of `n + 2` names the power of in-place ER beyond resolution comes from
exactly two moves: redefining a base name (a RAT line on a live variable), and redefining a
name while a name computed from it is still read (the leapfrog, which makes cones
grow). Loose names alone, and unboundedly many redefinitions alone, give nothing. -/

namespace Redundancy

namespace PoolBound

open Finset HelperDepth DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER

variable {N : ℕ}

/-! ### Slices -/

theorem slice_le {U U' : Finset (Fin N)} (h : U ⊆ U') (v : Vertex N) :
    (Pattern.slice U v).Le (Pattern.slice U' v) :=
  image_subset_image h

theorem slice_congr {U : Finset (Fin N)} {a a' : Vertex N} (h : ∀ i ∈ U, a i = a' i) :
    Pattern.slice U a = Pattern.slice U a' :=
  Pattern.eq_of_fixed_eq (image_congr fun i hi => by rw [h i hi])

theorem support_mono {P A : Pattern N} (h : P.Le A) : P.support ⊆ A.support :=
  image_subset_image h

/-- Subsumption between slices of one corner. -/
theorem sub_step {H : Finset (Pattern N)} {U₀ U : Finset (Fin N)} {v : Vertex N}
    (h : Pattern.slice U₀ v ∈ H) (hU : U₀ ⊆ U) : FamilySieveStep H (Pattern.slice U v) :=
  Or.inl ⟨_, h, slice_le hU v⟩

/-- One merge on the variable `i`. -/
theorem merge_step {H : Finset (Pattern N)} {U U₀ U₁ : Finset (Fin N)} {v : Vertex N}
    {i : Fin N} (h0 : Pattern.slice U₀ (Function.update v i false) ∈ H)
    (h1 : Pattern.slice U₁ (Function.update v i true) ∈ H) (hU0 : U₀ ⊆ insert i U)
    (hU1 : U₁ ⊆ insert i U) : FamilySieveStep H (Pattern.slice U v) := by
  have key : ∀ (c : Bool) (U' : Finset (Fin N)), U' ⊆ insert i U →
      ∀ u, (Pattern.slice U v).Covers u ∧ u i = c →
        (Pattern.slice U' (Function.update v i c)).Covers u := by
    intro c U' hU' u hu
    refine (Pattern.slice_covers_iff _ _ _).mpr fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact hu.2
    · rw [Function.update_of_ne hji]
      exact (Pattern.slice_covers_iff U v u).mp hu.1 j
        ((mem_insert.mp (hU' hj)).resolve_left hji)
  exact Or.inr ⟨i, _, h0, _, h1, key false U₀ hU0, key true U₁ hU1⟩

/-- A face that contains a half of `A` reads only variables of `A` and the split variable. -/
theorem supp_half {A P : Pattern N} {v : Vertex N} {i : Fin N} {c : Bool} (hv : A.Covers v)
    (hvi : v i = c) (h : ∀ u, A.Covers u → u i = c → P.Covers u) :
    P.support ⊆ insert i A.support := by
  intro j hj
  by_contra hn
  rw [mem_insert, not_or] at hn
  obtain ⟨hji, hjA⟩ := hn
  obtain ⟨b, hb⟩ := (P.mem_support_iff j).mp hj
  have hu : A.Covers (Function.update v j (!b)) :=
    covers_agree hv fun l hl => Function.update_of_ne (by rintro rfl; exact hjA hl) _ _
  have := h _ hu (by rw [Function.update_of_ne (Ne.symm hji)]; exact hvi) (j, b) hb
  simp at this

/-! ### Resolution runs -/

/-- Writing a set of faces, each by one sieve step. -/
theorem res_all {base H : Finset (Pattern N)} {j : ℕ} (h : DelER N base H j 0)
    (K : Finset (Pattern N)) (hK : ∀ R ∈ K, FamilySieveStep H R) :
    ∃ H' j', DelER N base H' j' 0 ∧ H ⊆ H' ∧ K ⊆ H' ∧ j' ≤ j + K.card := by
  induction K using Finset.induction_on with
  | empty => exact ⟨H, j, h, subset_rfl, empty_subset _, by simp⟩
  | insert R K hR ih =>
    obtain ⟨H', j', h', hH, hKH, hj⟩ := ih fun R' hR' => hK R' (mem_insert_of_mem hR')
    refine ⟨insert R H', j' + 1,
      h'.sieve (sieve_mono hH (hK R (mem_insert_self _ _))) (width_le_card R),
      hH.trans (subset_insert _ _), insert_subset_insert _ hKH, ?_⟩
    rw [card_insert_of_notMem hR]
    omega

/-! ### Expansions -/

/-! ### The ledger is well formed -/

/-! ### The simulation -/

/-! ### Two spare names: the lower bound, and the upper bound it does not cover -/

/-- The base names of the `(n + p)`-cube: the first `n`. -/
def baseNames (n p : ℕ) : Finset (Fin (n + p)) := univ.image (cubeEmb (Nat.le_add_right n p))

end PoolBound

end Redundancy
