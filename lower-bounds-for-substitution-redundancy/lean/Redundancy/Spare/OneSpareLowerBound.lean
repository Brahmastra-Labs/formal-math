import Redundancy.Spare.OneSpare
import Redundancy.Spare.FreshFree
import Redundancy.Deletion.KeepInput

/-!
# Lower bounds with reusable spare variables

A derivation with deletion over `n + t` variables read on the original cube, and the lower bound
with `t` reusable spare variables. Serves Theorem 9.
-/

/-! ## The lower bound with reusable spare variables

`withRegisters F t` is the CNF `F` on `n` variables placed in the
`(n + t)`-cube. The `t` extra variables are the *spare variables*. The system is
`DelKeep (fun _ _ => True) (withRegisters F t) G L`: sieve lines and SR lines with **arbitrary**
substitutions as witnesses over all `n + t` names (they may move a spare variable, send it to a
literal of the formula, send variables of the formula to a spare variable), each checked against the
current family; every face that is not a clause of `F` may be erased at any time, in particular
all faces reading a spare variable, after which the spare variable may be defined again. Size is the
number
`|L|` of added lines; erasures are free. A spare variable is not special syntactically.

* `delKeep_read`: a derivation with deletion whose witnesses fix the spare variables, restricted by
  a
  corner of the spare variables and read on the `n`-cube, is a derivation with deletion from `F`
  with
  no more added lines.
* `RegFloor F b`: the previous statement for all `t`. `KeepLowerBound.regFloor`. -/

namespace Redundancy

namespace SpareVariable

open Finset FreshVariables XorRigidity FreshProduct Cnf KeepInput

variable {n N : ℕ}

/-! ### Reading a family on the system -/

/-- The faces of `K` that survive the corner `w` of the spare variables, read on the `n`-cube. -/
def readFam (hN : n ≤ N) (w : Vertex N) (K : Finset (Pattern N)) : Finset (Pattern n) :=
  (K.filter fun A => A.Compat (padRho n w)).image (Pattern.pullAlong (cubeEmb hN))

theorem restrictBy_readFam (hN : n ≤ N) (w : Vertex N) (K : Finset (Pattern N)) :
    PatternFamily.restrictBy K (padRho n w) =
      (readFam hN w K).image (Pattern.lift (cubeEmb hN)) := by
  ext Q
  rw [PatternFamily.mem_restrictBy, mem_image]
  constructor
  · rintro ⟨P, hP, hc, rfl⟩
    exact ⟨P.pullAlong (cubeEmb hN), mem_image.mpr ⟨P, mem_filter.mpr ⟨hP, hc⟩, rfl⟩,
      (restrictBy_padRho hN hc).symm⟩
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    obtain ⟨hA1, hc⟩ := mem_filter.mp hA
    exact ⟨A, hA1, hc, restrictBy_padRho hN hc⟩

theorem readFam_mono (hN : n ≤ N) (w : Vertex N) {K K' : Finset (Pattern N)} (h : K ⊆ K') :
    readFam hN w K ⊆ readFam hN w K' :=
  image_subset_image (filter_subset_filter _ h)

theorem readFam_lift (hN : n ≤ N) (w : Vertex N) (F : Finset (Pattern n)) :
    readFam hN w (F.image (Pattern.lift (cubeEmb hN))) = F := by
  ext B
  simp only [readFam, mem_image, mem_filter]
  constructor
  · rintro ⟨A, ⟨⟨P, hP, rfl⟩, -⟩, rfl⟩
    rwa [pullAlong_lift_self]
  · intro hB
    exact ⟨B.lift (cubeEmb hN), ⟨⟨B, hB, rfl⟩, lift_compat_padRho hN B w⟩,
      pullAlong_lift_self hN B⟩

theorem readFam_insert (hN : n ≤ N) {w : Vertex N} {A : Pattern N} (K : Finset (Pattern N))
    (hA : A.Compat (padRho n w)) :
    readFam hN w (insert A K) = insert (A.pullAlong (cubeEmb hN)) (readFam hN w K) := by
  simp [readFam, filter_insert, hA]

theorem readFam_insert_of_not (hN : n ≤ N) {w : Vertex N} {A : Pattern N}
    (K : Finset (Pattern N)) (hA : ¬ A.Compat (padRho n w)) :
    readFam hN w (insert A K) = readFam hN w K := by
  simp [readFam, filter_insert, hA]

theorem empty_mem_readFam (hN : n ≤ N) (w : Vertex N) {K : Finset (Pattern N)}
    (h : Pattern.empty N ∈ K) : Pattern.empty n ∈ readFam hN w K := by
  refine mem_image.mpr ⟨Pattern.empty N, mem_filter.mpr ⟨h, ?_⟩, ?_⟩
  · intro ib hib
    simp [Pattern.empty] at hib
  · apply Pattern.eq_of_fixed_eq
    ext ⟨i, b⟩
    simp [Pattern.mem_pullAlong_fixed, Pattern.empty]

/-- **Reading a derivation with deletion on the system.** Witnesses fix the spare variables. -/
theorem delKeep_read (hN : n ≤ N) (w : Vertex N) {F : Finset (Pattern n)}
    {K : Finset (Pattern N)} {L' : List (Pattern N)}
    (h : DelKeep (fun _ τ => FixesPad n τ) (F.image (Pattern.lift (cubeEmb hN))) K L') :
    ∃ L'' : List (Pattern n), DelKeep (fun _ _ => True) F (readFam hN w K) L'' ∧
      L''.length ≤ L'.length := by
  induction h with
  | start => exact ⟨[], by rw [readFam_lift]; exact .start, le_rfl⟩
  | @sieve K L' A hd hs ih =>
    obtain ⟨L'', h1, h2⟩ := ih
    by_cases hA : A.Compat (padRho n w)
    · have h3 := hs.restrictBy hA
      rw [restrictBy_readFam hN, restrictBy_padRho hN hA] at h3
      refine ⟨A.pullAlong (cubeEmb hN) :: L'', ?_, by simpa using h2⟩
      rw [readFam_insert hN K hA]
      exact .sieve h1 h3.reflect
    · exact ⟨L'', by rw [readFam_insert_of_not hN K hA]; exact h1,
        h2.trans (by simp)⟩
  | @subst K L' A σ hσ hd hc ih =>
    obtain ⟨L'', h1, h2⟩ := ih
    by_cases hA : A.Compat (padRho n w)
    · have h3 := hc.restrictBy hA (fixesPad_mapsInto hσ w)
      rw [restrictBy_readFam hN, restrictBy_padRho hN hA] at h3
      refine ⟨A.pullAlong (cubeEmb hN) :: L'', ?_, by simpa using h2⟩
      rw [readFam_insert hN K hA]
      exact .subst _ trivial h1 h3.reflect
    · exact ⟨L'', by rw [readFam_insert_of_not hN K hA]; exact h1,
        h2.trans (by simp)⟩
  | @del K L' P hd hP ih =>
    obtain ⟨L'', h1, h2⟩ := ih
    refine ⟨L'', delKeep_shrink h1 ?_ (readFam_mono hN w (erase_subset _ _)), h2⟩
    have h3 := readFam_mono hN w (DelKeep.del P hd hP).base_subset
    rwa [readFam_lift] at h3

/-! ### The lower bound -/

/-- **The formula with `t` spare variables**: `F` placed in the `(n + t)`-cube. -/
abbrev withRegisters (F : Finset (Pattern n)) (t : ℕ) : Finset (Pattern (n + t)) :=
  F.image (Pattern.lift (cubeEmb (Nat.le_add_right n t)))

/-- **The lower bound with `t` reusable spare variables.** If `F` has the lower bound of SR⁻ with
deletion
of
derived lines at exponent `b`, every derivation from `F` with `t` spare variables, arbitrary
witnesses and deletion of derived lines whose current family contains the empty clause has
`2^(b+1) ≤ (4 |L|)^(2^t)`. -/
theorem registers_lowerBound_mem {F : Finset (Pattern n)} {b : ℕ} (h : KeepLowerBound F b) (t : ℕ)
    {G : Finset (Pattern (n + t))} {L : List (Pattern (n + t))}
    (hL : DelKeep (fun _ _ => True) (withRegisters F t) G L)
    (hemp : Pattern.empty (n + t) ∈ G) : 2 ^ (b + 1) ≤ (4 * L.length) ^ 2 ^ t := by
  obtain ⟨K, L', h1, h2, h3⟩ := many_del (padList n t) (padList_nodup n t)
    (fun P hP q hq a ha => FreshNames.padded_free (Nat.le_add_right n t) F (p := q)
      (mem_padList.mp hq) P hP ((P.mem_support_iff q).mpr ⟨a, ha⟩)) hL hemp
  have h1' : DelKeep (fun _ τ => FixesPad n τ) (withRegisters F t) K L' :=
    h1.mono_witness fun _ τ hτ i hi => hτ i (mem_padList.mpr hi)
  obtain ⟨L'', h4, h5⟩ := delKeep_read (Nat.le_add_right n t) (fun _ => false) h1'
  have h6 := h _ L'' h4 (refutes_of_mem h4 (empty_mem_readFam _ _ h3))
  have hb := four_mul_blow4 t L.length
  rw [show (padList n t).length = t by simp [padList]] at h2
  rw [pow_succ]
  omega

/-! ### Random layered 3-CNF -/

/-! ### Random 3-XOR -/

end SpareVariable

end Redundancy

/-! ### In the vocabulary of Buss and Thapen -/

