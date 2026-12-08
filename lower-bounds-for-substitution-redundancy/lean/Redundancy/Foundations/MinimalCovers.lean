import Redundancy.Foundations.Spectral

/-!
# Faces of the cube: counting and halving

Three-literal faces, parity classes, the two half-cubes along the last coordinate, and the count of
the corners covered by a face. Used throughout.
-/

open Computability Turing

universe u

namespace Redundancy

section DontCrowd

variable {n : ℕ}

/-- The bit a blanket demands at one of its variables: `bi` at `i`, `bj` at `j`, `bk` at `k`
(the value is irrelevant at the other variables). -/
def Blocker.bitAt (B : Blocker n) (c : Fin n) : Bool :=
  if c = B.i then B.bi else if c = B.j then B.bj else B.bk

end DontCrowd

/-! ### The isolation sieve: the counting core of Valiant–Vazirani

A *sieve* is a finite family `H` of tests; each test keeps some points and drops the others.
Suppose every single point is kept by exactly `|H| / 2^k` tests and every pair of different
points by exactly `|H| / 4^k` tests (pairwise independence, as exact counts). If a set `S` has
between `2^k / 4` and `2^k / 2` points, then at least `3/16` of the tests keep exactly one
point of `S` (`isolation_count`). Proof: for one test let `c` be the number of kept points;
then `[c = 1] ≥ c - c (c - 1)`; summing over the tests gives
`#{exactly one} ≥ |H| · (s / 2^k - s (s - 1) / 4^k) ≥ |H| · p (1 - p)` with `p = s / 2^k` in
`[1/4, 1/2]`, and `p (1 - p) ≥ 3/16` there. (The usual textbook constant is `1/8`.)

On the cube the tests are the *parity slices* `ParitySlice n k`: `k` parity questions
`parityOn a ·` with prescribed answers. They are pairwise independent
(`card_paritySlice_keeps`, `card_paritySlice_keeps_pair`): flipping one variable of a question
on which two corners differ changes the answer for exactly one of them
(`parityOn_flipVertex`). -/

/-! ### Slicing the holes of a blanket family

The sieve applied to the set of holes. If there is a hole, then for some number of questions
`1 ≤ k ≤ n + 1` at least `3/16` of all slices keep exactly one hole, hence an odd number of
holes. If there is no hole, every slice keeps none. So "is there a hole?" is "is the number
of surviving holes odd, for some slice?", and slices that work are a constant fraction. -/

end Redundancy

namespace Redundancy

section PrimesOfThreeSAT

/-! ### The triple lemma: fusion-free sets of patterns on one triple -/

/-! ### Fusion-free families of blankets -/

variable {n : ℕ}

/-- The fixed bits of a blanket: at each of its three variables, the bit it demands. -/
theorem Blocker.mem_toPattern_fixed (B : Blocker n) (y : Fin n) (b : Bool) :
    (y, b) ∈ B.toPattern.fixed ↔ y ∈ B.support ∧ b = B.bitAt y := by
  have hij := B.hij
  have hik := B.hik
  have hjk := B.hjk
  simp only [Blocker.toPattern, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Blocker.mem_support, Blocker.bitAt]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [hij.symm]
    · simp [hik.symm, hjk.symm]
  · rintro ⟨rfl | rfl | rfl, rfl⟩
    · simp
    · simp [hij.symm]
    · simp [hik.symm, hjk.symm]

/-! ### Meaning of the two pieces: not-all-equal and parity -/

/-- **A parity class of blankets on a triple.** The four blankets on the variables `i, j, k`
whose bits have a fixed parity: `c = true` is the odd class (`001, 010, 100, 111`),
`c = false` is the even class (`000, 011, 101, 110`). -/
def Blocker.parityClass (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : Bool) :
    Finset (Blocker n) :=
  (Finset.univ : Finset (Bool × Bool)).image fun ab =>
    ⟨i, j, k, hij, hik, hjk, ab.1, ab.2, (ab.1 ^^ ab.2) ^^ c⟩

theorem Blocker.mem_parityClass {i j k : Fin n} {hij : i ≠ j} {hik : i ≠ k} {hjk : j ≠ k}
    {c : Bool} {B : Blocker n} :
    B ∈ Blocker.parityClass i j k hij hik hjk c ↔
      B.i = i ∧ B.j = j ∧ B.k = k ∧ ((B.bi ^^ B.bj) ^^ B.bk) = c := by
  simp only [Blocker.parityClass, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨rfl, rfl, rfl, ?_⟩
    cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨B.bi, B.bj, ?_⟩
    cases B with
    | mk i j k hij hik hjk bi bj bk =>
      simp only [Blocker.mk.injEq, true_and]
      cases bi <;> cases bj <;> cases bk <;> rfl

/-- **A full parity class is a parity (XOR) constraint.** A corner `v` avoids all four
blankets of the class with parity `c` on the variables `i, j, k` iff `v_i ⊕ v_j ⊕ v_k` is the
*other* parity. Four blankets on one triple cut the cube exactly in half, along a linear
equation over `𝔽₂`. -/
theorem Blocker.avoids_parityClass_iff (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (c : Bool) (v : Vertex n) :
    (∀ B ∈ Blocker.parityClass i j k hij hik hjk c, ¬ B.Covers v) ↔
      ((v i ^^ v j) ^^ v k) = !c := by
  constructor
  · intro h
    by_contra hne
    have hpar : ((v i ^^ v j) ^^ v k) = c := by
      revert hne
      cases (v i ^^ v j) ^^ v k <;> cases c <;> simp
    exact h ⟨i, j, k, hij, hik, hjk, v i, v j, v k⟩
      (Blocker.mem_parityClass.mpr ⟨rfl, rfl, rfl, hpar⟩) ⟨rfl, rfl, rfl⟩
  · intro h B hB hcov
    obtain ⟨rfl, rfl, rfl, hpar⟩ := Blocker.mem_parityClass.mp hB
    obtain ⟨h1, h2, h3⟩ := hcov
    rw [h1, h2, h3, hpar] at h
    cases c <;> simp at h

/-! ### The concrete primes on the 4-cube -/

end PrimesOfThreeSAT

end Redundancy

/-! ## Gluing two half-cubes: the n ↔ n+1 engine

**In plain terms.** A cube on `n + 1` variables is two cubes on `n` variables, glued along the
last variable: the **0-half** (last variable OFF) and the **1-half** (last variable ON). A corner of
the big cube is a corner `w` of the small cube together with the position `b` of the last
variable (`halfCorner b w`).

Slice a family of 3-blankets on `n + 1` variables along the last variable. Each blanket is of
exactly one of three kinds (`Blocker.pierces_or_pinsLast`, `card_eq_pierce_add_sides`):

* **piercing** (`Blocker.Pierces`): it does not touch the last variable. It passes through both
  halves and is the *same* 3-blanket on each of them;
* a **low patch** (`Blocker.PinsLast false`): it demands last = OFF. It lives in the 0-half
  only, and there it is a face on *two* variables (four times the usual share of a half);
* a **high patch** (`Blocker.PinsLast true`): the same in the 1-half.

So the 0-half is covered by the piercing blankets and the low patches (`halfCover0`), and the
1-half by the piercing blankets and the high patches (`halfCover1`). Both are families of
`Pattern`s on `n` variables, of width three (piercing) and two (patches): one type for
both kinds, no new type of 2-blankets.

**Why one step of gluing is exact.** Nothing is lost and nothing is estimated in this step:
the last variable is either OFF or ON, and the three kinds of blankets are told apart by what
they say about that one variable. Hence each property of the big family is *equivalent* to a
list of properties of the two halves:

    `finsetSolutionCount_eq_halves`, `patternHoleCount_eq_halves` |
    no 2-face is both a low and a high patch | `fusionFree_iff_halves`, `Blocker.fusable_succ_iff` |
    every patch has a private corner in its half,
        every piercing blanket has one in some half | `minimal_iff_halves`,
            `minimal_iff_halves_of_inTripleOrder` |
    `MinimalFullCoverBlockers.card_eq_split` |

The counting identity `#holes = #holes(half 0) + #holes(half 1)` is what drives inductions on
the number of variables.

**Both sides of a variable.** In a minimal full cover, if some blanket demands
`x = b` at a variable `x`, then some blanket demands `x = ¬b`
(`MinimalFullCoverBlockers.exists_opposite_pin`, every variable, every `n`). So along the last
variable the low side is nonempty iff the high side is
(`MinimalFullCoverBlockers.splitLow_nonempty_iff_splitHigh_nonempty`), and both are nonempty
as soon as the variable is used at all
(`MinimalFullCoverBlockers.splitLow_splitHigh_nonempty`). The unconditional statement "both
sides are nonempty in every minimal full cover on at least four variables" is **false**: the
eight blankets on variables `0, 1, 2` are a minimal full cover of the 4-cube that never
touches variable `3` (`unusedSwitchFour_minimal_and_sides_empty`). What happens when one side is
empty: the piercing blankets alone cover a half, hence both halves
(`FullCoverBlockers.pierceBlockers_of_splitSide_empty`), so by minimality there are no patches
at all (`MinimalFullCoverBlockers.eq_pierceBlockers_of_splitSide_empty`).

**Next.** The Rust census (`scripts/census`) is mining the split profiles
`(#piercing, #low, #high)` of the minimal full covers it enumerates, to find the counting
identities to prove next. Nothing of the census is used or claimed here.
-/

namespace Redundancy

section GluingHalfCubes

variable {n : ℕ}

/-! ### Corners of the two halves, restriction of a blanket to a half -/

/-- **A corner of a half.** The corner of the cube on `n + 1` variables that shows `w` on the
first `n` variables and `b` on the last one. `halfCorner false` runs through the 0-half and
`halfCorner true` through the 1-half. (Technically: `Fin.snoc w b`.) -/
def halfCorner (b : Bool) (w : Vertex n) : Vertex (n + 1) :=
  Fin.snoc (α := fun _ => Bool) w b

@[simp] theorem halfCorner_castSucc (b : Bool) (w : Vertex n) (i : Fin n) :
    halfCorner b w i.castSucc = w i := by
  simp [halfCorner]

@[simp] theorem halfCorner_last (b : Bool) (w : Vertex n) :
    halfCorner b w (Fin.last n) = b := by
  simp [halfCorner]

/-- Every corner of the big cube is a corner of one of the two halves: forget the last variable
(`Fin.init`) and remember its position. -/
theorem halfCorner_init (v : Vertex (n + 1)) :
    halfCorner (v (Fin.last n)) (Fin.init v) = v := by
  funext y
  induction y using Fin.lastCases with
  | last => simp
  | cast i => simp [Fin.init]

@[simp] theorem init_halfCorner (b : Bool) (w : Vertex n) :
    Fin.init (halfCorner b w) = w := by
  funext i
  simp [Fin.init]

theorem halfCorner_injective (b : Bool) : Function.Injective (halfCorner (n := n) b) := by
  intro w w' h
  have := congrArg Fin.init h
  simpa using this

/-- The two halves have no corner in common. -/
theorem halfCorner_false_ne_true (w w' : Vertex n) : halfCorner false w ≠ halfCorner true w' := by
  intro h
  have := congrFun h (Fin.last n)
  simp at this

/-- **Forgetting the last variable.** What a blanket on `n + 1` variables says about the first
`n` variables, as a blanket on `n` variables. -/
def Pattern.dropLast (P : Pattern (n + 1)) : Pattern n where
  fixed := Finset.univ.filter fun ib : Fin n × Bool => (ib.1.castSucc, ib.2) ∈ P.fixed
  consistent := fun i h =>
    P.consistent i.castSucc ⟨(Finset.mem_filter.mp h.1).2, (Finset.mem_filter.mp h.2).2⟩

@[simp] theorem Pattern.mem_dropLast_fixed (P : Pattern (n + 1)) (i : Fin n) (b : Bool) :
    (i, b) ∈ P.dropLast.fixed ↔ (i.castSucc, b) ∈ P.fixed := by
  simp [Pattern.dropLast]

/-- A blanket covers a corner of the half `b` iff it does so on the first `n` variables and
does not demand the other position of the last variable. -/
theorem Pattern.covers_halfCorner_iff (P : Pattern (n + 1)) (b : Bool) (w : Vertex n) :
    P.Covers (halfCorner b w) ↔
      P.dropLast.Covers w ∧ ∀ c, (Fin.last n, c) ∈ P.fixed → b = c := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i, c⟩ hic
      have := h (i.castSucc, c) ((P.mem_dropLast_fixed i c).mp hic)
      simpa using this
    · intro c hc
      simpa using h (Fin.last n, c) hc
  · rintro ⟨h1, h2⟩ ⟨y, c⟩ hyc
    induction y using Fin.lastCases with
    | last => simpa using h2 c hyc
    | cast i => simpa using h1 (i, c) ((P.mem_dropLast_fixed i c).mpr hyc)

/-! ### The split of a family and the covers of the two halves -/

/-! ### Coverage and holes: the counting identity -/

/-! ### Fusion across the gluing -/

/-! ### Minimality across the gluing -/

/-! ### Consequences: both sides of a variable, and the size -/

end GluingHalfCubes

end Redundancy

/-! ## Recursive seams

gives the exact one-coordinate induction and bounds the rank of the hole tensor by
the number of blankets crossing a cut. This section gives the recursive-prime program named
interfaces for its structural survivors, balanced seams, and stabilizer actions. A small seam
is a certificate of a small tensor interface, not by itself a polynomial-time algorithm.
-/

/-! ## Hinges and the matching invariant

Two facts about minimal full covers (systems with no hole and no superfluous blanket).

**The matching invariant.** "don't crowd" says: a system without a crowd always has a
hole. The mirror image, for a minimal full cover: every nonempty set `X` of used variables is
touched by at least `|X| + 1` blankets, a crowd with one blanket to spare (Aharoni–Linial).
So every used variable can be given its own blanket, and there are more blankets than used
variables (Tarsi's lemma).

**Hinges.** A hinge is a variable `h` such that the other variables split into two groups that no
blanket connects. Two covers of the two halves `x_h = 0` and `x_h = 1`, living on disjoint
groups of variables, glue along `h` to a full cover; the section says exactly when the result is
minimal and shows that fusion-freeness is kept. The smallest prime on seven variables found by
the census (10 blankets) is such a gluing of two 5-blanket halves along variable `3`.

    (autarky) | `exists_hole_of_hall_on` |
    1` | `MinimalFullCoverBlockers.card_lt_card_touching`, `…card_succ_le_card_touching` |
    (also avoiding any one blanket) | `MinimalFullCoverBlockers.exists_switch_matching`,
        `…exists_switch_matching_erase` |
    `…one_le_deficiency`, `…succ_le_card_of_usesAllVariables` |
    fusion-free | `fullCoverBlockers_union_of_hinge`,
        `minimalFullCoverBlockers_union_iff_of_hinge`, `minimalFullCoverBlockers_union_of_hinge`,
            `fusionFree_union_of_hinge` |
    `BlockerFamily.hasHingeAt_iff_hasSwitchSeparator`, `hingeFree_iff_no_switchSeparator_le_one` |
    `hingePrimeSeven_gluing_hypotheses` |

Computational and not formalized (from `scripts/census`): that 10 is the smallest size of a
prime at `n = 7`, and that the blanket-to-variable matching number is exactly `n` on all primes
with `n = 4, 5` (the second is explained by `exists_switch_matching`).
-/

/-! ## Variable-separator connectivity

The one-variable notion `HingeFree` is only the first rung of a separator hierarchy.  A
`SwitchConnected Bs k` family cannot be split after removing fewer than `k` variables.  This
section deliberately records the connectivity language and its exact relation to hinges; it
does **not** assert that an arbitrary variable separator gives a minimal-cover gluing theorem.
For a larger seam, such a theorem needs side families together with coverage and private-corner
data in every seam chamber, rather than the separator fact alone.

-/

/-!The Boolean axioms in the peeling ladder belong to the **blocker-indicator variables** of
`allBlockerPartition`, not to the system variables.  Thus a collision/peeled set
`T : Finset (Blocker n)` is itself a blocker family and can be tested with `SwitchConnected`.
This section supplies two deliberately separate pieces of infrastructure:

* a purely arithmetic telescope over any sequence of blocker indicators; and

The grid condition gives the proven penalty-one endpoint: it rules out an off-cube fake by
`IndivDegLE.eq_of_eval_grid`.  No theorem here asserts that variable connectivity alone supplies
the local inequality needed by the telescope; that is the anti-fake research target.
-/

namespace Redundancy

section DeficiencyOneTree

variable {n : ℕ}

/-! ### The matching invariant for blankets of any width, on any region -/

/-! ### Contracting a tight set of variables -/

/-! ### The tree root -/

/-! ### The two branches, and the tree -/

/-! ### 3-blankets: one spare blanket forces a hinge -/

/-- A 3-blanket, as a pattern, pins exactly its three variables. -/
theorem Blocker.toPattern_support (B : Blocker n) : B.toPattern.support = B.support := by
  ext c
  rw [Pattern.mem_support_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ((B.mem_toPattern_fixed c b).1 hb).1
  · intro h
    exact ⟨B.bitAt c, (B.mem_toPattern_fixed c _).2 ⟨h, rfl⟩⟩

end DeficiencyOneTree

end Redundancy

/-! ## Quantities that survive halving, and the separator ladder

cuts the cube on `n + 1` variables into two halves. Most properties of
a family of blankets do *not* pass to the halves (the halves of a minimal cover are not
minimal). This section records the quantities that do pass, and one counting fact about
families that are hard to cut apart.

1. **The split inequality.** In a minimal full cover every low patch owns a private
   corner of the 0-half. No piercing blanket covers that corner, and two patches own two
   different corners. So the number of low patches, and likewise of high patches, is at most
   the number `h` of holes that the piercing blankets alone leave in the `n`-cube, and
   `|Bs| ≤ #piercing + 2 h`.
2. **The Kraft weight.** Give a blanket that fixes `w` of the `n` variables the weight
   `2 ^ (n - w)`: the number of corners under it. The weight of a family is the sum, and
   `W = (sum) − 2 ^ n`. Cutting at one variable splits the weight exactly: a blanket that does
   not fix the last variable counts in both halves, a blanket that fixes it counts in its own
   half, and `W_{n+1}(F) = W_n(F₀) + W_n(F₁)`. Carried through all the variables this gives, for
   every `n`: `#holes + (sum) ≥ 2 ^ n`, with equality exactly when no corner lies under two
   blankets. So `W ≥ 0` for a full cover and `W = 0` exactly for a tiling. A tiling by
   3-blankets has exactly `8` blankets; if it is also a minimal cover it uses at most `7`
   variables (Tarsi).
3. **The degree count.** If a family cannot be split by removing fewer than `k`
   variables, and it uses at least `k + 1` variables, then every used variable lies in at least
   `k / 2` blankets: otherwise the at most `2 · deg` other variables of those blankets cut the
   variable off. Counting variable–blanket pairs, `k · #switches ≤ 6 · #blankets`.
4. **Crowding and the meter.** For a set `T` of colliding blankets that is
   `k`-connected, the coordinate charge `2 ^ #switches(T)` is at most
   `2 ^ max k (6 |T| / k)`. For `k ≥ 7` this is below the per-blanket charge `2 ^ |T|` .
5. **What `SeamRigidityTarget` of really says.** See the note there.

    `…card_splitHigh_le_holes` |
    `kraftWeight_eq_halves` |
    `neg_kraftWeight_le_patternHoleCount` |
    `PatternFullCover.kraftWeight_eq_zero_iff` |
    7` variables | `MinimalFullCoverBlockers.support_card_le_seven_of_tiling` |
    k / 2` blankets | `SwitchConnected.le_two_mul_switchDegree` |

**What is not here.** The split inequality is proved for the last variable only; for another
variable one first renames the variables (`CubeSymmetry`), which is not done. Nothing here bounds
the size of a minimal cover from below beyond Tarsi's `n + 1`.
-/

namespace Redundancy

section SurvivesHalving

variable {n : ℕ}

/-! ### The split inequality -/

/-! ### The Kraft weight -/

/-- A blanket fixes each variable at most once, so its width is at most the number of
variables. -/
theorem Pattern.width_le (P : Pattern n) : P.width ≤ n := by
  have h : P.fixed.card ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    rintro ⟨i, b⟩ hib ⟨j, c⟩ hjc (hij : i = j)
    subst hij
    have hib' : (i, b) ∈ P.fixed := Finset.mem_coe.mp hib
    have hjc' : (i, c) ∈ P.fixed := Finset.mem_coe.mp hjc
    have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · exact (P.consistent i ⟨hjc', hib'⟩).elim
      · exact (P.consistent i ⟨hib', hjc'⟩).elim
      · rfl
    rw [hbc]
  simpa [Pattern.width] using h

/-- **The Kraft weight of a blanket**: `2 ^ (n - width)`, the number of corners under it
(`Pattern.card_vertices`). A blanket that fixes nothing weighs `2 ^ n`, a 3-blanket
`2 ^ (n - 3)`, a single corner `1`. -/
def Pattern.kraft (P : Pattern n) : ℕ := 2 ^ (n - P.width)

/-- A blanket reaches into the half `b` (it does not demand the other position of the last
variable) iff it does not fix the last variable to `¬b`. -/
theorem Pattern.inHalf_iff (P : Pattern (n + 1)) (b : Bool) :
    (∀ c, (Fin.last n, c) ∈ P.fixed → b = c) ↔ (Fin.last n, !b) ∉ P.fixed := by
  constructor
  · intro h hmem
    have := h _ hmem
    cases b <;> simp at this
  · intro h c hc
    by_contra hne
    apply h
    have : c = !b := by cases b <;> cases c <;> simp_all
    rw [← this]
    exact hc

/-- The width of a blanket is the width of what it says about the first `n` variables, plus
one if it fixes the last variable. -/
theorem Pattern.width_eq_dropLast_add (P : Pattern (n + 1)) :
    P.width = P.dropLast.width + (P.fixed.filter fun ib => ib.1 = Fin.last n).card := by
  classical
  have himg : P.fixed.filter (fun ib => ¬ ib.1 = Fin.last n) =
      P.dropLast.fixed.image (fun ib : Fin n × Bool => (ib.1.castSucc, ib.2)) := by
    ext ⟨y, c⟩
    simp only [Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.mk.injEq,
      Pattern.mem_dropLast_fixed]
    constructor
    · rintro ⟨h, hne⟩
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨i, c, h, rfl, rfl⟩
    · rintro ⟨i, c', h, rfl, rfl⟩
      exact ⟨h, (Fin.castSucc_lt_last i).ne⟩
  have hcard : (P.dropLast.fixed.image
      (fun ib : Fin n × Bool => (ib.1.castSucc, ib.2))).card = P.dropLast.fixed.card :=
    Finset.card_image_of_injective _ (by
      rintro ⟨i, b⟩ ⟨j, c⟩ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2)
  unfold Pattern.width
  rw [← hcard, ← himg]
  have h := Finset.card_filter_add_card_filter_not (s := P.fixed)
    (fun ib => ib.1 = Fin.last n)
  omega

/-- A blanket fixes the last variable in at most one way. -/
theorem Pattern.card_filter_last (P : Pattern (n + 1)) :
    (P.fixed.filter fun ib => ib.1 = Fin.last n).card =
      (if (Fin.last n, false) ∈ P.fixed then 1 else 0) +
        (if (Fin.last n, true) ∈ P.fixed then 1 else 0) := by
  classical
  have h : P.fixed.filter (fun ib => ib.1 = Fin.last n) =
      (if (Fin.last n, false) ∈ P.fixed then {(Fin.last n, false)} else ∅) ∪
        (if (Fin.last n, true) ∈ P.fixed then {(Fin.last n, true)} else ∅) := by
    ext ⟨y, c⟩
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h, rfl⟩
      cases c
      · left
        rw [if_pos h]
        exact Finset.mem_singleton_self _
      · right
        rw [if_pos h]
        exact Finset.mem_singleton_self _
    · rintro (h | h)
      · split_ifs at h with hf
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
          exact ⟨hf, rfl⟩
        · simp at h
      · split_ifs at h with ht
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
          exact ⟨ht, rfl⟩
        · simp at h
  rw [h, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- **The Kraft identity for one blanket.** The weight of a blanket on `n + 1` variables is the
sum over the two halves of the weight of its restriction, counted in each half it reaches
into. A blanket that does not fix the last variable reaches into both halves and keeps its
width, so `2 ^ (n + 1 - w) = 2 ^ (n - w) + 2 ^ (n - w)`. A blanket that fixes the last variable
lies in one half and loses one fixed variable, so `2 ^ (n + 1 - w) = 2 ^ (n - (w - 1))`. -/
theorem Pattern.kraft_succ (P : Pattern (n + 1)) :
    P.kraft = (if ∀ c, (Fin.last n, c) ∈ P.fixed → false = c then P.dropLast.kraft else 0) +
      (if ∀ c, (Fin.last n, c) ∈ P.fixed → true = c then P.dropLast.kraft else 0) := by
  have hw := P.width_eq_dropLast_add
  rw [P.card_filter_last] at hw
  have hd := P.dropLast.width_le
  simp only [P.inHalf_iff, Bool.not_false, Bool.not_true]
  unfold Pattern.kraft
  by_cases hf : (Fin.last n, false) ∈ P.fixed <;> by_cases ht : (Fin.last n, true) ∈ P.fixed
  · exact (P.consistent _ ⟨ht, hf⟩).elim
  · rw [if_pos hf, if_neg ht] at hw
    have he : n + 1 - P.width = n - P.dropLast.width := by omega
    rw [if_pos ht, if_neg (not_not.mpr hf), he, add_zero]
  · rw [if_neg hf, if_pos ht] at hw
    have he : n + 1 - P.width = n - P.dropLast.width := by omega
    rw [if_neg (not_not.mpr ht), if_pos hf, he, zero_add]
  · rw [if_neg hf, if_neg ht] at hw
    have he : n + 1 - P.width = (n - P.dropLast.width) + 1 := by omega
    rw [if_pos ht, if_pos hf, he, pow_succ]
    ring

/-- **Counting corners half by half.** The corners of the cube on `n + 1` variables with a
property are those of the 0-half with it plus those of the 1-half with it. -/
theorem card_filter_halfCorner (p : Vertex (n + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun w : Vertex n => p (halfCorner false w)).card +
        (Finset.univ.filter fun w : Vertex n => p (halfCorner true w)).card := by
  classical
  have h : Finset.univ.filter p =
      (Finset.univ.filter fun w : Vertex n => p (halfCorner false w)).image (halfCorner false) ∪
        (Finset.univ.filter fun w : Vertex n => p (halfCorner true w)).image
          (halfCorner true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hv
      rw [← halfCorner_init v] at hv
      cases hb : v (Fin.last n)
      · rw [hb] at hv
        exact Or.inl ⟨_, hv, by rw [← hb, halfCorner_init]⟩
      · rw [hb] at hv
        exact Or.inr ⟨_, hv, by rw [← hb, halfCorner_init]⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact hw
  rw [h, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (halfCorner_injective false),
    Finset.card_image_of_injective _ (halfCorner_injective true)]
  rw [Finset.disjoint_left]
  intro v h0 h1
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp h0
  obtain ⟨w', -, h⟩ := Finset.mem_image.mp h1
  exact halfCorner_false_ne_true w w' h.symm

/-- The corners of the half `b` under a blanket: those under its restriction if it reaches
into the half, none otherwise. -/
theorem Pattern.card_filter_covers_halfCorner (P : Pattern (n + 1)) (b : Bool) :
    (Finset.univ.filter fun w : Vertex n => P.Covers (halfCorner b w)).card =
      if ∀ c, (Fin.last n, c) ∈ P.fixed → b = c then P.dropLast.vertices.card else 0 := by
  split_ifs with h
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pattern.mem_vertices,
      P.covers_halfCorner_iff]
    exact and_iff_left h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hc
    exact h ((P.covers_halfCorner_iff b w).mp hc).2

/-- **A blanket of width `w` covers exactly `2 ^ (n - w)` corners.** Proved by cutting one
variable at a time: the number of corners under the blanket and its Kraft weight obey the same
one-variable identity (`card_filter_halfCorner`, `Pattern.kraft_succ`). -/
theorem Pattern.card_vertices (P : Pattern n) : P.vertices.card = P.kraft := by
  induction n with
  | zero =>
    have hw : P.width = 0 := Nat.le_zero.mp P.width_le
    have hcov : P.vertices = Finset.univ := by
      ext v
      simp only [Pattern.mem_vertices, Finset.mem_univ, iff_true]
      intro ib _
      exact ib.1.elim0
    rw [hcov]
    simp [Pattern.kraft, hw]
  | succ n ih =>
    have hv : P.vertices = Finset.univ.filter fun v => P.Covers v := rfl
    rw [hv, card_filter_halfCorner, P.card_filter_covers_halfCorner,
      P.card_filter_covers_halfCorner, ih, P.kraft_succ]

/-- A 3-blanket has width three. -/
theorem Blocker.toPattern_width (B : Blocker n) : B.toPattern.width = 3 := by
  have hij := B.hij
  have hik := B.hik
  have hjk := B.hjk
  unfold Pattern.width Blocker.toPattern
  simp only
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hjk]
  · simp [hij, hik]

/-! ### The separator ladder: the degree count -/

end SurvivesHalving

/-! ### Crowding and the coordinate meter -/

/-! ### What `SeamRigidityTarget` says, and what it does not

A note, proved below without touching .

**The true content** is : a well-connected collision set is crowded
(`SwitchConnected.mul_support_card_le`), and the coordinate meter charges a crowded set per
variable (`computes_allBlockerPartition_of_connected_collisions`). The cause is crowding, not
connectivity: any `T` with many blankets per variable gets the same discount . -/

end Redundancy

/-! ## Hinge block-trees and the separator ladder

**In plain terms.** A *hinge* is a variable at which a system falls into two parts that
share nothing else. This section answers three questions about such seams, for every number of
variables at once.

1. **What does a hinge do to the count of spare blankets?** Take a minimal cover and cut it at
   a hinge `h`. One part does all the work on the half-cube `h = 0`, the other on `h = 1`
   (`MinimalFullCover.exists_orientation_of_hinge`). Now *free* the variable `h` in each part:
   forget every demand on `h`. Each freed part is again a minimal cover of the whole cube on
   its own variables, with as many blankets as before (`MinimalFullCover.treeRoot_split`). Call
   `deficiency = #blankets − #used switches` (the number of spare blankets; Tarsi says it is
   at least one). The sizes add and the hinge variable is counted once, so

   `deficiency(whole) − 1 = (deficiency(part 0) − 1) + (deficiency(part 1) − 1)`

   (`MinimalFullCover.deficiency_treeRoot`; for two families of 3-blankets glued :
   `MinimalFullCoverBlockers.hinge_sides_freed`, `…hinge_deficiency_additive`).

   Freed parts contain 2-patches and, further down, blankets of any width, so the statement
   lives at the level of `Pattern` families. There the right notion of a hinge is the *tree
   root* : the two sides may be as small as one blanket.
   For minimal covers by 3-blankets, "hinge" and "tree root" are the same thing
   (`MinimalFullCoverBlockers.hasHingeAt_iff_hasTreeRootAt`).

2. **Cutting again and again.** Splitting at tree roots until none is left writes every minimal
   cover as a tree of pieces that have no tree root, the *hinge block-tree*
   (`PatternFamily.IsHingeBlockTree`, existence: `MinimalFullCover.exists_hingeBlockTree`, by
   strong induction on the number of used variables). Along the tree

   `deficiency − 1 = Σ over pieces (piece deficiency − 1)`

   (`PatternFamily.IsHingeBlockTree.deficiency_eq`). A piece is *trivial* when it is the single
   blanket that covers everything (deficiency one, contributes zero). Every other piece has no
   tree root and so, by the deficiency-one tree theorem, has deficiency at least two.
   Hence

   `deficiency ≥ 1 + number of nontrivial pieces`

   (`PatternFamily.IsHingeBlockTree.countP_nontrivial_add_one_le`, for 3-blankets
   `MinimalFullCoverBlockers.exists_hingeBlockTree`). This is the census descent seen from the
   other side: a hinged prime can only come close to `n + 1` blankets by being cut into many
   pieces, each of which is close to trivial; a cover with `n + 1` blankets has only trivial
   pieces (it is a cover tree), and a hinge-free cover is one single nontrivial piece.

3. **Seams of any size.** glues along one variable. Here two families `F₀`, `F₁` are glued
   along a set `H` of `k` variables: `F₀` lives on `H ∪ A`, `F₁` on `H ∪ B`, with `A`, `B`
   disjoint. The `2 ^ k` settings of `H` cut the cube into *chambers*. The exact criterion is

   For `k = 1` this is hinge criterion (`minimalFullCoverBlockers_union_iff_of_seam_singleton`
   re-derives it). The criterion is uniform in `k`: a variable of `A` or `B` can always be moved
   into the seam, so no induction over the seam is needed and none is used. This is the gluing
   engine for the separator ladder: rung `k` asks which minimal covers are *not* such a gluing
   along fewer than `k` variables.

4. **The ladder so far** (`separator_ladder`, `separator_ladder_of_usesAllVariables`): for every
   `n`, a minimal cover by 3-blankets that uses all `n` variables has at least `n + 1` blankets;
   without a hinge at least `n + 2`; and if no removal of fewer than `k` variables splits it,
   `k · n ≤ 6 · #blankets`.

    `PatternFamily.freedSide` |
    `MinimalFullCover.deficiency_treeRoot` |
    `…hinge_deficiency_additive` |
    `MinimalFullCover.exists_hingeBlockTree` |
    or is trivial | `MinimalFullCover.two_le_deficiency_of_no_treeRoot`,
        `MinimalFullCover.eq_singleton_empty_of_support_eq_empty` |
    #nontrivial pieces` | `PatternFamily.IsHingeBlockTree.countP_nontrivial_add_one_le`,
        `…card_add_one_le` |
    one piece | `MinimalFullCoverBlockers.exists_hingeBlockTree`, `…isHingeBlockTree_of_hingeFree` |
    `privateVertex_union_of_seam` |
    `minimalFullCover_union_iff_of_seam` |

**Honest scope.** Like, this is structure theory of covers with few spare blankets,
which are the easy instances. It is not a circuit lower bound.
-/

/-! ## LRAT certificates: full covers checked from a SAT solver's proof

**In plain terms.** "These blankets cover every corner" says that a CNF formula (one clause per
blanket: the clause forbids exactly the corners under the blanket) has no satisfying
assignment. Up to now the file proved such facts for explicit families by evaluating all `2^n`
corners (`decide`). A SAT solver proves the same thing with a short *certificate*: a list of
derived clauses, each with the earlier clauses that justify it by unit propagation (the LRAT
format). The solver is not trusted. Mathlib's `Sat` checker turns each LRAT step into a proof
term, and the Lean kernel checks the result; no native evaluation is involved, and the
theorems below depend only on `propext`, `Classical.choice`, `Quot.sound`.

    `fullCoverBlockers_of_lrat`, `coverUNSATList_of_lrat` |
    `hingeFree_of_spread` |
    `exists_private_of_corners` |
    `parityPrimeFour_fullCover_of_lrat`, `hingePrimeSeven_fullCover_of_lrat` |

**How to add a certificate.** Write the blankets as a `List (Blocker n)`; run
`scripts/lratgen <n> "(i,j,k):abc …"`, which prints the DIMACS text, an LRAT refutation
(verified before printing) and a private corner for each blanket; then
`fullCoverBlockers_of_lrat L (lrat_refutation% "<DIMACS>" "<LRAT>") rfl`. The `rfl` checks
that the DIMACS text is the CNF of the list `L`, clause by clause and in order.

**What is and is not certified.** The two primes of were found by the census
(`scripts/census`). Certified here: each is a minimal full cover, fusion-free, hinge-free, uses
all its variables, and has 11 blankets. Not certified: that no smaller hinge-free prime exists
at `n = 8` (that is a census fact). At `n = 9` the size `n + 2` is the least possible by
`separator_ladder_of_usesAllVariables`. -/

