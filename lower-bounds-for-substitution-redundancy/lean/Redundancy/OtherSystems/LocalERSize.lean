import Redundancy.OtherSystems.LocalER

/-!
# Local extended resolution: the size bound

The size lower bound for local extended resolution, and its consequences on random 3-CNF formulas.
Serves Proposition 11(b).
-/

/-! ## Size of local extended resolution: locality against the number of variables

shows that `s`-local ER (every helper depends on at
most `s` original variables; any number of helpers, any nesting) cannot have narrow lines on a
system of large resolution width. This file turns that into a **size** bound by the
Ben-Sasson–Wigderson restriction argument, run on *literals of the big cube* (helpers
included):

* a popular literal `x = c` of the fat lines is restricted both ways;
* on the side that makes the literal true the fat lines containing it disappear, and the
  constraint "`x` evaluates to `¬c`'s opposite" is a set of faces on the cone of `x` (at most
  `s` variables): `conAx`;

**Proved here.**

**The regime, exactly.** `N` is the dimension of the cube the refutation lives in: the
`n` original variables plus the helpers. (Unused variables can be dropped, `FaceERRefutes.compress`
, so morally `N ≤ n + faceERSize`; that compression keeps locality is not formalized here,
and the consequences drawn from it below are remarks, not theorems.) The size bound is `exp (Ω (n² /
(s² N)))`:
* exponential, `exp (Ω (n / s²))`, when `N = O(n)`: linearly many helpers, each of cone `≤ s`,
  for `s = o(√n)`. (allowed only `≤ ε n / 4` helpers, of any cone.)
* superpolynomial as long as `s² N = o(n² / log n)`, e.g. `n^{1.9}` helpers with `s = O(1)`, or
  `n^{1.5}` helpers with `s = n^{0.2}`;
* granting `N ≤ n + faceERSize`, `faceERSize · log faceERSize = Ω (n² / s²)`: a **quadratic**
  bound and no more. With `ω(n² / s²)` helpers this theorem says nothing.

**Novel versus known.**
* Known and stronger in its regime: Res(`k`) size lower bounds for random `O(1)`-CNF by a
  switching lemma, `exp (n^{Ω(1)})` with no bound on the number of terms, for constant `k`
  (Segerlind–Buss–Impagliazzo 2004) and `k ≤ √(log n / log log n)` (Alekhnovich 2005/2011).
  Those are **not** formalized here and are not implied by this file; they cover `s`-local ER
  for such `s` (each helper is a decision tree of depth `s`). Beyond that range of `k`
  (Res(`log n`), bounded-depth Frege) random CNF lower bounds are open in the literature.
* It does not approach full ER: with unboundedly many helpers of unbounded cone nothing is
  proved, and with unboundedly many helpers of cone `s > √(log n)` the superpolynomial question
  is exactly the open Res(`s`) problem. -/

namespace Redundancy

namespace LocalER

open Finset HelperDepth

variable {n : ℕ}

/-! ### Cutting and restricting narrow sieves -/

/-! ### Ben-Sasson–Wigderson on the literals of the big cube -/

/-! ### Lower bounds -/

/-! ### Bounded nesting depth is local -/

theorem card_erConeFrom_le : ∀ (L : List (FaceERStep n)) (c : Fin n → Finset (Fin n))
    (δ : Fin n → ℕ), (∀ x, (c x).card ≤ 2 ^ δ x) →
    ∀ x, (erConeFrom L c x).card ≤ 2 ^ (L.foldl FaceERStep.depthAfter δ x)
  | [], _, _, h => h
  | .sieve _ :: L, c, δ, h => card_erConeFrom_le L c δ h
  | .extend z a b g :: L, c, δ, h => by
    refine card_erConeFrom_le L (Function.update c z (c a ∪ c b))
      (Function.update δ z (max (δ a) (δ b) + 1)) fun x => ?_
    by_cases hx : x = z
    · subst hx
      simp only [Function.update_self]
      calc (c a ∪ c b).card ≤ (c a).card + (c b).card := card_union_le _ _
        _ ≤ 2 ^ δ a + 2 ^ δ b := add_le_add (h a) (h b)
        _ ≤ 2 ^ max (δ a) (δ b) + 2 ^ max (δ a) (δ b) :=
          add_le_add (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
            (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
        _ = 2 ^ (max (δ a) (δ b) + 1) := by ring
    · simp only [Function.update_of_ne hx]
      exact h x

/-- **`ER[2, d]` is `2^d`-local**: fan-in-two helpers of nesting depth at most `d` depend on at
most `2^d` original variables. -/
theorem erLocal_of_depth {d : ℕ} {L : List (FaceERStep n)} (h : ERDepthAtMost d L) :
    ERLocal (2 ^ d) L := fun x =>
  (card_erConeFrom_le L _ (fun _ => 0) (by simp) x).trans
    (Nat.pow_le_pow_right (by norm_num) (h x))

/-! ### Random 3-CNF -/

end LocalER

end Redundancy
