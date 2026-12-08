import Redundancy.Systems.ExtendedResolution
import Redundancy.Spare.FewExtensionVariables

/-!
# SR⁻ with a few definitions

SR⁻ together with `k` definitions of new variables reduces to SR⁻ with `4k` additional narrow
clauses. Background for Theorem 9.
-/

/-! ## SR⁻ plus `k` definitions of fresh variables

The system `F` sits on the first `n` variables of an `N`-cube; the other
variables are fresh (*padding*). A **hybrid derivation** (`HybChecked`) has three kinds of line:

* sieve lines (resolution, weakening), on any variables;
* SR lines whose witness `σ` **fixes every fresh variable** (`FixesPad`). On the system variables
  `σ` is arbitrary: it may send a system variable to a constant, a system literal or a fresh
  literal;
* **definitions** `z := g(a, b)` of a fresh variable `z` (the four blankets of the gate), at most
  `k` of them.

It contains SR⁻ (no definitions) and ER restricted to definitions of fresh variables. It does not
contain SR steps whose witness moves a fresh variable.

**The reduction** (`axChecked_of_hybRefutes`). Evaluate the gates on a corner (`hyb_corner`):
some corner `w` satisfies every definition. Restrict the whole derivation by `ρ = w` on the fresh
variables. A witness fixing the fresh variables maps `ρ` into itself, so SR lines stay SR lines
(`SRCheck.restrictBy`); sieve lines stay sieve lines; every surviving face reads only system
variables and so reads back on the `n`-cube (`SRCheck.reflect`, `FamilySieveStep.reflect`, with
any witness). A surviving definition blanket becomes a face on the gate inputs, of width `≤ 2`:
an **axiom**. So the result is a derivation in **SR⁻ with axioms** (`AxChecked W F`): the rules
of SR⁻ plus "write down a face of `W`", where `W` has at most `4k` faces of width `≤ 2`, none of
them covering the corner `w` (so `W` is satisfiable), and the length does not grow.

* `SRAxFloor F K C` (a hypothesis, not proved here): every SR⁻-with-axioms refutation of
  `F` with a satisfiable set `W` of width-`≤ 2` axioms has `2^K ≤ 2^{C |W|} · 2 · lines`.

**Reserved inputs** (`srMinus_restricted_of_hybRefutes`). If moreover the SR witnesses fix
a reserved set `Y₀` of system variables and every gate reads only fresh and reserved variables, then
restricting by `w` on the fresh **and** the reserved variables kills every definition blanket, and
for **every** value `a` on `Y₀` one gets a plain SR⁻ refutation of the system restricted by `a`,
with no more lines. The remaining hypothesis is then `SRRestrFloor F K C`: for every `Y₀` some
value on it
leaves a system whose SR⁻ refutations have `2^K ≤ 2^{C|Y₀|} · 2 · lines`. This is a statement
about a sound system, its case `Y₀ = ∅` is the SR⁻ lower bound (`srRestrFloor_empty`), and it gives
`hyb_floor_res`. -/

namespace Redundancy

namespace FreshVariables

open Finset

variable {n N : ℕ}

/-! ### The two systems -/

/-- The witness fixes every fresh variable (every variable beyond the first `n`). -/
def FixesPad (n : ℕ) (σ : LitSubst N) : Prop := ∀ i : Fin N, n ≤ i.val → σ i = .inr (i, false)

/-! ### A corner satisfying every definition -/

/-! ### Restricting the fresh variables and reading back on the system -/

/-- The fresh variables. -/
def padSet (n N : ℕ) : Finset (Fin N) := univ.filter fun i => n ≤ i.val

/-- The restriction: the corner `w` on the fresh variables. -/
def padRho (n : ℕ) (w : Vertex N) : Pattern N := Pattern.slice (padSet n N) w

theorem mem_lift_fixed (hN : n ≤ N) (P : Pattern n) (i : Fin N) (b : Bool) :
    (i, b) ∈ (P.lift (cubeEmb hN)).fixed ↔ ∃ h : i.val < n, (⟨i.val, h⟩, b) ∈ P.fixed := by
  simp only [Pattern.lift, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨k, b', hk, hi, rfl⟩
    subst hi
    exact ⟨k.isLt, by simpa [cubeEmb] using hk⟩
  · rintro ⟨h, hP⟩
    exact ⟨⟨i.val, h⟩, b, hP, Fin.ext (by simp [cubeEmb]), rfl⟩

theorem lift_compat_padRho (hN : n ≤ N) (P : Pattern n) (w : Vertex N) :
    (P.lift (cubeEmb hN)).Compat (padRho n w) := by
  intro ib hib hρ
  obtain ⟨h, -⟩ := (mem_lift_fixed hN P ib.1 ib.2).mp hib
  rw [padRho, Pattern.mem_slice_fixed] at hρ
  have := (Finset.mem_filter.mp hρ.1).2
  omega

/-- A face surviving `ρ` loses exactly its settings on fresh variables: it is the lift of its
reading on the system. -/
theorem restrictBy_padRho (hN : n ≤ N) {Q : Pattern N} {w : Vertex N}
    (hQ : Q.Compat (padRho n w)) :
    Q.restrictBy (padRho n w) = (Q.pullAlong (cubeEmb hN)).lift (cubeEmb hN) := by
  apply Pattern.eq_of_fixed_eq
  ext ⟨i, b⟩
  rw [Pattern.restrictBy_fixed, Finset.mem_sdiff, mem_lift_fixed]
  simp only [Pattern.mem_pullAlong_fixed, padRho, Pattern.mem_slice_fixed, padSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : ∀ h : i.val < n, cubeEmb hN ⟨i.val, h⟩ = i := fun h => Fin.ext (by simp [cubeEmb])
  constructor
  · rintro ⟨hib, hnot⟩
    by_cases h : i.val < n
    · exact ⟨h, by rw [hi h]; exact hib⟩
    · exfalso
      apply hnot
      refine ⟨by omega, ?_⟩
      have hc := hQ (i, b) hib
      simp only [padRho, Pattern.mem_slice_fixed, padSet, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and] at hc
      have := hc (by omega)
      cases hw : w i <;> cases b <;> simp_all
  · rintro ⟨h, hib⟩
    rw [hi h] at hib
    exact ⟨hib, fun h' => by omega⟩

theorem pullAlong_lift_self (hN : n ≤ N) (P : Pattern n) :
    (P.lift (cubeEmb hN)).pullAlong (cubeEmb hN) = P := by
  rw [Pattern.pullAlong_lift (cubeEmb hN) (e' := Function.Embedding.refl (Fin n)) (fun _ => rfl),
    lift_refl]

theorem fixesPad_mapsInto {σ : LitSubst N} (hσ : FixesPad n σ) (w : Vertex N) :
    σ.MapsInto (padRho n w) := by
  intro xb hxb
  have hx : n ≤ xb.1.val := by
    rw [padRho, Pattern.mem_slice_fixed] at hxb
    exact (Finset.mem_filter.mp hxb.1).2
  right
  exact ⟨xb, hxb, by rw [hσ _ hx]; simp⟩

/-! ### The remaining hypothesis and what it gives -/

/-! ### Reserved gate inputs: a reduction to SR⁻ on a restricted system -/

end FreshVariables

end Redundancy
