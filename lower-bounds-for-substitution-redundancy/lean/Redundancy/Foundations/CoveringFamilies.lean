import Redundancy.Foundations.Subcubes

/-!
# Resolution with weakening on faces

A family of faces covering the cube has a refutation by resolution with weakening
(`exists_sieve_refutation`). Used for the completeness of the proof systems.
-/

/-! ## Systems as a category: literal maps of cubes, cheap maps, and their cost

**In plain terms.** A *system* is a cube `{0,1}^n` with a finite family of blankets (faces of
the cube; in clause terms, clauses). Its *holes* are the corners under no blanket (the
satisfying assignments). A map from the system `B` on `n` variables to the system `C` on `m`
variables gives each of the `m` variables of `C` a literal over the variables of `B` (a variable of
`B`, possibly negated) or a constant. It induces a map of corners `{0,1}^n → {0,1}^m`. It is a
*morphism* when it sends every hole of `B` to a hole of `C`; equivalently, every blanket of `C`
pulled back along the map lies under the blankets of `B`. Then a refutation of `C` gives one of
`B` (`Hom.unsat_of_unsat`): to show `B` has no hole it is enough to show `C` has none.

**Why the maps must be structured.** If a morphism were merely the implication "`B` has a hole
⇒ `C` has a hole", or any function on hole sets, `Hom B C` would be inhabited exactly when `B`
has no hole or `C` has one, and the category would say nothing about proof length. The maps here
are substitutions of literals, composed by substitution. Even so, *existence* of a morphism is
still cheap to arrange (a constant map onto a hole of `C`, or any map at all when `B` has no
hole), so the content is in *how cheaply* the pull-backs can be checked:

* `CheapWithin σ k w`: there is a sieve run (`FamilySieveChecked`) from the blankets of
  `B`, of total size at most `k` and width at most `w`, after which every blanket of `C`, pulled
  back along `σ`, lies inside a single written-down face (`Absorbs`). Cheap maps compose, with
  the costs added (`CheapWithin.comp`): the run for the second map is pulled back along the
  first (`transport`). They form a wide subcategory (`cheapMorphisms`, `CheapCat`) and carry a
  cost functor to the monoid `(ℕ, +)` (`CostBoard`, `costFunctor`).

The ER/circuit variant (`Circ`, `ERBoard`) lets a variable of `C` be any formula over the variables
of `B`; literal maps embed into it by a functor (`toER`). -/

/-! ## The ER/circuit variant: variables mapped to formulas

**In plain terms.** In `BoardCat` every variable of the target system is a literal of the
source system. Extended resolution adds variables *defined* by formulas of old variables, so
its natural maps let a target variable be any formula over the source variables. Here a morphism
`B → C` of `ERBoard` is any map of corners that sends holes to holes; its *circuit cost* is the
size of formulas (`Circ`) computing its coordinates (`ERCheapWithin`). Formula sizes multiply
under composition (`ERCheapWithin.comp`). Literal maps embed by a functor (`toER`), at circuit
cost `2` per variable (`toER_cheap`). -/

/-! ## The rules of the file as morphisms

**In plain terms.** Each proof rule of the file moves between systems. Read as maps of cubes:

* **ER lifts** and **projections**: ; the Davis–Putnam elimination of a variable is the
  identity map onto the eliminated system, and back a map of corners (`dpHom`, `dpBackHom`).
* **Blocked blankets** (BCE/BCA). A blanket blocked on a variable passes the SR check with the
  flip of that variable as witness (`BlockedOn.srCheck`). So adding it is an SR step, and removing
  it is the inclusion morphism; both keep the answer (`BlockedOn.nonempty_iff`).
* **Bounded variable addition** (biclique factoring). The `a · b` blankets `αᵢ ∪ βⱼ` are
  replaced by the `a + b` blankets `αᵢ ∪ {z = 0}` and `βⱼ ∪ {z = 1}` on one new variable `z`
  (`bvaBoard`). The new system projects onto the old one by a literal map (`bvaProj`); the old one
  maps into the new one by a map of corners setting `z` to "some `αᵢ` holds" (`bvaHom`). -/

namespace Redundancy

namespace BoardCat

open CategoryTheory

variable {n : ℕ}

/-! ### Golden primes -/

/-- Every system with no hole has a sieve refutation (exponentially long in general; ). -/
theorem exists_sieve_refutation {F : Finset (Pattern n)} (h : patternHoles F = ∅) :
    ∃ L : List (Pattern n), FamilySieveChecked F L ∧ Pattern.empty n ∈ F ∪ L.toFinset := by
  obtain ⟨G', ⟨Ler, hc, rfl, hk, -⟩, hmem⟩ := ERReach.local (W := Finset.univ) n F
    (Pattern.empty n) (by simp [Pattern.support, Pattern.empty]) (Finset.subset_univ _)
    (fun v _ => by
      by_contra hno
      have hv : v ∈ patternHoles F := mem_patternHoles.mpr fun P hP hPv =>
        hno ⟨P, hP, Finset.subset_univ _, hPv⟩
      rw [h] at hv
      simp at hv)
  obtain ⟨L', hL', hfam, -⟩ := exists_familySieveChecked_of_erChecked Ler F hc hk
  exact ⟨L', hL', by rw [hfam]; exact hmem⟩

/-! ### Chains of cheap morphisms, and reductions -/

/-! ### Pigeonhole by chasing -/

/-! ### The compression question -/

end BoardCat

end Redundancy

/-! ## Invariants along morphisms: the lower-bound side

**In plain terms.** A lower bound for refuting a family of systems is a quantity that cheap maps
cannot lower much: if `B` maps cheaply to `C`, then `I B ≤ slack (cost) (I C)`. Then a system
with large `I` cannot reduce cheaply to a golden prime, whose `I` is a constant. This section
names that notion (`MonotoneAlong`) and proves it for: -/

