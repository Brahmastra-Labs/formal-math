import Redundancy.OtherSystems.ERDepth

/-!
# Extended resolution with low-degree extension variables

Extended resolution whose extension variables are functions of `𝔽₂`-degree at most `d` of the
formula's variables, with any number of them, is `Res(PC_d)` over `𝔽₂` with linear overhead
(`ERDegAtMost`). Serves Proposition 11(b).
-/

/-! ## Low-degree ER inside `Res(PC_d)`

replays an ER refutation through the canonical map
`mapAfter (initMap e) L` (each helper reads its gate of the original variables) and needs only
that the variables read by the lines have `𝔽₂`-degree `≤ d` along the run (`ERDegAlong d`).
Since a definition must use a fresh variable, a variable read by a line is never redefined
afterwards, so its coordinate along the run is its coordinate in the **final** map
(`mapAfter_of_mem_support`). Hence the clean class:

* `ERDegAtMost d e L`: every coordinate of the final canonical map has degree `≤ d` — every
  helper is a degree-`≤ d` function of the originals, whatever its cone (support) or nesting.
  **`erDegAtMost_pRefutation`**: such a refutation is a `Res(PC_d)` refutation of the system on
  its own variables, multipliers of degree `≤ 3d`, `≤ 2 |F| + faceERSize L` lines.

**Gates.** A binary gate `g` is *linear* (`gateLin g`) when it is affine over `𝔽₂`
(`g(1,1) = g(1,0) ⊕ g(0,1) ⊕ g(0,0)`): constants, projections, negations, XOR, XNOR. Every
other gate (AND, OR, NAND, NOR, implications, …) has the `xy` term (`bitVal_gate`).

**Sanity.** -/

namespace Redundancy

namespace ERDegree

open Finset DegreeSize DRATNonlin DRATDeg SolverCertificates HelperDepth LocalER ERDepth

variable {n m : ℕ}

/-! ### The final map -/

theorem mapAfter_cons (Φ : Vertex n → Vertex m) (s : FaceERStep m) (L : List (FaceERStep m)) :
    mapAfter Φ (s :: L) = mapAfter (stepMap Φ s) L := rfl

/-- **A variable read by the family is never overwritten later in a checked run.** -/
theorem mapAfter_of_mem_support :
    ∀ (L : List (FaceERStep m)) (G : Finset (Pattern m)) (Φ : Vertex n → Vertex m),
      ERChecked G L → ∀ P ∈ G, ∀ i ∈ P.support, ∀ v, mapAfter Φ L v i = Φ v i
  | [], _, _, _, _, _, _, _, _ => rfl
  | .sieve A :: L, G, Φ, hch, P, hP, i, hi, v =>
    mapAfter_of_mem_support L _ Φ hch.2 P (Finset.mem_insert_of_mem hP) i hi v
  | .extend z a b g :: L, G, Φ, hch, P, hP, i, hi, v => by
    have h := mapAfter_of_mem_support L _ (stepMap Φ (.extend z a b g)) hch.2 P
      (Finset.mem_union_left _ hP) i hi v
    have hne : i ≠ z := fun h' => hch.1.2.2 P hP (h' ▸ hi)
    rw [mapAfter_cons, h]
    simp only [stepMap, Function.update_of_ne hne]

/-- **Final degree gives the degree hypothesis along the run.** -/
theorem erDegAlong_of_final {d : ℕ} :
    ∀ (L : List (FaceERStep m)) (G : Finset (Pattern m)) (Φ : Vertex n → Vertex m),
      ERChecked G L → (∀ i, DegLE (ZMod 2) d (coordG (mapAfter Φ L) i)) →
      ERDegAlong d G Φ L := by
  have fam : ∀ (L : List (FaceERStep m)) (G : Finset (Pattern m)) (Φ : Vertex n → Vertex m),
      ERChecked G L → (∀ i, DegLE (ZMod 2) d (coordG (mapAfter Φ L) i)) → FamDeg d G Φ := by
    intro L G Φ hch hd P hP ib hib
    have hi : ib.1 ∈ P.support := (P.mem_support_iff _).mpr ⟨ib.2, hib⟩
    have e : coordG Φ ib.1 = coordG (mapAfter Φ L) ib.1 := by
      funext v
      simp only [coordG, mapAfter_of_mem_support L G Φ hch P hP ib.1 hi v]
    rw [e]
    exact hd _
  intro L
  induction L with
  | nil => intro G Φ hch hd; exact fam [] G Φ hch hd
  | cons s L ih => intro G Φ hch hd; exact ⟨fam _ G Φ hch hd, ih _ _ hch.2 hd⟩

/-- **`ERDegAtMost d e L`: every helper has `𝔽₂`-degree `≤ d`** as a function of the original
variables (every coordinate of the final canonical map). No bound on the number of helpers,
their cones or their nesting. -/
def ERDegAtMost (d : ℕ) (e : Fin n ↪ Fin m) (L : List (FaceERStep m)) : Prop :=
  ∀ i, DegLE (ZMod 2) d (coordG (mapAfter (initMap e) L) i)

/-- **`erDegAtMost_pRefutation`: degree-`d` ER is `Res(PC_d)`.** An ER refutation of the
system placed in an `m`-cube, all of whose helpers have degree `≤ d`, gives a `Res(PC_d)`
refutation of the system on its own `n` variables, multipliers of degree `≤ 3d`, with at most
`2 |F| + faceERSize L` lines. -/
theorem erDegAtMost_pRefutation {d : ℕ} (hd : 1 ≤ d) (e : Fin n ↪ Fin m)
    {F : Finset (Pattern n)} {L : List (FaceERStep m)} (h : FaceERRefutes (F.image
        (Pattern.lift e)) L)
    (hdeg : ERDegAtMost d e L) :
    ∃ Lp : List (PLine n), PRefutation d (3 * d) F Lp ∧ Lp.length ≤ 2 * F.card + faceERSize L :=
  erDeg_pRefutation hd e h (erDegAlong_of_final L _ _ h.1 hdeg)

/-! ### Gates and the degree tracker -/

/-! ### Multiplicative depth -/

/-! ### Sanity: an XOR chain of full support, and OR-chains -/

end ERDegree

end Redundancy
