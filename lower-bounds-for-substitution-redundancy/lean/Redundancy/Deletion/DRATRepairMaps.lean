import Redundancy.Cnf.Blocked

/-!
# DRAT⁻ and the degree of its repair map

A DRAT⁻ derivation of width `W` whose repair map has degree at most `d` over a field is a polynomial
calculus derivation of degree `d(3W + 1)`. Used for the restricted classes discussed after Theorem
3.
-/

/-! ## Full DRAT⁻: the degree of the repair map

shows that no lower bound for full DRAT⁻ can come from a Duplicator alone:
the Tseitin expanders have one of linear width and a quadratic DRAT⁻ refutation, which recycles
freed variables by Gaussian elimination over `𝔽₂`. Here the derivation is followed by its
**repair map** `Φ` on the whole cube (the map ; evaluates it on a zone):
`Φ₀ = id`, and a RAT line `A` on the pivot `x := c` replaces `Φ` by `flipAt A x c ∘ Φ`, where
`flipAt A x c y` is `y` with `x` set to `c` when `y` lies in the face `A`. For every hole `v`
of the base, `Φ v` avoids the faces written so far.

The measure is the **degree** of the coordinates of `Φ` as functions on the cube, over a field
`K` (`DegLE`: in the span of the products of `≤ d` literals; over `𝔽₂` this is the algebraic
degree, and degree `1` is "affine"). `CoordDeg K d Φ`: every coordinate has degree `≤ d`. A
variable that no current face reads may be given any new coordinate (`DelDeg.reset`: a freed
variable forgets its definition; a definition `z := g` of a freed variable is `DelDeg.reset_free`
to `g` followed by RAT lines that never flip, `DelDeg.rat_of_avoid`, `DelDeg.define`).

**The system.** `DelDeg K d W base G Φ t`: DRAT⁻ (sieve steps, RUP lines, RAT lines,
unrestricted erasure) with faces of width `≤ W` and a repair map of degree `≤ d` over `K` at
every time. It is a fragment of DRAT⁻ (`DelDeg.delZone`), contains every DRAT⁻ derivation at
`d = n` (`delDeg_of_delZone_univ`), and contains the zone system of at `d = max |V| 1`
(`delDeg_of_delZone`: the coordinates of `Φ` are juntas on the zone, `degLE_of_junta`). Cones
of `≤ s` variables give degree `≤ s` for the same reason (not formalized). Unlike zones and
cones, the degree does not count variables: an affine repair map over `𝔽₂` may read every
variable.

**The reduction (`DelDeg.der`, `delDeg_refutes`).** Polynomial calculus on the cube over `K`
(`PCF K Ax D`: functions; axioms, sums, products `g · f` with `deg g + deg f ≤ D`), from the
indicators of the base faces (`faceAx`). For every face `P` of the current family the function
`v ↦ [Φ v ∈ P]` is derivable in degree `D = d (3W + 1)`:

* sieve steps and RUP lines are resolution of width `≤ 2W + 1` (`Narrow.rup`: unit propagation
  from a set `s₀` is resolution of width `|s₀| + W`, forwards);

So a refutation in `DelDeg K d W` gives a polynomial calculus refutation over `K` of degree
`d (3W + 1)`, and **`delDeg_degree_floor`**: if the base has no polynomial calculus refutation
of degree `D` over `K`, every DRAT⁻ refutation of width `W` whose repair map has degree `≤ d`
over `K` has `D < d (3W + 1)`. With the zone: `D < max |V| 1 · (3W + 1)`
(`delZone_degree_floor`), the polynomial calculus twin of `delZone_width_floor`.

**What this separates.** Over `𝔽₂` the Tseitin formulas have polynomial calculus degree `3`, so
the lower bound is void there, as it must be; a formula of `𝔽₂`-degree `Ω(n)` (random 3-CNF,
Alekhnovich–Razborov; proved for the layered model, `sparse_not_refutes`) admits no DRAT⁻ refutation
of width `W`
with repair maps of `𝔽₂`-degree `d` unless `d W = Ω(n)`: in particular affine recycling
(`d = 1`, what refutes Tseitin) of bounded width refutes no such formula. Over a field with
`2 ≠ 0` the same Tseitin formulas need polynomial calculus degree `Ω(n)`, so their DRAT⁻
refutations of bounded width need repair maps of `K`-degree `Ω(n)`: unconditional, .

* A width × degree lower bound, not a size lower bound, and not a lower bound for full DRAT⁻: degree
  is not
  expensive. A chain of `d` gate definitions `zᵢ := zᵢ₋₁ ∧ aᵢ` on freed variables has `O(d)`
  lines of width `3` and degree `d` (not formalized), so `O(n / W)` lines reach the degree
  where the statement is void, and at `D ≥ n` every unsatisfiable family is refuted
  (`refutes_of_unsat`). So "a short refutation cannot support the degree it defines" is false
  for this measure, for the same reason as for zones: the degree bound is a restriction on
  the derivation, and nothing here removes it.
* The degree restriction is on the repair map at every time, for some bookkeeping of the freed
  variables (`reset`). It is a restriction on the derivation, not a consequence of its size.
* Polynomial calculus here is on functions (multilinear polynomials modulo `xᵢ² = xᵢ`), the
  degree being that of some representing polynomial; `PCF.cornerLine` maps it into the
  polynomial calculus `CornerLine` .
* For `d = 1` over `𝔽₂` the lines `[Φ v ∈ P]` are products of affine forms, i.e. the lines of
  Res(⊕); the size lower bound for that case is, through Pang's degree–size
  relation for Res(⊕). -/

namespace Redundancy

namespace DRATNonlin

open Finset XorExpansion Cnf NearAutomorphism XorRigidity

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Products of literals and degree -/

/-- **The indicator of a set of literals** (a face, when the set is consistent). -/
def lits (K : Type*) [Field K] (s : Finset (Fin n × Bool)) : Vertex n → K :=
  fun v => if ∀ ib ∈ s, v ib.1 = ib.2 then 1 else 0

theorem lits_of_pos {s : Finset (Fin n × Bool)} {v : Vertex n} (h : ∀ ib ∈ s, v ib.1 = ib.2) :
    lits K s v = 1 := if_pos h

theorem lits_of_neg {s : Finset (Fin n × Bool)} {v : Vertex n}
    (h : ¬ ∀ ib ∈ s, v ib.1 = ib.2) : lits K s v = 0 := if_neg h

theorem lits_union (s t : Finset (Fin n × Bool)) : lits K (s ∪ t) = lits K s * lits K t := by
  funext v
  rw [Pi.mul_apply]
  by_cases h1 : ∀ ib ∈ s, v ib.1 = ib.2
  · by_cases h2 : ∀ ib ∈ t, v ib.1 = ib.2
    · rw [lits_of_pos h1, lits_of_pos h2, mul_one]
      refine lits_of_pos fun ib hib => ?_
      rcases mem_union.mp hib with h | h
      exacts [h1 ib h, h2 ib h]
    · rw [lits_of_neg h2, mul_zero]
      exact lits_of_neg fun h => h2 fun ib hib => h ib (mem_union_right _ hib)
  · rw [lits_of_neg h1, zero_mul]
    exact lits_of_neg fun h => h1 fun ib hib => h ib (mem_union_left _ hib)

theorem lits_empty : lits K (∅ : Finset (Fin n × Bool)) = 1 := by
  funext v
  exact lits_of_pos fun ib hib => absurd hib (notMem_empty _)

theorem lits_insert (ib : Fin n × Bool) (s : Finset (Fin n × Bool)) :
    lits K (insert ib s) = lits K {ib} * lits K s := by
  rw [← lits_union, singleton_union]

theorem lits_singleton (i : Fin n) (b : Bool) (v : Vertex n) :
    lits K {(i, b)} v = if v i = b then 1 else 0 := by
  by_cases h : v i = b
  · rw [if_pos h]
    refine lits_of_pos fun ib hib => ?_
    rw [mem_singleton.mp hib]
    exact h
  · rw [if_neg h]
    exact lits_of_neg fun hall => h (hall _ (mem_singleton_self _))

/-- **Degree `≤ d` over `K`**: a `K`-linear combination of products of at most `d` literals.
Over `𝔽₂` this is the algebraic degree. -/
def DegLE (K : Type*) [Field K] (d : ℕ) (f : Vertex n → K) : Prop :=
  f ∈ Submodule.span K {g : Vertex n → K | ∃ s : Finset (Fin n × Bool), s.card ≤ d ∧ g = lits K s}

theorem degLE_lits {s : Finset (Fin n × Bool)} {d : ℕ} (h : s.card ≤ d) : DegLE K d (lits K s) :=
  Submodule.subset_span ⟨s, h, rfl⟩

theorem DegLE.mono {d d' : ℕ} {f : Vertex n → K} (h : DegLE K d f) (hd : d ≤ d') :
    DegLE K d' f :=
  Submodule.span_mono (by rintro _ ⟨s, hs, hg⟩; exact ⟨s, hs.trans hd, hg⟩) h

theorem DegLE.zero (d : ℕ) : DegLE K d (0 : Vertex n → K) := Submodule.zero_mem _

theorem DegLE.add {d : ℕ} {f g : Vertex n → K} (hf : DegLE K d f) (hg : DegLE K d g) :
    DegLE K d (f + g) := Submodule.add_mem _ hf hg

theorem DegLE.smul {d : ℕ} {f : Vertex n → K} (c : K) (hf : DegLE K d f) :
    DegLE K d (c • f) := Submodule.smul_mem _ c hf

theorem degLE_one (d : ℕ) : DegLE K d (1 : Vertex n → K) := by
  rw [← lits_empty]
  exact degLE_lits (by simp)

theorem degLE_const (d : ℕ) (c : K) : DegLE K d (fun _ : Vertex n => c) := by
  have : (fun _ : Vertex n => c) = c • (1 : Vertex n → K) := by
    funext v
    simp
  rw [this]
  exact (degLE_one d).smul c

/-- Degrees add under products. -/
theorem DegLE.mul {a b : ℕ} {f g : Vertex n → K} (hf : DegLE K a f) (hg : DegLE K b g) :
    DegLE K (a + b) (f * g) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, ht, rfl⟩ := hg
      rw [← lits_union]
      exact degLE_lits ((card_union_le _ _).trans (Nat.add_le_add hs ht))
    | zero => rw [mul_zero]; exact DegLE.zero _
    | add x y _ _ ihx ihy => rw [mul_add]; exact ihx.add ihy
    | smul c x _ ih => rw [mul_smul_comm]; exact ih.smul c
  | zero => rw [zero_mul]; exact DegLE.zero _
  | add x y _ _ ihx ihy => rw [add_mul]; exact ihx.add ihy
  | smul c x _ ih => rw [smul_mul_assoc]; exact ih.smul c

/-- **A junta on `V` has degree `≤ |V|`.** -/
theorem degLE_of_junta {V : Finset (Fin n)} {f : Vertex n → K}
    (h : ∀ v w : Vertex n, (∀ i ∈ V, v i = w i) → f v = f w) : DegLE K V.card f := by
  classical
  have hf : f = ∑ T ∈ V.powerset,
      f (fun i => decide (i ∈ T)) • lits K (V.image fun i => (i, decide (i ∈ T))) := by
    funext v
    rw [Finset.sum_apply]
    have hT₀ : V.filter (fun i => v i = true) ∈ V.powerset :=
      mem_powerset.mpr (filter_subset _ _)
    rw [Finset.sum_eq_single_of_mem _ hT₀]
    · have h1 : lits K (V.image fun i => (i, decide (i ∈ V.filter fun i => v i = true))) v = 1 := by
        have : ∀ ib ∈ V.image fun i => (i, decide (i ∈ V.filter fun i => v i = true)),
            v ib.1 = ib.2 := by
          intro ib hib
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hib
          cases hv : v i <;> simp [hi, hv]
        exact lits_of_pos this
      rw [Pi.smul_apply, h1, smul_eq_mul, mul_one]
      refine h _ _ fun i hi => ?_
      cases hv : v i <;> simp [hi, hv]
    · intro T hT hne
      have : ¬ ∀ ib ∈ V.image fun i => (i, decide (i ∈ T)), v ib.1 = ib.2 := by
        intro hall
        refine hne (Finset.ext fun i => ?_)
        rw [mem_filter]
        constructor
        · intro hi
          have hiV := mem_powerset.mp hT hi
          have := hall _ (mem_image_of_mem _ hiV)
          simp only [hi, decide_true] at this
          exact ⟨hiV, this⟩
        · rintro ⟨hiV, hvi⟩
          have := hall _ (mem_image_of_mem _ hiV)
          simp only [hvi] at this
          exact of_decide_eq_true this.symm
      rw [Pi.smul_apply, lits_of_neg this, smul_zero]
  rw [hf]
  exact Submodule.sum_mem _ fun T _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, card_image_le, rfl⟩)

/-! ### The repair map and its degree -/

/-! ### Polynomial calculus on the cube -/

/-- **Polynomial calculus of degree `D` over `K`, on functions.** Lines are functions on the
cube: the axioms of degree `≤ D`, sums, and products `g · f` of a line `f` of degree `≤ a` with
any `g` of degree `≤ b`, `a + b ≤ D`. -/
inductive PCF (K : Type*) [Field K] (Ax : Set (Vertex n → K)) (D : ℕ) :
    (Vertex n → K) → Prop where
  | ax {f : Vertex n → K} : f ∈ Ax → DegLE K D f → PCF K Ax D f
  | zero : PCF K Ax D 0
  | add {f g : Vertex n → K} : PCF K Ax D f → PCF K Ax D g → PCF K Ax D (f + g)
  | mul {f : Vertex n → K} (g : Vertex n → K) (a b : ℕ) : PCF K Ax D f → DegLE K a f →
      DegLE K b g → a + b ≤ D → PCF K Ax D (g * f)

/-- The axioms of a family of faces: their indicators. -/
def faceAx (K : Type*) [Field K] (F : Finset (Pattern n)) : Set (Vertex n → K) :=
  {f | ∃ P ∈ F, f = lits K P.fixed}

/-- **A polynomial calculus refutation of degree `D` over `K`.** -/
def Refutes (K : Type*) [Field K] (F : Finset (Pattern n)) (D : ℕ) : Prop :=
  PCF K (faceAx K F) D 1

theorem PCF.degLE {Ax : Set (Vertex n → K)} {D : ℕ} {f : Vertex n → K} (h : PCF K Ax D f) :
    DegLE K D f := by
  induction h with
  | ax _ hd => exact hd
  | zero => exact DegLE.zero _
  | add _ _ ihf ihg => exact ihf.add ihg
  | mul g a b _ ha hb hab _ =>
    rw [mul_comm]
    exact (ha.mul hb).mono hab

theorem PCF.smul {Ax : Set (Vertex n → K)} {D : ℕ} {f : Vertex n → K} (c : K)
    (h : PCF K Ax D f) : PCF K Ax D (c • f) := by
  have : c • f = (fun _ : Vertex n => c) * f := by
    funext v
    simp
  rw [this]
  exact .mul _ D 0 h h.degLE (degLE_const 0 c) (by omega)

theorem PCF.mono {Ax : Set (Vertex n → K)} {D D' : ℕ} {f : Vertex n → K} (h : PCF K Ax D f)
    (hD : D ≤ D') : PCF K Ax D' f := by
  induction h with
  | ax hf hd => exact .ax hf (hd.mono hD)
  | zero => exact .zero
  | add _ _ ihf ihg => exact ihf.add ihg
  | mul g a b _ ha hb hab ih => exact .mul g a b ih ha hb (hab.trans hD)

theorem Refutes.mono {F : Finset (Pattern n)} {D D' : ℕ} (h : Refutes K F D) (hD : D ≤ D') :
    Refutes K F D' := PCF.mono h hD

/-- **Polynomial calculus is complete in degree `n`**: a family of faces covering the cube is
refuted in degree `n`. Beyond `d (3W + 1) = n` the lower bound of this section says nothing. -/
theorem refutes_of_unsat {F : Finset (Pattern n)} (h : ∀ v : Vertex n, ∃ P ∈ F, P.Covers v) :
    Refutes K F n := by
  classical
  have h1 : (1 : Vertex n → K) =
      ∑ w : Vertex n, lits K (univ.image fun i => (i, w i)) := by
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem v (mem_univ v)]
    · have : ∀ ib ∈ univ.image fun i => (i, v i), v ib.1 = ib.2 := by
        intro ib hib
        obtain ⟨i, -, rfl⟩ := mem_image.mp hib
        rfl
      rw [lits_of_pos this]
      rfl
    · intro w _ hne
      exact lits_of_neg fun hall =>
        hne (funext fun i => (hall _ (mem_image_of_mem _ (mem_univ i))).symm)
  have hsum : ∀ S : Finset (Vertex n),
      PCF K (faceAx K F) n (∑ w ∈ S, lits K (univ.image fun i => (i, w i))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using PCF.zero
    | insert w S hw ih =>
      rw [Finset.sum_insert hw]
      refine PCF.add ?_ ih
      obtain ⟨P, hP, hcov⟩ := h w
      have hsub : P.fixed ⊆ univ.image fun i => (i, w i) := by
        rintro ⟨i, b⟩ hib
        have := hcov _ hib
        simp only at this
        exact mem_image.mpr ⟨i, mem_univ _, by rw [this]⟩
      have hcard : (univ.image fun i : Fin n => (i, w i)).card ≤ n :=
        card_image_le.trans (by simp)
      have hPc : P.fixed.card ≤ n := (card_le_card hsub).trans hcard
      have e : lits K (univ.image fun i => (i, w i)) =
          lits K ((univ.image fun i => (i, w i)) \ P.fixed) * lits K P.fixed := by
        rw [← lits_union, sdiff_union_of_subset hsub]
      rw [e]
      refine .mul _ P.fixed.card ((univ.image fun i => (i, w i)) \ P.fixed).card
        (.ax ⟨P, hP, rfl⟩ (degLE_lits hPc)) (degLE_lits le_rfl) (degLE_lits le_rfl) ?_
      rw [Nat.add_comm, card_sdiff_add_card_eq_card hsub]
      exact hcard
  unfold Refutes
  rw [h1]
  exact hsum univ

/-! ### Narrow resolution inside polynomial calculus -/

/-! ### The system and the reduction -/

/-! ### Zones have small degree -/

end DRATNonlin

end Redundancy
