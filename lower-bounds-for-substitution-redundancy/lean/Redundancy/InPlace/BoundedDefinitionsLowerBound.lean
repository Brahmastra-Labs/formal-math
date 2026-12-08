import Redundancy.InPlace.BoundedDefinitions

/-!
# Lower bounds for in-place extended resolution with bounded definitions

The lower bounds of Proposition 11(b) applied to the fresh renaming, for definitions of bounded
support, depth or `𝔽₂`-degree (`DelERL.local_lowerBound`, `DelERL.depth_lowerBound`,
`DelERL.deg_lowerBound`); affine gates have degree one. Serves Corollary 12.
-/

namespace Redundancy

namespace ERDegree

open Finset DegreeSize DRATNonlin DRATDeg SolverCertificates HelperDepth LocalER ERDepth

variable {n m : ℕ}

/-- **A linear (affine) gate**: `g(1,1) = g(1,0) ⊕ g(0,1) ⊕ g(0,0)`, i.e. no `xy` term over
`𝔽₂`. Constants, projections, negations, XOR and XNOR. -/
def gateLin (g : Bool → Bool → Bool) : Bool :=
  g true true == xor (xor (g true false) (g false true)) (g false false)

/-- **The `𝔽₂` expansion of a binary gate**; the `xy` term is absent exactly for linear
gates. -/
theorem bitVal_gate (g : Bool → Bool → Bool) (x y : Bool) :
    bitVal (g x y) = bitVal (g false false) + (bitVal (g true false) + bitVal (g false false)) *
      bitVal x + (bitVal (g false true) + bitVal (g false false)) * bitVal y +
      (if gateLin g = true then 0 else bitVal x * bitVal y) := by
  unfold gateLin
  rcases h1 : g true true <;> rcases h2 : g true false <;> rcases h3 : g false true <;>
    rcases h4 : g false false <;> cases x <;> cases y <;> simp [h1, h2, h3, h4, bitVal] <;>
    decide

/-- The starting map has degree `≤ 1`: an original switch or the constant `false`. -/
theorem degLE_initMap (e : Fin n ↪ Fin m) (i : Fin m) :
    DegLE (ZMod 2) 1 (coordG (initMap e) i) := by
  classical
  set V := (univ : Finset (Fin n)).filter fun j => e j ∈ ({i} : Finset (Fin m)) with hVdef
  have hV : V.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [hVdef, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      at ha hb
    exact e.injective (ha.trans hb.symm)
  refine (degLE_of_junta (V := V) fun u v huv => ?_).mono hV
  unfold coordG
  rw [initMap_junta e i u v fun j hj => huv j (by
    simp only [hVdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)]

end ERDegree

end Redundancy

namespace Redundancy

namespace BoundedDefinitions

open Finset HelperDepth DeletionLemmas DeletionLowerBound LocalER ERDepth ERDegree DRATNonlin

open Cnf.Sparse SolverCertificates

variable {P N t : ℕ}

/-- The cone lower bound. -/
theorem DelERL.local_lowerBound {F : Finset (Pattern (N * 3))} (hF : ERLocalGoodF P N F) {s : ℕ}
    (hs : 1 ≤ s) (h8 : 8 * s ≤ pcDegree P N) {G : Finset (Pattern (N * 3 + t))}
    {lab : Fin (N * 3 + t) → Finset (Fin (N * 3 + t))} {k e : ℕ}
    (h : DelERL (fun x => {x}) coneG (fun A => A.card ≤ s)
      (F.image (Pattern.lift (cubeEmb (Nat.le_add_right (N * 3) t)))) G lab k e)
    (href : Pattern.empty _ ∈ G) :
    Real.exp (((pcDegree P N / (4 * s) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ s)) ≤
      ((2 * F.card + k : ℕ) : ℝ) := by
  have hn : N * 3 + t ≤ N * 3 + t + e := Nat.le_add_right _ _
  obtain ⟨L, hL, hsize, hok⟩ := h.erRefutes href hn le_rfl (fun x => {x}) coneG
    (fun B => B.card ≤ s) (fun A => A.image (cubeEmb hn)) (fun i => by simp)
    (fun _ A B => by simp [coneG, Finset.image_union])
    (fun A hA => by rw [Finset.card_image_of_injective _ (cubeEmb hn).injective]; exact hA)
    (fun j => by simp; omega)
  rw [image_lift_lift] at hL
  have := hF s _ _ L hs h8 hL (fun x => by rw [erCone_eq]; exact hok x)
  exact this.trans (by exact_mod_cast (by omega : 2 * F.card + faceERSize L ≤ 2 * F.card + k))

/-- The depth lower bound (`s = 2^h`). -/
theorem DelERL.depth_lowerBound {F : Finset (Pattern (N * 3))} (hF : ERDepthGoodF P N F) {h : ℕ}
    (h8 : 8 * 2 ^ h ≤ pcDegree P N) {G : Finset (Pattern (N * 3 + t))}
    {lab : Fin (N * 3 + t) → ℕ} {k e : ℕ}
    (hr : DelERL (fun _ => 0) depthG (fun a => a ≤ h)
      (F.image (Pattern.lift (cubeEmb (Nat.le_add_right (N * 3) t)))) G lab k e)
    (href : Pattern.empty _ ∈ G) :
    Real.exp (((pcDegree P N / (4 * 2 ^ h) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ 2 ^ h)) ≤
      ((2 * F.card + k : ℕ) : ℝ) := by
  have hn : N * 3 + t ≤ N * 3 + t + e := Nat.le_add_right _ _
  obtain ⟨L, hL, hsize, hok⟩ := hr.erRefutes href hn le_rfl (fun _ => 0) depthG
    (fun a => a ≤ h) id (fun _ => rfl) (fun _ _ _ => rfl) (fun _ hA => hA)
    (fun _ => Nat.zero_le _)
  rw [image_lift_lift] at hL
  have := hF h _ _ L h8 hL (fun x => by rw [erDepthFn_eq]; exact hok x)
  exact this.trans (by exact_mod_cast (by omega : 2 * F.card + faceERSize L ≤ 2 * F.card + k))

/-- The starting map, read on the larger cube of names: `extV`. -/
theorem initMap_cubeEmb {n₀ n' M : ℕ} (h₀ : n₀ ≤ M) (hn : n' ≤ M) (v : Vertex n₀) (i : Fin n') :
    initMap (cubeEmb h₀) v (cubeEmb hn i) = extV n' v i := by
  by_cases hi : (i : ℕ) < n₀
  · have e : cubeEmb hn i = cubeEmb h₀ ⟨i, hi⟩ := Fin.ext (by simp [cubeEmb])
    rw [e, initMap_apply]
    simp [extV, hi]
  · unfold initMap
    rw [Function.extend_apply']
    · simp [extV, hi]
    · rintro ⟨a, ha⟩
      have := congrArg Fin.val ha
      simp [cubeEmb] at this
      omega

/-- The degree lower bound. -/
theorem DelERL.deg_lowerBound {F : Finset (Pattern (N * 3))} (hF : ERDegGoodF P N F) {d : ℕ}
    (hd : 1 ≤ d) (h8 : 8 * d ≤ pcDegree P N) {G : Finset (Pattern (N * 3 + t))}
    {lab : Fin (N * 3 + t) → Vertex (N * 3 + t) → Bool} {k e : ℕ}
    (h : DelERL (fun x v => v x) funG (fun f => DegLE (ZMod 2) d fun v => bitVal (f v))
      (F.image (Pattern.lift (cubeEmb (Nat.le_add_right (N * 3) t)))) G lab k e)
    (href : Pattern.empty _ ∈ G) :
    Real.exp (((pcDegree P N / (4 * d) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)) ≤
      ((2 * F.card + k : ℕ) : ℝ) := by
  have hn : N * 3 + t ≤ N * 3 + t + e := Nat.le_add_right _ _
  have h₀ : N * 3 ≤ N * 3 + t + e := by omega
  obtain ⟨L, hL, hsize, hok⟩ := h.erRefutes href hn le_rfl
    (fun j v => initMap (cubeEmb h₀) v j) funG
    (fun f => DegLE (ZMod 2) d fun v => bitVal (f v)) (fun f v => f (extV (N * 3 + t) v))
    (fun i => by funext v; exact BoundedDefinitions.initMap_cubeEmb h₀ hn v i) (fun _ _ _ => rfl)
    (fun _ hA => degLE_comp_ext (by omega) hA)
    (fun j => (degLE_initMap (cubeEmb h₀) j).mono hd)
  rw [image_lift_lift] at hL
  refine (hF d _ _ L hd h8 hL fun i => ?_).trans
    (by exact_mod_cast (by omega : 2 * F.card + faceERSize L ≤ 2 * F.card + k))
  have e : coordG (mapAfter (initMap (cubeEmb h₀)) L) i =
      fun v => bitVal (labAfter (fun j v => initMap (cubeEmb h₀) v j) funG L i v) := by
    funext v
    rw [← BoundedDefinitions.mapAfter_eq]
    rfl
  rw [e]
  exact hok i

theorem degLE_var {n' : ℕ} (x : Fin n') :
    DegLE (ZMod 2) 1 fun v : Vertex n' => bitVal (v x) := by
  have e : (fun v : Vertex n' => bitVal (v x)) = lits (ZMod 2) {(x, true)} := by
    funext v
    unfold lits bitVal
    cases hv : v x <;> simp [hv]
  rw [e]
  exact degLE_lits (by simp)

theorem degLE_const {n' d : ℕ} (c : ZMod 2) : DegLE (ZMod 2) d fun _ : Vertex n' => c := by
  have e : (fun _ : Vertex n' => c) = c • lits (ZMod 2) ∅ := by
    funext v
    simp [lits]
  rw [e]
  exact Submodule.smul_mem _ c (degLE_lits (by simp))

/-- **An affine gate of two functions of degree `≤ 1` has degree `≤ 1`.** -/
theorem degLE_gate_of_lin {n' : ℕ} {g : Bool → Bool → Bool} (hg : gateLin g = true)
    {f₁ f₂ : Vertex n' → Bool} (h₁ : DegLE (ZMod 2) 1 fun v => bitVal (f₁ v))
    (h₂ : DegLE (ZMod 2) 1 fun v => bitVal (f₂ v)) :
    DegLE (ZMod 2) 1 fun v => bitVal (g (f₁ v) (f₂ v)) := by
  have e : (fun v => bitVal (g (f₁ v) (f₂ v))) =
      (fun _ => bitVal (g false false)) +
        (bitVal (g true false) + bitVal (g false false)) • (fun v => bitVal (f₁ v)) +
        (bitVal (g false true) + bitVal (g false false)) • (fun v => bitVal (f₂ v)) := by
    funext v
    rw [bitVal_gate g (f₁ v) (f₂ v), if_pos hg]
    simp
  rw [e]
  exact ((BoundedDefinitions.degLE_const _).add (Submodule.smul_mem _ _ h₁)).add
      (Submodule.smul_mem _ _ h₂)

end BoundedDefinitions

end Redundancy
