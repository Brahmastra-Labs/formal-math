import Redundancy.OtherSystems.StandardMonomials

/-!
# Kernel growth and the common multiplier

Pang's Lemma 4.2 and Theorem 4.3 at `p = 2`, `d = 1`, with the kernel-separation argument. Serves
Proposition 11(b) and the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Kernel growth and the common multiplier, over `𝔽₂`

`C` is a subspace of functions on the cube absorbing multiplication within
degree `D` (`Absorbing`; the degree-`D` consequences of a formula). For a list `G` of
functions of degree `≤ 1` and a function `P`, `Zk C P G k` is the space of `u` of degree `≤ k`
with `P · g · u ∈ C` for every `g ∈ G`, and `cP C P G k` its codimension in degree `≤ k`: the
rank of the error map.

* `ann_step1`: for `q`, `r` of degree `≤ 1` the annihilators of `q`, `q + r`, `r` are
  independent modulo their common part (Conneryd, Step 1; over `𝔽₂` the separating
  polynomial is `q r`).
* `ann_step2`: some `q` in the span of `G` has
  `2 dim (U ∩ ann q) ≤ dim U + dim (U ∩ ⋂_g ann g)` (Step 2, as an existence statement proved
  by induction on `G`; no averaging).
* **`gain`**: some `q` in the span of `G` has
  `2 (n + 1) · cP (P (1 + q)) K + K · cP P K ≤ 2 (n + 1) · cP P K` (`ann_step2` on degree
  `K - 1`, the kernel `Z_P(K) + q V_{K-1}` of the new error map, and `macaulay_step`).
* **`exists_approx`**: after `t` factors, `P` of degree `≤ t` with `1 + P` a combination
  `∑ U_g g`, `deg U_g ≤ t` (`errSpan`), and
  `(2 (n + 1))^t · cP P K ≤ (2 (n + 1) - K)^t · hDim C K`.
* **`exists_common_multiplier`**: if the ranks of the lines sum to less than
  `hDim C K = dim V_K / (C ∩ V_K)`, some `f` of degree `≤ K` outside `C` has
  `P_A · g · f ∈ C` for every line `A` and every `g ∈ G A`.

**Not claimed.** Only `p = 2` and linear `g`; the general prime needs the rank specialization
of Pang's Section 3 or Conneryd's Step 1 with `Ψ_a`, not formalized. -/

namespace Redundancy

namespace DegreeSize

open Finset ARLowerBound DRATNonlin Module

variable {n : ℕ}

/-! ### Linear algebra -/

/-- Rank–nullity on a subspace. -/
theorem finrank_map_add_finrank_inf_ker {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K ↥(S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at h
  exact h

/-- Adding the image of `U` to `Z` gains at least `dim U` minus the part of `U` sent into `Z`. -/
theorem finrank_add_le_sup_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : V →ₗ[K] V) (Z U : Submodule K V) :
    finrank K Z + finrank K U ≤
      finrank K ↥(Z ⊔ U.map φ) + finrank K ↥(U ⊓ Z.comap φ) := by
  have h1 := finrank_map_add_finrank_inf_ker φ U
  have h2 := finrank_map_add_finrank_inf_ker φ (U ⊓ Z.comap φ)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq Z (U.map φ)
  have h4 : finrank K ↥(Z ⊓ U.map φ) ≤ finrank K ↥((U ⊓ Z.comap φ).map φ) := by
    refine Submodule.finrank_mono ?_
    rintro y ⟨hyZ, u, hu, rfl⟩
    exact ⟨u, ⟨hu, hyZ⟩, rfl⟩
  have h5 : finrank K ↥(U ⊓ LinearMap.ker φ) ≤
      finrank K ↥((U ⊓ Z.comap φ) ⊓ LinearMap.ker φ) := by
    refine Submodule.finrank_mono ?_
    rintro u ⟨hu, hk⟩
    refine ⟨⟨hu, ?_⟩, hk⟩
    change φ u ∈ Z
    rw [LinearMap.mem_ker.mp hk]
    exact Z.zero_mem
  omega

theorem f2_mul_self (f : Vertex n → ZMod 2) : f * f = f := by
  funext v
  rw [Pi.mul_apply]
  generalize f v = a
  revert a
  decide

theorem f2_add_self (f : Vertex n → ZMod 2) : f + f = 0 := by
  funext v
  rw [Pi.add_apply, Pi.zero_apply]
  generalize f v = a
  revert a
  decide

/-! ### Consequence spaces and annihilators -/

/-- **A consequence space of degree `D`**: a subspace absorbing multiplication within degree
`D` (the lines of a degree-`D` polynomial calculus). -/
structure Absorbing (C : Submodule (ZMod 2) (Vertex n → ZMod 2)) (D : ℕ) : Prop where
  mul : ∀ {f g : Vertex n → ZMod 2} {a b : ℕ}, f ∈ C → DegLE (ZMod 2) a f →
    DegLE (ZMod 2) b g → a + b ≤ D → g * f ∈ C

/-- **The annihilator** of the errors `P · g · m`, `g ∈ G`, modulo `C`. -/
def ann (C : Submodule (ZMod 2) (Vertex n → ZMod 2)) (P : Vertex n → ZMod 2)
    (G : List (Vertex n → ZMod 2)) (m : Vertex n → ZMod 2) :
    Submodule (ZMod 2) (Vertex n → ZMod 2) where
  carrier := {u | ∀ g ∈ G, P * g * m * u ∈ C}
  add_mem' := fun ha hb g hg => by rw [mul_add]; exact C.add_mem (ha g hg) (hb g hg)
  zero_mem' := fun g _ => by rw [mul_zero]; exact C.zero_mem
  smul_mem' := fun c u hu g hg => by rw [mul_smul_comm]; exact C.smul_mem c (hu g hg)

/-- The common annihilator over a list of multipliers. -/
def annAll (C : Submodule (ZMod 2) (Vertex n → ZMod 2)) (P : Vertex n → ZMod 2)
    (G gs : List (Vertex n → ZMod 2)) : Submodule (ZMod 2) (Vertex n → ZMod 2) where
  carrier := {u | ∀ m ∈ gs, u ∈ ann C P G m}
  add_mem' := fun ha hb m hm => (ann C P G m).add_mem (ha m hm) (hb m hm)
  zero_mem' := fun m _ => (ann C P G m).zero_mem
  smul_mem' := fun c _ hu m hm => (ann C P G m).smul_mem c (hu m hm)

variable {C : Submodule (ZMod 2) (Vertex n → ZMod 2)} {D : ℕ}

/-- **Separating kernels** (Conneryd, Step 1, at `p = 2`). -/
theorem ann_step1 (hC : Absorbing C D) {P : Vertex n → ZMod 2}
    {G : List (Vertex n → ZMod 2)} {a k : ℕ} (hP : DegLE (ZMod 2) a P)
    (hG : ∀ g ∈ G, DegLE (ZMod 2) 1 g) {U : Submodule (ZMod 2) (Vertex n → ZMod 2)}
    (hU : U ≤ degSub (ZMod 2) n k) {q r : Vertex n → ZMod 2} (hq : DegLE (ZMod 2) 1 q)
    (hr : DegLE (ZMod 2) 1 r) (hD : a + k + 3 ≤ D) :
    finrank (ZMod 2) ↥(U ⊓ ann C P G q) + finrank (ZMod 2) ↥(U ⊓ ann C P G (q + r)) +
        finrank (ZMod 2) ↥(U ⊓ ann C P G r) ≤
      finrank (ZMod 2) U + 2 * finrank (ZMod 2) ↥(U ⊓ ann C P G q ⊓ ann C P G r) := by
  set L0 := U ⊓ ann C P G q with hL0
  set L1 := U ⊓ ann C P G (q + r) with hL1
  set Li := U ⊓ ann C P G r with hLi
  set J := U ⊓ ann C P G q ⊓ ann C P G r with hJ
  have hdeg : ∀ {u : Vertex n → ZMod 2}, u ∈ U → ∀ g ∈ G, ∀ m : Vertex n → ZMod 2,
      DegLE (ZMod 2) 1 m → DegLE (ZMod 2) (a + 1 + 1 + k) (P * g * m * u) :=
    fun hu g hg m hm =>
      (((hP.mul (hG g hg)).mul hm).mul (degLE_iff_mem_degSub.mpr (hU hu)))
  have h1 : L0 ⊓ L1 ≤ J := by
    rintro x ⟨⟨hxU, hx0⟩, ⟨-, hx1⟩⟩
    refine ⟨⟨hxU, hx0⟩, fun g hg => ?_⟩
    have e : P * g * r * x = P * g * (q + r) * x - P * g * q * x := by ring
    rw [e]
    exact C.sub_mem (hx1 g hg) (hx0 g hg)
  have h2 : (L0 ⊔ L1) ⊓ Li ≤ J := by
    rintro x ⟨hx01, hxi⟩
    obtain ⟨u0, hu0, u1, hu1, rfl⟩ := Submodule.mem_sup.mp hx01
    have hu1r : ∀ g ∈ G, P * g * r * u1 ∈ C := by
      intro g hg
      have A1 := hC.mul (hxi.2 g hg) (hdeg (U.add_mem hu0.1 hu1.1) g hg r hr) hq (by omega)
      have A2 := hC.mul (hu0.2 g hg) (hdeg hu0.1 g hg q hq) hr (by omega)
      have A3 := hC.mul (hu1.2 g hg) (hdeg hu1.1 g hg (q + r) (hq.add hr)) hr (by omega)
      have hrr := f2_mul_self r
      have e : P * g * r * u1 = r * (P * g * (q + r) * u1) -
          (q * (P * g * r * (u0 + u1)) - r * (P * g * q * u0)) := by
        linear_combination (-(P * g * u1)) * hrr
      rw [e]
      exact C.sub_mem A3 (C.sub_mem A1 A2)
    have hu1q : ∀ g ∈ G, P * g * q * u1 ∈ C := by
      intro g hg
      have e : P * g * q * u1 = P * g * (q + r) * u1 - P * g * r * u1 := by ring
      rw [e]
      exact C.sub_mem (hu1.2 g hg) (hu1r g hg)
    have hu0r : ∀ g ∈ G, P * g * r * u0 ∈ C := by
      intro g hg
      have e : P * g * r * u0 = P * g * r * (u0 + u1) - P * g * r * u1 := by ring
      rw [e]
      exact C.sub_mem (hxi.2 g hg) (hu1r g hg)
    exact J.add_mem ⟨⟨hu0.1, hu0.2⟩, hu0r⟩ ⟨⟨hu1.1, hu1q⟩, hu1r⟩
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq L0 L1
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (L0 ⊔ L1) Li
  have m1 := Submodule.finrank_mono h1
  have m2 := Submodule.finrank_mono h2
  have m3 : finrank (ZMod 2) ↥(L0 ⊔ L1 ⊔ Li) ≤ finrank (ZMod 2) U :=
    Submodule.finrank_mono (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)
  omega

/-- **A good combination exists** (Conneryd, Step 2, at `p = 2`, as an existence statement):
some `q` in the span of `gs` has `2 dim (U ∩ ann q) ≤ dim U + dim (U ∩ ⋂ ann g)`. -/
theorem ann_step2 (hC : Absorbing C D) {P : Vertex n → ZMod 2}
    {G : List (Vertex n → ZMod 2)} {a k : ℕ} (hP : DegLE (ZMod 2) a P)
    (hG : ∀ g ∈ G, DegLE (ZMod 2) 1 g) (hD : a + k + 3 ≤ D) :
    ∀ gs : List (Vertex n → ZMod 2), (∀ g ∈ gs, DegLE (ZMod 2) 1 g) →
      ∀ U : Submodule (ZMod 2) (Vertex n → ZMod 2), U ≤ degSub (ZMod 2) n k →
        ∃ q, q ∈ Submodule.span (ZMod 2) {g | g ∈ gs} ∧ DegLE (ZMod 2) 1 q ∧
          2 * finrank (ZMod 2) ↥(U ⊓ ann C P G q) ≤
            finrank (ZMod 2) U + finrank (ZMod 2) ↥(U ⊓ annAll C P G gs) := by
  intro gs
  induction gs with
  | nil =>
    intro _ U _
    refine ⟨0, Submodule.zero_mem _, DegLE.zero 1, ?_⟩
    have h1 : finrank (ZMod 2) ↥(U ⊓ ann C P G 0) ≤ finrank (ZMod 2) U :=
      Submodule.finrank_mono inf_le_left
    have h2 : finrank (ZMod 2) U ≤ finrank (ZMod 2) ↥(U ⊓ annAll C P G []) :=
      Submodule.finrank_mono (le_inf le_rfl fun u _ m hm => absurd hm List.not_mem_nil)
    omega
  | cons r gs ih =>
    intro hgs U hU
    have hr : DegLE (ZMod 2) 1 r := hgs r List.mem_cons_self
    obtain ⟨q, hqs, hq, hq2⟩ := ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg))
      (U ⊓ ann C P G r) (inf_le_left.trans hU)
    have hs1 := ann_step1 hC hP hG hU hq hr hD
    have m4 : finrank (ZMod 2) ↥(U ⊓ ann C P G q ⊓ ann C P G r) ≤
        finrank (ZMod 2) ↥(U ⊓ ann C P G r ⊓ ann C P G q) :=
      Submodule.finrank_mono fun u hu => ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩
    have m5 : finrank (ZMod 2) ↥(U ⊓ ann C P G r ⊓ annAll C P G gs) ≤
        finrank (ZMod 2) ↥(U ⊓ annAll C P G (r :: gs)) := by
      refine Submodule.finrank_mono fun u hu => ⟨hu.1.1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hu.1.2
      · exact hu.2 m hm
    have hsub : Submodule.span (ZMod 2) {g | g ∈ gs} ≤
        Submodule.span (ZMod 2) {g | g ∈ r :: gs} :=
      Submodule.span_mono fun g hg => List.mem_cons_of_mem _ hg
    have hrs : r ∈ Submodule.span (ZMod 2) {g | g ∈ r :: gs} :=
      Submodule.subset_span List.mem_cons_self
    by_cases hc : 2 * finrank (ZMod 2) ↥(U ⊓ ann C P G q) ≤
        finrank (ZMod 2) U + finrank (ZMod 2) ↥(U ⊓ annAll C P G (r :: gs))
    · exact ⟨q, hsub hqs, hq, hc⟩
    · exact ⟨q + r, Submodule.add_mem _ (hsub hqs) hrs, hq.add hr, by omega⟩

/-! ### The gain of one factor -/

/-- The multipliers of degree `≤ k` that put every error `P · g` in `C`. -/
def Zk (C : Submodule (ZMod 2) (Vertex n → ZMod 2)) (P : Vertex n → ZMod 2)
    (G : List (Vertex n → ZMod 2)) (k : ℕ) : Submodule (ZMod 2) (Vertex n → ZMod 2) :=
  ann C P G 1 ⊓ degSub (ZMod 2) n k

/-- **The rank of the error map** on degree `≤ k`. -/
noncomputable def cP (C : Submodule (ZMod 2) (Vertex n → ZMod 2)) (P : Vertex n → ZMod 2)
    (G : List (Vertex n → ZMod 2)) (k : ℕ) : ℕ :=
  finrank (ZMod 2) (degSub (ZMod 2) n k) - finrank (ZMod 2) ↥(Zk C P G k)

/-- The dimension of degree `≤ k` modulo `C`. -/
noncomputable def hDim (C : Submodule (ZMod 2) (Vertex n → ZMod 2)) (k : ℕ) : ℕ :=
  finrank (ZMod 2) (degSub (ZMod 2) n k) - finrank (ZMod 2) ↥(C ⊓ degSub (ZMod 2) n k)

theorem finrank_Zk_le (P : Vertex n → ZMod 2) (G : List (Vertex n → ZMod 2)) (k : ℕ) :
    finrank (ZMod 2) ↥(Zk C P G k) ≤ finrank (ZMod 2) (degSub (ZMod 2) n k) :=
  Submodule.finrank_mono inf_le_right

theorem degLE_xfn (j : Fin n) : DegLE (ZMod 2) 1 (fun v : Vertex n => cubePoint (ZMod 2) v j) := by
  have e : (fun v : Vertex n => cubePoint (ZMod 2) v j) = lits (ZMod 2) {(j, true)} := by
    funext v
    rw [lits_singleton]
    rfl
  rw [e]
  exact degLE_lits (by simp)

/-- **Approximation gain** (Pang, Lemma 4.2 with Lemma 4.1, at `p = 2`, `d = 1`): one more
factor `1 + q` shrinks the rank by the factor `1 - K / (2 (n + 1))`. -/
theorem gain (hC : Absorbing C D) {P : Vertex n → ZMod 2} {G : List (Vertex n → ZMod 2)}
    {a Kk : ℕ} (hP : DegLE (ZMod 2) a P) (hG : ∀ g ∈ G, DegLE (ZMod 2) 1 g) (hK : 1 ≤ Kk)
    (hKn : Kk ≤ n) (hD : a + Kk + 2 ≤ D) :
    ∃ q, q ∈ Submodule.span (ZMod 2) {g | g ∈ G} ∧ DegLE (ZMod 2) 1 q ∧
      2 * (n + 1) * cP C (P * (1 + q)) G Kk + Kk * cP C P G Kk ≤
        2 * (n + 1) * cP C P G Kk := by
  obtain ⟨q, hqs, hq, hq2⟩ := ann_step2 hC hP hG (k := Kk - 1) (by omega) G hG
    (degSub (ZMod 2) n (Kk - 1)) le_rfl
  refine ⟨q, hqs, hq, ?_⟩
  -- the common annihilator is inside `Z_P(K - 1)`
  have m6 : finrank (ZMod 2) ↥(degSub (ZMod 2) n (Kk - 1) ⊓ annAll C P G G) ≤
      finrank (ZMod 2) ↥(Zk C P G (Kk - 1)) := by
    refine Submodule.finrank_mono fun u hu => ⟨fun g hg => ?_, hu.1⟩
    have := hu.2 g hg g hg
    have e : P * g * 1 * u = P * g * g * u := by
      rw [mul_one, mul_assoc P g g, f2_mul_self]
    rw [e]
    exact this
  -- Macaulay
  have hmac := macaulay_step (ann C P G 1) hK hKn (fun j u hu hud g hg => by
    have hd : DegLE (ZMod 2) (a + 1 + 0 + (Kk - 1)) (P * g * 1 * u) :=
      ((hP.mul (hG g hg)).mul (degLE_one 0)).mul (degLE_iff_mem_degSub.mpr hud)
    have := hC.mul (hu g hg) hd (degLE_xfn j) (by omega)
    have e : P * g * 1 * (fun v => cubePoint (ZMod 2) v j * u v) =
        (fun v : Vertex n => cubePoint (ZMod 2) v j) * (P * g * 1 * u) := by
      funext v
      simp only [Pi.mul_apply]
      ring
    rw [e]
    exact this)
  -- the kernel grows
  have g1 : Zk C P G Kk ⊔ (degSub (ZMod 2) n (Kk - 1)).map (LinearMap.mulLeft (ZMod 2) q) ≤
      Zk C (P * (1 + q)) G Kk := by
    refine sup_le (fun u hu => ⟨fun g hg => ?_, hu.2⟩) ?_
    · have hd : DegLE (ZMod 2) (a + 1 + 0 + Kk) (P * g * 1 * u) :=
        ((hP.mul (hG g hg)).mul (degLE_one 0)).mul (degLE_iff_mem_degSub.mpr hu.2)
      have := hC.mul (hu.1 g hg) hd ((degLE_one 1).add hq) (by omega)
      have e : P * (1 + q) * g * 1 * u = (1 + q) * (P * g * 1 * u) := by ring
      rw [e]
      exact this
    · rintro _ ⟨u, hu, rfl⟩
      rw [LinearMap.mulLeft_apply]
      refine ⟨fun g _ => ?_, ?_⟩
      · have hqq := f2_mul_self q
        have h2 := f2_add_self q
        have e : P * (1 + q) * g * 1 * (q * u) = 0 := by
          linear_combination (P * g * u) * hqq + (P * g * u) * h2
        rw [e]
        exact C.zero_mem
      · have : DegLE (ZMod 2) (1 + (Kk - 1)) (q * u) := hq.mul (degLE_iff_mem_degSub.mpr hu)
        exact degLE_iff_mem_degSub.mp (this.mono (by omega))
  have g2 : finrank (ZMod 2) ↥(degSub (ZMod 2) n (Kk - 1) ⊓
      (Zk C P G Kk).comap (LinearMap.mulLeft (ZMod 2) q)) ≤
      finrank (ZMod 2) ↥(degSub (ZMod 2) n (Kk - 1) ⊓ ann C P G q) := by
    refine Submodule.finrank_mono fun u hu => ⟨hu.1, fun g hg => ?_⟩
    have := hu.2.1 g hg
    rw [LinearMap.mulLeft_apply] at this
    have e : P * g * q * u = P * g * 1 * (q * u) := by ring
    rw [e]
    exact this
  have hdim := finrank_add_le_sup_map (LinearMap.mulLeft (ZMod 2) q) (Zk C P G Kk)
    (degSub (ZMod 2) n (Kk - 1))
  have g3 := Submodule.finrank_mono g1
  have b1 := finrank_Zk_le (C := C) P G Kk
  have b2 := finrank_Zk_le (C := C) (P * (1 + q)) G Kk
  have b3 := finrank_Zk_le (C := C) P G (Kk - 1)
  unfold cP
  unfold Zk at hmac b1 b2 b3 m6 g2 g3 hdim ⊢
  set vK := finrank (ZMod 2) (degSub (ZMod 2) n Kk)
  set v' := finrank (ZMod 2) (degSub (ZMod 2) n (Kk - 1))
  set zK := finrank (ZMod 2) ↥(ann C P G 1 ⊓ degSub (ZMod 2) n Kk)
  set zK' := finrank (ZMod 2) ↥(ann C (P * (1 + q)) G 1 ⊓ degSub (ZMod 2) n Kk)
  set z' := finrank (ZMod 2) ↥(ann C P G 1 ⊓ degSub (ZMod 2) n (Kk - 1))
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le b1
  obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le b2
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le b3
  have hc1 : vK - zK = c := by omega
  have hc2 : vK - zK' = c' := by omega
  have hc3 : v' - z' = e := by omega
  rw [hc1, hc3] at hmac
  rw [hc1, hc2]
  have h2c : 2 * c' + e ≤ 2 * c := by omega
  have := Nat.mul_le_mul_left (n + 1) h2c
  nlinarith

/-! ### Iteration and the common multiplier -/

/-- The combinations `∑ U_g · g` with `deg U_g ≤ m`. -/
def errSpan (G : List (Vertex n → ZMod 2)) (m : ℕ) :
    Submodule (ZMod 2) (Vertex n → ZMod 2) :=
  Submodule.span (ZMod 2) {x | ∃ g ∈ G, ∃ U, DegLE (ZMod 2) m U ∧ x = U * g}

theorem errSpan_mono (G : List (Vertex n → ZMod 2)) {m m' : ℕ} (h : m ≤ m') :
    errSpan G m ≤ errSpan G m' :=
  Submodule.span_mono fun x hx => by
    obtain ⟨g, hg, U, hU, rfl⟩ := hx
    exact ⟨g, hg, U, hU.mono h, rfl⟩

theorem mul_mem_errSpan {G : List (Vertex n → ZMod 2)} {m : ℕ} {P q : Vertex n → ZMod 2}
    (hP : DegLE (ZMod 2) m P) (hq : q ∈ Submodule.span (ZMod 2) {g | g ∈ G}) :
    P * q ∈ errSpan G m := by
  have hle : Submodule.span (ZMod 2) {g | g ∈ G} ≤
      (errSpan G m).comap (LinearMap.mulLeft (ZMod 2) P) :=
    Submodule.span_le.2 fun g hg =>
      show P * g ∈ errSpan G m from Submodule.subset_span ⟨g, hg, P, hP, rfl⟩
  exact hle hq

/-- **The approximator of one line** (Pang, Theorem 4.3, first part): a product of `t` factors
`1 + q`, as a function `P` of degree `≤ t` with `1 + P` a combination of the `g`'s, whose error
rank on degree `≤ K` is at most `(1 - K / (2 (n + 1)))^t` times the dimension modulo `C`. -/
theorem exists_approx (hC : Absorbing C D) {G : List (Vertex n → ZMod 2)}
    (hG : ∀ g ∈ G, DegLE (ZMod 2) 1 g) {Kk : ℕ} (hK : 1 ≤ Kk) (hKn : Kk ≤ n) :
    ∀ t : ℕ, t + Kk + 1 ≤ D → ∃ P : Vertex n → ZMod 2, DegLE (ZMod 2) t P ∧
      1 + P ∈ errSpan G t ∧
      (2 * (n + 1)) ^ t * cP C P G Kk ≤ (2 * (n + 1) - Kk) ^ t * hDim C Kk := by
  intro t
  induction t with
  | zero =>
    intro hD
    refine ⟨1, degLE_one 0, ?_, ?_⟩
    · rw [f2_add_self]; exact Submodule.zero_mem _
    · rw [pow_zero, pow_zero, one_mul, one_mul]
      have hle : C ⊓ degSub (ZMod 2) n Kk ≤ Zk C 1 G Kk := by
        intro u hu
        refine ⟨fun g hg => ?_, hu.2⟩
        have := hC.mul hu.1 (degLE_iff_mem_degSub.mpr hu.2) (hG g hg) (by omega)
        have e : (1 : Vertex n → ZMod 2) * g * 1 * u = g * u := by ring
        rw [e]
        exact this
      exact Nat.sub_le_sub_left (Submodule.finrank_mono hle) _
  | succ t ih =>
    intro hD
    obtain ⟨P, hP, hP1, hPc⟩ := ih (by omega)
    obtain ⟨q, hqs, hq, hgain⟩ := gain hC hP hG hK hKn (by omega)
    refine ⟨P * (1 + q), hP.mul ((degLE_one 1).add hq), ?_, ?_⟩
    · have e : 1 + P * (1 + q) = (1 + P) + P * q := by ring
      rw [e]
      exact Submodule.add_mem _ (errSpan_mono G (Nat.le_succ t) hP1)
        (mul_mem_errSpan (hP.mono (Nat.le_succ t)) hqs)
    · have h1 : 2 * (n + 1) * cP C (P * (1 + q)) G Kk ≤
          (2 * (n + 1) - Kk) * cP C P G Kk := by
        rw [Nat.sub_mul]
        omega
      calc (2 * (n + 1)) ^ (t + 1) * cP C (P * (1 + q)) G Kk
          = (2 * (n + 1)) ^ t * (2 * (n + 1) * cP C (P * (1 + q)) G Kk) := by ring
        _ ≤ (2 * (n + 1)) ^ t * ((2 * (n + 1) - Kk) * cP C P G Kk) :=
            Nat.mul_le_mul_left _ h1
        _ = (2 * (n + 1) - Kk) * ((2 * (n + 1)) ^ t * cP C P G Kk) := by ring
        _ ≤ (2 * (n + 1) - Kk) * ((2 * (n + 1) - Kk) ^ t * hDim C Kk) :=
            Nat.mul_le_mul_left _ hPc
        _ = (2 * (n + 1) - Kk) ^ (t + 1) * hDim C Kk := by ring

/-- The multipliers of degree `≤ K` good for every line of a list. -/
def comm (C : Submodule (ZMod 2) (Vertex n → ZMod 2)) {ι : Type*}
    (G : ι → List (Vertex n → ZMod 2)) (P : ι → Vertex n → ZMod 2) (Kk : ℕ) (ls : List ι) :
    Submodule (ZMod 2) (Vertex n → ZMod 2) where
  carrier := {u | u ∈ degSub (ZMod 2) n Kk ∧ ∀ A ∈ ls, u ∈ ann C (P A) (G A) 1}
  add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1,
    fun A hA => Submodule.add_mem _ (ha.2 A hA) (hb.2 A hA)⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => Submodule.zero_mem _⟩
  smul_mem' := fun c _ hu => ⟨Submodule.smul_mem _ c hu.1,
    fun A hA => Submodule.smul_mem _ c (hu.2 A hA)⟩

theorem finrank_comm {ι : Type*} (G : ι → List (Vertex n → ZMod 2))
    (P : ι → Vertex n → ZMod 2) (Kk : ℕ) (ls : List ι) :
    finrank (ZMod 2) (degSub (ZMod 2) n Kk) ≤ finrank (ZMod 2) ↥(comm C G P Kk ls) +
      (ls.map fun A => cP C (P A) (G A) Kk).sum := by
  induction ls with
  | nil =>
    rw [List.map_nil, List.sum_nil, add_zero]
    exact Submodule.finrank_mono fun u hu => ⟨hu, fun A hA => absurd hA List.not_mem_nil⟩
  | cons A ls ih =>
    rw [List.map_cons, List.sum_cons]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Zk C (P A) (G A) Kk)
      (comm C G P Kk ls)
    have h2 : finrank (ZMod 2) ↥(Zk C (P A) (G A) Kk ⊔ comm C G P Kk ls) ≤
        finrank (ZMod 2) (degSub (ZMod 2) n Kk) :=
      Submodule.finrank_mono (sup_le inf_le_right fun u hu => hu.1)
    have h3 : finrank (ZMod 2) ↥(Zk C (P A) (G A) Kk ⊓ comm C G P Kk ls) ≤
        finrank (ZMod 2) ↥(comm C G P Kk (A :: ls)) := by
      refine Submodule.finrank_mono fun u hu => ⟨hu.2.1, fun B hB => ?_⟩
      rcases List.mem_cons.mp hB with rfl | hB
      · exact hu.1.1
      · exact hu.2.2 B hB
    have h4 := finrank_Zk_le (C := C) (P A) (G A) Kk
    have h5 : cP C (P A) (G A) Kk = finrank (ZMod 2) (degSub (ZMod 2) n Kk) -
        finrank (ZMod 2) ↥(Zk C (P A) (G A) Kk) := rfl
    rw [h5]
    omega

/-- **The common multiplier** (Pang, Theorem 4.3, second part): if the error ranks of the lines
sum to less than the dimension modulo `C`, some `f` of degree `≤ K` outside `C` puts every
error `P_A · g · f` in `C`. -/
theorem exists_common_multiplier {ι : Type*} (G : ι → List (Vertex n → ZMod 2))
    (P : ι → Vertex n → ZMod 2) (Kk : ℕ) (ls : List ι)
    (hsum : (ls.map fun A => cP C (P A) (G A) Kk).sum < hDim C Kk) :
    ∃ f : Vertex n → ZMod 2, DegLE (ZMod 2) Kk f ∧ f ∉ C ∧
      ∀ A ∈ ls, ∀ g ∈ G A, P A * g * f ∈ C := by
  have h1 := finrank_comm (C := C) G P Kk ls
  have h2 : ¬ comm C G P Kk ls ≤ C ⊓ degSub (ZMod 2) n Kk := by
    intro hle
    have := Submodule.finrank_mono hle
    unfold hDim at hsum
    omega
  obtain ⟨f, hf, hfC⟩ := SetLike.not_le_iff_exists.mp h2
  refine ⟨f, degLE_iff_mem_degSub.mpr hf.1, fun hC' => hfC ⟨hC', hf.1⟩, fun A hA g hg => ?_⟩
  have := hf.2 A hA g hg
  rwa [mul_one] at this

end DegreeSize

end Redundancy
