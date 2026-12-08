import Redundancy.OtherSystems.DegreeSizeKernel

/-!
# Kernel growth for generators of higher degree

Pang's Lemma 4.2 and Theorem 4.3 at `p = 2` for generators of degree `r`. Serves Proposition 11(b).
-/

/-! ## The one-factor gain for generators of degree `r`, over `𝔽₂`

proves the gain of one factor `1 + q` for generators of degree `≤ 1`.
Over `𝔽₂` every function on the cube is idempotent, so the separation argument of Conneryd's
Step 1 (`ann_step1`) does not use the degree of the generators except in the degree budget.
Here the generators have degree `≤ r`:

* `ann_step1R`, `ann_step2R`: Steps 1 and 2 with degree-`r` generators, budget
  `a + k + 3 r ≤ D`;
* `macaulay_iter`: `r` Macaulay steps, `(K + 1 - r)^r · codim_K ≤ (n + 1)^r · codim_{K - r}`
  (this replaces Pang's comparison `M_n(K - r) / M_n(K)` by the cruder
  `((K + 1 - r)/(n + 1))^r`);
* **`gainR`**: some `q` in the span of `G` has
  `2 (n + 1)^r · cP (P (1 + q)) K + (K + 1 - r)^r · cP P K ≤ 2 (n + 1)^r · cP P K`;
* **`exists_approxR`**: after `t` factors, `P` of degree `≤ r t` with `1 + P ∈ errSpan G (r t)`
  and `(2 (n + 1)^r)^t · cP P K ≤ (2 (n + 1)^r - (K + 1 - r)^r)^t · hDim C K`.

At `r = 1` these are `gain` and `exists_approx` of up to the constant. No multiplicity
Schwartz–Zippel is needed: the kernel `Z_P(K) + q · V_{K-r}` and the iterated Macaulay step
suffice. -/

namespace Redundancy

namespace DegreeSize

open Finset ARLowerBound DRATNonlin Module

variable {n : ℕ}

/-! ### The iterated Macaulay step -/

/-- **`r` Macaulay steps.** If `Z` is closed under multiplication by variables below level `K`,
then `(K + 1 - r)^s · codim (Z ∩ V_K) ≤ (n + 1)^s · codim (Z ∩ V_{K - s})` for `s ≤ r ≤ K`. -/
theorem macaulay_iter {K : Type*} [Field K] (Z : Submodule K (Vertex n → K)) {Kk r : ℕ}
    (hrK : r ≤ Kk) (hKn : Kk ≤ n)
    (hmul : ∀ (j : Fin n) (u : Vertex n → K), u ∈ Z → u ∈ degSub K n (Kk - 1) →
      (fun v => cubePoint K v j * u v) ∈ Z) :
    ∀ s, s ≤ r → (Kk + 1 - r) ^ s *
        (finrank K (degSub K n Kk) - finrank K ↥(Z ⊓ degSub K n Kk)) ≤
      (n + 1) ^ s * (finrank K (degSub K n (Kk - s)) - finrank K ↥(Z ⊓ degSub K n (Kk - s))) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have h1 := ih (by omega)
    have hm := macaulay_step Z (m := Kk - s) (by omega) (by omega) (fun j u hu hud =>
      hmul j u hu (degSub_mono (by omega) hud))
    have e1 : Kk - s - 1 = Kk - (s + 1) := by omega
    rw [e1] at hm
    set a := finrank K (degSub K n Kk) - finrank K ↥(Z ⊓ degSub K n Kk)
    set b := finrank K (degSub K n (Kk - s)) - finrank K ↥(Z ⊓ degSub K n (Kk - s))
    set c := finrank K (degSub K n (Kk - (s + 1))) -
      finrank K ↥(Z ⊓ degSub K n (Kk - (s + 1)))
    have hle : Kk + 1 - r ≤ Kk - s := by omega
    calc (Kk + 1 - r) ^ (s + 1) * a = (Kk + 1 - r) * ((Kk + 1 - r) ^ s * a) := by ring
      _ ≤ (Kk + 1 - r) * ((n + 1) ^ s * b) := Nat.mul_le_mul_left _ h1
      _ = (n + 1) ^ s * ((Kk + 1 - r) * b) := by ring
      _ ≤ (n + 1) ^ s * ((Kk - s) * b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
      _ ≤ (n + 1) ^ s * ((n + 1) * c) := Nat.mul_le_mul_left _ hm
      _ = (n + 1) ^ (s + 1) * c := by ring

/-! ### Separating kernels for degree-`r` generators -/

variable {C : Submodule (ZMod 2) (Vertex n → ZMod 2)} {D : ℕ}

/-- **Separating kernels** (Conneryd, Step 1, at `p = 2`) for generators of degree `≤ r`. -/
theorem ann_step1R (hC : Absorbing C D) {P : Vertex n → ZMod 2}
    {G : List (Vertex n → ZMod 2)} {a k r : ℕ} (hP : DegLE (ZMod 2) a P)
    (hG : ∀ g ∈ G, DegLE (ZMod 2) r g) {U : Submodule (ZMod 2) (Vertex n → ZMod 2)}
    (hU : U ≤ degSub (ZMod 2) n k) {q s : Vertex n → ZMod 2} (hq : DegLE (ZMod 2) r q)
    (hs : DegLE (ZMod 2) r s) (hD : a + k + 3 * r ≤ D) :
    finrank (ZMod 2) ↥(U ⊓ ann C P G q) + finrank (ZMod 2) ↥(U ⊓ ann C P G (q + s)) +
        finrank (ZMod 2) ↥(U ⊓ ann C P G s) ≤
      finrank (ZMod 2) U + 2 * finrank (ZMod 2) ↥(U ⊓ ann C P G q ⊓ ann C P G s) := by
  set L0 := U ⊓ ann C P G q with hL0
  set L1 := U ⊓ ann C P G (q + s) with hL1
  set Li := U ⊓ ann C P G s with hLi
  set J := U ⊓ ann C P G q ⊓ ann C P G s with hJ
  have hdeg : ∀ {u : Vertex n → ZMod 2}, u ∈ U → ∀ g ∈ G, ∀ m : Vertex n → ZMod 2,
      DegLE (ZMod 2) r m → DegLE (ZMod 2) (a + r + r + k) (P * g * m * u) :=
    fun hu g hg m hm =>
      (((hP.mul (hG g hg)).mul hm).mul (degLE_iff_mem_degSub.mpr (hU hu)))
  have h1 : L0 ⊓ L1 ≤ J := by
    rintro x ⟨⟨hxU, hx0⟩, ⟨-, hx1⟩⟩
    refine ⟨⟨hxU, hx0⟩, fun g hg => ?_⟩
    have e : P * g * s * x = P * g * (q + s) * x - P * g * q * x := by ring
    rw [e]
    exact C.sub_mem (hx1 g hg) (hx0 g hg)
  have h2 : (L0 ⊔ L1) ⊓ Li ≤ J := by
    rintro x ⟨hx01, hxi⟩
    obtain ⟨u0, hu0, u1, hu1, rfl⟩ := Submodule.mem_sup.mp hx01
    have hu1r : ∀ g ∈ G, P * g * s * u1 ∈ C := by
      intro g hg
      have A1 := hC.mul (hxi.2 g hg) (hdeg (U.add_mem hu0.1 hu1.1) g hg s hs) hq (by omega)
      have A2 := hC.mul (hu0.2 g hg) (hdeg hu0.1 g hg q hq) hs (by omega)
      have A3 := hC.mul (hu1.2 g hg) (hdeg hu1.1 g hg (q + s) (hq.add hs)) hs (by omega)
      have hss := f2_mul_self s
      have e : P * g * s * u1 = s * (P * g * (q + s) * u1) -
          (q * (P * g * s * (u0 + u1)) - s * (P * g * q * u0)) := by
        linear_combination (-(P * g * u1)) * hss
      rw [e]
      exact C.sub_mem A3 (C.sub_mem A1 A2)
    have hu1q : ∀ g ∈ G, P * g * q * u1 ∈ C := by
      intro g hg
      have e : P * g * q * u1 = P * g * (q + s) * u1 - P * g * s * u1 := by ring
      rw [e]
      exact C.sub_mem (hu1.2 g hg) (hu1r g hg)
    have hu0r : ∀ g ∈ G, P * g * s * u0 ∈ C := by
      intro g hg
      have e : P * g * s * u0 = P * g * s * (u0 + u1) - P * g * s * u1 := by ring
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

/-- **A good combination exists** (Conneryd, Step 2, at `p = 2`) for generators of degree
`≤ r`. -/
theorem ann_step2R (hC : Absorbing C D) {P : Vertex n → ZMod 2}
    {G : List (Vertex n → ZMod 2)} {a k r : ℕ} (hP : DegLE (ZMod 2) a P)
    (hG : ∀ g ∈ G, DegLE (ZMod 2) r g) (hD : a + k + 3 * r ≤ D) :
    ∀ gs : List (Vertex n → ZMod 2), (∀ g ∈ gs, DegLE (ZMod 2) r g) →
      ∀ U : Submodule (ZMod 2) (Vertex n → ZMod 2), U ≤ degSub (ZMod 2) n k →
        ∃ q, q ∈ Submodule.span (ZMod 2) {g | g ∈ gs} ∧ DegLE (ZMod 2) r q ∧
          2 * finrank (ZMod 2) ↥(U ⊓ ann C P G q) ≤
            finrank (ZMod 2) U + finrank (ZMod 2) ↥(U ⊓ annAll C P G gs) := by
  intro gs
  induction gs with
  | nil =>
    intro _ U _
    refine ⟨0, Submodule.zero_mem _, DegLE.zero r, ?_⟩
    have h1 : finrank (ZMod 2) ↥(U ⊓ ann C P G 0) ≤ finrank (ZMod 2) U :=
      Submodule.finrank_mono inf_le_left
    have h2 : finrank (ZMod 2) U ≤ finrank (ZMod 2) ↥(U ⊓ annAll C P G []) :=
      Submodule.finrank_mono (le_inf le_rfl fun u _ m hm => absurd hm List.not_mem_nil)
    omega
  | cons s gs ih =>
    intro hgs U hU
    have hs : DegLE (ZMod 2) r s := hgs s List.mem_cons_self
    obtain ⟨q, hqs, hq, hq2⟩ := ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg))
      (U ⊓ ann C P G s) (inf_le_left.trans hU)
    have hs1 := ann_step1R hC hP hG hU hq hs hD
    have m4 : finrank (ZMod 2) ↥(U ⊓ ann C P G q ⊓ ann C P G s) ≤
        finrank (ZMod 2) ↥(U ⊓ ann C P G s ⊓ ann C P G q) :=
      Submodule.finrank_mono fun u hu => ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩
    have m5 : finrank (ZMod 2) ↥(U ⊓ ann C P G s ⊓ annAll C P G gs) ≤
        finrank (ZMod 2) ↥(U ⊓ annAll C P G (s :: gs)) := by
      refine Submodule.finrank_mono fun u hu => ⟨hu.1.1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hu.1.2
      · exact hu.2 m hm
    have hsub : Submodule.span (ZMod 2) {g | g ∈ gs} ≤
        Submodule.span (ZMod 2) {g | g ∈ s :: gs} :=
      Submodule.span_mono fun g hg => List.mem_cons_of_mem _ hg
    have hrs : s ∈ Submodule.span (ZMod 2) {g | g ∈ s :: gs} :=
      Submodule.subset_span List.mem_cons_self
    by_cases hc : 2 * finrank (ZMod 2) ↥(U ⊓ ann C P G q) ≤
        finrank (ZMod 2) U + finrank (ZMod 2) ↥(U ⊓ annAll C P G (s :: gs))
    · exact ⟨q, hsub hqs, hq, hc⟩
    · exact ⟨q + s, Submodule.add_mem _ (hsub hqs) hrs, hq.add hs, by omega⟩

/-! ### The gain of one factor -/

/-- **Approximation gain for degree-`r` generators** (Pang, Lemma 4.2, at `p = 2`): one more
factor `1 + q`, `q` in the span of the generators, shrinks the error rank on degree `≤ K` by
the factor `1 - (K + 1 - r)^r / (2 (n + 1)^r)`. -/
theorem gainR (hC : Absorbing C D) {P : Vertex n → ZMod 2} {G : List (Vertex n → ZMod 2)}
    {a r Kk : ℕ} (hP : DegLE (ZMod 2) a P) (hG : ∀ g ∈ G, DegLE (ZMod 2) r g) (hr : 1 ≤ r)
    (hrK : r ≤ Kk) (hKn : Kk ≤ n) (hD : a + Kk + 2 * r ≤ D) :
    ∃ q, q ∈ Submodule.span (ZMod 2) {g | g ∈ G} ∧ DegLE (ZMod 2) r q ∧
      2 * (n + 1) ^ r * cP C (P * (1 + q)) G Kk + (Kk + 1 - r) ^ r * cP C P G Kk ≤
        2 * (n + 1) ^ r * cP C P G Kk := by
  obtain ⟨q, hqs, hq, hq2⟩ := ann_step2R hC hP hG (k := Kk - r) (by omega) G hG
    (degSub (ZMod 2) n (Kk - r)) le_rfl
  refine ⟨q, hqs, hq, ?_⟩
  -- the common annihilator is inside `Z_P(K - r)`
  have m6 : finrank (ZMod 2) ↥(degSub (ZMod 2) n (Kk - r) ⊓ annAll C P G G) ≤
      finrank (ZMod 2) ↥(Zk C P G (Kk - r)) := by
    refine Submodule.finrank_mono fun u hu => ⟨fun g hg => ?_, hu.1⟩
    have := hu.2 g hg g hg
    have e : P * g * 1 * u = P * g * g * u := by
      rw [mul_one, mul_assoc P g g, f2_mul_self]
    rw [e]
    exact this
  -- Macaulay, `r` times
  have hmac := macaulay_iter (ann C P G 1) hrK hKn (fun j u hu hud g hg => by
    have hd : DegLE (ZMod 2) (a + r + 0 + (Kk - 1)) (P * g * 1 * u) :=
      ((hP.mul (hG g hg)).mul (degLE_one 0)).mul (degLE_iff_mem_degSub.mpr hud)
    have := hC.mul (hu g hg) hd (degLE_xfn j) (by omega)
    have e : P * g * 1 * (fun v => cubePoint (ZMod 2) v j * u v) =
        (fun v : Vertex n => cubePoint (ZMod 2) v j) * (P * g * 1 * u) := by
      funext v
      simp only [Pi.mul_apply]
      ring
    rw [e]
    exact this) r le_rfl
  -- the kernel grows
  have g1 : Zk C P G Kk ⊔ (degSub (ZMod 2) n (Kk - r)).map (LinearMap.mulLeft (ZMod 2) q) ≤
      Zk C (P * (1 + q)) G Kk := by
    refine sup_le (fun u hu => ⟨fun g hg => ?_, hu.2⟩) ?_
    · have hd : DegLE (ZMod 2) (a + r + 0 + Kk) (P * g * 1 * u) :=
        ((hP.mul (hG g hg)).mul (degLE_one 0)).mul (degLE_iff_mem_degSub.mpr hu.2)
      have := hC.mul (hu.1 g hg) hd ((degLE_one r).add hq) (by omega)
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
      · have : DegLE (ZMod 2) (r + (Kk - r)) (q * u) := hq.mul (degLE_iff_mem_degSub.mpr hu)
        exact degLE_iff_mem_degSub.mp (this.mono (by omega))
  have g2 : finrank (ZMod 2) ↥(degSub (ZMod 2) n (Kk - r) ⊓
      (Zk C P G Kk).comap (LinearMap.mulLeft (ZMod 2) q)) ≤
      finrank (ZMod 2) ↥(degSub (ZMod 2) n (Kk - r) ⊓ ann C P G q) := by
    refine Submodule.finrank_mono fun u hu => ⟨hu.1, fun g hg => ?_⟩
    have := hu.2.1 g hg
    rw [LinearMap.mulLeft_apply] at this
    have e : P * g * q * u = P * g * 1 * (q * u) := by ring
    rw [e]
    exact this
  have hdim := finrank_add_le_sup_map (LinearMap.mulLeft (ZMod 2) q) (Zk C P G Kk)
    (degSub (ZMod 2) n (Kk - r))
  have g3 := Submodule.finrank_mono g1
  have b1 := finrank_Zk_le (C := C) P G Kk
  have b2 := finrank_Zk_le (C := C) (P * (1 + q)) G Kk
  have b3 := finrank_Zk_le (C := C) P G (Kk - r)
  unfold cP
  unfold Zk at b1 b2 b3 m6 g2 g3 hdim ⊢
  set vK := finrank (ZMod 2) (degSub (ZMod 2) n Kk)
  set v' := finrank (ZMod 2) (degSub (ZMod 2) n (Kk - r))
  set zK := finrank (ZMod 2) ↥(ann C P G 1 ⊓ degSub (ZMod 2) n Kk)
  set zK' := finrank (ZMod 2) ↥(ann C (P * (1 + q)) G 1 ⊓ degSub (ZMod 2) n Kk)
  set z' := finrank (ZMod 2) ↥(ann C P G 1 ⊓ degSub (ZMod 2) n (Kk - r))
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le b1
  obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le b2
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le b3
  have hc1 : vK - zK = c := by omega
  have hc2 : vK - zK' = c' := by omega
  have hc3 : v' - z' = e := by omega
  rw [hc1, hc3] at hmac
  rw [hc1, hc2]
  have h2c : 2 * c' + e ≤ 2 * c := by omega
  have h3 := Nat.mul_le_mul_left ((n + 1) ^ r) h2c
  nlinarith

/-! ### Iteration -/

/-- **The approximator of one line, degree-`r` generators** (Pang, Theorem 4.3, first part): a
product of `t` factors `1 + q`, of degree `≤ r t`, with `1 + P` a combination of the generators
with multipliers of degree `≤ r t`, whose error rank on degree `≤ K` is at most
`(1 - (K + 1 - r)^r / (2 (n + 1)^r))^t` times the dimension modulo `C`. -/
theorem exists_approxR (hC : Absorbing C D) {G : List (Vertex n → ZMod 2)} {r : ℕ}
    (hG : ∀ g ∈ G, DegLE (ZMod 2) r g) (hr : 1 ≤ r) {Kk : ℕ} (hrK : r ≤ Kk) (hKn : Kk ≤ n) :
    ∀ t : ℕ, r * t + Kk + r ≤ D → ∃ P : Vertex n → ZMod 2, DegLE (ZMod 2) (r * t) P ∧
      1 + P ∈ errSpan G (r * t) ∧
      (2 * (n + 1) ^ r) ^ t * cP C P G Kk ≤
        (2 * (n + 1) ^ r - (Kk + 1 - r) ^ r) ^ t * hDim C Kk := by
  intro t
  induction t with
  | zero =>
    intro hD
    refine ⟨1, degLE_one _, ?_, ?_⟩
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
    have hrt : r * (t + 1) = r * t + r := by ring
    rw [hrt] at hD ⊢
    obtain ⟨P, hP, hP1, hPc⟩ := ih (by omega)
    obtain ⟨q, hqs, hq, hgain⟩ := gainR hC hP hG hr hrK hKn (by omega)
    refine ⟨P * (1 + q), hP.mul ((degLE_one r).add hq), ?_, ?_⟩
    · have e : 1 + P * (1 + q) = (1 + P) + P * q := by ring
      rw [e]
      exact Submodule.add_mem _ (errSpan_mono G (Nat.le_add_right _ _) hP1)
        (mul_mem_errSpan (hP.mono (Nat.le_add_right _ _)) hqs)
    · set N := 2 * (n + 1) ^ r with hN
      set β := (Kk + 1 - r) ^ r with hβ
      have h1 : N * cP C (P * (1 + q)) G Kk ≤ (N - β) * cP C P G Kk := by
        rw [Nat.sub_mul]
        omega
      calc N ^ (t + 1) * cP C (P * (1 + q)) G Kk
          = N ^ t * (N * cP C (P * (1 + q)) G Kk) := by ring
        _ ≤ N ^ t * ((N - β) * cP C P G Kk) := Nat.mul_le_mul_left _ h1
        _ = (N - β) * (N ^ t * cP C P G Kk) := by ring
        _ ≤ (N - β) * ((N - β) ^ t * hDim C Kk) := Nat.mul_le_mul_left _ hPc
        _ = (N - β) ^ (t + 1) * hDim C Kk := by ring

end DegreeSize

end Redundancy
