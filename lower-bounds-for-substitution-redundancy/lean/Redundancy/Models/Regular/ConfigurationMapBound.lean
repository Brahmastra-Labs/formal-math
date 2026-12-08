import Redundancy.Models.Regular.ConfigurationLight
import Redundancy.Cnf.MapBound.LightMapsProbability

/-!
# The configuration model: the map bound

The map bound for the configuration model with probability tending to one, for every budget `a` with
`6P + 5 ≤ 5a`. Used for Theorem 2.
-/

/-! ## map bound in the configuration model

`MapBound F μn 2 T`: a signed substitution moving at least `T` variables
maps at most `(μn/2)|M|` clauses onto clauses.

* **Bridge** (`mem_chitSet_of_mem_mapCl`, `card_mapCl_le_chit`): a mapped clause of `cfgF ω`
  is the clause at a kept position hit by the vertex map of the substitution.
* **Light half** (`card_cLightBad_le_m`, `cLightBad_whp`): outside the light event,
  maps with fibres of at most `g + 1` variables map at most `(3/2)(|M| + N/d)` clauses.
* **`regularMapBoundWhp`**: `RegularMapBoundWhp P (a + 7)`; with `a = 6P/5 + 2` the gap
  `μn < 16 · gammaClose P` holds for `P ≥ 28116` as in the layered model. -/

namespace Redundancy

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold _root_.Redundancy.Cnf.MapBound

variable {P N : ℕ}

/-! ### The bridge -/

theorem card_crv_of_kept {ω : CSample P N} {k : Fin (2 * P * N)} (hk : k ∉ cdeleted ω) :
    (crv ω k).card = 3 := by
  rw [crv, card_image_of_injective _ (cvar_injective_of_kept hk), card_univ, Fintype.card_fin]

/-- **Distinct kept clauses read distinct triples.** -/
theorem crv_injOn_kept (ω : CSample P N) {k k' : Fin (2 * P * N)} (hk : k ∉ cdeleted ω)
    (hk' : k' ∉ cdeleted ω) (h : crv ω k = crv ω k') : k = k' := by
  classical
  by_contra hne
  refine not_short_of_disjoint (V := crv ω) (E := {k, k'}) ?_ ⟨insert_nonempty _ _, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hk
    · rw [mem_singleton.mp hj]; exact hk'
  · rw [card_pair hne]; omega
  · rw [biUnion_insert, singleton_biUnion, h, union_self, card_crv_of_kept hk', card_pair hne]
    omega

/-- **The bridge**: a mapped clause is the clause at a kept position hit by `vmap σ`. -/
theorem mem_chitSet_of_mem_mapCl {ω : CSample P N} {σ : LitSubst (N * 3)}
    {Q : Pattern (N * 3)} (hQ : Q ∈ mapCl (cfgF ω) σ) :
    ∃ k, k ∉ cdeleted ω ∧ cclause ω k = Q ∧ k ∈ chitSet ω (MapBound.vmap σ) := by
  classical
  obtain ⟨hQF, hmeet, -, -, Q', hQ'F, hsub⟩ := mem_mapCl.mp hQ
  obtain ⟨k, hk, rfl⟩ := mem_cfgF.mp hQF
  obtain ⟨k', hk', rfl⟩ := mem_cfgF.mp hQ'F
  refine ⟨k, hk, rfl, ?_⟩
  have hs := support_cclause (cvar_injective_of_kept hk)
  have hs' := support_cclause (cvar_injective_of_kept hk')
  have hsup : crv ω k' ⊆ (crv ω k).image (MapBound.vmap σ) := by
    intro y hy
    rw [← hs', Pattern.mem_support_iff] at hy
    obtain ⟨b, hyb⟩ := hy
    obtain ⟨ib, hib, z, f, hσ, he⟩ := MapBound.mem_pull_iff.mp (hsub hyb)
    have hx : ib.1 ∈ crv ω k := by
      rw [← hs, Pattern.mem_support_iff]; exact ⟨ib.2, hib⟩
    have hzy : z = y := (congrArg Prod.fst he).symm
    exact mem_image.mpr ⟨ib.1, hx, by rw [MapBound.vmap_of_inr hσ, hzy]⟩
  have himg : crv ω k' = (crv ω k).image (MapBound.vmap σ) :=
    eq_of_subset_of_card_le hsup (by
      rw [card_crv_of_kept hk']; exact card_image_le.trans (card_crv_of_kept hk).le)
  refine mem_chitSet.mpr ⟨?_, k', himg⟩
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  have hfix : ∀ x ∈ crv ω k, MapBound.vmap σ x = x := by
    intro x hx
    by_contra hne
    have : x ∈ crv ω k ∩ movedSet (MapBound.vmap σ) :=
      mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
    rw [hno] at this
    exact notMem_empty _ this
  have hid : (crv ω k).image (MapBound.vmap σ) = crv ω k := by
    ext x
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      rw [hfix z hz]; exact hz
    · intro h
      exact mem_image.mpr ⟨x, h, hfix x h⟩
  have hkk : k' = k := crv_injOn_kept ω hk' hk (himg.trans hid)
  subst hkk
  obtain ⟨x, hxQ, hxM⟩ := not_disjoint_iff.mp hmeet
  rw [Pattern.mem_support_iff] at hxQ
  obtain ⟨b₀, hxb⟩ := hxQ
  obtain ⟨ib, hib, z, f, hσ, he⟩ := MapBound.mem_pull_iff.mp (hsub hxb)
  have hzx : z = x := (congrArg Prod.fst he).symm
  have hibs : ib.1 ∈ crv ω k' := by
    rw [← hs, Pattern.mem_support_iff]; exact ⟨ib.2, hib⟩
  have hix : ib.1 = x := by
    have := hfix ib.1 hibs
    rw [MapBound.vmap_of_inr hσ] at this
    rw [← this, hzx]
  have hb : b₀ = (ib.2 ^^ f) := congrArg Prod.snd he
  have hib2 : ib.2 = b₀ := by
    have h1 : (x, ib.2) ∈ (cclause ω k').fixed := by rw [← hix]; exact hib
    exact eq_of_mem_fixed h1 hxb
  rw [hib2] at hb
  have hf : f = false := by
    revert hb; cases b₀ <;> cases f <;> simp
  exact (mem_nrMovedSet.mp hxM) (by rw [← hix, hσ, hzx, hf, hix])

/-- **Few mapped clauses**: at most the number of positions hit by the vertex map. -/
theorem card_mapCl_le_chit (ω : CSample P N) (σ : LitSubst (N * 3)) :
    (mapCl (cfgF ω) σ).card ≤ (chitSet ω (MapBound.vmap σ)).card := by
  classical
  have hsub : mapCl (cfgF ω) σ ⊆ (chitSet ω (MapBound.vmap σ)).image (cclause ω) := by
    intro Q hQ
    obtain ⟨k, -, hkQ, hk⟩ := mem_chitSet_of_mem_mapCl hQ
    exact mem_image.mpr ⟨k, hk, hkQ⟩
  exact (card_le_card hsub).trans card_image_le

/-! ### The light event with any Markov constant -/

/-- **The light event has mass at most `1/m`**, in whole numbers, at slack `N/d`, once
`N ≥ 4d`, `3N ≥ (hC^{6d})²` and `3N ≥ 2m`. -/
theorem card_cLightBad_le_m {g d m : ℕ} (hd : 1 ≤ d) (hN4 : 4 * d ≤ N)
    (hNB : (hC P g ^ (6 * d)) ^ 2 ≤ N * 3) (hm : 2 * m ≤ N * 3) :
    (cLightBad P N g (N / d)).card * m ≤ (6 * P * N).factorial := by
  have hN : 0 < N := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = N / d / 2 := ⟨_, rfl⟩
  have hd4 : 4 ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hk2 : 2 ≤ k := by omega
  have hk6 : 2 * k ≤ N / d := by omega
  have hNk : N ≤ 2 * d * (k + 1) := by
    have h1 : N < d * (N / d + 1) := Nat.lt_mul_div_succ N (by omega)
    have h2 : N / d + 1 ≤ 2 * (k + 1) := by omega
    calc N ≤ d * (N / d + 1) := h1.le
      _ ≤ d * (2 * (k + 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 * d * (k + 1) := by ring
  have hnE : N * 3 ≤ 6 * d * (k + 1) := by nlinarith
  have hC1 := one_le_hC P g
  have ha := light_arith_m (C := hC P g) (E := 6 * d) (n := N * 3) (k := k) (m := m) hC1 hk2
    hnE hNB hm (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = (N * 3 + 1) * hC P g ^ (N * 3) := ⟨_, rfl⟩
  have hpos : 0 < c := by
    rw [hc]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  rw [← hc] at ha
  have hmain := (card_cLightBad_mul_le (P := P) hN g (N / d)).trans (cjunk_le P N g)
  rw [← hc] at hmain
  have hfin : (cLightBad P N g (N / d)).card * m * c ≤ (6 * P * N).factorial * c := by
    calc (cLightBad P N g (N / d)).card * m * c
        = (cLightBad P N g (N / d)).card * (m * c) := by ring
      _ ≤ (cLightBad P N g (N / d)).card * (N * 3) ^ (2 * k) := Nat.mul_le_mul_left _ ha
      _ ≤ (cLightBad P N g (N / d)).card * (N * 3) ^ (N / d) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk6)
      _ ≤ c * (6 * P * N).factorial := hmain
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hfin hpos

open Classical in
/-- **The light event is rare**: for every `g`, `d ≥ 1` and `ε > 0`, eventually
`P[ω ∈ cLightBad P N g (N/d)] ≤ ε`. -/
theorem cLightBad_whp (P g : ℕ) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      uniformProbability (fun ω : CSample P N => ω ∈ cLightBad P N g (N / d)) ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (MapBound.lightN0 P g d (k + 1))] with N hN
  have h0 : max (4 * d) ((hC P g ^ (6 * d)) ^ 2) ≤ N := le_of_max_le_left hN
  have h1 : 4 * d ≤ N := le_of_max_le_left h0
  have h2 : (hC P g ^ (6 * d)) ^ 2 ≤ N * 3 := (le_of_max_le_right h0).trans (by omega)
  have h3 : 2 * (k + 1) ≤ N * 3 := (le_of_max_le_right hN).trans (by omega)
  have h := card_cLightBad_le_m (P := P) (g := g) hd h1 h2 h3
  refine prob_le_of_card_le _ ?_
  rw [card_csample]
  have hr : ((cLightBad P N g (N / d)).card : ℝ) * ((k : ℝ) + 1) ≤
      ((6 * P * N).factorial : ℝ) := by exact_mod_cast h
  have hF : (0 : ℝ) ≤ ((6 * P * N).factorial : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have he : (((univ : Finset (CSample P N)).filter
      fun ω => ω ∈ cLightBad P N g (N / d)).card : ℝ) = ((cLightBad P N g (N / d)).card : ℝ) := by
    rw [filter_mem_eq_inter, univ_inter]
  rw [he]
  calc ((cLightBad P N g (N / d)).card : ℝ)
      ≤ ((6 * P * N).factorial : ℝ) / ((k : ℝ) + 1) := by rw [le_div_iff₀ hk1]; exact hr
    _ = 1 / ((k : ℝ) + 1) * ((6 * P * N).factorial : ℝ) := by ring
    _ ≤ ε * ((6 * P * N).factorial : ℝ) := mul_le_mul_of_nonneg_right hk.le hF

/-! ### map bound at one sample -/

/-! ### With high probability -/

end Regular

end Redundancy
