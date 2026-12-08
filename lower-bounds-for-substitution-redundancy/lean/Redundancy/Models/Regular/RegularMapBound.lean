import Redundancy.Models.Regular.ConfigurationFields
import Redundancy.Models.Regular.ConfigurationMapBound
import Redundancy.Cnf.MapBound.HeavyWhp

/-!
# The map bound for the configuration model

The count of heavy mapped clauses at a given expansion ratio, and the map bound for the
configuration model (`regular_clauses_onto_clauses_whp`). Used for Theorem 2.
-/

/-! ## The heavy count at ratio `P/2` and the threshold `7461`

The threshold `P ≥ 28116` of is the gap `μ < 16 γ` between the map bound
budget `μ = 6P/5 + 9` (heavy count `3P/5` per moved variable) and
`γ = gammaClose P ≈ 0.0796 P − 122`. The `3/5` is the layer cake of with `5/3`
expansion of the image clauses. The image clauses of the heavy mapped clauses number at most
`2P |M| / g`; for a fibre bound `g ≥ 4P (108P)^{4P+1}` they lie inside the radius of the
`(2 − 1/(4P+1))` expansion (field `expD`), and the same layer cake gives `P/2`.

* `Fold.mul_card_heavyMapCl_le'`, `Fold.mul_card_heavyMapCl_le`: the layer cake of with
  any expansion ratio `p |E| ≤ q |V(E)|`:
  `p g |heavyMapCl F σ g| ≤ q h (g + 3Δ) |M|` when `Δ |M| ≤ g R`.
* `heavyG2 P = 4P (108P)^{4P+1}`; `cfg_heavy2`: at a sample with `(2 − 1/(4P+1))` expansion,
  `2 |heavyMapCl| ≤ (P + 1) |M|` (`P ≥ 5`, `2 (108P)^{4P+1} ≤ 3N`).
* **`regular_clauses_onto_clauses_whp`**: `RegularMapBoundWhp P (P + 8)` for `P ≥ 8`: with high
  probability a signed
  substitution moving at least `deficitRadius P N` variables maps at most `(P/2 + 4)|M|` clauses
  onto
  clauses. -/

namespace Redundancy

namespace Cnf

namespace Fold

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

section Count

variable {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
include h3

/-- **The layer-cake count at expansion ratio `p/q`**: `p |heavyMapCl| ≤ q h (|M| + 3 |H|)`
when the image family is inside the expansion radius. -/
theorem mul_card_heavyMapCl_le' {h R p q : ℕ} (hS : SignDeg F h)
    (hexp : ∀ E ⊆ F, E.Nonempty → E.card ≤ R → p * E.card ≤ q * (E.biUnion Pattern.support).card)
    (σ : LitSubst n) (g : ℕ) (hR : (hImg F σ g).card ≤ R) :
    p * (heavyMapCl F σ g).card ≤ q * (h * ((nrMovedSet σ).card + 3 * (hImg F σ g).card)) := by
  classical
  set H := hImg F σ g with hH
  set w : Pattern n → ℕ := fun Q' => (hPre F σ g Q').card with hw
  set VH := H.biUnion Pattern.support with hVH
  set φ : Fin n → ℕ := fun y => h * (vfib σ y).card with hφ
  have hHF : H ⊆ F := filter_subset _ _
  have hcover : (heavyMapCl F σ g).card ≤ ∑ Q' ∈ H, w Q' := by
    have hsub : heavyMapCl F σ g ⊆ H.biUnion (hPre F σ g) := by
      intro Q hQ
      obtain ⟨Q', hQ', hs⟩ := exists_img_of_mem_mapCl (mem_filter.mp hQ).1
      exact mem_biUnion.mpr ⟨Q', mem_filter.mpr ⟨hQ', Q, hQ, hs⟩, mem_filter.mpr ⟨hQ, hs⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  set B := (heavyMapCl F σ g).card with hB
  have hwB : ∀ Q' ∈ H, w Q' ≤ B := fun Q' _ => card_le_card (filter_subset _ _)
  have hlevel : ∀ τ ∈ Icc 1 B, p * (H.filter fun Q' => τ ≤ w Q').card ≤
      q * (VH.filter fun y => τ ≤ φ y).card := by
    intro τ _
    set E := H.filter fun Q' => τ ≤ w Q' with hE
    rcases E.eq_empty_or_nonempty with he | hne
    · rw [he, card_empty, mul_zero]; exact Nat.zero_le _
    have hEH : E ⊆ H := filter_subset _ _
    have hx := hexp E (hEH.trans hHF) hne ((card_le_card hEH).trans hR)
    refine hx.trans (Nat.mul_le_mul_left _ (card_le_card fun y hy => ?_))
    obtain ⟨Q', hQ'E, hyQ'⟩ := mem_biUnion.mp hy
    obtain ⟨hQ'H, hτ⟩ := mem_filter.mp hQ'E
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q', hQ'H, hyQ'⟩,
      hτ.trans (card_hPre_le h3 hS σ g (hHF hQ'H) hyQ')⟩
  have hsumφ : ∑ y ∈ VH, φ y ≤ h * ((nrMovedSet σ).card + 3 * H.card) := by
    have hV : VH.card ≤ 3 * H.card := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun Q' hQ' => h3 Q' (hHF hQ'), sum_const, smul_eq_mul, mul_comm]
    calc ∑ y ∈ VH, φ y = h * ∑ y ∈ VH, (vfib σ y).card := by rw [mul_sum]
      _ ≤ h * ((nrMovedSet σ).card + VH.card) := Nat.mul_le_mul_left _ (sum_card_vfib_le σ VH)
      _ ≤ h * ((nrMovedSet σ).card + 3 * H.card) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hV _)
  calc p * (heavyMapCl F σ g).card ≤ p * ∑ Q' ∈ H, w Q' := Nat.mul_le_mul_left _ hcover
    _ = ∑ τ ∈ Icc 1 B, p * (H.filter fun Q' => τ ≤ w Q').card := by
        rw [sum_eq_sum_card_filter_le H w B hwB, mul_sum]
    _ ≤ ∑ τ ∈ Icc 1 B, q * (VH.filter fun y => τ ≤ φ y).card := sum_le_sum hlevel
    _ = q * ∑ τ ∈ Icc 1 B, (VH.filter fun y => τ ≤ φ y).card := by rw [mul_sum]
    _ ≤ q * ∑ y ∈ VH, φ y := Nat.mul_le_mul_left _ (sum_card_filter_le_le VH φ B)
    _ ≤ q * (h * ((nrMovedSet σ).card + 3 * H.card)) := Nat.mul_le_mul_left _ hsumφ

/-- **The heavy count at ratio `q h / p`**: `p g |heavyMapCl F σ g| ≤ q h (g + 3Δ) |M|` on a
formula with expansion `p |E| ≤ q |V(E)|` up to `R`, when `Δ |M| ≤ g R`. -/
theorem mul_card_heavyMapCl_le {h Δ R g p q : ℕ} (hS : SignDeg F h)
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ)
    (hexp : ∀ E ⊆ F, E.Nonempty → E.card ≤ R → p * E.card ≤ q * (E.biUnion Pattern.support).card)
    (σ : LitSubst n) (hg : 0 < g) (hR : Δ * (nrMovedSet σ).card ≤ g * R) :
    p * g * (heavyMapCl F σ g).card ≤ q * h * (g + 3 * Δ) * (nrMovedSet σ).card := by
  have hH := mul_card_hImg_le h3 hdeg σ g
  have hHR : (hImg F σ g).card ≤ R :=
    Nat.le_of_mul_le_mul_left (hH.trans hR) hg
  have hmain := mul_card_heavyMapCl_le' h3 hS hexp σ g hHR
  calc p * g * (heavyMapCl F σ g).card = g * (p * (heavyMapCl F σ g).card) := by ring
    _ ≤ g * (q * (h * ((nrMovedSet σ).card + 3 * (hImg F σ g).card))) :=
        Nat.mul_le_mul_left _ hmain
    _ = q * h * (g * (nrMovedSet σ).card + 3 * (g * (hImg F σ g).card)) := by ring
    _ ≤ q * h * (g * (nrMovedSet σ).card + 3 * (Δ * (nrMovedSet σ).card)) := by gcongr
    _ = q * h * (g + 3 * Δ) * (nrMovedSet σ).card := by ring

end Count

end Fold

end Cnf

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset SafeRestrictions

open Redundancy.Cnf.Sparse _root_.Redundancy.Cnf.Fold

open Filter RandomClauses.FixedClauseThreshold _root_.Redundancy.Cnf.MapBound

variable {P N : ℕ}

/-! ### The heavy half at ratio `P/2` -/

/-- **The fibre bound of **: `4P (108P)^{4P+1}`, a constant. -/
def heavyG2 (P : ℕ) : ℕ := 4 * P * (108 * P) ^ (4 * P + 1)

theorem heavyG2_pos (hP : 1 ≤ P) : 0 < heavyG2 P := by
  unfold heavyG2
  positivity

/-- The image clauses of the heavy mapped clauses are inside the radius of `expD`. -/
theorem heavyG2_radius (P : ℕ) {N : ℕ} (hN : 2 * (108 * P) ^ (4 * P + 1) ≤ N * 3) :
    2 * P * (N * 3) ≤ heavyG2 P * bcDupRexp P N := by
  set A := (108 * P) ^ (4 * P + 1) with hA
  rcases Nat.eq_zero_or_pos P with h0 | hP
  · rw [h0]; simp
  have hA0 : 0 < A := by positivity
  have h1 : N * 3 < N * 3 / A * A + A := Nat.lt_div_mul_add (a := N * 3) (b := A) hA0
  have h2 : N * 3 ≤ 2 * (N * 3 / A * A) := by
    have : A ≤ N * 3 / A * A := by
      have h3 : 2 ≤ N * 3 / A := (Nat.le_div_iff_mul_le hA0).mpr hN
      calc A = 1 * A := (one_mul A).symm
        _ ≤ N * 3 / A * A := Nat.mul_le_mul_right _ (by omega)
    omega
  calc 2 * P * (N * 3) ≤ 2 * P * (2 * (N * 3 / A * A)) := Nat.mul_le_mul_left _ h2
    _ = heavyG2 P * bcDupRexp P N := by unfold heavyG2 bcDupRexp; rw [← hA]; ring

/-- The budget `P + 1` at ratio `(4P+1)/(8P+1)`. -/
theorem heavyG2_budget (hP : 5 ≤ P) :
    2 * ((4 * P + 1) * P * (heavyG2 P + 3 * (2 * P))) ≤
      (2 * (4 * P + 1) - 1) * heavyG2 P * (P + 1) := by
  have hg : 7 * P * P ≤ heavyG2 P := by
    have h1 : 2 * P ≤ (108 * P) ^ (4 * P + 1) := by
      calc 2 * P ≤ 108 * P := by omega
        _ = (108 * P) ^ 1 := (pow_one _).symm
        _ ≤ (108 * P) ^ (4 * P + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold heavyG2
    nlinarith
  have e : 2 * (4 * P + 1) - 1 = 8 * P + 1 := by omega
  rw [e]
  nlinarith

/-- **The heavy half at ratio `P/2`**, from the sign degrees, the degree and `(2 − 1/(4P+1))`
expansion. -/
theorem cfg_heavy2 (ω : CSample P N) (hP : 5 ≤ P) (hN : 2 * (108 * P) ^ (4 * P + 1) ≤ N * 3)
    (hexp : ∀ C ⊆ cfgF ω, C.card ≤ bcDupRexp P N →
      (2 * (4 * P + 1) - 1) * C.card ≤ (4 * P + 1) * (C.biUnion Pattern.support).card)
    (σ : LitSubst (N * 3)) :
    2 * (heavyMapCl (cfgF ω) σ (heavyG2 P)).card ≤ (P + 1) * (nrMovedSet σ).card := by
  have hg : 0 < heavyG2 P := heavyG2_pos (by omega)
  have hk : (nrMovedSet σ).card ≤ N * 3 := (card_le_univ _).trans (by simp)
  have hmain := mul_card_heavyMapCl_le (p := 2 * (4 * P + 1) - 1) (q := 4 * P + 1)
    (cfgF_supp3 ω) (cfgF_signDeg ω) (cfgF_deg ω) (fun E hE _ hc => hexp E hE hc) σ
    hg ((Nat.mul_le_mul_left _ hk).trans (heavyG2_radius P hN))
  refine Nat.le_of_mul_le_mul_left ?_
    (show 0 < (2 * (4 * P + 1) - 1) * heavyG2 P from Nat.mul_pos (by omega) hg)
  calc (2 * (4 * P + 1) - 1) * heavyG2 P * (2 * (heavyMapCl (cfgF ω) σ (heavyG2 P)).card)
      = 2 * ((2 * (4 * P + 1) - 1) * heavyG2 P * (heavyMapCl (cfgF ω) σ (heavyG2 P)).card) := by
        ring
    _ ≤ 2 * ((4 * P + 1) * P * (heavyG2 P + 3 * (2 * P)) * (nrMovedSet σ).card) :=
        Nat.mul_le_mul_left _ hmain
    _ = 2 * ((4 * P + 1) * P * (heavyG2 P + 3 * (2 * P))) * (nrMovedSet σ).card := by ring
    _ ≤ (2 * (4 * P + 1) - 1) * heavyG2 P * (P + 1) * (nrMovedSet σ).card :=
        Nat.mul_le_mul_right _ (heavyG2_budget hP)
    _ = (2 * (4 * P + 1) - 1) * heavyG2 P * ((P + 1) * (nrMovedSet σ).card) := by ring

/-- **map bound at one sample with budget `P + 8`**: outside the light event, with
`(2 − 1/(4P+1))` expansion. -/
theorem cfg_mapBound2 {ω : CSample P N} (hP : 5 ≤ P)
    (hN : 2 * (108 * P) ^ (4 * P + 1) ≤ N * 3)
    (hexp : ∀ C ⊆ cfgF ω, C.card ≤ bcDupRexp P N →
      (2 * (4 * P + 1) - 1) * C.card ≤ (4 * P + 1) * (C.biUnion Pattern.support).card)
    (hL : ω ∉ cLightBad P N (heavyG2 P + 1) (N / heavyD P)) :
    MapBound (cfgF ω) (P + 8) 2 (deficitRadius P N) := by
  have hI : ∀ τ : LitSubst (N * 3), (∀ y, (vfib τ y).card ≤ heavyG2 P + 1) →
      N / heavyD P ≤ (nrMovedSet τ).card →
        2 * (mapCl (cfgF ω) τ).card ≤ 6 * (nrMovedSet τ).card := by
    intro τ hτ hT
    have h1 := chit_bound_of_not_mem hL (MapBound.vmap τ) fun y => by
      rw [← vfib_eq_fibre]; exact hτ y
    have h2 := card_mapCl_le_chit ω τ
    have h3 := MapBound.card_movedSet_vmap_le τ
    omega
  have hT : 2 * (2 * P) * (N / heavyD P) ≤ 1 * deficitRadius P N := by
    have := light_cond (P := P) (by omega) N
    simpa using this
  have h := mapBound_of_inj_fold (g := heavyG2 P) (a₁ := 6) (a₂ := P + 1) (a₃ := 1)
    (cfgF_deg ω) hI (fun σ _ => cfg_heavy2 ω hP hN hexp σ) hT
  have e : 6 + (P + 1) + 1 = P + 8 := by omega
  rwa [e] at h

/-- **map bound for the configuration model with budget `P + 8`** (heavy count `P/2`), for
`P ≥ 8`. -/
theorem regular_clauses_onto_clauses_whp (hP : 8 ≤ P) : RegularMapBoundWhp P (P + 8) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hd : 1 ≤ heavyD P := by
    have : 0 < sparseA (2 * P) := by unfold sparseA; positivity
    unfold heavyD
    exact Nat.succ_le_of_lt (by positivity)
  filter_upwards [cfgModel_whp hP hε2, cLightBad_whp P (heavyG2 P + 1) hd hε2,
    eventually_ge_atTop (2 * (108 * P) ^ (4 * P + 1))] with N hM hLt hN
  have hmono : uniformProbability (fun ω : CSample P N =>
      ¬ MapBound (cfgF ω) (P + 8) 2 (deficitRadius P N)) ≤
      uniformProbability (fun ω : CSample P N => ¬ CfgModel P N ω ∨
        ω ∈ cLightBad P N (heavyG2 P + 1) (N / heavyD P)) := by
    refine uniformProbability_mono fun ω hω => ?_
    by_contra hc
    push Not at hc
    exact hω (cfg_mapBound2 (by omega) (by omega) (cfgF_expD hc.1.eD) hc.2)
  have := prob_or_le (fun ω : CSample P N => ¬ CfgModel P N ω)
    (fun ω : CSample P N => ω ∈ cLightBad P N (heavyG2 P + 1) (N / heavyD P))
  linarith

/-! ### local deficit, the gap and the structure -/

end Regular

end Redundancy
