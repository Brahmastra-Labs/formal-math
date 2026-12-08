import Redundancy.OtherSystems.BCXorExpansion
import Redundancy.Deletion.DRATRepairDegreeRandom
import Redundancy.OtherSystems.ERDegree
import Redundancy.OtherSystems.LocalERSize
import Redundancy.OtherSystems.DegreeSizeCorollaries
import Redundancy.OtherSystems.DepthThreePCRandom
import Redundancy.OtherSystems.DepthThreePCRank
import Redundancy.Models.Regular.ConfigurationFields
import Redundancy.Models.Regular.RegularDeletion

/-!
# Other proof systems on random regular 3-CNF formulas

The properties of a 3-CNF used by the lower bounds of Proposition 11(b) (expansion, polynomial
calculus degree), their probability in the regular model, and the lower bounds for Res(⊕), RAT over
Res(⊕), depth-three polynomial calculus and restricted extended resolution
(`randomRegular3Cnf_boundedER_lowerBound`). Serves Proposition 11(b) and the supporting lower bounds
for other systems (not in the paper).
-/

/-! ## Res(⊕), `ΣΠΣ`-PC and restricted ER on the regular model

The layered theorems, use four properties
of the formula and nothing else of the model. `RegExp P N F` collects them:

* `unsat`; `supp3`: three distinct variables per clause; `deg`: every variable in at most `2P`
  clauses; `ls`: any `1 ≤ j ≤ 4` clauses read at least `2j + 1` variables;
* `expD`: `(2 − 1/(4P+1))` expansion of the supports up to `3N / (108P)^{4P+1}` clauses;
* `lit`: every literal in at least `P` clauses (used only for BC⁻ / RAT⁻ over Res(⊕)).

From `RegExp` (deterministic, one formula; `D = pcDegree P N`, linear in `n = 3N`):

* `RegExp.not_refutes`: no polynomial calculus refutation of degree `D`, over any field;
* `RegExp.xor_size`: dag-like Res(⊕) needs `exp (xorLineRate P · N)` lines;
* `RegExp.sps_size`: semantic `ΣΠΣ`-PC over `𝔽₂` needs `2^{⌊N / spsLayE P⌋}` product terms;
* `regExp_bcXor_size_lowerBound`: BC⁻ / RAT⁻ over Res(⊕) needs
  `2^{bxD² / (c · 3N)} / (3 · 2^{6P+1})` lines (`P ≥ 5`);
* `RegExp.erLocal`, `RegExp.erDeg`, `RegExp.erDepth`: ER with extension variables depending on
  at most `s` variables of the formula, of `𝔽₂`-degree at most `s`, or of nesting depth at most
  `h` (`s = 2^h`), any number of them, in a cube of any dimension, has
  `exp (⌊D/4s⌋ / (2 (8 c_P)^s)) ≤ 2 |F| + faceERSize L`.

With high probability (`P ≥ 8`), for the uniform simple regular 3-CNF:

* `uniform_simpleRegular_regExp`: all but an `ε` fraction of `fSimpleSet P N` has `RegExp`;
* **`randomRegular3Cnf_resLin_lowerBound`**, **`randomRegular3Cnf_ratResLin_lowerBound`**,
  **`randomRegular3Cnf_depthThreePC_lowerBound`**, **`randomRegular3Cnf_boundedER_lowerBound`**: one
  theorem per
  system. -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Finset Filter ARLowerBound DRATNonlin PolyCalc
open Counting DegreeSize DepthThreePC ERDepth HelperDepth LocalER
open ERDegree XorRigidity NearAutomorphism XorExpansion BCXor

variable {P N : ℕ}

/-- **The properties of a 3-CNF on `3N` variables used by the lower bounds .** -/
structure RegExp (P N : ℕ) (F : Finset (Pattern (N * 3))) : Prop where
  unsat : ¬ SatF F ∅
  supp3 : ∀ Q ∈ F, Q.support.card = 3
  deg : ∀ x : Fin (N * 3), (F.filter fun Q => x ∈ Q.support).card ≤ 2 * P
  ls : ∀ E ⊆ F, E.Nonempty → E.card ≤ 4 → 2 * E.card + 1 ≤ (E.biUnion Pattern.support).card
  expD : ∀ C ⊆ F, C.card ≤ bcDupRexp P N →
    (2 * (4 * P + 1) - 1) * C.card ≤ (4 * P + 1) * (C.biUnion Pattern.support).card
  lit : ∀ (x : Fin (N * 3)) (b : Bool), P ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card

namespace RegExp

variable {F : Finset (Pattern (N * 3))}

theorem twoMeet (h : RegExp P N F) : TwoMeet F := by
  classical
  intro Q hQ Q' hQ' hne u w hu hu' hw hw'
  have h2 := h.ls {Q, Q'} (by
    intro R hR
    rcases mem_insert.mp hR with rfl | hR
    · exact hQ
    · rw [mem_singleton.mp hR]; exact hQ') (insert_nonempty _ _)
    (by rw [card_pair hne]; norm_num)
  rw [card_pair hne, biUnion_insert, singleton_biUnion] at h2
  have hu3 := card_union_add_card_inter Q.support Q'.support
  rw [h.supp3 Q hQ, h.supp3 Q' hQ'] at hu3
  have hle : (Q.support ∩ Q'.support).card ≤ 1 := by omega
  exact card_le_one.mp hle u (mem_inter.mpr ⟨hu, hu'⟩) w (mem_inter.mpr ⟨hw, hw'⟩)

theorem fixed_card (h : RegExp P N F) : ∀ Q ∈ F, Q.fixed.card ≤ 3 := fun Q hQ => by
  have := Q.card_support_eq_width
  unfold Pattern.width at this
  rw [← this, h.supp3 Q hQ]

/-- **Boundary expansion** (`sparse_bdry_exp`). -/
theorem bdry_exp (h : RegExp P N F) (hP : 1 ≤ P) :
    ∀ Γ ⊆ F, Γ.card ≤ bcDupRexp P N → Γ.card ≤ 2 * (bdry Γ).card := by
  intro Γ hΓ hR
  have h1 : (2 * (4 * P + 1) - 1) * Γ.card ≤ (4 * P + 1) * (vars Γ).card := h.expD Γ hΓ hR
  have h2 := two_mul_card_vars_le Γ
  have h3 : ∑ Q ∈ Γ, Q.support.card = 3 * Γ.card := by
    rw [sum_congr rfl fun Q hQ => h.supp3 Q (hΓ hQ), sum_const, smul_eq_mul, mul_comm]
  rw [h3] at h2
  have h4 : 2 * (4 * P + 1) - 1 = 8 * P + 1 := by omega
  rw [h4] at h1
  by_contra hlt
  push Not at hlt
  nlinarith

/-- **Strict boundary expansion** (`sparse_bdry_strict`). -/
theorem bdry_strict (h : RegExp P N F) (hP : 1 ≤ P) :
    ∀ Γ ⊆ F, Γ.Nonempty → Γ.card ≤ bcDupRexp P N → Γ.card < 2 * (bdry Γ).card := by
  intro Γ hΓ hne hR
  have h1 : (2 * (4 * P + 1) - 1) * Γ.card ≤ (4 * P + 1) * (vars Γ).card := h.expD Γ hΓ hR
  have h2 := two_mul_card_vars_le Γ
  have h3 : ∑ Q ∈ Γ, Q.support.card = 3 * Γ.card := by
    rw [sum_congr rfl fun Q hQ => h.supp3 Q (hΓ hQ), sum_const, smul_eq_mul, mul_comm]
  rw [h3] at h2
  have hpos : 0 < Γ.card := Finset.card_pos.mpr hne
  have h4 : 2 * (4 * P + 1) - 1 = 8 * P + 1 := by omega
  rw [h4] at h1
  by_contra hlt
  push Not at hlt
  have h5 : 4 * (vars Γ).card ≤ 7 * Γ.card := by omega
  have h6 : (4 * P + 1) * (4 * (vars Γ).card) ≤ (4 * P + 1) * (7 * Γ.card) :=
    Nat.mul_le_mul_left _ h5
  nlinarith

/-- The hypotheses . -/
theorem params (h : RegExp P N F) (hP : 1 ≤ P) (hD : 1 ≤ pcDegree P N) :
    Params F (bcDupRexp P N) 2 (7 * pcDegree P N) 3 (pcDegree P N) where
  exp := h.bdry_exp hP
  hs := by
    have := Nat.div_mul_le_self (bcDupRexp P N) 28
    unfold pcDegree
    omega
  hs1 := by
    have := Nat.div_mul_le_self (bcDupRexp P N) 28
    unfold pcDegree at hD
    omega
  hw := fun Q hQ => (h.supp3 Q hQ).le
  hm := by omega

/-- **The polynomial calculus degree lower bound, over every field** (`sparse_not_refutes`). -/
theorem not_refutes (h : RegExp P N F) (K : Type*) [Field K] (hP : 1 ≤ P)
    (hD : 3 ≤ pcDegree P N) : ¬ DRATNonlin.Refutes K F (pcDegree P N) :=
  (h.params hP (by omega)).not_refutes hD

/-- **Dag-like Res(⊕)** (`sparse_xor_size` with `xorLineRate_mul_le`). -/
theorem xor_size (h : RegExp P N F) (hP : 1 ≤ P) (hD : 96 ≤ pcDegree P N)
    (hN : 28 * (108 * P) ^ (4 * P + 1) ≤ N) {L : List (XorLine (N * 3))}
    (hL : XorRefutation F L) : Real.exp (xorLineRate P * N) ≤ L.length :=
  (Real.exp_le_exp.mpr (xorLineRate_mul_le hP hN)).trans
    (xor_size_exp (h.not_refutes (ZMod 2) hP (by omega)) h.fixed_card (by omega) (by omega) hL)

end RegExp

/-- **Semantic `ΣΠΣ`-PC from expansion** (`sparse_sps_size` for a general formula). -/
theorem RegExp.sps_size {F : Finset (Pattern (N * 3))} (h : RegExp P N F) (hP : 1 ≤ P)
    (hD : 3 * (pcBall P + 2) ≤ pcDegree P N)
    (hN : spsLayE P ≤ N) {π : List (SPSLine (N * 3))}
    (hπ : SPSRefutation (faceAx (ZMod 2) F) π) : 2 ^ (N / spsLayE P) ≤ size π := by
  set b := pcBall P with hb
  set D := pcDegree P N with hDdef
  set C₁ := 28 * (108 * P) ^ (4 * P + 1) with hC₁
  set k := D / (3 * (b + 2)) with hk
  have hb1 : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
  have hkD : k * (3 * (b + 2)) ≤ D := Nat.div_mul_le_self _ _
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hDlt : D < 3 * (b + 2) * (k + 1) := Nat.lt_mul_div_succ D (by omega)
  have hDn : D ≤ N * 3 := by
    rw [hDdef]
    unfold pcDegree bcDupRexp
    exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hkb : k * (3 * (b + 2)) = 3 * (k + (b + 1) * k) := by ring
  have hbk : (b + 1) * k = b * k + k := by ring
  have hpar := h.params hP (show 1 ≤ pcDegree P N by omega)
  have hbound := cnf_sps_bound (k := k) (r := (b + 1) * k) (d := 2 * P) hpar
    (show 3 ≤ pcDegree P N by omega) (fun Q hQ => (h.supp3 Q hQ).ge.trans' (by norm_num))
    (h.bdry_strict hP) h.deg (by omega)
    (by
      have : k * 9 ≤ k * (3 * (b + 2)) := Nat.mul_le_mul_left k (by omega)
      omega)
    (by
      have : k * 9 ≤ k * (3 * (b + 2)) := Nat.mul_le_mul_left k (by omega)
      omega) hπ
  have hlin := pcDegree_linear hP N
  rw [← hDdef, ← hC₁] at hlin
  have hnc : N * 3 ≤ spsLayC P * k := by
    have h1 : (D + 1) * C₁ ≤ 3 * (b + 2) * (k + 1) * C₁ := Nat.mul_le_mul_right _ (by omega)
    have h2 : 3 * (b + 2) * (k + 1) * C₁ ≤ 3 * (b + 2) * (2 * k) * C₁ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h3 : spsLayC P * k = 3 * (b + 2) * (2 * k) * C₁ := by
      unfold spsLayC
      rw [← hb, ← hC₁]
      ring
    omega
  have hc0 : 0 < spsLayC P := by
    rcases Nat.eq_zero_or_pos (spsLayC P) with h0 | h0
    · rw [h0, zero_mul] at hnc
      have : 0 < spsLayE P := by
        unfold spsLayE
        omega
      unfold spsLayE at hN
      rw [h0] at hN
      omega
    · exact h0
  have h2S := two_pow_le_of_spread (n := N * 3) (b := b) (k := k) (r := (b + 1) * k)
    (c := spsLayC P) (S := size π) le_rfl (by omega) (by omega) hc0 hbound
  -- `N / E + 1 ≤ k / c`
  set c := spsLayC P with hc
  set q := N / spsLayE P with hq
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by unfold spsLayE; positivity)).mpr (by omega)
  have hqE : q * spsLayE P ≤ N := Nat.div_mul_le_self _ _
  have hkc : 2 * q ≤ k / c := by
    rw [Nat.le_div_iff_mul_le hc0]
    have h1 : 2 * q * c * c ≤ N := by
      unfold spsLayE at hqE
      calc 2 * q * c * c = q * (2 * (c * c)) := by ring
        _ ≤ N := hqE
    have h2 : 2 * q * c * c ≤ c * k := by omega
    have h3 : 2 * q * c * c = c * (2 * q * c) := by ring
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_left h2 hc0
  have hpow : 2 ^ (q + 1) ≤ 2 ^ (k / c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at hpow
  omega

/-- **BC⁻ / RAT⁻ over Res(⊕)** (`sparse_bcXor_size_floor` for a general formula). -/
theorem regExp_bcXor_size_lowerBound :
    ∃ c : ℕ, 0 < c ∧ ∀ (P N : ℕ) (F : Finset (Pattern (N * 3))) (L : List (XorLine (N * 3))),
      5 ≤ P → RegExp P N F → 32 * bxW P ≤ bxD P N → BCXorRefutation F L →
      2 ^ (bxD P N ^ 2 / (c * (N * 3))) ≤ 3 * 2 ^ bxW P * L.length := by
  obtain ⟨c, hc, hfloor⟩ := bcXor_size_lowerBound_critExp
  refine ⟨c, hc, fun P N F L hP h hD href => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := bx_params P N
  have hW : 3 ≤ bxW P := by unfold bxW; omega
  have hcrit : CritExp F (bxS P N) (bxK P) :=
    critExp_of_expansion h.supp3 h.deg (fun x b => le_trans (by omega) (h.lit x b)) h.expD
      (by omega) (by omega) h1
  exact hfloor (N * 3) F (bxS P N) (bxK P) (bxM P N) (bxW P) (bxD P N) L
    h.supp3 h.twoMeet hcrit h2 (by omega) hW (card_nbhd_le h.supp3 h.deg) h3 hD href

/-- The good event for local ER, for a set of faces (`ERLocalGood`). -/
def ERLocalGoodF (P N : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ∀ (s m : ℕ) (e : Fin (N * 3) ↪ Fin m) (L : List (FaceERStep m)),
    1 ≤ s → 8 * s ≤ pcDegree P N → FaceERRefutes (F.image (Pattern.lift e)) L →
    ERLocal s L →
      Real.exp (((pcDegree P N / (4 * s) : ℕ) : ℝ) /
          (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ s)) ≤
        ((2 * F.card + faceERSize L : ℕ) : ℝ)

/-- The good event for low-degree ER, for a set of faces (`ERDegGood`). -/
def ERDegGoodF (P N : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ∀ (d m : ℕ) (e : Fin (N * 3) ↪ Fin m) (L : List (FaceERStep m)),
    1 ≤ d → 8 * d ≤ pcDegree P N → FaceERRefutes (F.image (Pattern.lift e)) L →
    ERDegAtMost d e L →
      Real.exp (((pcDegree P N / (4 * d) : ℕ) : ℝ) /
          (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)) ≤
        ((2 * F.card + faceERSize L : ℕ) : ℝ)

/-- The good event for bounded-depth ER, for a set of faces (`ERDepthGood`). -/
def ERDepthGoodF (P N : ℕ) (F : Finset (Pattern (N * 3))) : Prop :=
  ∀ (h m : ℕ) (e : Fin (N * 3) ↪ Fin m) (L : List (FaceERStep m)),
    8 * 2 ^ h ≤ pcDegree P N → FaceERRefutes (F.image (Pattern.lift e)) L →
    ERDepthAtMost h L →
      Real.exp (((pcDegree P N / (4 * 2 ^ h) : ℕ) : ℝ) /
          (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ 2 ^ h)) ≤
        ((2 * F.card + faceERSize L : ℕ) : ℝ)

/-- **Local ER from expansion** (`sparse_erLocal_size_clean`). -/
theorem RegExp.erLocal {F : Finset (Pattern (N * 3))} (h : RegExp P N F) (hP : 1 ≤ P)
    (hD3 : 3 ≤ pcDegree P N) : ERLocalGoodF P N F := by
  intro s m e L hs h8 hL hloc
  have hat : Real.exp (((pcDegree P N / (4 * s) : ℕ) : ℝ) *
        (((pcDegree P N / 4 + 1 - s) ^ s : ℕ) : ℝ) / (2 * (((N * 3 : ℕ) : ℝ) + 1) ^ s)) ≤
      ((2 * F.card + faceERSize L : ℕ) : ℝ) := by
    obtain ⟨Lp, hLp, hlen⟩ := erLocal_pRefutation hs e hL hloc
    set D := pcDegree P N with hDdef
    have hX : 4 * (s * (D / (4 * s))) ≤ D := by
      have := Nat.mul_div_le D (4 * s)
      calc 4 * (s * (D / (4 * s))) = 4 * s * (D / (4 * s)) := by ring
        _ ≤ D := this
    generalize hXd : s * (D / (4 * s)) = X at hX
    have hfl := h.not_refutes (ZMod 2) hP hD3
    have hpc := pc_size_exp (Kk := D / 4) (t := D / (4 * s)) hfl h.fixed_card hs
      (by omega) (by rw [hXd]; omega) (by rw [hXd]; omega) (by rw [hXd]; omega) hLp
    refine hpc.trans ?_
    exact_mod_cast hlen
  refine le_trans (Real.exp_le_exp.mpr ?_) hat
  have hr := sparse_ratio_ge (N := N) hP h8
  have h0 : (0 : ℝ) ≤ ((pcDegree P N / (4 * s) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc]
  calc ((pcDegree P N / (4 * s) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ s)
      = ((pcDegree P N / (4 * s) : ℕ) : ℝ) *
          (1 / (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr h0

/-- **Low-degree ER from expansion** (`sparse_erDeg_size_clean`). -/
theorem RegExp.erDeg {F : Finset (Pattern (N * 3))} (h : RegExp P N F) (hP : 1 ≤ P)
    (hD3 : 3 ≤ pcDegree P N) : ERDegGoodF P N F := by
  intro d m e L hd h8 hL hdeg
  have hat : Real.exp (((pcDegree P N / (4 * d) : ℕ) : ℝ) *
        (((pcDegree P N / 4 + 1 - d) ^ d : ℕ) : ℝ) / (2 * (((N * 3 : ℕ) : ℝ) + 1) ^ d)) ≤
      ((2 * F.card + faceERSize L : ℕ) : ℝ) := by
    obtain ⟨Lp, hLp, hlen⟩ := erDegAtMost_pRefutation hd e hL hdeg
    set D := pcDegree P N with hDdef
    have hX : 4 * (d * (D / (4 * d))) ≤ D := by
      have := Nat.mul_div_le D (4 * d)
      calc 4 * (d * (D / (4 * d))) = 4 * d * (D / (4 * d)) := by ring
        _ ≤ D := this
    generalize hXd : d * (D / (4 * d)) = X at hX
    have hfl := h.not_refutes (ZMod 2) hP hD3
    have hpc := pc_size_exp (Kk := D / 4) (t := D / (4 * d)) hfl h.fixed_card hd
      (by omega) (by rw [hXd]; omega) (by rw [hXd]; omega) (by rw [hXd]; omega) hLp
    refine hpc.trans ?_
    exact_mod_cast hlen
  refine le_trans (Real.exp_le_exp.mpr ?_) hat
  have hr := sparse_ratio_ge (N := N) hP h8
  have h0 : (0 : ℝ) ≤ ((pcDegree P N / (4 * d) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc]
  calc ((pcDegree P N / (4 * d) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)
      = ((pcDegree P N / (4 * d) : ℕ) : ℝ) *
          (1 / (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr h0

/-- Local ER contains bounded-depth ER (`s = 2^h`). -/
theorem ERLocalGoodF.depth {F : Finset (Pattern (N * 3))} (h : ERLocalGoodF P N F) :
    ERDepthGoodF P N F :=
  fun _ _ e L h8 hL hd => h _ _ e L Nat.one_le_two_pow h8 hL (erLocal_of_depth hd)

end Sparse

end Cnf

namespace Regular

open Redundancy.Cnf Redundancy.Cnf.Critical Redundancy.Cnf.Critical.Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor
open Finset SafeRestrictions DegreeSize DepthThreePC ERDepth
  BCXor

open DRATNonlin (faceAx)

open Redundancy.Cnf.Sparse

open Filter RandomClauses.FixedClauseThreshold Redundancy.Cnf.ConfigurationLocalLemma

variable {P N : ℕ}

/-- A simple sample with the model event has `RegExp`. -/
theorem regExp_cfgF {ω : CSample P N} (hs : CSimple ω) (h : CfgModel P N ω) :
    RegExp P N (cfgF ω) where
  unsat := h.unsat
  supp3 := cfgF_supp3 ω
  deg := cfgF_deg ω
  ls := cfgF_ls ω
  expD := cfgF_expD h.eD
  lit := fun x b => ((fSimple_cfgF hs).reg (x, b)).ge

open Classical in
/-- **A uniformly random simple regular 3-CNF has `RegExp`** (`P ≥ 8`): eventually in `N`,
`fSimpleSet P N` is non-empty and all but an `ε` fraction of its elements has `RegExp P N`. -/
theorem uniform_simpleRegular_regExp (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => RegExp P N F).card : ℝ) :=
  formula_transfer_ev (P := P) (by omega) (fun N ω => CfgModel P N ω)
    (fun N F => RegExp P N F)
    (fun ε' hε' => by
      filter_upwards [cfgModel_whp hP hε'] with N hN
      rw [uniformProbability_not] at hN
      linarith)
    (Eventually.of_forall fun N ω hs hg => by
      rw [← cfgF_eq_cfgRaw hs]; exact regExp_cfgF hs hg) hε

open Classical in
/-- **Dag-like Res(⊕) needs `exp (Ω(n))` lines on a uniformly random simple regular 3-CNF.**
For `P ≥ 8` and `ε > 0`, eventually in `N`: `fSimpleSet P N` is non-empty and at least a
`1 − ε` fraction of its elements `F` is unsatisfiable with `exp (xorLineRate P · N) ≤ |L|` for
every dag-like Res(⊕) refutation `L` of `F` (semantic weakening included). -/
theorem randomRegular3Cnf_resLin_lowerBound (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ SatF F ∅ ∧
          ∀ L : List (XorLine (N * 3)), XorRefutation F L →
            Real.exp (xorLineRate P * N) ≤ L.length).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_regExp hP hε,
    eventually_layPCDeg_ge (P := P) (by omega) 96,
    eventually_ge_atTop (28 * (108 * P) ^ (4 * P + 1))] with N hN h3 h4
  refine ⟨hN.1, hN.2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.unsat, fun L hL => hF.2.xor_size (by omega) h3 h4 hL⟩

open Classical in
/-- **BC⁻ / RAT⁻ over Res(⊕) needs `2^{Ω(n)}` lines on a uniformly random simple regular
3-CNF.** There is an absolute constant `c > 0` such that for `P ≥ 8` and `ε > 0`, eventually in
`N`: `fSimpleSet P N` is non-empty and at least a `1 − ε` fraction of its elements `F` is
unsatisfiable with `2^{bxD² / (c · 3N)} ≤ 3 · 2^{6P+1} · |L|` for every refutation `L` of `F` by
Res(⊕) steps and one-literal RAT / blocked lines over linear clauses, without new variables. -/
theorem randomRegular3Cnf_ratResLin_lowerBound :
    ∃ c : ℕ, 0 < c ∧ ∀ P : ℕ, 8 ≤ P → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ SatF F ∅ ∧
          ∀ L : List (XorLine (N * 3)), BCXorRefutation F L →
            2 ^ (bxD P N ^ 2 / (c * (N * 3))) ≤ 3 * 2 ^ bxW P * L.length).card : ℝ) := by
  obtain ⟨c, hc, hfloor⟩ := regExp_bcXor_size_lowerBound
  refine ⟨c, hc, fun P hP ε hε => ?_⟩
  filter_upwards [uniform_simpleRegular_regExp hP hε,
    eventually_bxD_ge (P := P) (by omega) (32 * bxW P)] with N hN hk
  refine ⟨hN.1, hN.2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.unsat, fun L hL => hfloor P N F L (by omega) hF.2 hk hL⟩

open Classical in
/-- **Semantic `ΣΠΣ`-PC over `𝔽₂` needs `2^{Ω(n)}` product terms on a uniformly random simple
regular 3-CNF.** For `P ≥ 8` and `ε > 0`, eventually in `N`: `fSimpleSet P N` is non-empty and
at least a `1 − ε` fraction of its elements `F` is unsatisfiable with
`2^{⌊N / spsLayE P⌋} ≤ size π` for every semantic `ΣΠΣ`-PC refutation `π` of the clause
indicators of `F`. -/
theorem randomRegular3Cnf_depthThreePC_lowerBound (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ SatF F ∅ ∧
          ∀ π : List (SPSLine (N * 3)), SPSRefutation (faceAx (ZMod 2) F) π →
            2 ^ (N / spsLayE P) ≤ size π).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_regExp hP hε,
    eventually_layPCDeg_ge (P := P) (by omega) (3 * (pcBall P + 2)),
    eventually_ge_atTop (spsLayE P)] with N hN h3 h4
  refine ⟨hN.1, hN.2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.unsat, fun π hπ => hF.2.sps_size (by omega) h3 h4 hπ⟩

open Classical in
/-- **Extended resolution with local, low-degree or bounded-depth extension variables needs
exponential size on a uniformly random simple regular 3-CNF.** For `P ≥ 8` and `ε > 0`,
eventually in `N`: `fSimpleSet P N` is non-empty and at least a `1 − ε` fraction of its elements
`F` is unsatisfiable and, with `D = pcDegree P N` and `c_P = 28 (108P)^{4P+1}`, every ER
refutation `L` of `F` placed in a cube of any dimension has
`exp (⌊D/4s⌋ / (2 (8 c_P)^s)) ≤ 2 |F| + faceERSize L` whenever `1 ≤ s`, `8 s ≤ D` and every
extension variable depends on at most `s` variables of `F` (`ERLocalGoodF`), or has
`𝔽₂`-degree at most `s` (`ERDegGoodF`), or `s = 2^h` and every extension variable has nesting
depth at most `h` (`ERDepthGoodF`). The number of extension variables is unrestricted. -/
theorem randomRegular3Cnf_boundedER_lowerBound (hP : 8 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (fSimpleSet P N).Nonempty ∧
      (1 - ε) * ((fSimpleSet P N).card : ℝ) ≤
        (((fSimpleSet P N).filter fun F => ¬ SatF F ∅ ∧ ERLocalGoodF P N F ∧
          ERDegGoodF P N F ∧ ERDepthGoodF P N F).card : ℝ) := by
  filter_upwards [uniform_simpleRegular_regExp hP hε,
    eventually_layPCDeg_ge (P := P) (by omega) 3] with N hN h3
  refine ⟨hN.1, hN.2.trans ?_⟩
  exact_mod_cast card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.unsat, hF.2.erLocal (by omega) h3, hF.2.erDeg (by omega) h3,
      (hF.2.erLocal (by omega) h3).depth⟩

end Regular

end Redundancy
