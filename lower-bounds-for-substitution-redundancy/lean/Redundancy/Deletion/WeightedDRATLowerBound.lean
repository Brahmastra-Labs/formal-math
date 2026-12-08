import Redundancy.Deletion.WeightedDRAT
import Redundancy.Cnf.MapBound.CoveredHeavy

/-!
# The lower bound for weighted DRAT⁻

Proposition 14 on faces: weighted DRAT⁻ refutations with arbitrary deletion and RAT lines of
any width, on formulas with the good event of the random regular model (`DelW.lowerBoundW`).
-/

namespace Redundancy

namespace WeightedDRAT

open Finset DRATNonlin DegreeSize SolverCertificates DRATDeg WeightedDRAT

variable {n : ℕ}

/-- **Telescoping certificate**: if every suffix product of `1 + g` has degree `≤ m`, then
`1 + ∏ (1 + g)` is in the degree-`m` error span of the line. -/
theorem tele (l : PLine n) (m : ℕ)
    (hl : ∀ k, DegLE (ZMod 2) m ((l.drop k).map fun g : Vertex n → ZMod 2 =>
      (1 + g : Vertex n → ZMod 2)).prod) :
    1 + (l.map fun g : Vertex n → ZMod 2 => (1 + g : Vertex n → ZMod 2)).prod ∈ errSpan l m := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [f2_add_self]
    exact Submodule.zero_mem _
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons]
    have e1 : 1 + (1 + g) * (l.map fun g : Vertex n → ZMod 2 => (1 + g : Vertex n → ZMod 2)).prod
        = (1 + (l.map fun g : Vertex n → ZMod 2 => (1 + g : Vertex n → ZMod 2)).prod) +
          (l.map fun g : Vertex n → ZMod 2 => (1 + g : Vertex n → ZMod 2)).prod * g := by ring
    rw [e1]
    refine Submodule.add_mem _ ?_ ?_
    · have hle : errSpan l m ≤ errSpan (g :: l) m := by
        refine Submodule.span_mono fun x hx => ?_
        obtain ⟨g', hg', U, hU, rfl⟩ := hx
        exact ⟨g', List.mem_cons_of_mem _ hg', U, hU, rfl⟩
      exact hle (ih fun k => by simpa using hl (k + 1))
    · refine Submodule.subset_span ⟨g, List.mem_cons_self, _, ?_, rfl⟩
      simpa using hl 1

/-- `1 + litF` is the indicator of the literal. -/
theorem one_add_litF (Φ : Vertex n → Vertex n) (ib : Fin n × Bool) :
    (1 + litF Φ ib : Vertex n → ZMod 2) = fun v => lits (ZMod 2) {ib} (Φ v) := by
  funext v
  rw [lits_singleton]
  simp only [Pi.add_apply, Pi.one_apply, litF, bitVal]
  cases Φ v ib.1 <;> cases ib.2 <;> decide

/-- A product of literal indicators has degree at most the total weight. -/
theorem degLE_prod_list {Φ : Vertex n → Vertex n} {δ : Fin n → ℕ}
    (h : ∀ i, DegLE (ZMod 2) (δ i) (coordI Φ i)) (L : List (Fin n × Bool)) :
    DegLE (ZMod 2) ((L.map fun ib => δ ib.1).sum)
      ((L.map fun ib => (1 + litF Φ ib : Vertex n → ZMod 2)).prod) := by
  induction L with
  | nil => simpa using degLE_one (K := ZMod 2) (n := n) 0
  | cons ib L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [one_add_litF]
    exact (degLE_lit_w (h ib.1) ib.2).mul ih

theorem sum_drop_le (L : List ℕ) (k : ℕ) : (L.drop k).sum ≤ L.sum := by
  have := List.sum_take_add_sum_drop L k
  omega

/-- **The weighted firing certificate**: no width needed. -/
theorem fireCert_of_weight {Φ : Vertex n → Vertex n} {δ : Fin n → ℕ}
    (h : ∀ i, DegLE (ZMod 2) (δ i) (coordI Φ i)) {A : Pattern n} {m : ℕ}
    (hm : ratW δ A ≤ m) : FireCert m Φ A := by
  have h1 := tele (litL Φ A.fixed) m fun k => by
    have e : (((litL Φ A.fixed).drop k).map fun g : Vertex n → ZMod 2 =>
        (1 + g : Vertex n → ZMod 2)) =
        (A.fixed.toList.drop k).map fun ib => (1 + litF Φ ib : Vertex n → ZMod 2) := by
      simp only [litL, List.map_drop, List.map_map]
      rfl
    rw [e]
    refine (degLE_prod_list h _).mono (le_trans ?_ hm)
    have e2 : ((A.fixed.toList.drop k).map fun ib => δ ib.1) =
        (A.fixed.toList.map fun ib => δ ib.1).drop k := by
      rw [List.map_drop]
    rw [e2]
    refine (sum_drop_le _ k).trans (le_of_eq ?_)
    unfold ratW
    rw [Finset.sum_map_toList]
  have e : 1 + ((litL Φ A.fixed).map fun g => 1 + g).prod =
      fun v => if A.Covers (Φ v) then (0 : ZMod 2) else 1 := by
    funext v
    rw [Pi.add_apply, Pi.one_apply, DRATDeg.prod_one_add]
    have : (litL Φ A.fixed).Sol v ↔ A.Covers (Φ v) := sol_litL Φ A.fixed v
    by_cases hc : A.Covers (Φ v)
    · rw [if_pos (this.mpr hc), if_pos hc]
      decide
    · rw [if_neg (fun h => hc (this.mp h)), if_neg hc, add_zero]
  rw [e] at h1
  exact h1

/-- **The replay without a width budget**: multipliers of degree `2d`. -/
theorem DelW.replayW {U : Finset (Fin n)} {w d : ℕ} (hd : 1 ≤ d) {base G : Finset (Pattern n)}
    {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ} (h : WeightedDRAT.DelW U w d base G Ψ δ t)
    (β : Vertex n) :
    ∃ L : List (PLine n), PChecked d (d + d) (restrictF U β base) L ∧
      (∀ P ∈ G, litL (Ψ ∘ Cnf.fixOn U β) P.fixed ∈ L) ∧ G.card ≤ base.card + t ∧
      L.length ≤ 2 * base.card + t * ((base.card + t) * (n + 4)) := by
  classical
  have hstep : ∀ (t k g : ℕ), g ≤ base.card + t → k ≤ (g + 1) * (n + 4) →
      2 * base.card + t * ((base.card + t) * (n + 4)) + k ≤
        2 * base.card + (t + 1) * ((base.card + (t + 1)) * (n + 4)) := by
    intro t k g hg hk
    have h1 : (g + 1) * (n + 4) ≤ (base.card + t + 1) * (n + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (t + 1) * ((base.card + (t + 1)) * (n + 4)) =
        t * ((base.card + t) * (n + 4)) + t * (n + 4) + (base.card + t + 1) * (n + 4) := by ring
    have h3 : 0 ≤ t * (n + 4) := Nat.zero_le _
    omega
  have hE : d ≤ d + d := Nat.le_add_right _ _
  induction h with
  | start =>
    obtain ⟨L, hc, hG, hlen⟩ := start_lines (E := d + d) hd U β base
    exact ⟨L, hc, hG, le_rfl, by simpa using hlen⟩
  | @sieve G Ψ δ t A h' hs ih =>
    obtain ⟨L, hc, hG, hcard, hlen⟩ := ih
    obtain ⟨L2, hc2, hl2, hm2⟩ := sieve_replay (h'.coordDeg hd β) hc hG hs
    refine ⟨L2 ++ L, hc2, fun P hP => ?_, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    · rcases Finset.mem_insert.mp hP with rfl | hP
      · exact hm2
      · exact List.mem_append_right _ (hG P hP)
    · rw [List.length_append]
      have := hstep t L2.length G.card hcard (by nlinarith)
      omega
  | @del G Ψ δ t P h' ih =>
    obtain ⟨L, hc, hG, hcard, hlen⟩ := ih
    refine ⟨L, hc, fun Q hQ => hG Q (Finset.mem_of_mem_erase hQ),
      (Finset.card_erase_le).trans (by omega), ?_⟩
    have := hstep t 0 G.card hcard (Nat.zero_le _)
    omega
  | @rup G Ψ δ t A h' hA ih =>
    obtain ⟨L, hc, hG, hcard, hlen⟩ := ih
    obtain ⟨L2, hc2, hl2, hm2⟩ := rup_replay (h'.coordDeg hd β) hc hG hA
    refine ⟨L2 ++ L, hc2, fun P hP => ?_, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    · rcases Finset.mem_insert.mp hP with rfl | hP
      · exact hm2
      · exact List.mem_append_right _ (hG P hP)
    · rw [List.length_append]
      have := hstep t L2.length G.card hcard (by nlinarith)
      omega
  | @rat G Ψ δ t A x c h' hx hck hA hW ih =>
    obtain ⟨L, hc, hG, hcard, hlen⟩ := ih
    have hΦ := h'.coordDeg hd β
    have hΦ' : CoordDeg (ZMod 2) d (flipAt A x c ∘ (Ψ ∘ Cnf.fixOn U β)) :=
      (WeightedDRAT.DelW.rat x c h' hx hck hA hW).coordDeg hd β
    have hcert : FireCert d (Ψ ∘ Cnf.fixOn U β) A :=
      fireCert_of_weight ((h'.inv hd).2 β) hW
    obtain ⟨L2, hc2, hl2, hm2⟩ := rat_replay_all hE hΦ hΦ' hx hck hc hG G subset_rfl
    obtain ⟨L3, hc3, hl3, hm3⟩ := rat_replay_new hE hE hΦ hΦ' hx hcert hc2
    refine ⟨L3 ++ (L2 ++ L), hc3, fun P hP => ?_, (Finset.card_insert_le _ _).trans (by omega),
      ?_⟩
    · rcases Finset.mem_insert.mp hP with rfl | hP
      · exact hm3
      · exact List.mem_append_right _ (hm2 P hP)
    · rw [List.length_append, List.length_append]
      have := hstep t (L3.length + L2.length) G.card hcard (by nlinarith)
      omega

/-- For every `β`, a `Res(PC_d)` refutation of the restriction with multipliers of degree `2d`. -/
theorem DelW.pRefutationW {U : Finset (Fin n)} {w d : ℕ} (hd : 1 ≤ d)
    {base G : Finset (Pattern n)} {Ψ : Vertex n → Vertex n} {δ : Fin n → ℕ} {t : ℕ}
    (h : WeightedDRAT.DelW U w d base G Ψ δ t) (href : Pattern.empty n ∈ G) (β : Vertex n) :
    ∃ L : List (PLine n), PRefutation d (d + d) (restrictF U β base) L ∧
      L.length ≤ 2 * base.card + t * ((base.card + t) * (n + 4)) := by
  obtain ⟨L, hc, hG, -, hlen⟩ := DelW.replayW hd h β
  have := hG _ href
  rw [show (Pattern.empty n).fixed = ∅ from rfl, litL_empty] at this
  exact ⟨L, ⟨hc, this⟩, hlen⟩

open Cnf.Sparse in
/-- **`DelW.lowerBoundW`: weighted DRAT⁻, arbitrary deletion, RAT lines of any width.** -/
theorem DelW.lowerBoundW {P N : ℕ} {F : Finset (Pattern (N * 3))} (hF : RegExp P N F) (hP : 1 ≤ P)
    {U : Finset (Fin (N * 3))} {w d : ℕ} (hd : 1 ≤ d) (h2u : 2 * U.card ≤ pcDegree P N)
    (h8 : 8 * d ≤ pcDegree P N - U.card)
    {G : Finset (Pattern (N * 3))} {Ψ : Vertex (N * 3) → Vertex (N * 3)} {δ : Fin (N * 3) → ℕ}
    {t : ℕ} (h : WeightedDRAT.DelW U w d F G Ψ δ t) (href : Pattern.empty (N * 3) ∈ G) :
    Real.exp ((((pcDegree P N - U.card) / (4 * d) : ℕ) : ℝ) /
        (2 * ((16 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ d)) ≤
      ((2 * F.card + t * ((F.card + t) * (N * 3 + 4)) : ℕ) : ℝ) :=
  hammer_lowerBound (e := d + d) hF hP U hd h2u h8 (by omega) fun β => DelW.pRefutationW hd h href β

end WeightedDRAT

end Redundancy
