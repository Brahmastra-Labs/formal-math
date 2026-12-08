import Statement

/-!
# The barrier of Section 8

`Barrier` of `Statement.lean`: if DRAT⁻ refutations of random regular 3-CNF formulas need
superpolynomial size, then either DRAT⁻ does not polynomially simulate extended resolution, or
extended resolution refutations of these formulas need superpolynomial size. The proof composes
a polynomial simulation with the size bound; it uses only the definitions.
-/

namespace Redundancy

open Finset

theorem not_taut_of_simpleRegular {P N : ℕ} {F : CNF (N * 3)} (h : SimpleRegular P N F) :
    ∀ C ∈ F, ¬ Taut C := by
  intro C hC ⟨x, h1, h0⟩
  have h3 := h.1 C hC
  have hv := h.2.2 {C} (by simpa using hC) (by simp) (by simp)
  simp only [card_singleton, singleton_biUnion] at hv
  unfold clauseVars at hv
  have hle : (C.image Prod.fst).card ≤ C.card := card_image_le
  have heq : (C.image Prod.fst).card = C.card := by omega
  have hinj := (card_image_iff.mp heq)
  have := hinj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h0) rfl
  simp at this

theorem occurs_of_simpleRegular {P N : ℕ} {F : CNF (N * 3)} (h : SimpleRegular P N F)
    (hP : 1 ≤ P) : ∀ x, Occurs F x := by
  intro x
  have hpos : 0 < (F.filter fun C => ((x, true) : Lit (N * 3)) ∈ C).card := by
    rw [h.2.1 (x, true)]
    exact hP
  obtain ⟨C, hC⟩ := card_pos.mp hpos
  exact ⟨C, (mem_filter.mp hC).1, true, (mem_filter.mp hC).2⟩

open Classical in
theorem regularSuperpoly_mono {P : ℕ} {L1 L2 : ∀ N : ℕ, CNF (N * 3) → ℕ → Prop}
    (h : ∀ c K : ℕ, ∃ c' K' : ℕ, ∀ N (F : CNF (N * 3)), SimpleRegular P N F →
      L1 N F (c' * (N + 1) ^ K') → L2 N F (c * (N + 1) ^ K)) :
    RegularSuperpoly P L1 → RegularSuperpoly P L2 := by
  intro hs c K ε hε
  obtain ⟨c', K', hi⟩ := h c K
  filter_upwards [hs c' K' ε hε] with N hN
  refine hN.trans ?_
  exact_mod_cast card_le_card fun F hF => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hF
    exact mem_filter.mpr ⟨mem_univ _, h1, hi N F h1 h2⟩

/-- **The barrier, per polynomial**: a polynomial simulation `q` turns a superpolynomial lower
bound for DRAT⁻ into one for extended resolution. -/
theorem erLong_of_dratLong {q : ℕ → ℕ} (hq : Poly q) (hsim : DratSimulatesER q) {P : ℕ}
    (hP : 1 ≤ P) (c K : ℕ) :
    ∃ c' K' : ℕ, ∀ N (F : CNF (N * 3)), SimpleRegular P N F →
      DratLong F (c' * (N + 1) ^ K') → ERLong F (c * (N + 1) ^ K) := by
  obtain ⟨C, k, hCk⟩ := hq
  refine ⟨C * (c + 1) ^ k, K * k, fun N F hF hD M h E hE => ?_⟩
  by_contra hm
  push Not at hm
  obtain ⟨D, hDr, hlen⟩ := hsim (N * 3) M h F (not_taut_of_simpleRegular hF)
    (occurs_of_simpleRegular hF hP) E hE
  have hB : 1 ≤ (N + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have h1 : M + F.card + erSize E + 1 ≤ (c + 1) * (N + 1) ^ K := by nlinarith
  have h2 : q (M + F.card + erSize E) ≤ C * (c + 1) ^ k * (N + 1) ^ (K * k) := by
    refine (hCk _).trans ?_
    calc C * (M + F.card + erSize E + 1) ^ k ≤ C * ((c + 1) * (N + 1) ^ K) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k)
      _ = C * (c + 1) ^ k * (N + 1) ^ (K * k) := by rw [mul_pow, ← pow_mul]; ring
  have := hD D hDr
  omega

/-- **The barrier.** -/
theorem Bridge.barrier : Barrier := by
  intro P hP hcell
  by_cases hs : ∃ q, Poly q ∧ DratSimulatesER q
  · obtain ⟨q, hq, hsim⟩ := hs
    exact Or.inr (regularSuperpoly_mono (erLong_of_dratLong hq hsim hP) hcell)
  · exact Or.inl hs

end Redundancy
