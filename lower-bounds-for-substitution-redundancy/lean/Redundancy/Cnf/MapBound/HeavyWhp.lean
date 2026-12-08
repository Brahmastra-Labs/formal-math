import Redundancy.Cnf.Fold
import Redundancy.Cnf.Sparse.Constants

/-!
# Heavy mapped clauses

On a formula with `5/3` expansion up to a radius, the heavy mapped clauses of any map number at most
`(3P/5)(1 + 6P/g)|M|`, by a count over image clauses. Used for Theorem 2.
-/

/-! ## The heavy count at ratio `3/5`

Fix a map `σ` and a fibre bound `g`. Let `H` (`hImg`) be the image clauses
of the heavy mapped clauses and `w(Q')` (`hPre`) the number of heavy mapped clauses sent to
`Q' ∈ H`.

* `card_hPre_le`: `w(Q') ≤ h · |fibre of y|` for **each** variable `y` of `Q'` (the preimages
  through one variable of the fibre forbid one value there, `card_preim_reading_le`).
* `mul_card_hImg_le`: every `Q' ∈ H` reads a target with more than `g` variables in its fibre,
  and such targets number at most `|M|/g`, so `g |H| ≤ Δ |M|`. -/

namespace Redundancy

namespace Cnf

namespace Fold

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### The layer cake -/

/-- **Layer cake**: `Σ f = Σ_{τ = 1}^{B} #{a : f a ≥ τ}` for `f ≤ B`. -/
theorem sum_eq_sum_card_filter_le {α : Type*} (s : Finset α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ a ∈ s, f a ≤ B) :
    ∑ a ∈ s, f a = ∑ τ ∈ Icc 1 B, (s.filter fun a => τ ≤ f a).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← card_filter]
  have h1 : (Icc 1 B).filter (fun τ => τ ≤ f a) = Icc 1 (f a) := by
    ext τ
    simp only [mem_filter, mem_Icc]
    have := hB a ha
    omega
  rw [h1, Nat.card_Icc]
  omega

/-- The levels below a value number at most that value. -/
theorem sum_card_filter_le_le {α : Type*} (s : Finset α) (f : α → ℕ) (B : ℕ) :
    ∑ τ ∈ Icc 1 B, (s.filter fun a => τ ≤ f a).card ≤ ∑ a ∈ s, f a := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [← card_filter]
  have h1 : (Icc 1 B).filter (fun τ => τ ≤ f a) ⊆ Icc 1 (f a) := by
    intro τ hτ
    simp only [mem_filter, mem_Icc] at hτ ⊢
    omega
  refine (card_le_card h1).trans ?_
  rw [Nat.card_Icc]
  omega

/-! ### Image clauses of the heavy mapped clauses -/

open Classical in
/-- The image clauses of the heavy mapped clauses. -/
noncomputable def hImg (F : Finset (Pattern n)) (σ : LitSubst n) (g : ℕ) : Finset (Pattern n) :=
  F.filter fun Q' => ∃ Q ∈ heavyMapCl F σ g, Q'.fixed ⊆ σ.pull Q.fixed

open Classical in
/-- The heavy mapped clauses sent to `Q'`. -/
noncomputable def hPre (F : Finset (Pattern n)) (σ : LitSubst n) (g : ℕ) (Q' : Pattern n) :
    Finset (Pattern n) :=
  (heavyMapCl F σ g).filter fun Q => Q'.fixed ⊆ σ.pull Q.fixed

/-- **Fibres are disjoint and hold at most one unmoved variable each.** -/
theorem sum_card_vfib_le (σ : LitSubst n) (Y : Finset (Fin n)) :
    ∑ y ∈ Y, (vfib σ y).card ≤ (nrMovedSet σ).card + Y.card := by
  classical
  have hdisj : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → Disjoint (vfib σ y) (vfib σ y') := by
    intro y _ y' _ hne
    refine disjoint_left.mpr fun x h1 h2 => hne ?_
    rw [← mem_vfib.mp h1, ← mem_vfib.mp h2]
  rw [← card_biUnion hdisj]
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
  by_cases hM : x ∈ nrMovedSet σ
  · exact mem_union_left _ hM
  · have := mem_vfib.mp hxy
    rw [vmap_of_not_moved hM] at this
    exact mem_union_right _ (this ▸ hy)

section Count

variable {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
include h3

/-- **Preimages through one target**: `w(Q') ≤ h · |fibre of y|` for each `y ∈ Q'`. -/
theorem card_hPre_le {h : ℕ} (hS : SignDeg F h) (σ : LitSubst n) (g : ℕ) {Q' : Pattern n}
    (hQ' : Q' ∈ F) {y : Fin n} (hy : y ∈ Q'.support) :
    (hPre F σ g Q').card ≤ h * (vfib σ y).card := by
  classical
  obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff Q' y).mp hy
  have hsub : hPre F σ g Q' ⊆ (vfib σ y).biUnion fun x =>
      (preim F σ Q').filter fun Q => x ∈ Q.support := by
    intro Q hQ
    obtain ⟨hQh, hs⟩ := mem_filter.mp hQ
    have hQm := (mem_filter.mp hQh).1
    obtain ⟨ib, hib, hlm⟩ := mem_image.mp (pull_subset_image σ Q.fixed (hs hb'))
    obtain ⟨hibQ, hren⟩ := mem_filter.mp hib
    obtain ⟨⟨z, f⟩, hp⟩ := renames_iff.mp hren
    have hv : vmap σ ib.1 = y := by
      have e : litMap σ ib = (z, ib.2 ^^ f) := by simp [litMap, hp]
      rw [e] at hlm
      rw [vmap_of_inr hp]
      exact (Prod.mk.inj hlm).1
    exact mem_biUnion.mpr ⟨ib.1, mem_vfib.mpr hv, mem_filter.mpr
      ⟨mem_filter.mpr ⟨hQm, hs⟩, (Pattern.mem_support_iff Q ib.1).mpr ⟨ib.2, hibQ⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ x ∈ vfib σ y, ((preim F σ Q').filter fun Q => x ∈ Q.support).card
      ≤ ∑ _x ∈ vfib σ y, h := sum_le_sum fun x _ =>
        (card_preim_reading_le h3 hS σ hQ' x).trans (by split_ifs <;> omega)
    _ = h * (vfib σ y).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Every image clause of a heavy mapped clause reads a heavy target.** -/
theorem exists_heavy_target {σ : LitSubst n} {g : ℕ} {Q' : Pattern n}
    (hQ' : Q' ∈ hImg F σ g) : ∃ y ∈ Q'.support, g < (vfib σ y).card := by
  classical
  obtain ⟨hQ'F, Q, hQ, hs⟩ := mem_filter.mp hQ'
  obtain ⟨hQm, x, hx, y, f, hσ, -, hg⟩ := mem_filter.mp hQ
  obtain ⟨b, hb⟩ := (Pattern.mem_support_iff Q x).mp hx
  have := sign_of_mem_mapCl h3 (mem_mapCl.mp hQm).1 hQ'F hs hb hσ
  exact ⟨y, (Pattern.mem_support_iff Q' y).mpr ⟨_, this⟩, hg⟩

/-- **Few image clauses**: `g |H| ≤ Δ |M|`. -/
theorem mul_card_hImg_le {Δ : ℕ}
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ) (σ : LitSubst n) (g : ℕ) :
    g * (hImg F σ g).card ≤ Δ * (nrMovedSet σ).card := by
  classical
  set HT := (univ : Finset (Fin n)).filter fun y => g < (vfib σ y).card with hHT
  have h1 : (hImg F σ g).card ≤ Δ * HT.card := by
    have hsub : hImg F σ g ⊆ HT.biUnion fun y => F.filter fun Q => y ∈ Q.support := by
      intro Q' hQ'
      obtain ⟨y, hy, hg⟩ := exists_heavy_target h3 hQ'
      exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hg⟩,
        mem_filter.mpr ⟨(mem_filter.mp hQ').1, hy⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ y ∈ HT, (F.filter fun Q => y ∈ Q.support).card ≤ ∑ _y ∈ HT, Δ :=
          sum_le_sum fun y _ => hdeg y
      _ = Δ * HT.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h2 : g * HT.card ≤ (nrMovedSet σ).card := by
    have hlow : (g + 1) * HT.card ≤ ∑ y ∈ HT, (vfib σ y).card := by
      calc (g + 1) * HT.card = ∑ _y ∈ HT, (g + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ HT, (vfib σ y).card := sum_le_sum fun y hy => (mem_filter.mp hy).2
    have hup := sum_card_vfib_le σ HT
    have e : (g + 1) * HT.card = g * HT.card + HT.card := by ring
    omega
  calc g * (hImg F σ g).card ≤ g * (Δ * HT.card) := Nat.mul_le_mul_left _ h1
    _ = Δ * (g * HT.card) := by ring
    _ ≤ Δ * (nrMovedSet σ).card := Nat.mul_le_mul_left _ h2

end Count

end Fold

end Cnf

end Redundancy
