import Redundancy.Systems.DeletionChecked
import Redundancy.Systems.ExtendedResolution

/-!
# Extended resolution simulates DSR⁻

Extended resolution polynomially simulates DSR⁻ by carrying the current family on a fresh copy of
the cube after each SR line. Background for Theorem 7.
-/

namespace Redundancy

namespace SeparatingMaps

open DeletionLemmas

variable {n N : ℕ}

/-- A deletion run of `k` steps adds at most `k` blankets. -/
theorem DelChecked.card_le {S : Pattern n → LitSubst n → Prop} {F G : Finset (Pattern n)}
    {k : ℕ} (h : DelChecked S F G k) : G.card ≤ F.card + k := by
  induction h with
  | start => omega
  | @sieve G k A _ _ ih => have := Finset.card_insert_le A G; omega
  | @subst G k A _ _ _ _ ih => have := Finset.card_insert_le A G; omega
  | del P _ ih => have := Finset.card_erase_le (s := ‹Finset (Pattern n)›) (a := P); omega

/-- **The simulation of a deletion run, step by step.** As
`RedundancyChecked.exists_erReach`, for `DelChecked` with any witness class: after `k ≤ m`
steps the current family `G` is present on a copy of the `n`-cube (the block at `b`). -/
theorem DelChecked.exists_erReach {S : Pattern n → LitSubst n → Prop} {F : Finset (Pattern n)}
    {m : ℕ} (hN : n + 4 * n * m ≤ N) (hnN : n ≤ N) :
    ∀ {G : Finset (Pattern n)} {k : ℕ}, DelChecked S F G k → k ≤ m →
      ∃ (b : ℕ) (hb : b + n ≤ N), b ≤ 4 * n * k ∧ ∃ e H,
        ERReach (F.image (Pattern.lift (cubeEmb hnN))) e
          (k * (905 * n + (F.card + m + 1) * (2 * N + 3))) H ∧
        FamBounded (b + n) H ∧ G.image (Pattern.lift (blockEmb b hb)) ⊆ H := by
  intro G k hc
  induction hc with
  | start =>
    intro _
    refine ⟨0, by omega, by simp, 0, _, by simpa using ERReach.refl _, ?_, ?_⟩
    · intro P hP i hi
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, -, rfl⟩ := Pattern.exists_of_mem_support_lift hi
      simp [cubeEmb]
    · rw [blockEmb_zero hnN]
  | @sieve G k A _ hstep ih =>
    intro hlen
    obtain ⟨b, hb, hbL, e, H, hr, hB, himg⟩ := ih (by omega)
    refine ⟨b, hb, ?_, e, insert (A.lift (blockEmb b hb)) H, ?_, ?_, ?_⟩
    · nlinarith
    · refine (hr.trans (ERReach.sieve ((hstep.lift _).mono himg))).mono ?_
      have hpos : 1 ≤ (F.card + m + 1) * (2 * N + 3) := Nat.mul_pos (by omega) (by omega)
      rw [Nat.add_one_mul k]
      generalize (F.card + m + 1) * (2 * N + 3) = K at hpos ⊢
      generalize k * (905 * n + K) = Z
      omega
    · intro P hP i hi
      rcases Finset.mem_insert.mp hP with rfl | hP
      · obtain ⟨j, -, rfl⟩ := Pattern.exists_of_mem_support_lift hi
        simp
      · exact hB P hP i hi
    · rw [Finset.image_insert]
      exact Finset.insert_subset_insert _ himg
  | @subst G k A σ _ hprev hcheck ih =>
    intro hlen
    obtain ⟨b, hb, hbL, e, H, hr, hB, himg⟩ := ih (by omega)
    have hroom : b + 5 * n ≤ N := by
      have : 4 * n * k + 4 * n ≤ 4 * n * m := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hlen
      omega
    obtain ⟨b', hb', hbb, e', H', hr', hB', himg'⟩ := srStep_simulate hcheck hroom hB himg
    refine ⟨b', hb', ?_, e + e', H', (hr.trans hr').mono ?_, hB', himg'⟩
    · rw [Nat.mul_succ]
      omega
    · have hG : G.card + 1 ≤ F.card + m + 1 := by
        have := DelChecked.card_le hprev
        omega
      have := Nat.mul_le_mul_right (2 * N + 3) hG
      rw [Nat.add_one_mul k]
      generalize (G.card + 1) * (2 * N + 3) = K₁ at this ⊢
      generalize (F.card + m + 1) * (2 * N + 3) = K at this ⊢
      generalize k * (905 * n + K) = Z
      omega
  | @del G k P _ ih =>
    intro hlen
    obtain ⟨b, hb, hbL, e, H, hr, hB, himg⟩ := ih (by omega)
    refine ⟨b, hb, by nlinarith, e, H, hr.mono (Nat.mul_le_mul_right _ (by omega)), hB,
      (Finset.image_subset_image (Finset.erase_subset P G)).trans himg⟩

/-- **Extended resolution polynomially simulates every deletion system without new variables**
(DSR⁻, and so DPR⁻, DSPR⁻, DRAT⁻, DBC⁻). A `DelChecked` refutation of `F` with `k` steps
becomes an ER refutation of `F` placed on the first `n` variables of a cube of `n + 4 n k`
variables, with at most `1000 (n + |F| + k + 1)^4` lines. -/
theorem DelChecked.exists_erRefutes {S : Pattern n → LitSubst n → Prop}
    {F G : Finset (Pattern n)} {k : ℕ} (hc : DelChecked S F G k) (href : Pattern.empty n ∈ G) :
    ∃ L' : List (FaceERStep (n + 4 * n * k)),
      FaceERRefutes (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n (4 * n * k))))) L' ∧
        faceERSize L' ≤ 1000 * (n + F.card + k + 1) ^ 4 := by
  obtain ⟨b, hb, -, e, H, hreach, -, himg⟩ :=
    DelChecked.exists_erReach (m := k) le_rfl (Nat.le_add_right n _) hc le_rfl
  have hmem : Pattern.empty (n + 4 * n * k) ∈ H := by
    have := himg (Finset.mem_image_of_mem (Pattern.lift (blockEmb b hb)) href)
    rwa [Pattern.lift_empty] at this
  obtain ⟨L', hL', -, hs⟩ := hreach.exists_refutation hmem
  exact ⟨L', hL', hs.trans (erSimulatesSR_bound n F.card k)⟩

end SeparatingMaps

end Redundancy
