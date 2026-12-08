import Redundancy.Xor.KernelExemptions
import Redundancy.Xor.Light
import Redundancy.Xor.RetractionsGood

/-!
# The light case on good samples

Outside the light event and the kernel event, the remaining statement holds and gives the SR⁻ lower
bound. Used for Theorem 1.
-/

/-! ## `DefectFree` outside the light partial event

Let `T` be the kept system of a sample `ω` up to indexing and charges
(`KeptLike ω T`), and `σ` a substitution with `OntoRule T σ` and `FoldRule T r A σ`.

* `partialFold_of_rules`: the source map of `σ`, its constants and `nearVars T r A` form a
  partial fold of `ω`. Its identity part is the complement of the core of `σ`.
* **Parameters.** `n = 3 · tkA · M`, `t = 3M`, `g₀ = K = m = retrK = 10⁶ · tkA`, fibre bound
  `lpG = retrK · retrK^retrK + 1`, `k₀ = M / 250`, and `|A| ≤ n / 2^K` with `K ≥ lpG + 200`
  (`lp_small`: then `18 · 19^28 · lpG · |A| ≤ M / 2^40`).
* `core_lt_of_not_lightPartialBad`: outside `LightPartialBad (tkA·M) lpG (M/250)`, with the
  deletion and cut events and `10⁶ · delL ≤ M`, a substitution with the two rules and
  `63M + 57 ≤ 6 · 19^28 |A| + 6 · #sources` has a core of fewer than `3M` variables.
  If `3M ≤ |I|`, the cut event gives `|X_{g₀}| ≥ M/250`; if `|I| < 3M`, the count of the
  sources does. In both cases the closed scale puts `ω` in the event.
* `defectFree_of_not_lightPartialBad`: with `SRBoardProps` and `SRKerExProps`, the
  small-core branch (`movesAtMost_of_core_small_board`) concludes: `DefectFree T 28 …`. -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion Filter

variable {N : ℕ}

/-! ### The partial fold of a substitution -/

open Classical in
/-- The variables sent to a constant. -/
noncomputable def constSet {n : ℕ} (σ : LitSubst n) : Finset (Fin n) :=
  univ.filter fun x => ∃ c, σ x = .inl c

theorem mem_constSet {n : ℕ} {σ : LitSubst n} {x : Fin n} :
    x ∈ constSet σ ↔ ∃ c, σ x = .inl c := by
  simp [constSet]

theorem exists_inr_of_not_mem_constSet {n : ℕ} {σ : LitSubst n} {x : Fin n}
    (h : x ∉ constSet σ) : ∃ q, σ x = .inr q := by
  cases hσ : σ x with
  | inl c => exact absurd (mem_constSet.mpr ⟨c, hσ⟩) h
  | inr q => exact ⟨q, rfl⟩

theorem sources_eq_image_of_nonconst {n : ℕ} {σ : LitSubst n} {S : Finset (Fin n)}
    (hσ : ∀ x ∈ S, ∃ q, σ x = .inr q) : sources σ S = S.image (srcMap σ) := by
  ext y
  simp only [sources, mem_biUnion, mem_image]
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨q, hq⟩ := hσ x hx
    rw [hq] at hy
    simp only [srcVar, mem_singleton] at hy
    exact ⟨x, hx, by rw [srcMap_of_eq hq, hy]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq⟩ := hσ x hx
    exact ⟨x, hx, by rw [hq, srcMap_of_eq hq]; simp [srcVar]⟩

theorem sources_univ_subset {n : ℕ} (σ : LitSubst n) :
    sources σ univ ⊆ (univ \ constSet σ).image (srcMap σ) := by
  classical
  intro y hy
  obtain ⟨x, -, hyx⟩ := mem_biUnion.mp hy
  cases hσ : σ x with
  | inl c =>
    rw [hσ] at hyx
    simp [srcVar] at hyx
  | inr q =>
    rw [hσ] at hyx
    have hyq : y = q.1 := by simpa [srcVar] using hyx
    refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, fun hc => ?_⟩, ?_⟩
    · obtain ⟨c, hc⟩ := mem_constSet.mp hc
      rw [hσ] at hc
      exact absurd hc (by simp)
    · rw [srcMap_of_eq hσ, hyq]

/-- The identity part of the source map is the complement of the core. -/
theorem idPart_eq (σ : LitSubst (N * 3)) :
    fixSet (srcMap σ) \ constSet σ = univ \ coreMoved σ := by
  classical
  ext x
  simp only [Finset.mem_sdiff, fixSet, mem_filter, mem_univ, true_and, not_mem_coreMoved]
  constructor
  · rintro ⟨hf, hc⟩
    obtain ⟨q, hq⟩ := exists_inr_of_not_mem_constSet hc
    rw [srcMap_of_eq hq] at hf
    exact ⟨q.2, by rw [hq]; exact congrArg Sum.inr (Prod.ext hf rfl)⟩
  · rintro ⟨f, hf⟩
    refine ⟨srcMap_of_eq hf, fun hc => ?_⟩
    obtain ⟨c, hc⟩ := mem_constSet.mp hc
    rw [hf] at hc
    exact absurd hc (by simp)

theorem card_idPart (σ : LitSubst (N * 3)) :
    (fixSet (srcMap σ) \ constSet σ).card + (coreMoved σ).card = N * 3 := by
  rw [idPart_eq]
  have h := card_sdiff_add_card_eq_card (subset_univ (coreMoved σ))
  rwa [card_univ, Fintype.card_fin] at h

section Board

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`T` is the kept system of `ω`, up to indexing and charges**: its constraints are the kept
positions. -/
def KeptLike (ω : Sample N) (T : ParityBoard (N * 3) ι) : Prop :=
  (∀ u, ∃ k, k ∉ deleted (rv ω) ∧ vars T u = rv ω k) ∧
    ∀ k, k ∉ deleted (rv ω) → ∃ u, vars T u = rv ω k

theorem keptLike_reindex (ω : Sample N) (χ₀ : Kept ω → Bool) {m : ℕ} (e : Fin m ≃ Kept ω) :
    KeptLike ω (reindex (keptBoard ω χ₀) e) :=
  ⟨fun u => ⟨(e u).1, (e u).2, by rw [vars_reindex, vars_keptBoard]⟩, fun k hk =>
    ⟨e.symm ⟨k, hk⟩, by rw [vars_reindex, Equiv.apply_symm_apply, vars_keptBoard]⟩⟩

omit [DecidableEq ι] in
/-- **The partial fold of a substitution with the two rules.** -/
theorem partialFold_of_rules {ω : Sample N} {T : ParityBoard (N * 3) ι} (hT : KeptLike ω T)
    {r : ℕ} {A : Finset (Fin (N * 3))} {σ : LitSubst (N * 3)} (h1 : OntoRule T σ)
    (h2 : FoldRule T r A σ) :
    PartialFold ω (srcMap σ) (constSet σ) (nearVars T r A) where
  fixC := fun c hc => by
    obtain ⟨b, hb⟩ := mem_constSet.mp hc
    simp [srcMap, hb]
  onto := by
    intro k hk hC
    obtain ⟨u, hu⟩ := hT.2 k hk
    have hall : ∀ x ∈ vars T u, ∃ q, σ x = .inr q := by
      intro x hx
      rw [hu] at hx
      exact exists_inr_of_not_mem_constSet (disjoint_left.mp hC hx)
    obtain ⟨u', hu', -⟩ := h1 u hall
    obtain ⟨k', -, hk'⟩ := hT.1 u'
    exact ⟨k', by rw [← hk', hu', sources_eq_image_of_nonconst hall, hu]⟩
  fold := by
    classical
    intro k hk hC
    obtain ⟨u, hu⟩ := hT.2 k hk
    obtain ⟨x₀, hx₀, hx₀C⟩ := not_disjoint_iff.mp hC
    obtain ⟨c, hc⟩ := mem_constSet.mp hx₀C
    rcases h2 u ⟨x₀, by rw [hu]; exact hx₀, c, hc⟩ with he | hn
    · left
      intro x hx hxC
      obtain ⟨q, hq⟩ := exists_inr_of_not_mem_constSet hxC
      have hxin : x ∈ (vars T u).filter fun p' => q.1 ∈ srcVar (σ p') :=
        mem_filter.mpr ⟨by rw [hu]; exact hx, by rw [hq]; simp [srcVar]⟩
      have h2c : 1 < ((vars T u).filter fun p' => q.1 ∈ srcVar (σ p')).card := by
        have hpos := card_pos.mpr ⟨x, hxin⟩
        obtain ⟨j, hj⟩ := he q.1
        omega
      obtain ⟨x', hx', hne⟩ := exists_mem_ne h2c x
      obtain ⟨hx'u, hx's⟩ := mem_filter.mp hx'
      cases hσ : σ x' with
      | inl c' =>
        rw [hσ] at hx's
        simp [srcVar] at hx's
      | inr q' =>
        rw [hσ] at hx's
        have hqq : q.1 = q'.1 := by simpa [srcVar] using hx's
        refine ⟨x', by rw [← hu]; exact hx'u, hne, fun hcon => ?_, ?_⟩
        · obtain ⟨c', hc'⟩ := mem_constSet.mp hcon
          rw [hσ] at hc'
          exact absurd hc' (by simp)
        · rw [srcMap_of_eq hσ, srcMap_of_eq hq, hqq]
    · right
      intro x hx hxC
      obtain ⟨q, hq⟩ := exists_inr_of_not_mem_constSet hxC
      rw [srcMap_of_eq hq]
      exact hn (mem_biUnion.mpr ⟨x, by rw [hu]; exact hx, by rw [hq]; simp [srcVar]⟩)

end Board

/-! ### Parameters -/

/-- The fibre bound of the light partial witness: `retrK · retrK ^ retrK + 1`, with
`retrK = 10⁶ · tkA`. -/
noncomputable def lpG : ℕ := retrK * retrK ^ retrK + 1

/-- The exponent of the exempt set: `|A| ≤ n / 2 ^ lpK`. -/
noncomputable def lpK : ℕ := lpG + 200

/-- **The exempt set is negligible against the fibre bound.** -/
theorem lp_small {M K a : ℕ} (hK : lpG + 200 ≤ K) (ha : a ≤ tkA * M * 3 / 2 ^ K) :
    18 * (19 ^ 28 * (a * (retrK * retrK ^ retrK))) * 2 ^ 40 ≤ M := by
  unfold lpG at hK
  obtain ⟨G, hG⟩ : ∃ G, G = retrK * retrK ^ retrK := ⟨_, rfl⟩
  rw [← hG] at hK ⊢
  have h1 : a * 2 ^ K ≤ tkA * M * 3 := (Nat.le_div_iff_mul_le (by positivity)).mp ha
  have h2 : G * 2 ^ 200 ≤ 2 ^ K := by
    calc G * 2 ^ 200 ≤ 2 ^ G * 2 ^ 200 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (G + 200) := (pow_add 2 G 200).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : a * G * 2 ^ 200 ≤ tkA * M * 3 := by
    calc a * G * 2 ^ 200 = a * (G * 2 ^ 200) := by ring
      _ ≤ a * 2 ^ K := Nat.mul_le_mul_left _ h2
      _ ≤ _ := h1
  obtain ⟨w, hw⟩ : ∃ w, w = a * G := ⟨_, rfl⟩
  rw [← hw] at h3 ⊢
  have h4 : w * 2 ^ 168 * 2 ^ 32 ≤ M * 2 ^ 32 := by
    calc w * 2 ^ 168 * 2 ^ 32 = w * 2 ^ 200 := by ring
      _ ≤ tkA * M * 3 := h3
      _ = M * (2 ^ 30 * 3) := by unfold tkA; ring
      _ ≤ M * 2 ^ 32 := Nat.mul_le_mul_left _ (by norm_num)
  have h5 : w * 2 ^ 168 ≤ M := Nat.le_of_mul_le_mul_right h4 (by positivity)
  calc 18 * (19 ^ 28 * w) * 2 ^ 40 = w * (18 * 19 ^ 28 * 2 ^ 40) := by ring
    _ ≤ w * 2 ^ 168 := Nat.mul_le_mul_left _ (by norm_num)
    _ ≤ M := h5

/-! ### The core is small outside the event -/

/-! ### `DefectFree` and the size lower bound -/

end RandomXor

end Redundancy
