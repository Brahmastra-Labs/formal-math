import Redundancy.Models.LayeredXor.Count

/-!
# Counting tools for automorphisms

Permutations with prescribed values, a factorial ratio bound, and samples with prescribed positions.
Used for Theorem 1.
-/

/-! ## Counting tools for automorphisms

* `card_agree_mul_descFactorial`: the permutations of `Fin m` that agree with a fixed one on a
  set `A` number at most `m! / (m (m-1) ⋯ (m-|A|+1))`. The proof is the swap injection of
  `Expanders.intoSet_swap_step`, with prescribed values in place of a common target set.
* `pow_le_three_pow_mul_descFactorial`: `m^k ≤ 3^k · m (m-1) ⋯ (m-k+1)` for `k ≤ m`. The ratio of
  consecutive terms is `(1 + 1/m)^j ≤ e < 3`.
* `card_fixing_le_factorial`: the permutations moving only variables of `S` number at most `|S|!`.
* `exists_disjoint_image`: an injection `ψ` without fixed points on a finite set `X` has a subset
  `R` with `R` and `ψ(R)` disjoint and `|X| ≤ 3 |R|` (take `R` of largest size; then
  `X ⊆ R ∪ ψ(R) ∪ ψ⁻¹(R)`).

Nothing here is specific to the systems beyond the slot structure of a sample. -/

namespace Redundancy

namespace RandomXor

open Finset

/-! ### Permutations with prescribed values -/

section PermAgree

variable {m : ℕ}

/-- The permutations that agree with `σ₀` on `A`. -/
def agreeSet (A : Finset (Fin m)) (σ₀ : Equiv.Perm (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  univ.filter fun σ => ∀ a ∈ A, σ a = σ₀ a

theorem mem_agreeSet {A : Finset (Fin m)} {σ₀ σ : Equiv.Perm (Fin m)} :
    σ ∈ agreeSet A σ₀ ↔ ∀ a ∈ A, σ a = σ₀ a := by
  simp [agreeSet]

/-- **The swap step.** -/
theorem agreeSet_swap_step (A : Finset (Fin m)) (σ₀ : Equiv.Perm (Fin m)) {x : Fin m}
    (hx : x ∉ A) : (agreeSet (insert x A) σ₀).card * (m - A.card) ≤ (agreeSet A σ₀).card := by
  classical
  set Z := (univ : Finset (Fin m)) \ A.image σ₀
  have hZ : m - A.card ≤ Z.card := by
    have h1 : Z.card = m - (A.image σ₀).card := by
      simp only [Z]; rw [card_univ_sdiff, Fintype.card_fin]
    have h2 : (A.image σ₀).card ≤ A.card := card_image_le
    omega
  have key : (agreeSet (insert x A) σ₀ ×ˢ Z).card ≤ (agreeSet A σ₀).card := by
    refine card_le_card_of_injOn (fun p => Equiv.swap (p.1 x) p.2 * p.1) ?_ ?_
    · rintro ⟨σ, z⟩ hp
      simp only [coe_product, Set.mem_prod, mem_coe, mem_agreeSet, mem_insert,
        forall_eq_or_imp, Z, mem_sdiff, mem_univ, true_and, mem_image, not_exists,
        not_and] at hp
      obtain ⟨⟨hσx, hA⟩, hz⟩ := hp
      simp only [mem_coe, mem_agreeSet]
      intro a ha
      rw [Equiv.Perm.mul_apply]
      have hne : σ a ≠ σ x := fun h => hx (σ.injective h ▸ ha)
      have hnz : σ a ≠ z := by
        rw [hA a ha]
        exact fun h => hz a ha h
      rw [Equiv.swap_apply_of_ne_of_ne hne hnz, hA a ha]
    · rintro ⟨σ, z⟩ hp ⟨σ', z'⟩ hp' h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_agreeSet, mem_insert,
        forall_eq_or_imp] at hp hp'
      simp only at h
      have hx' : σ x = σ' x := hp.1.1.trans hp'.1.1.symm
      have hz : z = z' := by
        have := congrArg (fun ρ : Equiv.Perm (Fin m) => ρ x) h
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hx'] using this
      subst hz
      rw [hx'] at h
      exact Prod.ext (mul_left_cancel h) rfl
  rw [card_product] at key
  exact (Nat.mul_le_mul_left _ hZ).trans key

/-- **Prescribed values.** `|{σ : σ = σ₀ on A}| · m (m-1) ⋯ (m-|A|+1) ≤ m!`. -/
theorem card_agree_mul_descFactorial (A : Finset (Fin m)) (σ₀ : Equiv.Perm (Fin m)) :
    (agreeSet A σ₀).card * m.descFactorial A.card ≤ m.factorial := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have : agreeSet (∅ : Finset (Fin m)) σ₀ = univ := by ext σ; simp [agreeSet]
    simp [this, Fintype.card_perm]
  | insert x A hx ih =>
    rw [card_insert_of_notMem hx, Nat.descFactorial_succ]
    calc (agreeSet (insert x A) σ₀).card * ((m - A.card) * m.descFactorial A.card)
        = ((agreeSet (insert x A) σ₀).card * (m - A.card)) * m.descFactorial A.card := by ring
      _ ≤ (agreeSet A σ₀).card * m.descFactorial A.card :=
          Nat.mul_le_mul_right _ (agreeSet_swap_step A σ₀ hx)
      _ ≤ m.factorial := ih

/-- `(m + 1)^j ≤ 3 m^j` for `j ≤ m`. -/
theorem succ_pow_le_three_mul_pow {m j : ℕ} (hj : j ≤ m) : (m + 1) ^ j ≤ 3 * m ^ j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.le_zero.mp hj]; norm_num
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((m : ℝ) + 1) / m ≤ Real.exp (1 / m) := by
    have := Real.add_one_le_exp (1 / (m : ℝ))
    rw [add_div, div_self hm'.ne']
    linarith
  have h2 : (((m : ℝ) + 1) / m) ^ j ≤ 3 := by
    calc (((m : ℝ) + 1) / m) ^ j ≤ Real.exp (1 / m) ^ j :=
          pow_le_pow_left₀ (by positivity) h1 j
      _ = Real.exp (j / m) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          rw [div_le_one hm']; exact_mod_cast hj)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : ((m : ℝ) + 1) ^ j ≤ 3 * (m : ℝ) ^ j := by
    rw [div_pow] at h2
    rwa [div_le_iff₀ (by positivity)] at h2
  exact_mod_cast h3

/-- **The factorial ratio.** `m^k ≤ 3^k · m (m-1) ⋯ (m-k+1)` for `k ≤ m`. -/
theorem pow_le_three_pow_mul_descFactorial : ∀ {m k : ℕ}, k ≤ m →
    m ^ k ≤ 3 ^ k * m.descFactorial k
  | _, 0, _ => by simp
  | 0, _ + 1, h => absurd h (by omega)
  | m + 1, j + 1, h => by
    have ih := pow_le_three_pow_mul_descFactorial (m := m) (k := j) (by omega)
    rw [Nat.succ_descFactorial_succ, pow_succ, pow_succ]
    have h1 := succ_pow_le_three_mul_pow (m := m) (j := j) (by omega)
    calc (m + 1) ^ j * (m + 1) ≤ (3 * m ^ j) * (m + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ (3 * (3 ^ j * m.descFactorial j)) * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ j * 3 * ((m + 1) * m.descFactorial j) := by ring

/-- **Prescribed values, power form.** `|{σ : σ = σ₀ on A}| · m^{|A|} ≤ 3^{|A|} · m!`. -/
theorem card_agree_mul_pow_le (A : Finset (Fin m)) (σ₀ : Equiv.Perm (Fin m)) :
    (agreeSet A σ₀).card * m ^ A.card ≤ 3 ^ A.card * m.factorial := by
  have hA : A.card ≤ m := by simpa using A.card_le_univ
  calc (agreeSet A σ₀).card * m ^ A.card
      ≤ (agreeSet A σ₀).card * (3 ^ A.card * m.descFactorial A.card) :=
        Nat.mul_le_mul_left _ (pow_le_three_pow_mul_descFactorial hA)
    _ = 3 ^ A.card * ((agreeSet A σ₀).card * m.descFactorial A.card) := by ring
    _ ≤ 3 ^ A.card * m.factorial := Nat.mul_le_mul_left _ (card_agree_mul_descFactorial A σ₀)

/-- **Few permutations move only `S`.** -/
theorem card_fixing_le_factorial (S : Finset (Fin m)) :
    (univ.filter fun π : Equiv.Perm (Fin m) => ∀ x, x ∉ S → π x = x).card ≤ S.card.factorial := by
  classical
  have heq : (univ.filter fun π : Equiv.Perm (Fin m) => ∀ x, x ∉ S → π x = x) =
      agreeSet Sᶜ 1 := by
    ext π; simp [agreeSet]
  rw [heq]
  have h := card_agree_mul_descFactorial Sᶜ (1 : Equiv.Perm (Fin m))
  have hc : Sᶜ.card = m - S.card := by rw [card_compl, Fintype.card_fin]
  have hS : S.card ≤ m := by simpa using S.card_le_univ
  rw [hc] at h
  have hf := Nat.factorial_mul_descFactorial (n := m) (k := m - S.card) (by omega)
  rw [show m - (m - S.card) = S.card by omega] at hf
  have hpos : 0 < m.descFactorial (m - S.card) := Nat.descFactorial_pos.mpr (by omega)
  rw [← hf] at h
  exact Nat.le_of_mul_le_mul_right h hpos

end PermAgree

/-! ### Samples with prescribed positions -/

variable {N : ℕ}

/-- The samples that agree with `ω₀` on the variables of the positions of `Z`. -/
def agreePos (Z : Finset (Pos N)) (ω₀ : Sample N) : Finset (Sample N) :=
  univ.filter fun ω => ∀ k ∈ Z, ∀ c, sw ω k c = sw ω₀ k c

/-- **Prescribing `z` positions costs `(3/n)^{3z}`**, in whole numbers. -/
theorem card_agreePos_mul_le (Z : Finset (Pos N)) (ω₀ : Sample N) :
    (agreePos Z ω₀).card * (N * 3) ^ (3 * Z.card) ≤
      3 ^ (3 * Z.card) * (N * 3).factorial ^ 6 := by
  classical
  have hsub : agreePos Z ω₀ ⊆ Fintype.piFinset fun ℓ => agreeSet (layerSlots Z ℓ) (ω₀ ℓ) := by
    intro ω hω
    have h := (mem_filter.mp hω).2
    refine Fintype.mem_piFinset.mpr fun ℓ => mem_agreeSet.mpr fun a ha => ?_
    obtain ⟨⟨k, c⟩, hkc, rfl⟩ := mem_image.mp ha
    obtain ⟨hk, -⟩ := mem_product.mp hkc
    obtain ⟨hkZ, rfl⟩ := mem_filter.mp hk
    exact h k hkZ c
  have h1 := card_le_card hsub
  rw [Fintype.card_piFinset] at h1
  have hsum : ∑ ℓ, (layerSlots Z ℓ).card = 3 * Z.card := sum_card_layerSlots Z
  have h2 : (∏ ℓ, (agreeSet (layerSlots Z ℓ) (ω₀ ℓ)).card) * (N * 3) ^ (3 * Z.card) ≤
      3 ^ (3 * Z.card) * (N * 3).factorial ^ 6 := by
    rw [← hsum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
      ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun ℓ _ => card_agree_mul_pow_le _ _
  exact (Nat.mul_le_mul_right _ h1).trans h2

/-! ### A disjoint set for an injection without fixed points -/

/-- **A third of an injection without fixed points is disjoint from its image.** -/
theorem exists_disjoint_image {α : Type*} [DecidableEq α] (X : Finset α) (ψ : α → α)
    (hinj : Set.InjOn ψ X) (hfix : ∀ x ∈ X, ψ x ≠ x) :
    ∃ R ⊆ X, Disjoint R (R.image ψ) ∧ X.card ≤ 3 * R.card := by
  classical
  obtain ⟨R, hR, hmax⟩ := exists_max_image (X.powerset.filter fun R => Disjoint R (R.image ψ))
    card ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hRX, hRd⟩ := mem_filter.mp hR
  rw [mem_powerset] at hRX
  refine ⟨R, hRX, hRd, ?_⟩
  have hcov : X ⊆ R ∪ R.image ψ ∪ X.filter fun x => ψ x ∈ R := by
    intro x hx
    by_contra hno
    simp only [mem_union, mem_filter, not_or, not_and] at hno
    obtain ⟨⟨hxR, hxI⟩, hxF⟩ := hno
    have hval : Disjoint (insert x R) ((insert x R).image ψ) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz'
      rcases mem_insert.mp hy with rfl | hyR
      · rcases mem_insert.mp hz with h | h
        · exact hfix y hx h
        · exact hxF hx h
      · rcases mem_insert.mp hz with h | h
        · exact hxI (mem_image.mpr ⟨y, hyR, h⟩)
        · exact disjoint_left.mp hRd h (mem_image.mpr ⟨y, hyR, rfl⟩)
    have := hmax (insert x R) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hRX), hval⟩)
    rw [card_insert_of_notMem hxR] at this
    omega
  have h1 := card_le_card hcov
  have h2 := card_union_le (R ∪ R.image ψ) (X.filter fun x => ψ x ∈ R)
  have h3 := card_union_le R (R.image ψ)
  have h4 : (R.image ψ).card ≤ R.card := card_image_le
  have h5 : (X.filter fun x => ψ x ∈ R).card ≤ R.card :=
    card_le_card_of_injOn ψ (fun x hx => (mem_filter.mp hx).2)
      (fun x hx y hy h => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)
  omega

end RandomXor

end Redundancy
