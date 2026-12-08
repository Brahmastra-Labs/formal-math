import Redundancy.Cnf.SpreadRestrictions
import Redundancy.Xor.PRMiddleWidthFamily

/-!
# Restrictions for sparse 3-CNF formulas of bounded degree

The deterministic properties of sparse 3-CNF formulas (`CNF3SparseD`: width, degree, expansion and
local sparsity) and the bound on literals that lose all their clauses under a restriction. Used for
Theorem 2.
-/

/-! ## Degree-`Δ` spread restrictions without restricted pure literals -/

namespace Redundancy

namespace Cnf

namespace Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Harris–Kleitman sum at degree `Δ` -/

/-! ### Sparse random choices avoiding a family of increasing events -/

section Extra

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The proportion of a property of random choice sets. -/
theorem one_sub_prop_eq {t : ℕ} (Q : Finset (Fin n × Fin t) → Prop) [DecidablePred Q] :
    (((univ : Finset (Finset (Fin n × Fin t))).filter fun c => ¬ Q c).card : ℝ) /
        2 ^ (n * t) =
      1 - (((univ : Finset (Finset (Fin n × Fin t))).filter Q).card : ℝ) / 2 ^ (n * t) := by
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (Finset (Fin n × Fin t)))) Q
  rw [card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hsplit
  have h2 : (0 : ℝ) < 2 ^ (n * t) := by positivity
  have : ((((univ : Finset (Finset (Fin n × Fin t))).filter Q).card : ℕ) : ℝ) +
      ((((univ : Finset (Finset (Fin n × Fin t))).filter fun c => ¬ Q c).card : ℕ) : ℝ) =
        ((2 ^ (n * t) : ℕ) : ℝ) := by exact_mod_cast hsplit
  push_cast at this
  field_simp
  linarith

end Extra

/-! ### Spread and the cut, from any lower bound on the random choice sets -/

/-- **The cut at `K`, for any family of random choice sets of proportion at least `exp(-y)`.** -/
theorem half_of_lower {a K : ℕ} (Sp : Finset (Finset (Fin n × Fin a))) {y : ℝ}
    (hSpge : Real.exp (-y) ≤ (Sp.card : ℝ) / 2 ^ (n * a))
    (hK : (n : ℝ) * (1 / 2 : ℝ) ^ a + y ≤ (K : ℝ) / 2) :
    (Sp ×ˢ (univ : Finset (Fin n → Bool))).card ≤
      2 * ((Sp ×ˢ (univ : Finset (Fin n → Bool))).filter fun ω => (sel ω.1).card ≤ K).card ∧
    0 < (Sp ×ˢ (univ : Finset (Fin n → Bool))).card := by
  classical
  set Ω := Sp ×ˢ (univ : Finset (Fin n → Bool)) with hΩ
  set Ω' := Ω.filter fun ω => (sel ω.1).card ≤ K with hΩ'
  have h2N : (0 : ℝ) < 2 ^ (n * a) := by positivity
  have hΩc : Ω.card = Sp.card * 2 ^ n := by
    rw [hΩ, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  set Bad := univ.filter fun c : Finset (Fin n × Fin a) => K < (sel c).card with hBad
  have hBadc := card_sel_gt_mul_le (n := n) (t := a) K
  rw [← hBad] at hBadc
  have h2Bad : 2 * (Bad.card : ℝ) ≤ Sp.card := by
    have hSp' : Real.exp (-y) * 2 ^ (n * a) ≤ Sp.card := (le_div_iff₀ h2N).mp hSpge
    have hB : (Bad.card : ℝ) * 2 ^ (K + 1) ≤ ((2 : ℝ) ^ a + 1) ^ n := by exact_mod_cast hBadc
    have h1 : ((2 : ℝ) ^ a + 1) ^ n ≤ 2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) := by
      have e1 : (2 : ℝ) ^ a + 1 = 2 ^ a * (1 + (1 / 2 : ℝ) ^ a) := by
        rw [mul_add, mul_one, ← mul_pow]; norm_num
      rw [e1, mul_pow, ← pow_mul, mul_comm a n]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + (1 / 2 : ℝ) ^ a) ^ n ≤ Real.exp ((1 / 2 : ℝ) ^ a) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ a)]) n
        _ = Real.exp (n * (1 / 2 : ℝ) ^ a) := by rw [← Real.exp_nat_mul]
    have h2 : Real.exp (n * (1 / 2 : ℝ) ^ a + y) ≤ 2 ^ K := by
      calc Real.exp (n * (1 / 2 : ℝ) ^ a + y) ≤ Real.exp (1 / 2 * K) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1 / 2) ^ K := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ 2 ^ K := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two K
    have hexp : Real.exp (n * (1 / 2 : ℝ) ^ a) * Real.exp y ≤ 2 ^ K := by
      rw [← Real.exp_add]; exact h2
    have hBad' : (Bad.card : ℝ) * 2 ^ (K + 1) ≤
        2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) := hB.trans h1
    have hey0 : 0 < Real.exp y := Real.exp_pos y
    have hk2 : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    rw [hk2] at hBad'
    have : 2 * (Bad.card : ℝ) * 2 ^ K * Real.exp y ≤
        2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) * Real.exp y := by
      have := mul_le_mul_of_nonneg_right hBad' hey0.le
      linarith
    have h3 : 2 ^ (n * a) * Real.exp (n * (1 / 2 : ℝ) ^ a) * Real.exp y ≤ 2 ^ (n * a) * 2 ^ K := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have h4 : 2 * (Bad.card : ℝ) * Real.exp y ≤ 2 ^ (n * a) := by
      have h2K : (0 : ℝ) < 2 ^ K := by positivity
      nlinarith
    have h5 : 2 * (Bad.card : ℝ) ≤ Real.exp (-y) * 2 ^ (n * a) := by
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-y)).le
      have hey : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    exact h5.trans hSp'
  have hΩbad : Ω.filter (fun ω => ¬ (sel ω.1).card ≤ K) ⊆ (Sp.filter fun c => K < (sel c).card) ×ˢ
      (univ : Finset (Fin n → Bool)) := by
    intro ω hω
    obtain ⟨h1, h2⟩ := mem_filter.mp hω
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp h1).1, by omega⟩, mem_univ _⟩
  have hSpB : (Sp.filter fun c => K < (sel c).card).card ≤ Bad.card :=
    card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
  have hhalf : Ω.card ≤ 2 * Ω'.card := by
    have hsplit := card_filter_add_card_filter_not (s := Ω) (p := fun ω => (sel ω.1).card ≤ K)
    have hb1 := card_le_card hΩbad
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hb1
    have hb2 : (Ω.filter (fun ω => ¬ (sel ω.1).card ≤ K)).card ≤ Bad.card * 2 ^ n :=
      hb1.trans (Nat.mul_le_mul_right _ hSpB)
    have h2B : 2 * Bad.card ≤ Sp.card := by exact_mod_cast h2Bad
    have : 2 * (Bad.card * 2 ^ n) ≤ Ω.card := by
      rw [hΩc, ← mul_assoc]; exact Nat.mul_le_mul_right _ h2B
    rw [← hΩ'] at hsplit
    omega
  have hSppos : (0 : ℝ) < Sp.card := by
    have := (Real.exp_pos _).trans_le hSpge
    rwa [div_pos_iff_of_pos_right h2N] at this
  have hΩpos : 0 < Ω.card := by
    rw [hΩc]
    have : 0 < Sp.card := by exact_mod_cast hSppos
    positivity
  exact ⟨hhalf, hΩpos⟩

/-! ### Sparse 3-CNFs of degree `Δ` and restricted pure literals -/

/-- **A sparse 3-CNF of degree `Δ`**: `CNF3Sparse` with `Δ` in place of `6`. -/
structure CNF3SparseD (F : Finset (Pattern n)) (Δ R : ℕ) : Prop where
  supp3 : ∀ Q ∈ F, Q.support.card = 3
  deg : ∀ p : Fin n, (F.filter fun Q => p ∈ Q.support).card ≤ Δ
  exp : ∀ E ⊆ F, E.Nonempty → E.card ≤ R → 5 * E.card ≤ 3 * (E.biUnion Pattern.support).card
  ls : ∀ E ⊆ F, E.Nonempty → E.card ≤ 4 → 2 * E.card + 1 ≤ (E.biUnion Pattern.support).card

theorem CNF3SparseD.mono {F G : Finset (Pattern n)} {Δ R R' : ℕ} (h : CNF3SparseD F Δ R)
    (hGF : G ⊆ F) (hR : R' ≤ R) : CNF3SparseD G Δ R' where
  supp3 Q hQ := h.supp3 Q (hGF hQ)
  deg p := (card_le_card (filter_subset_filter _ hGF)).trans (h.deg p)
  exp E hE hne hc := h.exp E (hE.trans hGF) hne (hc.trans hR)
  ls E hE hne hc := h.ls E (hE.trans hGF) hne hc

theorem CNF3SparseD.width_le {F : Finset (Pattern n)} {Δ R : ℕ} (h : CNF3SparseD F Δ R) :
    ∀ Q ∈ F, Q.width ≤ 3 := fun Q hQ => by rw [width_eq_card_support, h.supp3 Q hQ]

theorem CNF3SparseD.board_deg {F : Finset (Pattern n)} {Δ R : ℕ} (h : CNF3SparseD F Δ R)
    (p : Fin n) : (univ.filter fun u => p ∈ vars (cnfBoard F h.supp3) u).card ≤ Δ := by
  have e : (univ.filter fun u => p ∈ vars (cnfBoard F h.supp3) u).map (clEmb F) ⊆
      F.filter fun Q => p ∈ Q.support := by
    intro Q hQ
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hQ
    have hu' := (mem_filter.mp hu).2
    rw [vars_cnfBoard] at hu'
    exact mem_filter.mpr ⟨u.2, hu'⟩
  have := card_le_card e
  rw [card_map] at this
  exact this.trans (h.deg p)

theorem CNF3SparseD.board_exp {F : Finset (Pattern n)} {Δ R : ℕ} (h : CNF3SparseD F Δ R)
    (E : Finset {Q // Q ∈ F}) (hne : E.Nonempty) (hc : E.card ≤ R) :
    5 * E.card ≤ 3 * (E.biUnion (vars (cnfBoard F h.supp3))).card := by
  rw [biUnion_vars_cnfBoard, ← card_map (clEmb F) (s := E)]
  exact h.exp _ (map_subset F E) (hne.map) (by rwa [card_map])

theorem CNF3SparseD.board_ls {F : Finset (Pattern n)} {Δ R : ℕ} (h : CNF3SparseD F Δ R) :
    LocallySparse (cnfBoard F h.supp3) 4 := by
  intro E hne hc
  rw [biUnion_vars_cnfBoard, ← card_map (clEmb F) (s := E)]
  exact h.ls _ (map_subset F E) (hne.map) (by rwa [card_map])

/-- **The bad event of a literal**: every clause of `F` forbidding `x = b` has a selected
variable other than `x`. -/
def litBad (F : Finset (Pattern n)) {t : ℕ} (xb : Fin n × Bool) (c : Finset (Fin n × Fin t)) :
    Prop :=
  ∀ Q ∈ F, xb ∈ Q.fixed → ∃ y ∈ Q.support, y ≠ xb.1 ∧ y ∈ sel c

instance (F : Finset (Pattern n)) {t : ℕ} (xb : Fin n × Bool) :
    DecidablePred (litBad F (t := t) xb) := by
  intro c; unfold litBad; infer_instance

theorem litBad_mono (F : Finset (Pattern n)) {t : ℕ} (xb : Fin n × Bool) :
    ∀ a b : Finset (Fin n × Fin t), a ⊆ b → litBad F xb a → litBad F xb b := by
  intro a b hab ha Q hQ hxb
  obtain ⟨y, hy, hyx, hya⟩ := ha Q hQ hxb
  exact ⟨y, hy, hyx, sel_mono hab hya⟩

/-- Two clauses of a locally sparse formula share at most one variable. -/
theorem card_inter_support_le_one {F : Finset (Pattern n)} {Δ R : ℕ} (hF : CNF3SparseD F Δ R)
    {Q₁ Q₂ : Pattern n} (h₁ : Q₁ ∈ F) (h₂ : Q₂ ∈ F) (hne : Q₁ ≠ Q₂) :
    (Q₁.support ∩ Q₂.support).card ≤ 1 := by
  have hs := hF.ls {Q₁, Q₂} (by
    intro Q hQ; rcases mem_insert.mp hQ with rfl | hQ
    · exact h₁
    · rw [mem_singleton.mp hQ]; exact h₂) (insert_nonempty _ _)
    (by rw [card_pair hne]; norm_num)
  rw [card_pair hne] at hs
  simp only [biUnion_insert, singleton_biUnion] at hs
  have := card_union_add_card_inter Q₁.support Q₂.support
  rw [hF.supp3 Q₁ h₁, hF.supp3 Q₂ h₂] at this
  omega

/-- **A literal forbidden by two clauses is rarely made pure.** -/
theorem card_litBad_le {F : Finset (Pattern n)} {Δ R : ℕ} (hF : CNF3SparseD F Δ R) {t : ℕ}
    (xb : Fin n × Bool) (hocc : 2 ≤ (F.filter fun Q => xb ∈ Q.fixed).card) :
    (((univ : Finset (Finset (Fin n × Fin t))).filter (litBad F xb)).card : ℝ) /
      2 ^ (n * t) ≤ 4 * ((1 / 2 : ℝ) ^ t) ^ 2 := by
  classical
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hne⟩ := one_lt_card.mp (by omega : 1 < (F.filter fun Q =>
      xb ∈ Q.fixed).card)
  obtain ⟨hQ₁F, hx₁⟩ := mem_filter.mp hQ₁
  obtain ⟨hQ₂F, hx₂⟩ := mem_filter.mp hQ₂
  set A₁ := Q₁.support.erase xb.1
  set A₂ := Q₂.support.erase xb.1
  have hxs₁ : xb.1 ∈ Q₁.support := (Pattern.mem_support_iff _ _).mpr ⟨xb.2, hx₁⟩
  have hxs₂ : xb.1 ∈ Q₂.support := (Pattern.mem_support_iff _ _).mpr ⟨xb.2, hx₂⟩
  have hA₁ : A₁.card = 2 := by rw [card_erase_of_mem hxs₁, hF.supp3 Q₁ hQ₁F]
  have hA₂ : A₂.card = 2 := by rw [card_erase_of_mem hxs₂, hF.supp3 Q₂ hQ₂F]
  have hint := card_inter_support_le_one hF hQ₁F hQ₂F hne
  have hdisj : ∀ y₁ ∈ A₁, ∀ y₂ ∈ A₂, y₁ ≠ y₂ := by
    intro y₁ hy₁ y₂ hy₂ heq
    subst heq
    have h2 : ({xb.1, y₁} : Finset (Fin n)) ⊆ Q₁.support ∩ Q₂.support := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hxs₁, hxs₂⟩
      · rw [mem_singleton.mp hz]
        exact mem_inter.mpr ⟨(mem_erase.mp hy₁).2, (mem_erase.mp hy₂).2⟩
    have := card_le_card h2
    rw [card_pair (mem_erase.mp hy₁).1.symm] at this
    omega
  have hsub : ((univ : Finset (Finset (Fin n × Fin t))).filter (litBad F xb)) ⊆
      (A₁ ×ˢ A₂).biUnion fun yy =>
        (univ : Finset (Finset (Fin n × Fin t))).filter fun c => {yy.1, yy.2} ⊆ sel c := by
    intro c hc
    have hb := (mem_filter.mp hc).2
    obtain ⟨y₁, hy₁, hyx₁, hs₁⟩ := hb Q₁ hQ₁F hx₁
    obtain ⟨y₂, hy₂, hyx₂, hs₂⟩ := hb Q₂ hQ₂F hx₂
    refine mem_biUnion.mpr ⟨(y₁, y₂), mem_product.mpr ⟨mem_erase.mpr ⟨hyx₁, hy₁⟩,
      mem_erase.mpr ⟨hyx₂, hy₂⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hs₁
    · rw [mem_singleton.mp hz]; exact hs₂
  have hn2 : 2 ≤ n := by
    have := card_le_univ Q₁.support
    rw [hF.supp3 Q₁ hQ₁F, Fintype.card_fin] at this
    omega
  have hcard : ((univ : Finset (Finset (Fin n × Fin t))).filter (litBad F xb)).card ≤
      4 * 2 ^ (n * t - t * 2) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
    calc ∑ yy ∈ A₁ ×ˢ A₂, ((univ : Finset (Finset (Fin n × Fin t))).filter
          fun c => {yy.1, yy.2} ⊆ sel c).card
        = ∑ _yy ∈ A₁ ×ˢ A₂, 2 ^ (n * t - t * 2) := by
          refine sum_congr rfl fun yy hyy => ?_
          obtain ⟨h1, h2⟩ := mem_product.mp hyy
          rw [card_sel_supset, card_pair (hdisj _ h1 _ h2)]
      _ = 4 * 2 ^ (n * t - t * 2) := by
          rw [sum_const, card_product, hA₁, hA₂, smul_eq_mul]
  have h2N : (0 : ℝ) < 2 ^ (n * t) := by positivity
  rw [div_le_iff₀ h2N]
  have hc' : (((univ : Finset (Finset (Fin n × Fin t))).filter (litBad F xb)).card : ℝ) ≤
      4 * 2 ^ (n * t - t * 2) := by exact_mod_cast hcard
  refine hc'.trans (le_of_eq ?_)
  have he : (2 : ℝ) ^ (n * t) = 2 ^ (n * t - t * 2) * 2 ^ (t * 2) := by
    rw [← pow_add]; congr 1
    have : t * 2 ≤ n * t := by rw [mul_comm n]; exact Nat.mul_le_mul_left _ hn2
    omega
  have h1 : ((1 / 2 : ℝ) ^ t) ^ 2 * 2 ^ (t * 2) = 1 := by rw [← pow_mul, ← mul_pow]; norm_num
  calc (4 : ℝ) * 2 ^ (n * t - t * 2) = 4 * 2 ^ (n * t - t * 2) * (((1 / 2 : ℝ) ^ t) ^ 2 * 2 ^ (t *
      2)) := by
        rw [h1, mul_one]
    _ = 4 * ((1 / 2 : ℝ) ^ t) ^ 2 * 2 ^ (n * t) := by rw [he]; ring

/-- **Every literal is forbidden by at least two clauses.** -/
def Occ2 (F : Finset (Pattern n)) : Prop :=
  ∀ xb : Fin n × Bool, 2 ≤ (F.filter fun Q => xb ∈ Q.fixed).card

/-! ### The restrictions -/

end Sparse

end Cnf

end Redundancy
