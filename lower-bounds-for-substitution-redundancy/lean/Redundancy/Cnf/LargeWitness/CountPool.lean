import Redundancy.Cnf.MapBound.CoveredHeavy
import Redundancy.Cnf.LargeWitness.Count

/-!
# Candidates for the forced-value count

Hubs and bands, the corner form of the deficit and the signed count of lonely clauses. Used for
Theorem 2.
-/

/-! ## Candidates

* `preim σ y`: the variables that `σ` sends to a literal of `y`. A clause reads `y` in its
  pull-back only through such a variable (`exists_preim_of_mem_pull`), so at most
  `D · |preim σ y|` clauses read `y` (`card_readers_le`). Targets with at least two preimages
  carry at most `2 |M|` preimages in total (`sum_preim_le`).
* `exists_band`: among `J` geometric thresholds one, `t`, has band `t < |preim| ≤ L t` of mass
  at most `2 |M| / J`; the hubs `|preim| > L t` number at most `2 |M| / (L t)`.
* `candSet F σ B₀ s₀`: the exceptional clauses whose pull-back agrees with `s₀` on `B₀`.
* `cand_large`: with shells `zone F i B₀` and a corner `u` that satisfies the blocks of the
  outer shell, `8 γ J |M| ≤ 8 J |cand| + 8 J Δ ν^J |B₀| + (J + 8) |mapCl|` (for `γd = 1`).
* `cand_small`: below the expansion radius, `(h − 5) |M| ≤ |cand| + Δ |B₀|`: a renamed
  variable has `h − 1` lonely clauses of the sign that gives its target the value of `s₀`. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Preimages, hubs, bands -/

/-- The variables that `σ` sends to a literal of `y`. -/
noncomputable def preim (σ : LitSubst n) (y : Fin n) : Finset (Fin n) := by
  classical exact univ.filter fun x => ∃ f, σ x = .inr (y, f)

theorem mem_preim {σ : LitSubst n} {x y : Fin n} : x ∈ preim σ y ↔ ∃ f, σ x = .inr (y, f) := by
  classical
  simp [preim]

/-- A pull-back reads `y` only through a preimage of `y`. -/
theorem exists_preim_of_mem_pull {σ : LitSubst n} {s : Finset (Fin n × Bool)} {y : Fin n}
    (h : y ∈ litVars (σ.pull s)) : ∃ ib ∈ s, ib.1 ∈ preim σ y := by
  obtain ⟨jb, hjb, rfl⟩ := mem_image.mp h
  obtain ⟨ib, hib, hj⟩ := mem_biUnion.mp hjb
  refine ⟨ib, hib, mem_preim.mpr ?_⟩
  cases hσ : σ ib.1 with
  | inl c => simp [hσ, LitSubst.litPull] at hj
  | inr p =>
    rw [hσ] at hj
    simp only [LitSubst.litPull, mem_singleton] at hj
    exact ⟨p.2, by rw [hj]⟩

/-- **At most `D · Σ_{y ∈ Y} |preim y|` clauses read a variable of `Y`.** -/
theorem card_readers_le {F : Finset (Pattern n)} {D : ℕ}
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D) (σ : LitSubst n)
    (Y : Finset (Fin n)) :
    (F.filter fun Q => ∃ y ∈ Y, y ∈ litVars (σ.pull Q.fixed)).card ≤
      D * ∑ y ∈ Y, (preim σ y).card := by
  classical
  have hsub : (F.filter fun Q => ∃ y ∈ Y, y ∈ litVars (σ.pull Q.fixed)) ⊆
      Y.biUnion fun y => (preim σ y).biUnion fun x => F.filter fun Q => x ∈ Q.support := by
    intro Q hQ
    obtain ⟨hQF, y, hy, hyQ⟩ := mem_filter.mp hQ
    obtain ⟨ib, hib, hpre⟩ := exists_preim_of_mem_pull hyQ
    exact mem_biUnion.mpr ⟨y, hy, mem_biUnion.mpr ⟨ib.1, hpre,
      mem_filter.mpr ⟨hQF, mem_support_of_fixed (b := ib.2) hib⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun y _ => card_biUnion_le.trans ?_
  calc ∑ x ∈ preim σ y, (F.filter fun Q => x ∈ Q.support).card
      ≤ ∑ _x ∈ preim σ y, D := sum_le_sum fun x _ => hdeg x
    _ = D * (preim σ y).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Targets with at least two preimages carry at most `2 |M|` preimages.** -/
theorem sum_preim_le (σ : LitSubst n) (Y : Finset (Fin n))
    (hY : ∀ y ∈ Y, 2 ≤ (preim σ y).card) :
    ∑ y ∈ Y, (preim σ y).card ≤ 2 * (nrMovedSet σ).card := by
  classical
  have hone : ∀ y, (preim σ y).card ≤ (preim σ y ∩ nrMovedSet σ).card + 1 := by
    intro y
    have hsub : preim σ y ⊆ (preim σ y ∩ nrMovedSet σ) ∪ {y} := by
      intro x hx
      by_cases hm : x ∈ nrMovedSet σ
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hm⟩)
      · have hσ : σ x = .inr (x, false) := by
          by_contra h
          exact hm (mem_nrMovedSet.mpr h)
        obtain ⟨f, hf⟩ := mem_preim.mp hx
        rw [hσ] at hf
        have : x = y := congrArg Prod.fst (Sum.inr.inj hf)
        exact mem_union_right _ (mem_singleton.mpr this)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have hdisj : (Y : Set (Fin n)).PairwiseDisjoint fun y => preim σ y ∩ nrMovedSet σ := by
    intro y _ y' _ hyy'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨f, hf⟩ := mem_preim.mp (mem_inter.mp hx).1
    obtain ⟨f', hf'⟩ := mem_preim.mp (mem_inter.mp hx').1
    rw [hf] at hf'
    exact hyy' (congrArg Prod.fst (Sum.inr.inj hf'))
  have hsum : ∑ y ∈ Y, (preim σ y ∩ nrMovedSet σ).card ≤ (nrMovedSet σ).card := by
    rw [← card_biUnion hdisj]
    exact card_le_card fun x hx => by
      obtain ⟨y, -, hxy⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxy).2
  calc ∑ y ∈ Y, (preim σ y).card ≤ ∑ y ∈ Y, 2 * (preim σ y ∩ nrMovedSet σ).card :=
        sum_le_sum fun y hy => by
          have := hone y
          have := hY y hy
          omega
    _ = 2 * ∑ y ∈ Y, (preim σ y ∩ nrMovedSet σ).card := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

/-- **A thin band and few hubs.** -/
theorem exists_band (σ : LitSubst n) {θ₁ L J : ℕ} (hθ : 1 ≤ θ₁) (hL : 1 ≤ L) (hJ : 0 < J) :
    ∃ t, θ₁ ≤ t ∧ t ≤ θ₁ * L ^ J ∧
      J * (∑ y ∈ univ.filter (fun y => t < (preim σ y).card ∧ (preim σ y).card ≤ L * t),
        (preim σ y).card) ≤ 2 * (nrMovedSet σ).card ∧
      L * t * (univ.filter fun y => L * t < (preim σ y).card).card ≤
        2 * (nrMovedSet σ).card := by
  classical
  set band : ℕ → Finset (Fin n) := fun i => univ.filter fun y =>
    θ₁ * L ^ i < (preim σ y).card ∧ (preim σ y).card ≤ L * (θ₁ * L ^ i) with hband
  have hpos : ∀ i, 1 ≤ θ₁ * L ^ i := fun i => Nat.mul_pos hθ (pow_pos hL i)
  have hmono : ∀ i j, i < j → L * (θ₁ * L ^ i) ≤ θ₁ * L ^ j := by
    intro i j hij
    have : L ^ (i + 1) ≤ L ^ j := Nat.pow_le_pow_right hL hij
    calc L * (θ₁ * L ^ i) = θ₁ * L ^ (i + 1) := by ring
      _ ≤ θ₁ * L ^ j := Nat.mul_le_mul_left _ this
  have hdisj : ((range J : Finset ℕ) : Set ℕ).PairwiseDisjoint band := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hy
    obtain ⟨-, h1', h2'⟩ := mem_filter.mp hy'
    rcases lt_or_gt_of_ne hij with h | h
    · have := hmono i j h
      omega
    · have := hmono j i h
      omega
  have htot : ∑ i ∈ range J, ∑ y ∈ band i, (preim σ y).card ≤ 2 * (nrMovedSet σ).card := by
    rw [← sum_biUnion hdisj]
    refine sum_preim_le σ _ fun y hy => ?_
    obtain ⟨i, -, hyi⟩ := mem_biUnion.mp hy
    have := (mem_filter.mp hyi).2.1
    have := hpos i
    omega
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le (s := range J)
    (f := fun i => J * ∑ y ∈ band i, (preim σ y).card)
    (g := fun _ => 2 * (nrMovedSet σ).card) (nonempty_range_iff.mpr hJ.ne') (by
      rw [← mul_sum, sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left _ htot)
  refine ⟨θ₁ * L ^ i, Nat.le_mul_of_pos_right _ (pow_pos hL i),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (mem_range.mp hi).le), hle, ?_⟩
  have h2 := sum_preim_le σ (univ.filter fun y => L * (θ₁ * L ^ i) < (preim σ y).card)
    fun y hy => by
      have := (mem_filter.mp hy).2
      have := hpos i
      have : 1 * (θ₁ * L ^ i) ≤ L * (θ₁ * L ^ i) := Nat.mul_le_mul_right _ hL
      omega
  refine le_trans ?_ h2
  calc L * (θ₁ * L ^ i) * (univ.filter fun y => L * (θ₁ * L ^ i) < (preim σ y).card).card
      = ∑ _y ∈ univ.filter (fun y => L * (θ₁ * L ^ i) < (preim σ y).card),
          L * (θ₁ * L ^ i) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun y hy => (mem_filter.mp hy).2.le

/-! ### Candidates -/

/-- **The candidates**: exceptional clauses whose pull-back agrees with `s₀` on `B₀`. -/
noncomputable def candSet (F : Finset (Pattern n)) (σ : LitSubst n) (B₀ : Finset (Fin n))
    (s₀ : Finset (Fin n × Bool)) : Finset (Pattern n) := by
  classical exact (excSet F σ).filter fun Q => ∀ ib ∈ σ.pull Q.fixed, ib.1 ∈ B₀ → ib ∈ s₀

theorem mem_candSet {F : Finset (Pattern n)} {σ : LitSubst n} {B₀ : Finset (Fin n)}
    {s₀ : Finset (Fin n × Bool)} {Q : Pattern n} : Q ∈ candSet F σ B₀ s₀ ↔
      Q ∈ excSet F σ ∧ ∀ ib ∈ σ.pull Q.fixed, ib.1 ∈ B₀ → ib ∈ s₀ := by
  classical
  simp [candSet]

/-! ### The corner form of the deficit -/

/-- **Pointwise**: a clause over `σ(w)` meeting `M ∪ Z'` meets `Z'`, or is exceptional with
pull-back in `w`, or is mapped with pull-back in `w`. -/
theorem touchCov_corner_le (F : Finset (Pattern n)) (σ : LitSubst n) (Z' : Finset (Fin n))
    (w : Vertex n) :
    touchCov F (nrMovedSet σ ∪ Z') (σ.apply w) ≤
      (F.filter fun Q => ¬ Disjoint Q.support Z').card +
        ((excSet F σ).filter fun Q => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card +
        ((mapCl F σ).filter fun Q => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card := by
  classical
  unfold touchCov
  refine (card_le_card fun Q hQ => ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  obtain ⟨hQF, hd, hcov⟩ := mem_filter.mp hQ
  by_cases hZ' : Disjoint Q.support Z'
  swap
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hQF, hZ'⟩))
  have hdM : ¬ Disjoint Q.support (nrMovedSet σ) := fun h =>
    hd (disjoint_union_right.mpr ⟨h, hZ'⟩)
  obtain ⟨hK, hw⟩ := LitSubst.holds_pull (σ := σ) (s := Q.fixed) (v := w) hcov
  have hnc : ¬ Contra (σ.pull Q.fixed) := by
    rintro ⟨i, h1, h2⟩
    have a : w i = true := hw (i, true) h1
    have b : w i = false := hw (i, false) h2
    rw [a] at b
    cases b
  by_cases hok : ClauseOK F σ Q
  · rcases hok with hk | hc | hmap
    · exact absurd hk hK
    · exact absurd hc hnc
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_mapCl.mpr ⟨hQF, hdM, hK, hnc, hmap⟩, hw⟩)
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_excSet.mpr ⟨hQF, hok⟩, hw⟩))

/-- **The corner form of the deficit**: one corner that agrees with `u` on `Z'` has many
exceptional clauses whose pull-back lies in it. -/
theorem corner_deficit {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3) {Δ : ℕ}
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ) {γn γd T : ℕ}
    (hD : LocalDeficit F γn γd T) (σ : LitSubst n) (hT : T ≤ (nrMovedSet σ).card)
    {Z Z' : Finset (Fin n)}
    (hZZ' : ∀ R ∈ F, ¬ Disjoint R.support Z → R.support ⊆ Z') (u : Vertex n)
    (huF : ∀ R ∈ F, ¬ Disjoint R.support Z → ¬ R.Covers u) :
    ∃ w : Vertex n, 8 * γn * (nrMovedSet σ).card ≤ γd * (8 * ((excSet F σ).filter fun Q =>
        ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card + 8 * (Δ * Z'.card) +
      (mapCl F σ).card + 8 * (bdrySet F σ Z Z').card) := by
  classical
  set M := nrMovedSet σ with hM
  set M' := M ∪ Z' with hM'
  set V : Vertex n → Vertex n := fun w => σ.apply (fixOn Z' u w) with hV
  set f : Vertex n → ℕ := fun w => ((excSet F σ).filter fun Q =>
    ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card with hf
  have hloc : LocalRecolor M' V := by
    intro w i hi
    have hiM : i ∉ M := fun h => hi (mem_union_left _ h)
    have hiZ : i ∉ Z' := fun h => hi (mem_union_right _ h)
    have hσ : σ i = .inr (i, false) := by
      by_contra h
      exact hiM (mem_nrMovedSet.mpr h)
    simp [V, LitSubst.apply, hσ, LitSubst.eval, fixOn, hiZ]
  have h1 := hD M' (hT.trans (card_le_card subset_union_left)) V hloc
  have hpt : ∀ w, touchCov F M' (V w) ≤ Δ * Z'.card + f w +
      ((mapCl F σ).filter fun Q => ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card :=
    fun w => (touchCov_corner_le F σ Z' (fixOn Z' u w)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (card_filter_meet_le hdeg Z') _) _)
  have hmap : ∑ w : Vertex n, ((mapCl F σ).filter
      fun Q => ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card =
      ∑ Q ∈ mapCl F σ, (univ.filter fun w : Vertex n =>
        ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  have hQsum : 8 * ∑ Q ∈ mapCl F σ, (univ.filter fun w : Vertex n =>
        ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card ≤
      2 ^ n * ((mapCl F σ).card + 8 * (bdrySet F σ Z Z').card) := by
    rw [mul_sum]
    refine (sum_le_sum fun Q hQ => eight_card_fix_le h3 hZZ' huF hQ).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_ite, sum_const_zero,
      add_zero, sum_const, smul_eq_mul]
    have hb : ((mapCl F σ).filter fun Q => Q ∈ bdrySet F σ Z Z') = bdrySet F σ Z Z' := by
      ext Q
      constructor
      · intro h; exact (mem_filter.mp h).2
      · intro h; exact mem_filter.mpr ⟨(mem_bdrySet.mp h).1, h⟩
    rw [hb]
    ring
  have hcardV : (univ : Finset (Vertex n)).card = 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨w₀, -, hmax⟩ := (univ : Finset (Vertex n)).exists_max_image f
    ⟨fun _ => false, mem_univ _⟩
  have hfsum : ∑ w : Vertex n, f w ≤ 2 ^ n * f w₀ := by
    calc ∑ w : Vertex n, f w ≤ ∑ _w : Vertex n, f w₀ := sum_le_sum fun w hw => hmax w hw
      _ = 2 ^ n * f w₀ := by rw [sum_const, hcardV, smul_eq_mul]
  have h2 : 8 * ∑ w, touchCov F M' (V w) ≤ 2 ^ n * (8 * (Δ * Z'.card) +
      8 * f w₀ + ((mapCl F σ).card + 8 * (bdrySet F σ Z Z').card)) := by
    calc 8 * ∑ w, touchCov F M' (V w)
        ≤ 8 * ∑ w : Vertex n, (Δ * Z'.card + f w +
          ((mapCl F σ).filter fun Q => ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card) :=
          Nat.mul_le_mul_left _ (sum_le_sum fun w _ => hpt w)
      _ = 2 ^ n * (8 * (Δ * Z'.card)) + 8 * ∑ w : Vertex n, f w +
          8 * ∑ Q ∈ mapCl F σ, (univ.filter fun w : Vertex n =>
            ∀ jb ∈ σ.pull Q.fixed, fixOn Z' u w jb.1 = jb.2).card := by
          rw [sum_add_distrib, sum_add_distrib, hmap, sum_const, hcardV, smul_eq_mul]
          ring
      _ ≤ 2 ^ n * (8 * (Δ * Z'.card)) + 8 * (2 ^ n * f w₀) +
          2 ^ n * ((mapCl F σ).card + 8 * (bdrySet F σ Z Z').card) :=
          Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hfsum) _) hQsum
      _ = _ := by ring
  have hMM : M.card ≤ M'.card := card_le_card subset_union_left
  have hpos : 0 < 2 ^ n := by positivity
  refine ⟨w₀, Nat.le_of_mul_le_mul_right ?_ hpos⟩
  calc 8 * γn * M.card * 2 ^ n ≤ 8 * (γn * M'.card * 2 ^ n) := by
        have := Nat.mul_le_mul_left (8 * γn * 2 ^ n) hMM
        nlinarith
    _ ≤ 8 * (γd * ∑ w, touchCov F M' (V w)) := Nat.mul_le_mul_left _ h1
    _ = γd * (8 * ∑ w, touchCov F M' (V w)) := by ring
    _ ≤ γd * (2 ^ n * (8 * (Δ * Z'.card) + 8 * f w₀ +
          ((mapCl F σ).card + 8 * (bdrySet F σ Z Z').card))) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- **The boundary sets of nested shells are disjoint**: one shell has a small boundary. -/
theorem exists_shell (F : Finset (Pattern n)) (σ : LitSubst n) (B₀ : Finset (Fin n)) {J : ℕ}
    (hJ : 0 < J) : ∃ i < J,
      J * (bdrySet F σ (zone F i B₀) (zone F (i + 1) B₀)).card ≤ (mapCl F σ).card := by
  classical
  have hdisj : ((range J : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i =>
      bdrySet F σ (zone F i B₀) (zone F (i + 1) B₀) := by
    have key : ∀ i j, i < j → ∀ Q, Q ∈ bdrySet F σ (zone F i B₀) (zone F (i + 1) B₀) →
        Q ∉ bdrySet F σ (zone F j B₀) (zone F (j + 1) B₀) := by
      intro i j hij Q hQ hQ'
      obtain ⟨-, ⟨jb, hjb, hjz⟩, -⟩ := mem_bdrySet.mp hQ
      exact (mem_bdrySet.mp hQ').2.2 jb hjb (zone_mono F B₀ hij hjz)
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro Q hQ hQ'
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h Q hQ hQ'
    · exact key j i h Q hQ' hQ
  have htot : ∑ i ∈ range J, (bdrySet F σ (zone F i B₀) (zone F (i + 1) B₀)).card ≤
      (mapCl F σ).card := by
    rw [← card_biUnion hdisj]
    exact card_le_card fun Q hQ => by
      obtain ⟨i, -, hQi⟩ := mem_biUnion.mp hQ
      exact (mem_bdrySet.mp hQi).1
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le (s := range J)
    (f := fun i => J * (bdrySet F σ (zone F i B₀) (zone F (i + 1) B₀)).card)
    (g := fun _ => (mapCl F σ).card) (nonempty_range_iff.mpr hJ.ne') (by
      rw [← mul_sum, sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left _ htot)
  exact ⟨i, mem_range.mp hi, hle⟩

/-- **Candidates in the large case.** -/
theorem cand_large {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3) {Δ ν : ℕ}
    (hdeg : ∀ x : Fin n, (F.filter fun Q => x ∈ Q.support).card ≤ Δ)
    (hν : ∀ x, (nbhd F x).card ≤ ν) {γn γd T : ℕ}
    (hD : LocalDeficit F γn γd T) (σ : LitSubst n) (hT : T ≤ (nrMovedSet σ).card)
    {B₀ : Finset (Fin n)} {s₀ : Finset (Fin n × Bool)} (hs₀ : B₀ ⊆ litVars s₀) {J : ℕ}
    (hJ : 0 < J) (hsat : BSat F (zone F J B₀) s₀) :
    J * (8 * γn * (nrMovedSet σ).card) ≤ γd * (8 * (J * (candSet F σ B₀ s₀).card) +
      8 * (Δ * (J * (ν ^ J * B₀.card))) + (J + 8) * (mapCl F σ).card) := by
  classical
  obtain ⟨u, hu, huE⟩ := hsat
  obtain ⟨i, hi, hbd⟩ := exists_shell F σ B₀ hJ
  have hZZ' : ∀ R ∈ F, ¬ Disjoint R.support (zone F i B₀) → R.support ⊆ zone F (i + 1) B₀ := by
    intro R hR hd x hx
    obtain ⟨y, hyR, hyZ⟩ := not_disjoint_iff.mp hd
    rw [zone_succ]
    exact mem_cenN.mpr ⟨y, hyZ, support_subset_nbhd hR hyR hx⟩
  have huF : ∀ R ∈ F, ¬ Disjoint R.support (zone F i B₀) → ¬ R.Covers u := by
    intro R hR hd
    obtain ⟨y, hyR, hyZ⟩ := not_disjoint_iff.mp hd
    exact (huE y (zone_mono F B₀ hi.le hyZ)).1 R hR hyR
  obtain ⟨w, hw⟩ := corner_deficit h3 hdeg hD σ hT hZZ' u huF
  have hcand : ((excSet F σ).filter fun Q =>
      ∀ jb ∈ σ.pull Q.fixed, fixOn (zone F (i + 1) B₀) u w jb.1 = jb.2).card ≤
      (candSet F σ B₀ s₀).card := by
    refine card_le_card fun Q hQ => ?_
    obtain ⟨hQe, hQw⟩ := mem_filter.mp hQ
    refine mem_candSet.mpr ⟨hQe, fun ib hib hiB => ?_⟩
    obtain ⟨jb, hjb, hj1⟩ := mem_image.mp (hs₀ hiB)
    have h1 := hQw ib hib
    have hz : ib.1 ∈ zone F (i + 1) B₀ := zone_mono F B₀ (Nat.zero_le _) hiB
    simp only [fixOn, if_pos hz] at h1
    have h2 := hu jb hjb
    rw [hj1, h1] at h2
    have : ib = jb := Prod.ext hj1.symm h2
    rw [this]
    exact hjb
  have hZc : (zone F (i + 1) B₀).card ≤ ν ^ J * B₀.card :=
    (card_le_card (zone_mono F B₀ hi)).trans (card_zone_le hν J B₀)
  have h1 := Nat.mul_le_mul_left J hw
  generalize ((excSet F σ).filter fun Q =>
    ∀ jb ∈ σ.pull Q.fixed, fixOn (zone F (i + 1) B₀) u w jb.1 = jb.2).card = a at hcand h1
  generalize (candSet F σ B₀ s₀).card = cd at hcand ⊢
  generalize (zone F (i + 1) B₀).card = z at hZc h1
  generalize (bdrySet F σ (zone F i B₀) (zone F (i + 1) B₀)).card = bd at hbd h1
  generalize (mapCl F σ).card = mc at hbd h1 ⊢
  generalize ν ^ J * B₀.card = zb at hZc ⊢
  generalize 8 * γn * (nrMovedSet σ).card = lhs at h1 ⊢
  have e1 : J * a ≤ J * cd := Nat.mul_le_mul_left _ hcand
  have e2 : Δ * (J * z) ≤ Δ * (J * zb) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZc)
  have e3 : 8 * (J * a) + 8 * (Δ * (J * z)) + J * mc + 8 * (J * bd) ≤
      8 * (J * cd) + 8 * (Δ * (J * zb)) + (J + 8) * mc := by
    have : (J + 8) * mc = J * mc + 8 * mc := by ring
    omega
  calc J * lhs ≤ J * (γd * (8 * a + 8 * (Δ * z) + mc + 8 * bd)) := h1
    _ = γd * (8 * (J * a) + 8 * (Δ * (J * z)) + J * mc + 8 * (J * bd)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ e3

/-! ### The small case: signed lonely clauses -/

/-- **Good occurrences.** A moved `x` has at least `h − 1` clauses through it that, when `x` is
their only moved variable, are exceptional with a pull-back whose new literal agrees with `s₀`
on `B₀`. -/
theorem exists_good_occ {F : Finset (Pattern n)} {R Δ h : ℕ} {δ : Fin n → ℕ}
    (H : NRHyp F R Δ h δ) {σ : LitSubst n} {x : Fin n} (hmv : NRMoved σ x)
    {B₀ : Finset (Fin n)} {s₀ : Finset (Fin n × Bool)} (hs₀ : B₀ ⊆ litVars s₀) :
    ∃ P ⊆ F, h ≤ P.card + δ x + 1 ∧ ∀ Q ∈ P, x ∈ Q.support ∧
      ((∀ z ∈ Q.support, z ≠ x → σ z = .inr (z, false)) → ¬ ClauseOK F σ Q ∧
        ∀ ib ∈ σ.pull Q.fixed, ib ∈ Q.fixed ∨ (ib.1 ∈ B₀ → ib ∈ s₀)) := by
  classical
  cases hσ : σ x with
  | inl b =>
    refine ⟨F.filter fun Q => (x, b) ∈ Q.fixed, filter_subset _ _,
      (H.bal x b).trans (Nat.le_succ _), fun Q hQ => ?_⟩
    obtain ⟨hQF, hxb⟩ := mem_filter.mp hQ
    refine ⟨(Pattern.mem_support_iff Q x).mpr ⟨b, hxb⟩,
      fun hrest => ⟨not_ok_const H.supp3 hQF hxb hσ hrest, fun jb hjb => Or.inl ?_⟩⟩
    obtain ⟨ib, hib, hj⟩ := mem_biUnion.mp hjb
    by_cases hix : ib.1 = x
    · obtain ⟨i, c⟩ := ib
      simp only at hix
      subst hix
      simp [hσ, LitSubst.litPull] at hj
    · have hz := hrest ib.1 ((Pattern.mem_support_iff Q _).mpr ⟨ib.2, hib⟩) hix
      rw [hz] at hj
      simp only [LitSubst.litPull, Bool.xor_false, mem_singleton] at hj
      subst hj
      exact hib
  | inr p =>
    obtain ⟨y, f⟩ := p
    obtain ⟨c, hc⟩ : ∃ c : Bool, y ∈ B₀ → (y, c) ∈ s₀ := by
      by_cases hy : y ∈ B₀
      · obtain ⟨jb, hjb, hj1⟩ := mem_image.mp (hs₀ hy)
        exact ⟨jb.2, fun _ => by rw [← hj1]; exact hjb⟩
      · exact ⟨false, fun h => absurd h hy⟩
    set P := (F.filter fun Q => (x, c ^^ f) ∈ Q.fixed) \
      (F.filter fun Q => x ∈ Q.support ∧ y ∈ Q.support ∧ y ≠ x) with hP
    refine ⟨P, sdiff_subset.trans (filter_subset _ _), ?_, fun Q hQ => ?_⟩
    · have h1 := H.bal x (c ^^ f)
      have h2 : (F.filter fun Q => x ∈ Q.support ∧ y ∈ Q.support ∧ y ≠ x).card ≤ 1 := by
        by_cases hxy : x = y
        · rw [filter_false_of_mem fun Q _ hQ => hQ.2.2 hxy.symm]; simp
        · refine le_trans (card_le_card fun Q hQ => ?_) (card_filter_two_le H.pair hxy)
          obtain ⟨hQF, hx, hy, -⟩ := mem_filter.mp hQ
          exact mem_filter.mpr ⟨hQF, hx, hy⟩
      have h3 : (F.filter fun Q => (x, c ^^ f) ∈ Q.fixed).card ≤ P.card +
          (F.filter fun Q => x ∈ Q.support ∧ y ∈ Q.support ∧ y ≠ x).card :=
        card_le_card_sdiff_add_card
      omega
    · obtain ⟨hQ1, hQ2⟩ := mem_sdiff.mp hQ
      obtain ⟨hQF, hxe⟩ := mem_filter.mp hQ1
      have hx : x ∈ Q.support := (Pattern.mem_support_iff Q x).mpr ⟨_, hxe⟩
      refine ⟨hx, fun hrest => ?_⟩
      have hy : y = x ∨ y ∉ Q.support := by
        by_contra hc'
        push Not at hc'
        exact hQ2 (mem_filter.mpr ⟨hQF, hx, hc'.2, hc'.1⟩)
      refine ⟨not_ok_ren H.supp3 H.pair hQF hxe hσ hmv hy hrest, fun jb hjb => ?_⟩
      rcases (mem_pull_ren hxe hσ hrest).mp hjb with rfl | ⟨hj, -⟩
      · refine Or.inr fun hyB => ?_
        have e : ((c ^^ f) ^^ f) = c := by cases c <;> cases f <;> rfl
        rw [e]
        exact hc hyB
      · exact Or.inl hj

/-- **Candidates in the small case.** -/
theorem cand_small {F : Finset (Pattern n)} {R Δ h : ℕ} {δ : Fin n → ℕ} (H : NRHyp F R Δ h δ)
    (hδ : ∀ x, δ x ≤ 1) (σ : LitSubst n) (hR : Δ * (nrMovedSet σ).card ≤ R)
    {B₀ : Finset (Fin n)} {s₀ : Finset (Fin n × Bool)} (hs₀ : B₀ ⊆ litVars s₀) :
    (h - 5) * (nrMovedSet σ).card ≤ (candSet F σ B₀ s₀).card + Δ * B₀.card := by
  classical
  set M := nrMovedSet σ with hM
  set E := F.filter (fun Q => 2 ≤ (Q.support ∩ M).card) with hE
  let C : Fin n → Finset (Pattern n) := fun x =>
    F.filter fun Q => Q.support ∩ M = {x} ∧
      (Q ∈ candSet F σ B₀ s₀ ∨ ¬ Disjoint Q.support B₀)
  have hCdisj : (M : Set (Fin n)).PairwiseDisjoint C := by
    intro x _ x' _ hxx'
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro Q _ h1 h2
    exact hxx' (singleton_injective (h1.1.symm.trans h2.1))
  have hCsub : M.biUnion C ⊆ candSet F σ B₀ s₀ ∪ F.filter fun Q => ¬ Disjoint Q.support B₀ := by
    intro Q hQ
    obtain ⟨x, -, hQx⟩ := mem_biUnion.mp hQ
    obtain ⟨hQF, -, hc | hd⟩ := mem_filter.mp hQx
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_filter.mpr ⟨hQF, hd⟩)
  have hCcard : ∑ x ∈ M, (C x).card ≤ (candSet F σ B₀ s₀).card + Δ * B₀.card := by
    rw [← card_biUnion hCdisj]
    exact (card_le_card hCsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_filter_meet_le H.deg B₀) _))
  have hper : ∀ x ∈ M, h ≤ (C x).card + (E.filter fun Q => x ∈ Q.support).card + 2 := by
    intro x hx
    obtain ⟨P, hPF, hPc, hP⟩ := exists_good_occ H (mem_nrMovedSet.mp hx) hs₀
    have hsub : P ⊆ C x ∪ E.filter fun Q => x ∈ Q.support := by
      intro Q hQ
      obtain ⟨hxQ, hbad⟩ := hP Q hQ
      have hQF := hPF hQ
      by_cases h2 : 2 ≤ (Q.support ∩ M).card
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hQF, h2⟩, hxQ⟩)
      · have hxQM : x ∈ Q.support ∩ M := mem_inter.mpr ⟨hxQ, hx⟩
        have hone : Q.support ∩ M = {x} := by
          refine (eq_singleton_iff_unique_mem.mpr ⟨hxQM, fun z hz => ?_⟩)
          by_contra hzx
          have : ({x, z} : Finset (Fin n)) ⊆ Q.support ∩ M := by
            intro w hw
            rcases mem_insert.mp hw with rfl | hw
            · exact hxQM
            · rw [mem_singleton.mp hw]; exact hz
          have := card_le_card this
          rw [card_pair (Ne.symm hzx)] at this
          omega
        obtain ⟨hnok, hpull⟩ := hbad fun z hz hzx => by
          by_contra hmz
          have : z ∈ Q.support ∩ M := mem_inter.mpr ⟨hz, mem_nrMovedSet.mpr hmz⟩
          rw [hone] at this
          exact hzx (mem_singleton.mp this)
        refine mem_union_left _ (mem_filter.mpr ⟨hQF, hone, ?_⟩)
        by_cases hd : Disjoint Q.support B₀
        · refine Or.inl (mem_candSet.mpr ⟨mem_excSet.mpr ⟨hQF, hnok⟩, fun ib hib hiB => ?_⟩)
          rcases hpull ib hib with h | h
          · exact absurd hiB (disjoint_left.mp hd (mem_support_of_fixed (b := ib.2) h))
          · exact h hiB
        · exact Or.inr hd
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := hδ x
    omega
  have hdc : ∑ x ∈ M, (E.filter fun Q => x ∈ Q.support).card =
      ∑ Q ∈ E, (Q.support ∩ M).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M) (t := E)
      (r := fun x Q => x ∈ Q.support)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine sum_congr rfl fun Q _ => ?_
    congr 1
    ext z
    simp [and_comm]
  have hsum : h * M.card ≤ (candSet F σ B₀ s₀).card + Δ * B₀.card + 3 * M.card +
      2 * M.card := by
    calc h * M.card = ∑ _x ∈ M, h := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ M, ((C x).card + (E.filter fun Q => x ∈ Q.support).card + 2) :=
          sum_le_sum hper
      _ = ∑ x ∈ M, (C x).card + ∑ Q ∈ E, (Q.support ∩ M).card + 2 * M.card := by
          rw [sum_add_distrib, sum_add_distrib, hdc, sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add hCcard (sum_inter_le H M hR)) _
  rw [Nat.sub_mul]
  omega

end Critical

end Cnf

end Redundancy
