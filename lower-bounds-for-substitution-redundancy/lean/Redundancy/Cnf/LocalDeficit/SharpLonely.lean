import Redundancy.Cnf.LocalDeficit.NearRigidLonely

/-!
# Lonely clauses: the second moment

Every recolouring on a set of at most `t_max` variables covers on average a linear number of clauses
meeting the set, with a second moment in place of a product bound. Used for Theorem 2.
-/

/-! ## Lonely clauses, second moment

Fix `M`, `x ∈ M`, and equally large sets `L⁺`, `L⁻` of `m` lonely clauses
at `x` with the literal `(x, true)`, `(x, false)`. Write `a(w)`, `b(w)` for the number of
clauses of `L⁺`, `L⁻` whose two outside literals lie over the corner `w`.

* The outsides of the clauses through `x` are on pairwise disjoint variables (pair sparsity),
  so `Σ_w a = Σ_w b = m 2^{n−2}`, `Σ_w a b = m² 2^{n−4}` and
  `Σ_w a² = Σ_w b² = (m² + 3m) 2^{n−4}` (`sum_yL_ge`, `sum_yL_mul_ge`, `sum_yL_sq_le`).
* Pointwise `16 min(a, b) + a² + b² + 16 ≥ 8 a + 8 b + 2 a b`, i.e.
  `min(a, b) ≥ (a + b)/2 − ((a − b)² + 16)/16` (`min_poly`).
* Summing over `w` (`sum_min_ge_sharp`): `58 m 2^n ≤ 256 Σ_w min(a, b) + 256 · 2^n`.
  The product trick of gives `16 m 2^n ≤ 256 Σ_w min(a, b)`.
* **Headline** (`sum_touchCov_ge_lonely_sharp`): for `|M| ≤ t_max` and every recolouring `V`
  on `M`, `58 (h |M| − Σ_M δ − C |M|) 2^n ≤ 256 Σ_w touchCov F M (V w) + 256 |M| 2^n`.
* `localDeficit_of_lonely_sharp`: hence `LocalDeficit F γn γd T` restricted to
  `T ≤ |M| ≤ t_max` when `(256 γn + (58 C + 256) γd) T + 58 γd Σδ ≤ 58 γd h T`.

**Constants.** With `h = P` and `C = ⌈P/4⌉` the moderate range allows `γ ≈ 0.17 P − 1`, above
the value `P/12` of the whole variable set, so the moderate range no longer limits local deficit.
The
weight `c = 4` in `|d| ≤ (d² + c²)/(2c)` is fixed; `c ≈ √(3m/8)` would give `m/4 − 0.61 √m`,
the truth being `m/4 − 0.24 √m`. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-- **At most a `2^{−k}` fraction of the corners lie under `k` literals.** -/
theorem pow_mul_card_under_le (s : Finset (Fin n × Bool)) {k : ℕ} (hk : k ≤ s.card) :
    2 ^ k * ((univ : Finset (Vertex n)).filter fun w => Under s w).card ≤ 2 ^ n := by
  by_cases hs : Contra s
  · obtain ⟨i, h1, h2⟩ := hs
    have he : ((univ : Finset (Vertex n)).filter fun w => Under s w) = ∅ := by
      refine filter_eq_empty_iff.mpr fun w _ hw => ?_
      have a : w i = true := hw (i, true) h1
      have b : w i = false := hw (i, false) h2
      rw [a] at b
      cases b
    rw [he, card_empty, mul_zero]
    exact Nat.zero_le _
  · set P := ofLits s hs
    have hv : ((univ : Finset (Vertex n)).filter fun w => Under s w) = P.vertices := rfl
    rw [hv, P.card_vertices]
    unfold Pattern.kraft
    have hw : P.width = s.card := rfl
    have hle : P.width ≤ n := P.width_le
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **At least a quarter of the corners lie under two consistent literals.** -/
theorem card_under_ge_two {s : Finset (Fin n × Bool)} (hs : ¬ Contra s) (h2 : s.card ≤ 2) :
    2 ^ n ≤ 4 * ((univ : Finset (Vertex n)).filter fun w => Under s w).card := by
  set P := ofLits s hs
  have hv : ((univ : Finset (Vertex n)).filter fun w => Under s w) = P.vertices := rfl
  rw [hv, P.card_vertices]
  unfold Pattern.kraft
  have hw : P.width = s.card := rfl
  have hle : P.width ≤ n := P.width_le
  calc 2 ^ n = 2 ^ (P.width + (n - P.width)) := by congr 1; omega
    _ = 2 ^ P.width * 2 ^ (n - P.width) := pow_add _ _ _
    _ ≤ 2 ^ 2 * 2 ^ (n - P.width) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 4 * 2 ^ (n - P.width) := by norm_num

/-- The outside of a clause is consistent. -/
theorem not_contra_outL (Q : Pattern n) (x : Fin n) : ¬ Contra (outL Q x) := by
  rintro ⟨i, h1, h2⟩
  exact Q.consistent i ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1⟩

/-- The outside of a 3-clause through `x` has exactly two literals. -/
theorem card_outL_eq {Q : Pattern n} (h3 : Q.support.card = 3) {x : Fin n} {b : Bool}
    (hx : (x, b) ∈ Q.fixed) : (outL Q x).card = 2 := by
  refine le_antisymm (card_outL_le h3 hx) ?_
  have h1 : Q.fixed.erase (x, b) ⊆ outL Q x := by
    rintro ⟨i, c⟩ hib'
    obtain ⟨hne, hib⟩ := mem_erase.mp hib'
    refine mem_filter.mpr ⟨hib, fun h => hne ?_⟩
    simp only at h
    subst h
    have : c = b := by
      by_contra hcb
      cases c <;> cases b
      · exact hcb rfl
      · exact Q.consistent i ⟨hx, hib⟩
      · exact Q.consistent i ⟨hib, hx⟩
      · exact hcb rfl
    rw [this]
  have := card_le_card h1
  rw [card_erase_of_mem hx, fixed_card_eq h3] at this
  exact this

/-- **Two clauses through `x`** have outsides on four literals, under pair sparsity. -/
theorem card_outL_union {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    {x : Fin n} {b₁ b₂ : Bool} {Q₁ Q₂ : Pattern n} (hF1 : Q₁ ∈ F) (hF2 : Q₂ ∈ F)
    (hx1 : (x, b₁) ∈ Q₁.fixed) (hx2 : (x, b₂) ∈ Q₂.fixed) (hne : Q₁ ≠ Q₂) :
    (outL Q₁ x ∪ outL Q₂ x).card = 4 := by
  have hd : Disjoint (outL Q₁ x) (outL Q₂ x) := by
    refine disjoint_left.mpr fun ib h1 h2 => ?_
    obtain ⟨i, c⟩ := ib
    obtain ⟨hc, hix⟩ := mem_filter.mp h1
    obtain ⟨hc', -⟩ := mem_filter.mp h2
    have hsub : ({x, i} : Finset (Fin n)) ⊆ Q₁.support ∩ Q₂.support := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨(Pattern.mem_support_iff _ _).mpr ⟨b₁, hx1⟩,
          (Pattern.mem_support_iff _ _).mpr ⟨b₂, hx2⟩⟩
      · rw [mem_singleton.mp hz]
        exact mem_inter.mpr ⟨(Pattern.mem_support_iff _ _).mpr ⟨c, hc⟩,
          (Pattern.mem_support_iff _ _).mpr ⟨c, hc'⟩⟩
    have := card_le_card hsub
    rw [card_pair (Ne.symm hix)] at this
    have := hpair Q₁ hF1 Q₂ hF2 hne
    omega
  rw [card_union_of_disjoint hd, card_outL_eq (h3 Q₁ hF1) hx1, card_outL_eq (h3 Q₂ hF2) hx2]

/-- The clauses of `L` whose outside at `x` lies over `w`. -/
def yL (L : Finset (Pattern n)) (x : Fin n) (w : Vertex n) : ℕ :=
  (L.filter fun Q => Under (outL Q x) w).card

theorem yL_mono {L L' : Finset (Pattern n)} (h : L ⊆ L') (x : Fin n) (w : Vertex n) :
    yL L x w ≤ yL L' x w :=
  card_le_card (filter_subset_filter _ h)

/-- **First moment**: `|L| 2^n ≤ 4 Σ_w y_L(w)`. -/
theorem sum_yL_ge {L : Finset (Pattern n)} {x : Fin n}
    (h2 : ∀ Q ∈ L, (outL Q x).card ≤ 2) :
    L.card * 2 ^ n ≤ 4 * ∑ w : Vertex n, yL L x w := by
  have e : ∑ w : Vertex n, yL L x w =
      ∑ Q ∈ L, ((univ : Finset (Vertex n)).filter fun w => Under (outL Q x) w).card := by
    unfold yL
    simp_rw [card_filter]
    rw [sum_comm]
  rw [e, mul_sum]
  calc L.card * 2 ^ n = ∑ _Q ∈ L, 2 ^ n := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum fun Q hQ => card_under_ge_two (not_contra_outL Q x) (h2 Q hQ)

/-- **Mixed moment**: `|L₁| |L₂| 2^n ≤ 16 Σ_w y_{L₁}(w) y_{L₂}(w)` when the outsides of two
clauses, one from each set, are consistent with at most four literals. -/
theorem sum_yL_mul_ge {L₁ L₂ : Finset (Pattern n)} {x : Fin n} (hn : 4 ≤ n)
    (h : ∀ Q₁ ∈ L₁, ∀ Q₂ ∈ L₂, 2 ^ (n - 4) ≤ ((univ : Finset (Vertex n)).filter fun w =>
      Under (outL Q₁ x) w ∧ Under (outL Q₂ x) w).card) :
    L₁.card * L₂.card * 2 ^ n ≤ 16 * ∑ w : Vertex n, yL L₁ x w * yL L₂ x w := by
  classical
  have e : ∀ w, yL L₁ x w * yL L₂ x w =
      ((L₁ ×ˢ L₂).filter fun p => Under (outL p.1 x) w ∧ Under (outL p.2 x) w).card := by
    intro w
    unfold yL
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_product, mem_filter]
    tauto
  have h16 : 2 ^ n = 16 * 2 ^ (n - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  simp_rw [e, card_filter]
  rw [sum_comm, mul_sum]
  calc L₁.card * L₂.card * 2 ^ n = ∑ _p ∈ L₁ ×ˢ L₂, 16 * 2 ^ (n - 4) := by
        rw [sum_const, card_product, smul_eq_mul, h16]
    _ ≤ ∑ p ∈ L₁ ×ˢ L₂, 16 * ∑ w : Vertex n,
          if Under (outL p.1 x) w ∧ Under (outL p.2 x) w then 1 else 0 := by
        refine sum_le_sum fun p hp => Nat.mul_le_mul_left _ ?_
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        rw [← card_filter]
        exact h p.1 hp1 p.2 hp2

/-- **Second moment**: `16 Σ_w y_L(w)² ≤ (|L|² + 3 |L|) 2^n` when each outside has two literals
and two distinct clauses have four outside literals. -/
theorem sum_yL_sq_le {L : Finset (Pattern n)} {x : Fin n}
    (h2 : ∀ Q ∈ L, 2 ≤ (outL Q x).card)
    (h4 : ∀ Q₁ ∈ L, ∀ Q₂ ∈ L, Q₁ ≠ Q₂ → 4 ≤ (outL Q₁ x ∪ outL Q₂ x).card) :
    16 * ∑ w : Vertex n, yL L x w * yL L x w ≤ (L.card * L.card + 3 * L.card) * 2 ^ n := by
  classical
  have e : ∀ w, yL L x w * yL L x w =
      ((L ×ˢ L).filter fun p => Under (outL p.1 x) w ∧ Under (outL p.2 x) w).card := by
    intro w
    unfold yL
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_product, mem_filter]
    tauto
  have hpt : ∀ Q₁ ∈ L, ∀ Q₂ ∈ L, 16 * ((univ : Finset (Vertex n)).filter fun w =>
      Under (outL Q₁ x) w ∧ Under (outL Q₂ x) w).card ≤
      2 ^ n + if Q₁ = Q₂ then 3 * 2 ^ n else 0 := by
    intro Q₁ h1 Q₂ h2'
    have hu : ((univ : Finset (Vertex n)).filter fun w =>
        Under (outL Q₁ x) w ∧ Under (outL Q₂ x) w) =
        (univ : Finset (Vertex n)).filter fun w => Under (outL Q₁ x ∪ outL Q₂ x) w := by
      refine filter_congr fun w _ => ?_
      unfold Under
      simp only [mem_union]
      constructor
      · rintro ⟨ha, hb⟩ ib (hib | hib)
        · exact ha ib hib
        · exact hb ib hib
      · intro hab
        exact ⟨fun ib hib => hab ib (Or.inl hib), fun ib hib => hab ib (Or.inr hib)⟩
    rw [hu]
    by_cases hQ : Q₁ = Q₂
    · rw [if_pos hQ]
      have hc : 2 ≤ (outL Q₁ x ∪ outL Q₂ x).card :=
        (h2 Q₁ h1).trans (card_le_card subset_union_left)
      have := pow_mul_card_under_le (outL Q₁ x ∪ outL Q₂ x) hc
      omega
    · rw [if_neg hQ]
      have := pow_mul_card_under_le (outL Q₁ x ∪ outL Q₂ x) (h4 Q₁ h1 Q₂ h2' hQ)
      omega
  simp_rw [e, card_filter]
  rw [sum_comm, mul_sum, sum_product]
  calc ∑ Q₁ ∈ L, ∑ Q₂ ∈ L, 16 * ∑ w : Vertex n,
        (if Under (outL Q₁ x) w ∧ Under (outL Q₂ x) w then 1 else 0)
      ≤ ∑ Q₁ ∈ L, ∑ Q₂ ∈ L, (2 ^ n + if Q₁ = Q₂ then 3 * 2 ^ n else 0) := by
        refine sum_le_sum fun Q₁ h1 => sum_le_sum fun Q₂ h2' => ?_
        rw [← card_filter]
        exact hpt Q₁ h1 Q₂ h2'
    _ = ∑ Q₁ ∈ L, (L.card * 2 ^ n + 3 * 2 ^ n) := by
        refine sum_congr rfl fun Q₁ h1 => ?_
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, if_pos h1]
    _ = (L.card * L.card + 3 * L.card) * 2 ^ n := by
        rw [sum_const, smul_eq_mul]; ring

/-- `min(a, b) ≥ (a + b)/2 − ((a − b)² + 16)/16`, without subtraction. -/
theorem min_poly (a b : ℕ) : 8 * a + 8 * b + 2 * (a * b) ≤ 16 * min a b + a * a + b * b + 16 := by
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left h]
    zify
    nlinarith [sq_nonneg ((d : ℤ) - 4)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right h]
    zify
    nlinarith [sq_nonneg ((d : ℤ) - 4)]

/-- **Per variable, second moment**: for `m ≤ |L_true|, |L_false|`,
`58 m 2^n ≤ 256 Σ_w min(Y_true, Y_false) + 256 · 2^n`. -/
theorem sum_min_ge_sharp {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1) (hn : 4 ≤ n)
    (M : Finset (Fin n)) (x : Fin n) {m : ℕ} (hm1 : m ≤ (lonelyB F M x true).card)
    (hm2 : m ≤ (lonelyB F M x false).card) :
    58 * m * 2 ^ n ≤ 256 * ∑ w : Vertex n, min (yB F M x true w) (yB F M x false w) +
      256 * 2 ^ n := by
  classical
  obtain ⟨Lt, hLt, hct⟩ := exists_subset_card_eq hm1
  obtain ⟨Lf, hLf, hcf⟩ := exists_subset_card_eq hm2
  have mem : ∀ {b : Bool} {L : Finset (Pattern n)}, L ⊆ lonelyB F M x b → ∀ Q ∈ L,
      Q ∈ F ∧ (x, b) ∈ Q.fixed := by
    intro b L hL Q hQ
    obtain ⟨hQF, hxb, -⟩ := mem_filter.mp (hL hQ)
    exact ⟨hQF, hxb⟩
  -- first moments
  have s1 : m * 2 ^ n ≤ 4 * ∑ w : Vertex n, yL Lt x w := by
    rw [← hct]
    exact sum_yL_ge fun Q hQ => (card_outL_eq (h3 Q (mem hLt Q hQ).1) (mem hLt Q hQ).2).le
  have s2 : m * 2 ^ n ≤ 4 * ∑ w : Vertex n, yL Lf x w := by
    rw [← hcf]
    exact sum_yL_ge fun Q hQ => (card_outL_eq (h3 Q (mem hLf Q hQ).1) (mem hLf Q hQ).2).le
  -- mixed moment
  have s3 : m * m * 2 ^ n ≤ 16 * ∑ w : Vertex n, yL Lt x w * yL Lf x w := by
    have := sum_yL_mul_ge (L₁ := Lt) (L₂ := Lf) (x := x) hn fun Q₁ h1 Q₂ h2 =>
      card_cover_two_ge h3 hpair (hLt h1) (hLf h2)
    rwa [hct, hcf] at this
  -- second moments
  have sq : ∀ {b : Bool} {L : Finset (Pattern n)}, L ⊆ lonelyB F M x b → L.card = m →
      16 * ∑ w : Vertex n, yL L x w * yL L x w ≤ (m * m + 3 * m) * 2 ^ n := by
    intro b L hL hc
    rw [← hc]
    refine sum_yL_sq_le (fun Q hQ => (card_outL_eq (h3 Q (mem hL Q hQ).1) (mem hL Q hQ).2).ge)
      fun Q₁ h1 Q₂ h2 hne => ?_
    exact (card_outL_union h3 hpair (mem hL Q₁ h1).1 (mem hL Q₂ h2).1 (mem hL Q₁ h1).2
      (mem hL Q₂ h2).2 hne).ge
  have s4 := sq hLt hct
  have s5 := sq hLf hcf
  -- pointwise
  have hpt : ∑ w : Vertex n, (8 * yL Lt x w + 8 * yL Lf x w + 2 * (yL Lt x w * yL Lf x w)) ≤
      ∑ w : Vertex n, (16 * min (yB F M x true w) (yB F M x false w) + yL Lt x w * yL Lt x w +
        yL Lf x w * yL Lf x w + 16) := by
    refine sum_le_sum fun w _ => (min_poly _ _).trans ?_
    have : min (yL Lt x w) (yL Lf x w) ≤ min (yB F M x true w) (yB F M x false w) :=
      min_le_min (yL_mono hLt x w) (yL_mono hLf x w)
    omega
  have hcard : ∑ _w : Vertex n, 16 = 16 * 2 ^ n := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  simp only [sum_add_distrib, ← mul_sum] at hpt
  rw [hcard] at hpt
  nlinarith [s1, s2, s3, s4, s5, hpt]

/-- **The deterministic local deficit, second-moment form.** For `|M| ≤ t_max` and every
recolouring on `M`: `58 (h |M| − Σ_M δ − C |M|) 2^n ≤ 256 Σ_w touchCov F M (V w) + 256 |M| 2^n`. -/
theorem sum_touchCov_ge_lonely_sharp {F : Finset (Pattern n)} {h C tmax : ℕ} {δ : Fin n → ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    (hbal : ∀ (x : Fin n) (b : Bool), h ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card + δ x)
    (hocc : OccSparse F C tmax) (hn : 4 ≤ n) {M : Finset (Fin n)} (hM : M.card ≤ tmax)
    {V : Vertex n → Vertex n} (hV : LocalRecolor M V) :
    58 * (h * M.card - ∑ x ∈ M, δ x - C * M.card) * 2 ^ n ≤
      256 * ∑ w, touchCov F M (V w) + 256 * M.card * 2 ^ n := by
  classical
  set E := F.filter (fun Q => 2 ≤ (Q.support ∩ M).card) with hE
  set mm : Fin n → ℕ := fun x => min (lonelyB F M x true).card (lonelyB F M x false).card
  have hax : ∀ x ∈ M, h ≤ mm x + (E.filter fun Q => x ∈ Q.support).card + δ x := by
    intro x hx
    have e : (F.filter fun Q => x ∈ Q.support ∧ 2 ≤ (Q.support ∩ M).card) =
        E.filter fun Q => x ∈ Q.support := by
      ext Q; simp only [hE, mem_filter]; tauto
    have h1 := card_lonely_ge hbal M hx true
    have h2 := card_lonely_ge hbal M hx false
    rw [e] at h1 h2
    simp only [mm]
    rcases le_total (lonelyB F M x true).card (lonelyB F M x false).card with hh | hh
    · rw [min_eq_left hh]; exact h1
    · rw [min_eq_right hh]; exact h2
  have hdc : ∑ x ∈ M, (E.filter fun Q => x ∈ Q.support).card = ∑ Q ∈ E, (Q.support ∩ M).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M) (t := E)
      (r := fun x Q => x ∈ Q.support)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine sum_congr rfl fun Q _ => ?_
    congr 1; ext z; simp [and_comm]
  have hsumL : h * M.card ≤ ∑ x ∈ M, mm x + C * M.card + ∑ x ∈ M, δ x := by
    calc h * M.card = ∑ _x ∈ M, h := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ M, (mm x + (E.filter fun Q => x ∈ Q.support).card + δ x) := sum_le_sum hax
      _ = ∑ x ∈ M, mm x + ∑ Q ∈ E, (Q.support ∩ M).card + ∑ x ∈ M, δ x := by
          rw [sum_add_distrib, sum_add_distrib, hdc]
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left (hocc M hM) _) _
  have hmain : 58 * (∑ x ∈ M, mm x) * 2 ^ n ≤
      256 * ∑ w, touchCov F M (V w) + 256 * M.card * 2 ^ n := by
    calc 58 * (∑ x ∈ M, mm x) * 2 ^ n = ∑ x ∈ M, 58 * mm x * 2 ^ n := by
          rw [mul_sum, sum_mul]
      _ ≤ ∑ x ∈ M, (256 * ∑ w : Vertex n, min (yB F M x true w) (yB F M x false w) +
            256 * 2 ^ n) :=
          sum_le_sum fun x _ => sum_min_ge_sharp h3 hpair hn M x (min_le_left _ _)
            (min_le_right _ _)
      _ = 256 * ∑ w : Vertex n, ∑ x ∈ M, min (yB F M x true w) (yB F M x false w) +
            256 * M.card * 2 ^ n := by
          rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, smul_eq_mul]; ring
      _ ≤ 256 * ∑ w, touchCov F M (V w) + 256 * M.card * 2 ^ n :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _
            (sum_le_sum fun w _ => sum_min_le_touchCov F M V hV w)) _
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) hmain
  omega

/-- **`LocalDeficit` with `γ ≈ 0.2266 (h − C) − 1` for moderate sets**, deterministically. -/
theorem localDeficit_of_lonely_sharp {F : Finset (Pattern n)} {h C tmax T γn γd : ℕ}
    {δ : Fin n → ℕ} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    (hbal : ∀ (x : Fin n) (b : Bool), h ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card + δ x)
    (hocc : OccSparse F C tmax) (hn : 4 ≤ n)
    (hh : 256 * γn + (58 * C + 256) * γd ≤ 58 * γd * h)
    (hT : (256 * γn + (58 * C + 256) * γd) * T + 58 * γd * ∑ x, δ x ≤ 58 * γd * h * T) :
    ∀ M : Finset (Fin n), T ≤ M.card → M.card ≤ tmax → ∀ V : Vertex n → Vertex n,
      LocalRecolor M V → γn * M.card * 2 ^ n ≤ γd * ∑ w, touchCov F M (V w) := by
  intro M hTM hM V hV
  have h1 := sum_touchCov_ge_lonely_sharp h3 hpair hbal hocc hn hM hV
  have hδ : ∑ x ∈ M, δ x ≤ ∑ x, δ x := sum_le_sum_of_subset (subset_univ _)
  set t := M.card
  set S := ∑ x ∈ M, δ x
  -- `(256 γn + 256 γd) t ≤ 58 γd (h t − S − C t)`
  have hgap : 256 * γn * t + 256 * γd * t ≤ 58 * γd * (h * t - S - C * t) := by
    have key : ∀ A B T t : ℕ, A ≤ B → T ≤ t → A * t + B * T ≤ B * t + A * T := by
      intro A B T t h1 h2
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
      nlinarith [Nat.zero_le (e * d)]
    have k1 : (256 * γn + (58 * C + 256) * γd) * t + 58 * γd * S ≤ 58 * γd * h * t := by
      have hS : 58 * γd * S ≤ 58 * γd * ∑ x, δ x := Nat.mul_le_mul_left _ hδ
      have := key _ _ _ _ hh hTM
      linarith
    have k2 : 58 * γd * (h * t - S - C * t) = 58 * γd * h * t - 58 * γd * S - 58 * γd * C * t := by
      rw [Nat.mul_sub, Nat.mul_sub]; ring_nf
    rw [k2]
    have k3 : (256 * γn + (58 * C + 256) * γd) * t =
        256 * γn * t + 256 * γd * t + 58 * γd * C * t := by ring
    omega
  have hpos : 0 < 256 := by norm_num
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have h2 := Nat.mul_le_mul_left γd h1
  have h3' := Nat.mul_le_mul_right (2 ^ n) hgap
  nlinarith [h2, h3']

end Cnf

end Redundancy
