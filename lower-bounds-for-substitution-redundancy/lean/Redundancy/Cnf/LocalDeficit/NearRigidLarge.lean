import Redundancy.Cnf.LocalDeficit.NearRigid
import Redundancy.Cnf.ExtensionOracle

/-!
# Near-rigidity for many moved variables

By averaging over corners, a signed map leaves at least the local deficit minus an eighth of the
mapped clauses as exceptional clauses. Used for Theorem 2.
-/

/-! ## The large case: averaging over corners

Let `σ` be a signed map with moved set `M`, and `w` any corner.

* If a clause `Q` meeting `M` falls over `σ(w)`, then `σ` does not kill `Q` and `w` falls under
  the pull-back `σ*Q` (`LitSubst.holds_pull`). So `Q` is exceptional, or its pull-back is
  consistent and contains a clause: `Q` is a **mapped clause** (`mapCl F σ`). A killed or
  tautological clause is never over `σ(w)`, whatever `w` is (`touchCov_le`). Decorations
  (variables sent to a far literal whose clauses are all killed or tautological) therefore cost
  nothing and are not counted.
* A mapped clause has a consistent pull-back of at least three literals, so at most `1/8` of the
  corners fall under it (`eight_mul_card_cover_le`). Summing over `w`
  (`eight_sum_touchCov_le`): `8 Σ_w #(clauses meeting M over σ(w)) ≤ 2^n (8 |excSet| + |mapCl|)`.
* `σ.apply` changes corners only on `M` (`localRecolor_apply`). The **local deficit**
  hypothesis (`LocalDeficit F γn γd T`): for every `M` with `|M| ≥ T` and every way `V` of
  recolouring corners on `M` only, on average over `w` at least `(γn/γd) |M|` clauses meeting `M`
  fall over `V w`. For `M` everything this is a MAX-SAT deficit of `γn/γd` per variable.
* **Headline** (`exc_large`): under `LocalDeficit`, every `σ` moving at least `T` variables has
  `8 γn |M| ≤ γd (8 |excSet F σ| + |mapCl F σ|)`. With `MapBound F μn μd T`
  (`μd |mapCl| ≤ μn |M|`, the hypergraph statement: few clauses meeting `M` are carried onto
  clauses) this is `(8 γn μd − γd μn) |M| ≤ 8 γd μd |excSet|` (`exc_large_of_mapBound`).

**Where the hypotheses come from.** -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Mapped clauses and covered clauses -/

/-- **Mapped clauses**: clauses meeting the moved set that are neither killed nor tautological,
and whose pull-back contains a clause. -/
noncomputable def mapCl (F : Finset (Pattern n)) (σ : LitSubst n) : Finset (Pattern n) := by
  classical exact F.filter fun Q => ¬ Disjoint Q.support (nrMovedSet σ) ∧ ¬ σ.Kills Q.fixed ∧
    ¬ Contra (σ.pull Q.fixed) ∧ ∃ Q' ∈ F, Q'.fixed ⊆ σ.pull Q.fixed

theorem mem_mapCl {F : Finset (Pattern n)} {σ : LitSubst n} {Q : Pattern n} :
    Q ∈ mapCl F σ ↔ Q ∈ F ∧ ¬ Disjoint Q.support (nrMovedSet σ) ∧ ¬ σ.Kills Q.fixed ∧
      ¬ Contra (σ.pull Q.fixed) ∧ ∃ Q' ∈ F, Q'.fixed ⊆ σ.pull Q.fixed := by
  classical
  simp [mapCl]

/-- `V` recolours corners on `M` only. -/
def LocalRecolor (M : Finset (Fin n)) (V : Vertex n → Vertex n) : Prop :=
  ∀ w i, i ∉ M → V w i = w i

theorem localRecolor_apply (σ : LitSubst n) : LocalRecolor (nrMovedSet σ) σ.apply := by
  intro w i hi
  have hσ : σ i = .inr (i, false) := by
    by_contra h
    exact hi (mem_nrMovedSet.mpr h)
  simp [LitSubst.apply, hσ, LitSubst.eval]

/-- The clauses meeting `M` that fall over the corner `v`. -/
def touchCov (F : Finset (Pattern n)) (M : Finset (Fin n)) (v : Vertex n) : ℕ :=
  (F.filter fun Q => ¬ Disjoint Q.support M ∧ Q.Covers v).card

/-- **The local deficit**: for every `M` with `|M| ≥ T` and every recolouring `V` on `M`, the
average over corners of `touchCov F M (V w)` is at least `(γn/γd) |M|`. -/
def LocalDeficit (F : Finset (Pattern n)) (γn γd T : ℕ) : Prop :=
  ∀ M : Finset (Fin n), T ≤ M.card → ∀ V : Vertex n → Vertex n, LocalRecolor M V →
    γn * M.card * 2 ^ n ≤ γd * ∑ w, touchCov F M (V w)

/-- **The hypergraph statement**: maps moving at least `T` variables have at most
`(μn/μd) |M|` mapped clauses. -/
def MapBound (F : Finset (Pattern n)) (μn μd T : ℕ) : Prop :=
  ∀ σ : LitSubst n, T ≤ (nrMovedSet σ).card → μd * (mapCl F σ).card ≤ μn * (nrMovedSet σ).card

/-- **Pointwise**: a clause meeting `M` over `σ(w)` is exceptional, or mapped with `w` under its
pull-back. -/
theorem touchCov_le (F : Finset (Pattern n)) (σ : LitSubst n) (w : Vertex n) :
    touchCov F (nrMovedSet σ) (σ.apply w) ≤ (excSet F σ).card +
      ((mapCl F σ).filter fun Q => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card := by
  classical
  unfold touchCov
  refine (card_le_card fun Q hQ => ?_).trans (card_union_le _ _)
  obtain ⟨hQF, hd, hcov⟩ := mem_filter.mp hQ
  obtain ⟨hK, hw⟩ := LitSubst.holds_pull (σ := σ) (s := Q.fixed) (v := w) hcov
  by_cases hok : ClauseOK F σ Q
  · rcases hok with hk | ⟨i, h1, h2⟩ | hmap
    · exact absurd hk hK
    · have a : w i = true := hw (i, true) h1
      have b : w i = false := hw (i, false) h2
      rw [a] at b
      cases b
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_mapCl.mpr ⟨hQF, hd, hK, ?_, hmap⟩, hw⟩)
      rintro ⟨i, h1, h2⟩
      have a : w i = true := hw (i, true) h1
      have b : w i = false := hw (i, false) h2
      rw [a] at b
      cases b
  · exact mem_union_left _ (mem_excSet.mpr ⟨hQF, hok⟩)

/-- **At most `1/8` of the corners lie under a consistent set of at least three settings.** -/
theorem eight_mul_card_cover_le {s : Finset (Fin n × Bool)} (hs : ¬ Contra s)
    (h3 : 3 ≤ s.card) :
    8 * (univ.filter fun w : Vertex n => ∀ jb ∈ s, w jb.1 = jb.2).card ≤ 2 ^ n := by
  set P := ofLits s hs
  have hv : (univ.filter fun w : Vertex n => ∀ jb ∈ s, w jb.1 = jb.2) = P.vertices := rfl
  rw [hv, P.card_vertices]
  unfold Pattern.kraft
  have hw : P.width = s.card := rfl
  have hle : P.width ≤ n := P.width_le
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Summing over corners.** -/
theorem eight_sum_touchCov_le {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (σ : LitSubst n) :
    8 * ∑ w, touchCov F (nrMovedSet σ) (σ.apply w) ≤
      2 ^ n * (8 * (excSet F σ).card + (mapCl F σ).card) := by
  classical
  have hmap : ∑ w : Vertex n, ((mapCl F σ).filter
      fun Q => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card =
      ∑ Q ∈ mapCl F σ, (univ.filter fun w : Vertex n => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card
          := by
    simp_rw [card_filter]
    rw [sum_comm]
  have hQ : ∀ Q ∈ mapCl F σ,
      8 * (univ.filter fun w : Vertex n => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card ≤ 2 ^ n := by
    intro Q hQ
    obtain ⟨-, -, -, hC, Q', hQ', hsub⟩ := mem_mapCl.mp hQ
    refine eight_mul_card_cover_le hC ?_
    have := card_le_card hsub
    rwa [fixed_card_eq (h3 Q' hQ')] at this
  calc 8 * ∑ w, touchCov F (nrMovedSet σ) (σ.apply w)
      ≤ 8 * ∑ w : Vertex n, ((excSet F σ).card +
          ((mapCl F σ).filter fun Q => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun w _ => touchCov_le F σ w)
    _ = 2 ^ n * (8 * (excSet F σ).card) + ∑ Q ∈ mapCl F σ,
          8 * (univ.filter fun w : Vertex n => ∀ jb ∈ σ.pull Q.fixed, w jb.1 = jb.2).card := by
        rw [sum_add_distrib, hmap, mul_add, mul_sum (s := mapCl F σ)]
        congr 1
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          smul_eq_mul]
        ring
    _ ≤ 2 ^ n * (8 * (excSet F σ).card) + ∑ _Q ∈ mapCl F σ, 2 ^ n :=
        Nat.add_le_add_left (sum_le_sum hQ) _
    _ = 2 ^ n * (8 * (excSet F σ).card + (mapCl F σ).card) := by
        rw [sum_const, smul_eq_mul]
        ring

/-! ### The large-case bound -/

/-- **The large case**: under the local deficit, every `σ` moving at least `T` variables has
`8 γn |M| ≤ γd (8 |excSet| + |mapCl|)`. -/
theorem exc_large {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3) {γn γd T : ℕ}
    (hD : LocalDeficit F γn γd T) (σ : LitSubst n) (hT : T ≤ (nrMovedSet σ).card) :
    8 * γn * (nrMovedSet σ).card ≤ γd * (8 * (excSet F σ).card + (mapCl F σ).card) := by
  have h1 := hD _ hT σ.apply (localRecolor_apply σ)
  have h2 := eight_sum_touchCov_le h3 σ
  have hpos : 0 < 2 ^ n := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 8 * γn * (nrMovedSet σ).card * 2 ^ n = 8 * (γn * (nrMovedSet σ).card * 2 ^ n) := by ring
    _ ≤ 8 * (γd * ∑ w, touchCov F (nrMovedSet σ) (σ.apply w)) := Nat.mul_le_mul_left _ h1
    _ = γd * (8 * ∑ w, touchCov F (nrMovedSet σ) (σ.apply w)) := by ring
    _ ≤ γd * (2 ^ n * (8 * (excSet F σ).card + (mapCl F σ).card)) := Nat.mul_le_mul_left _ h2
    _ = γd * (8 * (excSet F σ).card + (mapCl F σ).card) * 2 ^ n := by ring

/-- **The large case with the hypergraph statement**:
`(8 γn μd − γd μn) |M| ≤ 8 γd μd |excSet|`. -/
theorem exc_large_of_mapBound {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {γn γd μn μd T : ℕ} (hD : LocalDeficit F γn γd T) (hM : MapBound F μn μd T)
    (σ : LitSubst n) (hT : T ≤ (nrMovedSet σ).card) :
    (8 * γn * μd - γd * μn) * (nrMovedSet σ).card ≤ 8 * γd * μd * (excSet F σ).card := by
  have h1 := Nat.mul_le_mul_right μd (exc_large h3 hD σ hT)
  have h2 := Nat.mul_le_mul_left γd (hM σ hT)
  rw [Nat.sub_mul]
  have e1 : 8 * γn * μd * (nrMovedSet σ).card = 8 * γn * (nrMovedSet σ).card * μd := by ring
  have e2 : γd * (8 * (excSet F σ).card + (mapCl F σ).card) * μd =
      8 * γd * μd * (excSet F σ).card + γd * (μd * (mapCl F σ).card) := by ring
  have e3 : γd * μn * (nrMovedSet σ).card = γd * (μn * (nrMovedSet σ).card) := by ring
  omega

/-! ### One bridge condition -/

end Cnf

end Redundancy
