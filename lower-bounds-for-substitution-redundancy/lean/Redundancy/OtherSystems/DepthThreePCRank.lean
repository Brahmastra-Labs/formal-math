import Redundancy.OtherSystems.DepthThreePC

/-!
# Rank of the expansion operators

Fixed monomials, sets of variables at pairwise distance four, and the semantic `ΣΠΣ`-PC size bound
for CNF formulas of bounded occurrence. Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Rank of the expansion operators

The Alekhnovich–Razborov operator `arR` of and its grouped version
`gR` of are pseudo-reduction operators in the sense of = R (x R p)` proved inside
`Params.not_cornerRefutes`, re-derived here). A monomial `x_S` whose support `Sup S` is empty
is fixed by the operator (`arR_fixed`, `gR_fixed`), and fixed monomials are independent, so
their number bounds the rank from below (`card_le_rank`).

* : for a symmetric reflexive family of balls of size `≤ b` on `N` points, the sets of
  `k` points no two of which lie in a common ball number at least `∏_{i<k} (N - i b) / k!`
  (`prod_le_card_spread`; choose the points one at a time).
* : in a CNF whose clauses read at least two switches and in which every
  nonempty set of at most `s` clauses has `|Γ| < 2 |∂Γ|`, a set `S` of switches at pairwise
  distance at least four in the primal graph has `Sup S = ∅` (`sup_eq_empty_of_spread`).
* : **`cnf_sps_bound`**: under the hypotheses of clause width `≤ w`, occurrence
  `≤ d`, and `3 (k + r) ≤ D`, every semantic `ΣΠΣ`-PC refutation `π` has
  `∏_{i<k} (n - i (1 + d w)³) ≤ 2 S(π) (n - r)^k`; `two_pow_le_of_spread` turns this into
  `2^{⌊k/c⌋} ≤ 2 S(π)` when `r ≥ ((1 + d w)³ + 1) k` and `n - r ≤ c k`.

**Not claimed.** The union-bound estimate (their Theorem 5.4) is not formalized; the ball size
`(1 + d w)³` is crude. -/

namespace Redundancy

namespace DepthThreePC

open Finset ARLowerBound DRATNonlin Module DegreeSize PRRank SolverCertificates PolyCalc

variable {n : ℕ}

/-! ### The expansion operators are pseudo-reduction operators -/

section Ops

variable {K : Type*} [Field K]

theorem red_bot (f : Vertex n → K) : red (⊥ : Submodule K (Vertex n → K)) f = f := by
  have h := sub_red_mem (⊥ : Submodule K (Vertex n → K)) f
  rw [Submodule.mem_bot, sub_eq_zero] at h
  exact h.symm

/-- **Fixed monomials bound the rank.** -/
theorem card_le_rank {gens : Set (Vertex n → K)} {B : ℕ}
    (ρ : PseudoRed K gens B (Vertex n → K)) {k : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (hk : ∀ S ∈ 𝒜, S.card ≤ k) (hfix : ∀ S ∈ 𝒜, ρ.R (mono K S) = mono K S) :
    𝒜.card ≤ ρ.rank k := by
  rw [← finrank_span_mono (K := K) 𝒜]
  unfold PseudoRed.rank
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨mono K S, mono_mem_degSub (hk S (Finset.mem_coe.mp hS)), hfix S (Finset.mem_coe.mp hS)⟩

section AR

variable {F : Finset (Pattern n)} {s k m w D : ℕ}

/-- A monomial with empty support is fixed by the Alekhnovich–Razborov operator. -/
theorem arR_fixed {S : Finset (Fin n)} (h : Sup F s S = ∅) :
    arR K F s (mono K S) = mono K S := by
  rw [arR_mono, h, ideal_empty, red_bot]

theorem arR_mul_mono (h : Params F s k m w D) (i : Fin n) {S : Finset (Fin n)}
    (hS : S.card + 1 ≤ D) :
    arR K F s ((fun v : Vertex n => cubePoint K v i) * mono K S) =
      arR K F s ((fun v : Vertex n => cubePoint K v i) * arR K F s (mono K S)) := by
  classical
  set xi : Vertex n → K := fun v => cubePoint K v i with hxi
  have e1 : ∀ T : Finset (Fin n), xi * mono K T = mono K (insert i T) :=
    fun T => mono_insert i T
  have hBc : (insert i S).card ≤ D := by
    have := Finset.card_insert_le i S
    omega
  have hmono : Sup F s S ⊆ Sup F s (insert i S) := Sup_mono (Finset.subset_insert i S)
  have hg : arR K F s (mono K S) ∈ monoSpan K (fun T => T ⊆ S ∪ vars (Sup F s S)) := by
    rw [arR_mono]
    exact monoSpan_mono (fun T hT => hT.2) (red_mem_of_vars (K := K) (Γ := Sup F s S)
      (W := S ∪ vars (Sup F s S)) Finset.subset_union_right
      (mono_mem_monoSpan Finset.subset_union_left))
  have hxg : xi * arR K F s (mono K S) ∈
      monoSpan K (fun T => T ⊆ insert i S ∪ vars (Sup F s (insert i S))) := by
    refine map_mem_monoSpan (LinearMap.mulLeft K xi) (fun T hT => ?_) hg
    rw [LinearMap.mulLeft_apply, e1]
    exact mono_mem_monoSpan (Finset.insert_subset
      (Finset.mem_union_left _ (Finset.mem_insert_self i S))
      (hT.trans (Finset.union_subset_union (Finset.subset_insert i S) (vars_mono hmono))))
  have hdiff : xi * mono K S - xi * arR K F s (mono K S) ∈
      ideal K (Sup F s (insert i S)) := by
    rw [← mul_sub, arR_mono]
    exact mul_mem_ideal xi (ideal_mono hmono (sub_red_mem _ _))
  rw [h.arR_eq_red hBc hxg, ← red_congr hdiff, e1, arR_mono]

/-- **`R (x p) = R (x R p)`** for `p` of degree `< D`. -/
theorem arR_mul (h : Params F s k m w D) (i : Fin n) {f : Vertex n → K} {a : ℕ}
    (hf : DegLE K a f) (ha : a + 1 ≤ D) :
    arR K F s ((fun v : Vertex n => cubePoint K v i) * f) =
      arR K F s ((fun v : Vertex n => cubePoint K v i) * arR K F s f) :=
  eq_on_monoSpan ((arR K F s).comp (LinearMap.mulLeft K fun v : Vertex n => cubePoint K v i))
    (((arR K F s).comp (LinearMap.mulLeft K fun v : Vertex n => cubePoint K v i)).comp
      (arR K F s))
    (fun S (hS : S.card ≤ a) => arR_mul_mono h i (by omega)) (degLE_iff_mem_degSub.mp hf)

/-- The operator kills the clauses. -/
theorem arR_lits (h : Params F s k m w D) (hwD : w ≤ D) {Q : Pattern n} (hQ : Q ∈ F) :
    arR K F s (lits K Q.fixed) = 0 := by
  classical
  have hQc : Q.support.card ≤ D := (h.hw Q hQ).trans hwD
  have hmem : lits K Q.fixed ∈ monoSpan K (fun T => T ⊆ Q.support) :=
    mem_monoSpan_of_zeroOut fun v => by
      unfold lits
      exact if_congr (covers_zeroOut (Finset.Subset.refl _) v) rfl rfl
  rw [h.arR_eq_red hQc
    (monoSpan_mono (fun T hT => hT.trans Finset.subset_union_left) hmem)]
  have hsupd : ARLowerBound.Supd F s Q.support {Q} := by
    refine ⟨Finset.singleton_subset_iff.mpr hQ, by simpa using h.hs1, fun x hx => ?_⟩
    obtain ⟨a, ha, hxa, -⟩ := mem_bdry.mp hx
    rwa [Finset.mem_singleton.mp ha] at hxa
  exact red_eq_zero (lits_mem_ideal (hsupd.subset_Sup (Finset.mem_singleton_self Q)))

/-- **The Alekhnovich–Razborov operator is a degree-`D` pseudo-reduction operator** for the
clause indicators. -/
noncomputable def arPseudoRed (K : Type*) [Field K] (h : Params F s k m w D) (hwD : w ≤ D) :
    PseudoRed K (faceAx K F) D (Vertex n → K) where
  R := arR K F s
  gen := by
    rintro g ⟨Q, hQ, rfl⟩ -
    exact arR_lits h hwD hQ
  mul := fun i f a hf ha h0 => by
    rw [arR_mul h i hf ha, h0, mul_zero, map_zero]

end AR

end Ops

/-! ### Sets of points no two in a common ball -/

section Spread

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- No point of `S` is in the ball of another. -/
def Spread (ball : α → Finset α) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ ball x

open Classical in
/-- The spread sets of size `k`. -/
noncomputable def spreadSets (ball : α → Finset α) (k : ℕ) : Finset (Finset α) :=
  (Finset.powersetCard k Finset.univ).filter (Spread ball)

omit [DecidableEq α] in
open Classical in
theorem mem_spreadSets {ball : α → Finset α} {k : ℕ} {S : Finset α} :
    S ∈ spreadSets ball k ↔ S.card = k ∧ Spread ball S := by
  unfold spreadSets
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.1⟩, h.2⟩⟩

omit [Fintype α] in
theorem spread_insert {ball : α → Finset α} (hsymm : ∀ x y, y ∈ ball x → x ∈ ball y)
    {S : Finset α} {y : α} (hS : Spread ball S) (hy : y ∉ S.biUnion ball) :
    Spread ball (insert y S) := by
  intro a ha c hc hac hcb
  rcases Finset.mem_insert.mp ha with rfl | haS
  · rcases Finset.mem_insert.mp hc with rfl | hcS
    · exact hac rfl
    · exact hy (Finset.mem_biUnion.mpr ⟨c, hcS, hsymm _ _ hcb⟩)
  · rcases Finset.mem_insert.mp hc with rfl | hcS
    · exact hy (Finset.mem_biUnion.mpr ⟨a, haS, hcb⟩)
    · exact hS a haS c hcS hac hcb

/-- One more point: each spread `k`-set extends in at least `N - k b` ways, and each spread
`(k+1)`-set arises at most `k + 1` times. -/
theorem card_spread_step {ball : α → Finset α} {b : ℕ}
    (hsymm : ∀ x y, y ∈ ball x → x ∈ ball y) (hself : ∀ x, x ∈ ball x)
    (hb : ∀ x, (ball x).card ≤ b) (k : ℕ) :
    (spreadSets ball k).card * (Fintype.card α - k * b) ≤
      (spreadSets ball (k + 1)).card * (k + 1) := by
  classical
  set A : Finset (Σ _ : Finset α, α) :=
    (spreadSets ball k).sigma fun S => Finset.univ \ S.biUnion ball with hA
  set Bs : Finset (Σ _ : Finset α, α) := (spreadSets ball (k + 1)).sigma fun T => T with hBs
  have hAcard : (spreadSets ball k).card * (Fintype.card α - k * b) ≤ A.card := by
    rw [hA, Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun S hS => ?_
    have hSk := (mem_spreadSets.mp hS).1
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl]
    have := Finset.card_biUnion_le_card_mul S ball b fun x _ => hb x
    rw [hSk] at this
    omega
  have hBcard : Bs.card = (spreadSets ball (k + 1)).card * (k + 1) := by
    rw [hBs, Finset.card_sigma, Finset.sum_congr rfl fun T hT => (mem_spreadSets.mp hT).1,
      Finset.sum_const, smul_eq_mul]
  rw [← hBcard]
  refine hAcard.trans (Finset.card_le_card_of_injOn
    (fun p => (⟨insert p.2 p.1, p.2⟩ : Σ _ : Finset α, α)) ?_ ?_)
  · rintro ⟨S, y⟩ hp
    rw [Finset.mem_coe, hA, Finset.mem_sigma] at hp
    obtain ⟨hS, hy⟩ := hp
    have hy' : y ∉ S.biUnion ball := (Finset.mem_sdiff.mp hy).2
    have hyS : y ∉ S := fun hyS => hy' (Finset.mem_biUnion.mpr ⟨y, hyS, hself y⟩)
    obtain ⟨hSk, hSs⟩ := mem_spreadSets.mp hS
    rw [Finset.mem_coe, hBs, Finset.mem_sigma]
    exact ⟨mem_spreadSets.mpr ⟨by rw [Finset.card_insert_of_notMem hyS, hSk],
      spread_insert hsymm hSs hy'⟩, Finset.mem_insert_self y S⟩
  · rintro ⟨S, y⟩ hp ⟨S', y'⟩ hp' heq
    rw [Finset.mem_coe, hA, Finset.mem_sigma] at hp hp'
    have hyS : y ∉ S := fun hyS =>
      (Finset.mem_sdiff.mp hp.2).2 (Finset.mem_biUnion.mpr ⟨y, hyS, hself y⟩)
    have hyS' : y' ∉ S' := fun hyS =>
      (Finset.mem_sdiff.mp hp'.2).2 (Finset.mem_biUnion.mpr ⟨y', hyS, hself y'⟩)
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨h1, rfl⟩ := heq
    have : S = S' := by
      rw [← Finset.erase_insert hyS, h1, Finset.erase_insert hyS']
    rw [this]

/-- **Counting spread sets**: `∏_{i<k} (N - i b) ≤ k! · #{spread k-sets}`. -/
theorem prod_le_card_spread {ball : α → Finset α} {b : ℕ}
    (hsymm : ∀ x y, y ∈ ball x → x ∈ ball y) (hself : ∀ x, x ∈ ball x)
    (hb : ∀ x, (ball x).card ≤ b) (k : ℕ) :
    ∏ i ∈ Finset.range k, (Fintype.card α - i * b) ≤
      (spreadSets ball k).card * k.factorial := by
  induction k with
  | zero =>
    have h0 : (∅ : Finset α) ∈ spreadSets ball 0 :=
      mem_spreadSets.mpr ⟨Finset.card_empty, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    have := Finset.card_pos.mpr ⟨∅, h0⟩
    simpa using this
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    have h1 := card_spread_step hsymm hself hb k
    calc (∏ i ∈ Finset.range k, (Fintype.card α - i * b)) * (Fintype.card α - k * b)
        ≤ (spreadSets ball k).card * k.factorial * (Fintype.card α - k * b) :=
          Nat.mul_le_mul_right _ ih
      _ = (spreadSets ball k).card * (Fintype.card α - k * b) * k.factorial := by ring
      _ ≤ (spreadSets ball (k + 1)).card * (k + 1) * k.factorial :=
          Nat.mul_le_mul_right _ h1
      _ = (spreadSets ball (k + 1)).card * ((k + 1) * k.factorial) := by ring

end Spread

/-! ### Distance four in the primal graph (Lemma 5.5) -/

section Primal

variable (F : Finset (Pattern n))

/-- The closed neighbourhood of a variable in the primal graph: the variables sharing a clause
with it. -/
def nb (x : Fin n) : Finset (Fin n) :=
  insert x ((F.filter fun Q => x ∈ Q.support).biUnion Pattern.support)

variable {F}

theorem mem_nb {x y : Fin n} :
    y ∈ nb F x ↔ y = x ∨ ∃ Q ∈ F, x ∈ Q.support ∧ y ∈ Q.support := by
  unfold nb
  rw [Finset.mem_insert, Finset.mem_biUnion]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hy⟩
    exact ⟨Q, (Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2, hy⟩
  · rintro ⟨Q, hQ, hx, hy⟩
    exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, hx⟩, hy⟩

theorem self_mem_nb (x : Fin n) : x ∈ nb F x := mem_nb.mpr (Or.inl rfl)

theorem nb_symm {x y : Fin n} (h : y ∈ nb F x) : x ∈ nb F y := by
  rcases mem_nb.mp h with rfl | ⟨Q, hQ, hx, hy⟩
  · exact self_mem_nb _
  · exact mem_nb.mpr (Or.inr ⟨Q, hQ, hy, hx⟩)

theorem card_nb_le {w d : ℕ} (hw : ∀ Q ∈ F, Q.support.card ≤ w)
    (hd : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ d) (x : Fin n) :
    (nb F x).card ≤ 1 + d * w := by
  unfold nb
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_biUnion_le_card_mul (F.filter fun Q => x ∈ Q.support) Pattern.support w
    fun Q hQ => hw Q (Finset.mem_filter.mp hQ).1
  have h2 : (F.filter fun Q => x ∈ Q.support).card * w ≤ d * w :=
    Nat.mul_le_mul_right w (hd x)
  omega

variable (F)

/-- The ball of radius three in the primal graph. -/
def ball3 (x : Fin n) : Finset (Fin n) :=
  (nb F x).biUnion fun z => (nb F z).biUnion (nb F)

variable {F}

theorem mem_ball3 {x y : Fin n} :
    y ∈ ball3 F x ↔ ∃ z ∈ nb F x, ∃ z' ∈ nb F z, y ∈ nb F z' := by
  unfold ball3
  simp only [Finset.mem_biUnion]

theorem self_mem_ball3 (x : Fin n) : x ∈ ball3 F x :=
  mem_ball3.mpr ⟨x, self_mem_nb x, x, self_mem_nb x, self_mem_nb x⟩

theorem ball3_symm (x y : Fin n) (h : y ∈ ball3 F x) : x ∈ ball3 F y := by
  obtain ⟨z, hz, z', hz', hy⟩ := mem_ball3.mp h
  exact mem_ball3.mpr ⟨z', nb_symm hy, z, nb_symm hz', nb_symm hz⟩

theorem nb_subset_ball3 {x y : Fin n} (h : y ∈ nb F x) : y ∈ ball3 F x :=
  mem_ball3.mpr ⟨x, self_mem_nb x, x, self_mem_nb x, h⟩

theorem card_ball3_le {w d : ℕ} (hw : ∀ Q ∈ F, Q.support.card ≤ w)
    (hd : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ d) (x : Fin n) :
    (ball3 F x).card ≤ (1 + d * w) ^ 3 := by
  unfold ball3
  have h2 : ∀ z, ((nb F z).biUnion (nb F)).card ≤ (1 + d * w) * (1 + d * w) := fun z =>
    (Finset.card_biUnion_le_card_mul _ _ _ fun y _ => card_nb_le hw hd y).trans
      (Nat.mul_le_mul_right _ (card_nb_le hw hd z))
  calc ((nb F x).biUnion fun z => (nb F z).biUnion (nb F)).card
      ≤ (nb F x).card * ((1 + d * w) * (1 + d * w)) :=
        Finset.card_biUnion_le_card_mul _ _ _ fun z _ => h2 z
    _ ≤ (1 + d * w) * ((1 + d * w) * (1 + d * w)) := Nat.mul_le_mul_right _ (card_nb_le hw hd x)
    _ = (1 + d * w) ^ 3 := by ring

/-- **Variables at pairwise distance four have empty support** (TR26-316, Lemma 5.5). If every
clause reads at least two variables and every nonempty set `Γ` of at most `s` clauses has
`|Γ| < 2 |∂Γ|`, then no nonempty such `Γ` has its boundary inside a spread set `S`. -/
theorem sup_eq_empty_of_spread {s : ℕ} (h2 : ∀ Q ∈ F, 2 ≤ Q.support.card)
    (hexp : ∀ Γ ⊆ F, Γ.Nonempty → Γ.card ≤ s → Γ.card < 2 * (bdry Γ).card)
    {S : Finset (Fin n)} (hS : Spread (ball3 F) S) : Sup F s S = ∅ := by
  classical
  have key : ∀ Γ ⊆ F, Γ.card ≤ s → bdry Γ ⊆ S → Γ = ∅ := by
    intro Γ hΓ hs hb
    by_contra hne
    have hlt := hexp Γ hΓ (Finset.nonempty_iff_ne_empty.mpr hne) hs
    have hch : ∀ v ∈ bdry Γ, ∃ u ∈ Γ, ∃ w ∈ Γ, w ≠ u ∧ (∃ z ∈ nb F v, z ∈ u.support) ∧
        ∃ z ∈ nb F v, z ∈ w.support := by
      intro v hv
      obtain ⟨u, hu, hvu, -⟩ := mem_bdry.mp hv
      obtain ⟨x, hxu, hxv⟩ : ∃ x ∈ u.support, x ≠ v :=
        Finset.exists_mem_ne (by have := h2 u (hΓ hu); omega) v
      have hxnb : x ∈ nb F v := mem_nb.mpr (Or.inr ⟨u, hΓ hu, hvu, hxu⟩)
      have hxS : x ∉ S := fun hxS =>
        hS v (hb hv) x hxS (Ne.symm hxv) (nb_subset_ball3 hxnb)
      have hxb : x ∉ bdry Γ := fun h => hxS (hb h)
      have hw : ∃ w ∈ Γ, x ∈ w.support ∧ w ≠ u := by
        by_contra hno
        push Not at hno
        exact hxb (mem_bdry.mpr ⟨u, hu, hxu, fun Q hQ hxQ => hno Q hQ hxQ⟩)
      obtain ⟨w, hw, hxw, hwu⟩ := hw
      exact ⟨u, hu, w, hw, hwu, ⟨v, self_mem_nb v, hvu⟩, ⟨x, hxnb, hxw⟩⟩
    choose u hu w hw hwu hPu hPw using hch
    set g : {v // v ∈ bdry Γ} → Finset (Pattern n) := fun v => {u v.1 v.2, w v.1 v.2} with hg
    have hgc : ∀ v, (g v).card = 2 := fun v => Finset.card_pair (hwu v.1 v.2).symm
    have hgP : ∀ v, ∀ Q ∈ g v, Q ∈ Γ ∧ ∃ z ∈ nb F v.1, z ∈ Q.support := by
      intro v Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨hu v.1 v.2, hPu v.1 v.2⟩
      · rw [Finset.mem_singleton.mp hQ]
        exact ⟨hw v.1 v.2, hPw v.1 v.2⟩
    have hdisj : ∀ v ∈ (bdry Γ).attach, ∀ v' ∈ (bdry Γ).attach, v ≠ v' →
        Disjoint (g v) (g v') := by
      intro v _ v' _ hvv'
      refine Finset.disjoint_left.mpr fun Q hQ hQ' => ?_
      obtain ⟨hQΓ, z, hz, hzQ⟩ := hgP v Q hQ
      obtain ⟨-, z', hz', hz'Q⟩ := hgP v' Q hQ'
      have hne : v.1 ≠ v'.1 := fun h => hvv' (Subtype.ext h)
      exact hS v.1 (hb v.2) v'.1 (hb v'.2) hne
        (mem_ball3.mpr ⟨z, hz, z', mem_nb.mpr (Or.inr ⟨Q, hΓ hQΓ, hzQ, hz'Q⟩), nb_symm hz'⟩)
    have hcard : ((bdry Γ).attach.biUnion g).card = 2 * (bdry Γ).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun v _ => hgc v, Finset.sum_const,
        Finset.card_attach, smul_eq_mul, mul_comm]
    have hsub : (bdry Γ).attach.biUnion g ⊆ Γ := by
      intro Q hQ
      obtain ⟨v, -, hQv⟩ := Finset.mem_biUnion.mp hQ
      exact (hgP v Q hQv).1
    have := Finset.card_le_card hsub
    omega
  rw [Finset.eq_empty_iff_forall_notMem]
  intro Q hQ
  unfold Sup at hQ
  obtain ⟨Γ, hΓ, hQΓ⟩ := Finset.mem_biUnion.mp hQ
  obtain ⟨hΓF, hc, hb⟩ := Finset.mem_filter.mp hΓ
  rw [key Γ (Finset.mem_powerset.mp hΓF) hc hb] at hQΓ
  exact absurd hQΓ (Finset.notMem_empty Q)

end Primal

/-! ### The size bound for bounded-occurrence CNFs -/

/-- `c (c + 1)^j ≥ c^j (c + j)`: Bernoulli. -/
theorem bernoulli_nat (c j : ℕ) : c ^ j * (c + j) ≤ c * (c + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc c ^ (j + 1) * (c + (j + 1)) ≤ c ^ j * (c + j) * (c + 1) := by
          rw [pow_succ]
          nlinarith [Nat.zero_le (c ^ j), Nat.zero_le j]
      _ ≤ c * (c + 1) ^ j * (c + 1) := Nat.mul_le_mul_right _ ih
      _ = c * (c + 1) ^ (j + 1) := by rw [pow_succ]; ring

theorem two_mul_pow_le (c : ℕ) (hc : 0 < c) : 2 * c ^ c ≤ (c + 1) ^ c := by
  have h := bernoulli_nat c c
  refine Nat.le_of_mul_le_mul_left ?_ hc
  calc c * (2 * c ^ c) = c ^ c * (c + c) := by ring
    _ ≤ c * (c + 1) ^ c := h

/-- `2^{⌊k/c⌋} c^k ≤ (c + 1)^k`. -/
theorem two_pow_div_mul_le (c k : ℕ) (hc : 0 < c) : 2 ^ (k / c) * c ^ k ≤ (c + 1) ^ k := by
  have hk : k = c * (k / c) + k % c := (Nat.div_add_mod k c).symm
  have h1 : (2 * c ^ c) ^ (k / c) ≤ ((c + 1) ^ c) ^ (k / c) :=
    Nat.pow_le_pow_left (two_mul_pow_le c hc) _
  have h2 : c ^ (k % c) ≤ (c + 1) ^ (k % c) := Nat.pow_le_pow_left (Nat.le_succ c) _
  calc 2 ^ (k / c) * c ^ k = 2 ^ (k / c) * c ^ (c * (k / c) + k % c) := by rw [← hk]
    _ = (2 * c ^ c) ^ (k / c) * c ^ (k % c) := by
        rw [pow_add, pow_mul, mul_pow]
        ring
    _ ≤ ((c + 1) ^ c) ^ (k / c) * (c + 1) ^ (k % c) := Nat.mul_le_mul h1 h2
    _ = (c + 1) ^ (c * (k / c) + k % c) := by rw [pow_add, pow_mul]
    _ = (c + 1) ^ k := by rw [← hk]

/-- **From the count to an exponential.** If `r ≥ (b + 1) k`, `r < n`, `n - r ≤ c k` and
`∏_{i<k} (n - i b) ≤ 2 S (n - r)^k`, then `2^{⌊k/c⌋} ≤ 2 S`. -/
theorem two_pow_le_of_spread {n b k r c S : ℕ} (hr : (b + 1) * k ≤ r) (hrn : r < n)
    (hc : n - r ≤ c * k) (hc0 : 0 < c)
    (h : ∏ i ∈ Finset.range k, (n - i * b) ≤ 2 * S * (n - r) ^ k) : 2 ^ (k / c) ≤ 2 * S := by
  set M := n - r with hM
  have hMpos : 0 < M := by omega
  have hbk : (b + 1) * k = b * k + k := by ring
  have h1 : (M + k) ^ k ≤ ∏ i ∈ Finset.range k, (n - i * b) := by
    rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
    have hi' : i * b ≤ b * k := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left b (Finset.mem_range.mp hi).le
    omega
  have h2 : (M + k) ^ k ≤ 2 * S * M ^ k := h1.trans h
  have h3 : (c + 1) * M ≤ c * (M + k) := by nlinarith
  have h4 : (c + 1) ^ k * M ^ k ≤ 2 * S * c ^ k * M ^ k := by
    calc (c + 1) ^ k * M ^ k = ((c + 1) * M) ^ k := by rw [mul_pow]
      _ ≤ (c * (M + k)) ^ k := Nat.pow_le_pow_left h3 k
      _ = c ^ k * (M + k) ^ k := by rw [mul_pow]
      _ ≤ c ^ k * (2 * S * M ^ k) := Nat.mul_le_mul_left _ h2
      _ = 2 * S * c ^ k * M ^ k := by ring
  have h5 : (c + 1) ^ k ≤ 2 * S * c ^ k := Nat.le_of_mul_le_mul_right h4 (pow_pos hMpos k)
  have h6 := two_pow_div_mul_le c k hc0
  exact Nat.le_of_mul_le_mul_right (h6.trans h5) (pow_pos hc0 k)

/-- **Semantic `ΣΠΣ`-PC size for a bounded-occurrence expanding CNF** (TR26-316, Theorem 4.4
with Lemma 5.5). Under the hypotheses of with degree `D`, clauses on at least two and at
most `w` variables, strict boundary expansion `|Γ| < 2 |∂Γ|` up to `s` clauses, every variable in
at most `d` clauses, `3 (k + r) ≤ D`, `k + w ≤ D` and `3 k ≤ n - r`: every semantic `ΣΠΣ`-PC
refutation `π` has `∏_{i<k} (n - i (1 + d w)³) ≤ 2 S(π) (n - r)^k`. -/
theorem cnf_sps_bound {F : Finset (Pattern n)} {s kk m w D d k r : ℕ}
    (h : Params F s kk m w D) (hwD : w ≤ D) (h2 : ∀ Q ∈ F, 2 ≤ Q.support.card)
    (hexp : ∀ Γ ⊆ F, Γ.Nonempty → Γ.card ≤ s → Γ.card < 2 * (bdry Γ).card)
    (hd : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ d)
    (hB : 3 * (k + r) ≤ D) (hB0 : k + w ≤ D) (hk : 3 * k ≤ n - r)
    {π : List (SPSLine n)} (hπ : SPSRefutation (faceAx (ZMod 2) F) π) :
    ∏ i ∈ Finset.range k, (n - i * (1 + d * w) ^ 3) ≤ 2 * size π * (n - r) ^ k := by
  have hd₀ : ∀ g ∈ faceAx (ZMod 2) F, DegLE (ZMod 2) w g := by
    rintro g ⟨Q, hQ, rfl⟩
    refine degLE_lits ?_
    have := Q.card_support_eq_width
    unfold Pattern.width at this
    rw [← this]
    exact h.hw Q hQ
  have hrank := size_bound_choose (arPseudoRed (ZMod 2) h hwD) hd₀ hB hB0 hk hπ
  have hfix := card_le_rank (arPseudoRed (ZMod 2) h hwD) (k := k) (spreadSets (ball3 F) k)
    (fun S hS => (mem_spreadSets.mp hS).1.le)
    (fun S hS => arR_fixed (sup_eq_empty_of_spread h2 hexp (mem_spreadSets.mp hS).2))
  have hcount := prod_le_card_spread (ball := ball3 F) ball3_symm self_mem_ball3
    (card_ball3_le h.hw hd) k
  rw [Fintype.card_fin] at hcount
  have hdesc : (n - r).choose k * k.factorial ≤ (n - r) ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  calc ∏ i ∈ Finset.range k, (n - i * (1 + d * w) ^ 3)
      ≤ (spreadSets (ball3 F) k).card * k.factorial := hcount
    _ ≤ (2 * size π * (n - r).choose k) * k.factorial :=
        Nat.mul_le_mul_right _ (hfix.trans hrank)
    _ = 2 * size π * ((n - r).choose k * k.factorial) := by ring
    _ ≤ 2 * size π * (n - r) ^ k := Nat.mul_le_mul_left _ hdesc

end DepthThreePC

end Redundancy
