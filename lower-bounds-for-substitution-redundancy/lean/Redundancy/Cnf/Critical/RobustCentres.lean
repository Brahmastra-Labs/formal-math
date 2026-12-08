import Redundancy.OtherSystems.BCRestrictionsSmallSupport
import Redundancy.Cnf.Critical.Peeling

/-!
# Robust centres and relative peeling

Robustness of a centre transfers along local implications, the failure event of relative peeling is
increasing in the support, and connectedness of centre sets. Used for the restrictions of Theorem 2.
-/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Sparse SafeRestrictions

variable {n : ℕ}

/-! ### Locality of robustness -/

/-- The union of the neighbourhoods of the centres. -/
noncomputable def cenN (F : Finset (Pattern n)) (E : Finset (Fin n)) : Finset (Fin n) :=
  E.biUnion (nbhd F)

theorem nbhd_subset_cenN (F : Finset (Pattern n)) {E : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ E) : nbhd F x ⊆ cenN F E :=
  subset_biUnion_of_mem (nbhd F) hx

/-- **Robustness transfers along local implications.** -/
theorem robust_of_local {F : Finset (Pattern n)} {E E' B B' : Finset (Fin n)} {x : Fin n}
    (hP : ∀ u ∈ nbhd F x, Priv F E B x u → Priv F E' B' x u)
    (hC : ∀ Q ∈ F, x ∈ Q.support → (∃ y ∈ E, y ≠ x ∧ y ∈ Q.support) →
      ∃ y ∈ E', y ≠ x ∧ y ∈ Q.support)
    (h : Robust F E B x) : Robust F E' B' x := by
  have hQ : ∀ Q ∈ F, ∀ b, (x, b) ∈ Q.fixed → ∀ u ∈ Q.support,
      Priv F E B x u → Priv F E' B' x u := fun Q hQ b hb u hu =>
    hP u (support_subset_nbhd hQ (mem_support_of_fixed hb) hu)
  have hG : ∀ s, GoodFor F E B x s → GoodFor F E' B' x s := by
    rintro s ⟨⟨Q, hQF, Q', hQF', hne, ⟨hxQ, hpr⟩, hxQ', hpr'⟩, h2⟩
    refine ⟨⟨Q, hQF, Q', hQF', hne, ⟨hxQ, fun u hu hux => hQ Q hQF _ hxQ u hu (hpr u hu hux)⟩,
      hxQ', fun u hu hux => hQ Q' hQF' _ hxQ' u hu (hpr' u hu hux)⟩, fun Q hQF hxQ => ?_⟩
    rcases h2 Q hQF hxQ with ⟨u, hu, hux, hpu⟩ | h
    · exact Or.inl ⟨u, hu, hux, hQ Q hQF _ hxQ u hu hpu⟩
    · exact Or.inr (hC Q hQF (mem_support_of_fixed hxQ) h)
  rcases h with ⟨hx, s, hs⟩ | h
  · exact Or.inl ⟨hP x (mem_nbhd_self F x) hx, s, hG s hs⟩
  · exact Or.inr fun s => hG s (h s)

/-- Robustness is antitone in the blocked set. -/
theorem robust_anti {F : Finset (Pattern n)} {E B B' : Finset (Fin n)} {x : Fin n}
    (hBB' : B ⊆ B') (h : Robust F E B' x) : Robust F E B x :=
  robust_of_local (fun _ _ hu => ⟨fun hb => hu.1 (hBB' hb), hu.2⟩)
    (fun _ _ _ h => h) h

/-! ### The failure event -/

/-- **Relative peeling fails at `E`** for the support `S`. -/
def PeelBad (F : Finset (Pattern n)) (R c : ℕ) (E S : Finset (Fin n)) : Prop :=
  E.Nonempty ∧ E.card ≤ R ∧ ∃ B : Finset (Fin n), S ⊆ B ∧ (∀ x ∈ E, ¬ Robust F E B x) ∧
    c * (B \ S).card < E.card

theorem peelRel_of_not_peelBad {F : Finset (Pattern n)} {σ : Pattern n} {R c : ℕ}
    (h : ∀ E, ¬ PeelBad F R c E σ.support) : PeelRel F σ R c := by
  intro E hne hER B hB hnr
  by_contra hlt
  exact h E ⟨hne, hER, B, hB, hnr, by omega⟩

/-- **The failure event is increasing in the support.** -/
theorem peelBad_mono {F : Finset (Pattern n)} {R c : ℕ} {E S S' : Finset (Fin n)}
    (hSS' : S ⊆ S') (h : PeelBad F R c E S) : PeelBad F R c E S' := by
  obtain ⟨hne, hER, B, hSB, hnr, hlt⟩ := h
  refine ⟨hne, hER, B ∪ S', subset_union_right, fun x hx hr =>
    hnr x hx (robust_anti subset_union_left hr), lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hlt⟩
  refine card_le_card fun u hu => ?_
  obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
  rcases mem_union.mp hu1 with h | h
  · exact mem_sdiff.mpr ⟨h, fun h' => hu2 (hSS' h')⟩
  · exact absurd h hu2

/-! ### Connected reduction -/

/-- **`E` is connected**: it does not split into two nonempty parts with disjoint
neighbourhood unions. -/
def NConn (F : Finset (Pattern n)) (E : Finset (Fin n)) : Prop :=
  ∀ E₁ ⊆ E, E₁.Nonempty → (E \ E₁).Nonempty → ¬ Disjoint (cenN F E₁) (cenN F (E \ E₁))

/-- **Splitting.** If `E₁ ⊆ E` and `E \ E₁` have disjoint neighbourhood unions, a failure at
`E` is a failure at one of the parts. -/
theorem peelBad_split {F : Finset (Pattern n)} {R c : ℕ} {E E₁ S : Finset (Fin n)}
    (hE₁ : E₁ ⊆ E) (h₁ : E₁.Nonempty) (h₂ : (E \ E₁).Nonempty)
    (hdisj : Disjoint (cenN F E₁) (cenN F (E \ E₁))) (h : PeelBad F R c E S) :
    PeelBad F R c E₁ S ∨ PeelBad F R c (E \ E₁) S := by
  classical
  obtain ⟨-, hER, B, hSB, hnr, hlt⟩ := h
  -- the part with its own blocked set
  have part : ∀ (P P' : Finset (Fin n)), P ⊆ E → P' = E \ P ∨ P = E \ P' →
      Disjoint (cenN F P) (cenN F P') → (∀ y ∈ E, y ∈ P ∨ y ∈ P') →
      ∀ x ∈ P, ¬ Robust F P (S ∪ (B ∩ cenN F P)) x := by
    intro P P' hP _ hd hcov x hx hr
    refine hnr x (hP hx) (robust_of_local (fun u hu hpu => ⟨fun hb => hpu.1 ?_, fun y hy hyx hyu =>
      ?_⟩) (fun Q _ _ ⟨y, hy, hyx, hyQ⟩ => ⟨y, hP hy, hyx, hyQ⟩) hr)
    · exact mem_union_right _ (mem_inter.mpr ⟨hb, nbhd_subset_cenN F hx hu⟩)
    · rcases hcov y hy with hyP | hyP'
      · exact hpu.2 y hyP hyx hyu
      · exact disjoint_left.mp hd (nbhd_subset_cenN F hx hu) (nbhd_subset_cenN F hyP' hyu)
  have hcov : ∀ y ∈ E, y ∈ E₁ ∨ y ∈ E \ E₁ := fun y hy => by
    by_cases h : y ∈ E₁
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨hy, h⟩)
  have hn1 := part E₁ (E \ E₁) hE₁ (Or.inl rfl) hdisj hcov
  have hn2 := part (E \ E₁) E₁ sdiff_subset (Or.inr rfl) hdisj.symm (fun y hy => (hcov y hy).symm)
  -- the budgets
  have hb1 : ((S ∪ (B ∩ cenN F E₁)) \ S) ⊆ (B \ S) ∩ cenN F E₁ := fun u hu => by
    obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
    rcases mem_union.mp hu1 with h | h
    · exact absurd h hu2
    · exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp h).1, hu2⟩, (mem_inter.mp h).2⟩
  have hb2 : ((S ∪ (B ∩ cenN F (E \ E₁))) \ S) ⊆ (B \ S) ∩ cenN F (E \ E₁) := fun u hu => by
    obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
    rcases mem_union.mp hu1 with h | h
    · exact absurd h hu2
    · exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp h).1, hu2⟩, (mem_inter.mp h).2⟩
  have hsum : ((B \ S) ∩ cenN F E₁).card + ((B \ S) ∩ cenN F (E \ E₁)).card ≤ (B \ S).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun u h1 h2 =>
      disjoint_left.mp hdisj (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  have hcardE : E₁.card + (E \ E₁).card = E.card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hE₁]
  by_contra hno
  push Not at hno
  obtain ⟨hno1, hno2⟩ := hno
  have c1 : E₁.card ≤ c * ((S ∪ (B ∩ cenN F E₁)) \ S).card := by
    by_contra hc
    exact hno1 ⟨h₁, (card_le_card hE₁).trans hER, _, subset_union_left, hn1, by omega⟩
  have c2 : (E \ E₁).card ≤ c * ((S ∪ (B ∩ cenN F (E \ E₁))) \ S).card := by
    by_contra hc
    exact hno2 ⟨h₂, (card_le_card sdiff_subset).trans hER, _, subset_union_left, hn2, by omega⟩
  have d1 := Nat.mul_le_mul_left c (card_le_card hb1)
  have d2 := Nat.mul_le_mul_left c (card_le_card hb2)
  have d3 := Nat.mul_le_mul_left c hsum
  rw [Nat.mul_add] at d3
  omega

/-- **A failing set contains a connected failing set.** -/
theorem peelBad_conn {F : Finset (Pattern n)} {R c : ℕ} {S : Finset (Fin n)} :
    ∀ (E : Finset (Fin n)), PeelBad F R c E S → ∃ E' ⊆ E, NConn F E' ∧ PeelBad F R c E' S := by
  intro E
  induction E using Finset.strongInduction with
  | H E ih =>
    intro h
    by_cases hc : NConn F E
    · exact ⟨E, subset_rfl, hc, h⟩
    · unfold NConn at hc
      push Not at hc
      obtain ⟨E₁, hE₁, h₁, h₂, hd⟩ := hc
      have hss1 : E₁ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hE₁, fun heq => ?_⟩
        obtain ⟨y, hy⟩ := h₂
        rw [heq] at hy
        simp at hy
      have hss2 : E \ E₁ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun heq => ?_⟩
        obtain ⟨y, hy⟩ := h₁
        have : y ∈ E \ E₁ := by rw [heq]; exact hE₁ hy
        exact (mem_sdiff.mp this).2 hy
      rcases peelBad_split hE₁ h₁ h₂ hd h with h' | h'
      · obtain ⟨E', hE', hc', hb'⟩ := ih E₁ hss1 h'
        exact ⟨E', hE'.trans hE₁, hc', hb'⟩
      · obtain ⟨E', hE', hc', hb'⟩ := ih (E \ E₁) hss2 h'
        exact ⟨E', hE'.trans sdiff_subset, hc', hb'⟩

/-! ### Density and small sets -/

/-- **A failing set needs many selected variables nearby.** -/
theorem peelBad_dense {F : Finset (Pattern n)} {D d R₀ R c : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R₀ → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * D < d) (hR : D * R ≤ R₀) (hc : 2 * (d * (3 * D + 3)) ≤ c)
    {E S : Finset (Fin n)} (h : PeelBad F R c E S) :
    E.card < 2 * (d * (3 * D + 3)) * (S ∩ cenN F E).card := by
  classical
  obtain ⟨hne, hER, B, hSB, hnr, hlt⟩ := h
  set B₀ := B ∩ cenN F E
  have hnr0 : ∀ x ∈ E, ¬ Robust F E B₀ x := fun x hx hr =>
    hnr x hx (robust_of_local (fun u hu hpu => ⟨fun hb => hpu.1
      (mem_inter.mpr ⟨hb, nbhd_subset_cenN F hx hu⟩), hpu.2⟩) (fun _ _ _ h => h) hr)
  have hp := peel_of_expansion h3 hdeg hlit hexp ((Nat.mul_le_mul_left D hER).trans hR) hnr0
  have hB0 : B₀.card ≤ (B \ S).card + (S ∩ cenN F E).card := by
    refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
    obtain ⟨huB, huN⟩ := mem_inter.mp hu
    by_cases huS : u ∈ S
    · exact mem_union_right _ (mem_inter.mpr ⟨huS, huN⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨huB, huS⟩)
  set c₀ := d * (3 * D + 3)
  set t := E.card
  set x := (B \ S).card
  set y := (S ∩ cenN F E).card
  have ht : t ≤ c₀ * x + c₀ * y := by
    have h1 : d * t ≤ 2 * D * t + c₀ * (x + y) :=
      hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB0) _)
    have h2 : (2 * D + 1) * t ≤ d * t := Nat.mul_le_mul_right _ hd
    nlinarith
  have hcx : 2 * c₀ * x < t := lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hlt
  nlinarith

/-- **Small failing sets are non-robust relative to the support itself.** -/
theorem peelBad_small {F : Finset (Pattern n)} {R c : ℕ} {E S : Finset (Fin n)}
    (h : PeelBad F R c E S) (hEc : E.card ≤ c) : ∀ x ∈ E, ¬ Robust F E S x := by
  obtain ⟨-, -, B, hSB, hnr, hlt⟩ := h
  have h0 : (B \ S).card = 0 := by
    by_contra h0
    have : c ≤ c * (B \ S).card := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
    omega
  have hBS : B ⊆ S := fun u hu => by
    by_contra huS
    have : u ∈ B \ S := mem_sdiff.mpr ⟨hu, huS⟩
    rw [card_eq_zero.mp h0] at this
    simp at this
  exact fun x hx hr => hnr x hx (robust_anti hBS hr)

/-- **The local input for small sets**: every nonempty centre set of at most `s` centres with
fewer than `j₀` blocked variables near it has a robust block. -/
def SmallRobust (F : Finset (Pattern n)) (j₀ s : ℕ) : Prop :=
  ∀ (E B : Finset (Fin n)), E.Nonempty → E.card ≤ s → (B ∩ cenN F E).card < j₀ →
    ∃ x ∈ E, Robust F E B x

theorem peelBad_small_card {F : Finset (Pattern n)} {R c j₀ s : ℕ} (hsr : SmallRobust F j₀ s)
    (hcs : c ≤ s) {E S : Finset (Fin n)} (h : PeelBad F R c E S) (hEc : E.card ≤ c) :
    j₀ ≤ (S ∩ cenN F E).card := by
  by_contra hlt
  obtain ⟨x, hx, hr⟩ := hsr E S h.1 (hEc.trans hcs) (by omega)
  exact peelBad_small h hEc x hx hr

/-! ### The per-set probability -/

/-- **Many selected variables in a fixed set are unlikely**: `P[j ≤ |X ∩ sel|] ≤ C(|X|, j) p^j`. -/
theorem prob_card_inter_sel_ge {a : ℕ} (X : Finset (Fin n)) (j : ℕ) :
    (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => j ≤ (X ∩ sel u).card).card : ℝ) /
      2 ^ (n * a) ≤ (X.card.choose j : ℝ) * ((1 / 2 : ℝ) ^ a) ^ j := by
  classical
  have hsub : ((univ : Finset (Finset (Fin n × Fin a))).filter fun u => j ≤ (X ∩ sel u).card) ⊆
      (X.powersetCard j).biUnion fun Z =>
        (univ : Finset (Finset (Fin n × Fin a))).filter fun u => Z ⊆ sel u := by
    intro u hu
    obtain ⟨Z, hZ, hZc⟩ := exists_subset_card_eq (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨Z, mem_powersetCard.mpr ⟨hZ.trans inter_subset_left, hZc⟩,
      mem_filter.mpr ⟨mem_univ _, hZ.trans inter_subset_right⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hterm : ∀ Z ∈ X.powersetCard j,
      (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => Z ⊆ sel u).card : ℝ) ≤
        2 ^ (n * a) * ((1 / 2 : ℝ) ^ a) ^ j := by
    intro Z hZ
    rw [card_sel_supset, (mem_powersetCard.mp hZ).2]
    have hjn : j ≤ n := by
      have h1 := card_le_card (mem_powersetCard.mp hZ).1
      have h2 : X.card ≤ n := by simpa using card_le_univ X
      rw [(mem_powersetCard.mp hZ).2] at h1
      omega
    have he : (2 : ℝ) ^ (n * a) = 2 ^ (n * a - a * j) * 2 ^ (a * j) := by
      rw [← pow_add]; congr 1
      have : a * j ≤ n * a := by rw [mul_comm a]; exact Nat.mul_le_mul_right _ hjn
      omega
    have h1 : (2 : ℝ) ^ (a * j) * ((1 / 2 : ℝ) ^ a) ^ j = 1 := by
      rw [← pow_mul, ← mul_pow]; norm_num
    push_cast
    rw [he, mul_assoc, h1, mul_one]
  have h2N : (0 : ℝ) < 2 ^ (n * a) := by positivity
  rw [div_le_iff₀ h2N]
  have hc' : (((univ : Finset (Finset (Fin n × Fin a))).filter fun u =>
      j ≤ (X ∩ sel u).card).card : ℝ) ≤ ∑ Z ∈ X.powersetCard j,
        (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => Z ⊆ sel u).card : ℝ) := by
    exact_mod_cast hcard
  refine hc'.trans ((sum_le_sum hterm).trans (le_of_eq ?_))
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  ring

open Classical in
/-- **The random choice probability of a peeling failure at `E`.** -/
noncomputable def qPeel (F : Finset (Pattern n)) (R c a : ℕ) (E : Finset (Fin n)) : ℝ :=
  (((univ : Finset (Finset (Fin n × Fin a))).filter fun u => PeelBad F R c E (sel u)).card : ℝ) /
    2 ^ (n * a)

/-- **The per-set bound.** A peeling failure at `E` costs `C(|N(E)|, j) p^j` for every `j` that is
either at most `j₀` with `|E| ≤ c`, or has `2 c₀ (j − 1) ≤ |E|`. -/
theorem qPeel_le {F : Finset (Pattern n)} {D d R₀ R c a j₀ : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R₀ → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * D < d) (hR : D * R ≤ R₀) (hc : 2 * (d * (3 * D + 3)) ≤ c)
    {s : ℕ} (hsr : SmallRobust F j₀ s) (hcs : c ≤ s) (E : Finset (Fin n)) {j : ℕ}
    (hj : (E.card ≤ c ∧ j ≤ j₀) ∨ 2 * (d * (3 * D + 3)) * (j - 1) ≤ E.card) :
    qPeel F R c a E ≤ ((cenN F E).card.choose j : ℝ) * ((1 / 2 : ℝ) ^ a) ^ j := by
  classical
  refine le_trans ?_ (prob_card_inter_sel_ge (a := a) (cenN F E) j)
  unfold qPeel
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.mpr (card_le_card fun u hu => ?_)
  have hb := (mem_filter.mp hu).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [inter_comm]
  rcases hj with ⟨hEc, hjj⟩ | hj
  · exact hjj.trans (peelBad_small_card hsr hcs hb hEc)
  · have := peelBad_dense h3 hdeg hlit hexp hd hR hc hb
    by_contra hlt
    push Not at hlt
    have : (sel u ∩ cenN F E).card ≤ j - 1 := by omega
    have := Nat.mul_le_mul_left (2 * (d * (3 * D + 3))) this
    omega

/-! ### The restrictions and the lower bound -/

open Classical in
/-- **Restrictions with relative block peeling.** The conditions of `bcSafeRestrictionsGen`, with
the peeling failures over the connected centre sets of size `≤ R` as the extra events. -/
theorem peelSafeRestrictions {F : Finset (Pattern n)} {Δ R w b a s K : ℕ} {R' c : ℕ}
    (hF : CNF3SparseD F Δ R) (hΔ : 1 ≤ Δ) (hocc : Occ2 F) (hs : 16 * (3 * Δ) ^ 2 ≤ 2 ^ s)
    (ha : 6 * s ≤ a) {βB : ℝ}
    (hXhalf : ∀ E ∈ (univ : Finset (Finset (Fin n))).filter (fun E => NConn F E ∧ E.card ≤ R'),
      qPeel F R' c a E ≤ 1 / 2)
    (hXsum : ∑ E ∈ (univ : Finset (Finset (Fin n))).filter (fun E => NConn F E ∧ E.card ≤ R'),
      qPeel F R' c a E ≤ βB)
    (hy : 2 * (F.card * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2) +
      (8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 + βB)) ≤ (1 / 2 : ℝ) ^ a * (w + 1) / 4)
    (hb : 4 * b * 2 ^ a ≤ w + 1)
    (hK : (n : ℝ) * (1 / 2 : ℝ) ^ a + 2 * (F.card * (2 ^ (11 * s) * ((1 / 2 : ℝ) ^ a) ^ 2) +
      (8 * n * ((1 / 2 : ℝ) ^ a) ^ 2 + βB)) ≤ (K : ℝ) / 2) :
    ∃ (N : ℕ) (ρ : Fin N → Pattern n), 0 < N ∧ (∀ i, RelExpanderF F (ρ i) R 7) ∧
      (∀ i, (ρ i).support.card ≤ K) ∧ (∀ i, NoPureUnder F (ρ i)) ∧
      (∀ i, PeelRel F (ρ i) R' c) ∧
      ∀ A : Pattern n, w < A.width → 2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ 2 * N :=
          by
  obtain ⟨N, ρ, hN, hexp, hsupp, hnp, hpb, hspread⟩ :=
    bcSafeRestrictionsGen (K := K) hF hΔ hocc hs ha (fun E S => PeelBad F R' c E S)
      (fun E S S' hSS' h => peelBad_mono hSS' h)
      ((univ : Finset (Finset (Fin n))).filter (fun E => NConn F E ∧ E.card ≤ R'))
      hXhalf hXsum hy hb hK
  refine ⟨N, ρ, hN, hexp, hsupp, hnp, fun i => peelRel_of_not_peelBad fun E hE => ?_, hspread⟩
  obtain ⟨E', -, hc', hb'⟩ := peelBad_conn E hE
  exact hpb i E' (mem_filter.mpr ⟨mem_univ _, hc', hb'.2.1⟩) hb'

end Critical

end Cnf

end Redundancy
