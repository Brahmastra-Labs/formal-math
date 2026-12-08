import Redundancy.Xor.InertRemainder

/-!
# Local freeness next to closed members

The degree-six ball bound, closed members of the expansion family, and local freeness next to a
closed member. Used for Theorem 1.
-/

/-! ## The degree-six ball bound

On a system of degree `≤ 6`, one ball step adds at most `12` new variables per
variable: each variable lies in at most six constraints, each with two other variables. So
`|ballStep X| ≤ 13 |X|` and `|ball j X| ≤ 13^j |X|` (`card_ball_le13`), against `19^j`.
For the near set (radius `42`, `c = 7`): `|nearSet| ≤ 13^{42} (|supp ρ| + 43 |A|)`
(`card_nearSet_le13`), and with `|supp ρ|, |A| ≤ n / 2^200` this is at most `n / 2^39`
(`nearSet_small39`; `13^42 · 44 · 2^39 ≈ 0.92 · 2^200`). This is far below `t = n / 2^30`, so a
member covering the near set has width far below `k = 3t + 8`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **One ball step multiplies by at most `13`** on a system of degree at most six. -/
theorem card_ballStep_le13 {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (X : Finset (Fin n)) :
    (ballStep T X).card ≤ 13 * X.card := by
  classical
  have hsub : ballStep T X ⊆ X ∪ X.biUnion fun p =>
      (univ.filter fun u => p ∈ vars T u).biUnion fun u => (vars T u).erase p := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact mem_union_left _ h
    · obtain ⟨u, hu, hqu⟩ := mem_biUnion.mp h
      obtain ⟨p, hpu, hpX⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2
      by_cases hqp : q = p
      · exact mem_union_left _ (hqp ▸ hpX)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p, hpX, mem_biUnion.mpr
          ⟨u, mem_filter.mpr ⟨mem_univ _, hpu⟩, mem_erase.mpr ⟨hqp, hqu⟩⟩⟩)
  have hB : (X.biUnion fun p => (univ.filter fun u => p ∈ vars T u).biUnion
      fun u => (vars T u).erase p).card ≤ 12 * X.card := by
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ X, ((univ.filter fun u => p ∈ vars T u).biUnion
          fun u => (vars T u).erase p).card
        ≤ ∑ _p ∈ X, 12 := by
          refine sum_le_sum fun p _ => card_biUnion_le.trans ?_
          calc ∑ u ∈ univ.filter (fun u => p ∈ vars T u), ((vars T u).erase p).card
              ≤ ∑ _u ∈ univ.filter (fun u => p ∈ vars T u), 2 := by
                refine sum_le_sum fun u hu => ?_
                rw [card_erase_of_mem (mem_filter.mp hu).2, card_vars]
            _ = 2 * (univ.filter fun u => p ∈ vars T u).card := by
                rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 12 := by have := hdeg p; omega
      _ = 12 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

omit [DecidableEq ι] in
/-- **Balls on a system of degree at most six**: `|ball j X| ≤ 13^j |X|`. -/
theorem card_ball_le13 {T : ParityBoard n ι}
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (X : Finset (Fin n)) (j : ℕ) :
    (ball T j X).card ≤ 13 ^ j * X.card := by
  induction j with
  | zero => simp [ball]
  | succ j ih =>
    calc (ball T (j + 1) X).card = (ballStep T (ball T j X)).card := rfl
      _ ≤ 13 * (ball T j X).card := card_ballStep_le13 hdeg _
      _ ≤ 13 * (13 ^ j * X.card) := Nat.mul_le_mul_left _ ih
      _ = 13 ^ (j + 1) * X.card := by ring

omit [DecidableEq ι] in
/-- **The near set, degree-six bound**: `|nearSet| ≤ 13^{6c} (|supp ρ| + (6c + 1)|A|)`. -/
theorem card_nearSet_le13 {T : ParityBoard n ι} {ρ A : Pattern n} {R c : ℕ}
    (hR : RelExpander T ρ R c) (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) :
    (nearSet T ρ A c R).card ≤ 13 ^ (2 * c * 3) * (ρ.support.card + (6 * c + 1) * A.width) := by
  classical
  obtain ⟨hG, -⟩ := closureOf_spec T ρ (ρ.support ∪ A.support) c R
  set G := closureOf T ρ (ρ.support ∪ A.support) c R
  have hGc : G.card ≤ 2 * c * A.support.card := hG.card_le hR le_rfl
  have hAs := A.support_card_le_width
  have hGw : G.card ≤ 2 * c * A.width := hGc.trans (Nat.mul_le_mul_left _ hAs)
  have hFixc : (ρ.support ∪ A.support ∪ G.biUnion (vars T)).card ≤
      ρ.support.card + (6 * c + 1) * A.width := by
    have h1 := card_union_le (ρ.support ∪ A.support) (G.biUnion (vars T))
    have h2 := card_union_le ρ.support A.support
    have h3 : (G.biUnion (vars T)).card ≤ 3 * G.card := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun u _ => card_vars T u, sum_const, smul_eq_mul, mul_comm]
    nlinarith
  exact (card_ball_le13 hdeg _ _).trans (Nat.mul_le_mul_left _ hFixc)

end XorRigidity

end Redundancy

/-! ## Closed members and local freeness next to them

Fix a relative expander `ρ` (constant `c`) and a line `A` of the expansion
family.

* **Closed members** (`exists_closed_member`). For every set `Z ⊇ supp ρ ∪ supp A` with closure
  `G` there is a member `β ⊇ A ∪ ρ` with `supp β = Z ∪ vars G`: the values of a corner
  satisfying `G` together with `A ∪ ρ`. Peeling against the closure puts it in the family. It is
  *closed*: every small set `K` of unsettled constraints disjoint from `G` has
  `|K| < 2c |bdry K \ supp β|`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Patterns read off a corner -/

/-- The pattern that fixes the variables of `F` to their values at `v`. -/
def cornerOn (v : Vertex n) (F : Finset (Fin n)) : Pattern n where
  fixed := F.image fun p => (p, v p)
  consistent := by
    rintro i ⟨h1, h2⟩
    obtain ⟨p, -, hp⟩ := mem_image.mp h1
    obtain ⟨q, -, hq⟩ := mem_image.mp h2
    simp only [Prod.mk.injEq] at hp hq
    obtain ⟨rfl, e1⟩ := hp
    obtain ⟨rfl, e2⟩ := hq
    rw [e1] at e2
    exact Bool.noConfusion e2

theorem mem_cornerOn {v : Vertex n} {F : Finset (Fin n)} {ib : Fin n × Bool} :
    ib ∈ (cornerOn v F).fixed ↔ ib.1 ∈ F ∧ ib.2 = v ib.1 := by
  obtain ⟨i, b⟩ := ib
  simp only [cornerOn, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩; exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩; exact ⟨i, hp, rfl, rfl⟩

theorem support_cornerOn (v : Vertex n) (F : Finset (Fin n)) : (cornerOn v F).support = F := by
  ext i
  rw [Pattern.mem_support_iff]
  constructor
  · rintro ⟨b, hb⟩; exact (mem_cornerOn.mp hb).1
  · intro hi; exact ⟨v i, mem_cornerOn.mpr ⟨hi, rfl⟩⟩

theorem width_cornerOn (v : Vertex n) (F : Finset (Fin n)) : (cornerOn v F).width = F.card := by
  unfold Pattern.width cornerOn
  exact card_image_of_injective _ fun p q h => (Prod.mk.inj h).1

theorem covers_cornerOn {v w : Vertex n} {F : Finset (Fin n)} (h : ∀ p ∈ F, w p = v p) :
    (cornerOn v F).Covers w := by
  intro ib hib
  obtain ⟨hp, hb⟩ := mem_cornerOn.mp hib
  rw [hb, h _ hp]

/-! ### Closed members -/

omit [DecidableEq ι] in
/-- **Closed members exist.** For `Z ⊇ supp ρ ∪ supp A` and a largest candidate closure `G` of
`Z`, there is a member `β ⊇ A ∪ ρ` with `supp β = Z ∪ vars G`. -/
theorem exists_closed_member {T : ParityBoard n ι} {ρ A : Pattern n} {R c k : ℕ}
    (hA : RelMem T ρ c k A) {Z : Finset (Fin n)} (hZ : ρ.support ∪ A.support ⊆ Z)
    {G : Finset ι} (hG : IsClosureCand T ρ Z c R G)
    (hmax : ∀ G', IsClosureCand T ρ Z c R G' → G'.card ≤ G.card)
    (hGck : G.card ≤ c * k) (hGR : G.card + c * k ≤ R)
    (hw : (Z ∪ G.biUnion (vars T)).card ≤ k) :
    ∃ β : Pattern n, RelMem T ρ c k β ∧ A.fixed ⊆ β.fixed ∧ ρ.fixed ⊆ β.fixed ∧
      β.support = Z ∪ G.biUnion (vars T) := by
  classical
  obtain ⟨v₀, hv₀, hv₀G⟩ := hA.2 G hGck
  set F := Z ∪ G.biUnion (vars T) with hF
  have hAF : ∀ ib ∈ A.fixed, ib.1 ∈ F := fun ib hib =>
    mem_union_left _ (hZ (mem_union_right _ ((Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩)))
  have hρF : ∀ ib ∈ ρ.fixed, ib.1 ∈ F := fun ib hib =>
    mem_union_left _ (hZ (mem_union_left _ ((Pattern.mem_support_iff _ _).mpr ⟨_, hib⟩)))
  have hsub : ∀ ib ∈ A.fixed ∪ ρ.fixed, ib ∈ (cornerOn v₀ F).fixed := by
    intro ib hib
    rcases mem_union.mp hib with h | h
    · exact mem_cornerOn.mpr ⟨hAF ib h, (hv₀ ib hib).symm⟩
    · exact mem_cornerOn.mpr ⟨hρF ib h, (hv₀ ib hib).symm⟩
  refine ⟨cornerOn v₀ F, ⟨by rw [width_cornerOn]; exact hw, fun E hE => ?_⟩,
    fun ib hib => hsub ib (mem_union_left _ hib), fun ib hib => hsub ib (mem_union_right _ hib),
    support_cornerOn _ _⟩
  set E₁ := (E \ G).filter fun u => ¬ Settled T ρ u
  have hpeel : ∀ K ⊆ E₁, K.Nonempty → ∃ p ∈ bdry T K, p ∉ F := by
    intro K hK hKne
    by_contra hall
    push Not at hall
    have hKs : ∀ u ∈ K, ¬ Settled T ρ u := fun u hu => (mem_filter.mp (hK hu)).2
    have hKG : Disjoint K G := disjoint_left.mpr fun u hu huG =>
      (mem_sdiff.mp (mem_filter.mp (hK hu)).1).2 huG
    have hKc : K.card ≤ E.card :=
      card_le_card (hK.trans ((filter_subset _ _).trans sdiff_subset))
    have hlt := closure_max_lt hG hmax hKs hKG hKne (by omega)
    have hnone : bdry T K \ (Z ∪ G.biUnion (vars T)) = ∅ :=
      eq_empty_of_forall_notMem fun p hp => (mem_sdiff.mp hp).2 (hall p (mem_sdiff.mp hp).1)
    rw [hnone, card_empty, mul_zero] at hlt
    omega
  obtain ⟨v', hv'F, hv'E⟩ := exists_sat_of_peel T F v₀ E₁ hpeel
  have hcov : (cornerOn v₀ F).Covers v' := covers_cornerOn hv'F
  have hρc : ρ.Covers v' := fun ib hib => hcov ib (hsub ib (mem_union_right _ hib))
  refine ⟨v', fun ib hib => ?_, fun u hu => ?_⟩
  · rcases mem_union.mp hib with h | h
    · exact hcov ib h
    · exact hρc ib h
  · by_cases huG : u ∈ G
    · rw [NearAutomorphism.violated_congr (fun p hp => hv'F p
        (mem_union_right _ (mem_biUnion.mpr ⟨u, huG, hp⟩)))]
      exact hv₀G u huG
    · by_cases hS : Settled T ρ u
      · exact hS v' hρc
      · exact hv'E u (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu, huG⟩, hS⟩)

/-! ### Local freeness next to a closed member -/

/-! ### The negative: freeness next to `β` needs the cluster hypothesis -/

end XorRigidity

end Redundancy
