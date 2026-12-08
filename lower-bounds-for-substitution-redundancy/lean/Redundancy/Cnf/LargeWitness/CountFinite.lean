import Redundancy.Cnf.LargeWitness.CountPool
import Redundancy.Cnf.LargeWitness.ThreeValues

/-!
# Union-closed witnesses from candidates

The union-closed witness assembled deterministically from candidates and the local lemma. Used for
Theorem 2.
-/

/-! ## The witness from candidates

* `covers_apply_of_pull`: a clause not killed by `σ` whose pull-back lies in `v` covers `σ(v)`.
* `pool_arith`: the arithmetic that makes the pool larger than the zone.
* **`closedWitnessU_of_cand`**: a member line `A` at a restriction `ρ` with `PeelRel`, a witness
  `σ`, the local lemma `BlockSat3 F s`, and the candidate inequality
  `|M| ≤ Js |cand| + Js D ν^Js |B₀|` for every block-satisfiable setting `s₀` on `B₀` give
  `ClosedWitnessU`. The hubs (targets with more than `L t` preimages) are fixed by extension
  in the Duplicator family; the clauses that read a band target are dropped; `count_forced_values`
  does the rest. -/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-- A clause that `σ` does not kill and whose pull-back lies in `v` covers `σ(v)`. -/
theorem covers_apply_of_pull {σ : LitSubst n} {Q : Pattern n} {v : Vertex n}
    (hK : ¬ σ.Kills Q.fixed) (hv : ∀ jb ∈ σ.pull Q.fixed, v jb.1 = jb.2) :
    Q.Covers (σ.apply v) := by
  rintro ⟨i, b⟩ hib
  show LitSubst.eval v (σ i) = b
  cases hσ : σ i with
  | inl c =>
    show c = b
    by_contra hne
    refine hK ⟨(i, b), hib, ?_⟩
    rw [hσ]
    congr 1
    revert hne
    cases c <;> cases b <;> simp
  | inr p =>
    obtain ⟨y, f⟩ := p
    have := hv _ (LitSubst.mem_pull hib hσ)
    show (v y ^^ f) = b
    simp only at this
    rw [this]
    cases b <;> cases f <;> rfl

/-- The arithmetic of the pool. -/
theorem pool_arith {Js D X Zc t tm L h M cd pl bc mass b w : ℕ} (hD0 : 0 < D)
    (F1 : L * t * h ≤ 2 * M) (F2 : 8 * D * Js * mass ≤ 2 * M) (F2b : bc ≤ D * mass)
    (F2c : cd ≤ pl + bc) (F3 : M ≤ Js * cd + Js * (D * (X * b))) (hb : b ≤ 2 * w + 1 + h)
    (ht1 : 1 ≤ t) (ht : t ≤ tm) (hL1 : 16 * Js * D * X ≤ L) (hL2 : 64 * Js * D * Zc ≤ L)
    (hN1 : (56 * Js * D * tm * Zc + 8 * Js * D * X) * (2 * w + 1) < 4 * M) :
    D * t * (Zc * (4 * (2 * w + 1 + h) + 3)) < pl := by
  have G1 : 4 * (Js * bc) ≤ M := by
    have : 2 * D * (4 * (Js * bc)) ≤ 2 * D * M := by
      calc 2 * D * (4 * (Js * bc)) = 8 * D * Js * bc := by ring
        _ ≤ 8 * D * Js * (D * mass) := Nat.mul_le_mul_left _ F2b
        _ = D * (8 * D * Js * mass) := by ring
        _ ≤ D * (2 * M) := Nat.mul_le_mul_left _ F2
        _ = 2 * D * M := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have G2 : 16 * (Js * D * X * h) ≤ 2 * M := by
    calc 16 * (Js * D * X * h) = 16 * Js * D * X * h := by ring
      _ ≤ L * h := Nat.mul_le_mul_right _ hL1
      _ = L * 1 * h := by ring
      _ ≤ L * t * h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht1)
      _ ≤ 2 * M := F1
  have G3 : 64 * (Js * D * t * Zc * h) ≤ 2 * M := by
    calc 64 * (Js * D * t * Zc * h) = 64 * Js * D * Zc * (t * h) := by ring
      _ ≤ L * (t * h) := Nat.mul_le_mul_right _ hL2
      _ = L * t * h := by ring
      _ ≤ 2 * M := F1
  have G4 : Js * (D * (X * b)) ≤ Js * D * X * (2 * w + 1) + Js * D * X * h := by
    calc Js * (D * (X * b)) ≤ Js * (D * (X * (2 * w + 1 + h))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))
      _ = _ := by ring
  have G5 : Js * D * t * Zc * (2 * w + 1) ≤ Js * D * tm * Zc * (2 * w + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
  have G6 : Js * cd ≤ Js * pl + Js * bc := by
    calc Js * cd ≤ Js * (pl + bc) := Nat.mul_le_mul_left _ F2c
      _ = _ := by ring
  have G7 : Js * D * t * Zc ≤ Js * D * t * Zc * (2 * w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have key : Js * (D * t * (Zc * (4 * (2 * w + 1 + h) + 3))) < Js * pl := by
    have e : Js * (D * t * (Zc * (4 * (2 * w + 1 + h) + 3))) =
        4 * (Js * D * t * Zc * (2 * w + 1)) + 3 * (Js * D * t * Zc) +
          4 * (Js * D * t * Zc * h) := by ring
    have e2 : (56 * Js * D * tm * Zc + 8 * Js * D * X) * (2 * w + 1) =
        56 * (Js * D * tm * Zc * (2 * w + 1)) + 8 * (Js * D * X * (2 * w + 1)) := by ring
    rw [e]
    rw [e2] at hN1
    generalize Js * D * t * Zc * (2 * w + 1) = p1 at *
    generalize Js * D * tm * Zc * (2 * w + 1) = p2 at *
    generalize Js * D * t * Zc * h = u at *
    generalize Js * D * t * Zc = v at *
    generalize Js * D * X * (2 * w + 1) = q at *
    generalize Js * D * X * h = r at *
    generalize Js * (D * (X * b)) = z at *
    generalize Js * cd = jc at *
    generalize Js * pl = jp at *
    generalize Js * bc = jb at *
    omega
  exact Nat.lt_of_mul_lt_mul_left key

open Classical in
/-- **The union-closed witness from the candidate inequality and the local lemma.** -/
theorem closedWitnessU_of_cand {F : Finset (Pattern n)} (hm : TwoMeet F)
    (hne : ∀ Q ∈ F, Q.support.Nonempty) (h3 : ∀ Q ∈ F, Q.support.card = 3) {D d R ν : ℕ}
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * D < d) (hν : ∀ x, (nbhd F x).card ≤ ν) (hD0 : 0 < D)
    {ρ : Pattern n} {Rp k : ℕ} (hP : PeelRel F ρ Rp (2 * (d * (3 * D + 3))))
    (hk : 2 * (2 * (d * (3 * D + 3)) * k) ≤ Rp) (hck : 1 ≤ 2 * (d * (3 * D + 3)) * k)
    {A : Pattern n} {σ : LitSubst n} {w : ℕ} (hAw : A.width ≤ w)
    (hρw : ρ.support.card ≤ w + 1)
    (hmem : ∀ E : Finset (Fin n), E.card ≤ 2 * (d * (3 * D + 3)) * k →
      BSat F E (A.fixed ∪ ρ.fixed))
    {Js L θ₁ s : ℕ} (hJs : 0 < Js) (hθ₁ : 1 ≤ θ₁)
    (hL3 : BlockSat3 F s) (hs4 : 4 * (d * (3 * D + 3)) ≤ s)
    (hsR : s ≤ 2 * (d * (3 * D + 3)) * k)
    (hRR : D * (4 * (d * (3 * D + 3) * k)) ≤ R)
    (hcand : ∀ (B₀ : Finset (Fin n)) (s₀ : Finset (Fin n × Bool)), B₀ ⊆ litVars s₀ →
      (∀ E : Finset (Fin n), E.card ≤ 2 * (d * (3 * D + 3)) * k → BSat F E s₀) →
      ν ^ Js * B₀.card ≤ 2 * (d * (3 * D + 3)) * k →
      (nrMovedSet σ).card ≤ Js * (candSet F σ B₀ s₀).card + Js * (D * (ν ^ Js * B₀.card)))
    (hL1 : 16 * Js * D * ν ^ Js ≤ L)
    (hL2 : 64 * Js * D * (ν ^ (2 * s + 2) * (1 + ν * (d * (3 * D + 3)))) ≤ L)
    (hX7 : 7 ≤ ν ^ Js) (hwk : ν ^ Js * (2 * w + 1) ≤ k)
    (hhub : 16 * n * ν ^ Js ≤ L * θ₁ * k)
    (hN1 : (56 * Js * D * (θ₁ * L ^ (8 * D * Js)) *
        (ν ^ (2 * s + 2) * (1 + ν * (d * (3 * D + 3)))) + 8 * Js * D * ν ^ Js) * (2 * w + 1) <
      4 * (nrMovedSet σ).card) :
    ClosedWitnessU F ρ (2 * (d * (3 * D + 3)) * k) A σ := by
  have hL0 : 0 < L := by
    have : 0 < 16 * Js * D * ν ^ Js := by positivity
    omega
  have hc1 : 1 ≤ d * (3 * D + 3) := Nat.mul_pos (by omega) (by omega)
  -- hubs and bands
  obtain ⟨t, ht1, ht2, hband, hhubs⟩ := exists_band σ hθ₁ hL0 (J := 8 * D * Js) (by positivity)
  have ht0 : 1 ≤ t := hθ₁.trans ht1
  set band := univ.filter (fun y => t < (preim σ y).card ∧ (preim σ y).card ≤ L * t) with hbd
  set Hs := univ.filter (fun y => L * t < (preim σ y).card) with hHs
  have hMn : (nrMovedSet σ).card ≤ n := by
    simpa using card_le_univ (nrMovedSet σ)
  have k7 : 7 * (2 * w + 1) ≤ k := (Nat.mul_le_mul_right _ hX7).trans hwk
  have hh8 : 8 * ν ^ Js * Hs.card ≤ k := by
    have h1 : L * θ₁ * Hs.card ≤ 2 * n :=
      calc L * θ₁ * Hs.card ≤ L * t * Hs.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht1)
        _ ≤ 2 * (nrMovedSet σ).card := hhubs
        _ ≤ 2 * n := by omega
    have h2 : L * θ₁ * (8 * ν ^ Js * Hs.card) ≤ L * θ₁ * k :=
      calc L * θ₁ * (8 * ν ^ Js * Hs.card) = 8 * ν ^ Js * (L * θ₁ * Hs.card) := by ring
        _ ≤ 8 * ν ^ Js * (2 * n) := Nat.mul_le_mul_left _ h1
        _ = 16 * n * ν ^ Js := by ring
        _ ≤ L * θ₁ * k := hhub
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hL0 hθ₁)
  have hh56 : 56 * Hs.card ≤ k := by
    have : 8 * 7 * Hs.card ≤ 8 * ν ^ Js * Hs.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX7)
    omega
  -- the hubs are fixed inside the family
  set fam := dupFamily F hm hne ρ hP hk hck with hfam
  have hAmem : fam.mem A := ⟨by omega, hmem⟩
  obtain ⟨β, hβ, hAβ, hβw, hHβ⟩ := fam.extend_to Hs hAmem (by omega)
  obtain ⟨-, hβsat⟩ := hβ
  set s₀ := β.fixed ∪ ρ.fixed with hs₀
  set B₀ := β.support ∪ ρ.support with hB₀
  have hlv : litVars s₀ = B₀ := by
    simp only [hs₀, hB₀, litVars, Pattern.support, image_union]
  have hβc : β.support.card ≤ β.width := card_image_le
  have hB₀c : B₀.card ≤ 2 * w + 1 + Hs.card := by
    have : B₀.card ≤ β.support.card + ρ.support.card := card_union_le _ _
    omega
  have hXB : ν ^ Js * B₀.card ≤ 2 * (d * (3 * D + 3)) * k := by
    have h1 : ν ^ Js * B₀.card ≤ ν ^ Js * (2 * w + 1) + ν ^ Js * Hs.card := by
      calc ν ^ Js * B₀.card ≤ ν ^ Js * (2 * w + 1 + Hs.card) := Nat.mul_le_mul_left _ hB₀c
        _ = _ := by ring
    have h2 : 2 * 1 * k ≤ 2 * (d * (3 * D + 3)) * k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc1)
    have h3 : 1 * (ν ^ Js * Hs.card) ≤ 8 * (ν ^ Js * Hs.card) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 8 * (ν ^ Js * Hs.card) = 8 * ν ^ Js * Hs.card := by ring
    omega
  have hstar := hcand B₀ s₀ hlv.ge hβsat hXB
  -- the pool
  set pat : Pattern n → Pattern n := fun Q =>
    if h : Contra (σ.pull Q.fixed) then Pattern.empty n else ofLits (σ.pull Q.fixed) h with hpatdef
  have hpat : ∀ Q ∈ excSet F σ, (pat Q).fixed = σ.pull Q.fixed := by
    intro Q hQ
    have hnc : ¬ Contra (σ.pull Q.fixed) := fun h => (mem_excSet.mp hQ).2 (Or.inr (Or.inl h))
    simp only [hpatdef, dif_neg hnc, ofLits_fixed]
  set pool := (candSet F σ B₀ s₀).filter
    (fun Q => ¬ ∃ y ∈ band, y ∈ litVars (σ.pull Q.fixed)) with hpool
  have hpe : ∀ Q ∈ pool, Q ∈ excSet F σ := fun Q hQ => (mem_candSet.mp (mem_filter.mp hQ).1).1
  have hcdpl : (candSet F σ B₀ s₀).card ≤ pool.card +
      (F.filter fun Q => ∃ y ∈ band, y ∈ litVars (σ.pull Q.fixed)).card := by
    refine (card_le_card fun Q hQ => ?_).trans (card_union_le _ _)
    by_cases hb : ∃ y ∈ band, y ∈ litVars (σ.pull Q.fixed)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_excSet.mp (mem_candSet.mp hQ).1).1, hb⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hQ, hb⟩)
  have hbc := card_readers_le hdeg σ band
  have hpl := pool_arith (X := ν ^ Js) (w := w) hD0 hhubs hband hbc hcdpl hstar hB₀c ht0 ht2
    hL1 hL2 hN1
  -- the count
  have hb4 : 4 * (2 * w + 1 + Hs.card) + 3 ≤ 2 * k := by omega
  have hcm : d * (3 * D + 3) * (2 * w + 1 + Hs.card + 3 * (2 * w + 1 + Hs.card + 1)) ≤
      2 * (d * (3 * D + 3)) * k := by
    calc d * (3 * D + 3) * (2 * w + 1 + Hs.card + 3 * (2 * w + 1 + Hs.card + 1))
        = d * (3 * D + 3) * (4 * (2 * w + 1 + Hs.card) + 3) := by ring
      _ ≤ d * (3 * D + 3) * (2 * k) := Nat.mul_le_mul_left _ hb4
      _ = _ := by ring
  obtain ⟨Q, hQ, B, E, v, hcl, hvs, hvE, hvτ, hsub⟩ := count_forced_values
    (R' := 2 * (d * (3 * D + 3)) * k) (s := s) (θ := D * t)
    (b₀ := 2 * w + 1 + Hs.card) (m := 2 * w + 1 + Hs.card + 1) (pool := pool) (pat := pat)
    h3 hdeg hlit hexp hd hν hsR hlv.le hB₀c
    (fun E hE => hβsat E (hE.trans hcm))
    (by
      refine le_trans (Nat.mul_le_mul_left D (Nat.add_le_add_right hcm _)) (le_trans
          (le_of_eq ?_) hRR)
      ring)
    (fun Q hQ => by
      have h1 : (pat Q).support.card ≤ (pat Q).fixed.card := card_image_le
      rw [hpat Q (hpe Q hQ)] at h1
      have h2 := card_pull_le σ Q.fixed
      have h3' := fixed_card_eq (h3 Q (mem_excSet.mp (hpe Q hQ)).1)
      omega)
    (fun Q hQ ib hib hiB => by
      rw [hpat Q (hpe Q hQ)] at hib
      exact (mem_candSet.mp (mem_filter.mp hQ).1).2 ib hib hiB)
    (fun y hyB => by
      by_cases hyt : t < (preim σ y).card
      · have hyH : ¬ L * t < (preim σ y).card := fun hh =>
          hyB (mem_union_left _ (hHβ (mem_filter.mpr ⟨mem_univ _, hh⟩)))
        have hyband : y ∈ band := mem_filter.mpr ⟨mem_univ _, hyt, not_lt.mp hyH⟩
        have : pool.filter (fun Q => y ∈ (pat Q).support) = ∅ := by
          refine filter_eq_empty_iff.mpr fun Q hQ hy => (mem_filter.mp hQ).2 ⟨y, hyband, ?_⟩
          rw [← hpat Q (hpe Q hQ)]
          exact hy
        rw [this]
        simp
      · have hsub : pool.filter (fun Q => y ∈ (pat Q).support) ⊆
            F.filter fun Q => ∃ y' ∈ ({y} : Finset (Fin n)), y' ∈ litVars (σ.pull Q.fixed) := by
          intro Q hQ
          obtain ⟨hQp, hy⟩ := mem_filter.mp hQ
          refine mem_filter.mpr ⟨(mem_excSet.mp (hpe Q hQp)).1, y, mem_singleton_self y, ?_⟩
          rw [← hpat Q (hpe Q hQp)]
          exact hy
        have h1 := (card_le_card hsub).trans (card_readers_le hdeg σ {y})
        rw [sum_singleton] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (not_lt.mp hyt)))
    (fun Q hQ N hN => by
      have hQe := hpe Q hQ
      refine hL3 (pat Q) ?_ (fun Q' hQ' hsub' => (mem_excSet.mp hQe).2
        (Or.inr (Or.inr ⟨Q', hQ', by rw [← hpat Q hQe]; exact hsub'⟩))) N hN
      rw [hpat Q hQe]
      exact (card_pull_le σ Q.fixed).trans (fixed_card_eq (h3 Q (mem_excSet.mp hQe).1)).le)
    (by
      refine lt_of_le_of_lt (le_of_eq ?_) hpl
      ring)
    (by
      have h1 : d * (3 * D + 3) * (2 * w + 1 + Hs.card + 3 * (2 * w + 1 + Hs.card + 1)) <
          (2 * w + 1 + Hs.card + 1) * (4 * (d * (3 * D + 3)) + 1) := by
        generalize d * (3 * D + 3) = c
        generalize 2 * w + 1 + Hs.card = b
        have : (b + 1) * (4 * c + 1) = c * (b + 3 * (b + 1)) + (b + c + 1) := by ring
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega)))
  have hQe := hpe Q hQ
  obtain ⟨hQF, hnok⟩ := mem_excSet.mp hQe
  rw [hpat Q hQe] at hvτ
  refine ⟨B, E, v, Q, hcl, fun ib hib => hvs ib (mem_union_right _ hib), hvE,
    fun ib hib => hvs ib (mem_union_left _ (hAβ hib)), hQF,
    covers_apply_of_pull (fun hK => hnok (Or.inl hK)) hvτ, ?_⟩
  have hpsup : litVars (σ.pull Q.fixed) = (pat Q).support := by
    unfold Pattern.support litVars
    rw [hpat Q hQe]
  rw [hpsup]
  refine union_subset (union_subset ?_ (subset_union_right.trans hsub)) ?_
  · exact (support_mono hAβ).trans (subset_union_left.trans (subset_union_left.trans hsub))
  · exact subset_union_right.trans (subset_union_left.trans hsub)

end Critical

end Cnf

end Redundancy
