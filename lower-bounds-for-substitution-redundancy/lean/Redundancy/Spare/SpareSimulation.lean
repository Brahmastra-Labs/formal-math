import Redundancy.InPlace.RatSimulation

/-!
# In-place runs with a fixed set of names

In-place extended resolution runs that define only names of a set `X`, short derivations by
resolution, and wide conjunctions with two names. Used for Theorem 7 and
the supporting statement `PoolLowerBound` on the pool of in-place extended resolution (not in
the paper).
-/

/-! ## The replay of DRAT⁻ keeps the spare variables

replays a DRAT⁻ run by an in-place ER
run with two spare names. Here the same replay is done with the set of defined names recorded.

* `RReach X G G' j`: an `ERLive X` run from `G` to `G'` with at most `j` steps. `RSv X`: short
  sieve derivations (no definition at all). -/

namespace Redundancy

namespace LiftedOrdering

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER

variable {M : ℕ} {X : Finset (Fin M)}

/-! ### Runs with their spare variables -/

/-- **An in-place ER run of at most `j` steps that defines only names of `X`.** -/
def RReach (X : Finset (Fin M)) (G G' : Finset (Pattern M)) (j : ℕ) : Prop :=
  ∃ j', j' ≤ j ∧ ERLive X G G' j'

theorem RReach.refl (G : Finset (Pattern M)) : RReach X G G 0 := ⟨0, le_rfl, .start⟩

theorem RReach.mono {G G' : Finset (Pattern M)} {j j' : ℕ} (h : RReach X G G' j) (hj : j ≤ j') :
    RReach X G G' j' := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi.trans hj, h⟩

theorem RReach.trans {A B C : Finset (Pattern M)} {j k : ℕ} (h : RReach X A B j)
    (h' : RReach X B C k) : RReach X A C (j + k) := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨i', hi', h'⟩ := h'
  exact ⟨i + i', by omega, erLive_trans h h'⟩

theorem RReach.card_le {G G' : Finset (Pattern M)} {j : ℕ} (h : RReach X G G' j) :
    G'.card ≤ G.card + j := by
  obtain ⟨i, hi, h⟩ := h
  have := erLive_card_le h
  omega

theorem RReach.sieve {G : Finset (Pattern M)} {A : Pattern M} (h : FamilySieveStep G A) :
    RReach X G (insert A G) 1 := ⟨1, le_rfl, ERLive.start.sieve h⟩

/-- Passing to a sub-family costs at most one step per face. -/
theorem RReach.restrict {G G' : Finset (Pattern M)} (h : G' ⊆ G) : RReach X G G' G.card := by
  have h1 := erLive_sdiff (ERLive.start (X := X) (base := G)) (G \ G')
  rw [Finset.sdiff_sdiff_eq_self h] at h1
  exact ⟨_, by have := card_le_card (sdiff_subset (s := G) (t := G')); omega, h1⟩

theorem RReach.define {G : Finset (Pattern M)} (z a b : Fin M) (g : Bool → Bool → Bool)
    (hzX : z ∈ X) (ha : a ≠ z) (hb : b ≠ z) (hz : ∀ Q ∈ G, z ∉ Q.support) :
    RReach X G (G ∪ defBlankets z a b g) 4 :=
  ⟨4, le_rfl, by simpa using ERLive.start.define z a b g hzX ha hb hz⟩

/-- **A short sieve derivation.** Over any family containing `G`, the face `Q` is written by
at most `c` sieve steps. -/
def RSv (X : Finset (Fin M)) (G : Finset (Pattern M)) (Q : Pattern M) (c : ℕ) : Prop :=
  ∀ G', G ⊆ G' → ∃ G'', G' ⊆ G'' ∧ Q ∈ G'' ∧ RReach X G' G'' c

theorem RSv.mono {G G₁ : Finset (Pattern M)} {Q : Pattern M} {c c₁ : ℕ} (h : RSv X G Q c)
    (hG : G ⊆ G₁) (hc : c ≤ c₁) : RSv X G₁ Q c₁ := fun G' hG' => by
  obtain ⟨G'', h1, h2, h3⟩ := h G' (hG.trans hG')
  exact ⟨G'', h1, h2, h3.mono hc⟩

theorem RSv.step {G : Finset (Pattern M)} {Q : Pattern M} (h : FamilySieveStep G Q) :
    RSv X G Q 1 := fun G' hG =>
  ⟨insert Q G', subset_insert _ _, mem_insert_self _ _, RReach.sieve (sieve_mono hG h)⟩

theorem RSv.andThen {G : Finset (Pattern M)} {Q R : Pattern M} {c d : ℕ} (h : RSv X G Q c)
    (h' : RSv X (insert Q G) R d) : RSv X G R (c + d) := fun G' hG => by
  obtain ⟨G₁, h1, h2, h3⟩ := h G' hG
  obtain ⟨G₂, h4, h5, h6⟩ := h' G₁ (insert_subset h2 (hG.trans h1))
  exact ⟨G₂, h1.trans h4, h5, h3.trans h6⟩

/-- A sieve step that splits `Q` along the variable `i`. -/
theorem RSv.split {G : Finset (Pattern M)} {Q : Pattern M} (i : Fin M) (b : Bool)
    (ha : ∃ P ∈ G, ∀ v : Vertex M, Q.Covers v → v i = b → P.Covers v)
    (hb : ∃ P ∈ G, ∀ v : Vertex M, Q.Covers v → v i = !b → P.Covers v) : RSv X G Q 1 := by
  obtain ⟨Pa, hPa, ca⟩ := ha
  obtain ⟨Pb, hPb, cb⟩ := hb
  cases b
  · exact RSv.step (Or.inr ⟨i, Pa, hPa, Pb, hPb, fun v hv => ca v hv.1 hv.2,
      fun v hv => cb v hv.1 hv.2⟩)
  · exact RSv.step (Or.inr ⟨i, Pb, hPb, Pa, hPa, fun v hv => cb v hv.1 hv.2,
      fun v hv => ca v hv.1 hv.2⟩)

/-- Writing a whole set of faces, each by a short sieve derivation. -/
theorem RSv.all {G : Finset (Pattern M)} {c : ℕ} (K : Finset (Pattern M))
    (hK : ∀ Q ∈ K, RSv X G Q c) :
    ∀ G', G ⊆ G' → ∃ G'', G' ⊆ G'' ∧ K ⊆ G'' ∧ RReach X G' G'' (K.card * c) := by
  induction K using Finset.induction_on with
  | empty => exact fun G' _ => ⟨G', subset_rfl, empty_subset _, by simpa using RReach.refl G'⟩
  | insert Q K hQ ih =>
    intro G' hG
    obtain ⟨G₁, h1, h2, h3⟩ := ih (fun R hR => hK R (mem_insert_of_mem hR)) G' hG
    obtain ⟨G₂, h4, h5, h6⟩ := hK Q (mem_insert_self _ _) G₁ (hG.trans h1)
    refine ⟨G₂, h1.trans h4, insert_subset h5 (h2.trans h4), (h3.trans h6).mono ?_⟩
    rw [card_insert_of_notMem hQ, Nat.add_one_mul]

/-! ### Faces and corners -/

/-- **A wide conjunction with two names.** If no face of `H` reads `a` or `b`, the wide
definition of "every variable of `U` has its value in `w`" is reached for one of the two names,
by binary gates only; the other name is unread again at the end. -/
theorem wide_andX {H : Finset (Pattern M)} {a b : Fin M} (hab : a ≠ b) (haX : a ∈ X)
    (hbX : b ∈ X)
    (hHa : ∀ Q ∈ H, a ∉ Q.support) (hHb : ∀ Q ∈ H, b ∉ Q.support) (w : Vertex M) :
    ∀ U : Finset (Fin M), a ∉ U → b ∉ U →
      ∃ t s, ((t = a ∧ s = b) ∨ (t = b ∧ s = a)) ∧
        RReach X H (H ∪ wide t U w) ((U.card + 1) * (H.card + 3 * M + 20)) := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, ?_⟩
    have h1 := RReach.define (G := H) a b b (fun _ _ => true) haX hab.symm hab.symm hHa
    set S1 := H ∪ defBlankets a b b (fun _ _ => true) with hS1
    have hD : defBlankets a b b (fun _ _ => true) ⊆ S1 := subset_union_right
    have h2 : RSv X S1 (wT1 a ∅ w) 1 := by
      refine RSv.split b false ?_ ?_
      · obtain ⟨P, hP, hc⟩ := blanket_covers (α := false) (β := false) (γ := false) hD
          hab.symm hab.symm (fun _ => rfl) (by simp)
        exact ⟨P, hP, fun v hv hvb => hc v ((wT1_covers (notMem_empty a)).mp hv).1 hvb hvb⟩
      · obtain ⟨P, hP, hc⟩ := blanket_covers (α := false) (β := true) (γ := true) hD
          hab.symm hab.symm (fun _ => rfl) (by simp)
        exact ⟨P, hP, fun v hv hvb => hc v ((wT1_covers (notMem_empty a)).mp hv).1
          (by simpa using hvb) (by simpa using hvb)⟩
    obtain ⟨G₂, h3, h4, h5⟩ := h2 S1 subset_rfl
    have h6 : H ∪ wide a ∅ w ⊆ G₂ := by
      refine union_subset (subset_union_left.trans h3) ?_
      simp only [wide, image_empty, insert_empty_eq, singleton_subset_iff]
      exact h4
    have h7 := RReach.restrict (X := X) h6
    have hc1 := h1.card_le
    have hc2 := h5.card_le
    refine ((h1.trans h5).trans h7).mono ?_
    simp only [card_empty, zero_add, one_mul]
    omega
  | @insert i U hiU ih =>
    intro haU hbU
    have haU' : a ∉ U := fun h => haU (mem_insert_of_mem h)
    have hbU' : b ∉ U := fun h => hbU (mem_insert_of_mem h)
    obtain ⟨t, s, hts, hreach⟩ := ih haU' hbU'
    have hfacts : t ≠ s ∧ t ∉ insert i U ∧ s ∉ insert i U ∧ (∀ Q ∈ H, s ∉ Q.support) := by
      rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, haU, hbU, hHb⟩
      · exact ⟨hab.symm, hbU, haU, hHa⟩
    obtain ⟨hne, htU, hsU, hHs⟩ := hfacts
    have htU' : t ∉ U := fun h => htU (mem_insert_of_mem h)
    have hsU' : s ∉ U := fun h => hsU (mem_insert_of_mem h)
    have hit : i ≠ t := fun h => htU (h ▸ mem_insert_self _ _)
    have his : i ≠ s := fun h => hsU (h ▸ mem_insert_self _ _)
    refine ⟨s, t, hts.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩), ?_⟩
    set g : Bool → Bool → Bool := fun α β => α && (β == w i) with hg
    set S0 := H ∪ wide t U w with hS0
    have hS0s : ∀ Q ∈ S0, s ∉ Q.support := fun Q hQ => by
      rcases mem_union.mp hQ with hQ | hQ
      · exact hHs Q hQ
      · exact unread_wide hne.symm hsU' Q hQ
    have hsX : s ∈ X := by
      rcases hts with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
    have h1 := RReach.define (G := S0) s t i g hsX hne his hS0s
    set S1 := S0 ∪ defBlankets s t i g with hS1
    have hD : defBlankets s t i g ⊆ S1 := subset_union_right
    have hW : wide t U w ⊆ S1 := subset_union_right.trans subset_union_left
    have hti : t = i → ∀ β γ : Bool, β = γ → β = γ := fun _ _ _ h => h
    -- the helper face `s = 1, t = 0`
    set Y : Pattern M := Pattern.slice {s, t}
      (Function.update (Function.update w t false) s true) with hY
    have hYc : ∀ v : Vertex M, Y.Covers v ↔ v s = true ∧ v t = false := by
      intro v
      rw [hY, Pattern.slice_covers_iff]
      constructor
      · intro h
        refine ⟨by simpa using h s (by simp), ?_⟩
        simpa [Function.update_of_ne hne] using h t (by simp)
      · rintro ⟨h1, h2⟩ j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · simpa using h1
        · simpa [Function.update_of_ne hne] using h2
    have hYsv : RSv X S1 Y 1 := by
      refine RSv.split i false ?_ ?_
      · obtain ⟨P, hP, hc⟩ := blanket_covers (α := true) (β := false) (γ := false) hD
          hne his (fun h => absurd h.symm hit) (by simp [hg])
        exact ⟨P, hP, fun v hv hvi => hc v ((hYc v).mp hv).1 ((hYc v).mp hv).2 hvi⟩
      · obtain ⟨P, hP, hc⟩ := blanket_covers (α := true) (β := false) (γ := true) hD
          hne his (fun h => absurd h.symm hit) (by simp [hg])
        exact ⟨P, hP, fun v hv hvi => hc v ((hYc v).mp hv).1 ((hYc v).mp hv).2
          (by simpa using hvi)⟩
    obtain ⟨G₂, h3, h4, h5⟩ := hYsv S1 subset_rfl
    set B0 := insert Y S1 with hB0
    have hB0G : B0 ⊆ G₂ := insert_subset h4 h3
    have hK : ∀ Q ∈ wide s (insert i U) w, RSv X B0 Q 1 := by
      intro Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · -- the long face
        refine RSv.split t false ⟨wT1 t U w, mem_insert_of_mem (hW (mem_insert_self _ _)),
          fun v hv hvt => ?_⟩ ?_
        · have := (wT1_covers hsU).mp hv
          exact (wT1_covers htU').mpr ⟨hvt, fun j hj => this.2 j (mem_insert_of_mem hj)⟩
        · obtain ⟨P, hP, hc⟩ := blanket_covers (α := false) (β := true) (γ := w i) hD
            hne his (fun h => absurd h.symm hit) (by simp [hg])
          refine ⟨P, mem_insert_of_mem hP, fun v hv hvt => ?_⟩
          have := (wT1_covers hsU).mp hv
          exact hc v this.1 (by simpa using hvt) (this.2 i (mem_insert_self _ _))
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hQ
        have hjs : j ≠ s := fun h => hsU (h ▸ hj)
        rcases mem_insert.mp hj with rfl | hj
        · -- the new variable
          refine RSv.split t false ?_ ?_
          · obtain ⟨P, hP, hc⟩ := blanket_covers (α := true) (β := false) (γ := !w j) hD
              hne his (fun h => absurd h.symm hit) (by simp [hg])
            refine ⟨P, mem_insert_of_mem hP, fun v hv hvt => ?_⟩
            have := (wT3_covers hjs).mp hv
            exact hc v this.1 hvt this.2
          · obtain ⟨P, hP, hc⟩ := blanket_covers (α := true) (β := true) (γ := !w j) hD
              hne his (fun h => absurd h.symm hit) (by simp [hg])
            refine ⟨P, mem_insert_of_mem hP, fun v hv hvt => ?_⟩
            have := (wT3_covers hjs).mp hv
            exact hc v this.1 (by simpa using hvt) this.2
        · -- an old variable
          have hjt : j ≠ t := fun h => htU' (h ▸ hj)
          refine RSv.split t true ⟨wT3 t w j, mem_insert_of_mem
            (hW (mem_insert_of_mem (mem_image_of_mem _ hj))), fun v hv hvt => ?_⟩
            ⟨Y, mem_insert_self _ _, fun v hv hvt => ?_⟩
          · have := (wT3_covers hjs).mp hv
            exact (wT3_covers hjt).mpr ⟨hvt, this.2⟩
          · have := (wT3_covers hjs).mp hv
            exact (hYc v).mpr ⟨this.1, by simpa using hvt⟩
    obtain ⟨G₃, h6, h7, h8⟩ := RSv.all _ hK G₂ hB0G
    have hsub : H ∪ wide s (insert i U) w ⊆ G₃ :=
      union_subset ((subset_union_left.trans subset_union_left).trans (h3.trans h6)) h7
    have h9 := RReach.restrict (X := X) hsub
    have hc0 : S0.card ≤ H.card + (U.card + 1) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_wide_le t U w) _)
    have hc1 := h1.card_le
    have hc2 := h5.card_le
    have hc3 := h8.card_le
    have hcK := card_wide_le s (insert i U) w
    have hcU := card_le_cube (insert i U)
    rw [card_insert_of_notMem hiU] at hcK hcU ⊢
    rw [mul_one] at h8 hc3
    refine (hreach.trans (((h1.trans h5).trans h8).trans h9)).mono ?_
    rw [Nat.add_one_mul (U.card + 1)]
    generalize (U.card + 1) * (H.card + 3 * M + 20) = Z
    omega

/-! ### A RAT line with two spare names: the names it defines -/

/-! ### DRAT⁻ inside in-place ER with two spare names -/

/-! ### DRAT⁻ with spare variables in `X`, replayed -/

/-! ### No spare variable: resolution, in the own cube -/

end LiftedOrdering

end Redundancy
