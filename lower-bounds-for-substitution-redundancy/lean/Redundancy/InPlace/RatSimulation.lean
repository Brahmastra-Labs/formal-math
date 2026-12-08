import Redundancy.InPlace.Defs
import Redundancy.InPlace.FreeCost

/-!
# In-place simulation of RAT steps

A RAT step is simulated by in-place extended resolution with two spare names and polynomially many
steps. Serves Theorem 7(a).
-/

/-! ## DRAT⁻ runs inside in-place ER with two spare names

* `Reach G G' j`: an `ERLive univ` run from `G` to `G'` with at most `j` steps.
  `Sv G Q c`: the face `Q` can be written by at most `c` sieve steps over any family that
  contains `G`.
* `wide_and`: with two unread names `a, b`, the wide definition
  `t ↔ (every switch of U has its value in w)` is reached, for `t` one of the two names, by
  binary gates only. The accumulator moves back and forth between the two names.
* `rename_reach`: a live name `s` is moved to an unread name `x` (define `x ↔ s`,
  rewrite every face, erase the faces reading `s`).
* **`inPlace_simulates_rat_step`**: a RAT line `A` on the literal `x = c` is replayed with two
  unread
  names. Define `t ↔ (A without x is violated)` and `s ↔ (x = c) ∨ t`. Rewrite every face that
  reads `x` with `s` in its place; this is where the RAT condition is used. Erase the faces
  reading `x` or `t`. Then move `s` back to `x`. Both spare names are unread again.
* **`reach_of_dratMinus`**, **`erLive_of_dratMinus`**: a DRAT⁻ derivation of `k` steps
  from `F` gives an `ERLive univ` run on the `(n + 2)`-cube between the lifted families, with
  at most `k · ratCost (n + 2) (|F| + k)` steps, where `ratCost M h = O((M + 1)(h + M))`. -/

namespace Redundancy

namespace InPlaceER

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER

variable {M : ℕ}

/-! ### Runs and sieve derivations -/

/-- Runs compose. -/
theorem erLive_trans {X : Finset (Fin M)} {A B C : Finset (Pattern M)} {j k : ℕ}
    (h : ERLive X A B j) (h' : ERLive X B C k) : ERLive X A C (j + k) := by
  induction h' with
  | start => exact h
  | sieve _ hs ih => exact ih.sieve hs
  | del P _ ih => exact ih.del P
  | define z a b g _ hz ha hb hu ih => exact ih.define z a b g hz ha hb hu

/-- A run of `k` steps adds at most `k` faces. -/
theorem erLive_card_le {X : Finset (Fin M)} {A B : Finset (Pattern M)} {k : ℕ}
    (h : ERLive X A B k) : B.card ≤ A.card + k := by
  induction h with
  | start => omega
  | @sieve G k P _ _ ih => have := card_insert_le P G; omega
  | @del G k P _ ih => have := card_erase_le (s := G) (a := P); omega
  | @define G k z a b g _ _ _ _ _ ih =>
    have := card_union_le G (defBlankets z a b g)
    have := card_defBlankets_le z a b g
    omega

/-- Erasing a set of faces costs one step per face. -/
theorem erLive_sdiff {X : Finset (Fin M)} {A B : Finset (Pattern M)} {k : ℕ}
    (h : ERLive X A B k) (s : Finset (Pattern M)) : ERLive X A (B \ s) (k + s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    rw [sdiff_insert, card_insert_of_notMem ha, ← add_assoc]
    exact .del a ih

/-- **An in-place ER run of at most `j` steps** from `G` to `G'`: sieve steps, erasures, and
definitions of unread variables, all inside the one cube. -/
def Reach (G G' : Finset (Pattern M)) (j : ℕ) : Prop := ∃ j', j' ≤ j ∧ ERLive univ G G' j'

theorem Reach.refl (G : Finset (Pattern M)) : Reach G G 0 := ⟨0, le_rfl, .start⟩

theorem Reach.mono {G G' : Finset (Pattern M)} {j j' : ℕ} (h : Reach G G' j) (hj : j ≤ j') :
    Reach G G' j' := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi.trans hj, h⟩

theorem Reach.trans {A B C : Finset (Pattern M)} {j k : ℕ} (h : Reach A B j) (h' : Reach B C k) :
    Reach A C (j + k) := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨i', hi', h'⟩ := h'
  exact ⟨i + i', by omega, erLive_trans h h'⟩

theorem Reach.card_le {G G' : Finset (Pattern M)} {j : ℕ} (h : Reach G G' j) :
    G'.card ≤ G.card + j := by
  obtain ⟨i, hi, h⟩ := h
  have := erLive_card_le h
  omega

theorem Reach.sieve {G : Finset (Pattern M)} {A : Pattern M} (h : FamilySieveStep G A) :
    Reach G (insert A G) 1 := ⟨1, le_rfl, ERLive.start.sieve h⟩

/-- Passing to a sub-family costs at most one step per face. -/
theorem Reach.restrict {G G' : Finset (Pattern M)} (h : G' ⊆ G) : Reach G G' G.card := by
  have h1 := erLive_sdiff (ERLive.start (X := univ) (base := G)) (G \ G')
  rw [Finset.sdiff_sdiff_eq_self h] at h1
  exact ⟨_, by have := card_le_card (sdiff_subset (s := G) (t := G')); omega, h1⟩

theorem Reach.define {G : Finset (Pattern M)} (z a b : Fin M) (g : Bool → Bool → Bool)
    (ha : a ≠ z) (hb : b ≠ z) (hz : ∀ Q ∈ G, z ∉ Q.support) :
    Reach G (G ∪ defBlankets z a b g) 4 :=
  ⟨4, le_rfl, by simpa using ERLive.start.define z a b g (mem_univ z) ha hb hz⟩

/-- **A short sieve derivation.** Over any family containing `G`, the face `Q` is written by
at most `c` sieve steps. -/
def Sv (G : Finset (Pattern M)) (Q : Pattern M) (c : ℕ) : Prop :=
  ∀ G', G ⊆ G' → ∃ G'', G' ⊆ G'' ∧ Q ∈ G'' ∧ Reach G' G'' c

theorem Sv.of_mem {G : Finset (Pattern M)} {Q : Pattern M} (h : Q ∈ G) (c : ℕ) : Sv G Q c :=
  fun G' hG => ⟨G', subset_rfl, hG h, (Reach.refl G').mono (Nat.zero_le c)⟩

theorem Sv.mono {G G₁ : Finset (Pattern M)} {Q : Pattern M} {c c₁ : ℕ} (h : Sv G Q c)
    (hG : G ⊆ G₁) (hc : c ≤ c₁) : Sv G₁ Q c₁ := fun G' hG' => by
  obtain ⟨G'', h1, h2, h3⟩ := h G' (hG.trans hG')
  exact ⟨G'', h1, h2, h3.mono hc⟩

theorem Sv.step {G : Finset (Pattern M)} {Q : Pattern M} (h : FamilySieveStep G Q) :
    Sv G Q 1 := fun G' hG =>
  ⟨insert Q G', subset_insert _ _, mem_insert_self _ _, Reach.sieve (sieve_mono hG h)⟩

theorem Sv.andThen {G : Finset (Pattern M)} {Q R : Pattern M} {c d : ℕ} (h : Sv G Q c)
    (h' : Sv (insert Q G) R d) : Sv G R (c + d) := fun G' hG => by
  obtain ⟨G₁, h1, h2, h3⟩ := h G' hG
  obtain ⟨G₂, h4, h5, h6⟩ := h' G₁ (insert_subset h2 (hG.trans h1))
  exact ⟨G₂, h1.trans h4, h5, h3.trans h6⟩

/-- A sieve step that splits `Q` along the variable `i`. -/
theorem Sv.split {G : Finset (Pattern M)} {Q : Pattern M} (i : Fin M) (b : Bool)
    (ha : ∃ P ∈ G, ∀ v : Vertex M, Q.Covers v → v i = b → P.Covers v)
    (hb : ∃ P ∈ G, ∀ v : Vertex M, Q.Covers v → v i = !b → P.Covers v) : Sv G Q 1 := by
  obtain ⟨Pa, hPa, ca⟩ := ha
  obtain ⟨Pb, hPb, cb⟩ := hb
  cases b
  · exact Sv.step (Or.inr ⟨i, Pa, hPa, Pb, hPb, fun v hv => ca v hv.1 hv.2,
      fun v hv => cb v hv.1 hv.2⟩)
  · exact Sv.step (Or.inr ⟨i, Pb, hPb, Pa, hPa, fun v hv => cb v hv.1 hv.2,
      fun v hv => ca v hv.1 hv.2⟩)

/-- Writing a whole set of faces, each by a short sieve derivation. -/
theorem Sv.all {G : Finset (Pattern M)} {c : ℕ} (K : Finset (Pattern M))
    (hK : ∀ Q ∈ K, Sv G Q c) :
    ∀ G', G ⊆ G' → ∃ G'', G' ⊆ G'' ∧ K ⊆ G'' ∧ Reach G' G'' (K.card * c) := by
  induction K using Finset.induction_on with
  | empty => exact fun G' _ => ⟨G', subset_rfl, empty_subset _, by simpa using Reach.refl G'⟩
  | insert Q K hQ ih =>
    intro G' hG
    obtain ⟨G₁, h1, h2, h3⟩ := ih (fun R hR => hK R (mem_insert_of_mem hR)) G' hG
    obtain ⟨G₂, h4, h5, h6⟩ := hK Q (mem_insert_self _ _) G₁ (hG.trans h1)
    refine ⟨G₂, h1.trans h4, insert_subset h5 (h2.trans h4), (h3.trans h6).mono ?_⟩
    rw [card_insert_of_notMem hQ, Nat.add_one_mul]

/-- A checked sieve run is a run. -/
theorem reach_of_sieveChecked {G : Finset (Pattern M)} {L : List (Pattern M)}
    (h : FamilySieveChecked G L) :
    ∀ G', G ⊆ G' → Reach G' (G' ∪ L.toFinset) L.length := by
  induction h with
  | nil => exact fun G' _ => by simpa using Reach.refl G'
  | @cons A L _ hstep ih =>
    intro G' hG
    have h1 := ih G' hG
    have h2 : Reach (G' ∪ L.toFinset) (insert A (G' ∪ L.toFinset)) 1 :=
      Reach.sieve (sieve_mono (union_subset_union_left hG) hstep)
    have he : insert A (G' ∪ L.toFinset) = G' ∪ (A :: L).toFinset := by
      ext P
      simp only [mem_insert, mem_union, List.mem_toFinset, List.mem_cons]
      tauto
    rw [he] at h2
    simpa using h1.trans h2

/-- **A RUP line is a short sieve derivation.** -/
theorem Sv.rup {G : Finset (Pattern M)} {s : Finset (Fin M × Bool)} (h : UnitRefutable G s)
    {A : Pattern M} (hA : s ⊆ A.fixed) : Sv G A (M + 1) := fun G' hG => by
  obtain ⟨L, hL, hmem, hlen⟩ := h.exists_familySieveChecked A hA
  refine ⟨G' ∪ L.toFinset, subset_union_left, ?_, (reach_of_sieveChecked hL G' hG).mono
    (by omega)⟩
  rcases mem_union.mp hmem with h1 | h1
  · exact mem_union_left _ (hG h1)
  · exact mem_union_right _ h1

/-! ### Faces and corners -/

theorem covers_agree {P : Pattern M} {u v : Vertex M} (hu : P.Covers u)
    (h : ∀ i ∈ P.support, v i = u i) : P.Covers v := fun ib hib => by
  rw [h ib.1 ((P.mem_support_iff ib.1).mpr ⟨ib.2, hib⟩)]
  exact hu ib hib

theorem agree_of_covers {P : Pattern M} {u v : Vertex M} (hu : P.Covers u) (hv : P.Covers v)
    {i : Fin M} (hi : i ∈ P.support) : v i = u i := by
  obtain ⟨b, hb⟩ := (P.mem_support_iff i).mp hi
  rw [hv (i, b) hb, hu (i, b) hb]

theorem fixed_of_covers {P : Pattern M} {u : Vertex M} (hu : P.Covers u) {i : Fin M}
    (hi : i ∈ P.support) : (i, u i) ∈ P.fixed := by
  obtain ⟨b, hb⟩ := (P.mem_support_iff i).mp hi
  have : u i = b := hu (i, b) hb
  rwa [this]

theorem mem_support_of_fixed {P : Pattern M} {i : Fin M} {b : Bool} (h : (i, b) ∈ P.fixed) :
    i ∈ P.support := (P.mem_support_iff i).mpr ⟨b, h⟩

/-- A definition face lies over every corner with the given three values, when these values
break the definition. -/
theorem blanket_covers {G : Finset (Pattern M)} {z a b : Fin M} {g : Bool → Bool → Bool}
    (hD : defBlankets z a b g ⊆ G) (haz : a ≠ z) (hbz : b ≠ z) {α β γ : Bool}
    (hab : a = b → β = γ) (hne : α ≠ g β γ) :
    ∃ P ∈ G, ∀ v : Vertex M, v z = α → v a = β → v b = γ → P.Covers v := by
  set u : Vertex M := Function.update (Function.update (fun _ => γ) a β) z α with hu
  have hz : u z = α := by simp [hu]
  have ha : u a = β := by simp [hu, Function.update_of_ne haz]
  have hb : u b = γ := by
    by_cases h : b = a
    · rw [h, ha]; exact hab h.symm
    · simp [hu, Function.update_of_ne hbz, Function.update_of_ne h]
  refine ⟨Pattern.slice {z, a, b} u, hD (mem_defBlankets_of_ne (by rw [hz, ha, hb]; exact hne)),
    fun v h1 h2 h3 => (Pattern.slice_covers_iff _ _ _).mpr fun i hi => ?_⟩
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [h1, hz]
  · rw [h2, ha]
  · rw [h3, hb]

/-- Exchanging the names `x` and `s` in a face. -/
def ren (x s : Fin M) (P : Pattern M) : Pattern M := P.lift (Equiv.swap x s).toEmbedding

theorem ren_covers (x s : Fin M) (P : Pattern M) (v : Vertex M) :
    (ren x s P).Covers v ↔ P.Covers fun i => v (Equiv.swap x s i) :=
  Pattern.lift_covers _ _ _

theorem support_ren (x s : Fin M) (P : Pattern M) :
    (ren x s P).support = P.support.image (Equiv.swap x s) := support_lift _ _

theorem ren_eq_self {x s : Fin M} {P : Pattern M} (hx : x ∉ P.support) (hs : s ∉ P.support) :
    ren x s P = P := by
  have h := lift_congr (ρ := (Equiv.swap x s).toEmbedding) (ρ' := cubeEmb (le_refl M)) (P := P)
    fun i hi => by
      have h1 : i ≠ x := fun h => hx (h ▸ hi)
      have h2 : i ≠ s := fun h => hs (h ▸ hi)
      show Equiv.swap x s i = _
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      apply Fin.ext
      simp [cubeEmb]
  rw [ren, h, Pattern.lift_cubeEmb_refl]

theorem ren_ren (x s : Fin M) (P : Pattern M) : ren x s (ren x s P) = P := by
  rw [ren, ren, Pattern.lift_lift]
  have h := lift_congr (ρ := (Equiv.swap x s).toEmbedding.trans (Equiv.swap x s).toEmbedding)
    (ρ' := cubeEmb (le_refl M)) (P := P) fun i _ => by
      show Equiv.swap x s (Equiv.swap x s i) = _
      rw [Equiv.swap_apply_self]
      apply Fin.ext
      simp [cubeEmb]
  rw [h, Pattern.lift_cubeEmb_refl]

theorem mem_support_ren {x s : Fin M} {P : Pattern M} {i : Fin M} :
    i ∈ (ren x s P).support ↔ Equiv.swap x s i ∈ P.support := by
  rw [support_ren, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rwa [Equiv.swap_apply_self]
  · exact fun h => ⟨_, h, Equiv.swap_apply_self x s i⟩

/-! ### A wide conjunction by binary gates, with two names -/

/-- The face "`t` is false although every variable of `U` has its value in `w`". -/
def wT1 (t : Fin M) (U : Finset (Fin M)) (w : Vertex M) : Pattern M :=
  Pattern.slice (insert t U) (Function.update w t false)

/-- The face "`t` is true although the variable `i` does not have its value in `w`". -/
def wT3 (t : Fin M) (w : Vertex M) (i : Fin M) : Pattern M :=
  Pattern.slice {t, i} (Function.update (Function.update w i (!w i)) t true)

/-- **The wide definition** `t ↔ (every switch of U has its value in w)`. -/
def wide (t : Fin M) (U : Finset (Fin M)) (w : Vertex M) : Finset (Pattern M) :=
  insert (wT1 t U w) (U.image (wT3 t w))

theorem wT1_covers {t : Fin M} {U : Finset (Fin M)} {w v : Vertex M} (ht : t ∉ U) :
    (wT1 t U w).Covers v ↔ v t = false ∧ ∀ i ∈ U, v i = w i := by
  rw [wT1, Pattern.slice_covers_iff]
  constructor
  · intro h
    refine ⟨by simpa using h t (mem_insert_self _ _), fun i hi => ?_⟩
    have hne : i ≠ t := fun h => ht (h ▸ hi)
    simpa [Function.update_of_ne hne] using h i (mem_insert_of_mem hi)
  · rintro ⟨h1, h2⟩ i hi
    rcases mem_insert.mp hi with rfl | hi
    · simpa using h1
    · have hne : i ≠ t := fun h => ht (h ▸ hi)
      simpa [Function.update_of_ne hne] using h2 i hi

theorem wT3_covers {t i : Fin M} {w v : Vertex M} (hi : i ≠ t) :
    (wT3 t w i).Covers v ↔ v t = true ∧ v i = !w i := by
  rw [wT3, Pattern.slice_covers_iff]
  constructor
  · intro h
    refine ⟨by simpa using h t (by simp), ?_⟩
    simpa [Function.update_of_ne hi] using h i (by simp)
  · rintro ⟨h1, h2⟩ j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using h1
    · simpa [Function.update_of_ne hi] using h2

theorem card_wide_le (t : Fin M) (U : Finset (Fin M)) (w : Vertex M) :
    (wide t U w).card ≤ U.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

theorem unread_wide {t s : Fin M} {U : Finset (Fin M)} {w : Vertex M} (hst : s ≠ t)
    (hs : s ∉ U) : ∀ Q ∈ wide t U w, s ∉ Q.support := by
  intro Q hQ
  rcases mem_insert.mp hQ with rfl | hQ
  · rw [wT1, Pattern.slice_support]
    simp [hst, hs]
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
    rw [wT3, Pattern.slice_support]
    have : s ≠ i := fun h => hs (h ▸ hi)
    simp [hst, this]

theorem card_le_cube (U : Finset (Fin M)) : U.card ≤ M := by
  simpa using card_le_univ U

/-- **A wide conjunction with two names.** If no face of `H` reads `a` or `b`, the wide
definition of "every variable of `U` has its value in `w`" is reached for one of the two names,
by binary gates only; the other name is unread again at the end. -/
theorem wide_and {H : Finset (Pattern M)} {a b : Fin M} (hab : a ≠ b)
    (hHa : ∀ Q ∈ H, a ∉ Q.support) (hHb : ∀ Q ∈ H, b ∉ Q.support) (w : Vertex M) :
    ∀ U : Finset (Fin M), a ∉ U → b ∉ U →
      ∃ t s, ((t = a ∧ s = b) ∨ (t = b ∧ s = a)) ∧
        Reach H (H ∪ wide t U w) ((U.card + 1) * (H.card + 3 * M + 20)) := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, ?_⟩
    have h1 := Reach.define (G := H) a b b (fun _ _ => true) hab.symm hab.symm hHa
    set S1 := H ∪ defBlankets a b b (fun _ _ => true) with hS1
    have hD : defBlankets a b b (fun _ _ => true) ⊆ S1 := subset_union_right
    have h2 : Sv S1 (wT1 a ∅ w) 1 := by
      refine Sv.split b false ?_ ?_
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
    have h7 := Reach.restrict h6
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
    have h1 := Reach.define (G := S0) s t i g hne his hS0s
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
    have hYsv : Sv S1 Y 1 := by
      refine Sv.split i false ?_ ?_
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
    have hK : ∀ Q ∈ wide s (insert i U) w, Sv B0 Q 1 := by
      intro Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · -- the long face
        refine Sv.split t false ⟨wT1 t U w, mem_insert_of_mem (hW (mem_insert_self _ _)),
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
          refine Sv.split t false ?_ ?_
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
          refine Sv.split t true ⟨wT3 t w j, mem_insert_of_mem
            (hW (mem_insert_of_mem (mem_image_of_mem _ hj))), fun v hv hvt => ?_⟩
            ⟨Y, mem_insert_self _ _, fun v hv hvt => ?_⟩
          · have := (wT3_covers hjs).mp hv
            exact (wT3_covers hjt).mpr ⟨hvt, this.2⟩
          · have := (wT3_covers hjs).mp hv
            exact (hYc v).mpr ⟨this.1, by simpa using hvt⟩
    obtain ⟨G₃, h6, h7, h8⟩ := Sv.all _ hK G₂ hB0G
    have hsub : H ∪ wide s (insert i U) w ⊆ G₃ :=
      union_subset ((subset_union_left.trans subset_union_left).trans (h3.trans h6)) h7
    have h9 := Reach.restrict hsub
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

/-! ### Moving a live name to an unread one -/

/-- A face that does not read `s`, read with `x` and `s` exchanged, at a corner where the two
variables agree. -/
theorem covers_of_ren {P : Pattern M} {x s : Fin M} {v : Vertex M}
    (hv : (ren x s P).Covers v) (hxs : v x = v s) : P.Covers v := by
  refine covers_agree ((ren_covers x s P v).mp hv) fun i _ => ?_
  show v i = v (Equiv.swap x s i)
  by_cases hix : i = x
  · rw [hix, Equiv.swap_apply_left, hxs]
  · by_cases his : i = s
    · rw [his, Equiv.swap_apply_right, hxs]
    · rw [Equiv.swap_apply_of_ne_of_ne hix his]

/-- **Moving a name.** If no face of `K` reads `x`, the family with `s` renamed to `x` is
reached: define `x ↔ s`, rewrite each face that reads `s`, erase the rest. -/
theorem rename_reach {K : Finset (Pattern M)} {x s : Fin M} (hxs : x ≠ s)
    (hK : ∀ Q ∈ K, x ∉ Q.support) : Reach K (K.image (ren x s)) (3 * K.card + 8) := by
  set g : Bool → Bool → Bool := fun α _ => α with hg
  have h1 := Reach.define (G := K) x s s g hxs.symm hxs.symm hK
  set S1 := K ∪ defBlankets x s s g with hS1
  have hD : defBlankets x s s g ⊆ S1 := subset_union_right
  have hQ : ∀ Q ∈ K.image (ren x s), Sv S1 Q 1 := by
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hQ'
    by_cases hs : s ∈ Q.support
    · obtain ⟨b, hb⟩ := (Q.mem_support_iff s).mp hs
      have key : ∀ v : Vertex M, (ren x s Q).Covers v → v x = b := by
        intro v hv
        have := (ren_covers x s Q v).mp hv (s, b) hb
        simpa using this
      refine Sv.split s b ⟨Q, mem_union_left _ hQ, fun v hv hvs =>
        covers_of_ren hv ((key v hv).trans hvs.symm)⟩ ?_
      obtain ⟨P, hP, hc⟩ := blanket_covers (α := b) (β := !b) (γ := !b) hD hxs.symm hxs.symm
        (fun _ => rfl) (by cases b <;> simp [hg])
      exact ⟨P, hP, fun v hv hvs => hc v (key v hv) hvs hvs⟩
    · rw [ren_eq_self (hK Q hQ) hs]
      exact Sv.of_mem (mem_union_left _ hQ) 1
  obtain ⟨G₂, h2, h3, h4⟩ := Sv.all _ hQ S1 subset_rfl
  have h5 := Reach.restrict h3
  have hc1 := h1.card_le
  have hc2 := h4.card_le
  have hci : (K.image (ren x s)).card ≤ K.card := card_image_le
  rw [mul_one] at h4 hc2
  refine ((h1.trans h4).trans h5).mono ?_
  omega

/-! ### A RAT line with two spare names -/

/-- The gate `s ↔ (x = c) ∨ t`, with the value of `s` read as "`s = c`". -/
def orGate (c : Bool) : Bool → Bool → Bool := fun α β => if (α == c || β) then c else !c

theorem orGate_self (c τ : Bool) : orGate c c τ = c := by
  cases c <;> cases τ <;> rfl

theorem orGate_true (c ξ : Bool) : orGate c ξ true = c := by
  cases c <;> cases ξ <;> rfl

theorem orGate_not (c : Bool) : orGate c (!c) false = !c := by
  cases c <;> rfl

/-- A face that sets `x = ¬c`, with `x` renamed to `s`. -/
theorem sv_ren_neg {B : Finset (Pattern M)} {P E1 : Pattern M} {x s : Fin M} {c : Bool}
    (hP : P ∈ B) (hPx : (x, !c) ∈ P.fixed) (hE1 : E1 ∈ B)
    (hE1c : ∀ v : Vertex M, v s = !c → v x = c → E1.Covers v) : Sv B (ren x s P) 1 := by
  have vs : ∀ v : Vertex M, (ren x s P).Covers v → v s = !c := by
    intro v hv
    have := (ren_covers x s P v).mp hv (x, !c) hPx
    simpa using this
  refine Sv.split x (!c) ⟨P, hP, fun v hv hvx => covers_of_ren hv (hvx.trans (vs v hv).symm)⟩
    ⟨E1, hE1, fun v hv hvx => hE1c v (vs v hv) (by simpa using hvx)⟩

/-- A face that sets `x = c`, with `x` renamed to `s`, given a face `Pt` over the part where
`x = ¬c` and `t` is true. -/
theorem sv_ren_pos {B : Finset (Pattern M)} {P Pt : Pattern M} {x s t : Fin M} {c : Bool}
    (hsx : s ≠ x) (hts : t ≠ s) (htx : t ≠ x) (hP : P ∈ B) (hPs : s ∉ P.support)
    (hPx : (x, c) ∈ P.fixed) (hD : defBlankets s x t (orGate c) ⊆ B)
    {u vP : Vertex M} (hus : u s = c) (hux : u x = !c) (hvP : P.Covers vP)
    (huP : ∀ i ∈ P.support, i ≠ x → u i = vP i) (hPt : Pt ∈ B)
    (hPtc : ∀ v : Vertex M, (∀ i ∈ P.support, v i = u i) → v t = true → Pt.Covers v) :
    Sv B (ren x s P) 2 := by
  have hxP : x ∈ P.support := mem_support_of_fixed hPx
  have hren_u : (ren x s P).Covers u := by
    refine (ren_covers x s P u).mpr (covers_agree hvP fun i hi => ?_)
    show u (Equiv.swap x s i) = vP i
    by_cases hix : i = x
    · rw [hix, Equiv.swap_apply_left, hus]
      exact (hvP (x, c) hPx).symm
    · have his : i ≠ s := fun h => hPs (h ▸ hi)
      rw [Equiv.swap_apply_of_ne_of_ne hix his]
      exact huP i hi hix
  have hsR : s ∈ (ren x s P).support := by
    rw [mem_support_ren, Equiv.swap_apply_right]
    exact hxP
  set Zp : Pattern M := Pattern.slice (insert x (ren x s P).support) u with hZp
  have hZ : Sv B Zp 1 := by
    refine Sv.split t false ?_ ⟨Pt, hPt, fun v hv hvt => ?_⟩
    · obtain ⟨Q, hQ, hc⟩ := blanket_covers (α := c) (β := !c) (γ := false) hD hsx.symm hts
        (fun h => absurd h htx.symm) (by rw [orGate_not]; cases c <;> simp)
      refine ⟨Q, hQ, fun v hv hvt => ?_⟩
      have hz := (Pattern.slice_covers_iff _ _ _).mp hv
      exact hc v ((hz s (mem_insert_of_mem hsR)).trans hus)
        ((hz x (mem_insert_self _ _)).trans hux) hvt
    · have hz := (Pattern.slice_covers_iff _ _ _).mp hv
      refine hPtc v (fun i hi => ?_) (by simpa using hvt)
      by_cases hix : i = x
      · rw [hix]
        exact hz x (mem_insert_self _ _)
      · have his : i ≠ s := fun h => hPs (h ▸ hi)
        refine hz i (mem_insert_of_mem (mem_support_ren.mpr ?_))
        rwa [Equiv.swap_apply_of_ne_of_ne hix his]
  have vs : ∀ v : Vertex M, (ren x s P).Covers v → v s = c := by
    intro v hv
    have := (ren_covers x s P v).mp hv (x, c) hPx
    simpa using this
  refine hZ.andThen (Sv.split x c ⟨P, mem_insert_of_mem hP, fun v hv hvx =>
    covers_of_ren hv (hvx.trans (vs v hv).symm)⟩ ⟨Zp, mem_insert_self _ _, fun v hv hvx => ?_⟩)
  refine (Pattern.slice_covers_iff _ _ _).mpr fun i hi => ?_
  rcases mem_insert.mp hi with rfl | hi
  · rw [hvx, hux]
  · exact agree_of_covers hren_u hv hi

/-- **The RAT step, after the wide conjunction.** From `H` with the wide definition of
`t ↔ (A without x is violated)`, the family `insert A H` is reached. -/
theorem rat_core {H : Finset (Pattern M)} {A : Pattern M} {x : Fin M} {c : Bool} {t s : Fin M}
    {w : Vertex M} (hw : A.Covers w) (hts : t ≠ s) (htx : t ≠ x) (hsx : s ≠ x)
    (hHt : ∀ Q ∈ H, t ∉ Q.support) (hHs : ∀ Q ∈ H, s ∉ Q.support)
    (hAt : t ∉ A.support) (hAs : s ∉ A.support) (hAx : (x, !c) ∈ A.fixed)
    (hrat : ∀ P ∈ H, (x, c) ∈ P.fixed → UnitRefutable H (A.fixed ∪ P.fixed.erase (x, c))) :
    Reach (H ∪ wide t (A.support.erase x) w) (insert A H)
      ((H.card + 1) * (2 * M + 4) * 2 + 4 * H.card + M + 24) := by
  set U := A.support.erase x with hU
  have hwx : w x = !c := hw (x, !c) hAx
  have hxA : x ∈ A.support := mem_support_of_fixed hAx
  have htU : t ∉ U := fun h => hAt (mem_of_mem_erase h)
  have hsU : s ∉ U := fun h => hAs (mem_of_mem_erase h)
  have hxU : ∀ j ∈ U, j ≠ x := fun j hj => (mem_erase.mp hj).1
  set S0 := H ∪ wide t U w with hS0
  have hS0s : ∀ Q ∈ S0, s ∉ Q.support := fun Q hQ => by
    rcases mem_union.mp hQ with hQ | hQ
    · exact hHs Q hQ
    · exact unread_wide hts.symm hsU Q hQ
  have h1 := Reach.define (G := S0) s x t (orGate c) hsx.symm hts hS0s
  set S1 := S0 ∪ defBlankets s x t (orGate c) with hS1
  have hD : defBlankets s x t (orGate c) ⊆ S1 := subset_union_right
  have hH1 : H ⊆ S1 := subset_union_left.trans subset_union_left
  have hW : wide t U w ⊆ S1 := subset_union_right.trans subset_union_left
  have hxt : ∀ β γ : Bool, x = t → β = γ := fun _ _ h => absurd h htx.symm
  -- two helper faces
  set E1 : Pattern M := Pattern.slice {s, x}
    (Function.update (Function.update w x c) s (!c)) with hE1
  have hE1c : ∀ v : Vertex M, v s = !c → v x = c → E1.Covers v := by
    intro v h1 h2
    rw [hE1, Pattern.slice_covers_iff]
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using h1
    · simpa [Function.update_of_ne hsx.symm] using h2
  have hE1s : ∀ v : Vertex M, E1.Covers v → v s = !c ∧ v x = c := by
    intro v hv
    rw [hE1, Pattern.slice_covers_iff] at hv
    refine ⟨by simpa using hv s (by simp), ?_⟩
    simpa [Function.update_of_ne hsx.symm] using hv x (by simp)
  set E2 : Pattern M := Pattern.slice {s, t}
    (Function.update (Function.update w t true) s (!c)) with hE2
  have hE2c : ∀ v : Vertex M, v s = !c → v t = true → E2.Covers v := by
    intro v h1 h2
    rw [hE2, Pattern.slice_covers_iff]
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using h1
    · simpa [Function.update_of_ne hts] using h2
  have hE2s : ∀ v : Vertex M, E2.Covers v → v s = !c ∧ v t = true := by
    intro v hv
    rw [hE2, Pattern.slice_covers_iff] at hv
    refine ⟨by simpa using hv s (by simp), ?_⟩
    simpa [Function.update_of_ne hts] using hv t (by simp)
  have hsvE1 : Sv S1 E1 1 := by
    have hb : ∀ τ : Bool, ∃ P ∈ S1, ∀ v : Vertex M, E1.Covers v → v t = τ → P.Covers v := by
      intro τ
      obtain ⟨P, hP, hc⟩ := blanket_covers (α := !c) (β := c) (γ := τ) hD hsx.symm hts
        (hxt _ _) (by rw [orGate_self]; cases c <;> simp)
      exact ⟨P, hP, fun v hv hvt => hc v (hE1s v hv).1 (hE1s v hv).2 hvt⟩
    exact Sv.split t false (hb false) (hb _)
  have hsvE2 : Sv S1 E2 1 := by
    have hb : ∀ ξ : Bool, ∃ P ∈ S1, ∀ v : Vertex M, E2.Covers v → v x = ξ → P.Covers v := by
      intro ξ
      obtain ⟨P, hP, hc⟩ := blanket_covers (α := !c) (β := ξ) (γ := true) hD hsx.symm hts
        (hxt _ _) (by rw [orGate_true]; cases c <;> simp)
      exact ⟨P, hP, fun v hv hvx => hc v (hE2s v hv).1 hvx (hE2s v hv).2⟩
    exact Sv.split x false (hb false) (hb _)
  obtain ⟨G₂, h2, h3, h4⟩ := Sv.all {E1, E2} (c := 1) (fun Q hQ => by
    rcases mem_insert.mp hQ with rfl | hQ
    · exact hsvE1
    · rw [mem_singleton.mp hQ]; exact hsvE2) S1 subset_rfl
  have hcK0 : ({E1, E2} : Finset (Pattern M)).card ≤ 2 := card_le_two
  set B0 := S1 ∪ {E1, E2} with hB0
  have hB0G : B0 ⊆ G₂ := union_subset h2 h3
  have hS1B : S1 ⊆ B0 := subset_union_left
  have hE1B : E1 ∈ B0 := mem_union_right _ (by simp)
  have hE2B : E2 ∈ B0 := mem_union_right _ (by simp)
  have hWB : ∀ j ∈ U, wT3 t w j ∈ B0 := fun j hj =>
    hS1B (hW (mem_insert_of_mem (mem_image_of_mem _ hj)))
  -- the renamed faces
  have hK : ∀ Q ∈ (insert A H).image (ren x s), Sv B0 Q (2 * M + 4) := by
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hQ'
    rcases mem_insert.mp hQ with rfl | hP
    · -- the new face
      have hvA : ∀ v : Vertex M, (ren x s Q).Covers v →
          v s = !c ∧ ∀ j ∈ U, v j = w j := by
        intro v hv
        have h := (ren_covers x s Q v).mp hv
        refine ⟨?_, fun j hj => ?_⟩
        · have := agree_of_covers hw h hxA
          rw [hwx] at this
          simpa using this
        · have := agree_of_covers hw h (mem_of_mem_erase hj)
          have hjs : j ≠ s := fun h => hsU (h ▸ hj)
          simpa [Equiv.swap_apply_of_ne_of_ne (hxU j hj) hjs] using this
      refine (Sv.split t false ⟨wT1 t U w, hS1B (hW (mem_insert_self _ _)),
        fun v hv hvt => (wT1_covers htU).mpr ⟨hvt, (hvA v hv).2⟩⟩
        ⟨E2, hE2B, fun v hv hvt => hE2c v (hvA v hv).1 (by simpa using hvt)⟩).mono
        subset_rfl (by omega)
    · have hPB : Q ∈ B0 := hS1B (hH1 hP)
      by_cases hxP : x ∈ Q.support
      · obtain ⟨β, hβ⟩ := (Q.mem_support_iff x).mp hxP
        by_cases hβc : β = c
        · rw [hβc] at hβ
          set vP := Q.cornerWith (fun _ => false) with hvPdef
          have hvP : Q.Covers vP := Q.cornerWith_covers _
          have hQs := hHs Q hP
          have hQt := hHt Q hP
          by_cases hinc : ∃ j ∈ U, (j, !w j) ∈ Q.fixed
          · obtain ⟨j, hjU, hj⟩ := hinc
            have hjs : j ≠ s := fun h => hsU (h ▸ hjU)
            have hjt : j ≠ t := fun h => htU (h ▸ hjU)
            set u : Vertex M := Function.update (Function.update vP x (!c)) s c with hu
            have hus : u s = c := by simp [hu]
            have hux : u x = !c := by simp [hu, Function.update_of_ne hsx.symm]
            have huP : ∀ i ∈ Q.support, i ≠ x → u i = vP i := fun i hi hix => by
              have his : i ≠ s := fun h => hQs (h ▸ hi)
              simp [hu, Function.update_of_ne his, Function.update_of_ne hix]
            refine (sv_ren_pos hsx hts htx hPB hQs hβ (hD.trans hS1B) hus hux hvP huP
              (hWB j hjU) fun v hv hvt => (wT3_covers hjt).mpr ⟨hvt, ?_⟩).mono subset_rfl
              (by omega)
            rw [hv j (mem_support_of_fixed hj), huP j (mem_support_of_fixed hj) (hxU j hjU)]
            exact hvP (j, !w j) hj
          · push Not at hinc
            set u : Vertex M := fun i =>
              if i = s then c else if i = x then !c else if i ∈ U then w i else vP i with hu
            have hus : u s = c := by simp [hu]
            have hux : u x = !c := by simp [hu, hsx.symm]
            have huU : ∀ j ∈ U, u j = w j := fun j hj => by
              have hjs : j ≠ s := fun h => hsU (h ▸ hj)
              simp [hu, hjs, hxU j hj, hj]
            have huP : ∀ i ∈ Q.support, i ≠ x → u i = vP i := fun i hi hix => by
              have his : i ≠ s := fun h => hQs (h ▸ hi)
              by_cases hiU : i ∈ U
              · rw [huU i hiU]
                have h1 := fixed_of_covers hvP hi
                have h2 := hinc i hiU
                cases hw1 : w i <;> cases hv1 : vP i <;> simp_all
              · simp [hu, his, hix, hiU]
            set u' : Vertex M := Function.update u t true with hu'
            have hu't : u' t = true := by simp [hu']
            have hu'ne : ∀ i, i ≠ t → u' i = u i := fun i hi => by
              simp [hu', Function.update_of_ne hi]
            set R0 : Pattern M := Pattern.slice (Q.support ∪ U) u with hR0
            have hsvR0 : Sv B0 R0 (M + 1) := by
              refine Sv.rup ((hrat Q hP hβ).mono (hH1.trans hS1B)) ?_
              rintro ⟨i, δ⟩ hib
              rw [hR0, Pattern.mem_slice_fixed]
              rcases mem_union.mp hib with h | h
              · have hwi : w i = δ := hw (i, δ) h
                by_cases hix : i = x
                · rw [hix] at hwi ⊢
                  exact ⟨mem_union_left _ hxP, by rw [hux, ← hwi, hwx]⟩
                · have hiU : i ∈ U := mem_erase.mpr ⟨hix, mem_support_of_fixed h⟩
                  exact ⟨mem_union_right _ hiU, by rw [huU i hiU, hwi]⟩
              · obtain ⟨hne, hmem⟩ := mem_erase.mp h
                have hi := mem_support_of_fixed hmem
                have hix : i ≠ x := by
                  intro hix
                  apply hne
                  have h1 : vP i = δ := hvP (i, δ) hmem
                  have h2 : vP x = c := hvP (x, c) hβ
                  rw [hix] at h1 ⊢
                  rw [← h1, h2]
                exact ⟨mem_union_left _ hi, by rw [huP i hi hix]; exact hvP (i, δ) hmem⟩
            set Kc : Finset (Fin M) → Pattern M := fun V =>
              Pattern.slice (Q.support ∪ insert t V) u' with hKc
            have hKcov : ∀ (V : Finset (Fin M)) (v : Vertex M),
                (Kc V).Covers v ↔ ∀ i ∈ Q.support ∪ insert t V, v i = u' i := fun V v =>
              Pattern.slice_covers_iff _ _ _
            have hchain : ∀ T : Finset (Fin M), T ⊆ U →
                Sv (insert R0 B0) (Kc (U \ T)) (T.card + 1) := by
              intro T
              induction T using Finset.induction_on with
              | empty =>
                intro _
                have hcov : ∀ v : Vertex M, (Kc (U \ ∅)).Covers v → R0.Covers v := by
                  intro v hv
                  have hz := (hKcov _ v).mp hv
                  rw [hR0, Pattern.slice_covers_iff]
                  intro i hi
                  rcases mem_union.mp hi with hi | hi
                  · have hit : i ≠ t := fun h => hQt (h ▸ hi)
                    rw [hz i (mem_union_left _ hi), hu'ne i hit]
                  · have hit : i ≠ t := fun h => htU (h ▸ hi)
                    rw [hz i (mem_union_right _ (mem_insert_of_mem (by simpa using hi))),
                      hu'ne i hit]
                exact Sv.split t true ⟨R0, mem_insert_self _ _, fun v hv _ => hcov v hv⟩
                  ⟨R0, mem_insert_self _ _, fun v hv _ => hcov v hv⟩
              | @insert j T hjT ih =>
                intro hsub
                have hjU : j ∈ U := hsub (mem_insert_self _ _)
                have hjt : j ≠ t := fun h => htU (h ▸ hjU)
                have ih' := ih ((subset_insert _ _).trans hsub)
                rw [card_insert_of_notMem hjT]
                refine ih'.andThen (Sv.split j (w j) ⟨Kc (U \ T), mem_insert_self _ _,
                  fun v hv hvj => ?_⟩ ⟨wT3 t w j, mem_insert_of_mem (mem_insert_of_mem
                    (hWB j hjU)), fun v hv hvj => ?_⟩)
                · have hz := (hKcov _ v).mp hv
                  refine (hKcov _ v).mpr fun i hi => ?_
                  rcases mem_union.mp hi with hi | hi
                  · exact hz i (mem_union_left _ hi)
                  · rcases mem_insert.mp hi with rfl | hi
                    · exact hz i (mem_union_right _ (mem_insert_self _ _))
                    · by_cases hij : i = j
                      · rw [hij, hvj, hu'ne j hjt, huU j hjU]
                      · refine hz i (mem_union_right _ (mem_insert_of_mem ?_))
                        rw [mem_sdiff] at hi ⊢
                        exact ⟨hi.1, fun h => (mem_insert.mp h).elim hij hi.2⟩
                · have hz := (hKcov _ v).mp hv
                  exact (wT3_covers hjt).mpr
                    ⟨(hz t (mem_union_right _ (mem_insert_self _ _))).trans hu't, hvj⟩
            have hK0 := hchain U subset_rfl
            rw [Finset.sdiff_self] at hK0
            have hfin : Sv (insert (Kc ∅) (insert R0 B0)) (ren x s Q) 2 := by
              refine sv_ren_pos hsx hts htx (mem_insert_of_mem (mem_insert_of_mem hPB)) hQs hβ
                ((hD.trans hS1B).trans ((subset_insert _ _).trans (subset_insert _ _)))
                hus hux hvP huP (mem_insert_self _ _) fun v hv hvt => ?_
              refine (hKcov _ v).mpr fun i hi => ?_
              rcases mem_union.mp hi with hi | hi
              · have hit : i ≠ t := fun h => hQt (h ▸ hi)
                rw [hv i hi, hu'ne i hit]
              · have hit : i = t := by simpa using hi
                rw [hit, hvt, hu't]
            have hcU := card_le_cube U
            exact (hsvR0.andThen (hK0.andThen hfin)).mono subset_rfl (by omega)
        · have hβ' : β = !c := by cases β <;> cases c <;> simp_all
          rw [hβ'] at hβ
          exact (sv_ren_neg hPB hβ hE1B hE1c).mono subset_rfl (by omega)
      · rw [ren_eq_self hxP (hHs Q hP)]
        exact Sv.of_mem hPB _
  obtain ⟨G₃, h5, h6, h7⟩ := Sv.all _ hK G₂ hB0G
  have h8 := Reach.restrict h6
  have hKx : ∀ Q ∈ (insert A H).image (ren x s), x ∉ Q.support := by
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hQ'
    rw [mem_support_ren, Equiv.swap_apply_left]
    rcases mem_insert.mp hQ with rfl | hP
    · exact hAs
    · exact hHs Q hP
  have h9 := rename_reach hsx.symm hKx
  have hback : ((insert A H).image (ren x s)).image (ren x s) = insert A H := by
    rw [image_image]
    conv_rhs => rw [← image_id (s := insert A H)]
    exact image_congr fun P _ => ren_ren x s P
  rw [hback] at h9
  have hcU := card_le_cube U
  have hc0 : S0.card ≤ H.card + (U.card + 1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_wide_le t U w) _)
  have hc1 := h1.card_le
  have hc2 := h4.card_le
  have hc3 := h7.card_le
  have hcK : ((insert A H).image (ren x s)).card ≤ H.card + 1 :=
    card_image_le.trans (card_insert_le _ _)
  have hX : ((insert A H).image (ren x s)).card * (2 * M + 4) ≤ (H.card + 1) * (2 * M + 4) :=
    Nat.mul_le_mul_right _ hcK
  refine ((((h1.trans h4).trans h7).trans h8).trans h9).mono ?_
  generalize ((insert A H).image (ren x s)).card * (2 * M + 4) = X at *
  generalize (H.card + 1) * (2 * M + 4) = X' at *
  omega

/-- The cost of one replayed step: `O((M + 1)(h + M))` for a family of `h` faces. -/
def ratCost (M h : ℕ) : ℕ :=
  (M + 1) * (h + 3 * M + 20) + ((h + 1) * (2 * M + 4) * 2 + 4 * h + M + 24)

theorem ratCost_mono (M : ℕ) {h h' : ℕ} (hh : h ≤ h') : ratCost M h ≤ ratCost M h' := by
  unfold ratCost
  have h1 := Nat.mul_le_mul_left (M + 1) (show h + 3 * M + 20 ≤ h' + 3 * M + 20 by omega)
  have h2 := Nat.mul_le_mul_right (2 * M + 4) (show h + 1 ≤ h' + 1 by omega)
  omega

theorem le_ratCost (M h : ℕ) : h + 3 * M + 20 ≤ ratCost M h := by
  unfold ratCost
  have := Nat.le_mul_of_pos_left (h + 3 * M + 20) (show 0 < M + 1 by omega)
  omega

/-- **A RAT line with two spare names.** If no face of `H` and not `A` reads the two names
`a, b`, and `A` passes the RAT check on `x := c`, then `insert A H` is reached from `H` by
sieve steps, erasures and definitions of unread variables. -/
theorem inPlace_simulates_rat_step {H : Finset (Pattern M)} {A : Pattern M} {x : Fin M} {c : Bool}
    {a b : Fin M}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hHa : ∀ Q ∈ H, a ∉ Q.support) (hHb : ∀ Q ∈ H, b ∉ Q.support)
    (hAa : a ∉ A.support) (hAb : b ∉ A.support) (hAx : (x, !c) ∈ A.fixed)
    (hrat : ∀ P ∈ H, (x, c) ∈ P.fixed → UnitRefutable H (A.fixed ∪ P.fixed.erase (x, c))) :
    Reach H (insert A H) (ratCost M H.card) := by
  have hw : A.Covers (A.cornerWith fun _ => false) := A.cornerWith_covers _
  obtain ⟨t, s, hts, hr⟩ := wide_and hab hHa hHb (A.cornerWith fun _ => false)
    (A.support.erase x) (fun h => hAa (mem_of_mem_erase h)) (fun h => hAb (mem_of_mem_erase h))
  have hcU : (A.support.erase x).card + 1 ≤ M + 1 := by
    have := card_le_cube (A.support.erase x)
    omega
  have hmul := Nat.mul_le_mul_right (H.card + 3 * M + 20) hcU
  have hfin : Reach (H ∪ wide t (A.support.erase x) (A.cornerWith fun _ => false))
      (insert A H) ((H.card + 1) * (2 * M + 4) * 2 + 4 * H.card + M + 24) := by
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rat_core hw hab hax hbx hHa hHb hAa hAb hAx hrat
    · exact rat_core hw hab.symm hbx hax hHb hHa hAb hAa hAx hrat
  refine (hr.trans hfin).mono ?_
  unfold ratCost
  omega

/-- A RUP line: its sieve derivation, then the intermediate faces are erased. -/
theorem rup_reach {H : Finset (Pattern M)} {A : Pattern M} {s : Finset (Fin M × Bool)}
    (h : UnitRefutable H s) (hs : s ⊆ A.fixed) :
    Reach H (insert A H) (H.card + 2 * (M + 1)) := by
  obtain ⟨G', h1, h2, h3⟩ := Sv.rup h hs H subset_rfl
  have h4 := Reach.restrict (insert_subset h2 h1)
  have := h3.card_le
  exact (h3.trans h4).mono (by omega)

/-! ### DRAT⁻ inside in-place ER with two spare names -/

/-- No lifted face reads a variable beyond the first `n`. -/
theorem unread_lift_ge {n N : ℕ} (h : n ≤ N) (P : Pattern n) {z : Fin N} (hz : n ≤ z.val) :
    z ∉ (P.lift (cubeEmb h)).support := by
  intro hmem
  obtain ⟨j, -, hj⟩ := Pattern.exists_of_mem_support_lift hmem
  have := congrArg Fin.val hj
  simp only [cubeEmb, Function.Embedding.coeFn_mk, Fin.val_castLE] at this
  omega

/-- **DRAT⁻ is replayed by in-place ER with two spare names.** A DRAT⁻ derivation of `k`
steps from `F` to `G` on the `n`-cube gives an in-place ER run on the `(n + 2)`-cube from the
lifted `F` to the lifted `G`, with at most `k · ratCost (n + 2) (|F| + m)` steps, for any
`m ≥ k`. -/
theorem reach_of_dratMinus {n : ℕ} {F G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked OneLitOrId F G k) : ∀ m, k ≤ m →
      Reach (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n 2))))
        (G.image (Pattern.lift (cubeEmb (Nat.le_add_right n 2))))
        (k * ratCost (n + 2) (F.card + m)) := by
  set e : Fin n ↪ Fin (n + 2) := cubeEmb (Nat.le_add_right n 2) with he
  induction h with
  | start => exact fun m _ => by simpa using Reach.refl _
  | @sieve G k A hprev hstep ih =>
    intro m hm
    have h1 := ih m (by omega)
    rw [image_insert]
    refine (h1.trans (Reach.sieve (hstep.lift e))).mono ?_
    have := le_ratCost (n + 2) (F.card + m)
    rw [Nat.add_one_mul]
    omega
  | @subst G k A σ hσ hprev hcheck ih =>
    intro m hm
    have h1 := ih m (by omega)
    have hcard : (G.image (Pattern.lift e)).card ≤ F.card + m :=
      card_image_le.trans ((FreeCost.DelChecked.card_le hprev).trans (by omega))
    have hle := le_ratCost (n + 2) (F.card + m)
    rw [image_insert]
    have hstep : Reach (G.image (Pattern.lift e)) (insert (A.lift e) (G.image (Pattern.lift e)))
        (ratCost (n + 2) (F.card + m)) := by
      have hrup : ∀ s : Finset (Fin n × Bool), UnitRefutable G s → s ⊆ A.fixed →
          Reach (G.image (Pattern.lift e)) (insert (A.lift e) (G.image (Pattern.lift e)))
            (ratCost (n + 2) (F.card + m)) := fun s hs hsub =>
        (rup_reach (hs.lift e) (image_subset_image hsub)).mono (by omega)
      rcases hσ with rfl | ⟨x, c, rfl⟩
      · rcases hcheck A (mem_insert_self _ _) with hk | hu
        · obtain ⟨ib, -, hk⟩ := hk
          simp [LitSubst.id] at hk
        · rw [pull_id, union_self] at hu
          exact hrup _ hu subset_rfl
      · by_cases hAx : (x, !c) ∈ A.fixed
        · have hA' : (e x, !c) ∈ (A.lift e).fixed :=
            mem_image_of_mem (fun ib : Fin n × Bool => (e ib.1, ib.2)) hAx
          have hsa : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
            intro h
            have := congrArg Fin.val h
            simp at this
          have hne : ∀ z : Fin (n + 2), n ≤ z.val → z ≠ e x := by
            intro z hz h
            have := congrArg Fin.val h
            simp only [he, cubeEmb, Function.Embedding.coeFn_mk, Fin.val_castLE] at this
            omega
          have hun : ∀ z : Fin (n + 2), n ≤ z.val →
              ∀ Q ∈ G.image (Pattern.lift e), z ∉ Q.support := by
            intro z hz Q hQ
            obtain ⟨P, -, rfl⟩ := mem_image.mp hQ
            exact unread_lift_ge _ P hz
          refine (inPlace_simulates_rat_step (a := ⟨n, by omega⟩) (b := ⟨n + 1, by omega⟩) hsa
            (hne _ le_rfl) (hne _ (by simp)) (hun _ le_rfl) (hun _ (by simp))
            (unread_lift_ge _ A le_rfl) (unread_lift_ge _ A (by simp)) hA' ?_).mono
            (ratCost_mono _ hcard)
          intro P' hP' hPx'
          obtain ⟨P, hP, rfl⟩ := mem_image.mp hP'
          have hPx : (x, c) ∈ P.fixed := by
            obtain ⟨⟨j, d⟩, hj, heq⟩ := mem_image.mp hPx'
            simp only [Prod.mk.injEq] at heq
            rw [← e.injective heq.1, ← heq.2]
            exact hj
          rcases hcheck P (mem_insert_of_mem hP) with hk | hu
          · have := constAt_kills_iff.mp hk
            exact absurd (by cases c <;> simp_all) (P.consistent x)
          · rw [pull_constAt_eq_filter] at hu
            refine (hu.lift e).mono_settings ?_
            intro y hy
            obtain ⟨⟨j, d⟩, hjd, rfl⟩ := mem_image.mp hy
            rcases mem_union.mp hjd with h | h
            · exact mem_union_left _ (mem_image_of_mem _ h)
            · obtain ⟨h, hne'⟩ := mem_filter.mp h
              exact mem_union_right _ (mem_erase.mpr ⟨fun heq =>
                hne' (e.injective (Prod.ext_iff.mp heq).1), mem_image_of_mem _ h⟩)
        · rcases hcheck A (mem_insert_self _ _) with hk | hu
          · exact absurd (constAt_kills_iff.mp hk) hAx
          · rw [pull_constAt_eq_filter] at hu
            exact hrup _ hu (union_subset subset_rfl (filter_subset _ _))
    refine (h1.trans hstep).mono ?_
    rw [Nat.add_one_mul]
  | @del G k P hprev ih =>
    intro m hm
    have h1 := ih m (by omega)
    have hcard : (G.image (Pattern.lift e)).card ≤ F.card + m :=
      card_image_le.trans ((FreeCost.DelChecked.card_le hprev).trans (by omega))
    have hle := le_ratCost (n + 2) (F.card + m)
    have h2 := Reach.restrict (image_subset_image (f := Pattern.lift e) (erase_subset P G))
    refine (h1.trans h2).mono ?_
    rw [Nat.add_one_mul]
    omega

/-- **In-place ER with two spare names polynomially simulates DRAT⁻.** A DRAT⁻ refutation of `F`
with `k` steps gives an `ERLive univ` refutation of `F` placed on the first `n` variables of the
`(n + 2)`-cube, with at most `k · ratCost (n + 2) (|F| + k)` steps. -/
theorem erLive_of_dratMinus {n : ℕ} {F G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked OneLitOrId F G k) (he : Pattern.empty n ∈ G) :
    ∃ (G' : Finset (Pattern (n + 2))) (k' : ℕ),
      ERLive univ (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n 2)))) G' k' ∧
        Pattern.empty (n + 2) ∈ G' ∧ k' ≤ k * ratCost (n + 2) (F.card + k) := by
  obtain ⟨k', hk', hrun⟩ := reach_of_dratMinus h k le_rfl
  refine ⟨_, k', hrun, ?_, hk'⟩
  rw [← lift_empty (cubeEmb (Nat.le_add_right n 2))]
  exact mem_image_of_mem _ he

end InPlaceER

end Redundancy
