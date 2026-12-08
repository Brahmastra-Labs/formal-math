import Redundancy.OtherSystems.SequentCalculusParityEm
import Redundancy.Clausal.ParitySystems
import Redundancy.Clausal.SequentCalculusSize

/-!
# The sequent calculus on clauses

The library's sequent calculus refutations of parity systems are translated into LK refutations of
`Definitions/OtherSystems.lean` with at most `66000 n³ (⌊log₂ n⌋ + 2)` symbols. Serves Proposition
11(a).
-/

namespace Redundancy.Clausal


open Redundancy.NearAutomorphism Redundancy.RandomXor

variable {n : ℕ}

/-! ### Formulas -/

/-- **The formulas of `SynFrege` are the formulas of LK**: `lit i b` ("variable `i` shows `b`")
is the literal `(i, b)`. -/
def trFm : SynFrege.Fm n → LKFm n
  | .lit i b => .lit (i, b)
  | .and As => .and (As.map trFm)
  | .or As => .or (As.map trFm)

theorem trFm_lit (i : Fin n) (b : Bool) : trFm (.lit i b) = .lit (i, b) := by
  rw [trFm]

theorem trFm_and (As : List (SynFrege.Fm n)) : trFm (.and As) = .and (As.map trFm) := by
  rw [trFm]

theorem trFm_or (As : List (SynFrege.Fm n)) : trFm (.or As) = .or (As.map trFm) := by
  rw [trFm]

theorem trFm_neg : ∀ A : SynFrege.Fm n, trFm A.neg = (trFm A).neg
  | .lit i b => by simp [SynFrege.Fm.neg, trFm_lit, LKFm.neg, Redundancy.Lit.neg]
  | .and As => by
    simp only [SynFrege.Fm.neg, trFm, LKFm.neg, List.map_map, LKFm.or.injEq]
    exact List.map_congr_left fun A _ => trFm_neg A
  | .or As => by
    simp only [SynFrege.Fm.neg, trFm, LKFm.neg, List.map_map, LKFm.and.injEq]
    exact List.map_congr_left fun A _ => trFm_neg A

theorem trFm_size : ∀ A : SynFrege.Fm n, (trFm A).size = A.size
  | .lit i b => by simp [trFm_lit, LKFm.size, SynFrege.Fm.size]
  | .and As => by
    simp only [SynFrege.Fm.size, trFm, LKFm.size, List.map_map]
    rw [List.map_congr_left fun A _ => show (LKFm.size ∘ trFm) A = SynFrege.Fm.size A from
      trFm_size A]
  | .or As => by
    simp only [SynFrege.Fm.size, trFm, LKFm.size, List.map_map]
    rw [List.map_congr_left fun A _ => show (LKFm.size ∘ trFm) A = SynFrege.Fm.size A from
      trFm_size A]

/-- The translation of a line of `SynFrege`. -/
def trLine (Γ : SynFrege.Line n) : Sequent n := Γ.map trFm

theorem seqSize_trLine (Γ : SynFrege.Line n) : seqSize (trLine Γ) = SynFrege.lineSize Γ := by
  simp only [seqSize, trLine, SynFrege.lineSize, SynFrege.Fm.size, List.map_map]
  rw [List.map_congr_left fun A _ => show (LKFm.size ∘ trFm) A = SynFrege.Fm.size A from
    trFm_size A]

theorem seqSize_filter_le (Γ : Sequent n) (p : LKFm n → Bool) :
    seqSize (Γ.filter p) ≤ seqSize Γ := by
  unfold seqSize
  have : ((Γ.filter p).map LKFm.size).sum ≤ (Γ.map LKFm.size).sum :=
    ((List.filter_sublist).map LKFm.size).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-! ### Sublists -/

/-- A set of formulas that are all members of `Γ` is the set of a sequent no larger than `Γ`. -/
theorem exists_sub {Γ : Sequent n} (S : LKFm n → Prop) (h : ∀ A, S A → A ∈ Γ) :
    ∃ Δ : Sequent n, (∀ A, A ∈ Δ ↔ S A) ∧ seqSize Δ ≤ seqSize Γ := by
  classical
  refine ⟨Γ.filter fun A => decide (S A), fun A => ?_, seqSize_filter_le _ _⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨h A h', h'⟩⟩

/-- A sequent containing `A` is, as a set, `A` together with its other members. -/
theorem exists_rest {Δ : Sequent n} {A : LKFm n} (h : A ∈ Δ) :
    ∃ Θ : Sequent n, SameSet Δ (A :: Θ) ∧ ∀ B ∈ Θ, B ∈ Δ ∧ B ≠ A := by
  classical
  refine ⟨Δ.filter fun B => decide (B ≠ A), fun B => ?_, fun B hB => ?_⟩
  · simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hB
      by_cases e : B = A
      · exact Or.inl e
      · exact Or.inr ⟨hB, e⟩
    · rintro (rfl | ⟨hB, -⟩)
      · exact h
      · exact hB
  · simpa only [List.mem_filter, decide_eq_true_eq] using hB

theorem mem_trLine {Γ : SynFrege.Line n} {B : SynFrege.Fm n} (h : B ∈ Γ) :
    trFm B ∈ trLine Γ :=
  List.mem_map_of_mem h

/-- The side condition of a `SynFrege` rule, translated: every member of `trLine Δ` other than
`trFm A` is a member of `trLine Γ`. -/
theorem side {Δ Γ : SynFrege.Line n} {A : SynFrege.Fm n} (h : ∀ B ∈ Δ, B = A ∨ B ∈ Γ) :
    ∀ B' ∈ trLine Δ, B' ≠ trFm A → B' ∈ trLine Γ := by
  intro B' hB' hne
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
  rcases h B hB with rfl | hB
  · exact absurd rfl hne
  · exact mem_trLine hB

theorem side_all {Δ Γ : SynFrege.Line n} {A : SynFrege.Fm n} (h : ∀ B ∈ Δ, B = A ∨ B ∈ Γ)
    (hA : trFm A ∉ trLine Δ) : ∀ B' ∈ trLine Δ, B' ∈ trLine Γ := fun B' hB' =>
  side h B' hB' fun e => hA (e ▸ hB')

/-! ### One step -/

/-- **One step with atomic excluded middle is a textbook LK step followed by a weakening.** If
the translations of the earlier lines are in `L'`, the translation of the new line follows from
`L'` and one more sequent `Δ`, a textbook consequence of `L'` that is no larger. -/
theorem step_lk {Ax : Pattern n → Prop} {F : CNF n} (hF : ∀ P, Ax P → clauseOf P ∈ F)
    {L : List (SynFrege.Line n)} {Γ : SynFrege.Line n} (hs : SynFrege.SynStepA Ax L Γ)
    {L' : List (Sequent n)} (hL : ∀ Δ ∈ L, trLine Δ ∈ L') :
    ∃ Δ : Sequent n, LKRule F L' Δ ∧ (∀ A ∈ Δ, A ∈ trLine Γ) ∧
      seqSize Δ ≤ seqSize (trLine Γ) := by
  classical
  -- the case where the line itself follows by weakening
  have hweak : ∀ Δ₀ ∈ L, (∀ B' ∈ trLine Δ₀, B' ∈ trLine Γ) →
      ∃ Δ : Sequent n, LKRule F L' Δ ∧ (∀ A ∈ Δ, A ∈ trLine Γ) ∧
        seqSize Δ ≤ seqSize (trLine Γ) :=
    fun Δ₀ hΔ₀ hsub => ⟨trLine Γ, .weak _ (hL Δ₀ hΔ₀) hsub, fun _ h => h, le_rfl⟩
  -- a textbook conclusion contained in the line
  have hsub : ∀ (S : LKFm n → Prop), (∀ A, S A → A ∈ trLine Γ) →
      (∀ Δ : Sequent n, (∀ A, A ∈ Δ ↔ S A) → LKRule F L' Δ) →
      ∃ Δ : Sequent n, LKRule F L' Δ ∧ (∀ A ∈ Δ, A ∈ trLine Γ) ∧
        seqSize Δ ≤ seqSize (trLine Γ) := by
    intro S hS hR
    obtain ⟨Δ, hΔ, hsz⟩ := exists_sub S hS
    exact ⟨Δ, hR Δ hΔ, fun A hA => hS A ((hΔ A).mp hA), hsz⟩
  cases hs with
  | ax P hP hlit =>
    refine hsub (fun A => ∃ l ∈ clauseOf P, A = .lit l) ?_ fun Δ hΔ => .clause _ (hF P hP) hΔ
    rintro A ⟨l, hl, rfl⟩
    have h := mem_trLine (hlit _ (mem_clauseOf.mp hl))
    simpa [trFm, Lit.neg] using h
  | em x h1 h2 =>
    refine hsub (· ∈ [LKFm.lit (x, true), LKFm.lit (x, false)]) ?_ fun Δ hΔ => .em x hΔ
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · simpa [trFm_lit] using mem_trLine h1
    · simpa [trFm_lit] using mem_trLine h2
  | top h =>
    refine hsub (· ∈ [LKFm.and []]) ?_ fun Δ hΔ => .top hΔ
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    simpa [trFm_and] using mem_trLine h
  | weak Δ₀ hΔ₀ hs' =>
    refine hweak Δ₀ hΔ₀ fun B' hB' => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    exact mem_trLine (hs' B hB)
  | orI Δ₀ A As hΔ₀ hA hor hs' =>
    by_cases hin : trFm A ∈ trLine Δ₀
    · obtain ⟨Θ, hΘ, hΘm⟩ := exists_rest hin
      refine hsub (· ∈ LKFm.or (As.map trFm) :: Θ) ?_
        fun Δ hΔ => .orI _ Θ (trFm A) (As.map trFm) (hL _ hΔ₀) hΘ
          (List.mem_map_of_mem hA) hΔ
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · simpa [trFm_or] using mem_trLine hor
      · exact side hs' B (hΘm B hB).1 (hΘm B hB).2
    · exact hweak Δ₀ hΔ₀ (side_all hs' hin)
  | andI Δ₁ Δ₂ A As h1 h2 hand hs1 hs2 =>
    by_cases hin1 : trFm A ∈ trLine Δ₁
    · by_cases hin2 : trFm (.and As) ∈ trLine Δ₂
      · obtain ⟨Θ₁, hΘ₁, hm₁⟩ := exists_rest hin1
        obtain ⟨Θ₂, hΘ₂, hm₂⟩ := exists_rest hin2
        rw [trFm_and] at hΘ₂
        refine hsub (· ∈ LKFm.and (trFm A :: As.map trFm) :: (Θ₁ ++ Θ₂)) ?_
          fun Δ hΔ => .andI _ _ Θ₁ Θ₂ (trFm A) (As.map trFm) (hL _ h1) (hL _ h2) hΘ₁ hΘ₂ hΔ
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · simpa [trFm_and] using mem_trLine hand
        · rcases List.mem_append.mp hB with hB | hB
          · exact side hs1 B (hm₁ B hB).1 (hm₁ B hB).2
          · exact side hs2 B (hm₂ B hB).1 (hm₂ B hB).2
      · exact hweak Δ₂ h2 (side_all hs2 hin2)
    · exact hweak Δ₁ h1 (side_all hs1 hin1)
  | cut Δ₁ Δ₂ A h1 h2 hs1 hs2 =>
    by_cases hin1 : trFm A ∈ trLine Δ₁
    · by_cases hin2 : trFm A.neg ∈ trLine Δ₂
      · obtain ⟨Θ₁, hΘ₁, hm₁⟩ := exists_rest hin1
        obtain ⟨Θ₂, hΘ₂, hm₂⟩ := exists_rest hin2
        rw [trFm_neg] at hΘ₂
        refine hsub (· ∈ Θ₁ ++ Θ₂) ?_
          fun Δ hΔ => .cut _ _ Θ₁ Θ₂ (trFm A) (hL _ h1) (hL _ h2) hΘ₁ hΘ₂ hΔ
        intro B hB
        rcases List.mem_append.mp hB with hB | hB
        · exact side hs1 B (hm₁ B hB).1 (hm₁ B hB).2
        · exact side hs2 B (hm₂ B hB).1 (by simpa only [trFm_neg] using (hm₂ B hB).2)
      · exact hweak Δ₂ h2 (side_all hs2 hin2)
    · exact hweak Δ₁ h1 (side_all hs1 hin1)

/-! ### Proofs -/

/-- **A proof with atomic excluded middle gives an LK proof** that contains the translation of
each of its lines and has at most twice as many symbols. -/
theorem lk_of_synCheckedA {Ax : Pattern n → Prop} {F : CNF n} (hF : ∀ P, Ax P → clauseOf P ∈ F)
    {L : List (SynFrege.Line n)} (h : SynFrege.SynCheckedA Ax L) :
    ∃ L' : List (Sequent n), LKProof F L' ∧ (∀ Γ ∈ L, trLine Γ ∈ L') ∧
      lkSize L' ≤ 2 * SynFrege.proofSize L := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp [lkSize]⟩
  | @cons Γ L _ hs ih =>
    obtain ⟨L', hL', hmem, hsz⟩ := ih
    obtain ⟨Δ, hΔ, hΔΓ, hΔsz⟩ := step_lk hF hs hmem
    refine ⟨trLine Γ :: Δ :: L', .cons (.cons hL' hΔ) (.weak Δ List.mem_cons_self hΔΓ),
      fun Γ' hΓ' => ?_, ?_⟩
    · rcases List.mem_cons.mp hΓ' with rfl | hΓ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem Γ' hΓ'))
    · rw [lkSize_cons, lkSize_cons, SynFrege.proofSize_cons]
      have := seqSize_trLine Γ
      omega

/-- **A refutation with atomic excluded middle gives an LK refutation** with at most twice as
many symbols. -/
theorem lk_of_synRefutesA {Ax : Pattern n → Prop} {F : CNF n} (hF : ∀ P, Ax P → clauseOf P ∈ F)
    {L : List (SynFrege.Line n)} (h : SynFrege.SynRefutesA Ax L) :
    ∃ L' : List (Sequent n), LKRefutes F L' ∧ lkSize L' ≤ 2 * SynFrege.proofSize L := by
  obtain ⟨L', hL', hmem, hsz⟩ := lk_of_synCheckedA hF h.1
  exact ⟨L', ⟨hL', hmem [] h.2⟩, hsz⟩

/-! ### The systems -/

/-- **The library refutation** with atomic excluded middle (`parityBoard_synRefutesA`) has at
most `33000 · n³ · (⌊log₂ n⌋ + 2)` symbols when `m ≤ 2 n`. -/
theorem lk_poly {m : ℕ} (T : ParityBoard n (Fin m)) {D : Finset (Fin m)}
    (hD : OddDependency T D) (hm : m ≤ 2 * n) :
    ∃ L : List (SynFrege.Line n), SynFrege.SynRefutesA (· ∈ board T) L ∧
      SynFrege.proofSize L ≤ 33000 * n ^ 3 * (Nat.log 2 n + 2) := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have := hD.2
    rw [Finset.eq_empty_of_isEmpty D] at this
    simp at this
  obtain ⟨L, hL, hs⟩ := SynFrege.parityBoard_synRefutesA T hD hn
  refine ⟨L, hL, hs.trans ?_⟩
  have hDc : D.card ≤ 2 * n := (Finset.card_le_univ D).trans (by simpa using hm)
  have hG : 2 ≤ Nat.log 2 n + 2 := by omega
  generalize Nat.log 2 n + 2 = G at *
  have e3 : n ^ 3 = n * n ^ 2 := by ring
  have h4 : D.card * G * n ^ 2 ≤ 2 * (n ^ 3 * G) := by
    rw [e3]
    have := Nat.mul_le_mul_right (G * n ^ 2) hDc
    calc D.card * G * n ^ 2 = D.card * (G * n ^ 2) := by ring
      _ ≤ 2 * n * (G * n ^ 2) := this
      _ = 2 * (n * n ^ 2 * G) := by ring
  have h5 : n ^ 2 ≤ n ^ 3 * G := by
    rw [e3]
    calc n ^ 2 ≤ n * n ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ n * n ^ 2 * G := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : 1 ≤ n ^ 3 * G := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    calc 1 ≤ n ^ 3 := this
      _ ≤ n ^ 3 * G := Nat.le_mul_of_pos_right _ (by omega)
  have e : 4 * (200 + 4000 * D.card * G) * n ^ 2 + 1 =
      800 * n ^ 2 + 16000 * (D.card * G * n ^ 2) + 1 := by ring
  have e' : 33000 * n ^ 3 * G = 33000 * (n ^ 3 * G) := by ring
  rw [e, e']
  omega

/-- **The LK side on one system**: the CNF of the 3-XOR system of a system with an odd dependency
and `m ≤ 2 n` equations has an LK refutation of at most `66000 · n³ · (⌊log₂ n⌋ + 2)` symbols. -/
theorem board_lk {m : ℕ} {T : ParityBoard n (Fin m)} {D : Finset (Fin m)}
    (hD : OddDependency T D) (hm : m ≤ 2 * n) :
    ∃ L, LKRefutes (xorOf T).cnf L ∧ lkSize L ≤ 66000 * n ^ 3 * (Nat.log 2 n + 2) := by
  obtain ⟨L, hL, hs⟩ := lk_poly T hD hm
  have hF : ∀ P, P ∈ board T → clauseOf P ∈ (xorOf T).cnf := fun P hP => by
    rw [cnf_eq]; exact Finset.mem_image_of_mem _ hP
  obtain ⟨L', hL', hs'⟩ := lk_of_synRefutesA hF hL
  refine ⟨L', hL', hs'.trans ?_⟩
  have e : 66000 * n ^ 3 * (Nat.log 2 n + 2) = 2 * (33000 * n ^ 3 * (Nat.log 2 n + 2)) := by ring
  omega

/-! ### Soundness -/

end Redundancy.Clausal
