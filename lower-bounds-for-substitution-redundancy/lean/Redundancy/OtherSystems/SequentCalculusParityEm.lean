import Redundancy.OtherSystems.SequentCalculusParity

/-!
# Parity systems in LK with atomic excluded middle

The refutation of parity systems rebuilt in LK with atomic excluded middle, with at most `66000 n³
(⌊log₂ n⌋ + 2)` symbols. Serves Proposition 11(a).
-/

namespace Redundancy

namespace SynFrege

variable {N : ℕ}

/-! ### The system with atomic excluded middle -/

/-- **One inference step with atomic excluded middle**: `SynStep`, except that excluded middle
is `x, ¬x` for a variable `x`. -/
inductive SynStepA (Ax : Pattern N → Prop) (L : List (Line N)) (Γ : Line N) : Prop where
  | ax (P : Pattern N) : Ax P → (∀ p ∈ P.fixed, Fm.lit p.1 (!p.2) ∈ Γ) → SynStepA Ax L Γ
  | em (x : Fin N) : Fm.lit x true ∈ Γ → Fm.lit x false ∈ Γ → SynStepA Ax L Γ
  | top : Fm.and [] ∈ Γ → SynStepA Ax L Γ
  | weak (Δ : Line N) : Δ ∈ L → (∀ B ∈ Δ, B ∈ Γ) → SynStepA Ax L Γ
  | orI (Δ : Line N) (A : Fm N) (As : List (Fm N)) : Δ ∈ L → A ∈ As → Fm.or As ∈ Γ →
      (∀ B ∈ Δ, B = A ∨ B ∈ Γ) → SynStepA Ax L Γ
  | andI (Δ₁ Δ₂ : Line N) (A : Fm N) (As : List (Fm N)) : Δ₁ ∈ L → Δ₂ ∈ L →
      Fm.and (A :: As) ∈ Γ → (∀ B ∈ Δ₁, B = A ∨ B ∈ Γ) → (∀ B ∈ Δ₂, B = Fm.and As ∨ B ∈ Γ) →
      SynStepA Ax L Γ
  | cut (Δ₁ Δ₂ : Line N) (A : Fm N) : Δ₁ ∈ L → Δ₂ ∈ L → (∀ B ∈ Δ₁, B = A ∨ B ∈ Γ) →
      (∀ B ∈ Δ₂, B = A.neg ∨ B ∈ Γ) → SynStepA Ax L Γ

/-- **A checked proof with atomic excluded middle**, newest line first. -/
inductive SynCheckedA (Ax : Pattern N → Prop) : List (Line N) → Prop where
  | nil : SynCheckedA Ax []
  | cons {Γ : Line N} {L : List (Line N)} : SynCheckedA Ax L → SynStepA Ax L Γ →
      SynCheckedA Ax (Γ :: L)

/-- **A refutation with atomic excluded middle.** -/
def SynRefutesA (Ax : Pattern N → Prop) (L : List (Line N)) : Prop :=
  SynCheckedA Ax L ∧ [] ∈ L

variable {Ax : Pattern N → Prop} {H : List (Line N)}

theorem SynStepA.mono {L L' : List (Line N)} {Γ : Line N}
    (h : SynStepA Ax L Γ) (hL : ∀ Δ ∈ L, Δ ∈ L') : SynStepA Ax L' Γ := by
  cases h with
  | ax P hP h => exact .ax P hP h
  | em x h1 h2 => exact .em x h1 h2
  | top h => exact .top h
  | weak Δ hΔ h => exact .weak Δ (hL Δ hΔ) h
  | orI Δ A As hΔ hA hor h => exact .orI Δ A As (hL Δ hΔ) hA hor h
  | andI Δ₁ Δ₂ A As h1 h2 hand h3 h4 => exact .andI Δ₁ Δ₂ A As (hL _ h1) (hL _ h2) hand h3 h4
  | cut Δ₁ Δ₂ A h1 h2 h3 h4 => exact .cut Δ₁ Δ₂ A (hL _ h1) (hL _ h2) h3 h4

/-! ### Relative derivations -/

/-- **A relative derivation with atomic excluded middle** (as `RDer`). -/
def RDerA (Ax : Pattern N → Prop) (H : List (Line N)) (Γ : Line N) (s : ℕ) : Prop :=
  ∀ L : List (Line N), SynCheckedA Ax L → (∀ Δ ∈ H, Δ ∈ L) →
    ∃ L' : List (Line N), SynCheckedA Ax (L' ++ L) ∧ Γ ∈ L' ++ L ∧ proofSize L' ≤ s

theorem RDerA.hyp {Γ : Line N} (h : Γ ∈ H) : RDerA Ax H Γ 0 :=
  fun L hL hH => ⟨[], hL, hH Γ h, by simp [proofSize]⟩

theorem RDerA.mono {Γ : Line N} {s s' : ℕ} (h : RDerA Ax H Γ s) (hs : s ≤ s') :
    RDerA Ax H Γ s' := fun L hL hH =>
  let ⟨L', h1, h2, h3⟩ := h L hL hH
  ⟨L', h1, h2, h3.trans hs⟩

theorem RDerA.trans {Γ₀ Γ : Line N} {s₀ s : ℕ} (h₀ : RDerA Ax H Γ₀ s₀)
    (h : RDerA Ax (Γ₀ :: H) Γ s) : RDerA Ax H Γ (s₀ + s) := by
  intro L hL hH
  obtain ⟨L₁, hc₁, hm₁, hs₁⟩ := h₀ L hL hH
  obtain ⟨L₂, hc₂, hm₂, hs₂⟩ := h (L₁ ++ L) hc₁ (by
    intro Δ hΔ
    rcases List.mem_cons.mp hΔ with rfl | hΔ
    · exact hm₁
    · exact List.mem_append_right _ (hH Δ hΔ))
  refine ⟨L₂ ++ L₁, by rw [List.append_assoc]; exact hc₂, by rw [List.append_assoc]; exact hm₂,
    ?_⟩
  rw [proofSize_append]; omega

theorem RDerA.step0 {Γ : Line N} (h : SynStepA Ax [] Γ) : RDerA Ax H Γ (lineSize Γ) := by
  intro L hL _
  refine ⟨[Γ], ?_, by simp, by simp [proofSize]⟩
  show SynCheckedA Ax (Γ :: L)
  exact .cons hL (h.mono (by simp))

theorem RDerA.step1 {Γ₁ Γ : Line N} {s₁ : ℕ} (h₁ : RDerA Ax H Γ₁ s₁) (h : SynStepA Ax [Γ₁] Γ) :
    RDerA Ax H Γ (s₁ + lineSize Γ) := by
  intro L hL hH
  obtain ⟨L₁, hc₁, hm₁, hs₁⟩ := h₁ L hL hH
  refine ⟨Γ :: L₁, .cons hc₁ (h.mono ?_), by simp, ?_⟩
  · intro Δ hΔ
    rw [List.mem_singleton] at hΔ
    subst hΔ
    exact hm₁
  · rw [proofSize_cons]; omega

theorem RDerA.step2 {Γ₁ Γ₂ Γ : Line N} {s₁ s₂ : ℕ} (h₁ : RDerA Ax H Γ₁ s₁)
    (h₂ : RDerA Ax H Γ₂ s₂) (h : SynStepA Ax [Γ₁, Γ₂] Γ) :
    RDerA Ax H Γ (s₁ + s₂ + lineSize Γ) := by
  intro L hL hH
  obtain ⟨L₁, hc₁, hm₁, hs₁⟩ := h₁ L hL hH
  obtain ⟨L₂, hc₂, hm₂, hs₂⟩ := h₂ (L₁ ++ L) hc₁ fun Δ hΔ => List.mem_append_right _ (hH Δ hΔ)
  refine ⟨Γ :: (L₂ ++ L₁), ?_, by simp, ?_⟩
  · show SynCheckedA Ax (Γ :: (L₂ ++ L₁ ++ L))
    rw [List.append_assoc]
    refine .cons hc₂ (h.mono ?_)
    intro Δ hΔ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
    rcases hΔ with rfl | rfl
    · exact List.mem_append_right _ hm₁
    · exact hm₂
  · rw [proofSize_cons, proofSize_append]; omega

theorem RDerA.em {Γ : Line N} {s : ℕ} (x : Fin N) (h₁ : Fm.lit x true ∈ Γ)
    (h₂ : Fm.lit x false ∈ Γ) (hs : lineSize Γ ≤ s) : RDerA Ax H Γ s :=
  (RDerA.step0 (.em x h₁ h₂)).mono hs

theorem RDerA.top {Γ : Line N} {s : ℕ} (h : Fm.and [] ∈ Γ) (hs : lineSize Γ ≤ s) :
    RDerA Ax H Γ s :=
  (RDerA.step0 (.top h)).mono hs

theorem RDerA.ax {Γ : Line N} {s : ℕ} (P : Pattern N) (hP : Ax P)
    (h : ∀ p ∈ P.fixed, Fm.lit p.1 (!p.2) ∈ Γ) (hs : lineSize Γ ≤ s) : RDerA Ax H Γ s :=
  (RDerA.step0 (.ax P hP h)).mono hs

theorem RDerA.orI {Δ Γ : Line N} {s : ℕ} (hΔ : RDerA Ax H Δ s) (A : Fm N) (As : List (Fm N))
    (hA : A ∈ As) (hor : Fm.or As ∈ Γ) (hs : ∀ B ∈ Δ, B = A ∨ B ∈ Γ) :
    RDerA Ax H Γ (s + lineSize Γ) :=
  hΔ.step1 (.orI Δ A As (by simp) hA hor hs)

theorem RDerA.andI {Δ₁ Δ₂ Γ : Line N} {s₁ s₂ : ℕ} (h₁ : RDerA Ax H Δ₁ s₁)
    (h₂ : RDerA Ax H Δ₂ s₂) (A : Fm N) (As : List (Fm N)) (hand : Fm.and (A :: As) ∈ Γ)
    (hs₁ : ∀ B ∈ Δ₁, B = A ∨ B ∈ Γ) (hs₂ : ∀ B ∈ Δ₂, B = Fm.and As ∨ B ∈ Γ) :
    RDerA Ax H Γ (s₁ + s₂ + lineSize Γ) :=
  RDerA.step2 h₁ h₂ (.andI Δ₁ Δ₂ A As (by simp) (by simp) hand hs₁ hs₂)

theorem RDerA.cut {Δ₁ Δ₂ Γ : Line N} {s₁ s₂ : ℕ} (h₁ : RDerA Ax H Δ₁ s₁)
    (h₂ : RDerA Ax H Δ₂ s₂) (A : Fm N) (hs₁ : ∀ B ∈ Δ₁, B = A ∨ B ∈ Γ)
    (hs₂ : ∀ B ∈ Δ₂, B = A.neg ∨ B ∈ Γ) : RDerA Ax H Γ (s₁ + s₂ + lineSize Γ) :=
  RDerA.step2 h₁ h₂ (.cut Δ₁ Δ₂ A (by simp) (by simp) hs₁ hs₂)

theorem RDerA.splitLit {Γ : Line N} (x : Fin N) {s₁ s₂ : ℕ}
    (h₁ : RDerA Ax H (Fm.lit x true :: Γ) s₁) (h₂ : RDerA Ax H (Fm.lit x false :: Γ) s₂) :
    RDerA Ax H Γ (s₁ + s₂ + lineSize Γ) :=
  RDerA.cut h₁ h₂ (Fm.lit x true)
    (fun B hB => by
      rcases List.mem_cons.mp hB with rfl | hB
      · exact Or.inl rfl
      · exact Or.inr hB)
    (fun B hB => by
      rcases List.mem_cons.mp hB with rfl | hB
      · exact Or.inl (by simp [Fm.neg])
      · exact Or.inr hB)

theorem RDerA.refutes {s : ℕ} (h : RDerA Ax [] [] s) :
    ∃ L : List (Line N), SynRefutesA Ax L ∧ proofSize L ≤ s := by
  obtain ⟨L', hc, hm, hs⟩ := h [] .nil (by simp)
  exact ⟨L', ⟨by simpa using hc, by simpa using hm⟩, hs⟩

theorem RDerA.top1 {s : ℕ} (hs : 2 ≤ s) : RDerA Ax H [Fm.and []] s :=
  RDerA.top (by simp) (by simpa [lineSize, Fm.size] using hs)

theorem RDerA.conj {lx A B A' B' : Fm N} {s₁ s₂ : ℕ}
    (hA : RDerA Ax H [lx, A.neg, A'] s₁) (hB : RDerA Ax H [lx, B.neg, B'] s₂) :
    RDerA Ax H [lx, Fm.or [A.neg, B.neg], Fm.and [A', B']]
      (s₁ + s₂ + 6 * (lx.size + A.size + B.size + A'.size + B'.size + 4)) := by
  have l1 : RDerA Ax H [Fm.and []] 2 := RDerA.top1 le_rfl
  have l2 := RDerA.andI hB l1 B' [] (Γ := [lx, B.neg, Fm.and [B']]) (by simp) (by simp)
    (by simp)
  have l3 := RDerA.andI hA l2 A' [B'] (Γ := [lx, A.neg, B.neg, Fm.and [A', B']]) (by simp)
    (by simp) (by simp)
  have l4 := RDerA.orI l3 A.neg [A.neg, B.neg]
    (Γ := [lx, Fm.or [A.neg, B.neg], B.neg, Fm.and [A', B']]) (by simp) (by simp) (by simp)
  have l5 := RDerA.orI l4 B.neg [A.neg, B.neg]
    (Γ := [lx, Fm.or [A.neg, B.neg], Fm.and [A', B']]) (by simp) (by simp) (by simp)
  refine l5.mono ?_
  simp only [lineSize, Fm.size, Fm.size_neg, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

theorem RDerA.disj {lx X Y X' Y' : Fm N} {Ts : List (Fm N)} {s₁ s₂ : ℕ}
    (hX : RDerA Ax H [lx, X.neg, X'] s₁) (hY : RDerA Ax H [lx, Y.neg, Y'] s₂) (hX' : X' ∈ Ts)
    (hY' : Y' ∈ Ts) :
    RDerA Ax H [lx, Fm.and [X.neg, Y.neg], Fm.or Ts]
      (s₁ + s₂ + 5 * (lx.size + X.size + Y.size + (Fm.or Ts).size + 3)) := by
  have l1 := RDerA.orI hX X' Ts (Γ := [lx, X.neg, Fm.or Ts]) hX' (by simp) (by simp)
  have l2 := RDerA.orI hY Y' Ts (Γ := [lx, Y.neg, Fm.or Ts]) hY' (by simp) (by simp)
  have l0 : RDerA Ax H [Fm.and []] 2 := RDerA.top1 le_rfl
  have l3 := RDerA.andI l2 l0 Y.neg [] (Γ := [lx, Fm.and [Y.neg], Fm.or Ts]) (by simp)
    (by simp) (by simp)
  have l4 := RDerA.andI l1 l3 X.neg [Y.neg] (Γ := [lx, Fm.and [X.neg, Y.neg], Fm.or Ts])
    (by simp) (by simp) (by simp)
  refine l4.mono ?_
  simp only [lineSize, Fm.size, Fm.size_neg, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

theorem RDerA.node {lx A B C D A' B' C' D' : Fm N} {Ts : List (Fm N)} {s₁ s₂ s₃ s₄ : ℕ}
    (hA : RDerA Ax H [lx, A.neg, A'] s₁) (hB : RDerA Ax H [lx, B.neg, B'] s₂)
    (hC : RDerA Ax H [lx, C.neg, C'] s₃) (hD : RDerA Ax H [lx, D.neg, D'] s₄)
    (h₁ : Fm.and [A', B'] ∈ Ts) (h₂ : Fm.and [C', D'] ∈ Ts) :
    RDerA Ax H [lx, (Fm.or [Fm.and [A, B], Fm.and [C, D]]).neg, Fm.or Ts]
      (s₁ + s₂ + s₃ + s₄ + 20 * (lx.size + A.size + B.size + C.size + D.size + A'.size +
        B'.size + C'.size + D'.size + (Fm.or Ts).size + 5)) := by
  have hX := RDerA.conj hA hB
  have hY := RDerA.conj hC hD
  rw [← neg_and2] at hX hY
  have hXY := RDerA.disj hX hY h₁ h₂
  rw [neg_or2]
  refine hXY.mono ?_
  simp only [Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-! ### Excluded middle on a parity formula -/

theorem pow4_succ_mul (h : ℕ) : (h + 1 + 1) * 4 ^ (h + 1) = 4 * ((h + 1) * 4 ^ h) + 4 * 4 ^ h := by
  ring

theorem le_succ_mul_pow4 (h : ℕ) : 4 ^ h ≤ (h + 1) * 4 ^ h := Nat.le_mul_of_pos_left _ (by omega)

/-- **Excluded middle on a parity formula, from atomic excluded middle**, under a side formula
`lx` of size `1`: `lx, ¬ pf s h lo b, pf s h lo b` in at most `120 (h + 1) 4^h` symbols. -/
theorem emPf (s : Fin N → Bool) {lx : Fm N} (hlx : lx.size = 1) : ∀ h lo b,
    RDerA Ax H [lx, (pf s h lo b).neg, pf s h lo b] (120 * ((h + 1) * 4 ^ h))
  | 0, lo, b => by
    simp only [pf, leafF]
    split_ifs with hq hs
    · cases b
      · exact RDerA.em ⟨lo, hq⟩ (by simp [Fm.neg]) (by simp) (by
          simp [lineSize, Fm.size, Fm.neg, hlx])
      · exact RDerA.em ⟨lo, hq⟩ (by simp) (by simp [Fm.neg]) (by
          simp [lineSize, Fm.size, Fm.neg, hlx])
    all_goals
      cases b <;> exact RDerA.top (by simp [cst, Fm.neg]) (by
        simp [lineSize, Fm.size, Fm.neg, cst, hlx])
  | h + 1, lo, b => by
    have hP := le_succ_mul_pow4 h
    have e := pow4_succ_mul h
    have e4 : 4 ^ (h + 1) = 4 * 4 ^ h := by rw [pow_succ]; ring
    simp only [pf]
    refine (RDerA.node (emPf s hlx h lo false) (emPf s hlx h (lo + 2 ^ h) b)
      (emPf s hlx h lo true) (emPf s hlx h (lo + 2 ^ h) (!b)) (by simp) (by simp)).mono ?_
    simp only [Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_pf, hlx]
    have := Nat.one_le_pow h 4 (by norm_num)
    omega

/-! ### One variable -/

theorem flipA_leaf (s : Fin N → Bool) (x : Fin N) (a b b' : Bool) (hb : b' = (b ^^ a)) :
    RDerA Ax H [Fm.lit x (!a), (pf s 0 x.val b).neg, pf (fl s x) 0 x.val b'] 4 := by
  subst hb
  have hx : (⟨x.val, x.isLt⟩ : Fin N) = x := rfl
  simp only [pf, leafF, dif_pos x.isLt, hx, fl, Function.update_self]
  cases hsx : s x <;> cases a <;> cases b <;>
    simp only [Bool.not_false, Bool.not_true, cst, Bool.false_eq_true, if_false, if_true,
      Bool.xor_false, Bool.xor_true, Fm.neg, List.map_nil] <;>
    first
    | (refine RDerA.top ?_ ?_ <;> simp [lineSize, Fm.size] <;> done)
    | (refine RDerA.em x ?_ ?_ ?_ <;> simp [lineSize, Fm.size])

/-- **The flip lemma with atomic excluded middle**: `x = a, ¬ pf s h lo b ⊢
pf (fl s x) h lo (b ⊕ a)` in at most `120 (h + 1) 4^h` symbols. -/
theorem flipA_pf (s : Fin N → Bool) (x : Fin N) : ∀ (h lo : ℕ), lo ≤ x.val →
    x.val < lo + 2 ^ h → ∀ a b b' : Bool, b' = (b ^^ a) →
      RDerA Ax H [Fm.lit x (!a), (pf s h lo b).neg, pf (fl s x) h lo b']
        (120 * ((h + 1) * 4 ^ h))
  | 0, lo, h1, h2, a, b, b', hb => by
    have : lo = x.val := by simp at h2; omega
    subst this
    exact (flipA_leaf s x a b b' hb).mono (by simp)
  | h + 1, lo, h1, h2, a, b, b', hb => by
    have e : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
    have hP := le_succ_mul_pow4 h
    have hP1 := Nat.one_le_pow h 4 (by norm_num)
    have eQ := pow4_succ_mul h
    have e4 : 4 ^ (h + 1) = 4 * 4 ^ h := by rw [pow_succ]; ring
    have hlx : (Fm.lit x (!a)).size = 1 := by simp [Fm.size]
    by_cases hx : x.val < lo + 2 ^ h
    · have hR : ∀ c, pf (fl s x) h (lo + 2 ^ h) c = pf s h (lo + 2 ^ h) c := fun c =>
        pf_congr h _ (fun q hq1 _ => by
          have : q ≠ x := fun hqx => by subst hqx; omega
          simp [fl, Function.update_of_ne this]) c
      have ih := flipA_pf s x h lo h1 hx
      simp only [pf, hR]
      have emR := fun c => emPf (Ax := Ax) (H := H) s hlx h (lo + 2 ^ h) c
      cases a
      · simp only [Bool.xor_false] at hb
        subst b'
        refine (RDerA.node (ih false false false rfl) (emR b) (ih false true true rfl)
          (emR (!b)) (by simp) (by simp)).mono ?_
        simp only [Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_pf]
        omega
      · simp only [Bool.xor_true] at hb
        subst b'
        refine (RDerA.node (ih true false true rfl) (emR b) (ih true true false rfl)
          (emR (!b)) (by simp) (by simp)).mono ?_
        simp only [Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_pf]
        omega
    · have hL : ∀ c, pf (fl s x) h lo c = pf s h lo c := fun c =>
        pf_congr h _ (fun q _ hq2 => by
          have : q ≠ x := fun hqx => by subst hqx; omega
          simp [fl, Function.update_of_ne this]) c
      have ih := flipA_pf s x h (lo + 2 ^ h) (by omega) (by omega)
      simp only [pf, hL]
      have emL := fun c => emPf (Ax := Ax) (H := H) s hlx h lo c
      refine (RDerA.node (emL false) (ih a b b' hb) (emL true) (ih a (!b) (!b') (by
        subst hb; cases a <;> cases b <;> rfl)) (by simp) (by simp)).mono ?_
      simp only [Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_pf]
      omega

/-! ### No variable present -/

theorem absentA_pf : ∀ h lo, RDerA Ax H [pf (noSw : Fin N → Bool) h lo false] (100 * 4 ^ h) ∧
    RDerA Ax H [(pf (noSw : Fin N → Bool) h lo true).neg] (100 * 4 ^ h)
  | 0, lo => by
    simp only [pf, leafF_noSw, cst, if_false, if_true, Bool.false_eq_true, Fm.neg, List.map_nil]
    exact ⟨RDerA.top (by simp) (by simp [lineSize, Fm.size]),
      RDerA.top (by simp) (by simp [lineSize, Fm.size])⟩
  | h + 1, lo => by
    obtain ⟨hPf, hPt⟩ := absentA_pf h lo
    obtain ⟨hQf, hQt⟩ := absentA_pf h (lo + 2 ^ h)
    have hP : 1 ≤ 4 ^ h := Nat.one_le_pow _ _ (by norm_num)
    have e4 : 4 ^ (h + 1) = 4 * 4 ^ h := by rw [pow_succ]; ring
    have l0 : RDerA Ax H [Fm.and []] 2 := RDerA.top1 le_rfl
    constructor
    · simp only [pf, Bool.not_false]
      have l1 := RDerA.andI hQf l0 (pf noSw h (lo + 2 ^ h) false) []
        (Γ := [Fm.and [pf noSw h (lo + 2 ^ h) false]]) (by simp) (by simp) (by simp)
      have l2 := RDerA.andI hPf l1 (pf noSw h lo false) [pf noSw h (lo + 2 ^ h) false]
        (Γ := [Fm.and [pf noSw h lo false, pf noSw h (lo + 2 ^ h) false]]) (by simp) (by simp)
        (by simp)
      have l3 := RDerA.orI l2 (Fm.and [pf noSw h lo false, pf noSw h (lo + 2 ^ h) false])
        [Fm.and [pf noSw h lo false, pf noSw h (lo + 2 ^ h) false],
          Fm.and [pf noSw h lo true, pf noSw h (lo + 2 ^ h) true]]
        (Γ := [Fm.or [Fm.and [pf noSw h lo false, pf noSw h (lo + 2 ^ h) false],
          Fm.and [pf noSw h lo true, pf noSw h (lo + 2 ^ h) true]]]) (by simp) (by simp)
        (by simp)
      refine l3.mono ?_
      simp only [lineSize, Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        size_pf]
      omega
    · simp only [pf, Bool.not_true, neg_or2, neg_and2]
      have l1 := RDerA.orI hQt (pf noSw h (lo + 2 ^ h) true).neg
        [(pf noSw h lo false).neg, (pf noSw h (lo + 2 ^ h) true).neg]
        (Γ := [Fm.or [(pf noSw h lo false).neg, (pf noSw h (lo + 2 ^ h) true).neg]]) (by simp)
        (by simp) (by simp)
      have l2 := RDerA.orI hPt (pf noSw h lo true).neg
        [(pf noSw h lo true).neg, (pf noSw h (lo + 2 ^ h) false).neg]
        (Γ := [Fm.or [(pf noSw h lo true).neg, (pf noSw h (lo + 2 ^ h) false).neg]]) (by simp)
        (by simp) (by simp)
      have l3 := RDerA.andI l2 l0
        (Fm.or [(pf noSw h lo true).neg, (pf noSw h (lo + 2 ^ h) false).neg]) []
        (Γ := [Fm.and [Fm.or [(pf noSw h lo true).neg, (pf noSw h (lo + 2 ^ h) false).neg]]])
        (by simp) (by simp) (by simp)
      have l4 := RDerA.andI l1 l3
        (Fm.or [(pf noSw h lo false).neg, (pf noSw h (lo + 2 ^ h) true).neg])
        [Fm.or [(pf noSw h lo true).neg, (pf noSw h (lo + 2 ^ h) false).neg]]
        (Γ := [Fm.and [Fm.or [(pf noSw h lo false).neg, (pf noSw h (lo + 2 ^ h) true).neg],
          Fm.or [(pf noSw h lo true).neg, (pf noSw h (lo + 2 ^ h) false).neg]]])
        (by simp) (by simp) (by simp)
      refine l4.mono ?_
      simp only [lineSize, Fm.size, Fm.size_neg, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, size_pf]
      omega

/-! ### One equation -/

/-- **Adding one equation, with atomic excluded middle**, in at most `4000 (h + 1) 4^h`
symbols. -/
theorem eqA_step (s : Fin N → Bool) (hh : ℕ) (hN : N ≤ 2 ^ hh) (i j k : Fin N) (cu c : Bool)
    (hax : ∀ a₁ a₂ a₃ : Bool, ((a₁ ^^ a₂) ^^ a₃) = cu → ∃ P : Pattern N, Ax P ∧
      ∀ p ∈ P.fixed, p = (i, a₁) ∨ p = (j, a₂) ∨ p = (k, a₃)) :
    RDerA Ax [[pf s hh 0 c]] [pf (fl (fl (fl s i) j) k) hh 0 (c ^^ !cu)]
      (4000 * ((hh + 1) * 4 ^ hh)) := by
  have hP : 1 ≤ 4 ^ hh := Nat.one_le_pow _ _ (by norm_num)
  have hQ := le_succ_mul_pow4 hh
  have hr : ∀ x : Fin N, x.val < 0 + 2 ^ hh := fun x => by have := x.isLt; omega
  have case8 : ∀ e₁ e₂ e₃ : Bool, RDerA Ax [[pf s hh 0 c]]
      [Fm.lit k e₃, Fm.lit j e₂, Fm.lit i e₁, pf (fl (fl (fl s i) j) k) hh 0 (c ^^ !cu)]
      (400 * ((hh + 1) * 4 ^ hh)) := by
    intro e₁ e₂ e₃
    by_cases hc : ((!e₁ ^^ !e₂) ^^ !e₃) = cu
    · obtain ⟨P, hPa, hPm⟩ := hax _ _ _ hc
      refine RDerA.ax P hPa (fun p hp => ?_) ?_
      · rcases hPm p hp with rfl | rfl | rfl <;> simp
      · simp only [lineSize, Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          size_pf]
        omega
    · have d₁ := RDerA.cut (RDerA.hyp (Ax := Ax) (List.mem_singleton_self [pf s hh 0 c]))
        (flipA_pf s i hh 0 (Nat.zero_le _) (hr i) (!e₁) c _ rfl) (pf s hh 0 c)
        (Γ := [Fm.lit i e₁, pf (fl s i) hh 0 (c ^^ !e₁)]) (by simp) (by simp)
      have d₂ := RDerA.cut d₁
        (flipA_pf (fl s i) j hh 0 (Nat.zero_le _) (hr j) (!e₂) (c ^^ !e₁) _ rfl)
        (pf (fl s i) hh 0 (c ^^ !e₁))
        (Γ := [Fm.lit j e₂, Fm.lit i e₁, pf (fl (fl s i) j) hh 0 ((c ^^ !e₁) ^^ !e₂)])
        (by simp) (by simp)
      have d₃ := RDerA.cut d₂
        (flipA_pf (fl (fl s i) j) k hh 0 (Nat.zero_le _) (hr k) (!e₃) ((c ^^ !e₁) ^^ !e₂)
          (c ^^ !cu) (by
            revert hc
            cases e₁ <;> cases e₂ <;> cases e₃ <;> cases cu <;> cases c <;> decide))
        (pf (fl (fl s i) j) hh 0 ((c ^^ !e₁) ^^ !e₂))
        (Γ := [Fm.lit k e₃, Fm.lit j e₂, Fm.lit i e₁,
          pf (fl (fl (fl s i) j) k) hh 0 (c ^^ !cu)]) (by simp) (by simp)
      refine d₃.mono ?_
      simp only [lineSize, Fm.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, size_pf]
      omega
  have m₂ := fun e₁ e₂ => RDerA.splitLit k (case8 e₁ e₂ true) (case8 e₁ e₂ false)
  have m₁ := fun e₁ => RDerA.splitLit j (m₂ e₁ true) (m₂ e₁ false)
  have m₀ := RDerA.splitLit i (m₁ true) (m₁ false)
  refine m₀.mono ?_
  simp only [lineSize, Fm.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    size_pf]
  omega

/-! ### Parity systems -/

section Board

open NearAutomorphism

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sumA_eqs (T : ParityBoard n ι) (hh : ℕ) (hN : n ≤ 2 ^ hh) (D : Finset ι) :
    RDerA (· ∈ NearAutomorphism.board T) [] [pf (oddSt T D) hh 0 (oddCh T D)]
      (100 * 4 ^ hh + D.card * (4000 * ((hh + 1) * 4 ^ hh))) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [oddSt_empty, oddCh_empty]
    exact (absentA_pf hh 0).1.mono (by simp)
  | insert u D hu ih =>
    rw [oddSt_insert T hu, oddCh_insert T hu, Finset.card_insert_of_notMem hu]
    refine (ih.trans (eqA_step _ hh hN _ _ _ _ _ (board_ax T u))).mono (le_of_eq ?_)
    ring

/-- **LK with atomic excluded middle refutes a parity system with an odd dependency**, for any
tree height `h` with `n ≤ 2^h`, in at most `(200 + 4000 |D| (h + 1)) · 4^h + 1` symbols. -/
theorem parityBoard_synRefutesA_height (T : ParityBoard n ι) {D : Finset ι}
    (hD : OddDependency T D) (hh : ℕ) (hN : n ≤ 2 ^ hh) :
    ∃ L : List (Line n), SynRefutesA (· ∈ NearAutomorphism.board T) L ∧
      proofSize L ≤ (200 + 4000 * D.card * (hh + 1)) * 4 ^ hh + 1 := by
  have h1 := sumA_eqs T hh hN D
  rw [oddSt_of_dep hD, oddCh_of_dep hD] at h1
  have h2 := (absentA_pf (Ax := (· ∈ NearAutomorphism.board T)) (H := []) hh 0).2
  have h3 := RDerA.cut h1 h2 (pf noSw hh 0 true) (Γ := []) (by simp) (by simp)
  obtain ⟨L, hL, hs⟩ := h3.refutes
  refine ⟨L, hL, hs.trans (le_of_eq ?_)⟩
  simp only [lineSize, Fm.size, List.map_nil, List.sum_nil]
  ring

/-- **LK with atomic excluded middle refutes a parity system in size `O(|D| n² log n)`.** A
parity system on `n ≥ 1` variables with an odd dependency `D` has a `SynRefutesA` refutation of at
most `4 (200 + 4000 |D| (⌊log₂ n⌋ + 2)) n² + 1` symbols. -/
theorem parityBoard_synRefutesA (T : ParityBoard n ι) {D : Finset ι} (hD : OddDependency T D)
    (hn : 1 ≤ n) : ∃ L : List (Line n), SynRefutesA (· ∈ NearAutomorphism.board T) L ∧
      proofSize L ≤ 4 * (200 + 4000 * D.card * (Nat.log 2 n + 2)) * n ^ 2 + 1 := by
  obtain ⟨L, hL, hs⟩ := parityBoard_synRefutesA_height T hD (Nat.log 2 n + 1)
    (Nat.lt_pow_succ_log_self (by norm_num) n).le
  refine ⟨L, hL, hs.trans ?_⟩
  have h1 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    omega
  have h4 : 4 ^ (Nat.log 2 n + 1) ≤ 4 * n ^ 2 := by
    have : (4 : ℕ) ^ (Nat.log 2 n + 1) = (2 ^ (Nat.log 2 n + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    calc (2 ^ (Nat.log 2 n + 1)) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * n ^ 2 := by ring
  have := Nat.mul_le_mul_left (200 + 4000 * D.card * (Nat.log 2 n + 1 + 1)) h4
  nlinarith

end Board

end SynFrege

end Redundancy
