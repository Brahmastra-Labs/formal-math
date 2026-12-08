import Redundancy.OtherSystems.ParityERQuadratic
import Redundancy.Clausal.ParitySystems

/-!
# Extended resolution on faces and on clauses

A run of the library's extended resolution (definitions by arbitrary binary gates) is translated
into extended resolution with conjunctions of literals, at most fifteen clauses per definition, and
the parity systems get extended resolution refutations of size `O(n²)`. Serves Proposition 11(a) and
Corollary 8.
-/

namespace Redundancy.Clausal


/-! ### Generic facts on textbook steps -/

section Generic

variable {M : ℕ}

/-- `E₁` takes `Γ` to `Γ₁`: any refutation from `Γ₁` extends to one from `Γ`. -/
def Sim (Γ : CNF M) (E₁ : List (ERStep M)) (Γ₁ : CNF M) : Prop :=
  ∀ rest, ERRefutes Γ₁ rest → ERRefutes Γ (E₁ ++ rest)

theorem erRefutes_line {Γ : CNF M} {A : Clause M} {E : List (ERStep M)} (h1 : ¬ Taut A)
    (h2 : Resolves Γ A) (h3 : ERRefutes (insert A Γ) E) : ERRefutes Γ (.line A :: E) :=
  ⟨h1, h2, h3⟩

theorem erRefutes_extend {Γ : CNF M} {z : Fin M} {a b : Lit M} {E : List (ERStep M)}
    (h1 : a.1 ≠ z) (h2 : b.1 ≠ z) (h3 : a ≠ b.neg) (h4 : ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ z)
    (h5 : ERRefutes (Γ ∪ extClauses z a b) E) : ERRefutes Γ (.ext z a b :: E) :=
  ⟨h1, h2, h3, h4, h5⟩

theorem erSize_append (E₁ E₂ : List (ERStep M)) : erSize (E₁ ++ E₂) = erSize E₁ + erSize E₂ := by
  induction E₁ with
  | nil => simp [erSize]
  | cons s E ih =>
    cases s <;> simp only [List.cons_append, erSize, ih] <;> omega

/-- No clause of `Γ` mentions `w`. -/
def Fresh (Γ : CNF M) (w : Fin M) : Prop := ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ w

theorem Fresh.union {Γ Δ : CNF M} {w : Fin M} (h1 : Fresh Γ w) (h2 : Fresh Δ w) :
    Fresh (Γ ∪ Δ) w := by
  intro C hC
  rcases Finset.mem_union.mp hC with h | h
  · exact h1 C h
  · exact h2 C h

theorem fresh_ext {w z : Fin M} {a b : Lit M} (hz : z ≠ w) (ha : a.1 ≠ w) (hb : b.1 ≠ w) :
    Fresh (extClauses z a b) w := by
  intro C hC l hl
  simp only [extClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simpa [Lit.neg]

/-- Every variable of `C` lies in `V`. -/
def VarsIn (V : Finset (Fin M)) (C : Clause M) : Prop := ∀ l ∈ C, l.1 ∈ V

/-- The clauses of `Γ` not in `Γ₀` use only variables of `V`, and `Γ₀ ⊆ Γ`. -/
def Inv (Γ₀ : CNF M) (V : Finset (Fin M)) (Γ : CNF M) : Prop :=
  Γ₀ ⊆ Γ ∧ ∀ C ∈ Γ, C ∈ Γ₀ ∨ VarsIn V C

theorem Inv.refl (Γ₀ : CNF M) (V : Finset (Fin M)) : Inv Γ₀ V Γ₀ :=
  ⟨le_rfl, fun _ h => Or.inl h⟩

theorem Inv.ext {Γ₀ Γ : CNF M} {V : Finset (Fin M)} (h : Inv Γ₀ V Γ) {z : Fin M} {a b : Lit M}
    (hz : z ∈ V) (ha : a.1 ∈ V) (hb : b.1 ∈ V) : Inv Γ₀ V (Γ ∪ extClauses z a b) := by
  refine ⟨h.1.trans Finset.subset_union_left, fun C hC => ?_⟩
  rcases Finset.mem_union.mp hC with hC | hC
  · exact h.2 C hC
  · refine Or.inr fun l hl => ?_
    simp only [extClauses, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with rfl | rfl | rfl <;> simpa [Lit.neg]

theorem Inv.line {Γ₀ Γ : CNF M} {V : Finset (Fin M)} (h : Inv Γ₀ V Γ) {A : Clause M}
    (hA : VarsIn V A) : Inv Γ₀ V (insert A Γ) := by
  refine ⟨h.1.trans (Finset.subset_insert _ _), fun C hC => ?_⟩
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact Or.inr hA
  · exact h.2 C hC

theorem not_taut_of_subset {C K : Clause M} (h : C ⊆ K) (hK : ¬ Taut K) : ¬ Taut C :=
  fun ⟨x, h1, h2⟩ => hK ⟨x, h h1, h h2⟩

theorem not_taut3 {l₁ l₂ l₃ : Lit M} (h12 : l₁.1 ≠ l₂.1) (h13 : l₁.1 ≠ l₃.1)
    (h23 : l₂.1 ≠ l₃.1) : ¬ Taut ({l₁, l₂, l₃} : Clause M) := by
  rintro ⟨x, h1, h2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2 <;> subst e1 <;>
    first | (subst e2; simp_all) | simp_all

theorem not_taut2 {l₁ l₂ : Lit M} (h12 : l₁.1 ≠ l₂.1) : ¬ Taut ({l₁, l₂} : Clause M) := by
  rintro ⟨x, h1, h2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> subst e1 <;>
    first | (subst e2; simp_all) | simp_all

theorem not_taut1 (l : Lit M) : ¬ Taut ({l} : Clause M) := by
  rintro ⟨x, h1, h2⟩
  rw [Finset.mem_singleton] at h1 h2
  rw [← h2] at h1
  simp at h1

theorem VarsIn.mono {V : Finset (Fin M)} {C K : Clause M} (h : VarsIn V K) (hCK : C ⊆ K) :
    VarsIn V C := fun l hl => h l (hCK hl)

theorem varsIn_pair {V : Finset (Fin M)} {l₁ l₂ : Lit M} (h1 : l₁.1 ∈ V) (h2 : l₂.1 ∈ V) :
    VarsIn V ({l₁, l₂} : Clause M) := by
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> assumption

theorem varsIn_triple {V : Finset (Fin M)} {l₁ l₂ l₃ : Lit M} (h1 : l₁.1 ∈ V) (h2 : l₂.1 ∈ V)
    (h3 : l₃.1 ∈ V) : VarsIn V ({l₁, l₂, l₃} : Clause M) := by
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> assumption

theorem varsIn_single {V : Finset (Fin M)} {l₁ : Lit M} (h1 : l₁.1 ∈ V) :
    VarsIn V ({l₁} : Clause M) := by
  intro l hl
  rw [Finset.mem_singleton] at hl
  rw [hl]; exact h1

theorem ext_mem1 (z : Fin M) (a b : Lit M) : ({(z, false), a} : Clause M) ∈ extClauses z a b := by
  simp [extClauses]

theorem ext_mem2 (z : Fin M) (a b : Lit M) : ({(z, false), b} : Clause M) ∈ extClauses z a b := by
  simp [extClauses]

theorem ext_mem3 (z : Fin M) (a b : Lit M) :
    ({(z, true), a.neg, b.neg} : Clause M) ∈ extClauses z a b := by
  simp [extClauses]

/-- The clause falsified exactly where `Z`, `x`, `y` take the values `γ`, `α`, `β`. -/
def Kc (Z x y : Fin M) (γ α β : Bool) : Clause M := {(Z, !γ), (x, !α), (y, !β)}

/-- The variables used by the simulation of one definition, and the facts it needs. -/
structure GateCtx (Γ : CNF M) (V : Finset (Fin M)) (Z P Q x y : Fin M) : Prop where
  hZP : Z ≠ P
  hZQ : Z ≠ Q
  hPQ : P ≠ Q
  hxZ : x ≠ Z
  hxP : x ≠ P
  hxQ : x ≠ Q
  hyZ : y ≠ Z
  hyP : y ≠ P
  hyQ : y ≠ Q
  fZ : Fresh Γ Z
  fP : Fresh Γ P
  fQ : Fresh Γ Q
  mZ : Z ∈ V
  mP : P ∈ V
  mQ : Q ∈ V
  mx : x ∈ V
  my : y ∈ V

/-- **The simulation of a definition `z ↔ g (a, b)`**: at most 15 clauses, after which every
blanket of the definition has a subclause present. -/
def GateOut (Γ : CNF M) (V : Finset (Fin M)) (Z x y : Fin M) (g : Bool → Bool → Bool) : Prop :=
  ∃ E₁ Γ₁, erSize E₁ ≤ 15 ∧ Sim Γ E₁ Γ₁ ∧ Inv Γ V Γ₁ ∧
    ∀ γ α β, (x = y → α = β) → γ ≠ g α β → ∃ C ∈ Γ₁, C ⊆ Kc Z x y γ α β

theorem GateOut.congr {Γ : CNF M} {V : Finset (Fin M)} {Z x y : Fin M}
    {g g' : Bool → Bool → Bool} (he : ∀ α β, (x = y → α = β) → g α β = g' α β)
    (h : GateOut Γ V Z x y g') : GateOut Γ V Z x y g := by
  obtain ⟨E₁, Γ₁, h1, h2, h3, h4⟩ := h
  exact ⟨E₁, Γ₁, h1, h2, h3, fun γ α β hxy hg => h4 γ α β hxy (he α β hxy ▸ hg)⟩

end Generic

/-! ### The gadgets -/

section Gadgets

variable {M : ℕ} {Γ : CNF M} {V : Finset (Fin M)} {Z P Q x y : Fin M}

/-- `z ↔ (x = s) ∧ (y = t)`: one extension, 3 clauses. -/
theorem gate_and (c : GateCtx Γ V Z P Q x y) (hxy : x ≠ y) (s t : Bool) :
    GateOut Γ V Z x y fun α β => (α == s) && (β == t) := by
  have m1 := Finset.mem_union_right Γ (ext_mem1 Z (x, s) (y, t))
  have m2 := Finset.mem_union_right Γ (ext_mem2 Z (x, s) (y, t))
  have m3 := Finset.mem_union_right Γ (ext_mem3 Z (x, s) (y, t))
  refine ⟨[.ext Z (x, s) (y, t)], Γ ∪ extClauses Z (x, s) (y, t), by simp [erSize],
    fun rest h => erRefutes_extend c.hxZ c.hyZ (by simp [Lit.neg, hxy]) c.fZ h,
    (Inv.refl Γ V).ext c.mZ c.mx c.my, ?_⟩
  intro γ α β _ hg
  cases γ <;> cases α <;> cases β <;> cases s <;> cases t <;> simp at hg <;>
    first
    | (refine ⟨_, m1, ?_⟩; simp [Kc, Finset.insert_subset_iff]; done)
    | (refine ⟨_, m2, ?_⟩; simp [Kc, Finset.insert_subset_iff]; done)
    | (refine ⟨_, m3, ?_⟩; simp [Kc, Lit.neg])

/-- The resolvent of `C₀ ∋ w` and `C₁ ∋ w̄` on `w`. -/
def res (C₀ C₁ : Clause M) (w : Fin M) : Clause M := C₀.erase (w, true) ∪ C₁.erase (w, false)

/-- A resolution line, with its resolvent bounded by a clause `S` that is not tautological. -/
theorem res_step {Γ : CNF M} {C₀ C₁ S : Clause M} {w : Fin M} (h0 : C₀ ∈ Γ) (h1 : C₁ ∈ Γ)
    (ht : (w, true) ∈ C₀) (hf : (w, false) ∈ C₁) (hS : res C₀ C₁ w ⊆ S) (hSt : ¬ Taut S)
    {E : List (ERStep M)} (hE : ERRefutes (insert (res C₀ C₁ w) Γ) E) :
    ERRefutes Γ (.line (res C₀ C₁ w) :: E) :=
  erRefutes_line (not_taut_of_subset hS hSt) ⟨w, C₀, h0, C₁, h1, ht, hf, rfl⟩ hE

theorem cov_nand (Z x y : Fin M) (s t γ α β : Bool) (hg : γ ≠ !((α == s) && (β == t))) :
    ({(Z, true), (x, s)} : Clause M) ⊆ Kc Z x y γ α β ∨
      ({(Z, true), (y, t)} : Clause M) ⊆ Kc Z x y γ α β ∨
      ({(Z, false), (x, !s), (y, !t)} : Clause M) ⊆ Kc Z x y γ α β := by
  cases γ <;> cases α <;> cases β <;> cases s <;> cases t <;> simp at hg <;>
    simp [Kc, Finset.insert_subset_iff]

/-- `z ↔ ¬((x = s) ∧ (y = t))`: `p ↔ (x = s) ∧ (y = t)`, `z ↔ p̄ ∧ p̄` and three resolutions,
9 clauses. -/
theorem gate_nand (c : GateCtx Γ V Z P Q x y) (hxy : x ≠ y) (s t : Bool) :
    GateOut Γ V Z x y fun α β => !((α == s) && (β == t)) := by
  have d1 : ({(P, false), (x, s)} : Clause M) ∈
      (Γ ∪ extClauses P (x, s) (y, t)) ∪ extClauses Z (P, false) (P, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem1 _ _ _))
  have d2 : ({(P, false), (y, t)} : Clause M) ∈
      (Γ ∪ extClauses P (x, s) (y, t)) ∪ extClauses Z (P, false) (P, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem2 _ _ _))
  have d3 : ({(P, true), Lit.neg (x, s), Lit.neg (y, t)} : Clause M) ∈
      (Γ ∪ extClauses P (x, s) (y, t)) ∪ extClauses Z (P, false) (P, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem3 _ _ _))
  have e1 : ({(Z, false), (P, false)} : Clause M) ∈
      (Γ ∪ extClauses P (x, s) (y, t)) ∪ extClauses Z (P, false) (P, false) :=
    Finset.mem_union_right _ (ext_mem1 _ _ _)
  have e3 : ({(Z, true), Lit.neg (P, false), Lit.neg (P, false)} : Clause M) ∈
      (Γ ∪ extClauses P (x, s) (y, t)) ∪ extClauses Z (P, false) (P, false) :=
    Finset.mem_union_right _ (ext_mem3 _ _ _)
  have hr1 : res {(Z, true), Lit.neg (P, false), Lit.neg (P, false)} {(P, false), (x, s)} P ⊆
      {(Z, true), (x, s)} := by
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  have hr2 : res {(Z, true), Lit.neg (P, false), Lit.neg (P, false)} {(P, false), (y, t)} P ⊆
      {(Z, true), (y, t)} := by
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  have hr3 : res {(P, true), Lit.neg (x, s), Lit.neg (y, t)} {(Z, false), (P, false)} P ⊆
      {(Z, false), (x, !s), (y, !t)} := by
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  refine ⟨[.ext P (x, s) (y, t), .ext Z (P, false) (P, false),
    .line (res {(Z, true), Lit.neg (P, false), Lit.neg (P, false)} {(P, false), (x, s)} P),
    .line (res {(Z, true), Lit.neg (P, false), Lit.neg (P, false)} {(P, false), (y, t)} P),
    .line (res {(P, true), Lit.neg (x, s), Lit.neg (y, t)} {(Z, false), (P, false)} P)],
    insert (res {(P, true), Lit.neg (x, s), Lit.neg (y, t)} {(Z, false), (P, false)} P)
      (insert (res {(Z, true), Lit.neg (P, false), Lit.neg (P, false)} {(P, false), (y, t)} P)
        (insert (res {(Z, true), Lit.neg (P, false), Lit.neg (P, false)} {(P, false), (x, s)} P)
          ((Γ ∪ extClauses P (x, s) (y, t)) ∪ extClauses Z (P, false) (P, false)))),
    by simp [erSize], fun rest h => ?_, ?_, ?_⟩
  · refine erRefutes_extend c.hxP c.hyP (by simp [Lit.neg, hxy]) c.fP ?_
    refine erRefutes_extend c.hZP.symm c.hZP.symm (by simp [Lit.neg])
      (c.fZ.union (fresh_ext c.hZP.symm c.hxZ c.hyZ)) ?_
    refine res_step e3 d1 (by simp [Lit.neg]) (by simp) hr1 (not_taut2 c.hxZ.symm) ?_
    refine res_step (Finset.mem_insert_of_mem e3) (Finset.mem_insert_of_mem d2) (by simp [Lit.neg])
      (by simp) hr2 (not_taut2 c.hyZ.symm) ?_
    exact res_step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem d3))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e1)) (by simp) (by simp) hr3
      (not_taut3 c.hxZ.symm c.hyZ.symm hxy) h
  · exact ((((((Inv.refl Γ V).ext c.mP c.mx c.my).ext c.mZ c.mP c.mP).line
      ((varsIn_pair c.mZ c.mx).mono hr1)).line ((varsIn_pair c.mZ c.my).mono hr2)).line
      ((varsIn_triple c.mZ c.mx c.my).mono hr3))
  · intro γ α β _ hg
    rcases cov_nand Z x y s t γ α β hg with h | h | h
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        hr1.trans h⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hr2.trans h⟩
    · exact ⟨_, Finset.mem_insert_self _ _, hr3.trans h⟩

theorem res_mono_left {C₀ C₀' C₁ : Clause M} {w : Fin M} (h : C₀ ⊆ C₀') :
    res C₀ C₁ w ⊆ res C₀' C₁ w :=
  Finset.union_subset_union (Finset.erase_subset_erase _ h) le_rfl

theorem res_mono_right {C₀ C₁ C₁' : Clause M} {w : Fin M} (h : C₁ ⊆ C₁') :
    res C₀ C₁ w ⊆ res C₀ C₁' w :=
  Finset.union_subset_union le_rfl (Finset.erase_subset_erase _ h)

theorem cov_xnor (Z x y : Fin M) (s t γ α β : Bool) (hg : γ ≠ ((α == s) == (β == t))) :
    ({(Z, false), (x, !s), (y, t)} : Clause M) ⊆ Kc Z x y γ α β ∨
      ({(Z, false), (x, s), (y, !t)} : Clause M) ⊆ Kc Z x y γ α β ∨
      ({(Z, true), (y, !t), (x, !s)} : Clause M) ⊆ Kc Z x y γ α β ∨
      ({(Z, true), (x, s), (y, t)} : Clause M) ⊆ Kc Z x y γ α β := by
  cases γ <;> cases α <;> cases β <;> cases s <;> cases t <;> simp at hg <;>
    simp [Kc, Finset.insert_subset_iff]

/-- `z ↔ ((x = s) ↔ (y = t))` (this covers `XOR` and `XNOR`): `p ↔ X ∧ Ȳ`, `q ↔ X̄ ∧ Y`,
`z ↔ p̄ ∧ q̄` and six resolutions, 15 clauses. -/
theorem gate_xnor (c : GateCtx Γ V Z P Q x y) (hxy : x ≠ y) (s t : Bool) :
    GateOut Γ V Z x y fun α β => (α == s) == (β == t) := by
  have p1 : ({(P, false), (x, s)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem1 _ _ _)))
  have p2 : ({(P, false), Lit.neg (y, t)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem2 _ _ _)))
  have p3 : ({(P, true), Lit.neg (x, s), Lit.neg (Lit.neg (y, t))} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem3 _ _ _)))
  have q1 : ({(Q, false), Lit.neg (x, s)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem1 _ _ _))
  have q2 : ({(Q, false), (y, t)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem2 _ _ _))
  have q3 : ({(Q, true), Lit.neg (Lit.neg (x, s)), Lit.neg (y, t)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem3 _ _ _))
  have z1 : ({(Z, false), (P, false)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_right _ (ext_mem1 _ _ _)
  have z2 : ({(Z, false), (Q, false)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_right _ (ext_mem2 _ _ _)
  have z3 : ({(Z, true), Lit.neg (P, false), Lit.neg (Q, false)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false) :=
    Finset.mem_union_right _ (ext_mem3 _ _ _)
  have hr1 : res {(P, true), Lit.neg (x, s), Lit.neg (Lit.neg (y, t))} {(Z, false), (P, false)} P ⊆
      {(Z, false), (x, !s), (y, t)} := by
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  have hr2 : res {(Q, true), Lit.neg (Lit.neg (x, s)), Lit.neg (y, t)} {(Z, false), (Q, false)} Q ⊆
      {(Z, false), (x, s), (y, !t)} := by
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  have hr3 : res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)} {(P, false), Lit.neg (y,
      t)} P ⊆
      {(Z, true), (Q, true), (y, !t)} := by
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  have hr4 : res (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), Lit.neg (y, t)} P) {(Q, false), Lit.neg (x, s)} Q ⊆
      {(Z, true), (y, !t), (x, !s)} := by
    refine (res_mono_left hr3).trans ?_
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  have hr5 : res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)} {(P, false), (x, s)} P ⊆
      {(Z, true), (Q, true), (x, s)} := by
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff,
      Lit.neg]
  have hr6 : res (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), (x, s)} P) {(Q, false), (y, t)} Q ⊆ {(Z, true), (x, s), (y, t)} := by
    refine (res_mono_left hr5).trans ?_
    simp [res, Finset.union_subset_iff, ← Finset.subset_insert_iff, Finset.insert_subset_iff]
  have hQ3 : (Q, true) ∈ res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), Lit.neg (y, t)} P := by
    simp [res, Lit.neg, c.hPQ.symm]
  have hQ5 : (Q, true) ∈ res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), (x, s)} P := by
    simp [res, Lit.neg, c.hPQ.symm]
  refine ⟨[.ext P (x, s) (Lit.neg (y, t)), .ext Q (Lit.neg (x, s)) (y, t),
    .ext Z (P, false) (Q, false),
    .line (res {(P, true), Lit.neg (x, s), Lit.neg (Lit.neg (y, t))} {(Z, false), (P, false)} P),
    .line (res {(Q, true), Lit.neg (Lit.neg (x, s)), Lit.neg (y, t)} {(Z, false), (Q, false)} Q),
    .line (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)} {(P, false), Lit.neg (y, t)} P),
    .line (res (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), Lit.neg (y, t)} P) {(Q, false), Lit.neg (x, s)} Q),
    .line (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)} {(P, false), (x, s)} P),
    .line (res (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), (x, s)} P) {(Q, false), (y, t)} Q)],
    insert (res (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), (x, s)} P) {(Q, false), (y, t)} Q)
    (insert (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)} {(P, false), (x, s)} P)
    (insert (res (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), Lit.neg (y, t)} P) {(Q, false), Lit.neg (x, s)} Q)
    (insert (res {(Z, true), Lit.neg (P, false), Lit.neg (Q, false)}
      {(P, false), Lit.neg (y, t)} P)
    (insert (res {(Q, true), Lit.neg (Lit.neg (x, s)), Lit.neg (y, t)}
      {(Z, false), (Q, false)} Q)
    (insert (res {(P, true), Lit.neg (x, s), Lit.neg (Lit.neg (y, t))}
      {(Z, false), (P, false)} P)
    (((Γ ∪ extClauses P (x, s) (Lit.neg (y, t))) ∪ extClauses Q (Lit.neg (x, s)) (y, t)) ∪
        extClauses Z (P, false) (Q, false))))))),
    by simp [erSize], fun rest h => ?_, ?_, ?_⟩
  · refine erRefutes_extend c.hxP c.hyP (by simp [Lit.neg, hxy]) c.fP ?_
    refine erRefutes_extend c.hxQ c.hyQ (by simp [Lit.neg, hxy])
      (c.fQ.union (fresh_ext c.hPQ c.hxQ c.hyQ)) ?_
    refine erRefutes_extend c.hZP.symm c.hZQ.symm (by simp [Lit.neg, c.hPQ])
      ((c.fZ.union (fresh_ext c.hZP.symm c.hxZ c.hyZ)).union
        (fresh_ext c.hZQ.symm c.hxZ c.hyZ)) ?_
    refine res_step p3 z1 (by simp) (by simp) hr1 (not_taut3 c.hxZ.symm c.hyZ.symm hxy) ?_
    refine res_step (Finset.mem_insert_of_mem q3) (Finset.mem_insert_of_mem z2) (by simp)
      (by simp) hr2 (not_taut3 c.hxZ.symm c.hyZ.symm hxy) ?_
    refine res_step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem z3))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p2)) (by simp [Lit.neg])
      (by simp) hr3 (not_taut3 c.hZQ c.hyZ.symm c.hyQ.symm) ?_
    refine res_step (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem q1)))
      hQ3 (by simp) hr4 (not_taut3 c.hyZ.symm c.hxZ.symm (Ne.symm hxy)) ?_
    refine res_step
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem z3))))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem p1)))) (by simp [Lit.neg])
      (by simp) hr5 (not_taut3 c.hZQ c.hxZ.symm c.hxQ.symm) ?_
    exact res_step (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem q2)))))
      hQ5 (by simp) hr6 (not_taut3 c.hxZ.symm c.hyZ.symm hxy) h
  · have i0 := (((Inv.refl Γ V).ext (z := P) (a := (x, s)) (b := Lit.neg (y, t)) c.mP c.mx
      c.my).ext (z := Q) (a := Lit.neg (x, s)) (b := (y, t)) c.mQ c.mx c.my).ext (z := Z)
      (a := (P, false)) (b := (Q, false)) c.mZ c.mP c.mQ
    have i1 := i0.line ((varsIn_triple c.mZ c.mx c.my).mono hr1)
    have i2 := i1.line ((varsIn_triple c.mZ c.mx c.my).mono hr2)
    have i3 := i2.line ((varsIn_triple c.mZ c.mQ c.my).mono hr3)
    have i4 := i3.line ((varsIn_triple c.mZ c.my c.mx).mono hr4)
    have i5 := i4.line ((varsIn_triple c.mZ c.mQ c.mx).mono hr5)
    exact i5.line ((varsIn_triple c.mZ c.mx c.my).mono hr6)
  · intro γ α β _ hg
    rcases cov_xnor Z x y s t γ α β hg with h | h | h | h
    · refine ⟨_, ?_, hr1.trans h⟩
      iterate 5 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _
    · refine ⟨_, ?_, hr2.trans h⟩
      iterate 4 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _
    · refine ⟨_, ?_, hr4.trans h⟩
      iterate 2 apply Finset.mem_insert_of_mem
      exact Finset.mem_insert_self _ _
    · exact ⟨_, Finset.mem_insert_self _ _, hr6.trans h⟩

/-- `z ↔ (x = s)`: one extension `z ↔ X ∧ X`, 3 clauses. -/
theorem gate_projx (c : GateCtx Γ V Z P Q x y) (s : Bool) :
    GateOut Γ V Z x y fun α _ => α == s := by
  have m1 := Finset.mem_union_right Γ (ext_mem1 Z (x, s) (x, s))
  have m3 := Finset.mem_union_right Γ (ext_mem3 Z (x, s) (x, s))
  refine ⟨[.ext Z (x, s) (x, s)], Γ ∪ extClauses Z (x, s) (x, s), by simp [erSize],
    fun rest h => erRefutes_extend c.hxZ c.hxZ (by simp [Lit.neg]) c.fZ h,
    (Inv.refl Γ V).ext c.mZ c.mx c.mx, ?_⟩
  intro γ α β _ hg
  cases γ <;> cases α <;> cases s <;> simp at hg <;>
    first
    | (refine ⟨_, m1, ?_⟩; simp [Kc, Finset.insert_subset_iff]; done)
    | (refine ⟨_, m3, ?_⟩; simp [Kc, Finset.insert_subset_iff, Lit.neg])

/-- `z ↔ (y = t)`: one extension `z ↔ Y ∧ Y`, 3 clauses. -/
theorem gate_projy (c : GateCtx Γ V Z P Q x y) (t : Bool) :
    GateOut Γ V Z x y fun _ β => β == t := by
  have m1 := Finset.mem_union_right Γ (ext_mem1 Z (y, t) (y, t))
  have m3 := Finset.mem_union_right Γ (ext_mem3 Z (y, t) (y, t))
  refine ⟨[.ext Z (y, t) (y, t)], Γ ∪ extClauses Z (y, t) (y, t), by simp [erSize],
    fun rest h => erRefutes_extend c.hyZ c.hyZ (by simp [Lit.neg]) c.fZ h,
    (Inv.refl Γ V).ext c.mZ c.my c.my, ?_⟩
  intro γ α β _ hg
  cases γ <;> cases β <;> cases t <;> simp at hg <;>
    first
    | (refine ⟨_, m1, ?_⟩; simp [Kc, Finset.insert_subset_iff]; done)
    | (refine ⟨_, m3, ?_⟩; simp [Kc, Finset.insert_subset_iff, Lit.neg])

/-- `z ↔ 0`: `p ↔ x ∧ x`, `z ↔ p ∧ x̄` and two resolutions, 8 clauses. -/
theorem gate_false (c : GateCtx Γ V Z P Q x y) : GateOut Γ V Z x y fun _ _ => false := by
  have p1 : ({(P, false), (x, true)} : Clause M) ∈
      (Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Z (P, true) (x, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem1 _ _ _))
  have z1 : ({(Z, false), (P, true)} : Clause M) ∈
      (Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Z (P, true) (x, false) :=
    Finset.mem_union_right _ (ext_mem1 _ _ _)
  have z2 : ({(Z, false), (x, false)} : Clause M) ∈
      (Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Z (P, true) (x, false) :=
    Finset.mem_union_right _ (ext_mem2 _ _ _)
  have hr1 : res {(Z, false), (P, true)} {(P, false), (x, true)} P ⊆ {(Z, false), (x, true)} := by
    simp [res, ← Finset.subset_insert_iff, Finset.insert_subset_iff]
  have hr2 : res (res {(Z, false), (P, true)} {(P, false), (x, true)} P)
      {(Z, false), (x, false)} x ⊆ {(Z, false)} := by
    refine (res_mono_left hr1).trans fun l hl => ?_
    simp only [res, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hl ⊢
    tauto
  have hx1 : (x, true) ∈ res {(Z, false), (P, true)} {(P, false), (x, true)} P := by
    simp [res, c.hxP]
  refine ⟨[.ext P (x, true) (x, true), .ext Z (P, true) (x, false),
    .line (res {(Z, false), (P, true)} {(P, false), (x, true)} P),
    .line (res (res {(Z, false), (P, true)} {(P, false), (x, true)} P)
      {(Z, false), (x, false)} x)],
    insert (res (res {(Z, false), (P, true)} {(P, false), (x, true)} P)
      {(Z, false), (x, false)} x) (insert (res {(Z, false), (P, true)} {(P, false), (x, true)} P)
        ((Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Z (P, true) (x, false))),
    by simp [erSize], fun rest h => ?_, ?_, ?_⟩
  · refine erRefutes_extend c.hxP c.hxP (by simp [Lit.neg]) c.fP ?_
    refine erRefutes_extend c.hZP.symm c.hxZ (by simp [Lit.neg, c.hxP.symm])
      (c.fZ.union (fresh_ext c.hZP.symm c.hxZ c.hxZ)) ?_
    refine res_step z1 p1 (by simp) (by simp) hr1 (not_taut2 c.hxZ.symm) ?_
    exact res_step (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem z2) hx1 (by simp) hr2
      (not_taut1 _) h
  · exact (((((Inv.refl Γ V).ext c.mP c.mx c.mx).ext c.mZ c.mP c.mx).line
      ((varsIn_pair c.mZ c.mx).mono hr1)).line ((varsIn_single c.mZ).mono hr2))
  · intro γ α β _ hg
    refine ⟨_, Finset.mem_insert_self _ _, hr2.trans ?_⟩
    cases γ
    · exact absurd rfl hg
    · simp [Kc]

/-- `z ↔ 1`: `p ↔ x ∧ x`, `q ↔ p ∧ x̄`, `z ↔ q̄ ∧ q̄` and three resolutions, 12 clauses. -/
theorem gate_true (c : GateCtx Γ V Z P Q x y) : GateOut Γ V Z x y fun _ _ => true := by
  have p1 : ({(P, false), (x, true)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Q (P, true) (x, false)) ∪
        extClauses Z (Q, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem1 _ _ _)))
  have q1 : ({(Q, false), (P, true)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Q (P, true) (x, false)) ∪
        extClauses Z (Q, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem1 _ _ _))
  have q2 : ({(Q, false), (x, false)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Q (P, true) (x, false)) ∪
        extClauses Z (Q, false) (Q, false) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (ext_mem2 _ _ _))
  have z3 : ({(Z, true), Lit.neg (Q, false), Lit.neg (Q, false)} : Clause M) ∈
      ((Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Q (P, true) (x, false)) ∪
        extClauses Z (Q, false) (Q, false) :=
    Finset.mem_union_right _ (ext_mem3 _ _ _)
  have hr1 : res {(Q, false), (P, true)} {(P, false), (x, true)} P ⊆ {(Q, false), (x, true)} := by
    simp [res, ← Finset.subset_insert_iff, Finset.insert_subset_iff]
  have hr2 : res (res {(Q, false), (P, true)} {(P, false), (x, true)} P)
      {(Q, false), (x, false)} x ⊆ {(Q, false)} := by
    refine (res_mono_left hr1).trans fun l hl => ?_
    simp only [res, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hl ⊢
    tauto
  have hr3 : res {(Z, true), Lit.neg (Q, false), Lit.neg (Q, false)}
      (res (res {(Q, false), (P, true)} {(P, false), (x, true)} P) {(Q, false), (x, false)} x)
      Q ⊆ {(Z, true)} := by
    refine (res_mono_right hr2).trans fun l hl => ?_
    simp only [res, Lit.neg, Bool.not_false, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton] at hl ⊢
    tauto
  have hx1 : (x, true) ∈ res {(Q, false), (P, true)} {(P, false), (x, true)} P := by
    simp [res, c.hxP]
  have hQ2 : (Q, false) ∈ res (res {(Q, false), (P, true)} {(P, false), (x, true)} P)
      {(Q, false), (x, false)} x := by
    simp [res, c.hxQ.symm]
  refine ⟨[.ext P (x, true) (x, true), .ext Q (P, true) (x, false),
    .ext Z (Q, false) (Q, false),
    .line (res {(Q, false), (P, true)} {(P, false), (x, true)} P),
    .line (res (res {(Q, false), (P, true)} {(P, false), (x, true)} P)
      {(Q, false), (x, false)} x),
    .line (res {(Z, true), Lit.neg (Q, false), Lit.neg (Q, false)}
      (res (res {(Q, false), (P, true)} {(P, false), (x, true)} P) {(Q, false), (x, false)} x)
      Q)],
    insert (res {(Z, true), Lit.neg (Q, false), Lit.neg (Q, false)}
      (res (res {(Q, false), (P, true)} {(P, false), (x, true)} P) {(Q, false), (x, false)} x) Q)
    (insert (res (res {(Q, false), (P, true)} {(P, false), (x, true)} P)
      {(Q, false), (x, false)} x)
    (insert (res {(Q, false), (P, true)} {(P, false), (x, true)} P)
      (((Γ ∪ extClauses P (x, true) (x, true)) ∪ extClauses Q (P, true) (x, false)) ∪
        extClauses Z (Q, false) (Q, false)))),
    by simp [erSize], fun rest h => ?_, ?_, ?_⟩
  · refine erRefutes_extend c.hxP c.hxP (by simp [Lit.neg]) c.fP ?_
    refine erRefutes_extend c.hPQ c.hxQ (by simp [Lit.neg, c.hxP.symm])
      (c.fQ.union (fresh_ext c.hPQ c.hxQ c.hxQ)) ?_
    refine erRefutes_extend c.hZQ.symm c.hZQ.symm (by simp [Lit.neg])
      ((c.fZ.union (fresh_ext c.hZP.symm c.hxZ c.hxZ)).union
        (fresh_ext c.hZQ.symm c.hZP.symm c.hxZ)) ?_
    refine res_step q1 p1 (by simp) (by simp) hr1 (not_taut2 c.hxQ.symm) ?_
    refine res_step (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem q2) hx1 (by simp) hr2
      (not_taut1 _) ?_
    exact res_step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem z3))
      (Finset.mem_insert_self _ _) (by simp [Lit.neg]) hQ2 hr3 (not_taut1 _) h
  · exact ((((((Inv.refl Γ V).ext c.mP c.mx c.mx).ext c.mQ c.mP c.mx).ext c.mZ c.mQ c.mQ).line
      ((varsIn_pair c.mQ c.mx).mono hr1)).line ((varsIn_single c.mQ).mono hr2)).line
      ((varsIn_single c.mZ).mono hr3)
  · intro γ α β _ hg
    refine ⟨_, Finset.mem_insert_self _ _, hr3.trans ?_⟩
    cases γ
    · simp [Kc]
    · exact absurd rfl hg

/-- **Every definition `z ↔ g (x, y)` is simulated in at most 15 clauses**, whatever `g`. -/
theorem gate_sim (c : GateCtx Γ V Z P Q x y) (g : Bool → Bool → Bool) : GateOut Γ V Z x y g := by
  by_cases hxy : x = y
  · subst hxy
    cases h1 : g true true <;> cases h0 : g false false
    · exact (gate_false c).congr fun α β e => by
        obtain rfl := e rfl; cases α <;> simp [h1, h0]
    · exact (gate_projx c false).congr fun α β e => by
        obtain rfl := e rfl; cases α <;> simp [h1, h0]
    · exact (gate_projx c true).congr fun α β e => by
        obtain rfl := e rfl; cases α <;> simp [h1, h0]
    · exact (gate_true c).congr fun α β e => by
        obtain rfl := e rfl; cases α <;> simp [h1, h0]
  · cases h1 : g true true <;> cases h2 : g true false <;> cases h3 : g false true <;>
      cases h4 : g false false
    · exact (gate_false c).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_and c hxy false false).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_and c hxy false true).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_projx c false).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_and c hxy true false).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_projy c false).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_xnor c hxy true false).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_nand c hxy true true).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_and c hxy true true).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_xnor c hxy true true).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_projy c true).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_nand c hxy true false).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_projx c true).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_nand c hxy false true).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_nand c hxy false false).congr fun α β _ => by cases α <;> cases β <;> simp [*]
    · exact (gate_true c).congr fun α β _ => by cases α <;> cases β <;> simp [*]

end Gadgets

/-! ### The translation -/

section Translate

variable {N : ℕ}

def ιv (N : ℕ) (i : Fin N) : Fin (3 * N) := Fin.castLE (by omega) i

/-- The two auxiliary variables of the variable `z`: `N + 2 z` and `N + 2 z + 1`. -/
def aux (z : Fin N) (k : Fin 2) : Fin (3 * N) := ⟨N + 2 * z.val + k.val, by omega⟩

def trC (C : Clause N) : Clause (3 * N) := C.image fun l => (ιv N l.1, l.2)

theorem ιv_inj {i j : Fin N} (h : ιv N i = ιv N j) : i = j := Fin.castLE_injective _ h

theorem ιv_ne_aux (i z : Fin N) (k : Fin 2) : ιv N i ≠ aux z k := by
  intro h
  have := congrArg Fin.val h
  simp [ιv, aux] at this
  omega

theorem aux_inj {i z : Fin N} {k k' : Fin 2} (h : aux i k = aux z k') : i = z ∧ k = k' := by
  have := congrArg Fin.val h
  simp only [aux] at this
  constructor
  · ext; omega
  · ext; omega

theorem aux_ne (z : Fin N) : aux z 0 ≠ aux z 1 := fun h => by
  have := (aux_inj h).2
  exact absurd this (by decide)

theorem trC_mono {C D : Clause N} (h : C ⊆ D) : trC C ⊆ trC D := Finset.image_subset_image h

theorem trC_insert (l : Lit N) (C : Clause N) :
    trC (insert l C) = insert (ιv N l.1, l.2) (trC C) := Finset.image_insert _ _ _

theorem not_taut_trC {C : Clause N} (h : ¬ Taut C) : ¬ Taut (trC C) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨l1, hl1, e1⟩ := Finset.mem_image.mp h1
  obtain ⟨l2, hl2, e2⟩ := Finset.mem_image.mp h2
  simp only [Prod.mk.injEq] at e1 e2
  have h12 : l1.1 = l2.1 := ιv_inj (e1.1.trans e2.1.symm)
  refine h ⟨l1.1, ?_, ?_⟩
  · have : l1 = (l1.1, true) := Prod.ext rfl e1.2
    rw [← this]; exact hl1
  · have : l2 = (l1.1, false) := Prod.ext h12.symm e2.2
    rw [← this]; exact hl2

/-- The variable `i` is read by a face of `G`. -/
def Used (G : Finset (Pattern N)) (i : Fin N) : Prop := ∃ P ∈ G, i ∈ P.support

def Rel (G : Finset (Pattern N)) (Γ : CNF (3 * N)) : Prop :=
  (∀ P ∈ G, ∃ C ∈ Γ, C ⊆ trC (clauseOf P)) ∧
    ∀ C ∈ Γ, ∀ l ∈ C, ∃ i, Used G i ∧ (l.1 = ιv N i ∨ l.1 = aux i 0 ∨ l.1 = aux i 1)

theorem used_mono {G G' : Finset (Pattern N)} (h : G ⊆ G') {i : Fin N} (hi : Used G i) :
    Used G' i := by
  obtain ⟨P, hP, hi⟩ := hi
  exact ⟨P, h hP, hi⟩

theorem clauseOf_mono' {P A : Pattern N} (h : P.Le A) : clauseOf P ⊆ clauseOf A :=
  Finset.image_subset_image h

theorem clauseOf_subset_insert' {P A : Pattern N} {i : Fin N} {b : Bool}
    (h : P.fixed ⊆ insert (i, b) A.fixed) : clauseOf P ⊆ insert (i, !b) (clauseOf A) := by
  intro l hl
  rcases Finset.mem_insert.mp (h (mem_clauseOf.mp hl)) with e | hA
  · have : l = (i, !b) := by rw [← neg_neg l, e]; rfl
    rw [this]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_clauseOf.mpr hA)

theorem sieve_weak {G : Finset (Pattern N)} {A : Pattern N} (h : FamilySieveStep G A) :
    (∃ P ∈ G, clauseOf P ⊆ clauseOf A) ∨ ∃ i : Fin N, ∃ P0 ∈ G, ∃ P1 ∈ G,
      clauseOf P0 ⊆ insert (i, true) (clauseOf A) ∧
        clauseOf P1 ⊆ insert (i, false) (clauseOf A) := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P, hP, clauseOf_mono' hle⟩
  · by_cases ht : (i, true) ∈ A.fixed
    · exact Or.inl ⟨P1, hP1,
        clauseOf_mono' (Pattern.le_of_forall_covers fun v hv => h1 v ⟨hv, hv _ ht⟩)⟩
    · by_cases hf : (i, false) ∈ A.fixed
      · exact Or.inl ⟨P0, hP0,
          clauseOf_mono' (Pattern.le_of_forall_covers fun v hv => h0 v ⟨hv, hv _ hf⟩)⟩
      · have hfree : A.Free i := ⟨ht, hf⟩
        have l0 : P0.Le (A.assign i false hfree) := Pattern.le_of_forall_covers fun v hv =>
          h0 v ((Pattern.assign_covers_iff A i false hfree v).mp hv)
        have l1 : P1.Le (A.assign i true hfree) := Pattern.le_of_forall_covers fun v hv =>
          h1 v ((Pattern.assign_covers_iff A i true hfree v).mp hv)
        exact Or.inr ⟨i, P0, hP0, P1, hP1, clauseOf_subset_insert' l0,
          clauseOf_subset_insert' l1⟩

/-- **A sieve step costs at most one resolution line**: weakening is eliminated. -/
theorem sieve_sim {G : Finset (Pattern N)} {Γ : CNF (3 * N)} {A : Pattern N} (hR : Rel G Γ)
    (h : FamilySieveStep G A) :
    ∃ E₁ Γ', erSize E₁ ≤ 1 ∧ Sim Γ E₁ Γ' ∧ Rel (insert A G) Γ' := by
  have hR2 : ∀ C ∈ Γ, ∀ l ∈ C, ∃ i, Used (insert A G) i ∧
      (l.1 = ιv N i ∨ l.1 = aux i 0 ∨ l.1 = aux i 1) := fun C hC l hl => by
    obtain ⟨i, hi, e⟩ := hR.2 C hC l hl
    exact ⟨i, used_mono (Finset.subset_insert _ _) hi, e⟩
  -- the case where a present clause already lies inside the clause of `A`
  have keep : ∀ C ∈ Γ, C ⊆ trC (clauseOf A) →
      ∃ E₁ Γ', erSize E₁ ≤ 1 ∧ Sim Γ E₁ Γ' ∧ Rel (insert A G) Γ' := fun C hC hCA =>
    ⟨[], Γ, by simp [erSize], fun rest h => h, fun P hP => by
      rcases Finset.mem_insert.mp hP with rfl | hP
      · exact ⟨C, hC, hCA⟩
      · exact hR.1 P hP, hR2⟩
  rcases sieve_weak h with ⟨P, hP, hPA⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · obtain ⟨C, hC, hCP⟩ := hR.1 P hP
    exact keep C hC (hCP.trans (trC_mono hPA))
  · obtain ⟨C₀, hC₀, hC₀P⟩ := hR.1 P0 hP0
    obtain ⟨C₁, hC₁, hC₁P⟩ := hR.1 P1 hP1
    have s0 : C₀ ⊆ insert (ιv N i, true) (trC (clauseOf A)) :=
      (hC₀P.trans (trC_mono h0)).trans (trC_insert _ _).le
    have s1 : C₁ ⊆ insert (ιv N i, false) (trC (clauseOf A)) :=
      (hC₁P.trans (trC_mono h1)).trans (trC_insert _ _).le
    by_cases ht : (ιv N i, true) ∈ C₀
    · by_cases hf : (ιv N i, false) ∈ C₁
      · have hsub : res C₀ C₁ (ιv N i) ⊆ trC (clauseOf A) :=
          Finset.union_subset (Finset.subset_insert_iff.mp s0) (Finset.subset_insert_iff.mp s1)
        refine ⟨[.line (res C₀ C₁ (ιv N i))], insert (res C₀ C₁ (ιv N i)) Γ, by simp [erSize],
          fun rest h => res_step hC₀ hC₁ ht hf hsub
            (not_taut_trC (not_tautology_clauseOf A)) h, fun P hP => ?_, fun C hC l hl => ?_⟩
        · rcases Finset.mem_insert.mp hP with rfl | hP
          · exact ⟨_, Finset.mem_insert_self _ _, hsub⟩
          · obtain ⟨C, hC, hCP⟩ := hR.1 P hP
            exact ⟨C, Finset.mem_insert_of_mem hC, hCP⟩
        · rcases Finset.mem_insert.mp hC with rfl | hC
          · rcases Finset.mem_union.mp hl with hl | hl
            · exact hR2 C₀ hC₀ l (Finset.mem_of_mem_erase hl)
            · exact hR2 C₁ hC₁ l (Finset.mem_of_mem_erase hl)
          · exact hR2 C hC l hl
      · exact keep C₁ hC₁ ((Finset.subset_insert_iff_of_notMem hf).mp s1)
    · exact keep C₀ hC₀ ((Finset.subset_insert_iff_of_notMem ht).mp s0)

theorem trC_slice (z a b : Fin N) (v : Fin N → Bool) :
    trC (clauseOf (Pattern.slice {z, a, b} v)) =
      Kc (ιv N z) (ιv N a) (ιv N b) (v z) (v a) (v b) := by
  simp only [trC, clauseOf, negate, Pattern.slice, Kc, Finset.image_insert,
    Finset.image_singleton]
  rfl

/-- **A definition costs at most 15 clauses.** -/
theorem extend_sim {G : Finset (Pattern N)} {Γ : CNF (3 * N)} (hR : Rel G Γ) {z a b : Fin N}
    {g : Bool → Bool → Bool} (ha : a ≠ z) (hb : b ≠ z) (hz : ∀ P ∈ G, z ∉ P.support) :
    ∃ E₁ Γ', erSize E₁ ≤ 15 ∧ Sim Γ E₁ Γ' ∧ Rel (G ∪ defBlankets z a b g) Γ' := by
  classical
  have hfr : ∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ ιv N z ∧ l.1 ≠ aux z 0 ∧ l.1 ≠ aux z 1 := by
    intro C hC l hl
    obtain ⟨i, ⟨P, hP, hiP⟩, e⟩ := hR.2 C hC l hl
    have hiz : i ≠ z := fun h => hz P hP (h ▸ hiP)
    rcases e with e | e | e <;> rw [e] <;> refine ⟨?_, ?_, ?_⟩
    · exact fun h => hiz (ιv_inj h)
    · exact ιv_ne_aux _ _ _
    · exact ιv_ne_aux _ _ _
    · exact fun h => ιv_ne_aux z i 0 h.symm
    · exact fun h => hiz (aux_inj h).1
    · exact fun h => hiz (aux_inj h).1
    · exact fun h => ιv_ne_aux z i 1 h.symm
    · exact fun h => hiz (aux_inj h).1
    · exact fun h => hiz (aux_inj h).1
  have c : GateCtx Γ {ιv N z, aux z 0, aux z 1, ιv N a, ιv N b} (ιv N z) (aux z 0) (aux z 1)
      (ιv N a) (ιv N b) :=
    { hZP := ιv_ne_aux _ _ _
      hZQ := ιv_ne_aux _ _ _
      hPQ := aux_ne z
      hxZ := fun h => ha (ιv_inj h)
      hxP := ιv_ne_aux _ _ _
      hxQ := ιv_ne_aux _ _ _
      hyZ := fun h => hb (ιv_inj h)
      hyP := ιv_ne_aux _ _ _
      hyQ := ιv_ne_aux _ _ _
      fZ := fun C hC l hl => (hfr C hC l hl).1
      fP := fun C hC l hl => (hfr C hC l hl).2.1
      fQ := fun C hC l hl => (hfr C hC l hl).2.2
      mZ := by simp
      mP := by simp
      mQ := by simp
      mx := by simp
      my := by simp }
  obtain ⟨E₁, Γ₁, hs, hsim, hinv, hcov⟩ := gate_sim c g
  -- a blanket of the definition, which reads `z`, `a` and `b`
  set v₀ : Fin N → Bool := Function.update (fun _ => false) z (!g false false) with hv₀
  have hne : v₀ z ≠ g (v₀ a) (v₀ b) := by
    rw [hv₀, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
    cases g false false <;> decide
  have hmem := mem_defBlankets_of_ne hne
  have hused : ∀ i ∈ ({z, a, b} : Finset (Fin N)), Used (G ∪ defBlankets z a b g) i :=
    fun i hi => ⟨_, Finset.mem_union_right _ hmem,
      (Pattern.mem_support_iff _ _).mpr ⟨v₀ i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩⟩
  refine ⟨E₁, Γ₁, hs, hsim, fun P hP => ?_, fun C hC l hl => ?_⟩
  · rcases Finset.mem_union.mp hP with hP | hP
    · obtain ⟨C, hC, hCP⟩ := hR.1 P hP
      exact ⟨C, hinv.1 hC, hCP⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
      have hv' : v z ≠ g (v a) (v b) := (Finset.mem_filter.mp hv).2
      rw [trC_slice]
      exact hcov (v z) (v a) (v b) (fun e => by rw [ιv_inj e]) hv'
  · rcases hinv.2 C hC with hC | hV
    · obtain ⟨i, hi, e⟩ := hR.2 C hC l hl
      exact ⟨i, used_mono Finset.subset_union_left hi, e⟩
    · have hl' := hV l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl' with e | e | e | e | e
      · exact ⟨z, hused z (by simp), Or.inl e⟩
      · exact ⟨z, hused z (by simp), Or.inr (Or.inl e)⟩
      · exact ⟨z, hused z (by simp), Or.inr (Or.inr e)⟩
      · exact ⟨a, hused a (by simp), Or.inl e⟩
      · exact ⟨b, hused b (by simp), Or.inl e⟩

theorem faceERSize_cons (s : Redundancy.FaceERStep N) (L : List (Redundancy.FaceERStep N)) :
    Redundancy.faceERSize (s :: L) = s.lines + Redundancy.faceERSize L := by
  simp [Redundancy.faceERSize]

theorem translate_aux : ∀ (E : List (Redundancy.FaceERStep N)) (G : Finset (Pattern N))
    (Γ : CNF (3 * N)), ERChecked G E → Pattern.empty N ∈ erFamily G E → Rel G Γ →
      ∃ E' : List (ERStep (3 * N)), ERRefutes Γ E' ∧ erSize E' ≤ 4 * Redundancy.faceERSize E
  | [], G, Γ, _, he, hR => by
    obtain ⟨C, hC, hsub⟩ := hR.1 _ he
    have hC0 : C = ∅ := by
      rw [clauseOf_empty] at hsub
      simpa [trC] using hsub
    subst hC0
    exact ⟨[], hC, by simp [erSize]⟩
  | .sieve A :: E, G, Γ, hc, he, hR => by
    obtain ⟨hok, hc'⟩ := hc
    obtain ⟨E₁, Γ', hs, hsim, hR'⟩ := sieve_sim hR hok
    obtain ⟨E'', h'', hs''⟩ := translate_aux E (insert A G) Γ' hc' he hR'
    refine ⟨E₁ ++ E'', hsim _ h'', ?_⟩
    rw [erSize_append, faceERSize_cons]
    simp only [Redundancy.FaceERStep.lines]
    omega
  | .extend z a b g :: E, G, Γ, hc, he, hR => by
    obtain ⟨⟨ha, hb, hz⟩, hc'⟩ := hc
    obtain ⟨E₁, Γ', hs, hsim, hR'⟩ := extend_sim (g := g) hR ha hb hz
    obtain ⟨E'', h'', hs''⟩ := translate_aux E (G ∪ defBlankets z a b g) Γ' hc' he hR'
    refine ⟨E₁ ++ E'', hsim _ h'', ?_⟩
    rw [erSize_append, faceERSize_cons]
    simp only [Redundancy.FaceERStep.lines]
    omega

theorem er_translate (G₀ : Finset (Pattern N)) (E : List (Redundancy.FaceERStep N))
    (h : Redundancy.FaceERRefutes G₀ E) :
    ∃ E' : List (ERStep (3 * N)),
      ERRefutes (G₀.image fun P => (clauseOf P).image fun l =>
        ((Fin.castLE (by omega) l.1 : Fin (3 * N)), l.2)) E' ∧
      erSize E' ≤ 4 * Redundancy.faceERSize E := by
  refine translate_aux E G₀ _ h.1 h.2 ⟨fun P hP => ⟨_, Finset.mem_image_of_mem _ hP, le_rfl⟩,
    fun C hC l hl => ?_⟩
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
  exact ⟨l'.1, ⟨P, hP, (Pattern.mem_support_iff _ _).mpr ⟨_, mem_clauseOf.mp hl'⟩⟩, Or.inl rfl⟩

end Translate

/-! ### The systems -/

section Board

open Redundancy.NearAutomorphism

theorem clauseOf_lift {n N : ℕ} (h : n ≤ N) (P : Pattern n) :
    clauseOf (Pattern.lift (cubeEmb h) P) =
      (clauseOf P).image fun l => (Fin.castLE h l.1, l.2) := by
  simp only [clauseOf, negate, Pattern.lift, Finset.image_image]
  rfl

/-- **The extended resolution side on one system.** If the blankets of a parity system cover the
cube (for instance, it has an odd dependency), the CNF of its 3-XOR system, read over more
variables, has a textbook extended resolution refutation of size at most
`erBound n = 2448 (n + 2)(n + 1)`: the `612 (n + 2)(n + 1)` of `parityBoard_er_quadraticQ`,
times 4. -/
theorem board_er {n m : ℕ} {T : ParityBoard n (Fin m)} (hT : FullCoverBlockers T.blockers) :
    ∃ (N : ℕ) (h : n ≤ N) (E : List (ERStep N)),
      ERRefutes (embed h (xorOf T).cnf) E ∧ erSize E ≤ erBound n := by
  obtain ⟨N, hN, E, hE, hs⟩ := parityBoard_er_quadraticQ T hT
  obtain ⟨E', hE', hs'⟩ := er_translate _ E hE
  refine ⟨3 * N, by omega, E', ?_, ?_⟩
  · have e : embed (by omega : n ≤ 3 * N) (xorOf T).cnf =
        ((board T).image (Pattern.lift (cubeEmb hN))).image fun P =>
          (clauseOf P).image fun l => ((Fin.castLE (by omega) l.1 : Fin (3 * N)), l.2) := by
      rw [cnf_eq, embed, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun P _ => ?_
      simp only [Function.comp_apply, clauseOf_lift, Finset.image_image]
      rfl
    rw [e]
    exact hE'
  · unfold erBound
    omega

end Board

end Redundancy.Clausal
