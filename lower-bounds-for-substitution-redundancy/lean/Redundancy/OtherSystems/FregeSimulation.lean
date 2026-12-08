import Definitions.Frege
import Definitions.OtherSystems

/-!
# Shoenfield's Frege system: soundness, and a simulation of the sequent calculus

* `Frege.rule_sound`, `Frege.refutes_unsat`: every rule of `FregeRule` preserves truth, and a
  Frege refutation of `F` exists only if `F` is unsatisfiable.
* `Frege.implicationally_complete`: if formulas `A₁, …, A_k` tautologically imply `B`, then `B`
  has a derivation from them (last section).
* `Frege.simulate`: an LK proof `L` from the clauses of `F` (no clause empty) is turned into a
  Frege derivation that contains, for every sequent `⊢ Γ` of `L`, the disjunction of the
  translations of the members of `Γ`, with a bound on its number of lines and on the size of
  each line.

**Translation.** There is no constant in the language, so a variable `x₀` is fixed, with
`⊤ := ¬x₀ ∨ x₀` and `⊥ := ¬⊤`. A list `[A₁, …, A_k]` is read as `A₁ ∨ (A₂ ∨ … (A_k ∨ ⊥))`
(`bigor`). An LK formula is translated with a polarity (`tr`): positively, `⋁ As` is the `bigor`
of the positive translations and `⋀ As` is the negation of the `bigor` of the negative
translations; negatively the other way round. The positive translation of the De Morgan negation
of `A` is the negative translation of `A`, and one of the two translations of `A` is the
negation of the other (`pol`); this is what the cut rule needs.

**Derived rules.** Derivations are built as trees (`TD`), with a count of lines and a bound `w`
on the size of every line, and then written out as a sequence (`TD.realize`). The main derived
rule is `reshape`: from `bigor As` infer `bigor Bs` when every member of `As` is a member of
`Bs`, in `O(|As|·|Bs|)` lines. Each LK rule is one or two applications of `reshape` followed by
a constant number of steps.
-/

namespace Redundancy

namespace Frege

variable {n : ℕ}

local infixr:30 " ⋁ " => FregeFm.or
local prefix:max "∼" => FregeFm.neg

/-! ### Soundness -/

/-- Every rule preserves truth under every assignment. -/
theorem rule_sound {v : Fin n → Bool} {ps : List (FregeFm n)} {A : FregeFm n}
    (h : FregeRule ps A) (hp : ∀ P ∈ ps, P.Holds v) : A.Holds v := by
  cases h with
  | ax A =>
    show ¬ A.Holds v ∨ A.Holds v
    exact (Classical.em _).symm
  | expansion A B =>
    show B.Holds v ∨ A.Holds v
    exact Or.inr (hp A (List.mem_singleton.mpr rfl))
  | contraction A =>
    have h1 : A.Holds v ∨ A.Holds v := hp _ (List.mem_singleton.mpr rfl)
    exact h1.elim id id
  | assoc A B C =>
    have h1 : A.Holds v ∨ (B.Holds v ∨ C.Holds v) := hp _ (List.mem_singleton.mpr rfl)
    show (A.Holds v ∨ B.Holds v) ∨ C.Holds v
    rcases h1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  | cut A B C =>
    have h1 : A.Holds v ∨ B.Holds v := hp _ List.mem_cons_self
    have h2 : ¬ A.Holds v ∨ C.Holds v :=
      hp _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    show B.Holds v ∨ C.Holds v
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd h1 h2
      · exact Or.inr h2
    · exact Or.inl h1

theorem litFm_holds (v : Fin n → Bool) (l : Lit n) : (litFm l).Holds v ↔ v l.1 = l.2 := by
  obtain ⟨x, b⟩ := l
  cases b
  · show ¬ (v x = true) ↔ v x = false
    simp
  · exact Iff.rfl

theorem clauseFm_holds (v : Fin n → Bool) : ∀ (ls : List (Lit n)) (l : Lit n),
    (clauseFm l ls).Holds v ↔ ∃ l' ∈ l :: ls, v l'.1 = l'.2
  | [], l => by
    show (litFm l).Holds v ↔ _
    rw [litFm_holds]
    simp
  | l' :: ls, l => by
    show (litFm l).Holds v ∨ (clauseFm l' ls).Holds v ↔ _
    rw [litFm_holds, clauseFm_holds v ls l']
    constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact ⟨l, List.mem_cons_self, h⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, h⟩
    · rintro ⟨a, ha, h⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, h⟩

/-- Every line of a derivation holds under every assignment satisfying the hypotheses. -/
theorem derivation_holds {G : FregeFm n → Prop} {v : Fin n → Bool}
    (hG : ∀ A, G A → A.Holds v) :
    ∀ {π : List (FregeFm n)}, FregeDerivation G π → ∀ A ∈ π, A.Holds v := by
  intro π hπ
  induction hπ with
  | nil => intro A h; simp at h
  | hyp A _ hA ih =>
    intro A' hA'
    rcases List.mem_cons.mp hA' with rfl | hA'
    · exact hG _ hA
    · exact ih A' hA'
  | infer ps A _ hr hps ih =>
    intro A' hA'
    rcases List.mem_cons.mp hA' with rfl | hA'
    · exact rule_sound hr fun P hP => ih P (hps P hP)
    · exact ih A' hA'

/-- Every line of a derivation from `F` holds under every assignment satisfying `F`. -/
theorem proof_holds {F : CNF n} {v : Fin n → Bool} (hv : ∀ C ∈ F, Satisfies v C)
    {π : List (FregeFm n)} (hπ : FregeProof F π) : ∀ A ∈ π, A.Holds v := by
  refine derivation_holds (fun A hA => ?_) hπ
  obtain ⟨C, hC, l, ls, hmem, rfl⟩ := hA
  obtain ⟨a, ha, hva⟩ := hv C hC
  exact (clauseFm_holds v ls l).mpr ⟨a, (hmem a).mpr ha, hva⟩

/-- **Soundness.** A formula with a Frege refutation is unsatisfiable. -/
theorem refutes_unsat {F : CNF n} {π : List (FregeFm n)} (h : FregeRefutes F π) : Unsat F := by
  intro v
  by_contra hcon
  have hv : ∀ C ∈ F, Satisfies v C := by
    intro C hC
    by_contra hs
    exact hcon ⟨C, hC, hs⟩
  obtain ⟨hπ, A, hA, hnA⟩ := h
  have h1 : A.Holds v := proof_holds hv hπ A hA
  have h2 : ¬ A.Holds v := proof_holds hv hπ _ hnA
  exact h2 h1

/-! ### Derivation trees -/

/-- A derivation tree of `A` from the formulas satisfying `H`, with `k` inferences, every
inferred formula of size at most `w`. -/
inductive TD (H : FregeFm n → Prop) (w : ℕ) : FregeFm n → ℕ → Prop where
  | hyp {A : FregeFm n} : H A → TD H w A 0
  | ax (A : FregeFm n) : (∼A ⋁ A).size ≤ w → TD H w (∼A ⋁ A) 1
  | exp {A : FregeFm n} {k : ℕ} (B : FregeFm n) : TD H w A k → (B ⋁ A).size ≤ w →
      TD H w (B ⋁ A) (k + 1)
  | contr {A : FregeFm n} {k : ℕ} : TD H w (A ⋁ A) k → A.size ≤ w → TD H w A (k + 1)
  | assoc {A B C : FregeFm n} {k : ℕ} : TD H w (A ⋁ (B ⋁ C)) k → ((A ⋁ B) ⋁ C).size ≤ w →
      TD H w ((A ⋁ B) ⋁ C) (k + 1)
  | cut {A B C : FregeFm n} {k₁ k₂ : ℕ} : TD H w (A ⋁ B) k₁ → TD H w (∼A ⋁ C) k₂ →
      (B ⋁ C).size ≤ w → TD H w (B ⋁ C) (k₁ + k₂ + 1)

/-- A derivation tree is written out as a sequence, appended to a derivation that contains its
hypotheses. -/
theorem TD.realize {G : FregeFm n → Prop} {H : FregeFm n → Prop} {w : ℕ} {A : FregeFm n}
    {k : ℕ} (h : TD H w A k) : ∀ {π : List (FregeFm n)}, FregeDerivation G π →
    (∀ B, H B → B ∈ π) → ∃ ρ, FregeDerivation G (ρ ++ π) ∧ A ∈ ρ ++ π ∧ ρ.length ≤ k ∧
      ∀ B ∈ ρ, B.size ≤ w := by
  induction h with
  | hyp hA =>
    intro π hπ hH
    exact ⟨[], hπ, hH _ hA, le_rfl, fun B hB => by simp at hB⟩
  | ax A hw =>
    intro π hπ hH
    refine ⟨[∼A ⋁ A], FregeDerivation.infer [] _ hπ (.ax A) (fun P hP => by simp at hP),
      List.mem_cons_self, le_rfl, fun B hB => ?_⟩
    rw [List.mem_singleton.mp hB]; exact hw
  | @exp A k B _ hw ih =>
    intro π hπ hH
    obtain ⟨ρ, hρ, hA, hlen, hsz⟩ := ih hπ hH
    refine ⟨(B ⋁ A) :: ρ, FregeDerivation.infer [A] _ hρ (.expansion A B) (fun P hP => ?_),
      List.mem_cons_self, by simp only [List.length_cons]; omega, fun X hX => ?_⟩
    · rw [List.mem_singleton.mp hP]; exact hA
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact hw
      · exact hsz _ hX
  | @contr A k _ hw ih =>
    intro π hπ hH
    obtain ⟨ρ, hρ, hA, hlen, hsz⟩ := ih hπ hH
    refine ⟨A :: ρ, FregeDerivation.infer [A ⋁ A] _ hρ (.contraction A) (fun P hP => ?_),
      List.mem_cons_self, by simp only [List.length_cons]; omega, fun X hX => ?_⟩
    · rw [List.mem_singleton.mp hP]; exact hA
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact hw
      · exact hsz _ hX
  | @assoc A B C k _ hw ih =>
    intro π hπ hH
    obtain ⟨ρ, hρ, hA, hlen, hsz⟩ := ih hπ hH
    refine ⟨((A ⋁ B) ⋁ C) :: ρ, FregeDerivation.infer [A ⋁ (B ⋁ C)] _ hρ (.assoc A B C)
      (fun P hP => ?_), List.mem_cons_self, by simp only [List.length_cons]; omega,
      fun X hX => ?_⟩
    · rw [List.mem_singleton.mp hP]; exact hA
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact hw
      · exact hsz _ hX
  | @cut A B C k₁ k₂ _ _ hw ih₁ ih₂ =>
    intro π hπ hH
    obtain ⟨ρ₁, hρ₁, hA₁, hlen₁, hsz₁⟩ := ih₁ hπ hH
    obtain ⟨ρ₂, hρ₂, hA₂, hlen₂, hsz₂⟩ :=
      ih₂ hρ₁ (fun X hX => List.mem_append_right _ (hH X hX))
    have hassoc : (ρ₂ ++ ρ₁) ++ π = ρ₂ ++ (ρ₁ ++ π) := List.append_assoc _ _ _
    refine ⟨(B ⋁ C) :: (ρ₂ ++ ρ₁), ?_, List.mem_cons_self, ?_, fun X hX => ?_⟩
    · rw [List.cons_append, hassoc]
      refine FregeDerivation.infer [A ⋁ B, ∼A ⋁ C] _ hρ₂ (.cut A B C) (fun P hP => ?_)
      rcases List.mem_cons.mp hP with rfl | hP
      · exact List.mem_append_right _ hA₁
      · rw [List.mem_singleton.mp hP]; exact hA₂
    · simp only [List.length_cons, List.length_append]; omega
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact hw
      · rcases List.mem_append.mp hX with hX | hX
        · exact hsz₂ _ hX
        · exact hsz₁ _ hX

/-- A derivation tree with at most `k` inferences. -/
def D (H : FregeFm n → Prop) (w : ℕ) (A : FregeFm n) (k : ℕ) : Prop :=
  ∃ k', k' ≤ k ∧ TD H w A k'

variable {H : FregeFm n → Prop} {w : ℕ} {A B C X T : FregeFm n} {k k₁ k₂ : ℕ}

theorem D.mono {k' : ℕ} (h : D H w A k) (hk : k ≤ k') : D H w A k' := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj.trans hk, h⟩

theorem D.hyp (h : H A) : D H w A 0 := ⟨0, le_rfl, .hyp h⟩

theorem D.ax (A : FregeFm n) (hw : (∼A ⋁ A).size ≤ w) : D H w (∼A ⋁ A) 1 :=
  ⟨1, le_rfl, .ax A hw⟩

theorem D.exp (B : FregeFm n) (h : D H w A k) (hw : (B ⋁ A).size ≤ w) :
    D H w (B ⋁ A) (k + 1) := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j + 1, by omega, .exp B h hw⟩

theorem D.contr (h : D H w (A ⋁ A) k) (hw : A.size ≤ w) : D H w A (k + 1) := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j + 1, by omega, .contr h hw⟩

theorem D.assoc (h : D H w (A ⋁ (B ⋁ C)) k) (hw : ((A ⋁ B) ⋁ C).size ≤ w) :
    D H w ((A ⋁ B) ⋁ C) (k + 1) := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j + 1, by omega, .assoc h hw⟩

theorem D.cut (h₁ : D H w (A ⋁ B) k₁) (h₂ : D H w (∼A ⋁ C) k₂) (hw : (B ⋁ C).size ≤ w) :
    D H w (B ⋁ C) (k₁ + k₂ + 1) := by
  obtain ⟨j₁, hj₁, h₁⟩ := h₁
  obtain ⟨j₂, hj₂, h₂⟩ := h₂
  exact ⟨j₁ + j₂ + 1, by omega, .cut h₁ h₂ hw⟩

/-! ### Derived rules -/

/-- Commutativity: from `A ∨ B` infer `B ∨ A`. -/
theorem D.comm (h : D H w (A ⋁ B) k) (hw : 2 * (A ⋁ B).size ≤ w) : D H w (B ⋁ A) (k + 2) := by
  simp only [FregeFm.size] at hw
  exact h.cut (D.ax A (by simp only [FregeFm.size]; omega)) (by simp only [FregeFm.size]; omega)

/-- From `(A ∨ B) ∨ C` infer `A ∨ (B ∨ C)`. -/
theorem D.rassoc (h : D H w ((A ⋁ B) ⋁ C) k) (hw : 2 * ((A ⋁ B) ⋁ C).size ≤ w) :
    D H w (A ⋁ (B ⋁ C)) (k + 8) := by
  simp only [FregeFm.size] at hw
  have h1 : D H w (C ⋁ (A ⋁ B)) (k + 2) := h.comm (by simp only [FregeFm.size]; omega)
  have h2 : D H w ((C ⋁ A) ⋁ B) (k + 3) := h1.assoc (by simp only [FregeFm.size]; omega)
  have h3 : D H w (B ⋁ (C ⋁ A)) (k + 5) := h2.comm (by simp only [FregeFm.size]; omega)
  have h4 : D H w ((B ⋁ C) ⋁ A) (k + 6) := h3.assoc (by simp only [FregeFm.size]; omega)
  exact h4.comm (by simp only [FregeFm.size]; omega)

/-- Modus ponens: from `A` and `¬A ∨ B` infer `B`. -/
theorem D.mp (h₁ : D H w A k₁) (h₂ : D H w (∼A ⋁ B) k₂) (hw : 2 * (∼A ⋁ B).size ≤ w) :
    D H w B (k₁ + k₂ + 5) := by
  simp only [FregeFm.size] at hw
  have e : D H w (B ⋁ A) (k₁ + 1) := h₁.exp B (by simp only [FregeFm.size]; omega)
  have c : D H w (A ⋁ B) (k₁ + 3) := e.comm (by simp only [FregeFm.size]; omega)
  have ct : D H w (B ⋁ B) (k₁ + 3 + k₂ + 1) := c.cut h₂ (by simp only [FregeFm.size]; omega)
  exact (ct.contr (by omega)).mono (by omega)

/-- Cut with contraction: from `A ∨ B` and `¬A ∨ B` infer `B`. -/
theorem D.cutc (h₁ : D H w (A ⋁ B) k₁) (h₂ : D H w (∼A ⋁ B) k₂) (hw : 2 * B.size + 1 ≤ w) :
    D H w B (k₁ + k₂ + 2) :=
  (h₁.cut h₂ (by simp only [FregeFm.size]; omega)).contr (by omega)

/-- From `A ∨ X` infer `A ∨ (B ∨ X)`. -/
theorem D.wkmid (B : FregeFm n) (h : D H w (A ⋁ X) k) (hw : 2 * ((B ⋁ X) ⋁ A).size ≤ w) :
    D H w (A ⋁ (B ⋁ X)) (k + 6) := by
  simp only [FregeFm.size] at hw
  have h1 : D H w (X ⋁ A) (k + 2) := h.comm (by simp only [FregeFm.size]; omega)
  have h2 : D H w (B ⋁ (X ⋁ A)) (k + 3) := h1.exp B (by simp only [FregeFm.size]; omega)
  have h3 : D H w ((B ⋁ X) ⋁ A) (k + 4) := h2.assoc (by simp only [FregeFm.size]; omega)
  exact h3.comm (by simp only [FregeFm.size]; omega)

/-- From `(A ∨ X) ∨ T` and `¬A ∨ T` infer `X ∨ T`. -/
theorem D.peel (h₁ : D H w ((A ⋁ X) ⋁ T) k₁) (h₂ : D H w (∼A ⋁ T) k₂)
    (hw : 2 * ((A ⋁ X) ⋁ T).size + 4 ≤ w) : D H w (X ⋁ T) (k₁ + k₂ + 16) := by
  simp only [FregeFm.size] at hw
  have a : D H w (A ⋁ (X ⋁ T)) (k₁ + 8) := h₁.rassoc (by simp only [FregeFm.size]; omega)
  have b : D H w (∼A ⋁ (X ⋁ T)) (k₂ + 6) := h₂.wkmid X (by simp only [FregeFm.size]; omega)
  exact (a.cutc b (by simp only [FregeFm.size]; omega)).mono (by omega)

/-! ### Disjunctions of lists -/

/-- `⊤ := ¬x₀ ∨ x₀`. -/
def top (x0 : Fin n) : FregeFm n := ∼(FregeFm.var x0) ⋁ FregeFm.var x0

/-- `⊥ := ¬⊤`. -/
def bot (x0 : Fin n) : FregeFm n := ∼(top x0)

/-- `A₁ ∨ (A₂ ∨ … (A_k ∨ ⊥))`. -/
def bigor (x0 : Fin n) : List (FregeFm n) → FregeFm n
  | [] => bot x0
  | A :: As => A ⋁ bigor x0 As

theorem size_bot (x0 : Fin n) : (bot x0).size = 5 := rfl

theorem size_bigor (x0 : Fin n) : ∀ As : List (FregeFm n),
    (bigor x0 As).size = (As.map FregeFm.size).sum + As.length + 5
  | [] => rfl
  | A :: As => by
    simp only [bigor, FregeFm.size, size_bigor x0 As, List.map_cons, List.sum_cons,
      List.length_cons]
    omega

theorem size_lt_bigor_of_mem (x0 : Fin n) : ∀ {As : List (FregeFm n)}, A ∈ As →
    A.size + 6 ≤ (bigor x0 As).size
  | [], h => by simp at h
  | B :: As, h => by
    have hs := size_bigor x0 As
    simp only [bigor, FregeFm.size]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := size_lt_bigor_of_mem x0 h
      omega

/-- If `A` is a member of `Bs` then `¬A ∨ bigor Bs` is derivable. -/
theorem inj (x0 : Fin n) : ∀ {Bs : List (FregeFm n)}, A ∈ Bs →
    2 * (bigor x0 Bs).size + 2 * A.size + 4 ≤ w → D H w (∼A ⋁ bigor x0 Bs) (12 + 6 * Bs.length)
  | [], h, _ => by simp at h
  | B :: Bs, h, hw => by
    simp only [bigor, FregeFm.size] at hw
    rcases List.mem_cons.mp h with rfl | h
    · have a : D H w (∼A ⋁ A) 1 := D.ax A (by simp only [FregeFm.size]; omega)
      have b : D H w (bigor x0 Bs ⋁ (∼A ⋁ A)) 2 :=
        a.exp _ (by simp only [FregeFm.size]; omega)
      have c : D H w ((∼A ⋁ A) ⋁ bigor x0 Bs) 4 := b.comm (by simp only [FregeFm.size]; omega)
      have d : D H w (∼A ⋁ (A ⋁ bigor x0 Bs)) 12 :=
        c.rassoc (by simp only [FregeFm.size]; omega)
      exact d.mono (by omega)
    · have ih : D H w (∼A ⋁ bigor x0 Bs) (12 + 6 * Bs.length) := inj x0 h (by omega)
      have a : D H w (∼A ⋁ (B ⋁ bigor x0 Bs)) (12 + 6 * Bs.length + 6) :=
        ih.wkmid B (by simp only [FregeFm.size]; omega)
      exact a.mono (by simp only [List.length_cons]; omega)

/-- From `bigor As ∨ bigor Bs` infer `bigor Bs`, when every member of `As` is a member of
`Bs`. -/
theorem absorb (x0 : Fin n) {Bs : List (FregeFm n)} : ∀ {As : List (FregeFm n)} {k : ℕ},
    D H w (bigor x0 As ⋁ bigor x0 Bs) k → (∀ A ∈ As, A ∈ Bs) →
    2 * ((bigor x0 As).size + (bigor x0 Bs).size) + 12 ≤ w →
    D H w (bigor x0 Bs) (k + 6 + As.length * (28 + 6 * Bs.length))
  | [], k, h, _, hw => by
    have hb : (bigor x0 ([] : List (FregeFm n))).size = 5 := rfl
    have t : D H w (top x0) 1 := D.ax (FregeFm.var x0) (by simp only [FregeFm.size]; omega)
    have r : D H w (bigor x0 Bs) (1 + k + 5) :=
      t.mp h (by simp only [FregeFm.size, top]; omega)
    exact r.mono (by simp only [List.length_nil]; omega)
  | A :: As, k, h, hsub, hw => by
    have hA : A.size + 6 ≤ (bigor x0 Bs).size :=
      size_lt_bigor_of_mem x0 (hsub A List.mem_cons_self)
    simp only [bigor, FregeFm.size] at hw
    have i : D H w (∼A ⋁ bigor x0 Bs) (12 + 6 * Bs.length) :=
      inj x0 (hsub A List.mem_cons_self) (by omega)
    have p : D H w (bigor x0 As ⋁ bigor x0 Bs) (k + (12 + 6 * Bs.length) + 16) :=
      D.peel h i (by simp only [FregeFm.size]; omega)
    have r := absorb x0 p (fun A' hA' => hsub A' (List.mem_cons_of_mem _ hA')) (by omega)
    have e : (As.length + 1) * (28 + 6 * Bs.length) =
        As.length * (28 + 6 * Bs.length) + (28 + 6 * Bs.length) := by ring
    exact r.mono (by simp only [List.length_cons]; omega)

/-- **Reshaping a disjunction.** From `bigor As` infer `bigor Bs`, when every member of `As` is
a member of `Bs`. -/
theorem reshape (x0 : Fin n) {As Bs : List (FregeFm n)} (h : D H w (bigor x0 As) k)
    (hsub : ∀ A ∈ As, A ∈ Bs) (hw : 2 * ((bigor x0 As).size + (bigor x0 Bs).size) + 12 ≤ w) :
    D H w (bigor x0 Bs) (k + 9 + As.length * (28 + 6 * Bs.length)) := by
  have a : D H w (bigor x0 Bs ⋁ bigor x0 As) (k + 1) :=
    h.exp _ (by simp only [FregeFm.size]; omega)
  have b : D H w (bigor x0 As ⋁ bigor x0 Bs) (k + 3) :=
    a.comm (by simp only [FregeFm.size]; omega)
  exact (absorb x0 b hsub hw).mono (by omega)

theorem size_litFm_le (l : Lit n) : (litFm l).size ≤ 2 := by
  obtain ⟨x, b⟩ := l
  cases b
  · exact le_rfl
  · show 1 ≤ 2
    omega

theorem size_clauseFm_le : ∀ (ls : List (Lit n)) (l : Lit n),
    (clauseFm l ls).size ≤ 3 * (ls.length + 1)
  | [], l => by
    have := size_litFm_le l
    show (litFm l).size ≤ _
    simp only [List.length_nil]; omega
  | l' :: ls, l => by
    have h1 := size_litFm_le l
    have h2 := size_clauseFm_le ls l'
    show (litFm l).size + (clauseFm l' ls).size + 1 ≤ _
    simp only [List.length_cons]; omega

/-- From `clause ∨ bigor Bs` infer `bigor Bs`, when every literal of the clause is a member of
`Bs`. -/
theorem absorbClause (x0 : Fin n) {Bs : List (FregeFm n)} : ∀ (ls : List (Lit n)) (l : Lit n)
    {k : ℕ}, D H w (clauseFm l ls ⋁ bigor x0 Bs) k → (∀ l' ∈ l :: ls, litFm l' ∈ Bs) →
    2 * ((clauseFm l ls).size + (bigor x0 Bs).size) + 12 ≤ w →
    D H w (bigor x0 Bs) (k + (ls.length + 1) * (28 + 6 * Bs.length))
  | [], l, k, h, hsub, hw => by
    have hw' : 2 * ((litFm l).size + (bigor x0 Bs).size) + 12 ≤ w := hw
    have i : D H w (∼(litFm l) ⋁ bigor x0 Bs) (12 + 6 * Bs.length) :=
      inj x0 (hsub l List.mem_cons_self) (by omega)
    have h' : D H w (litFm l ⋁ bigor x0 Bs) k := h
    have r : D H w (bigor x0 Bs) (k + (12 + 6 * Bs.length) + 2) := h'.cutc i (by omega)
    exact r.mono (by simp only [List.length_nil]; omega)
  | l' :: ls, l, k, h, hsub, hw => by
    have hw' : 2 * ((litFm l).size + (clauseFm l' ls).size + 1 + (bigor x0 Bs).size) + 12 ≤ w :=
      hw
    have i : D H w (∼(litFm l) ⋁ bigor x0 Bs) (12 + 6 * Bs.length) :=
      inj x0 (hsub l List.mem_cons_self) (by omega)
    have h' : D H w ((litFm l ⋁ clauseFm l' ls) ⋁ bigor x0 Bs) k := h
    have p : D H w (clauseFm l' ls ⋁ bigor x0 Bs) (k + (12 + 6 * Bs.length) + 16) :=
      D.peel h' i (by simp only [FregeFm.size]; omega)
    have r := absorbClause x0 ls l' p (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
      (by omega)
    have e : (ls.length + 1 + 1) * (28 + 6 * Bs.length) =
        (ls.length + 1) * (28 + 6 * Bs.length) + (28 + 6 * Bs.length) := by ring
    exact r.mono (by simp only [List.length_cons]; omega)

/-- From a clause infer `bigor Bs`, when every literal of the clause is a member of `Bs`. -/
theorem reshapeClause (x0 : Fin n) {Bs : List (FregeFm n)} (ls : List (Lit n)) (l : Lit n)
    (h : D H w (clauseFm l ls) k) (hsub : ∀ l' ∈ l :: ls, litFm l' ∈ Bs)
    (hw : 2 * ((clauseFm l ls).size + (bigor x0 Bs).size) + 12 ≤ w) :
    D H w (bigor x0 Bs) (k + 3 + (ls.length + 1) * (28 + 6 * Bs.length)) := by
  have a : D H w (bigor x0 Bs ⋁ clauseFm l ls) (k + 1) :=
    h.exp _ (by simp only [FregeFm.size]; omega)
  have b : D H w (clauseFm l ls ⋁ bigor x0 Bs) (k + 3) :=
    a.comm (by simp only [FregeFm.size]; omega)
  exact absorbClause x0 ls l b hsub hw

/-! ### The translation of LK formulas -/

/-- The translation of an LK formula with a polarity: `tr x0 true A` is equivalent to `A` and
`tr x0 false A` to its negation. -/
def tr (x0 : Fin n) : Bool → LKFm n → FregeFm n
  | true, .lit l => litFm l
  | false, .lit l => litFm l.neg
  | true, .or As => bigor x0 (As.map (tr x0 true))
  | true, .and As => ∼(bigor x0 (As.map (tr x0 false)))
  | false, .or As => ∼(bigor x0 (As.map (tr x0 true)))
  | false, .and As => bigor x0 (As.map (tr x0 false))

/-- The translation of a sequent: the disjunction of the translations of its members. -/
def seq (x0 : Fin n) (Γ : Sequent n) : FregeFm n := bigor x0 (Γ.map (tr x0 true))

theorem litFm_neg_neg (l : Lit n) : litFm l.neg.neg = litFm l := by
  obtain ⟨x, b⟩ := l
  cases b <;> rfl

/-- The translation of the De Morgan negation is the translation with the other polarity. -/
theorem tr_neg (x0 : Fin n) : ∀ A : LKFm n,
    tr x0 true A.neg = tr x0 false A ∧ tr x0 false A.neg = tr x0 true A
  | .lit l => by
    simp only [LKFm.neg, tr, litFm_neg_neg, and_self]
  | .and As => by
    have ih : ∀ A ∈ As, tr x0 true A.neg = tr x0 false A ∧ tr x0 false A.neg = tr x0 true A :=
      fun A _ => tr_neg x0 A
    simp only [LKFm.neg, tr, List.map_map]
    constructor
    · congr 1
      exact List.map_congr_left fun A hA => (ih A hA).1
    · congr 2
      exact List.map_congr_left fun A hA => (ih A hA).1
  | .or As => by
    have ih : ∀ A ∈ As, tr x0 true A.neg = tr x0 false A ∧ tr x0 false A.neg = tr x0 true A :=
      fun A _ => tr_neg x0 A
    simp only [LKFm.neg, tr, List.map_map]
    constructor
    · congr 2
      exact List.map_congr_left fun A hA => (ih A hA).2
    · congr 1
      exact List.map_congr_left fun A hA => (ih A hA).2

/-- One of the two translations of a formula is the negation of the other. -/
theorem pol (x0 : Fin n) (A : LKFm n) :
    tr x0 false A = ∼(tr x0 true A) ∨ tr x0 true A = ∼(tr x0 false A) := by
  cases A with
  | lit l =>
    obtain ⟨x, b⟩ := l
    cases b
    · right; simp only [tr]; rfl
    · left; simp only [tr]; rfl
  | and As => right; simp only [tr]
  | or As => left; simp only [tr]

theorem sum_size_tr_le {f : LKFm n → FregeFm n} : ∀ As : List (LKFm n),
    (∀ A ∈ As, (f A).size + 2 ≤ 8 * A.size) →
    ((As.map f).map FregeFm.size).sum + 2 * As.length ≤ 8 * (As.map LKFm.size).sum
  | [], _ => by simp
  | A :: As, h => by
    have h1 := h A List.mem_cons_self
    have h2 := sum_size_tr_le As fun A' hA' => h A' (List.mem_cons_of_mem _ hA')
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The translation has at most `8` times the size. -/
theorem size_tr (x0 : Fin n) : ∀ (b : Bool) (A : LKFm n), (tr x0 b A).size + 2 ≤ 8 * A.size
  | true, .lit l => by
    have := size_litFm_le l
    simp only [tr, LKFm.size]; omega
  | false, .lit l => by
    have := size_litFm_le l.neg
    simp only [tr, LKFm.size]; omega
  | true, .or As => by
    have h := sum_size_tr_le (f := tr x0 true) As fun A _ => size_tr x0 true A
    simp only [tr, LKFm.size, size_bigor, List.length_map]; omega
  | true, .and As => by
    have h := sum_size_tr_le (f := tr x0 false) As fun A _ => size_tr x0 false A
    simp only [tr, LKFm.size, FregeFm.size, size_bigor, List.length_map]; omega
  | false, .or As => by
    have h := sum_size_tr_le (f := tr x0 true) As fun A _ => size_tr x0 true A
    simp only [tr, LKFm.size, FregeFm.size, size_bigor, List.length_map]; omega
  | false, .and As => by
    have h := sum_size_tr_le (f := tr x0 false) As fun A _ => size_tr x0 false A
    simp only [tr, LKFm.size, size_bigor, List.length_map]; omega

/-- The translation of a sequent has at most `8` times its number of symbols. -/
theorem size_seq_le (x0 : Fin n) (Γ : Sequent n) :
    (seq x0 Γ).size ≤ 8 * ((Γ.map LKFm.size).sum + 1) := by
  have h := sum_size_tr_le (f := tr x0 true) Γ fun A _ => size_tr x0 true A
  simp only [seq, size_bigor, List.length_map]; omega

theorem length_le_size_seq (x0 : Fin n) (Γ : Sequent n) : Γ.length + 5 ≤ (seq x0 Γ).size := by
  simp only [seq, size_bigor, List.length_map]; omega

theorem size_tr_lt_seq (x0 : Fin n) {Γ : Sequent n} {A : LKFm n} (h : A ∈ Γ) :
    (tr x0 true A).size + 6 ≤ (seq x0 Γ).size :=
  size_lt_bigor_of_mem x0 (List.mem_map_of_mem h)

/-! ### The rules of LK -/

/-- The number of lines of `reshape` between lists of length at most `B + 1`. -/
def reshapeCost (B : ℕ) : ℕ := (B + 1) * (28 + 6 * (B + 1))

/-- The number of lines that simulate one LK inference, when every translated sequent has size
at most `B`. -/
def stepCost (B : ℕ) : ℕ := 2 * reshapeCost B + 12 * B + 70

theorem reshapeB (x0 : Fin n) {B : ℕ} {As Bs : List (FregeFm n)} (h : D H w (bigor x0 As) k)
    (hsub : ∀ A ∈ As, A ∈ Bs) (hw : 2 * ((bigor x0 As).size + (bigor x0 Bs).size) + 12 ≤ w)
    (ha : As.length ≤ B + 1) (hb : Bs.length ≤ B + 1) :
    D H w (bigor x0 Bs) (k + 9 + reshapeCost B) := by
  have hmul : As.length * (28 + 6 * Bs.length) ≤ (B + 1) * (28 + 6 * (B + 1)) :=
    Nat.mul_le_mul ha (by omega)
  exact (reshape x0 h hsub hw).mono (by unfold reshapeCost; omega)

section Rules

variable {F : CNF n} {L : List (Sequent n)} {Γ : Sequent n} {B : ℕ} (x0 : Fin n)

theorem sim_weak (hH : ∀ Δ ∈ L, H (seq x0 Δ)) (hL : ∀ Δ ∈ L, (seq x0 Δ).size ≤ B)
    (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w) (Δ : Sequent n) (hΔ : Δ ∈ L)
    (hsub : ∀ A ∈ Δ, A ∈ Γ) : D H w (seq x0 Γ) (stepCost B) := by
  have h0 : D H w (bigor x0 (Δ.map (tr x0 true))) 0 := D.hyp (hH Δ hΔ)
  have hΔs : (bigor x0 (Δ.map (tr x0 true))).size ≤ B := hL Δ hΔ
  have hΓs : (bigor x0 (Γ.map (tr x0 true))).size ≤ B := hΓ
  have l1 := length_le_size_seq x0 Δ
  have l2 := length_le_size_seq x0 Γ
  have hΔ' : (seq x0 Δ).size ≤ B := hL Δ hΔ
  have r : D H w (bigor x0 (Γ.map (tr x0 true))) (0 + 9 + reshapeCost B) :=
    reshapeB x0 h0 (fun X hX => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hX
      exact List.mem_map_of_mem (hsub A hA)) (by omega)
      (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
  exact r.mono (by unfold stepCost; omega)

/-- From the sequent `Δ` of `L` infer `P ∨ seq Γ`, when every member of `Δ` is `A` or a member
of `Γ` and `P` is the translation of `A`. -/
theorem sim_pre (hH : ∀ Δ ∈ L, H (seq x0 Δ)) (hL : ∀ Δ ∈ L, (seq x0 Δ).size ≤ B)
    (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w) (Δ : Sequent n) (hΔ : Δ ∈ L)
    (A : LKFm n) (hA : A ∈ Δ) (hsub : ∀ A' ∈ Δ, A' = A ∨ A' ∈ Γ) :
    D H w (tr x0 true A ⋁ seq x0 Γ) (9 + reshapeCost B) := by
  have h0 : D H w (bigor x0 (Δ.map (tr x0 true))) 0 := D.hyp (hH Δ hΔ)
  have hΔs : (bigor x0 (Δ.map (tr x0 true))).size ≤ B := hL Δ hΔ
  have hΓs : (bigor x0 (Γ.map (tr x0 true))).size ≤ B := hΓ
  have l1 := length_le_size_seq x0 Δ
  have l2 := length_le_size_seq x0 Γ
  have hΔ' : (seq x0 Δ).size ≤ B := hL Δ hΔ
  have hAs : (tr x0 true A).size + 6 ≤ (seq x0 Δ).size := size_tr_lt_seq x0 hA
  have r : D H w (bigor x0 (tr x0 true A :: Γ.map (tr x0 true))) (0 + 9 + reshapeCost B) :=
    reshapeB x0 h0 (fun X hX => by
      obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hX
      rcases hsub A' hA' with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h))
      (by simp only [bigor, FregeFm.size]; omega)
      (by simp only [List.length_map]; omega)
      (by simp only [List.length_cons, List.length_map]; omega)
  exact r.mono (by omega)

theorem sim_cut (hH : ∀ Δ ∈ L, H (seq x0 Δ)) (hL : ∀ Δ ∈ L, (seq x0 Δ).size ≤ B)
    (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w) (Δ₁ Δ₂ Θ₁ Θ₂ : Sequent n) (A : LKFm n)
    (h₁ : Δ₁ ∈ L) (h₂ : Δ₂ ∈ L) (s₁ : SameSet Δ₁ (A :: Θ₁)) (s₂ : SameSet Δ₂ (A.neg :: Θ₂))
    (sΓ : SameSet Γ (Θ₁ ++ Θ₂)) : D H w (seq x0 Γ) (stepCost B) := by
  have a : D H w (tr x0 true A ⋁ seq x0 Γ) (9 + reshapeCost B) :=
    sim_pre x0 hH hL hΓ hw Δ₁ h₁ A ((s₁ A).mpr List.mem_cons_self) fun A' hA' => by
      rcases List.mem_cons.mp ((s₁ A').mp hA') with h | h
      · exact Or.inl h
      · exact Or.inr ((sΓ A').mpr (List.mem_append_left _ h))
  have b : D H w (tr x0 true A.neg ⋁ seq x0 Γ) (9 + reshapeCost B) :=
    sim_pre x0 hH hL hΓ hw Δ₂ h₂ A.neg ((s₂ A.neg).mpr List.mem_cons_self) fun A' hA' => by
      rcases List.mem_cons.mp ((s₂ A').mp hA') with h | h
      · exact Or.inl h
      · exact Or.inr ((sΓ A').mpr (List.mem_append_right _ h))
  rw [(tr_neg x0 A).1] at b
  rcases pol x0 A with e | e
  · rw [e] at b
    exact (a.cutc b (by omega)).mono (by unfold stepCost; omega)
  · rw [e] at a
    exact (b.cutc a (by omega)).mono (by unfold stepCost; omega)

theorem sim_orI (hH : ∀ Δ ∈ L, H (seq x0 Δ)) (hL : ∀ Δ ∈ L, (seq x0 Δ).size ≤ B)
    (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w) (Δ Θ : Sequent n) (A : LKFm n)
    (As : List (LKFm n)) (hΔ : Δ ∈ L) (s : SameSet Δ (A :: Θ)) (hA : A ∈ As)
    (sΓ : SameSet Γ (.or As :: Θ)) : D H w (seq x0 Γ) (stepCost B) := by
  have a : D H w (tr x0 true A ⋁ seq x0 Γ) (9 + reshapeCost B) :=
    sim_pre x0 hH hL hΓ hw Δ hΔ A ((s A).mpr List.mem_cons_self) fun A' hA' => by
      rcases List.mem_cons.mp ((s A').mp hA') with h | h
      · exact Or.inl h
      · exact Or.inr ((sΓ A').mpr (List.mem_cons_of_mem _ h))
  have hO : LKFm.or As ∈ Γ := (sΓ _).mpr List.mem_cons_self
  have eO : tr x0 true (.or As) = bigor x0 (As.map (tr x0 true)) := by simp only [tr]
  have hOs : (tr x0 true (.or As)).size + 6 ≤ (seq x0 Γ).size := size_tr_lt_seq x0 hO
  have hPs : (tr x0 true A).size + 6 ≤ (bigor x0 (As.map (tr x0 true))).size :=
    size_lt_bigor_of_mem x0 (List.mem_map_of_mem hA)
  have hlen : (As.map (tr x0 true)).length + 5 ≤ (bigor x0 (As.map (tr x0 true))).size := by
    rw [size_bigor]; omega
  have l2 := length_le_size_seq x0 Γ
  rw [eO] at hOs
  have i1 : D H w (∼(tr x0 true A) ⋁ bigor x0 (As.map (tr x0 true)))
      (12 + 6 * (As.map (tr x0 true)).length) :=
    inj x0 (List.mem_map_of_mem hA) (by omega)
  have i2 : D H w (∼(bigor x0 (As.map (tr x0 true))) ⋁ seq x0 Γ)
      (12 + 6 * (Γ.map (tr x0 true)).length) :=
    inj x0 (by rw [← eO]; exact List.mem_map_of_mem hO) (by
      have : (bigor x0 (Γ.map (tr x0 true))).size ≤ B := hΓ
      omega)
  have c := i1.comm (by simp only [FregeFm.size]; omega)
  have d := c.cut i2 (by simp only [FregeFm.size]; omega)
  refine (a.cutc d (by omega)).mono ?_
  simp only [List.length_map] at hlen ⊢
  unfold stepCost; omega

theorem sim_andI (hH : ∀ Δ ∈ L, H (seq x0 Δ)) (hL : ∀ Δ ∈ L, (seq x0 Δ).size ≤ B)
    (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w) (Δ₁ Δ₂ Θ₁ Θ₂ : Sequent n) (A : LKFm n)
    (As : List (LKFm n)) (h₁ : Δ₁ ∈ L) (h₂ : Δ₂ ∈ L) (s₁ : SameSet Δ₁ (A :: Θ₁))
    (s₂ : SameSet Δ₂ (.and As :: Θ₂)) (sΓ : SameSet Γ (.and (A :: As) :: (Θ₁ ++ Θ₂))) :
    D H w (seq x0 Γ) (stepCost B) := by
  have hP : D H w (tr x0 true A ⋁ seq x0 Γ) (9 + reshapeCost B) :=
    sim_pre x0 hH hL hΓ hw Δ₁ h₁ A ((s₁ A).mpr List.mem_cons_self) fun A' hA' => by
      rcases List.mem_cons.mp ((s₁ A').mp hA') with h | h
      · exact Or.inl h
      · exact Or.inr ((sΓ A').mpr (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  have hN : D H w (tr x0 true (.and As) ⋁ seq x0 Γ) (9 + reshapeCost B) :=
    sim_pre x0 hH hL hΓ hw Δ₂ h₂ (.and As) ((s₂ _).mpr List.mem_cons_self) fun A' hA' => by
      rcases List.mem_cons.mp ((s₂ A').mp hA') with h | h
      · exact Or.inl h
      · exact Or.inr ((sΓ A').mpr (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
  have hK : LKFm.and (A :: As) ∈ Γ := (sΓ _).mpr List.mem_cons_self
  have eN : tr x0 true (.and As) = ∼(bigor x0 (As.map (tr x0 false))) := by simp only [tr]
  have eK : tr x0 true (.and (A :: As)) =
      ∼(tr x0 false A ⋁ bigor x0 (As.map (tr x0 false))) := by
    simp only [tr, List.map_cons, bigor]
  have hKs : (tr x0 true (.and (A :: As))).size + 6 ≤ (seq x0 Γ).size := size_tr_lt_seq x0 hK
  have hKm : tr x0 true (.and (A :: As)) ∈ Γ.map (tr x0 true) := List.mem_map_of_mem hK
  have l2 := length_le_size_seq x0 Γ
  have hΓs : (bigor x0 (Γ.map (tr x0 true))).size ≤ B := hΓ
  rw [eN] at hN
  rw [eK] at hKs hKm
  simp only [FregeFm.size] at hKs
  have hI : D H w (∼∼(tr x0 false A ⋁ bigor x0 (As.map (tr x0 false))) ⋁ seq x0 Γ)
      (12 + 6 * (Γ.map (tr x0 true)).length) :=
    inj x0 hKm (by simp only [FregeFm.size]; omega)
  have hT : (seq x0 Γ).size ≤ B := hΓ
  -- `Q ∨ (N ∨ ¬K)` with `K = Q ∨ N`
  have a1 : D H w (∼(tr x0 false A ⋁ bigor x0 (As.map (tr x0 false))) ⋁
      (tr x0 false A ⋁ bigor x0 (As.map (tr x0 false)))) 1 :=
    D.ax _ (by simp only [FregeFm.size]; omega)
  have a2 := a1.comm (by simp only [FregeFm.size]; omega)
  have a3 := a2.rassoc (by simp only [FregeFm.size]; omega)
  -- `(N ∨ ¬K) ∨ T`
  have b : D H w ((bigor x0 (As.map (tr x0 false)) ⋁
      ∼(tr x0 false A ⋁ bigor x0 (As.map (tr x0 false)))) ⋁ seq x0 Γ)
      (23 + reshapeCost B) := by
    rcases pol x0 A with e | e
    · have hQ : (tr x0 false A).size = (tr x0 true A).size + 1 := by rw [e]; rfl
      rw [e] at a3 ⊢
      have c := hP.cut a3 (by simp only [FregeFm.size]; omega)
      have c2 := c.comm (by simp only [FregeFm.size]; omega)
      exact c2.mono (by omega)
    · rw [e] at hP
      exact (a3.cut hP (by simp only [FregeFm.size]; omega)).mono (by omega)
  have b2 := b.rassoc (by simp only [FregeFm.size]; omega)
  have n2 := hN.wkmid (∼(tr x0 false A ⋁ bigor x0 (As.map (tr x0 false))))
    (by simp only [FregeFm.size]; omega)
  have c := b2.cutc n2 (by simp only [FregeFm.size]; omega)
  refine (c.cutc hI (by omega)).mono ?_
  simp only [List.length_map]
  unfold stepCost; omega

theorem sim_em (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w) (x : Fin n)
    (s : SameSet Γ [.lit (x, true), .lit (x, false)]) : D H w (seq x0 Γ) (stepCost B) := by
  have l2 := length_le_size_seq x0 Γ
  have hΓs : (bigor x0 (Γ.map (tr x0 true))).size ≤ B := hΓ
  have a : D H w (clauseFm (x, false) [(x, true)]) 1 :=
    D.ax (FregeFm.var x) (by simp only [FregeFm.size]; omega)
  have hsz := size_clauseFm_le [(x, true)] ((x, false) : Lit n)
  simp only [List.length_cons, List.length_nil] at hsz
  have r : D H w (bigor x0 (Γ.map (tr x0 true)))
      (1 + 3 + (([(x, true)] : List (Lit n)).length + 1) * (28 + 6 * (Γ.map (tr x0 true)).length)) :=
    reshapeClause x0 _ _ a (fun l' hl' => by
      have hm : LKFm.lit l' ∈ Γ := by
        refine (s _).mpr ?_
        rcases List.mem_cons.mp hl' with rfl | hl'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hl']; exact List.mem_cons_self
      have e : tr x0 true (.lit l') = litFm l' := by simp only [tr]
      rw [← e]; exact List.mem_map_of_mem hm) (by omega)
  refine r.mono ?_
  simp only [List.length_map, List.length_cons, List.length_nil]
  unfold stepCost reshapeCost
  have : 0 ≤ (B + 1) * (28 + 6 * (B + 1)) := Nat.zero_le _
  omega

theorem sim_top (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w)
    (s : SameSet Γ [.and []]) : D H w (seq x0 Γ) (stepCost B) := by
  have l2 := length_le_size_seq x0 Γ
  have hΓs : (bigor x0 (Γ.map (tr x0 true))).size ≤ B := hΓ
  have hm : LKFm.and [] ∈ Γ := (s _).mpr List.mem_cons_self
  have e : tr x0 true (.and ([] : List (LKFm n))) = ∼(bot x0) := by
    simp only [tr, List.map_nil, bigor]
  have hmem : ∼(bot x0) ∈ Γ.map (tr x0 true) := by rw [← e]; exact List.mem_map_of_mem hm
  have hb : (bot x0).size = 5 := rfl
  have ht : (top x0).size = 4 := rfl
  have t : D H w (top x0) 1 := D.ax (FregeFm.var x0) (by simp only [FregeFm.size]; omega)
  have a : D H w (∼(bot x0) ⋁ bot x0) 1 := D.ax _ (by simp only [FregeFm.size]; omega)
  have c : D H w (∼(top x0) ⋁ ∼(bot x0)) 3 := a.comm (by simp only [FregeFm.size]; omega)
  have nn : D H w (∼(bot x0)) (1 + 3 + 5) := t.mp c (by simp only [FregeFm.size]; omega)
  have i : D H w (∼∼(bot x0) ⋁ seq x0 Γ) (12 + 6 * (Γ.map (tr x0 true)).length) :=
    inj x0 hmem (by simp only [FregeFm.size]; omega)
  have hT : (seq x0 Γ).size ≤ B := hΓ
  refine (nn.mp i (by simp only [FregeFm.size]; omega)).mono ?_
  simp only [List.length_map]
  unfold stepCost
  omega

theorem sim_clause (hΓ : (seq x0 Γ).size ≤ B) (hw : 8 * B + 40 ≤ w) (l : Lit n)
    (ls : List (Lit n)) (hH : H (clauseFm l ls)) (hmem : ∀ l' ∈ l :: ls, LKFm.lit l' ∈ Γ)
    (hlen : (l :: ls).length ≤ Γ.length) : D H w (seq x0 Γ) (stepCost B) := by
  have l2 := length_le_size_seq x0 Γ
  have hΓs : (bigor x0 (Γ.map (tr x0 true))).size ≤ B := hΓ
  have hT : (seq x0 Γ).size ≤ B := hΓ
  have hsz := size_clauseFm_le ls l
  simp only [List.length_cons] at hlen
  have r : D H w (bigor x0 (Γ.map (tr x0 true)))
      (0 + 3 + (ls.length + 1) * (28 + 6 * (Γ.map (tr x0 true)).length)) :=
    reshapeClause x0 ls l (D.hyp hH) (fun l' hl' => by
      have e : tr x0 true (.lit l') = litFm l' := by simp only [tr]
      rw [← e]; exact List.mem_map_of_mem (hmem l' hl')) (by omega)
  refine r.mono ?_
  simp only [List.length_map]
  have hmul : (ls.length + 1) * (28 + 6 * Γ.length) ≤ (B + 1) * (28 + 6 * (B + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold stepCost reshapeCost
  omega

end Rules

/-! ### The simulation -/

/-- The literal of an LK formula that is a literal. -/
def getLit : LKFm n → Option (Lit n)
  | .lit l => some l
  | _ => none

theorem mem_filterMap_getLit {Γ : Sequent n} {l : Lit n} :
    l ∈ Γ.filterMap getLit ↔ LKFm.lit l ∈ Γ := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨A, hA, h⟩
    cases A with
    | lit l' =>
      have : l' = l := Option.some.inj h
      rw [← this]; exact hA
    | and As => exact absurd h (by simp [getLit])
    | or As => exact absurd h (by simp [getLit])
  · intro h
    exact ⟨_, h, rfl⟩

/-- **The sequent calculus in Shoenfield's system.** An LK proof `L` from the clauses of `F`, no
clause empty, in which every translated sequent has size at most `B`, gives a Frege derivation
from `F` of at most `|L|·(stepCost B + 1)` lines, each of size at most `w`, that contains the
translation of every sequent of `L`. -/
theorem simulate (x0 : Fin n) {F : CNF n} (hF : ∅ ∉ F) {B w : ℕ} (hw : 8 * B + 40 ≤ w) :
    ∀ {L : List (Sequent n)}, LKProof F L → (∀ Γ ∈ L, (seq x0 Γ).size ≤ B) →
    ∃ π, FregeProof F π ∧ (∀ Γ ∈ L, seq x0 Γ ∈ π) ∧ π.length ≤ L.length * (stepCost B + 1) ∧
      ∀ X ∈ π, X.size ≤ w := by
  intro L hL
  induction hL with
  | nil =>
    intro _
    exact ⟨[], FregeDerivation.nil, fun Γ h => by simp at h, by simp,
      fun X h => by simp at h⟩
  | @cons Γ L _ hr ih =>
    intro hB
    obtain ⟨π, hπ, hmem, hlen, hsz⟩ := ih fun Δ hΔ => hB Δ (List.mem_cons_of_mem _ hΔ)
    have hΓ : (seq x0 Γ).size ≤ B := hB Γ List.mem_cons_self
    have hLB : ∀ Δ ∈ L, (seq x0 Δ).size ≤ B := fun Δ hΔ => hB Δ (List.mem_cons_of_mem _ hΔ)
    have hmul : (L.length + 1) * (stepCost B + 1) = L.length * (stepCost B + 1) +
        (stepCost B + 1) := by ring
    -- every case except `clause` derives the new sequent from the lines of `π`
    have finish : D (fun X => X ∈ π) w (seq x0 Γ) (stepCost B) →
        ∃ π', FregeProof F π' ∧ (∀ Δ ∈ Γ :: L, seq x0 Δ ∈ π') ∧
          π'.length ≤ (Γ :: L).length * (stepCost B + 1) ∧ ∀ X ∈ π', X.size ≤ w := by
      rintro ⟨k, hk, hd⟩
      obtain ⟨ρ, hρ, hA, hρlen, hρsz⟩ := hd.realize hπ fun X hX => hX
      refine ⟨ρ ++ π, hρ, fun Δ hΔ => ?_, ?_, fun X hX => ?_⟩
      · rcases List.mem_cons.mp hΔ with rfl | hΔ
        · exact hA
        · exact List.mem_append_right _ (hmem Δ hΔ)
      · simp only [List.length_append, List.length_cons]; omega
      · rcases List.mem_append.mp hX with hX | hX
        · exact hρsz X hX
        · exact hsz X hX
    cases hr with
    | clause C hC hiff =>
      have hne : C ≠ ∅ := fun h => hF (h ▸ hC)
      obtain ⟨l0, hl0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hl0' : l0 ∈ Γ.filterMap getLit :=
        mem_filterMap_getLit.mpr ((hiff _).mpr ⟨l0, hl0, rfl⟩)
      obtain ⟨l, ls, hls⟩ : ∃ l ls, Γ.filterMap getLit = l :: ls := by
        cases h : Γ.filterMap getLit with
        | nil => rw [h] at hl0'; simp at hl0'
        | cons l ls => exact ⟨l, ls, rfl⟩
      have hchar : ∀ l', l' ∈ l :: ls ↔ l' ∈ C := by
        intro l'
        rw [← hls, mem_filterMap_getLit, hiff]
        constructor
        · rintro ⟨a, ha, h⟩
          rw [LKFm.lit.inj h]; exact ha
        · intro h; exact ⟨l', h, rfl⟩
      have hlen' : (l :: ls).length ≤ Γ.length := by
        rw [← hls]; exact List.length_filterMap_le _ _
      have l2 := length_le_size_seq x0 Γ
      have hcs := size_clauseFm_le ls l
      simp only [List.length_cons] at hlen'
      have hπ' : FregeProof F (clauseFm l ls :: π) :=
        FregeDerivation.hyp _ hπ ⟨C, hC, l, ls, hchar, rfl⟩
      have hd : D (fun X => X ∈ clauseFm l ls :: π) w (seq x0 Γ) (stepCost B) :=
        sim_clause x0 hΓ hw l ls List.mem_cons_self (fun l' hl' => by
          rw [← hls, mem_filterMap_getLit] at hl'; exact hl')
          (by simp only [List.length_cons]; omega)
      obtain ⟨k, hk, hd⟩ := hd
      obtain ⟨ρ, hρ, hA, hρlen, hρsz⟩ := hd.realize hπ' fun X hX => hX
      refine ⟨ρ ++ clauseFm l ls :: π, hρ, fun Δ hΔ => ?_, ?_, fun X hX => ?_⟩
      · rcases List.mem_cons.mp hΔ with rfl | hΔ
        · exact hA
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hmem Δ hΔ))
      · simp only [List.length_append, List.length_cons]; omega
      · rcases List.mem_append.mp hX with hX | hX
        · exact hρsz X hX
        · rcases List.mem_cons.mp hX with rfl | hX
          · omega
          · exact hsz X hX
    | em x s => exact finish (sim_em x0 hΓ hw x s)
    | top s => exact finish (sim_top x0 hΓ hw s)
    | weak Δ hΔ hsub => exact finish (sim_weak x0 hmem hLB hΓ hw Δ hΔ hsub)
    | orI Δ Θ A As hΔ s hA sΓ => exact finish (sim_orI x0 hmem hLB hΓ hw Δ Θ A As hΔ s hA sΓ)
    | andI Δ₁ Δ₂ Θ₁ Θ₂ A As h₁ h₂ s₁ s₂ sΓ =>
      exact finish (sim_andI x0 hmem hLB hΓ hw Δ₁ Δ₂ Θ₁ Θ₂ A As h₁ h₂ s₁ s₂ sΓ)
    | cut Δ₁ Δ₂ Θ₁ Θ₂ A h₁ h₂ s₁ s₂ sΓ =>
      exact finish (sim_cut x0 hmem hLB hΓ hw Δ₁ Δ₂ Θ₁ Θ₂ A h₁ h₂ s₁ s₂ sΓ)

theorem fregeSize_le {w : ℕ} : ∀ π : List (FregeFm n), (∀ X ∈ π, X.size ≤ w) →
    fregeSize π ≤ π.length * w
  | [], _ => by simp [fregeSize]
  | X :: π, h => by
    have h1 := h X List.mem_cons_self
    have h2 := fregeSize_le π fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    have e : (π.length + 1) * w = π.length * w + w := by ring
    simp only [fregeSize, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

theorem seq_term_le_lkSize : ∀ {L : List (Sequent n)} {Γ : Sequent n}, Γ ∈ L →
    (Γ.map LKFm.size).sum + 1 ≤ lkSize L
  | [], _, h => by simp at h
  | Δ :: L, Γ, h => by
    simp only [lkSize, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := seq_term_le_lkSize h
      simp only [lkSize] at this
      omega

theorem length_le_lkSize : ∀ L : List (Sequent n), L.length ≤ lkSize L
  | [] => by simp [lkSize]
  | Δ :: L => by
    have := length_le_lkSize L
    simp only [lkSize, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

/-- **Shoenfield's Frege system simulates the sequent calculus with cut**, for refutations of CNF
formulas without the empty clause: an LK refutation of `s` symbols gives a Frege refutation of at
most `200000·s⁴` symbols. The variable `x0` is used to write `⊤` and `⊥`. -/
theorem frege_of_lk (x0 : Fin n) {F : CNF n} (hF : ∅ ∉ F) {L : List (Sequent n)}
    (h : LKRefutes F L) : ∃ π, FregeRefutes F π ∧ fregeSize π ≤ 200000 * lkSize L ^ 4 := by
  obtain ⟨hL, hemp⟩ := h
  have hs1 : 1 ≤ lkSize L := by
    have := seq_term_le_lkSize hemp
    omega
  have hB : ∀ Γ ∈ L, (seq x0 Γ).size ≤ 8 * lkSize L := fun Γ hΓ =>
    (size_seq_le x0 Γ).trans (Nat.mul_le_mul_left 8 (seq_term_le_lkSize hΓ))
  obtain ⟨π, hπ, hmem, hlen, hsz⟩ :=
    simulate x0 hF (B := 8 * lkSize L) (w := 8 * (8 * lkSize L) + 40) le_rfl hL hB
  have hbot : bot x0 ∈ π := hmem [] hemp
  have htop : FregeProof F (top x0 :: π) :=
    FregeDerivation.infer [] _ hπ (.ax (FregeFm.var x0)) (fun P hP => by simp at hP)
  refine ⟨top x0 :: π, ⟨htop, top x0, List.mem_cons_self, List.mem_cons_of_mem _ hbot⟩, ?_⟩
  have hsz' : ∀ X ∈ top x0 :: π, X.size ≤ 8 * (8 * lkSize L) + 40 := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · have : (top x0).size = 4 := rfl
      omega
    · exact hsz X hX
  have h1 := fregeSize_le _ hsz'
  have hlen' : (top x0 :: π).length ≤ lkSize L * (stepCost (8 * lkSize L) + 1) + 1 := by
    have := Nat.mul_le_mul_right (stepCost (8 * lkSize L) + 1) (length_le_lkSize L)
    simp only [List.length_cons]; omega
  generalize lkSize L = s at *
  have hstep : stepCost (8 * s) + 1 ≤ 1643 * s ^ 2 := by
    unfold stepCost reshapeCost
    nlinarith [hs1, Nat.mul_le_mul hs1 hs1]
  have hlen2 : (top x0 :: π).length ≤ 1644 * s ^ 3 := by
    have h3 : s * (stepCost (8 * s) + 1) ≤ s * (1643 * s ^ 2) := Nat.mul_le_mul_left s hstep
    have h4 : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ hs1
    have e : s * (1643 * s ^ 2) = 1643 * s ^ 3 := by ring
    omega
  have hw2 : 8 * (8 * s) + 40 ≤ 104 * s := by omega
  calc fregeSize (top x0 :: π) ≤ (top x0 :: π).length * (8 * (8 * s) + 40) := h1
    _ ≤ (1644 * s ^ 3) * (104 * s) := Nat.mul_le_mul hlen2 hw2
    _ = 170976 * s ^ 4 := by ring
    _ ≤ 200000 * s ^ 4 := Nat.mul_le_mul_right _ (by norm_num)

/-! ### Implicational completeness

If `A₁, …, A_k` tautologically imply `B`, then `B` is derivable from `A₁, …, A_k`. The proof is
Shoenfield's: a disjunction of a list that is a tautology is derivable, by induction on the
total size of the list (a list of literals contains a complementary pair; a member `B ∨ C` is
replaced by `B, C`, a member `¬¬B` by `B`, and a member `¬(B ∨ C)` by `¬B` and by `¬C`); then
`¬A₁ ∨ (… ∨ (¬A_k ∨ (B ∨ ⊥)))` is derivable and the hypotheses are detached. No size is
claimed. -/

theorem TD.mono_w {w' : ℕ} (hw : w ≤ w') (h : TD H w A k) : TD H w' A k := by
  induction h with
  | hyp h => exact .hyp h
  | ax A h => exact .ax A (h.trans hw)
  | exp B _ h ih => exact .exp B ih (h.trans hw)
  | contr _ h ih => exact .contr ih (h.trans hw)
  | assoc _ h ih => exact .assoc ih (h.trans hw)
  | cut _ _ h ih₁ ih₂ => exact .cut ih₁ ih₂ (h.trans hw)

theorem D.mono_w {w' : ℕ} (hw : w ≤ w') (h : D H w A k) : D H w' A k := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, h.mono_w hw⟩

/-- `A` is derivable from the formulas satisfying `H`. -/
def Pr (H : FregeFm n → Prop) (A : FregeFm n) : Prop := ∃ w k, D H w A k

theorem Pr.hyp (h : H A) : Pr H A := ⟨0, 0, D.hyp h⟩

theorem Pr.ax (A : FregeFm n) : Pr H (∼A ⋁ A) := ⟨_, 1, D.ax A le_rfl⟩

theorem Pr.comm (h : Pr H (A ⋁ B)) : Pr H (B ⋁ A) := by
  obtain ⟨w, k, h⟩ := h
  exact ⟨_, _, (h.mono_w (le_max_left w (2 * (A ⋁ B).size))).comm (le_max_right _ _)⟩

theorem Pr.assoc (h : Pr H (A ⋁ (B ⋁ C))) : Pr H ((A ⋁ B) ⋁ C) := by
  obtain ⟨w, k, h⟩ := h
  exact ⟨_, _, (h.mono_w (le_max_left w ((A ⋁ B) ⋁ C).size)).assoc (le_max_right _ _)⟩

theorem Pr.rassoc (h : Pr H ((A ⋁ B) ⋁ C)) : Pr H (A ⋁ (B ⋁ C)) := by
  obtain ⟨w, k, h⟩ := h
  exact ⟨_, _, (h.mono_w (le_max_left w (2 * ((A ⋁ B) ⋁ C).size))).rassoc (le_max_right _ _)⟩

theorem Pr.cut (h₁ : Pr H (A ⋁ B)) (h₂ : Pr H (∼A ⋁ C)) : Pr H (B ⋁ C) := by
  obtain ⟨w₁, k₁, h₁⟩ := h₁
  obtain ⟨w₂, k₂, h₂⟩ := h₂
  exact ⟨max (max w₁ w₂) (B ⋁ C).size, _,
    (h₁.mono_w ((le_max_left w₁ w₂).trans (le_max_left _ _))).cut
      (h₂.mono_w ((le_max_right w₁ w₂).trans (le_max_left _ _))) (le_max_right _ _)⟩

theorem Pr.cutc (h₁ : Pr H (A ⋁ B)) (h₂ : Pr H (∼A ⋁ B)) : Pr H B := by
  obtain ⟨w₁, k₁, h₁⟩ := h₁
  obtain ⟨w₂, k₂, h₂⟩ := h₂
  exact ⟨max (max w₁ w₂) (2 * B.size + 1), _,
    (h₁.mono_w ((le_max_left w₁ w₂).trans (le_max_left _ _))).cutc
      (h₂.mono_w ((le_max_right w₁ w₂).trans (le_max_left _ _))) (le_max_right _ _)⟩

theorem Pr.mp (h₁ : Pr H A) (h₂ : Pr H (∼A ⋁ B)) : Pr H B := by
  obtain ⟨w₁, k₁, h₁⟩ := h₁
  obtain ⟨w₂, k₂, h₂⟩ := h₂
  exact ⟨max (max w₁ w₂) (2 * (∼A ⋁ B).size), _,
    (h₁.mono_w ((le_max_left w₁ w₂).trans (le_max_left _ _))).mp
      (h₂.mono_w ((le_max_right w₁ w₂).trans (le_max_left _ _))) (le_max_right _ _)⟩

theorem Pr.wkmid (B : FregeFm n) (h : Pr H (A ⋁ X)) : Pr H (A ⋁ (B ⋁ X)) := by
  obtain ⟨w, k, h⟩ := h
  exact ⟨_, _, (h.mono_w (le_max_left w (2 * ((B ⋁ X) ⋁ A).size))).wkmid B (le_max_right _ _)⟩

theorem Pr.inj (x0 : Fin n) {Bs : List (FregeFm n)} (h : A ∈ Bs) :
    Pr H (∼A ⋁ bigor x0 Bs) := ⟨_, _, Frege.inj x0 h le_rfl⟩

theorem Pr.reshape (x0 : Fin n) {As Bs : List (FregeFm n)} (h : Pr H (bigor x0 As))
    (hsub : ∀ A ∈ As, A ∈ Bs) : Pr H (bigor x0 Bs) := by
  obtain ⟨w, k, h⟩ := h
  exact ⟨_, _, Frege.reshape x0 (h.mono_w
    (le_max_left w (2 * ((bigor x0 As).size + (bigor x0 Bs).size) + 12))) hsub
    (le_max_right _ _)⟩

theorem Pr.reshapeClause (x0 : Fin n) {Bs : List (FregeFm n)} (ls : List (Lit n)) (l : Lit n)
    (h : Pr H (clauseFm l ls)) (hsub : ∀ l' ∈ l :: ls, litFm l' ∈ Bs) :
    Pr H (bigor x0 Bs) := by
  obtain ⟨w, k, h⟩ := h
  exact ⟨_, _, Frege.reshapeClause x0 ls l (h.mono_w
    (le_max_left w (2 * ((clauseFm l ls).size + (bigor x0 Bs).size) + 12))) hsub
    (le_max_right _ _)⟩

/-- The total size of a list of formulas. -/
def lsum (Γ : List (FregeFm n)) : ℕ := (Γ.map FregeFm.size).sum

theorem lsum_cons (A : FregeFm n) (Γ : List (FregeFm n)) : lsum (A :: Γ) = A.size + lsum Γ := by
  simp [lsum]

/-- A formula that is not a literal is `B ∨ C`, `¬¬B` or `¬(B ∨ C)`. -/
theorem nonlit_cases (A : FregeFm n) (h : ∀ l, A ≠ litFm l) :
    (∃ B C, A = (B ⋁ C)) ∨ (∃ B, A = ∼∼B) ∨ (∃ B C, A = ∼(B ⋁ C)) := by
  cases A with
  | var x => exact absurd rfl (h (x, true))
  | or B C => exact Or.inl ⟨B, C, rfl⟩
  | neg B =>
    cases B with
    | var x => exact absurd rfl (h (x, false))
    | neg B => exact Or.inr (Or.inl ⟨B, rfl⟩)
    | or B C => exact Or.inr (Or.inr ⟨B, C, rfl⟩)

/-- A tautological list of literals contains a complementary pair, so its disjunction is
derivable from the axiom `¬x ∨ x`. -/
theorem taut_lits (x0 : Fin n) (Γ : List (FregeFm n)) (hl : ∀ A ∈ Γ, ∃ l, A = litFm l)
    (ht : ∀ v : Fin n → Bool, ∃ A ∈ Γ, A.Holds v) : Pr H (bigor x0 Γ) := by
  classical
  have hx : ∃ x, FregeFm.var x ∈ Γ ∧ ∼(FregeFm.var x) ∈ Γ := by
    by_contra hcon
    obtain ⟨M, hM, hv⟩ := ht (fun x => decide (∼(FregeFm.var x) ∈ Γ))
    obtain ⟨⟨x, b⟩, rfl⟩ := hl M hM
    cases b
    · have h1 : ¬ (decide (∼(FregeFm.var x) ∈ Γ) = true) := hv
      exact h1 (decide_eq_true hM)
    · have h1 : decide (∼(FregeFm.var x) ∈ Γ) = true := hv
      exact hcon ⟨x, hM, of_decide_eq_true h1⟩
  obtain ⟨x, h1, h2⟩ := hx
  have a : Pr H (clauseFm (x, false) [(x, true)]) := Pr.ax (FregeFm.var x)
  refine Pr.reshapeClause x0 _ _ a (fun l' hl' => ?_)
  rcases List.mem_cons.mp hl' with rfl | hl'
  · exact h2
  · rw [List.mem_singleton.mp hl']; exact h1

/-- **The tautology theorem.** If every assignment satisfies a member of `Γ`, the disjunction of
`Γ` is derivable. -/
theorem taut (x0 : Fin n) : ∀ (m : ℕ) (Γ : List (FregeFm n)), lsum Γ ≤ m →
    (∀ v : Fin n → Bool, ∃ A ∈ Γ, A.Holds v) → Pr H (bigor x0 Γ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Γ hm ht
    by_cases hl : ∀ A ∈ Γ, ∃ l, A = litFm l
    · exact taut_lits x0 Γ hl ht
    · obtain ⟨A, hA, hnl⟩ : ∃ A ∈ Γ, ∀ l, A ≠ litFm l := by
        by_contra hc
        exact hl fun A hA => by
          by_contra hne
          exact hc ⟨A, hA, fun l e => hne ⟨l, e⟩⟩
      have hp : Γ.Perm (A :: Γ.erase A) := List.perm_cons_erase hA
      have hsum : lsum Γ = A.size + lsum (Γ.erase A) := by
        have h := (hp.map FregeFm.size).sum_eq
        simpa [lsum] using h
      have back : Pr H (bigor x0 (A :: Γ.erase A)) → Pr H (bigor x0 Γ) := fun p =>
        p.reshape x0 fun M hM => hp.mem_iff.mpr hM
      have fwd : ∀ v : Fin n → Bool, ∃ M ∈ A :: Γ.erase A, M.Holds v := fun v => by
        obtain ⟨M, hM, h⟩ := ht v
        exact ⟨M, hp.mem_iff.mp hM, h⟩
      rcases nonlit_cases A hnl with ⟨B, C, rfl⟩ | ⟨B, rfl⟩ | ⟨B, C, rfl⟩
      · -- `B ∨ C` is replaced by `B, C`
        simp only [FregeFm.size] at hsum
        have h1 : Pr H (bigor x0 (B :: C :: Γ.erase (B ⋁ C))) := by
          refine ih (lsum (B :: C :: Γ.erase (B ⋁ C))) ?_ _ le_rfl fun v => ?_
          · simp only [lsum_cons]; omega
          · obtain ⟨M, hM, h⟩ := fwd v
            rcases List.mem_cons.mp hM with rfl | hM
            · rcases h with h | h
              · exact ⟨B, List.mem_cons_self, h⟩
              · exact ⟨C, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
            · exact ⟨M, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM), h⟩
        have h2 : Pr H (B ⋁ (C ⋁ bigor x0 (Γ.erase (B ⋁ C)))) := h1
        exact back h2.assoc
      · -- `¬¬B` is replaced by `B`
        simp only [FregeFm.size] at hsum
        have h1 : Pr H (bigor x0 (B :: Γ.erase (∼∼B))) := by
          refine ih (lsum (B :: Γ.erase (∼∼B))) ?_ _ le_rfl fun v => ?_
          · simp only [lsum_cons]; omega
          · obtain ⟨M, hM, h⟩ := fwd v
            rcases List.mem_cons.mp hM with rfl | hM
            · exact ⟨B, List.mem_cons_self, Classical.not_not.mp h⟩
            · exact ⟨M, List.mem_cons_of_mem _ hM, h⟩
        have h2 : Pr H (B ⋁ bigor x0 (Γ.erase (∼∼B))) := h1
        have a : Pr H (∼B ⋁ ∼∼B) := (Pr.ax (∼B)).comm
        exact back (h2.cut a).comm
      · -- `¬(B ∨ C)` is replaced by `¬B` and by `¬C`
        simp only [FregeFm.size] at hsum
        have h1 : Pr H (bigor x0 (∼B :: Γ.erase (∼(B ⋁ C)))) := by
          refine ih (lsum (∼B :: Γ.erase (∼(B ⋁ C)))) ?_ _ le_rfl fun v => ?_
          · simp only [lsum_cons, FregeFm.size]; omega
          · obtain ⟨M, hM, h⟩ := fwd v
            rcases List.mem_cons.mp hM with rfl | hM
            · exact ⟨∼B, List.mem_cons_self, fun hB => h (Or.inl hB)⟩
            · exact ⟨M, List.mem_cons_of_mem _ hM, h⟩
        have h2 : Pr H (bigor x0 (∼C :: Γ.erase (∼(B ⋁ C)))) := by
          refine ih (lsum (∼C :: Γ.erase (∼(B ⋁ C)))) ?_ _ le_rfl fun v => ?_
          · simp only [lsum_cons, FregeFm.size]; omega
          · obtain ⟨M, hM, h⟩ := fwd v
            rcases List.mem_cons.mp hM with rfl | hM
            · exact ⟨∼C, List.mem_cons_self, fun hC => h (Or.inr hC)⟩
            · exact ⟨M, List.mem_cons_of_mem _ hM, h⟩
        -- `T` is the disjunction of `¬(B ∨ C) :: rest`
        have q1 : Pr H (∼B ⋁ bigor x0 (∼(B ⋁ C) :: Γ.erase (∼(B ⋁ C)))) :=
          h1.reshape x0 (Bs := ∼B :: ∼(B ⋁ C) :: Γ.erase (∼(B ⋁ C))) fun M hM => by
            rcases List.mem_cons.mp hM with rfl | hM
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM)
        have q2 : Pr H (∼C ⋁ bigor x0 (∼(B ⋁ C) :: Γ.erase (∼(B ⋁ C)))) :=
          h2.reshape x0 (Bs := ∼C :: ∼(B ⋁ C) :: Γ.erase (∼(B ⋁ C))) fun M hM => by
            rcases List.mem_cons.mp hM with rfl | hM
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM)
        have i : Pr H (∼∼(B ⋁ C) ⋁ bigor x0 (∼(B ⋁ C) :: Γ.erase (∼(B ⋁ C)))) :=
          Pr.inj x0 List.mem_cons_self
        have a : Pr H (∼(B ⋁ C) ⋁ (B ⋁ C)) := Pr.ax (B ⋁ C)
        have b := (a.cut i).rassoc
        have c := b.cutc (q1.wkmid C)
        exact back (c.cutc q2)

/-- A variable of a formula. -/
def someVar : FregeFm n → Fin n
  | .var x => x
  | .neg A => someVar A
  | .or A _ => someVar A

/-- The hypotheses, listed, form a derivation. -/
theorem hyps_derivation {G : FregeFm n → Prop} : ∀ L : List (FregeFm n), (∀ A ∈ L, G A) →
    FregeDerivation G L
  | [], _ => FregeDerivation.nil
  | A :: L, h => FregeDerivation.hyp A
      (hyps_derivation L fun B hB => h B (List.mem_cons_of_mem _ hB)) (h A List.mem_cons_self)

/-- Detaching the hypotheses: from `¬A₁ ∨ (… ∨ (¬A_k ∨ R))` and `A₁, …, A_k` infer `R`. -/
theorem detach (x0 : Fin n) : ∀ (As Γ : List (FregeFm n)), (∀ A ∈ As, H A) →
    Pr H (bigor x0 (As.map FregeFm.neg ++ Γ)) → Pr H (bigor x0 Γ)
  | [], _, _, h => h
  | A :: As, Γ, hH, h => by
    have h' : Pr H (∼A ⋁ bigor x0 (As.map FregeFm.neg ++ Γ)) := h
    exact detach x0 As Γ (fun B hB => hH B (List.mem_cons_of_mem _ hB))
      ((Pr.hyp (hH A List.mem_cons_self)).mp h')

/-- **Implicational completeness.** If every assignment satisfying all formulas of `As`
satisfies `B`, then `B` has a derivation from `As`. -/
theorem implicationally_complete (As : List (FregeFm n)) (B : FregeFm n)
    (h : ∀ v : Fin n → Bool, (∀ A ∈ As, A.Holds v) → B.Holds v) :
    ∃ π, FregeDerivation (fun A => A ∈ As) π ∧ B ∈ π := by
  have ht : ∀ v : Fin n → Bool, ∃ M ∈ As.map FregeFm.neg ++ [B], M.Holds v := by
    intro v
    by_cases hv : ∀ A ∈ As, A.Holds v
    · exact ⟨B, List.mem_append_right _ List.mem_cons_self, h v hv⟩
    · obtain ⟨A, hA, hnA⟩ : ∃ A ∈ As, ¬ A.Holds v := by
        by_contra hc
        exact hv fun A hA => by
          by_contra hne
          exact hc ⟨A, hA, hne⟩
      exact ⟨∼A, List.mem_append_left _ (List.mem_map_of_mem hA), hnA⟩
  have p : Pr (fun A => A ∈ As) (bigor (someVar B) (As.map FregeFm.neg ++ [B])) :=
    taut (someVar B) _ _ le_rfl ht
  have q : Pr (fun A => A ∈ As) (B ⋁ bot (someVar B)) :=
    detach (someVar B) As [B] (fun A hA => hA) p
  have t : Pr (fun A => A ∈ As) (top (someVar B)) := Pr.ax (FregeFm.var (someVar B))
  have r : Pr (fun A => A ∈ As) B := t.mp q.comm
  obtain ⟨w, k, k', -, hd⟩ := r
  obtain ⟨ρ, hρ, hB, -, -⟩ := hd.realize (hyps_derivation As fun A hA => hA) fun X hX => hX
  exact ⟨ρ ++ As, hρ, hB⟩

end Frege

end Redundancy
