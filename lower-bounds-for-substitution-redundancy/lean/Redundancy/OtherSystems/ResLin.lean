import Redundancy.Foundations.Certificates

/-!
# Res(⊕)

Resolution over parities on faces, its soundness, and the simulation of resolution. Serves
Proposition 11(a) and the supporting Res(⊕) lower bounds (not in the paper).
-/

namespace Redundancy

open SolverCertificates

section TreeResLin

variable {n : ℕ}

/-! ### Lines -/

/-- **A Res(⊕) line**: a list of parity equations, read as the conjunction cutting out the
affine piece where the system must be covered (dually, the linear clause falsified there). -/
abbrev XorLine (n : ℕ) := List (XorEq n)

/-- The corner `v` is a solution of the line. -/
def XorLine.Sol (A : XorLine n) (v : Vertex n) : Prop := ∀ e ∈ A, e.Holds v

@[simp] theorem XorLine.sol_nil (v : Vertex n) : XorLine.Sol ([] : XorLine n) v := by
  simp [XorLine.Sol]

@[simp] theorem XorLine.sol_cons (e : XorEq n) (A : XorLine n) (v : Vertex n) :
    XorLine.Sol (e :: A) v ↔ e.Holds v ∧ A.Sol v := by
  simp [XorLine.Sol]

/-- The other side of an equation: `ℓ = c + 1`. -/
def SolverCertificates.XorEq.flip (e : XorEq n) : XorEq n := ⟨e.coef, e.rhs + 1⟩

theorem SolverCertificates.XorEq.holds_flip_iff (e : XorEq n) (v : Vertex n) : e.flip.Holds v ↔
    ¬ e.Holds v := by
  unfold XorEq.Holds XorEq.flip
  dsimp only
  generalize ∑ i, e.coef i * bitVal (v i) = s
  generalize e.rhs = r
  revert s r
  decide

/-- The unit equation `xᵢ = b`. -/
def SolverCertificates.XorEq.unit (i : Fin n) (b : Bool) : XorEq n := ⟨Pi.single i 1, bitVal b⟩

theorem sum_single_mul_bitVal (i : Fin n) (v : Vertex n) :
    ∑ x, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) x * bitVal (v x) = bitVal (v i) := by
  simp [Pi.single_apply]

theorem bitVal_inj {a b : Bool} : bitVal a = bitVal b ↔ a = b := by
  cases a <;> cases b <;> decide

@[simp] theorem SolverCertificates.XorEq.unit_holds_iff (i : Fin n) (b : Bool) (v : Vertex n) :
    (XorEq.unit i b).Holds v ↔ v i = b := by
  unfold XorEq.Holds XorEq.unit
  rw [sum_single_mul_bitVal, bitVal_inj]

/-- A face of the cube as a Res(⊕) line: one unit equation per fixed variable. -/
noncomputable def Pattern.toXorLine (P : Pattern n) : XorLine n :=
  P.fixed.toList.map fun ib => XorEq.unit ib.1 ib.2

@[simp] theorem Pattern.sol_toXorLine (P : Pattern n) (v : Vertex n) :
    P.toXorLine.Sol v ↔ P.Covers v := by
  unfold XorLine.Sol Pattern.toXorLine Pattern.Covers
  constructor
  · intro h ib hib
    exact (XorEq.unit_holds_iff _ _ _).mp
      (h _ (List.mem_map.mpr ⟨ib, Finset.mem_toList.mpr hib, rfl⟩))
  · intro h e he
    obtain ⟨ib, hib, rfl⟩ := List.mem_map.mp he
    exact (XorEq.unit_holds_iff _ _ _).mpr (h ib (Finset.mem_toList.mp hib))

/-! ### Tree-like Res(⊕) -/

/-- **Tree-like Res(⊕) derivations** from the system `F`: axiom, semantic weakening, linear
resolution (with syntactic weakening folded in). No line is reused. -/
inductive XorTree (F : Finset (Pattern n)) : XorLine n → Type where
  | ax {P : Pattern n} : P ∈ F → XorTree F P.toXorLine
  | weaken {A A₀ : XorLine n} : XorTree F A₀ → (∀ v, A.Sol v → A₀.Sol v) → XorTree F A
  | resolve {A A₀ A₁ : XorLine n} (e : XorEq n) : XorTree F A₀ → XorTree F A₁ → e ∈ A₀ →
      e.flip ∈ A₁ → (∀ f ∈ A₀, f = e ∨ f ∈ A) → (∀ f ∈ A₁, f = e.flip ∨ f ∈ A) → XorTree F A

namespace XorTree

variable {F : Finset (Pattern n)}

/-- The number of lines of a tree. -/
def size : {A : XorLine n} → XorTree F A → ℕ
  | _, ax _ => 1
  | _, weaken t _ => t.size + 1
  | _, resolve _ t₀ t₁ _ _ _ _ => t₀.size + t₁.size + 1

/-- The number of leaves (axiom uses) of a tree. -/
def leaves : {A : XorLine n} → XorTree F A → ℕ
  | _, ax _ => 1
  | _, weaken t _ => t.leaves
  | _, resolve _ t₀ t₁ _ _ _ _ => t₀.leaves + t₁.leaves

/-- **The merge, derived.** If the part of `A` where `e` holds lies in `A₀` and the part where it
fails lies in `A₁`, then `A` follows by two weakenings and one linear resolution. -/
def merge {A A₀ A₁ : XorLine n} (e : XorEq n) (t₀ : XorTree F A₀) (t₁ : XorTree F A₁)
    (h₀ : ∀ v, A.Sol v → e.Holds v → A₀.Sol v) (h₁ : ∀ v, A.Sol v → ¬ e.Holds v → A₁.Sol v) :
    XorTree F A :=
  resolve (A₀ := e :: A) (A₁ := e.flip :: A) e
    (weaken t₀ fun v hv => h₀ v ((XorLine.sol_cons _ _ _).mp hv).2
      ((XorLine.sol_cons _ _ _).mp hv).1)
    (weaken t₁ fun v hv => h₁ v ((XorLine.sol_cons _ _ _).mp hv).2
      ((e.holds_flip_iff v).mp ((XorLine.sol_cons _ _ _).mp hv).1))
    List.mem_cons_self List.mem_cons_self
    (fun f hf => by
      rcases List.mem_cons.mp hf with h | h
      · exact Or.inl h
      · exact Or.inr h)
    (fun f hf => by
      rcases List.mem_cons.mp hf with h | h
      · exact Or.inl h
      · exact Or.inr h)

@[simp] theorem size_merge {A A₀ A₁ : XorLine n} (e : XorEq n) (t₀ : XorTree F A₀)
    (t₁ : XorTree F A₁) (h₀ h₁) :
    (merge (A := A) e t₀ t₁ h₀ h₁).size = t₀.size + t₁.size + 3 := by
  simp only [merge, size]
  omega

@[simp] theorem leaves_merge {A A₀ A₁ : XorLine n} (e : XorEq n) (t₀ : XorTree F A₀)
    (t₁ : XorTree F A₁) (h₀ h₁) :
    (merge (A := A) e t₀ t₁ h₀ h₁).leaves = t₀.leaves + t₁.leaves := by
  simp only [merge, leaves]

end XorTree

/-! ### Dag-like Res(⊕) -/

/-- **One checked Res(⊕) step.** The line `A` is an axiom, or a semantic weakening of an earlier
line, or a linear resolvent of two earlier lines. -/
def XorStep (F : Finset (Pattern n)) (earlier : List (XorLine n)) (A : XorLine n) : Prop :=
  (∃ P ∈ F, A = P.toXorLine) ∨ (∃ A₀ ∈ earlier, ∀ v, A.Sol v → A₀.Sol v) ∨
    ∃ e : XorEq n, ∃ A₀ ∈ earlier, ∃ A₁ ∈ earlier, e ∈ A₀ ∧ e.flip ∈ A₁ ∧
      (∀ f ∈ A₀, f = e ∨ f ∈ A) ∧ (∀ f ∈ A₁, f = e.flip ∨ f ∈ A)

/-- **A checked list of Res(⊕) lines**, newest first: every line is justified from the lines
after it. Lines may be reused, so this is general (dag-like) Res(⊕). -/
inductive XorChecked (F : Finset (Pattern n)) : List (XorLine n) → Prop where
  | nil : XorChecked F []
  | cons {A : XorLine n} {L : List (XorLine n)} : XorStep F L A → XorChecked F L →
      XorChecked F (A :: L)

/-- **A dag-like Res(⊕) refutation**: a checked list containing the empty line. Its size is
its length. -/
def XorRefutation (F : Finset (Pattern n)) (L : List (XorLine n)) : Prop :=
  XorChecked F L ∧ [] ∈ L

/-- **Soundness, dag form.** Every solution of a checked line is covered by the system. -/
theorem XorChecked.sound {F : Finset (Pattern n)} {L : List (XorLine n)} (h : XorChecked F L) :
    ∀ A ∈ L, ∀ v, A.Sol v → ∃ P ∈ F, P.Covers v := by
  induction h with
  | nil => intro A hA; simp at hA
  | @cons A L hs _ ih =>
    intro B hB v hv
    rcases List.mem_cons.mp hB with rfl | hB
    · rcases hs with ⟨P, hP, rfl⟩ | ⟨A₀, hA₀, h⟩ | ⟨e, A₀, hA₀, A₁, hA₁, -, -, h₀, h₁⟩
      · exact ⟨P, hP, (P.sol_toXorLine v).mp hv⟩
      · exact ih A₀ hA₀ v (h v hv)
      · by_cases he : e.Holds v
        · exact ih A₀ hA₀ v fun f hf => (h₀ f hf).elim (fun h => h ▸ he) (hv f)
        · exact ih A₁ hA₁ v fun f hf =>
            (h₁ f hf).elim (fun h => h ▸ (e.holds_flip_iff v).mpr he) (hv f)
    · exact ih B hB v hv

/-- **A dag-like refutation proves the system unsatisfiable.** -/
theorem XorRefutation.fullCover {F : Finset (Pattern n)} {L : List (XorLine n)}
    (h : XorRefutation F L) : FullCover F := fun v =>
  h.1.sound [] h.2 v (XorLine.sol_nil v)

/-! ### Trees are dags -/

/-! ### Res(⊕) simulates resolution -/

end TreeResLin

end Redundancy
