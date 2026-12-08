import Definitions.BussThapen

/-!
# Resolution with weakening, and extended resolution

Definitions taken from the literature; nothing in this file is new.

* Resolution with weakening: a clause may be added if it is not a tautology and contains a
  present clause or the resolvent of two present clauses (paraphrase of the standard rule).
* Extended resolution: G. S. Tseitin, *On the complexity of derivation in propositional
  calculus*, 1968; S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof
  systems*, J. Symbolic Logic 44, 1979. The formulation below, by extension steps
  `z ↔ (a ∧ b)` with `z` a new variable and `a`, `b` literals, follows E. Yolcu and M. Heule,
  *Exponential separations using guarded extension variables*, arXiv:2211.12456, Definitions
  2.10 to 2.12 (numbering from the arXiv TeX; check against the published version). The
  docstrings paraphrase.

The measures of extension variables used in Proposition 11(b) (the base variables a variable
depends on, its nesting depth, its `𝔽₂`-degree) are the natural ones; the docstrings say how
they are computed.

This file imports Mathlib only (through `Definitions/BussThapen.lean`).
-/

namespace Redundancy

open Finset

variable {n : ℕ}

/-- Resolution with weakening: `C` (not a tautology) contains a present clause, or contains the
resolvent of two present clauses on a literal `p`. -/
def ResStep (Γ : CNF n) (C : Clause n) : Prop :=
  ¬ Taut C ∧ ((∃ B ∈ Γ, B ⊆ C) ∨ ∃ p : Lit n, ∃ B₀ ∈ Γ, ∃ B₁ ∈ Γ,
    p ∈ B₀ ∧ p.neg ∈ B₁ ∧ B₀.erase p ⊆ C ∧ B₁.erase p.neg ⊆ C)

/-- A step of extended resolution: a resolution line `A`, or the extension `z ↔ (a ∧ b)` of a
new variable `z` by two literals. -/
inductive ERStep (N : ℕ) where
  | line (A : Clause N)
  | ext (z : Fin N) (a b : Lit N)

/-- **A textbook ER refutation of `Γ`**, oldest step first (Tseitin 1968; in the form of Yolcu
and Heule, arXiv:2211.12456, Defs 2.10–2.12). A line is the resolvent, not tautological, of two
present clauses; there is no weakening. An extension needs `z` new (in no present clause, not
the variable of `a` or `b`) and `a ≠ b̄`; it additions `z̄ ∨ a`, `z̄ ∨ b`, `z ∨ ā ∨ b̄`. -/
def ERRefutes {N : ℕ} : CNF N → List (ERStep N) → Prop
  | Γ, [] => (∅ : Clause N) ∈ Γ
  | Γ, .line A :: E => ¬ Taut A ∧ (∃ x, ∃ C₀ ∈ Γ, ∃ C₁ ∈ Γ, (x, true) ∈ C₀ ∧ (x, false) ∈ C₁ ∧
      A = C₀.erase (x, true) ∪ C₁.erase (x, false)) ∧ ERRefutes (insert A Γ) E
  | Γ, .ext z a b :: E => a.1 ≠ z ∧ b.1 ≠ z ∧ a ≠ b.neg ∧ (∀ C ∈ Γ, ∀ l ∈ C, l.1 ≠ z) ∧
      ERRefutes (Γ ∪ {{(z, false), a}, {(z, false), b}, {(z, true), a.neg, b.neg}}) E

/-- **Size of an ER refutation**: clauses written, one per line and three per extension. -/
def erSize {N : ℕ} : List (ERStep N) → ℕ
  | [] => 0
  | .line _ :: E => erSize E + 1
  | .ext _ _ _ :: E => erSize E + 3

/-! ### Measures of extension variables (Proposition 11(b))

In an ER refutation `E` on `N` variables, the variable `z` of a step `.ext z a b` is an
*extension variable*; every other variable is a *base variable*. Since `z` must be new, it is
defined at most once, and every variable read by a definition has its final meaning when it is
read. The three measures below are computed by running through the definitions in order. -/

/-- The base variables each variable depends on, after the steps `E` and starting from `c`: the
extension `z ↔ (a ∧ b)` gives `z` the union of the sets of the variables of `a` and `b`. -/
def extSupportFrom {N : ℕ} : List (ERStep N) → (Fin N → Finset (Fin N)) → Fin N → Finset (Fin N)
  | [], c => c
  | .line _ :: E, c => extSupportFrom E c
  | .ext z a b :: E, c => extSupportFrom E (Function.update c z (c a.1 ∪ c b.1))

/-- **The base variables a variable depends on**: a base variable depends on itself; an
extension variable on the base variables reached by unfolding its definition. -/
def extSupport {N : ℕ} (E : List (ERStep N)) : Fin N → Finset (Fin N) :=
  extSupportFrom E fun x => {x}

/-- The nesting depths after the steps `E`, starting from `δ`: the extension `z ↔ (a ∧ b)` gives
`z` the depth `1 + max (depth of a) (depth of b)`. -/
def extDepthFrom {N : ℕ} : List (ERStep N) → (Fin N → ℕ) → Fin N → ℕ
  | [], δ => δ
  | .line _ :: E, δ => extDepthFrom E δ
  | .ext z a b :: E, δ => extDepthFrom E (Function.update δ z (max (δ a.1) (δ b.1) + 1))

/-- **The nesting depth of a variable**: `0` for a base variable. -/
def extDepth {N : ℕ} (E : List (ERStep N)) : Fin N → ℕ := extDepthFrom E fun _ => 0

/-- The values of all variables after the steps `E`, starting from the assignment `u`: the
extension `z ↔ (a ∧ b)` sets `z` to the value of `a ∧ b`. -/
def extValueFrom {N : ℕ} : List (ERStep N) → (Fin N → Bool) → Fin N → Bool
  | [], u => u
  | .line _ :: E, u => extValueFrom E u
  | .ext z a b :: E, u =>
    extValueFrom E (Function.update u z ((u a.1 == a.2) && (u b.1 == b.2)))

/-- The assignment of `N ≥ n` variables that reads `v` on the first `n` variables and is false on
the others. -/
def padFalse {N : ℕ} (v : Fin n → Bool) : Fin N → Bool := fun x =>
  if hx : (x : ℕ) < n then v ⟨x, hx⟩ else false

/-- The indicator over `𝔽₂` of a set of literals: `1` at the assignments making all of them
true. -/
def litIndicator (s : Finset (Lit n)) (v : Fin n → Bool) : ZMod 2 :=
  if ∀ l ∈ s, v l.1 = l.2 then 1 else 0

/-- **`𝔽₂`-degree at most `d`**: `f` is an `𝔽₂`-linear combination of products of at most `d`
literals (equivalently, its multilinear polynomial over `𝔽₂` has degree at most `d`, since
`x̄ = 1 + x`). -/
def F2DegreeLE (d : ℕ) (f : (Fin n → Bool) → ZMod 2) : Prop :=
  f ∈ Submodule.span (ZMod 2) {g | ∃ s : Finset (Lit n), s.card ≤ d ∧ g = litIndicator s}

/-- **Every variable depends on at most `s` base variables.** For `s ≥ 1` this restricts the
extension variables only. -/
def ExtSupportAtMost {N : ℕ} (s : ℕ) (E : List (ERStep N)) : Prop :=
  ∀ x, (extSupport E x).card ≤ s

/-- **Every variable has nesting depth at most `k`.** -/
def ExtDepthAtMost {N : ℕ} (k : ℕ) (E : List (ERStep N)) : Prop := ∀ x, extDepth E x ≤ k

/-- **Every variable, as a function of the first `n` variables, has `𝔽₂`-degree at most `d`.**
The value of a variable at `v : Fin n → Bool` is computed from the assignment `padFalse v`
(the base variables outside the first `n` are set to false). For `d ≥ 1` this restricts the
extension variables only. -/
def ExtDegreeAtMost {N : ℕ} (d n : ℕ) (E : List (ERStep N)) : Prop :=
  ∀ x, F2DegreeLE d fun v : Fin n → Bool => if extValueFrom E (padFalse v) x then 1 else 0

end Redundancy
