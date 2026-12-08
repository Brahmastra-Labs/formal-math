import Redundancy.OtherSystems.ResPCSimulation

/-!
# A size lower bound for DRAT⁻ with low-degree repair maps

DRAT⁻ with a repair map of degree `d > 1` over `𝔽₂` needs exponential size, with unrestricted
deletion and width. A restricted class; the class itself is not discussed in the paper.
-/

/-! ## DRAT⁻ with a repair map of degree `d` is `Res(PC_d)`

replays a DRAT⁻ derivation whose repair map `Φ` is affine in dag-like
Res(⊕): the face `P` of the current family is read as the line "`Φ v ∈ P`", i.e. the
equations `Φ_i(v) = b`, `(i, b) ∈ P`. When the coordinates of `Φ` have `𝔽₂`-degree `≤ d` these
equations have degree `≤ d`, and the same replay runs in `Res(PC_d)`, with *syntactic*
rules (the semantic weakening of Res(⊕) is not available for `d > 1`):

* a sieve step is one resolution or one weakening; a RUP check is at most `n + 1` lines;
* erasure and a `reset` of unread variables cost nothing (the lines are literally equal);
* a RAT line `A` on `x := c`: put `h = Φ_x + Φ'_x` (degree `≤ d`; `h = [Φ ∈ A]`). For a face
  `P`, the line `h ∨ P'` (not fired) is a linear weakening of `P` (since `Φ_x = Φ'_x + h`), the
  line `(1 + h) ∨ P'` (fired) is the RAT check of `P` weakened by `ℓ = (1 + h) ℓ` for the
  literals `ℓ` of `A` (degree `d`), and one resolution on `h` gives `P'`. Cost `≤ n + 4` per
  face.

**The system.** `DelCert d e base G Φ t`: DRAT⁻ (sieve steps, RUP lines, RAT lines,
unrestricted erasure, *no width bound*) with a repair map of degree `≤ d` and certified firing
at RAT lines. `DelDegRAT d w`: the same with RAT lines of width `≤ w` instead of the
certificate; it is in `DelCert d (d w)` (`delCert_of_delDegRAT`) and contains
`DelDeg (ZMod 2) d W` for `w = W` (`delDegRAT_of_delDeg`).

**Results.** -/

namespace Redundancy

namespace DRATDeg

open Finset SolverCertificates DRATNonlin Cnf DegreeSize

variable {n : ℕ}

/-! ### Literals read through the repair map -/

/-- **The failure indicator of the literal `Φ_i = b`**: `Φ_i + b`, zero exactly where it holds. -/
def litF (Φ : Vertex n → Vertex n) (ib : Fin n × Bool) : Vertex n → ZMod 2 :=
  fun v => bitVal (Φ v ib.1) + bitVal ib.2

/-- **The line of a set of literals read through `Φ`.** -/
noncomputable def litL (Φ : Vertex n → Vertex n) (s : Finset (Fin n × Bool)) : PLine n :=
  s.toList.map (litF Φ)

theorem mem_litL {Φ : Vertex n → Vertex n} {s : Finset (Fin n × Bool)} {g : Vertex n → ZMod 2} :
    g ∈ litL Φ s ↔ ∃ ib ∈ s, litF Φ ib = g := by
  simp [litL, List.mem_map, Finset.mem_toList]

theorem zmod2_bit_not : ∀ (a : ZMod 2) (b : Bool), a + bitVal b = 1 + (a + bitVal (!b)) := by
  intro a b
  cases b <;> revert a <;> decide

/-! ### Building checked lists -/

section Build

variable {d E : ℕ} {F : Finset (Pattern n)}

theorem _root_.Redundancy.DegreeSize.PChecked.weak {L : List (PLine n)} (hL : PChecked d E F L)
    {A₀ A : PLine n}
    (hA₀ : A₀ ∈ L) (hw : ∀ g ∈ A₀, g ∈ errSpan A E) (hA : ∀ g ∈ A, DegLE (ZMod 2) d g) :
    PChecked d E F (A :: L) :=
  .cons hA (Or.inr (Or.inr (Or.inl ⟨A₀, hA₀, hw⟩))) hL

theorem _root_.Redundancy.DegreeSize.PChecked.res {L : List (PLine n)} (hL : PChecked d E F L)
    {A A₀ A₁ : PLine n}
    {u : Vertex n → ZMod 2} (hu : DegLE (ZMod 2) d u) (hA₀ : A₀ ∈ L) (hA₁ : A₁ ∈ L)
    (h₀ : ∀ g ∈ A₀, g = u ∨ g ∈ A) (h₁ : ∀ g ∈ A₁, g = 1 + u ∨ g ∈ A)
    (hA : ∀ g ∈ A, DegLE (ZMod 2) d g) : PChecked d E F (A :: L) :=
  .cons hA (Or.inr (Or.inr (Or.inr ⟨u, hu, A₀, hA₀, A₁, hA₁, h₀, h₁⟩))) hL

end Build

/-! ### The sieve and RUP steps -/

/-! ### The RAT step -/

/-! ### The system and the replay -/

theorem hfun_unit_eq_litF (ib : Fin n × Bool) :
    hfun (XorEq.unit ib.1 ib.2) = litF (id : Vertex n → Vertex n) ib := by
  funext v
  simp only [hfun, XorEq.unit, litF, id]
  rw [sum_single_mul_bitVal]

theorem toXorLine_map_hfun (Q : Pattern n) : Q.toXorLine.map hfun = litL id Q.fixed := by
  unfold Pattern.toXorLine litL
  rw [List.map_map]
  refine List.map_congr_left fun ib _ => ?_
  exact hfun_unit_eq_litF ib

theorem pChecked_axioms {d E : ℕ} (hd : 1 ≤ d) (F : Finset (Pattern n)) :
    ∀ l : List (Pattern n), (∀ P ∈ l, P ∈ F) →
      PChecked d E F (l.map fun Q => Q.toXorLine.map hfun) := by
  intro l
  induction l with
  | nil => exact fun _ => .nil
  | cons P l ih =>
    intro h
    refine .cons (fun g hg => ?_) (Or.inl ⟨P, h P (by simp), rfl⟩)
      (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
    exact (degLE_hfun e).mono hd

/-! ### RAT lines of bounded width -/

open Classical in
/-- The falsity indicator of a line is the product of `1 + g`. -/
theorem prod_one_add (l : PLine n) (v : Vertex n) :
    (l.map fun g : Vertex n → ZMod 2 => (1 + g : Vertex n → ZMod 2)).prod v =
      if PLine.Sol l v then 1 else 0 := by
  induction l with
  | nil => simp [PLine.Sol]
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih, Pi.add_apply, Pi.one_apply]
    by_cases hg : g v = 0
    · have : PLine.Sol (g :: l) v ↔ PLine.Sol l v := by
        constructor
        · exact fun h g' hg' => h g' (List.mem_cons_of_mem _ hg')
        · intro h g' hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          exacts [hg, h g' hg']
      by_cases hl : PLine.Sol l v
      · rw [if_pos (this.mpr hl), if_pos hl, hg, add_zero, one_mul]
      · rw [if_neg (fun h => hl (this.mp h)), if_neg hl, hg, add_zero, one_mul]
    · have h1 : 1 + g v = 0 := zmod2_one_add_eq_zero _ hg
      have : ¬ PLine.Sol (g :: l) v := fun h => hg (h g List.mem_cons_self)
      rw [h1, zero_mul, if_neg this]

theorem degLE_prod_one_add {d : ℕ} (l : PLine n) (hl : ∀ g ∈ l, DegLE (ZMod 2) d g) :
    DegLE (ZMod 2) (d * l.length) (l.map fun g => 1 + g).prod := by
  induction l with
  | nil => simpa using degLE_one (K := ZMod 2) (n := n) 0
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    have := ((degLE_one d).add (hl g List.mem_cons_self)).mul
      (ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
    exact this.mono (by ring_nf; omega)

/-- **The falsity indicator is `1` plus a combination with multipliers of degree `d |l|`.** -/
theorem one_add_prod_mem_errSpanR {d : ℕ} (l : PLine n) (hl : ∀ g ∈ l, DegLE (ZMod 2) d g) :
    1 + (l.map fun g => 1 + g).prod ∈ errSpan l (d * l.length) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [f2_add_self]
    exact Submodule.zero_mem _
  | cons g l ih =>
    have hl' : ∀ g' ∈ l, DegLE (ZMod 2) d g' := fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
    simp only [List.map_cons, List.prod_cons]
    have e1 : 1 + (1 + g) * (l.map fun g => 1 + g).prod =
        (1 + (l.map fun g => 1 + g).prod) + (l.map fun g => 1 + g).prod * g := by ring
    rw [e1]
    refine Submodule.add_mem _ ?_ ?_
    · have hle : errSpan l (d * l.length) ≤ errSpan (g :: l) (d * (g :: l).length) := by
        refine Submodule.span_mono fun x hx => ?_
        obtain ⟨g', hg', U, hU, rfl⟩ := hx
        refine ⟨g', List.mem_cons_of_mem _ hg', U, hU.mono ?_, rfl⟩
        simp only [List.length_cons]
        nlinarith
      exact hle (ih hl')
    · refine Submodule.subset_span ⟨g, List.mem_cons_self, _, ?_, rfl⟩
      refine (degLE_prod_one_add l hl').mono ?_
      simp only [List.length_cons]
      nlinarith

/-! ### The size lower bounds -/

/-! ### Degree one: the certificate is free (affine duality) -/

end DRATDeg

end Redundancy
