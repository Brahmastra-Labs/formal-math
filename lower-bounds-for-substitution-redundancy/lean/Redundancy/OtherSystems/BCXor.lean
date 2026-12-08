import Redundancy.OtherSystems.BCClosure
import Redundancy.Deletion.DRATRepairTseitin
import Redundancy.Xor.Propagation.PRClosedSets
import Redundancy.OtherSystems.ResLin

/-!
# RAT over Res(⊕)

The system RAT over Res(⊕), its soundness, the reduction to the formula with criticality
constraints, and the size lower bound conditional on a degree lower bound. Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Blocked / RAT lines over resolution over parities

A line is a *linear clause*: dually an affine piece `A` of the cube,
cut out by parity equations, on which no model may lie. The base rules are those of Res(⊕)
(`XorStep`: axiom, semantic weakening, linear resolution). The new rule is a **one-literal
RAT / blocked line** (`RatStep`): the affine piece `A` may be added with a witness that moves
one variable `x` only, `v ↦ v[x := g (v x)]` (`litApp`; `g` constant is the RAT witness `x := c`,
`g = not` is the flip, i.e. the witness of a linear literal through `x`), when the corners of
`A` at which the moved corner

* is still in `A`,
* or falsifies a clause `Q` of `F`,
* or lies on an earlier line `D`,

are, for each of these events separately, either none or all on one available line (an earlier
line or an axiom). "Available line" replaces RUP: it is one semantic weakening away from the
refutation so far, so the check is charged to the Res(⊕) derivation. No new variables.

* **Step 1, the simulation** (`BCXorChecked.exists_xorChecked`,
  `BCXorRefutation.exists_xorRefutation`): a refutation with `S` lines gives a Res(⊕)
  refutation of `F ∪ critBoard F` with at most `3 · 2^M · S` lines, `M = max |nbhd F x|`. A
  RAT line is rederived by the decision tree on `nbhd F x` (`exists_split`): each leaf is a
  weakening of the witness line, of a clause line, or of a criticality axiom. No restriction
  is used.
* **Step 3, the lower bound** (`bcXor_size_lowerBound`): under `PangDegreeSize`, if `F ∪ critBoard
  F`
  has no `𝔽₂` polynomial calculus refutation of degree `D ≥ 32 max(w, M)` then every
  refutation in the combined system has `2^{D²/(c n)} ≤ 3 · 2^M · S`.

* `PangDegreeSize` is a named hypothesis in this file (discharged,
  `DegreeSize.pangDegreeSize_bcXor`, so the layered theorem of is unconditional): Corollary 1.3 of
  S. Pang, "A degree–size relation for resolution over polynomials", arXiv:2610.00837 (axioms
  that are disjunctions of at most `w` affine equations, `D ≥ 32 w`, size `exp(Ω(D²/n))`),
  transcribed for `XorRefutation` (semantic weakening) and `PCRefutes` on `litsPoly`
  generators. It is proved .
* The simulation costs `3 · 2^M`: the criticality constraint is not a clause, and Res(⊕) has
  to split on the neighbourhood. This is a constant on bounded-degree formulas (the layered
  model) and `n^{o(1)}` at degree `log n / log log n`.
-/

namespace Redundancy

namespace BCXor

open SolverCertificates Cnf XorRigidity Finset

variable {n : ℕ}

/-! ### One-variable moves and criticality -/

/-- **A one-literal witness**: move the variable `x` only, to a value that depends on its old
value. `g` constant is `x := c`, `g = not` is the flip. -/
def litApp (x : Fin n) (g : Bool → Bool) (v : Vertex n) : Vertex n :=
  Function.update v x (g (v x))

theorem litApp_eq_self {x : Fin n} {g : Bool → Bool} {v : Vertex n} (h : g (v x) = v x) :
    litApp x g v = v := by
  unfold litApp
  rw [h, Function.update_eq_self]

theorem litApp_eq_flip {x : Fin n} {g : Bool → Bool} {v : Vertex n} (h : g (v x) ≠ v x) :
    litApp x g v = Function.update v x (!v x) := by
  unfold litApp
  have : g (v x) = !v x := by
    cases hg : g (v x) <;> cases hv : v x <;> simp_all
  rw [this]

/-- **Flipping `x` at `v` falsifies a clause through `x`.** -/
def FlipHit (F : Finset (Pattern n)) (x : Fin n) (v : Vertex n) : Prop :=
  ∃ Q ∈ F, x ∈ Q.support ∧ Q.Covers (Function.update v x (!v x))

theorem covers_flip_congr {F : Finset (Pattern n)} {x : Fin n} {Q : Pattern n} (hQ : Q ∈ F)
    (hx : x ∈ Q.support) {v w : Vertex n} (h : ∀ i ∈ nbhd F x, w i = v i)
    (hc : Q.Covers (Function.update w x (!w x))) : Q.Covers (Function.update v x (!v x)) := by
  intro ib hib
  have h1 := hc ib hib
  have hi : ib.1 ∈ nbhd F x := support_subset_nbhd hQ hx (mem_support_of_fixed hib)
  have hxx := h x (mem_nbhd_self F x)
  have hii := h ib.1 hi
  by_cases hix : ib.1 = x
  · rw [hix, Function.update_self] at h1 ⊢
    rw [← hxx]
    exact h1
  · rw [Function.update_of_ne hix] at h1 ⊢
    rw [← hii]
    exact h1

/-- `FlipHit` depends only on the neighbourhood of `x`. -/
theorem flipHit_congr {F : Finset (Pattern n)} {x : Fin n} {v w : Vertex n}
    (h : ∀ i ∈ nbhd F x, w i = v i) (hw : FlipHit F x w) : FlipHit F x v := by
  obtain ⟨Q, hQ, hx, hc⟩ := hw
  exact ⟨Q, hQ, hx, covers_flip_congr hQ hx h hc⟩

theorem covers_onPat {z w : Vertex n} {S : Finset (Fin n)} :
    (onPat z S).Covers w ↔ ∀ i ∈ S, w i = z i := by
  constructor
  · intro h i hi
    exact h (i, z i) (mem_onPat.mpr ⟨hi, rfl⟩)
  · intro h ib hib
    obtain ⟨h1, h2⟩ := mem_onPat.mp hib
    rw [← h2]
    exact h _ h1

open Classical in
/-- **The criticality axioms**: the corners of the neighbourhood of `x` at which flipping `x`
falsifies no clause through `x`, as faces. Together with `F` this is the system of
`F' = F ∧ ⋀ₓ crit_x`. -/
noncomputable def critBoard (F : Finset (Pattern n)) : Finset (Pattern n) :=
  ((univ : Finset (Fin n × Vertex n)).filter fun xv => ¬ FlipHit F xv.1 xv.2).image
    fun xv => onPat xv.2 (nbhd F xv.1)

theorem mem_critBoard {F : Finset (Pattern n)} {P : Pattern n} :
    P ∈ critBoard F ↔ ∃ x v, ¬ FlipHit F x v ∧ P = onPat v (nbhd F x) := by
  classical
  unfold critBoard
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨x, v, h, rfl⟩
    exact ⟨x, v, h, rfl⟩
  · rintro ⟨x, v, h, rfl⟩
    exact ⟨x, v, h, rfl⟩

theorem width_le_of_mem_critBoard {F : Finset (Pattern n)} {M : ℕ}
    (hM : ∀ x, (nbhd F x).card ≤ M) {P : Pattern n} (hP : P ∈ critBoard F) : P.width ≤ M := by
  obtain ⟨x, v, -, rfl⟩ := mem_critBoard.mp hP
  rw [width_onPat]
  exact hM x

/-! ### The combined system -/

/-- An available line: an earlier line or an axiom. -/
def Avail (F : Finset (Pattern n)) (earlier : List (XorLine n)) (B : XorLine n) : Prop :=
  B ∈ earlier ∨ ∃ P ∈ F, B = P.toXorLine

/-- **The check that replaces RUP**: the event `S` is empty, or lies on one available line
(one semantic weakening away from the refutation so far). -/
def Cov (F : Finset (Pattern n)) (earlier : List (XorLine n)) (S : Vertex n → Prop) : Prop :=
  (∀ v, ¬ S v) ∨ ∃ B, Avail F earlier B ∧ ∀ v, S v → B.Sol v

/-- **A one-literal RAT / blocked line over linear clauses.** The affine piece `A` may be
added with the witness `v ↦ v[x := g (v x)]` when the moved corner leaves `A`, falsifies no
clause and lies on no earlier line, each up to one available line. -/
def RatStep (F : Finset (Pattern n)) (earlier : List (XorLine n)) (A : XorLine n) : Prop :=
  ∃ (x : Fin n) (g : Bool → Bool),
    Cov F earlier (fun v => A.Sol v ∧ A.Sol (litApp x g v)) ∧
    (∀ Q ∈ F, Cov F earlier (fun v => A.Sol v ∧ Q.Covers (litApp x g v))) ∧
    ∀ D ∈ earlier, Cov F earlier (fun v => A.Sol v ∧ D.Sol (litApp x g v))

/-- **BC⁻ / RAT⁻ over Res(⊕)**: a list of linear clauses, newest first, each a Res(⊕) step or
a one-literal RAT line from the lines after it. -/
inductive BCXorChecked (F : Finset (Pattern n)) : List (XorLine n) → Prop where
  | nil : BCXorChecked F []
  | step {A : XorLine n} {L : List (XorLine n)} : XorStep F L A → BCXorChecked F L →
      BCXorChecked F (A :: L)
  | rat {A : XorLine n} {L : List (XorLine n)} : RatStep F L A → BCXorChecked F L →
      BCXorChecked F (A :: L)

/-- A refutation: a checked list with the empty line. Its size is its length. -/
def BCXorRefutation (F : Finset (Pattern n)) (L : List (XorLine n)) : Prop :=
  BCXorChecked F L ∧ [] ∈ L

/-! ### The simulation by Res(⊕) on `F ∪ critBoard F` -/

theorem xorStep_mono {F G : Finset (Pattern n)} {L L' : List (XorLine n)} {A : XorLine n}
    (h : XorStep F L A) (hF : F ⊆ G) (hL : ∀ B ∈ L, B ∈ L') : XorStep G L' A := by
  rcases h with ⟨P, hP, h⟩ | ⟨A₀, hA₀, h⟩ | ⟨e, A₀, hA₀, A₁, hA₁, h⟩
  · exact Or.inl ⟨P, hF hP, h⟩
  · exact Or.inr (Or.inl ⟨A₀, hL _ hA₀, h⟩)
  · exact Or.inr (Or.inr ⟨e, A₀, hL _ hA₀, A₁, hL _ hA₁, h⟩)

theorem flip_unit_false (u : Fin n) : (XorEq.unit u false).flip = XorEq.unit u true := by
  simp [XorEq.flip, XorEq.unit, bitVal]

/-- **The decision tree on a list of variables.** If on every leaf `A` lies on one available
line, then `A` has a Res(⊕) derivation of fewer than `3 · 2^{|us|}` lines over the list. -/
theorem exists_split {G : Finset (Pattern n)} :
    ∀ (us : List (Fin n)) {L : List (XorLine n)}, XorChecked G L → ∀ A : XorLine n,
      (∀ τ : Vertex n, ∃ B, Avail G L B ∧ ∀ v, A.Sol v → (∀ u ∈ us, v u = τ u) → B.Sol v) →
      ∃ L' : List (XorLine n), XorChecked G (L' ++ L) ∧ A ∈ L' ++ L ∧
        L'.length + 1 ≤ 3 * 2 ^ us.length := by
  intro us
  induction us with
  | nil =>
    intro L hL A h
    obtain ⟨B, hB, hcov⟩ := h fun _ => false
    have hw : ∀ v, A.Sol v → B.Sol v := fun v hv => hcov v hv (by simp)
    rcases hB with hB | ⟨P, hP, rfl⟩
    · exact ⟨[A], .cons (Or.inr (Or.inl ⟨B, hB, hw⟩)) hL, by simp, by simp⟩
    · refine ⟨[A, P.toXorLine], ?_, by simp, by simp⟩
      exact .cons (Or.inr (Or.inl ⟨_, List.mem_cons_self, hw⟩))
        (.cons (Or.inl ⟨P, hP, rfl⟩) hL)
  | cons u us ih =>
    intro L hL A h
    have hsub : ∀ (b : Bool) {L₀ : List (XorLine n)}, (∀ B ∈ L, B ∈ L₀) → ∀ τ : Vertex n,
        ∃ B, Avail G L₀ B ∧ ∀ v, XorLine.Sol (XorEq.unit u b :: A) v → (∀ w ∈ us, v w = τ w) →
          B.Sol v := by
      intro b L₀ hL₀ τ
      obtain ⟨B, hB, hcov⟩ := h (Function.update τ u b)
      refine ⟨B, hB.imp (hL₀ B) id, fun v hv hτ => hcov v ((XorLine.sol_cons _ _ _).mp hv).2 ?_⟩
      intro w hw
      have hvu : v u = b := (XorEq.unit_holds_iff u b v).mp ((XorLine.sol_cons _ _ _).mp hv).1
      by_cases hwu : w = u
      · rw [hwu, Function.update_self, hvu]
      · rw [Function.update_of_ne hwu]
        rcases List.mem_cons.mp hw with h' | h'
        · exact absurd h' hwu
        · exact hτ w h'
    obtain ⟨L₀, hc₀, hm₀, hl₀⟩ := ih hL (XorEq.unit u false :: A) (hsub false fun _ hB => hB)
    obtain ⟨L₁, hc₁, hm₁, hl₁⟩ := ih hc₀ (XorEq.unit u true :: A)
      (hsub true fun _ hB => List.mem_append_right _ hB)
    refine ⟨A :: (L₁ ++ L₀), ?_, by simp, ?_⟩
    · have e : (A :: (L₁ ++ L₀)) ++ L = A :: (L₁ ++ (L₀ ++ L)) := by simp
      rw [e]
      refine .cons (Or.inr (Or.inr ⟨XorEq.unit u false, _, List.mem_append_right _ hm₀, _, hm₁,
        List.mem_cons_self, ?_, ?_, ?_⟩)) hc₁
      · rw [flip_unit_false]
        exact List.mem_cons_self
      · intro f hf
        rcases List.mem_cons.mp hf with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
      · intro f hf
        rw [flip_unit_false]
        rcases List.mem_cons.mp hf with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
    · simp only [List.length_cons, List.length_append, pow_succ]
      omega

theorem Cov.avail {F G : Finset (Pattern n)} {L L' : List (XorLine n)} {S : Vertex n → Prop}
    (hc : Cov F L S) (hF : F ⊆ G) (hL : ∀ B ∈ L, B ∈ L') {P₀ : Pattern n} (hP₀ : P₀ ∈ G) :
    ∃ B, Avail G L' B ∧ ∀ v, S v → B.Sol v := by
  rcases hc with h | ⟨B, hB, h⟩
  · exact ⟨P₀.toXorLine, Or.inr ⟨P₀, hP₀, rfl⟩, fun v hv => absurd hv (h v)⟩
  · refine ⟨B, ?_, h⟩
    rcases hB with hB | ⟨P, hP, rfl⟩
    · exact Or.inl (hL B hB)
    · exact Or.inr ⟨P, hF hP, rfl⟩

/-- **Step 1: Res(⊕) on `F'` simulates the combined system.** A checked list of `S` lines
gives a Res(⊕) list on `F ∪ critBoard F` with the same lines and at most `3 · 2^M · S` lines,
`M` a bound on the neighbourhoods. -/
theorem BCXorChecked.exists_xorChecked {F : Finset (Pattern n)} {M : ℕ}
    (hM : ∀ x, (nbhd F x).card ≤ M) {L : List (XorLine n)} (h : BCXorChecked F L) :
    ∃ L' : List (XorLine n), XorChecked (F ∪ critBoard F) L' ∧
      L'.length ≤ 3 * 2 ^ M * L.length ∧ ∀ A ∈ L, A ∈ L' := by
  have hpos : 1 ≤ 3 * 2 ^ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @step A L hs _ ih =>
    obtain ⟨L', hc, hlen, hmem⟩ := ih
    refine ⟨A :: L', .cons (xorStep_mono hs subset_union_left hmem) hc, ?_, ?_⟩
    · simp only [List.length_cons]
      nlinarith
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem B hB)
  | @rat A L hr _ ih =>
    obtain ⟨L', hc, hlen, hmem⟩ := ih
    obtain ⟨x, g, hself, hcl, -⟩ := hr
    set G := F ∪ critBoard F with hG
    -- some axiom of `G`
    obtain ⟨P₀, hP₀⟩ : ∃ P₀, P₀ ∈ G := by
      by_cases h0 : FlipHit F x fun _ => false
      · obtain ⟨Q, hQ, -⟩ := h0
        exact ⟨Q, mem_union_left _ hQ⟩
      · exact ⟨_, mem_union_right _ (mem_critBoard.mpr ⟨x, _, h0, rfl⟩)⟩
    have hleaf : ∀ τ : Vertex n, ∃ B, Avail G L' B ∧
        ∀ v, A.Sol v → (∀ u ∈ (nbhd F x).toList, v u = τ u) → B.Sol v := by
      intro τ
      by_cases hg : g (τ x) = τ x
      · obtain ⟨B, hB, hcov⟩ := hself.avail (G := G) subset_union_left hmem hP₀
        refine ⟨B, hB, fun v hv hτ => hcov v ⟨hv, ?_⟩⟩
        have hvx : v x = τ x := hτ x (mem_toList.mpr (mem_nbhd_self F x))
        rw [litApp_eq_self (by rw [hvx]; exact hg)]
        exact hv
      · by_cases hq : FlipHit F x τ
        · obtain ⟨Q, hQ, hxQ, hcQ⟩ := hq
          obtain ⟨B, hB, hcov⟩ := (hcl Q hQ).avail (G := G) subset_union_left hmem hP₀
          refine ⟨B, hB, fun v hv hτ => hcov v ⟨hv, ?_⟩⟩
          have hvx : v x = τ x := hτ x (mem_toList.mpr (mem_nbhd_self F x))
          rw [litApp_eq_flip (by rw [hvx]; exact hg)]
          exact covers_flip_congr hQ hxQ (fun i hi => (hτ i (mem_toList.mpr hi)).symm) hcQ
        · refine ⟨(onPat τ (nbhd F x)).toXorLine,
            Or.inr ⟨_, mem_union_right _ (mem_critBoard.mpr ⟨x, τ, hq, rfl⟩), rfl⟩,
            fun v _ hτ => ?_⟩
          rw [Pattern.sol_toXorLine]
          exact covers_onPat.mpr fun i hi => hτ i (mem_toList.mpr hi)
    obtain ⟨L'', hc'', hm'', hl''⟩ := exists_split (nbhd F x).toList hc A hleaf
    have hpow : 2 ^ (nbhd F x).toList.length ≤ 2 ^ M := by
      rw [length_toList]
      exact Nat.pow_le_pow_right (by norm_num) (hM x)
    refine ⟨L'' ++ L', hc'', ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      nlinarith
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact hm''
      · exact List.mem_append_right _ (hmem B hB)

/-- **Step 1 for refutations.** -/
theorem BCXorRefutation.exists_xorRefutation {F : Finset (Pattern n)} {M : ℕ}
    (hM : ∀ x, (nbhd F x).card ≤ M) {L : List (XorLine n)} (h : BCXorRefutation F L) :
    ∃ L' : List (XorLine n), XorRefutation (F ∪ critBoard F) L' ∧
      L'.length ≤ 3 * 2 ^ M * L.length := by
  obtain ⟨L', hc, hlen, hmem⟩ := h.1.exists_xorChecked hM
  exact ⟨L', ⟨hc, hmem [] h.2⟩, hlen⟩

/-! ### The lower bound under Pang's degree–size relation -/

/-- **Pang's degree–size relation for Res(⊕)** (arXiv:2610.00837, Corollary 1.3), as a named
hypothesis: axioms of width at most `w`, no `𝔽₂` polynomial calculus refutation of degree
`D ≥ 32 w`, then every Res(⊕) refutation has `2^{D² / (c n)}` lines, `c` absolute. -/
def PangDegreeSize : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (G : Finset (Pattern n)) (w D : ℕ) (L : List (XorLine n)),
    (∀ P ∈ G, P.width ≤ w) → 32 * w ≤ D →
    ¬ PolyCalc.PCRefutes (fun Q : G => DRATNonlin.litsPoly (ZMod 2) Q.1.fixed) D →
    XorRefutation G L → 2 ^ (D ^ 2 / (c * n)) ≤ L.length

/-- **Step 3: the size lower bound for BC⁻ / RAT⁻ over Res(⊕)**, conditional on Pang's relation and
on a degree lower bound for `F ∪ critBoard F` over `𝔽₂` (Step 2, a hypothesis here). -/
theorem bcXor_size_lowerBound (hPang : PangDegreeSize) :
    ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (F : Finset (Pattern n)) (w M D : ℕ) (L : List (XorLine n)),
      (∀ P ∈ F, P.width ≤ w) → (∀ x, (nbhd F x).card ≤ M) → 32 * max w M ≤ D →
      ¬ PolyCalc.PCRefutes
        (fun Q : (F ∪ critBoard F : Finset (Pattern n)) =>
          DRATNonlin.litsPoly (ZMod 2) Q.1.fixed) D →
      BCXorRefutation F L → 2 ^ (D ^ 2 / (c * n)) ≤ 3 * 2 ^ M * L.length := by
  obtain ⟨c, hc, hP⟩ := hPang
  refine ⟨c, hc, fun n F w M D L hw hM hD hpc href => ?_⟩
  obtain ⟨L', hL', hlen⟩ := href.exists_xorRefutation hM
  refine (hP n (F ∪ critBoard F) (max w M) D L' (fun P hP' => ?_) hD hpc hL').trans hlen
  rcases mem_union.mp hP' with h | h
  · exact (hw P h).trans (le_max_left _ _)
  · exact (width_le_of_mem_critBoard hM h).trans (le_max_right _ _)

end BCXor

end Redundancy
