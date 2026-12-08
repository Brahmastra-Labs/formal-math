import Redundancy.Deletion.DRATGlobal
import Redundancy.InPlace.Defs
import Redundancy.Deletion.XorEasyWithDeletion

/-!
# Gaussian elimination in place

Gaussian elimination of an odd dependency of 3-XOR equations as an in-place extended resolution run
with reused names. Serves Theorem 6.
-/

/-! ## Gaussian elimination as a row of reused names

Let `V` be a set of `p` variables listed as `v₀, …, v_{p−1}`, and let the
running sum of the equations absorbed so far be `⊕_{x ∈ Σ} x = ρ`. The sum is kept as a *row*
of `p + 1` names `t₀, …, t_p` (variables of `X`, disjoint from `V`) carrying the faces of the XOR
constraints

* `t₀ = 0`,
* `t_{j+1} = t_j ⊕ [v_j ∈ Σ] v_j` for `j < p` (a *link*, width at most `3`),
* `t_p = ρ` (the *head*).

Absorbing an equation `⊕_{x ∈ E} x = a` (`E ⊆ V`, `|E| ≤ 3`) builds the next row
`t'₀, …, t'_p` for `Σ ∆ E` by a sweep that keeps the relation
`t'_j ⊕ t_j ⊕ ⊕_{x ∈ E, x = v_i, i < j} x = 0`: at step `j` the relation is summed with the old
link `j`, every face reading `t_j` is erased (so `t_j` is free again), `t'_{j+1}` is defined in
its place (blocked faces, `ERLive.define`), and the new link is summed in. At the end the
relation, the equation and the head give the new head `t'_p = ρ ⊕ a`, and `t_p` is freed. The
new row is the old one shifted by one name (`t'_{j+1} = t_j`), plus one fresh name, so
`p + 2` names suffice for the whole run. Every sum is a small XOR sum, written by resolution on
at most `7` variables (`Reach.implied`, a local completeness of resolution).

* `Reach X base G B`: an `ERLive X` run from `base` to `G` with `k` steps and `k + |G| ≤ B`
  (erasing is then free in the budget).
* `XorIn G S c`: every corner with parity `≠ c` on `S` lies under a face of `G` reading only
  `S` (the family contains the XOR constraint `⊕ S = c`).
* `Reach.implied`, `Reach.xorSum`, `Reach.defLink`, `Reach.restrict`: the moves. -/

namespace Redundancy

namespace DRATXor

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER DelEasy

open scoped symmDiff

variable {n : ℕ}

/-! ### Budgeted runs -/

/-- **A budgeted `ERLive` run**: `k` steps from `base` to `G` with `k + |G| ≤ B`. -/
def Reach (X : Finset (Fin n)) (base G : Finset (Pattern n)) (B : ℕ) : Prop :=
  ∃ k, ERLive X base G k ∧ k + G.card ≤ B

section Reach

variable {X : Finset (Fin n)} {base G H : Finset (Pattern n)} {B B' : ℕ}

theorem Reach.mono (h : Reach X base G B) (hB : B ≤ B') : Reach X base G B' :=
  let ⟨k, hk, hb⟩ := h
  ⟨k, hk, hb.trans hB⟩

theorem Reach.start : Reach X base base base.card := ⟨0, .start, by simp⟩

theorem Reach.sieve {A : Pattern n} (h : Reach X base G B) (hs : FamilySieveStep G A) :
    Reach X base (insert A G) (B + 2) := by
  obtain ⟨k, hk, hb⟩ := h
  exact ⟨k + 1, .sieve hk hs, by have := card_insert_le A G; omega⟩

theorem Reach.sieve_many (h : Reach X base G B) :
    ∀ Fs : Finset (Pattern n), (∀ A ∈ Fs, FamilySieveStep G A) →
      Reach X base (G ∪ Fs) (B + 2 * Fs.card) := by
  intro Fs
  induction Fs using Finset.induction_on with
  | empty => intro _; simpa using h
  | @insert A Fs hA ih =>
    intro hstep
    have h1 := (ih fun Q hQ => hstep Q (mem_insert_of_mem hQ)).sieve
      (familySieveStep_mono subset_union_left (hstep A (mem_insert_self _ _)))
    rw [union_insert, card_insert_of_notMem hA]
    exact h1.mono (by omega)

end Reach

/-! ### XOR constraints in a family -/

/-- **The family contains the XOR constraint `⊕ S = c`**: every corner of parity `≠ c` on `S`
lies under a face of `G` that reads only variables of `S`. -/
def XorIn (G : Finset (Pattern n)) (S : Finset (Fin n)) (c : Bool) : Prop :=
  ∀ w : Vertex n, xpar S w ≠ c → ∃ P ∈ G, P.support ⊆ S ∧ P.Covers w

section XorIn

variable {G H : Finset (Pattern n)} {S : Finset (Fin n)} {c : Bool}

theorem XorIn.mono (h : XorIn G S c) (hGH : G ⊆ H) : XorIn H S c := fun w hw =>
  let ⟨P, hP, hs, hc⟩ := h w hw
  ⟨P, hGH hP, hs, hc⟩

/-- The constraint `⊕ ∅ = 1` is the empty face. -/
theorem XorIn.empty_mem (h : XorIn G ∅ true) : Pattern.empty n ∈ G := by
  obtain ⟨P, hP, hs, -⟩ := h (fun _ => false) (by simp)
  have hP0 : P = Pattern.empty n := pattern_eq_of_fixed (by
    ext ⟨x, b⟩
    simp only [Pattern.empty, Finset.notMem_empty, iff_false]
    intro hx
    exact Finset.notMem_empty x (hs ((P.mem_support_iff x).mpr ⟨b, hx⟩)))
  exact hP0 ▸ hP

end XorIn

theorem slice_covers_self (T : Finset (Fin n)) (w : Vertex n) : (Pattern.slice T w).Covers w :=
  (Pattern.slice_covers_iff _ _ _).mpr fun _ _ => rfl

theorem le_slice {P : Pattern n} {W : Finset (Fin n)} {w : Vertex n} (hW : P.support ⊆ W)
    (hc : P.Covers w) : P.Le (Pattern.slice W w) := by
  intro ib hib
  obtain ⟨x, b⟩ := ib
  have hx : x ∈ P.support := (P.mem_support_iff x).mpr ⟨b, hib⟩
  exact (Pattern.mem_slice_fixed _ _ _ _).mpr ⟨hW hx, hc _ hib⟩

theorem xpar_singleton (x : Fin n) (w : Vertex n) : xpar {x} w = w x := by
  rw [show ({x} : Finset (Fin n)) = insert x ∅ from rfl, xpar_insert (Finset.notMem_empty _),
    xpar_empty, Bool.xor_false]

theorem xpar_pair {a b : Fin n} (hab : a ≠ b) (w : Vertex n) : xpar {a, b} w = (w a ^^ w b) := by
  rw [xpar_insert (by simpa using hab), xpar_singleton]

theorem xpar_triple {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : Vertex n) :
    xpar {a, b, c} w = (w a ^^ (w b ^^ w c)) := by
  rw [xpar_insert (by simp [hab, hac]), xpar_pair hbc]

/-! ### The moves -/

section Moves

variable {X : Finset (Fin n)} {base G : Finset (Pattern n)} {B : ℕ}

/-- **Local completeness of resolution.** If every corner with the property `good` (which
depends only on the variables of `T ⊆ W`) lies under a face of `G` reading only variables of `W`,
then the faces on `T` of all good corners can be written by sieve steps, at a budget of
`2 (|W| + 1) 2^{|W|}`; the faces added on the way read only variables of `W`. -/
theorem Reach.implied (h : Reach X base G B) {W T : Finset (Fin n)} (hTW : T ⊆ W)
    (good : Vertex n → Prop) [DecidablePred good]
    (hgood : ∀ w w', (∀ x ∈ T, w x = w' x) → good w → good w')
    (hcov : ∀ w, good w → ∃ P ∈ G, P.support ⊆ W ∧ P.Covers w) :
    ∃ G', G ⊆ G' ∧ Reach X base G' (B + 2 * ((W.card + 1) * 2 ^ W.card)) ∧
      (∀ P ∈ G', P ∉ G → P.support ⊆ W) ∧ ∀ w, good w → Pattern.slice T w ∈ G' := by
  let lay : Finset (Fin n) → Finset (Pattern n) := fun R =>
    (univ.filter good).image (Pattern.slice (W \ R))
  have hlay : ∀ R, (lay R).card ≤ 2 ^ W.card := fun R =>
    (card_image_slice_le _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (card_le_card sdiff_subset))
  have hsupp : ∀ R, ∀ P ∈ lay R, P.support ⊆ W := by
    intro R P hP
    obtain ⟨w, -, rfl⟩ := mem_image.mp hP
    rw [Pattern.slice_support]
    exact sdiff_subset
  have key : ∀ R : Finset (Fin n), R ⊆ W \ T → ∃ G', G ⊆ G' ∧
      Reach X base G' (B + 2 * ((R.card + 1) * 2 ^ W.card)) ∧
      (∀ P ∈ G', P ∉ G → P.support ⊆ W) ∧ lay R ⊆ G' := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨G ∪ lay ∅, subset_union_left, (h.sieve_many _ ?_).mono ?_, ?_, subset_union_right⟩
      · intro A hA
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hA
        obtain ⟨P, hP, hPW, hPc⟩ := hcov w (mem_filter.mp hw).2
        exact Or.inl ⟨P, hP, by rw [sdiff_empty]; exact le_slice hPW hPc⟩
      · have := hlay ∅
        simp only [card_empty, zero_add, one_mul]
        omega
      · intro P hP hPG
        rcases mem_union.mp hP with h1 | h1
        · exact absurd h1 hPG
        · exact hsupp ∅ P h1
    | @insert x R hx ih =>
      intro hR
      have hxT : x ∉ T := (mem_sdiff.mp (hR (mem_insert_self _ _))).2
      obtain ⟨G₁, hG₁, hr₁, hs₁, hl₁⟩ := ih ((subset_insert _ _).trans hR)
      have hstep : ∀ A ∈ lay (insert x R), FamilySieveStep G₁ A := by
        intro A hA
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hA
        have hmem : ∀ b : Bool, Pattern.slice (W \ R) (Function.update w x b) ∈ G₁ := by
          intro b
          refine hl₁ (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)
          refine hgood w _ (fun y hy => ?_) (mem_filter.mp hw).2
          have hyx : y ≠ x := fun h => hxT (h ▸ hy)
          rw [Function.update_of_ne hyx]
        have hcov' : ∀ (b : Bool) (v : Vertex n),
            (Pattern.slice (W \ insert x R) w).Covers v ∧ v x = b →
              (Pattern.slice (W \ R) (Function.update w x b)).Covers v := by
          rintro b v ⟨hv, hvx⟩
          rw [Pattern.slice_covers_iff] at hv ⊢
          intro i hi
          by_cases hix : i = x
          · subst hix; simp [hvx]
          · rw [Function.update_of_ne hix]
            exact hv i (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, fun h => by
              rcases mem_insert.mp h with h | h
              · exact hix h
              · exact (mem_sdiff.mp hi).2 h⟩)
        exact Or.inr ⟨x, _, hmem false, _, hmem true, hcov' false, hcov' true⟩
      refine ⟨G₁ ∪ lay (insert x R), hG₁.trans subset_union_left,
        (hr₁.sieve_many _ hstep).mono ?_, ?_, subset_union_right⟩
      · have := hlay (insert x R)
        rw [card_insert_of_notMem hx]
        have e : (R.card + 1 + 1) * 2 ^ W.card = (R.card + 1) * 2 ^ W.card + 2 ^ W.card := by
          ring
        omega
      · intro P hP hPG
        rcases mem_union.mp hP with h1 | h1
        · exact hs₁ P h1 hPG
        · exact hsupp _ P h1
  obtain ⟨G', h1, h2, h3, h4⟩ := key (W \ T) subset_rfl
  refine ⟨G', h1, h2.mono ?_, h3, fun w hw => ?_⟩
  · have : (W \ T).card ≤ W.card := card_le_card sdiff_subset
    have := Nat.mul_le_mul_right (2 ^ W.card) (show (W \ T).card + 1 ≤ W.card + 1 by omega)
    omega
  · have := h4 (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩)
    rwa [Finset.sdiff_sdiff_eq_self hTW] at this

/-- **The sum of two XOR constraints**, written on at most `7` variables. -/
theorem Reach.xorSum (h : Reach X base G B) {S S' W : Finset (Fin n)} {c c' : Bool}
    (h1 : XorIn G S c) (h2 : XorIn G S' c') (hW : S ∪ S' ⊆ W) (hW7 : W.card ≤ 7) :
    ∃ G', G ⊆ G' ∧ Reach X base G' (B + 2048) ∧ (∀ P ∈ G', P ∉ G → P.support ⊆ W) ∧
      XorIn G' (S ∆ S') (c ^^ c') := by
  have hT : S ∆ S' ⊆ W := symmDiff_subset_union.trans hW
  obtain ⟨G', hG', hr, hs, hl⟩ := h.implied hT (fun w => xpar (S ∆ S') w ≠ (c ^^ c'))
    (fun w w' hww' hw => by rwa [← xpar_congr hww'])
    (fun w hw => by
      rw [xpar_symmDiff] at hw
      by_cases hc : xpar S w = c
      · have hc' : xpar S' w ≠ c' := fun h => hw (by rw [hc, h])
        obtain ⟨P, hP, hPs, hPc⟩ := h2 w hc'
        exact ⟨P, hP, hPs.trans (subset_union_right.trans hW), hPc⟩
      · obtain ⟨P, hP, hPs, hPc⟩ := h1 w hc
        exact ⟨P, hP, hPs.trans (subset_union_left.trans hW), hPc⟩)
  refine ⟨G', hG', hr.mono ?_, hs, fun w hw => ⟨_, hl w hw, by rw [Pattern.slice_support],
    slice_covers_self _ _⟩⟩
  have : (W.card + 1) * 2 ^ W.card ≤ 8 * 2 ^ 7 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hW7)
  omega

end Moves

/-! ### Set algebra -/

/-! ### Rows and sweeps -/

/-! ### Odd dependencies -/

/-! ### Parity systems: `XorChainGE` -/

section Board

open DRATGlobal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_subFaces {T : ParityBoard n ι} {D : Finset ι} {P : Pattern n}
    (hP : P ∈ subFaces T D) : ∃ u ∈ D, ∃ B ∈ T.group u, P = B.toPattern := by
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hP
  obtain ⟨u, hu, hBu⟩ := mem_biUnion.mp hB
  exact ⟨u, hu, B, hBu, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem support_of_mem_group {T : ParityBoard n ι} {u : ι} {B : Blocker n}
    (hB : B ∈ T.group u) : B.toPattern.support = {T.i u, T.j u, T.k u} := by
  obtain ⟨hi, hj, hk, -⟩ := Blocker.mem_parityClass.mp hB
  rw [Blocker.toPattern_support, Blocker.support, hi, hj, hk]

omit [DecidableEq ι] in
/-- The faces of a constraint `u ∈ D` give the XOR constraint `x_i ⊕ x_j ⊕ x_k = ¬charge`. -/
theorem xorIn_subFaces (T : ParityBoard n ι) {D : Finset ι} {u : ι} (hu : u ∈ D) :
    XorIn (subFaces T D) {T.i u, T.j u, T.k u} (!T.charge u) := by
  intro w hw
  have hv : u ∈ T.violated w := by
    simp only [ParityBoard.violated, mem_filter, mem_univ, true_and]
    rw [xpar_triple (T.hij u) (T.hik u) (T.hjk u)] at hw
    revert hw
    cases w (T.i u) <;> cases w (T.j u) <;> cases w (T.k u) <;> cases T.charge u <;> decide
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff w u).mp hv
  exact ⟨B.toPattern, mem_image.mpr ⟨B, mem_biUnion.mpr ⟨u, hu, hB⟩, rfl⟩,
    (support_of_mem_group hB).le, (B.toPattern_covers_iff w).mpr hBc⟩

omit [Fintype ι] [DecidableEq ι] in
theorem card_subFaces_le (T : ParityBoard n ι) (D : Finset ι) :
    (subFaces T D).card ≤ 4 * D.card := by
  refine card_image_le.trans (card_biUnion_le.trans ?_)
  have h4 : ∀ u ∈ D, (T.group u).card ≤ 4 := fun u _ =>
    card_image_le.trans (by simp)
  calc ∑ u ∈ D, (T.group u).card ≤ ∑ _u ∈ D, 4 := sum_le_sum h4
    _ = 4 * D.card := by rw [sum_const, smul_eq_mul, mul_comm]

end Board

end DRATXor

end Redundancy
