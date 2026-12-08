import Redundancy.Xor.TightBase

/-!
# DRAT⁻ runs carrying XOR equations

Definitions of unread variables as RAT lines, sums of two equations on at most seven variables, and
deletion. Serves Theorem 6.
-/

/-! ## Runs carrying an XOR system

* `Run base G B`: a DRAT⁻ derivation (`DelChecked OneLitOrId`) from `base` to `G` with `k` steps
  and `k + |G| ≤ B`. `Run.ofReach`: an `ERLive` run (`DRATXor.Reach`) started at `G` continues
  it. `Run.restrict`: erasing is free in the budget.
* `defXor z A c`: the faces of the constraint `⊕(insert z A) = c`. `srCheck_defXor`: if no other
  face reads `z`, each of them is a RAT line on `z` (witness: the constant that repairs the
  constraint). `Run.defXor`: an unread `z` can be defined as `⊕A ⊕ c` at cost `2 · 2^{|A|+1}`.
* `Rep G S`: `G` contains every equation of `S` (`XorIn`), and every face of `G` reads only the
  variables of one equation of `S`. Hence a variable read by no equation is unread in `G`.
  `Run.toRep`: keep only the faces needed by a new system.
* `Run.sum`: the sum of two equations on at most `7` variables, at cost `2048`. -/

namespace Redundancy

namespace XorTight

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf
open DRATvsER DelEasy DRATXor DRATGlobal DRATTight

open scoped symmDiff

variable {n : ℕ}

/-- **A budgeted DRAT⁻ run.** -/
def Run (base G : Finset (Pattern n)) (B : ℕ) : Prop :=
  ∃ k, DelChecked OneLitOrId base G k ∧ k + G.card ≤ B

section Run

variable {base G H : Finset (Pattern n)} {B B' : ℕ}

theorem Run.mono (h : Run base G B) (hB : B ≤ B') : Run base G B' :=
  let ⟨k, hk, hb⟩ := h
  ⟨k, hk, hb.trans hB⟩

theorem Run.start : Run base base base.card := ⟨0, .start, by simp⟩

/-- An `ERLive` run started at the current family continues a run. -/
theorem Run.ofReach {X : Finset (Fin n)} (h : Run base G B) {c : ℕ}
    (h' : Reach X G H (G.card + c)) : Run base H (B + c) := by
  obtain ⟨k, hk, hb⟩ := h
  obtain ⟨k', hk', hb'⟩ := h'
  obtain ⟨k'', hk'', hd⟩ := hk'.dratMinus
  exact ⟨k + k'', hk.trans hd, by omega⟩

/-- Erasing is free in the budget. -/
theorem Run.restrict (h : Run base G B) (hH : H ⊆ G) : Run base H B := by
  obtain ⟨k, hk, hb⟩ := h
  have h1 := hk.sdiff (G \ H)
  rw [Finset.sdiff_sdiff_eq_self hH] at h1
  have := card_sdiff_add_card_eq_card hH
  exact ⟨_, h1, by omega⟩

end Run

/-! ### Definitions of any arity -/

/-- The faces of the constraint `⊕(insert z A) = c`, i.e. of the definition `z := ⊕A ⊕ c`. -/
def defXor (z : Fin n) (A : Finset (Fin n)) (c : Bool) : Finset (Pattern n) :=
  (univ.filter fun w : Vertex n => xpar (insert z A) w ≠ c).image (Pattern.slice (insert z A))

theorem exists_ne_of_xpar_ne {A : Finset (Fin n)} {w w' : Vertex n}
    (h : xpar A w ≠ xpar A w') : ∃ a ∈ A, w a ≠ w' a := by
  by_contra hc
  push Not at hc
  exact h (xpar_congr hc)

/-- **A definition face is a RAT line on the defined variable.** -/
theorem srCheck_defXor {H : Finset (Pattern n)} {z : Fin n} {A : Finset (Fin n)} {c : Bool}
    (hzA : z ∉ A) (hH : ∀ Q ∈ H, z ∉ Q.support ∨ Q ∈ defXor z A c) {P : Pattern n}
    (hP : P ∈ defXor z A c) : ∃ b, SRCheck H P (constAt z b) := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hP
  have hw : xpar (insert z A) w ≠ c := (mem_filter.mp hw).2
  refine ⟨!w z, srCheck_const_of ?_ fun Q hQ hQz => ?_⟩
  · rw [HelperDepth.mem_slice_fixed]
    simp
  rcases hH Q hQ with hn | hd
  · exact absurd ((Q.mem_support_iff z).mpr ⟨_, hQz⟩) hn
  obtain ⟨w', hw', rfl⟩ := mem_image.mp hd
  have hw' : xpar (insert z A) w' ≠ c := (mem_filter.mp hw').2
  have hzv : (!w z) = w' z := (HelperDepth.mem_slice_fixed.mp hQz).2
  have heq : xpar (insert z A) w = xpar (insert z A) w' := by
    revert hw hw'
    cases xpar (insert z A) w <;> cases xpar (insert z A) w' <;> cases c <;> simp
  rw [xpar_insert hzA, xpar_insert hzA, ← hzv] at heq
  have hne : xpar A w ≠ xpar A w' := by
    intro h
    rw [h] at heq
    revert heq
    cases w z <;> cases xpar A w' <;> simp
  obtain ⟨a, ha, hwa⟩ := exists_ne_of_xpar_ne hne
  have haz : a ≠ z := fun h => hzA (h ▸ ha)
  refine ⟨(a, w' a), HelperDepth.mem_slice_fixed.mpr ⟨mem_insert_of_mem ha, rfl⟩, haz, ?_⟩
  rw [HelperDepth.mem_slice_fixed]
  refine ⟨mem_insert_of_mem ha, ?_⟩
  revert hwa
  cases w a <;> cases w' a <;> simp

theorem defXor_rat {base G : Finset (Pattern n)} {z : Fin n} {A : Finset (Fin n)} {c : Bool}
    (hzA : z ∉ A) (hG : ∀ Q ∈ G, z ∉ Q.support) :
    ∀ (D : List (Pattern n)) {k : ℕ}, (∀ P ∈ D, P ∈ defXor z A c) →
      DelChecked OneLitOrId base G k →
        DelChecked OneLitOrId base (G ∪ D.toFinset) (k + D.length)
  | [], _, _, h => by simpa using h
  | P :: D, k, hD, h => by
    rw [union_toFinset_cons, List.length_cons, ← add_assoc]
    have ih := defXor_rat hzA hG D (fun Q hQ => hD Q (List.mem_cons_of_mem _ hQ)) h
    obtain ⟨b, hb⟩ := srCheck_defXor (H := G ∪ D.toFinset) hzA
      (fun Q hQ => by
        rcases mem_union.mp hQ with hQ | hQ
        · exact Or.inl (hG Q hQ)
        · exact Or.inr (hD Q (List.mem_cons_of_mem _ (List.mem_toFinset.mp hQ))))
      (hD P List.mem_cons_self)
    exact .subst (constAt z b) (oneLitOrId_const _ _ _) ih hb

theorem card_defXor_le (z : Fin n) (A : Finset (Fin n)) (c : Bool) :
    (defXor z A c).card ≤ 2 ^ (A.card + 1) :=
  (card_image_slice_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (card_insert_le _ _))

/-- **Defining an unread variable** as `⊕A ⊕ c`. -/
theorem Run.define {base G : Finset (Pattern n)} {B : ℕ} (h : Run base G B) {z : Fin n}
    {A : Finset (Fin n)} (c : Bool) (hzA : z ∉ A) (hG : ∀ Q ∈ G, z ∉ Q.support) :
    Run base (G ∪ defXor z A c) (B + 2 * 2 ^ (A.card + 1)) ∧
      XorIn (G ∪ defXor z A c) (insert z A) c := by
  obtain ⟨k, hk, hb⟩ := h
  have h2 := defXor_rat (base := base) hzA hG (defXor z A c).toList
    (fun P hP => mem_toList.mp hP) hk
  rw [toList_toFinset, length_toList] at h2
  refine ⟨⟨_, h2, ?_⟩, fun w hw => ⟨_, mem_union_right _ (mem_image.mpr
    ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩), by rw [Pattern.slice_support],
    slice_covers_self _ _⟩⟩
  have := card_union_le G (defXor z A c)
  have := card_defXor_le z A c
  omega

/-! ### Families carrying a system -/

/-- **`G` carries the system `S`.** -/
def Rep (G : Finset (Pattern n)) (S : Finset (Eqn n)) : Prop :=
  (∀ q ∈ S, XorIn G q.1 q.2) ∧ ∀ P ∈ G, ∃ q ∈ S, P.support ⊆ q.1

/-- A variable read by no equation is read by no face. -/
theorem Rep.unread {G : Finset (Pattern n)} {S : Finset (Eqn n)} (h : Rep G S) {z : Fin n}
    (hz : ∀ q ∈ S, z ∉ q.1) : ∀ Q ∈ G, z ∉ Q.support := fun Q hQ hzQ => by
  obtain ⟨q, hq, hs⟩ := h.2 Q hQ
  exact hz q hq (hs hzQ)

/-- **Keep the faces needed by a new system.** -/
theorem Run.toRep {base G : Finset (Pattern n)} {B : ℕ} (h : Run base G B)
    {S' : Finset (Eqn n)} (hS' : ∀ q ∈ S', XorIn G q.1 q.2) :
    ∃ G', Run base G' B ∧ Rep G' S' := by
  classical
  refine ⟨G.filter fun P => ∃ q ∈ S', P.support ⊆ q.1, h.restrict (filter_subset _ _),
    fun q hq w hw => ?_, fun P hP => (mem_filter.mp hP).2⟩
  obtain ⟨P, hP, hs, hc⟩ := hS' q hq w hw
  exact ⟨P, mem_filter.mpr ⟨hP, q, hq, hs⟩, hs, hc⟩

/-- **The sum of two equations**, on at most `7` variables. -/
theorem Run.sum {base G : Finset (Pattern n)} {B : ℕ} (h : Run base G B)
    {S S' : Finset (Fin n)} {c c' : Bool} (h1 : XorIn G S c) (h2 : XorIn G S' c')
    (hW : (S ∪ S').card ≤ 7) :
    ∃ G', G ⊆ G' ∧ Run base G' (B + 2048) ∧ XorIn G' (S ∆ S') (c ^^ c') := by
  obtain ⟨G', hG', hr, -, hx⟩ :=
    (Reach.start (X := ∅) (base := G)).xorSum h1 h2 subset_rfl hW
  exact ⟨G', hG', h.ofReach hr, hx⟩

/-- **Local completeness**: a family whose faces read at most `|W|` variables of `W` and cover the
cube refutes in `2 (|W| + 1) 2^{|W|}` more steps. -/
theorem Run.refute {base G : Finset (Pattern n)} {B : ℕ} (h : Run base G B)
    {W : Finset (Fin n)} (hcov : ∀ w, ∃ P ∈ G, P.support ⊆ W ∧ P.Covers w) :
    ∃ H, Run base H (B + 2 * ((W.card + 1) * 2 ^ W.card)) ∧ Pattern.empty n ∈ H := by
  classical
  obtain ⟨G', -, hr, -, hl⟩ := (Reach.start (X := ∅) (base := G)).implied (W := W) (T := ∅)
    (empty_subset _) (fun _ => True) (fun _ _ _ _ => trivial) (fun w _ => hcov w)
  refine ⟨G', h.ofReach hr, ?_⟩
  have := hl (fun _ => false) trivial
  have e : Pattern.slice (∅ : Finset (Fin n)) (fun _ => false) = Pattern.empty n :=
    pattern_eq_of_fixed (by ext ⟨x, b⟩; simp [Pattern.empty])
  rwa [e] at this

end XorTight

end Redundancy
