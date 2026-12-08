import Redundancy.OtherSystems.BCLower
import Redundancy.Deletion.DRATWidth
import Redundancy.Deletion.ExtensionLowerBound
import Redundancy.InPlace.SeparatingMaps

/-!
# DRAT⁻ and extended resolution with recycled names

DRAT⁻ with one-literal witnesses contains extended resolution with deletion and recycled names;
through the variables released by Davis–Putnam it simulates it. Used for Theorem 7 and Corollary 8.
-/

/-! ## DRAT⁻ against extended resolution

Lines are faces (`Pattern`), the cube is the variable universe: a variable that
no face of the current family reads is a *name* that may be (re)used.

* `define_rat`, **`DelER.dratMinus`**: the definition faces of `z ↔ g(a, b)`, for `z`
  unread, can be added one by one as RAT lines with the witness `z := g(α, β)` (the gate value on
  the face's own `a, b`). So `DeletionLowerBound.DelER` (sieve, erase, define unread variables) is
  a fragment of
  DRAT⁻ proper (`DelChecked OneLitOrId`), not only of DSR⁻ with flips (`DelER.delChecked`).

**Reading.** Buss–Thapen's Theorem 2.4 (closure under restrictions + BC⁻ ⇒ ER) passes through
the gadget `X_m` whose only role is to supply `m` unused names; restricting `y` removes those
names from the formula's variable set. In the universe form the restriction is exactly
`NameElim`, and shows that `NameElim` is *equivalent* to DRAT⁻ polynomially simulating ER. The
universe-preserving closure under restrictions holds outright (`Redundancy.InPlace.Restrict`). So
the
single obstruction between DRAT⁻ and ER is the supply of names, and DRAT⁻ makes `Ω(n)` names
cheaply on every sparse formula. -/

namespace Redundancy

namespace DRATvsER

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf

variable {n : ℕ}

/-! ### Definitions as RAT lines -/

/-- **A definition face is a RAT line on its defined variable.** If every face of `H` either does
not read `z` or is a definition face of `z ↔ g(a, b)`, each definition face `P` passes the RAT
check with the witness `z := g(α, β)`, where `α, β` are the values `P` gives to `a, b`. -/
theorem srCheck_defBlanket_const {H : Finset (Pattern n)} {z a b : Fin n}
    {g : Bool → Bool → Bool} (haz : a ≠ z) (hbz : b ≠ z)
    (hH : ∀ Q ∈ H, z ∉ Q.support ∨ Q ∈ defBlankets z a b g) {P : Pattern n}
    (hP : P ∈ defBlankets z a b g) : ∃ c, (z, !c) ∈ P.fixed ∧ SRCheck H P (constAt z c) := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
  have hw : w z ≠ g (w a) (w b) := (Finset.mem_filter.mp hw).2
  have hz : (z, !g (w a) (w b)) ∈ (Pattern.slice {z, a, b} w).fixed := by
    rw [HelperDepth.mem_slice_fixed]
    refine ⟨by simp, ?_⟩
    cases h1 : w z <;> cases h2 : g (w a) (w b) <;> simp_all
  refine ⟨g (w a) (w b), hz, srCheck_const_of hz fun Q hQ hQz => ?_⟩
  rcases hH Q hQ with hn | hd
  · exact absurd ((Q.mem_support_iff z).mpr ⟨_, hQz⟩) hn
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hd
  have hw' : w' z ≠ g (w' a) (w' b) := (Finset.mem_filter.mp hw').2
  have hcz : g (w a) (w b) = w' z := (HelperDepth.mem_slice_fixed.mp hQz).2
  have hne : g (w' a) (w' b) ≠ g (w a) (w b) := by
    rw [hcz]; exact fun h => hw' h.symm
  by_cases ha : w' a = w a
  · have hb : w' b ≠ w b := fun hb => hne (by rw [ha, hb])
    refine ⟨(b, w' b), HelperDepth.mem_slice_fixed.mpr ⟨by simp, rfl⟩, hbz, ?_⟩
    rw [HelperDepth.mem_slice_fixed]
    refine ⟨by simp, ?_⟩
    cases h1 : w' b <;> cases h2 : w b <;> simp_all
  · refine ⟨(a, w' a), HelperDepth.mem_slice_fixed.mpr ⟨by simp, rfl⟩, haz, ?_⟩
    rw [HelperDepth.mem_slice_fixed]
    refine ⟨by simp, ?_⟩
    cases h1 : w' a <;> cases h2 : w a <;> simp_all

/-- Adding the definition of an unread variable, one face at a time, each as a RAT line. -/
theorem define_rat {S : Pattern n → LitSubst n → Prop}
    (hS : ∀ (A : Pattern n) (x : Fin n) (c : Bool), S A (constAt x c))
    {base G : Finset (Pattern n)} {z a b : Fin n} {g : Bool → Bool → Bool} (haz : a ≠ z)
    (hbz : b ≠ z) (hG : ∀ Q ∈ G, z ∉ Q.support) :
    ∀ (D : List (Pattern n)) {k : ℕ}, (∀ P ∈ D, P ∈ defBlankets z a b g) →
      DelChecked S base G k → DelChecked S base (G ∪ D.toFinset) (k + D.length)
  | [], _, _, h => by simpa using h
  | P :: D, k, hD, h => by
    rw [union_toFinset_cons, List.length_cons, ← add_assoc]
    have ih := define_rat hS haz hbz hG D (fun Q hQ => hD Q (List.mem_cons_of_mem _ hQ)) h
    obtain ⟨c, -, hc⟩ := srCheck_defBlanket_const (H := G ∪ D.toFinset) haz hbz
      (fun Q hQ => by
        rcases mem_union.mp hQ with hQ | hQ
        · exact Or.inl (hG Q hQ)
        · exact Or.inr (hD Q (List.mem_cons_of_mem _ (List.mem_toFinset.mp hQ))))
      (hD P List.mem_cons_self)
    exact .subst (constAt z c) (hS _ _ _) ih hc

theorem oneLitOrId_const (A : Pattern n) (x : Fin n) (c : Bool) : OneLitOrId A (constAt x c) :=
  Or.inr ⟨x, c, rfl⟩

/-- **`DelER` lies in DRAT⁻ proper.** Every derivation by sieve steps, erasures and definitions
of unread variables is a `DelChecked` derivation whose witnesses are single constants `x := c`
(so a DRAT⁻ derivation, `OneLitOrId`), with at most as many steps. -/
theorem DelER.dratMinus {S : Pattern n → LitSubst n → Prop}
    (hS : ∀ (A : Pattern n) (x : Fin n) (c : Bool), S A (constAt x c)) {W : ℕ}
    {base G : Finset (Pattern n)} {k e : ℕ} (h : DelER W base G k e) :
    ∃ k', k' ≤ k ∧ DelChecked S base G k' := by
  induction h with
  | start => exact ⟨0, le_rfl, .start⟩
  | sieve _ hs _ ih =>
    obtain ⟨k', hk', h'⟩ := ih
    exact ⟨k' + 1, by omega, .sieve h' hs⟩
  | del P _ ih =>
    obtain ⟨k', hk', h'⟩ := ih
    exact ⟨k' + 1, by omega, .del P h'⟩
  | define z a b g _ ha hb hz ih =>
    obtain ⟨k', hk', h'⟩ := ih
    have h2 := define_rat hS ha hb (g := g) hz (defBlankets z a b g).toList
      (fun P hP => mem_toList.mp hP) h'
    rw [toList_toFinset, length_toList] at h2
    exact ⟨_, by have := card_defBlankets_le z a b g; omega, h2⟩

/-! ### `ER_k`: extended resolution with at most `k` live extension variables -/

/-- **Extended resolution with deletion and a fixed set `X` of extension names.**
`ERLive X base G k`: from `base`, after `k` steps, the family is `G`. Steps: a sieve step
(resolution or weakening), erasing a face, and defining a variable `z ∈ X` that no current face
reads as a gate of two other variables (four steps). Only variables of `X` are ever defined, so at
most `|X|` extension variables are live at once; a name becomes reusable as soon as no face reads
it. -/
inductive ERLive (X : Finset (Fin n)) (base : Finset (Pattern n)) :
    Finset (Pattern n) → ℕ → Prop where
  | start : ERLive X base base 0
  | sieve {G : Finset (Pattern n)} {k : ℕ} {A : Pattern n} : ERLive X base G k →
      FamilySieveStep G A → ERLive X base (insert A G) (k + 1)
  | del {G : Finset (Pattern n)} {k : ℕ} (P : Pattern n) : ERLive X base G k →
      ERLive X base (G.erase P) (k + 1)
  | define {G : Finset (Pattern n)} {k : ℕ} (z a b : Fin n) (g : Bool → Bool → Bool) :
      ERLive X base G k → z ∈ X → a ≠ z → b ≠ z → (∀ Q ∈ G, z ∉ Q.support) →
      ERLive X base (G ∪ defBlankets z a b g) (k + 4)

theorem width_le_card (A : Pattern n) : A.width ≤ n := by
  rw [← A.card_support_eq_width]
  simpa using card_le_univ A.support

/-- `ER_k` is a fragment of `DelER` (with the trivial width cap `n`), counting its definitions. -/
theorem ERLive.delER {X : Finset (Fin n)} {base G : Finset (Pattern n)} {k : ℕ}
    (h : ERLive X base G k) : ∃ e, DelER n base G k e := by
  induction h with
  | start => exact ⟨0, .start⟩
  | sieve _ hs ih =>
    obtain ⟨e, h'⟩ := ih
    exact ⟨e, .sieve h' hs (width_le_card _)⟩
  | del P _ ih =>
    obtain ⟨e, h'⟩ := ih
    exact ⟨e, .del P h'⟩
  | define z a b g _ _ ha hb hz ih =>
    obtain ⟨e, h'⟩ := ih
    exact ⟨e + 1, .define z a b g h' ha hb hz⟩

/-- **`ER_k` lies in DRAT⁻.** -/
theorem ERLive.dratMinus {X : Finset (Fin n)} {base G : Finset (Pattern n)} {k : ℕ}
    (h : ERLive X base G k) : ∃ k', k' ≤ k ∧ DelChecked OneLitOrId base G k' := by
  obtain ⟨e, h'⟩ := h.delER
  exact DelER.dratMinus oneLitOrId_const h'

/-! ### ER as DRAT⁻ on a padded cube, and name elimination -/

/-- **An ER run is a `DelER` derivation**, with as many steps and definitions. -/
theorem erChecked_delER {N : ℕ} {F : Finset (Pattern N)} :
    ∀ (L : List (FaceERStep N)) {G : Finset (Pattern N)} {k e : ℕ}, DelER N F G k e →
      ERChecked G L → DelER N F (erFamily G L) (k + faceERSize L) (e + erExtCount L)
  | [], G, k, e, h, _ => by simpa [erFamily, faceERSize, erExtCount] using h
  | .sieve A :: L, G, k, e, h, hL => by
    have h1 : DelER N F (insert A G) (k + 1) e := .sieve h hL.1 (width_le_card A)
    have := erChecked_delER L h1 hL.2
    have hs : faceERSize (FaceERStep.sieve A :: L) = 1 + faceERSize L := by simp [faceERSize,
        FaceERStep.lines]
    have he : erExtCount (FaceERStep.sieve A :: L) = erExtCount L := by
      simp [erExtCount, FaceERStep.exts]
    rw [hs, he, ← add_assoc]
    exact this
  | .extend z a b g :: L, G, k, e, h, hL => by
    obtain ⟨ha, hb, hz⟩ := hL.1
    have h1 : DelER N F (G ∪ defBlankets z a b g) (k + 4) (e + 1) := .define z a b g h ha hb hz
    have := erChecked_delER L h1 hL.2
    have hs : faceERSize (FaceERStep.extend z a b g :: L) = 4 + faceERSize L := by
      simp [faceERSize, FaceERStep.lines]
    have he : erExtCount (FaceERStep.extend z a b g :: L) = 1 + erExtCount L := by
      simp [erExtCount, FaceERStep.exts]
    rw [hs, he, ← add_assoc, ← add_assoc]
    exact this

/-- **Buss–Thapen Lemma 2.2, universe form.** An ER refutation of a family on the `N`-cube is a
DRAT⁻ refutation of the same family on the same cube, with at most as many steps: the extension
variables are variables that the family does not read. -/
theorem erRefutes_dratMinus {N : ℕ} {F : Finset (Pattern N)} {L : List (FaceERStep N)}
    (h : FaceERRefutes F L) :
    ∃ G k, DelChecked OneLitOrId F G k ∧ Pattern.empty N ∈ G ∧ k ≤ faceERSize L := by
  have h1 := erChecked_delER L (DelER.start (W := N) (base := F)) h.1
  obtain ⟨k', hk', h2⟩ := DelER.dratMinus oneLitOrId_const h1
  exact ⟨_, k', h2, h.2, by omega⟩

/-- **DRAT⁻ polynomially simulates ER** (with bound `q`): an ER refutation of `F` placed on the
first `n` variables of an `N`-cube, of size `m`, gives a DRAT⁻ refutation of `F` in its own cube
with at most `q (N + |F| + m)` steps. -/
def DRATSimulatesER (q : ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (h : n ≤ N) (F : Finset (Pattern n)) (L : List (FaceERStep N)),
    FaceERRefutes (F.image (Pattern.lift (cubeEmb h))) L →
      ∃ (G : Finset (Pattern n)) (k : ℕ), DelChecked OneLitOrId F G k ∧
        Pattern.empty n ∈ G ∧ k ≤ q (N + F.card + faceERSize L)

/-- **Name elimination** (with bound `p`): a DRAT⁻ refutation of `F` placed in a larger cube
(so with `N − n` unused names), of `k` steps, gives a DRAT⁻ refutation of `F` in its own cube
with at most `p (N + |F| + k)` steps. This is the restriction of Buss–Thapen's Theorem 2.4
(setting `y` kills the gadget `X_m`, whose only role is to make `m` names part of the formula). -/
def NameElim (p : ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (h : n ≤ N) (F : Finset (Pattern n)) (G : Finset (Pattern N)) (k : ℕ),
    DelChecked OneLitOrId (F.image (Pattern.lift (cubeEmb h))) G k → Pattern.empty N ∈ G →
      ∃ (G' : Finset (Pattern n)) (k' : ℕ), DelChecked OneLitOrId F G' k' ∧
        Pattern.empty n ∈ G' ∧ k' ≤ p (N + F.card + k)

/-- **The simulation of ER gives name elimination**, through ER ≥ DSR⁻
(`SeparatingMaps.DelChecked.exists_erRefutes`). With `x = N + |F| + k` the bound is
`q (x + 4 x² + 1000 (x + 1)^4)`, polynomial when `q` is. -/
theorem nameElim_of_dratSimulatesER {q : ℕ → ℕ} (hmono : Monotone q) (hq : DRATSimulatesER q) :
    NameElim fun x => q (x + 4 * x * x + 1000 * (x + 1) ^ 4) := by
  intro n N h F G k hG he
  obtain ⟨L', hL', hs⟩ := SeparatingMaps.DelChecked.exists_erRefutes hG he
  rw [image_lift_lift] at hL'
  obtain ⟨G', k', hG', he', hk'⟩ := hq n _ _ F L' hL'
  refine ⟨G', k', hG', he', hk'.trans (hmono ?_)⟩
  have hc : (F.image (Pattern.lift (cubeEmb h))).card ≤ F.card := card_image_le
  have hNk : N * k ≤ (N + F.card + k) * (N + F.card + k) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : 4 * N * k = 4 * (N * k) := by ring
  have e2 : 4 * (N + F.card + k) * (N + F.card + k) =
      4 * ((N + F.card + k) * (N + F.card + k)) := by ring
  have h2 : 1000 * (N + (F.image (Pattern.lift (cubeEmb h))).card + k + 1) ^ 4 ≤
      1000 * (N + F.card + k + 1) ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  omega

end DRATvsER

end Redundancy
