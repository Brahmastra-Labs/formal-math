import Redundancy.Deletion.FreedVariable
import Redundancy.Deletion.DeletionBudget
import Redundancy.Deletion.BoundedErasure
import Redundancy.Cnf.Blocked
import Redundancy.OtherSystems.BCLower
import Redundancy.Cnf.SafeRestrictionsChain
import Redundancy.Counting.MetaTheoremXor
import Redundancy.Spare.FreshMany
import Redundancy.Models.LayeredXor.Basic
import Redundancy.Xor.SmallExemptBudget

/-!
# Released variables on 3-XOR systems

The closure of a set of released variables in a 3-XOR system, rigidity against substitutions that
fix or set the released variables, and the lower bound for DBC⁻ and DRAT⁻ refutations whose deleted
input clauses contain released variables (`xorRelease_lowerBound_of_facts`). Serves Theorem 5
(supporting form for DBC⁻ and DRAT⁻).
-/

namespace Redundancy

namespace SRversusPR

open Finset NearAutomorphism XorRigidity XorExpansion

section LowerBound

open RandomXor

/-- **The eight system facts used by the PR⁻ lower bound** (of the thirteen in `SRBoardProps`): an
odd
dependency `D`, unique neighbours up to `n / tkA` (no small set of switches meets every
constraint `0`, `2` or `3` times; in particular no kernel element of size `≤ n / tkA`), degree at
most six, expansion of small constraint sets, local sparsity, `m ≤ 2 n`, boundary at least three
for small clusters, and the cut condition. `TrivialKernel`, `NoLargeAut`, `3 ≤ n / tkA` and the
two facts at scale `n / 128` and `9` are absent. -/
def PRFacts {n m : ℕ} (T : ParityBoard n (Fin m)) (D : Finset (Fin m)) : Prop :=
  OddDependency T D ∧ XorExpansion.HasUniqueNbr T (n / tkA) ∧
    (∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) ∧
    (∀ E : Finset (Fin m), E.Nonempty → E.card ≤ 2 * (7 * (3 * (n / tkA) + 8)) →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card) ∧
    LocallySparse T 4 ∧ m ≤ 2 * n ∧
    (∀ K : Finset (Fin m), K.Nonempty → K.card < 28 → 3 ≤ (bdry T K).card) ∧
    (∀ W X : Finset (Fin n), n / tkA ≤ W.card → n / tkA ≤ n - W.card →
      min W.card (n - W.card) ≤
        200 * (univ.filter fun u => ((vars T u ∩ W).Nonempty ∧ ¬ vars T u ⊆ W) ∧
          Disjoint (vars T u) X).card + 1200 * X.card)

theorem PRFacts.of_systemProps {n m : ℕ} {T : ParityBoard n (Fin m)} {D : Finset (Fin m)}
    (h : SRBoardProps T D) : PRFacts T D := by
  obtain ⟨hD, -, -, hU, hdeg, hG, hLS, hm, hLB, hcut, -, -, -⟩ := h
  exact ⟨hD, hU, hdeg, hG, hLS, hm, hLB, hcut⟩

end LowerBound

end SRversusPR

end Redundancy

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-- A one-literal witness is rigid at every member that does not set `x = ¬b` (take `Q = A`). -/
theorem rigidAt_constAt_of_not_mem {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k)
    {x : Fin n} {b : Bool} {A : Pattern n} (hA : (x, !b) ∉ A.fixed) (hm : H.mem A) :
    RigidAt F H A (constAt x b) :=
  ⟨A, mem_insert_self _ _, fun hk => hA (constAt_kills_iff.mp hk), A, hm, by
    rw [pull_constAt_eq_filter]
    exact union_subset subset_rfl (filter_subset _ _)⟩

end Cnf

end Redundancy

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-- The identity witness is rigid at every member. -/
theorem rigidAt_id {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k) {A : Pattern n}
    (hm : H.mem A) : RigidAt F H A (LitSubst.id n) :=
  ⟨A, mem_insert_self _ _, fun ⟨_, _, h⟩ => by simp [LitSubst.id] at h, A, hm, by
    rw [pull_id, union_self]⟩

end Cnf

end Redundancy

namespace Redundancy

namespace SafeRestrictions

open Finset NearAutomorphism XorRigidity XorExpansion RandomXor SRversusPR

/-- **The linear instance**: `w = K = n / 2^W`, `a = W + 148`, `b = n / 2^{2W + 151}`, for
`W ≥ 197`, `m ≤ 2 n` and `2^{2W + 151} ≤ n`, at `t = n / tkA`. -/
theorem scaledParams2_linear {n m W : ℕ} (hW : 197 ≤ W) (hm : m ≤ 2 * n)
    (hn : 2 ^ (2 * W + 151) ≤ n) :
    ScaledParams2 m n (n / tkA) (n / 2 ^ W) (n / 2 ^ (2 * W + 151)) (W + 148) (n / 2 ^ W) := by
  set w := n / 2 ^ W with hw
  set b := n / 2 ^ (2 * W + 151) with hbdef
  have hP : 0 < 2 ^ W := by positivity
  have hnw : n < (w + 1) * 2 ^ W := by
    have := Nat.lt_mul_div_succ n hP; rw [hw]; linarith
  have hb1 : 1 ≤ b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hbn : b * 2 ^ (2 * W + 151) ≤ n := Nat.div_mul_le_self _ _
  have hw1 : 1 ≤ w := (Nat.le_div_iff_mul_le hP).mpr (by
    rw [one_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn)
  have hn2 : n ≤ 2 * w * 2 ^ W := by nlinarith
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · calc 2 ^ 146 * m ≤ 2 ^ 146 * (2 * n) := Nat.mul_le_mul_left _ hm
      _ ≤ 2 ^ 148 * ((w + 1) * 2 ^ W) := by nlinarith
      _ = (w + 1) * 2 ^ (W + 148) := by ring
  · have h1 : b * 2 ^ (W + 151) ≤ w := by
      rw [hw]
      refine (Nat.le_div_iff_mul_le hP).mpr ?_
      calc b * 2 ^ (W + 151) * 2 ^ W = b * 2 ^ (2 * W + 151) := by ring
        _ ≤ n := hbn
    calc 4 * (b + 1) * 2 ^ (W + 148) ≤ 4 * (2 * b) * 2 ^ (W + 148) := by
          gcongr; omega
      _ = b * 2 ^ (W + 151) := by ring
      _ ≤ w + 1 := by omega
  · rw [show 2 ^ (2 * (W + 148)) = 2 ^ (W + 148) * 2 ^ (W + 148) by rw [two_mul, pow_add]]
    have hP' : 2 ^ (W + 148) = 2 ^ W * 2 ^ 148 := pow_add 2 W 148
    generalize 2 ^ (W + 148) = P at hP' ⊢
    have hQ8 : 8 * 2 ^ W ≤ P := by
      rw [hP', mul_comm]; exact Nat.mul_le_mul_left _ (by norm_num)
    have hQ1 : 2 ^ 148 ≤ P := by
      rw [hP']; exact Nat.le_mul_of_pos_left _ hP
    have hm' : 2 ^ 144 * m ≤ n * P := by
      calc 2 ^ 144 * m ≤ 2 ^ 144 * (2 * n) := Nat.mul_le_mul_left _ hm
        _ ≤ 2 ^ 148 * n := by nlinarith
        _ ≤ P * n := Nat.mul_le_mul_right _ hQ1
        _ = n * P := by ring
    calc 2 * (n * P + 2 ^ 144 * m) ≤ 4 * n * P := by nlinarith
      _ ≤ 4 * (2 * w * 2 ^ W) * P := by gcongr
      _ = w * (8 * 2 ^ W) * P := by ring
      _ ≤ w * P * P := by gcongr
      _ = w * (P * P) := by ring
  · have := prMid_smallW n hW
    have e : w + 43 * w = 44 * w := by ring
    rw [e]
    exact this

end SafeRestrictions

end Redundancy

namespace Redundancy

namespace XorRelease

open Finset Counting NearAutomorphism XorExpansion XorRigidity Cnf FreshProduct Release

variable {n : ℕ}

section Closure

variable {ι : Type*} [Fintype ι]

open Classical in
/-- **The closure of `X`**: `X` and every variable all of whose equations meet `X`. -/
noncomputable def xorClosure (T : ParityBoard n ι) (X : Finset (Fin n)) : Finset (Fin n) :=
  X ∪ univ.filter fun q => ∀ u, q ∈ vars T u → ¬ Disjoint (vars T u) X

theorem subset_xorClosure (T : ParityBoard n ι) (X : Finset (Fin n)) : X ⊆ xorClosure T X :=
  subset_union_left

/-- **No cascade**: a variable outside the closure lies in an equation avoiding the closure. -/
theorem exists_eq_avoid_closure (T : ParityBoard n ι) (X : Finset (Fin n)) {q : Fin n}
    (hq : q ∉ xorClosure T X) : ∃ u, q ∈ vars T u ∧ Disjoint (vars T u) (xorClosure T X) := by
  classical
  have h1 : ¬ ∀ u, q ∈ vars T u → ¬ Disjoint (vars T u) X := fun h =>
    hq (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  push Not at h1
  obtain ⟨u, hqu, hdis⟩ := h1
  refine ⟨u, hqu, disjoint_left.mpr fun y hy hyc => ?_⟩
  rcases mem_union.mp hyc with hyX | hyc
  · exact disjoint_left.mp hdis hy hyX
  · exact (mem_filter.mp hyc).2 u hy hdis

/-- **The closure is small**: at most `19 |X|` variables, if every variable lies in at most six
equations and in at least one. -/
theorem card_xorClosure_le (T : ParityBoard n ι)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    (hocc : ∀ p, ∃ u, p ∈ vars T u) (X : Finset (Fin n)) :
    (xorClosure T X).card ≤ 19 * X.card := by
  classical
  set Nb := X.biUnion fun x => (univ.filter fun u => x ∈ vars T u).biUnion (vars T) with hNb
  have hsub : (univ.filter fun q => ∀ u, q ∈ vars T u → ¬ Disjoint (vars T u) X) ⊆ Nb := by
    intro q hq
    obtain ⟨u, hu⟩ := hocc q
    have hm := (mem_filter.mp hq).2 u hu
    rw [not_disjoint_iff] at hm
    obtain ⟨x, hxu, hxX⟩ := hm
    exact mem_biUnion.mpr ⟨x, hxX, mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hxu⟩, hu⟩⟩
  have hNbc : Nb.card ≤ 18 * X.card := by
    refine card_biUnion_le.trans ?_
    calc ∑ x ∈ X, ((univ.filter fun u => x ∈ vars T u).biUnion (vars T)).card
        ≤ ∑ _x ∈ X, 18 := sum_le_sum fun x _ => by
          refine card_biUnion_le.trans ?_
          calc ∑ u ∈ univ.filter (fun u => x ∈ vars T u), (vars T u).card
              = ∑ _u ∈ univ.filter (fun u => x ∈ vars T u), 3 :=
                sum_congr rfl fun u _ => card_vars T u
            _ = 3 * (univ.filter fun u => x ∈ vars T u).card := by
                rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 18 := by have := hdeg x; omega
      _ = 18 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]
  unfold xorClosure
  have := card_union_le X (univ.filter fun q => ∀ u, q ∈ vars T u → ¬ Disjoint (vars T u) X)
  have := card_le_card hsub
  omega

/-- **The clauses reading a variable**: at most `4 · 6 = 24`. -/
theorem card_readers_system_le (T : ParityBoard n ι)
    (hdeg : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6) (q : Fin n) :
    (readers (board T) q).card ≤ 24 := by
  classical
  have hsub : readers (board T) q ⊆ (univ.filter fun u => q ∈ vars T u).biUnion
      fun u => (T.group u).image Blocker.toPattern := by
    intro Q hQ
    obtain ⟨hQb, a, ha⟩ := mem_readers.mp hQ
    obtain ⟨u, B, hB, rfl⟩ := mem_board.mp hQb
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, mem_vars_of_blocker hB ha⟩,
      mem_image.mpr ⟨B, hB, rfl⟩⟩
  have hgrp : ∀ u, (T.group u).card ≤ 4 := by
    intro u
    have hinj : Set.InjOn (fun B : Blocker n => (B.bi, B.bj)) (T.group u : Set (Blocker n)) := by
      intro B₁ h₁ B₂ h₂ he
      obtain ⟨i1, j1, k1, p1⟩ := mem_group.mp h₁
      obtain ⟨i2, j2, k2, p2⟩ := mem_group.mp h₂
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have e3 : B₁.bk = B₂.bk := by
        rw [e1, e2] at p1
        rw [← p2] at p1
        cases h : B₁.bk <;> cases h' : B₂.bk <;> simp_all
      cases B₁
      cases B₂
      simp_all
    have := card_le_card_of_injOn (t := (univ : Finset (Bool × Bool))) _
      (fun B _ => mem_coe.mpr (mem_univ _)) hinj
    simpa using this
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ u ∈ univ.filter (fun u => q ∈ vars T u), ((T.group u).image Blocker.toPattern).card
      ≤ ∑ _u ∈ univ.filter (fun u => q ∈ vars T u), 4 :=
        sum_le_sum fun u _ => card_image_le.trans (hgrp u)
    _ = 4 * (univ.filter fun u => q ∈ vars T u).card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 24 := by have := hdeg q; omega

end Closure

/-- The one-literal witnesses: the identity (RUP lines) or one variable set to a constant. -/
def IdOrConst (σ : LitSubst n) : Prop := σ = LitSubst.id n ∨ ∃ x c, σ = constAt x c

theorem idOrConst_tauW {σ : LitSubst n} (h : IdOrConst σ) (p : Fin n) (b : Bool) :
    IdOrConst (tauW p b σ) := by
  rcases h with rfl | ⟨x, c, rfl⟩
  · left
    funext i
    by_cases hi : i = p
    · subst hi
      simp [tauW, LitSubst.id]
    · simp [tauW, LitSubst.id, hi]
  · by_cases hx : x = p
    · subst hx
      left
      funext i
      by_cases hi : i = x
      · subst hi
        simp [tauW, LitSubst.id]
      · simp [tauW, LitSubst.id, constAt, hi]
    · right
      refine ⟨x, c, ?_⟩
      funext i
      by_cases hi : i = p
      · subst hi
        simp [tauW, constAt, Ne.symm hx]
      · by_cases hix : i = x
        · subst hix
          simp [tauW, constAt, hi]
        · simp [tauW, constAt, hi, hix]

theorem not_fixP_constAt (x : Fin n) (c : Bool) : ¬ FixP x (constAt x c) := by
  simp [FixP, constAt]

/-- **The product simulation for a list of variables, keeping a witness class** closed under
the world witnesses `tauW` (`Release.release_many` with the class kept). -/
theorem release_many_cls {S₀ : Pattern n → LitSubst n → Prop}
    {ok₀ : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {F : Finset (Pattern n)} {r : ℕ} {Sc : LitSubst n → Prop}
    (hSc : ∀ σ, Sc σ → ∀ p b, Sc (tauW p b σ)) (h0 : ∀ A σ, S₀ A σ → Sc σ) :
    ∀ (qs : List (Fin n)), qs.Nodup → (∀ q ∈ qs, (readers F q).card ≤ r) →
      ∀ {G D : Finset (Pattern n)} {L : List (Pattern n)}, DelBud S₀ ok₀ F G L D →
      Pattern.empty n ∈ G →
      ∃ (K : Finset (Pattern n)) (L' : List (Pattern n)) (D' : Finset (Pattern n)),
        DelBud (fun _ τ => Sc τ ∧ ∀ q ∈ qs, FixP q τ) AnyOk F K L' D' ∧
        L'.length ≤ blowR r qs.length L.length ∧ Pattern.empty n ∈ K ∧
        ∀ Q ∈ D', Q ∈ D ∨ ∃ q ∈ qs, Q ∈ readers F q := by
  intro qs
  induction qs with
  | nil =>
    intro _ _ G D L h hemp
    exact ⟨G, L, D, (h.mono_witness (fun A σ hσ => ⟨h0 A σ hσ, by simp⟩)).mono_ok
      (fun _ _ _ _ _ _ => trivial), by simp [blowR], hemp, fun Q hQ => Or.inl hQ⟩
  | cons q qs ih =>
    intro hnd hr G D L h hemp
    obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨K1, L1, D1, h1, hl1, he1, hD1⟩ :=
      ih hnd' (fun q' hq' => hr q' (by simp [hq'])) h hemp
    obtain ⟨K2, L2, D2, h2, hl2, he2, hD2⟩ := release_sim_refutes
      (S := fun τ => Sc τ ∧ ∀ q' ∈ q :: qs, FixP q' τ) (p := q)
      (fun _ σ hσ b => ⟨hSc σ hσ.1 q b, fun q' hq' => by
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact tauW_self _ b σ
        · exact tauW_fix (hσ.2 q' hq') (fun he => hq (he ▸ hq'))⟩)
      (hr q (by simp)) h1 he1
    refine ⟨K2, L2, D2, h2, hl2.trans ?_, he2, fun Q hQ => ?_⟩
    · simp only [List.length_cons, blowR]
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hl1 r) 2
      omega
    · rcases mem_union.mp (hD2 hQ) with h' | h'
      · rcases hD1 Q h' with h'' | ⟨q', hq', h''⟩
        · exact Or.inl h''
        · exact Or.inr ⟨q', by simp [hq'], h''⟩
      · exact Or.inr ⟨q, by simp, h'⟩

theorem blowR_mono_right (r k : ℕ) {a b : ℕ} (h : a ≤ b) : blowR r k a ≤ blowR r k b := by
  induction k with
  | zero => simpa [blowR] using h
  | succ k ih =>
    simp only [blowR]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right ih r) 2
    omega

theorem blowR_mono_left (r ℓ : ℕ) {j k : ℕ} (h : j ≤ k) : blowR r j ℓ ≤ blowR r k ℓ := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · refine (ih (by omega)).trans ?_
      simp only [blowR]
      have : blowR r k ℓ + r ≤ (blowR r k ℓ + r) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    · rw [show j = k + 1 by omega]

section Rigid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A one-literal witness is rigid** at every member of width `≤ k − 3`, for every
consistency family of a set `F'` of kept clauses of the system, as soon as the variable lies in
an equation all of whose clauses are kept. -/
theorem rigidAt_constAt_release {T : ParityBoard n ι} {F' : Finset (Pattern n)} {k : ℕ}
    (H : ConsistencyFamily F' k) {A : Pattern n} (hA : H.mem A) (hw : A.width + 3 ≤ k)
    {x : Fin n} {c : Bool} {u : ι} (hxu : x ∈ vars T u)
    (hkeep : ∀ B ∈ T.group u, B.toPattern ∈ F') : RigidAt F' H A (constAt x c) := by
  classical
  by_cases hA' : (x, !c) ∈ A.fixed
  swap
  · exact rigidAt_constAt_of_not_mem H hA' hA
  obtain ⟨β, hβ, hle, -, hsub⟩ := H.extend_to (vars T u) hA (by rw [card_vars]; omega)
  have hvx : vtx β x = !c := covers_vtx β _ (hle hA')
  have hnv : u ∉ T.violated (vtx β) := by
    intro hv
    obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hv
    have hfix : B.toPattern.fixed ⊆ β.fixed := by
      intro ib hib
      have hsup : ib.1 ∈ β.support := hsub (mem_vars_of_blocker hB hib)
      have hcv := (Blocker.toPattern_covers_iff B (vtx β)).mpr hBc ib hib
      have := mem_fixed_vtx hsup
      rw [hcv] at this
      exact this
    exact H.avoids _ (hkeep B hB) (H.down hβ hfix)
  have happ : (constAt x c).apply (vtx β) = flipVertex (vtx β) x := by
    funext i
    by_cases hi : i = x
    · subst hi
      simp [LitSubst.apply, constAt, LitSubst.eval, flipVertex, hvx]
    · simp [LitSubst.apply, constAt, LitSubst.eval, flipVertex, hi]
  have hv : u ∈ T.violated ((constAt x c).apply (vtx β)) := by
    rw [happ, violated_flip_of_mem hxu]
    exact hnv
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hv
  obtain ⟨hk, hp⟩ := pull_subset β (constAt x c) B.toPattern
    ((Blocker.toPattern_covers_iff _ _).mpr hBc) (fun ib hib => by
      by_cases hi : ib.1 = x
      · simp [constAt, hi, srcVar]
      · simp only [constAt, if_neg hi, srcVar, singleton_subset_iff]
        exact hsub (mem_vars_of_blocker hB hib))
  exact ⟨B.toPattern, mem_insert_of_mem (hkeep B hB), hk, β, hβ, union_subset hle hp⟩

end Rigid

open SRversusPR SafeRestrictions RandomXor Cnf.Critical in
/-- **Released variables on a parity system, one-literal witnesses.** Let `T` be a parity system
with the facts `PRFacts` (`n ≥ 2^545`), and `X` any set of variables. Every derivation of the
empty clause from the system by sieve lines and lines with one-literal witnesses (RUP, BC, RAT),
which erases derived lines freely and erases, at any time, clauses of the system that contain a
variable of `X`, makes `s` additions with `2^{⌊n/2^545⌋} ≤ 2 · blowR 24 |X̄| s`, where
`X̄ = xorClosure T X`. -/
theorem xorRelease_lowerBound_of_facts {m : ℕ} {T : ParityBoard n (Fin m)} {Dd : Finset (Fin m)}
    (hn : 2 ^ 545 ≤ n) (hF : PRFacts T Dd) (X : Finset (Fin n))
    {S₀ : Pattern n → LitSubst n → Prop} (hS₀ : ∀ A σ, S₀ A σ → IdOrConst σ)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S₀ ok (board T) G L D)
    (hD : ∀ Q ∈ D, ∃ x ∈ X, x ∈ Q.support) (href : Pattern.empty n ∈ G) :
    2 ^ (n / 2 ^ 545) ≤ 2 * blowR 24 (xorClosure T X).card L.length := by
  classical
  obtain ⟨-, hU, hdeg, hG, hLS, hm, -, -⟩ := hF
  have h30 : tkA ≤ n := by
    obtain ⟨E, hE⟩ : ∃ E, E = 545 := ⟨_, rfl⟩
    rw [← hE] at hn
    exact le_trans (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 30 ≤ E by omega)) hn
  have ht1 : 1 ≤ n / tkA :=
    (Nat.le_div_iff_mul_le (by unfold tkA; positivity)).mpr (by omega)
  have hocc : ∀ p, ∃ u, p ∈ vars T u := by
    intro p
    obtain ⟨u, hu⟩ := hU {p} (singleton_nonempty p) (by simpa using ht1)
    refine ⟨u, ?_⟩
    by_contra hp
    rw [inter_singleton_of_notMem hp, card_empty] at hu
    exact absurd hu (by norm_num)
  set Xs := xorClosure T X with hXs
  -- release the closure
  obtain ⟨K, L', D', hK, hlen, hemp, hD'⟩ := release_many_cls (r := 24) (Sc := IdOrConst)
    (fun σ hσ p b => idOrConst_tauW hσ p b) hS₀ Xs.toList (nodup_toList Xs)
    (fun q _ => card_readers_system_le T hdeg q) hL href
  rw [length_toList] at hlen
  -- the kept clauses
  set Er := (board T).filter fun Q => ∃ x ∈ Xs, x ∈ Q.support with hEr
  set F' := board T \ Er with hF'
  -- the restrictions and families
  have e545 : 2 * 197 + 151 = 545 := by norm_num
  have hp := scaledParams2_linear (n := n) (m := m) (W := 197) le_rfl hm (by rw [e545]; exact hn)
  rw [e545] at hp
  have hwt := hp.w_le
  obtain ⟨ha, hm', hb, hK', -⟩ := hp
  obtain ⟨N, ρ, hN, hexp, -, hspread⟩ := smallSafeRestrictions2_six T hdeg hG hLS ha
    (by rwa [Fintype.card_fin]) hb (by rwa [Fintype.card_fin])
  set t := n / tkA with ht
  set w := n / 2 ^ 197 with hw
  set b := n / 2 ^ 545 with hb'
  have hspread' : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ N := by
    intro A hA
    have h := hspread A hA
    rw [pow_succ] at h
    generalize 2 ^ b = P at h ⊢
    have e : P * 2 * (univ.filter fun i => Compat (ρ i) A).card =
        2 * (P * (univ.filter fun i => Compat (ρ i) A).card) := by ring
    omega
  have hk : 2 * (7 * (3 * t + 8)) ≤ 2 * (7 * (3 * t + 8)) := le_rfl
  have hck : 1 ≤ 7 * (3 * t + 8) := by omega
  set H : Fin N → ConsistencyFamily (board T) (3 * t + 8) := fun i =>
    relFamily T (ρ i) (hexp i) hk hck with hH
  set fam : Fin N → ConsistencyFamily F' (3 * t + 8) := fun i =>
    weaken (H i) (sdiff_subset (t := Er)) with hfam
  have hkeep : ∀ x, x ∉ Xs → ∃ u, x ∈ vars T u ∧ ∀ B ∈ T.group u, B.toPattern ∈ F' := by
    intro x hx
    obtain ⟨u, hxu, hdis⟩ := exists_eq_avoid_closure T X hx
    refine ⟨u, hxu, fun B hB => mem_sdiff.mpr ⟨mem_board.mpr ⟨u, B, hB, rfl⟩, fun hBE => ?_⟩⟩
    obtain ⟨-, y, hyXs, hyB⟩ := mem_filter.mp hBE
    obtain ⟨c', hc'⟩ := (Pattern.mem_support_iff _ y).mp hyB
    exact disjoint_left.mp hdis (mem_vars_of_blocker hB hc') hyXs
  have hrig : AvgRigidAt F' fam w b (fun _ τ => IdOrConst τ ∧ ∀ q ∈ Xs.toList, FixP q τ) := by
    intro A σ hS hAw
    have hzero : (univ.filter fun i => (fam i).mem A ∧ ¬ RigidAt F' (fam i) A σ) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ ⟨hmem, hnr⟩ => hnr ?_
      rcases hS.1 with rfl | ⟨x, c, rfl⟩
      · exact rigidAt_id _ hmem
      · have hxX : x ∉ Xs := fun hx => not_fixP_constAt x c (hS.2 x (mem_toList.mpr hx))
        obtain ⟨u, hxu, hku⟩ := hkeep x hxX
        exact rigidAt_constAt_release (fam i) hmem (by omega) hxu hku
    rw [hzero, card_empty, mul_zero]
    exact Nat.zero_le _
  have hfl := budget_lowerBound_of_avgRigidAt (F := board T) (F' := F') (q := 3) (k := 3 * t + 8)
    (w := w) (b := b) (ρ := ρ) (fam := fam) (by norm_num) (board_width_le T) sdiff_subset hN
    (fun i => adaptedTo_weaken (adaptedTo_relFamily T (ρ i) (hexp i) hk hck) sdiff_subset)
    (fun i Q hQ _ => (H i).avoids Q hQ) hspread' (by
      rcases le_total w 3 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega) hrig hK (fun Q hQ hQF' => ?_) hemp
  · calc 2 ^ b ≤ 2 * L'.length := hfl
      _ ≤ 2 * blowR 24 Xs.card L.length := Nat.mul_le_mul_left _ hlen
  · have hQb : Q ∈ board T := hK.erased_subset hQ
    refine (mem_sdiff.mp hQF').2 (mem_filter.mpr ⟨hQb, ?_⟩)
    rcases hD' Q hQ with h | ⟨q, hq, h⟩
    · obtain ⟨x, hx, hxQ⟩ := hD Q h
      exact ⟨x, subset_xorClosure T X hx, hxQ⟩
    · obtain ⟨-, a, ha⟩ := mem_readers.mp h
      exact ⟨q, mem_toList.mp hq, Cnf.mem_support_of_fixed ha⟩

end XorRelease

end Redundancy
