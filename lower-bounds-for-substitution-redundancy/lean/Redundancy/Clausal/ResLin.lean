import Redundancy.OtherSystems.ResLinTseitin
import Redundancy.Clausal.ParitySystems

/-!
# Res(⊕) on clauses

The tree-like Res(⊕) of `Definitions/OtherSystems.lean` and the library's Res(⊕) agree, and parity
systems have linear tree-like Res(⊕) refutations. Serves Proposition 11(a).
-/

namespace Redundancy.Clausal


open Redundancy.SolverCertificates Redundancy.NearAutomorphism

variable {n : ℕ}

open Classical in

noncomputable def oppEq (e : XorEq n) : LinEq n :=
  ⟨Finset.univ.filter fun i => e.coef i = 1, !decide (e.rhs = 1)⟩

noncomputable def lineOf (A : XorLine n) : LinClause n := (A.map oppEq).toFinset

theorem mem_lineOf {A : XorLine n} {e' : LinEq n} : e' ∈ lineOf A ↔ ∃ e ∈ A, oppEq e = e' := by
  simp [lineOf]

theorem oppEq_holds (e : XorEq n) (v : Fin n → Bool) : (oppEq e).Holds v ↔ ¬ e.Holds v := by
  classical
  have hmul : ∀ (c : ZMod 2) (b : Bool), c * bitVal b = if c = 1 ∧ b = true then 1 else 0 := by
    decide
  have hsum : ∑ i, e.coef i * bitVal (v i) =
      (((Finset.univ.filter fun i => e.coef i = 1).filter fun x => v x = true).card : ZMod 2) := by
    rw [Finset.filter_filter, Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun i _ => hmul _ _
  unfold LinEq.Holds XorEq.Holds
  rw [hsum]
  change (Odd ((Finset.univ.filter fun i => e.coef i = 1).filter fun x => v x = true).card ↔
    (!decide (e.rhs = 1)) = true) ↔ _
  rw [← ZMod.natCast_eq_one_iff_odd]
  generalize ((((Finset.univ.filter fun i => e.coef i = 1).filter fun x => v x = true).card :
    ℕ) : ZMod 2) = s
  generalize e.rhs = r
  revert s r
  decide

theorem linSatisfies_lineOf (A : XorLine n) (v : Fin n → Bool) :
    LinSatisfies v (lineOf A) ↔ ¬ A.Sol v := by
  unfold LinSatisfies XorLine.Sol
  constructor
  · rintro ⟨e', he', hv⟩ hall
    obtain ⟨e, he, rfl⟩ := mem_lineOf.mp he'
    exact (oppEq_holds e v).mp hv (hall e he)
  · intro h
    by_contra hcon
    refine h fun e he => ?_
    by_contra hne
    exact hcon ⟨oppEq e, mem_lineOf.mpr ⟨e, he, rfl⟩, (oppEq_holds e v).mpr hne⟩

theorem oppEq_flip (e : XorEq n) : oppEq e.flip = (oppEq e).neg := by
  have h : ∀ r : ZMod 2, (!decide (r + 1 = 1)) = !(!decide (r = 1)) := by decide
  unfold oppEq LinEq.neg XorEq.flip
  rw [h]

theorem oppEq_unit (i : Fin n) (b : Bool) : oppEq (XorEq.unit i b) = ⟨{i}, !b⟩ := by
  classical
  have h1 : (Finset.univ.filter fun j => (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j = 1) =
      {i} := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj]
  have h2 : decide (bitVal b = 1) = b := by cases b <;> decide
  unfold oppEq XorEq.unit
  rw [h1, h2]

theorem lineOf_toXorLine (P : Pattern n) : lineOf P.toXorLine = (clauseOf P).image litEq := by
  ext e'
  simp only [mem_lineOf, Pattern.toXorLine, List.mem_map, Finset.mem_toList, Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨ib, hib, rfl⟩, rfl⟩
    exact ⟨(ib.1, !ib.2), mem_clauseOf.mpr (by simpa [Lit.neg] using hib), (oppEq_unit _ _).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨_, ⟨l.neg, mem_clauseOf.mp hl, rfl⟩, ?_⟩
    rw [oppEq_unit]
    simp [litEq, Redundancy.Lit.neg]

theorem linSatisfies_mono {C C' : LinClause n} (h : C ⊆ C') {v : Fin n → Bool}
    (hv : LinSatisfies v C) : LinSatisfies v C' := by
  obtain ⟨e, he, hh⟩ := hv
  exact ⟨e, h he, hh⟩

theorem resXor_bridge {F : Finset (Pattern n)} {A : XorLine n} (t : XorTree F A) :
    ∃ s, TreeResLin (F.image clauseOf) (lineOf A) s ∧ s ≤ 2 * t.size := by
  classical
  induction t with
  | ax hP =>
    rw [lineOf_toXorLine]
    exact ⟨1, .axiom_ (Finset.mem_image_of_mem _ hP), by simp [XorTree.size]⟩
  | weaken t h ih =>
    obtain ⟨s, hs, hle⟩ := ih
    refine ⟨s + 1, .weaken hs fun v hv =>
      (linSatisfies_lineOf _ v).mpr fun hsol => (linSatisfies_lineOf _ v).mp hv (h v hsol), ?_⟩
    simp only [XorTree.size]
    omega
  | @resolve A A₀ A₁ e t₀ t₁ he₀ he₁ h₀ h₁ ih₀ ih₁ =>
    obtain ⟨s₀, hs₀, hle₀⟩ := ih₀
    obtain ⟨s₁, hs₁, hle₁⟩ := ih₁
    set e' := oppEq e
    have m₀ : e' ∈ lineOf A₀ := mem_lineOf.mpr ⟨e, he₀, rfl⟩
    have m₁ : e'.neg ∈ lineOf A₁ := mem_lineOf.mpr ⟨e.flip, he₁, oppEq_flip e⟩
    have r₀ : insert e' ((lineOf A₀).erase e') = lineOf A₀ := Finset.insert_erase m₀
    have r₁ : insert e'.neg ((lineOf A₁).erase e'.neg) = lineOf A₁ := Finset.insert_erase m₁
    rw [← r₀] at hs₀
    rw [← r₁] at hs₁
    have hres := TreeResLin.resolve e' hs₀ hs₁
    have hsub : (lineOf A₀).erase e' ∪ (lineOf A₁).erase e'.neg ⊆ lineOf A := by
      intro g hg
      rcases Finset.mem_union.mp hg with hg | hg
      · obtain ⟨hne, hg⟩ := Finset.mem_erase.mp hg
        obtain ⟨f, hf, rfl⟩ := mem_lineOf.mp hg
        rcases h₀ f hf with rfl | hA
        · exact absurd rfl hne
        · exact mem_lineOf.mpr ⟨f, hA, rfl⟩
      · obtain ⟨hne, hg⟩ := Finset.mem_erase.mp hg
        obtain ⟨f, hf, rfl⟩ := mem_lineOf.mp hg
        rcases h₁ f hf with rfl | hA
        · exact absurd (oppEq_flip e) hne
        · exact mem_lineOf.mpr ⟨f, hA, rfl⟩
    refine ⟨s₀ + s₁ + 1 + 1, .weaken hres fun v hv => linSatisfies_mono hsub hv, ?_⟩
    simp only [XorTree.size]
    omega

theorem board_resXor {m : ℕ} {T : ParityBoard n (Fin m)} {D : Finset (Fin m)}
    (hD : OddDependency T D) : ∃ s, TreeResLin (xorOf T).cnf ∅ s ∧ s ≤ 32 * m + 6 := by
  classical
  obtain ⟨t, ht⟩ := T.exists_xorTree_of_fullCover hD.fullCover
  obtain ⟨s, h, hs⟩ := resXor_bridge t
  have ht' : t.size ≤ 16 * m + 3 := by simpa [Fintype.card_fin] using ht
  replace hs : s ≤ 32 * m + 6 := by omega
  have e : lineOf ([] : XorLine n) = ∅ := by simp [lineOf]
  rw [T.xorBoard_eq_board, ← cnf_eq, e] at h
  exact ⟨s, h, hs⟩

end Redundancy.Clausal
