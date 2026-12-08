import Redundancy.Deletion.DRATLower
import Redundancy.InPlace.Restrict
import Redundancy.Bridge.RestrictionGadget
import Redundancy.InPlace.Equivalence
import Redundancy.Foundations.Magnification
import Redundancy.Clausal.Parity.Frontier

/-!
# Extended resolution on clauses and in-place extended resolution

A textbook extended resolution refutation is an extended resolution refutation of the library with
at most twice the size, with the same list of definitions; DRAT⁻ refutations of Buss and Thapen are
runs of the library with one-literal witnesses; and "DRAT⁻ simulates extended resolution" is
equivalent to "in-place extended resolution on the formula's own names does". Serves Corollary 8 and
Proposition 11(b).
-/

namespace Redundancy.Clausal.ER

open Finset

section Faces

open DeletionLemmas Cnf DRATvsER

variable {n : ℕ}

theorem cnfOf_pats {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) :
    Systems.cnfOf (Clausal.pats F) = F := by
  classical
  have hF' : ∀ C ∈ F, ¬ Taut C := hF
  have h := Clausal.Parity.image_clauseOf_pats F
  rw [Finset.filter_false_of_mem hF', Finset.sdiff_empty] at h
  exact h

theorem card_pats {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) :
    (Clausal.pats F).card = F.card := by
  conv_rhs => rw [← cnfOf_pats hF]
  exact (Finset.card_image_of_injective _ Clausal.clauseOf_injective).symm

theorem empty_mem_pats {Γ : CNF n} (h : (∅ : Clause n) ∈ Γ) :
    Pattern.empty n ∈ Clausal.pats Γ := by
  rw [Clausal.mem_pats, Clausal.clauseOf_empty]
  exact h

/-- **A DRAT refutation of Buss and Thapen is a `DelChecked OneLitOrId` derivation of the library**,
step for
step: a RUP line is checked with the identity, a RAT line on `p = (x, b)` with `x := b`. The
variables of the lines are not restricted. -/
theorem delChecked_of_dRefutation {base : Finset (Pattern n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n) (k : ℕ),
      DelChecked OneLitOrId base (Clausal.pats Γ) k →
      Systems.DRefutationOf (Step .RAT) F Γ E →
      ∃ (G : Finset (Pattern n)) (k' : ℕ), DelChecked OneLitOrId base G k' ∧
        Pattern.empty n ∈ G ∧ k' ≤ k + E.length
  | [], Γ, k, hd, hE => ⟨_, k, hd, empty_mem_pats hE, by simp⟩
  | .add C :: E, Γ, k, hd, hE => by
    obtain ⟨ht, -, hinf, hE'⟩ := hE
    have hp : Clausal.pats (insert C Γ) = insert (Clausal.patOf C ht) (Clausal.pats Γ) :=
      Clausal.Parity.pats_insert ht
    have hstep : DelChecked OneLitOrId base (Clausal.pats (insert C Γ)) (k + 1) := by
      rw [hp]
      rcases hinf with hr | ⟨p, hr⟩
      · exact .subst (LitSubst.id n) (Or.inl rfl) hd
          (Systems.srCheck_id_of_rup (by rwa [Clausal.clauseOf_patOf]))
      · exact .subst (constAt p.1 p.2) (Or.inr ⟨_, _, rfl⟩) hd
          (Systems.srCheck_constAt_of_ratAt (by rwa [Clausal.clauseOf_patOf]))
    obtain ⟨G, k', h1, h2, h3⟩ := delChecked_of_dRefutation E _ _ hstep hE'
    exact ⟨G, k', h1, h2, by rw [List.length_cons]; omega⟩
  | .del C :: E, Γ, k, hd, hE => by
    obtain ⟨-, hE'⟩ := hE
    by_cases ht : Taut C
    · have hp : Clausal.pats (Γ.erase C) = Clausal.pats Γ := Clausal.Parity.pats_erase_taut ht
      rw [← hp] at hd
      obtain ⟨G, k', h1, h2, h3⟩ := delChecked_of_dRefutation E _ _ hd hE'
      exact ⟨G, k', h1, h2, by rw [List.length_cons]; omega⟩
    · have hp : Clausal.pats (Γ.erase C) = (Clausal.pats Γ).erase (Clausal.patOf C ht) :=
        Clausal.Parity.pats_erase ht
      have hstep : DelChecked OneLitOrId base (Clausal.pats (Γ.erase C)) (k + 1) := by
        rw [hp]
        exact .del _ hd
      obtain ⟨G, k', h1, h2, h3⟩ := delChecked_of_dRefutation E _ _ hstep hE'
      exact ⟨G, k', h1, h2, by rw [List.length_cons]; omega⟩

end Faces

/-! ### Clausal extended resolution is extended resolution of the library -/

section Clausal

variable {N : ℕ}

theorem mem_defClauses (z a b : Fin N) (g : Bool → Bool → Bool) (v : Fin N → Bool)
    (h : v z ≠ g (v a) (v b)) :
    (({z, a, b} : Finset (Fin N)).image fun i => (i, !v i)) ∈ defClauses z a b g :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem var_of_mem_defClauses {z a b : Fin N} {g : Bool → Bool → Bool} {B : Clause N}
    (hB : B ∈ defClauses z a b g) {l : Lit N} (hl : l ∈ B) :
    l.1 = z ∨ l.1 = a ∨ l.1 = b := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
  simpa using hi

theorem not_taut_defClauses {z a b : Fin N} {g : Bool → Bool → Bool} {B : Clause N}
    (hB : B ∈ defClauses z a b g) : ¬ Taut B := by
  rw [Clausal.Parity.defClauses_eq] at hB
  obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hB
  exact Clausal.not_tautology_clauseOf P

/-- The clause `z ∨ ā ∨ b̄` of the textbook extension is a definition clause of the gate
`z ↔ a ∧ b`. -/
theorem ext3_mem {z x y : Fin N} {s t : Bool} (hxz : x ≠ z) (hyz : y ≠ z)
    (hst : y = x → t = s) :
    ({(z, true), (x, !s), (y, !t)} : Clause N) ∈
      defClauses z x y (erAnd s t) := by
  have hy : (if y = z then false else if y = x then s else t) = t := by
    rw [if_neg hyz]
    split_ifs with h
    · exact (hst h).symm
    · rfl
  have h := mem_defClauses z x y (erAnd s t)
    (fun i => if i = z then false else if i = x then s else t) (by
      simp only [if_true, if_neg hxz, hy, erAnd]
      simp)
  have e : (({z, x, y} : Finset (Fin N)).image fun i =>
      (i, !(if i = z then false else if i = x then s else t))) =
      ({(z, true), (x, !s), (y, !t)} : Clause N) := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [if_true, if_neg hxz, hy, Bool.not_false]
  rwa [e] at h

/-- The clause `z̄ ∨ a` of the textbook extension follows from the definition clauses of any
gate that is false when `a` is false, by one resolution step. -/
theorem ext1_res {z x y : Fin N} {s : Bool} {g : Bool → Bool → Bool} (hxz : x ≠ z)
    (hyz : y ≠ z) (hg : ∀ β, g (!s) β = false) {Δ : CNF N}
    (hΔ : defClauses z x y g ⊆ Δ) :
    ResStep Δ ({(z, false), (x, s)} : Clause N) := by
  refine ⟨Clausal.not_taut2 (fun h : z = x => hxz h.symm), ?_⟩
  have key : ∀ β : Bool, (({z, x, y} : Finset (Fin N)).image fun i =>
      (i, !(if i = z then true else if i = x then !s else β))) ∈ Δ := fun β =>
    hΔ (mem_defClauses z x y g _ (by
      simp only [if_true, if_neg hxz]
      rw [hg]
      simp))
  by_cases hyx : y = x
  · subst hyx
    refine Or.inl ⟨_, key true, ?_⟩
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [if_true, if_neg hxz, Bool.not_true, Bool.not_not]
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl ⊢
    tauto
  · have e : ∀ β : Bool, (({z, x, y} : Finset (Fin N)).image fun i =>
        (i, !(if i = z then true else if i = x then !s else β))) =
        ({(z, false), (x, s), (y, !β)} : Clause N) := fun β => by
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      simp only [if_true, if_neg hxz, if_neg hyz, if_neg hyx, Bool.not_true, Bool.not_not]
    have k0 := key false
    have k1 := key true
    rw [e] at k0 k1
    refine Or.inr ⟨(y, true), _, k0, _, k1, by simp, by simp [Lit.neg], ?_, ?_⟩
    · intro l hl
      obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
      simp only [Finset.mem_insert, Finset.mem_singleton, Bool.not_false] at hl ⊢
      tauto
    · intro l hl
      obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
      simp only [Finset.mem_insert, Finset.mem_singleton, Bool.not_true, Lit.neg]
        at hl hne ⊢
      tauto

theorem defClauses_swap (z x y : Fin N) (g : Bool → Bool → Bool) :
    defClauses z x y g = defClauses z y x fun α β => g β α := by
  unfold defClauses
  have e : ({z, x, y} : Finset (Fin N)) = {z, y, x} := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [e]

theorem resStep_mono {Δ Δ' : CNF N} (h : Δ ⊆ Δ') {C : Clause N}
    (hs : ResStep Δ C) : ResStep Δ' C := by
  obtain ⟨ht, ⟨B, hB, hsub⟩ | ⟨p, B₀, hB₀, B₁, hB₁, h1, h2, h3, h4⟩⟩ := hs
  · exact ⟨ht, Or.inl ⟨B, h hB, hsub⟩⟩
  · exact ⟨ht, Or.inr ⟨p, B₀, h hB₀, B₁, h hB₁, h1, h2, h3, h4⟩⟩

/-- The definitions made by a run of extended resolution on faces, in order: the defined
variable, the two variables read and the gate. -/
def faceExts : List (FaceERStep N) → List (Fin N × Fin N × Fin N × (Bool → Bool → Bool))
  | [] => []
  | .sieve _ :: L => faceExts L
  | .extend z a b g :: L => (z, a, b, g) :: faceExts L

/-- The definitions made by an extended resolution refutation on clauses, in the same form: the
extension `z ↔ (a ∧ b)` reads the variables of `a` and `b` through the gate `erAnd`. -/
def clauseExts : List (ERStep N) → List (Fin N × Fin N × Fin N × (Bool → Bool → Bool))
  | [] => []
  | .line _ :: E => clauseExts E
  | .ext z a b :: E => (z, a.1, b.1, erAnd a.2 b.2) :: clauseExts E

/-- **A textbook extended resolution refutation is an extended resolution refutation of the
library**, in the same cube, with at most twice the size: a resolution line is a sieve line, an
extension `z ↔ a ∧ b` is the definition of `z` by the gate "and" (four lines) followed by two
sieve lines for `z̄ ∨ a` and `z̄ ∨ b`. `Δ` is the set of clauses present on the library side:
it subsumes the textbook set `Γ` and uses no other variables. -/
theorem erChecked_of_textbook : ∀ (E : List (ERStep N)) (Γ Δ : CNF N),
    (∀ C ∈ Δ, ¬ Taut C) → (∀ C ∈ Γ, ∃ B ∈ Δ, B ⊆ C) →
    (∀ B ∈ Δ, ∀ l ∈ B, ∃ C ∈ Γ, ∃ l' ∈ C, l'.1 = l.1) → ERRefutes Γ E →
    ∃ L : List (FaceERStep N), ERChecked (Clausal.pats Δ) L ∧
      Pattern.empty N ∈ erFamily (Clausal.pats Δ) L ∧ faceERSize L ≤ 2 * erSize E ∧
      faceExts L = clauseExts E
  | [], Γ, Δ, _, hsub, _, hE => by
    obtain ⟨B, hB, hB0⟩ := hsub _ hE
    rw [Finset.subset_empty] at hB0
    subst hB0
    exact ⟨[], trivial, empty_mem_pats hB, by simp [faceERSize], rfl⟩
  | .line A :: E, Γ, Δ, hΔ, hsub, hvars, hE => by
    obtain ⟨ht, ⟨x, C₀, hC₀, C₁, hC₁, h0, h1, hA⟩, hrest⟩ := hE
    obtain ⟨B₀, hB₀, hs₀⟩ := hsub C₀ hC₀
    obtain ⟨B₁, hB₁, hs₁⟩ := hsub C₁ hC₁
    have hstep : ResStep Δ A := by
      refine ⟨ht, ?_⟩
      rw [hA]
      by_cases m0 : (x, true) ∈ B₀
      · by_cases m1 : (x, false) ∈ B₁
        · exact Or.inr ⟨(x, true), B₀, hB₀, B₁, hB₁, m0, m1,
            (Finset.erase_subset_erase _ hs₀).trans Finset.subset_union_left,
            (Finset.erase_subset_erase _ hs₁).trans Finset.subset_union_right⟩
        · exact Or.inl ⟨B₁, hB₁, fun l hl => Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨fun e => m1 (e ▸ hl), hs₁ hl⟩)⟩
      · exact Or.inl ⟨B₀, hB₀, fun l hl => Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun e => m0 (e ▸ hl), hs₀ hl⟩)⟩
    obtain ⟨L, hL, he, hlen, hx⟩ := erChecked_of_textbook E (insert A Γ) (insert A Δ)
      (fun C hC => by
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact ht
        · exact hΔ C hC)
      (fun C hC => by
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact ⟨C, Finset.mem_insert_self _ _, subset_rfl⟩
        · obtain ⟨B, hB, hBC⟩ := hsub C hC
          exact ⟨B, Finset.mem_insert_of_mem hB, hBC⟩)
      (fun B hB l hl => by
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact ⟨B, Finset.mem_insert_self _ _, l, hl, rfl⟩
        · obtain ⟨C, hC, l', hl', e⟩ := hvars B hB l hl
          exact ⟨C, Finset.mem_insert_of_mem hC, l', hl', e⟩) hrest
    have hp : Clausal.pats (insert A Δ) = insert (Clausal.patOf A ht) (Clausal.pats Δ) :=
      Clausal.Parity.pats_insert ht
    rw [hp] at hL he
    refine ⟨.sieve (Clausal.patOf A ht) :: L, ⟨Clausal.Parity.resStep_sieve hΔ hstep, hL⟩, he,
      ?_, hx⟩
    simp only [faceERSize, List.map_cons, List.sum_cons, FaceERStep.lines,
        erSize] at hlen ⊢
    omega
  | .ext z a b :: E, Γ, Δ, hΔ, hsub, hvars, hE => by
    obtain ⟨haz, hbz, hab, hfresh, hrest⟩ := hE
    obtain ⟨x, s⟩ := a
    obtain ⟨y, t⟩ := b
    simp only at haz hbz
    have hst : y = x → t = s := by
      rintro rfl
      by_contra hne
      refine hab ?_
      simp only [Lit.neg, Prod.mk.injEq, true_and]
      cases s <;> cases t <;> simp_all
    set Δ₁ : CNF N := Δ ∪ defClauses z x y (erAnd s t) with hΔ₁
    have hdef : defClauses z x y (erAnd s t) ⊆ Δ₁ := Finset.subset_union_right
    have hΔ₁nt : ∀ C ∈ Δ₁, ¬ Taut C := fun C hC => by
      rcases Finset.mem_union.mp hC with hC | hC
      · exact hΔ C hC
      · exact not_taut_defClauses hC
    set K₁ : Clause N := {(z, false), (x, s)} with hK₁
    set K₂ : Clause N := {(z, false), (y, t)} with hK₂
    have r1 : ResStep Δ₁ K₁ :=
      ext1_res (hxz := haz) (hyz := hbz) (g := erAnd s t) (by intro β; cases s <;> simp [erAnd])
        hdef
    have r2 : ResStep (insert K₁ Δ₁) K₂ := by
      refine resStep_mono (Finset.subset_insert _ _) ?_
      refine ext1_res (hxz := hbz) (hyz := haz) (g := fun α β => erAnd s t β α)
        (by intro β; cases t <;> cases β <;> cases s <;> simp [erAnd]) ?_
      rw [← defClauses_swap]
      exact hdef
    have hfreshΔ : ∀ P ∈ Clausal.pats Δ, z ∉ P.support := by
      intro P hP hz
      obtain ⟨c, hc⟩ := (P.mem_support_iff z).mp hz
      have hl : ((z, !c) : Lit N) ∈ Clausal.clauseOf P := by
        rw [Clausal.mem_clauseOf]
        simpa [Lit.neg] using hc
      obtain ⟨C, hC, l', hl', e⟩ := hvars _ (Clausal.mem_pats.mp hP) _ hl
      exact hfresh C hC l' hl' e
    have hp1 : Clausal.pats Δ₁ = Clausal.pats Δ ∪ defBlankets z x y (erAnd s t) := by
      have e1 : Clausal.pats (Δ ∪ defClauses z x y (erAnd s t)) =
          Clausal.pats Δ ∪ Clausal.pats (defClauses z x y (erAnd s t)) :=
        Clausal.Parity.pats_union _ _
      rw [hΔ₁, e1, Clausal.Parity.defClauses_eq]
      exact congrArg _ (Systems.pats_cnfOf _)
    have ht1 : ¬ Taut K₁ := r1.1
    have ht2 : ¬ Taut K₂ := r2.1
    have hΔ₂nt : ∀ C ∈ insert K₁ Δ₁, ¬ Taut C := fun C hC => by
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact ht1
      · exact hΔ₁nt C hC
    obtain ⟨L, hL, he, hlen, hx⟩ := erChecked_of_textbook E
      (Γ ∪ Clausal.extClauses z (x, s) (y, t)) (insert K₂ (insert K₁ Δ₁))
      (fun C hC => by
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact ht2
        · exact hΔ₂nt C hC)
      (fun C hC => by
        rcases Finset.mem_union.mp hC with hC | hC
        · obtain ⟨B, hB, hBC⟩ := hsub C hC
          exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ hB)), hBC⟩
        · simp only [Clausal.extClauses, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl | rfl
          · exact ⟨K₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), subset_rfl⟩
          · exact ⟨K₂, Finset.mem_insert_self _ _, subset_rfl⟩
          · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hdef (ext3_mem haz hbz hst))), subset_rfl⟩)
      (fun B hB l hl => by
        have m1 : K₁ ∈ Γ ∪ Clausal.extClauses z (x, s) (y, t) :=
          Finset.mem_union_right _ (Clausal.ext_mem1 z (x, s) (y, t))
        have m2 : K₂ ∈ Γ ∪ Clausal.extClauses z (x, s) (y, t) :=
          Finset.mem_union_right _ (Clausal.ext_mem2 z (x, s) (y, t))
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact ⟨_, m2, l, hl, rfl⟩
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact ⟨_, m1, l, hl, rfl⟩
        rcases Finset.mem_union.mp hB with hB | hB
        · obtain ⟨C, hC, l', hl', e⟩ := hvars B hB l hl
          exact ⟨C, Finset.mem_union_left _ hC, l', hl', e⟩
        · rcases var_of_mem_defClauses hB hl with e | e | e
          · exact ⟨_, m1, (z, false), by simp [hK₁], e.symm⟩
          · exact ⟨_, m1, (x, s), by simp [hK₁], e.symm⟩
          · exact ⟨_, m2, (y, t), by simp [hK₂], e.symm⟩) hrest
    have hp2 : Clausal.pats (insert K₂ (insert K₁ Δ₁)) =
        insert (Clausal.patOf K₂ ht2) (insert (Clausal.patOf K₁ ht1) (Clausal.pats Δ₁)) :=
      (Clausal.Parity.pats_insert ht2).trans (congrArg _ (Clausal.Parity.pats_insert ht1))
    have hp3 : Clausal.pats (insert K₁ Δ₁) = insert (Clausal.patOf K₁ ht1) (Clausal.pats Δ₁) :=
      Clausal.Parity.pats_insert ht1
    rw [hp2, hp1] at hL he
    refine ⟨.extend z x y (erAnd s t) :: .sieve (Clausal.patOf K₁ ht1) ::
      .sieve (Clausal.patOf K₂ ht2) :: L, ⟨⟨haz, hbz, hfreshΔ⟩, ?_, ?_, hL⟩, he, ?_,
      congrArg _ hx⟩
    · have h1 : FamilySieveStep (Clausal.pats Δ₁) (Clausal.patOf K₁ ht1) :=
        Clausal.Parity.resStep_sieve hΔ₁nt r1
      rw [hp1] at h1
      exact h1
    · have h2 : FamilySieveStep (Clausal.pats (insert K₁ Δ₁)) (Clausal.patOf K₂ ht2) :=
        Clausal.Parity.resStep_sieve hΔ₂nt r2
      rw [hp3, hp1] at h2
      exact h2
    · simp only [faceERSize, List.map_cons, List.sum_cons, FaceERStep.lines,
        erSize] at hlen ⊢
      omega

end Clausal

/-! ### "DRAT⁻ polynomially simulates ER" for textbook ER and formulas in which every variable
occurs -/

section Sim

open DeletionLemmas Cnf DRATvsER DRATLower InPlaceER

variable {n : ℕ}

/-- Unit faces on variables that no face reads are RAT lines. -/
theorem add_unread_units (F : Finset (Pattern n)) : ∀ T : Finset (Fin n),
    (∀ x ∈ T, ∀ P ∈ F, x ∉ P.support) →
      DelChecked OneLitOrId F (F ∪ T.image fun x => DRATvsER.unitFace (x, true)) T.card := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simpa using (DelChecked.start : DelChecked OneLitOrId F F 0)
  | @insert a T ha ih =>
    intro hT
    have ih' := ih fun x hx => hT x (mem_insert_of_mem hx)
    rw [image_insert, union_insert, card_insert_of_notMem ha]
    refine .subst (constAt a true) (oneLitOrId_const _ _ _) ih' (srCheck_of_unread
      (DRATvsER.mem_unitFace_fixed.mpr rfl) fun Q hQ => ?_)
    rcases mem_union.mp hQ with hQ | hQ
    · exact hT a (mem_insert_self _ _) Q hQ
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hQ
      intro hx
      have e : a = t := DRATvsER.mem_unitFace_support.mp hx
      exact ha (e ▸ ht)

/-- **DRAT⁻ polynomially simulates textbook ER** with bound `q`, on formulas in which every variable
occurs: a textbook ER refutation of `F` read over `N ≥ n` variables, of size `s`, gives a DRAT⁻
refutation of `F` (Buss and Thapen's system) with at most `q (N + |F| + s)` steps. -/
def DratSimTB (q : ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
    (∀ x, Occurs F x) → ∀ E : List (ERStep N),
      ERRefutes (embed h F) E →
        ∃ D : List (DStep n), Systems.DRefutation .RAT F D ∧
          D.length ≤ q (N + F.card + erSize E)

/-- **In-place ER on the formula's own names polynomially simulates textbook ER** with bound `q`. -/
def InPlaceSimTB (q : ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n), (∀ C ∈ F, ¬ Taut C) →
    (∀ x, Occurs F x) → ∀ E : List (ERStep N),
      ERRefutes (embed h F) E →
        ∃ (G : Finset (Pattern n)) (k : ℕ), ERLive univ (Clausal.pats F) G k ∧
          Pattern.empty n ∈ G ∧ k ≤ q (N + F.card + erSize E)

/-- The statement on formulas in which every variable occurs gives the statement of the
library, on cubes that may have unread variables: add the unit clause `x` for each unread variable
`x` (a RAT line), move the ER refutation off the unread variables (`Magnify.erRefutes_place`),
translate it to textbook ER (`Clausal.er_translate`). -/
theorem dratSimulatesER_of_tb {q : ℕ → ℕ} (hmono : Monotone q) (hq : DratSimTB q) :
    DRATSimulatesER fun x => x + q (7 * x) := by
  intro n N h F L hL
  classical
  set U : Finset (Fin n) := univ.filter fun x => ∀ P ∈ F, x ∉ P.support with hU
  set F' : Finset (Pattern n) := F ∪ U.image fun x => DRATvsER.unitFace (x, true) with hF'
  have hpre := add_unread_units F U (fun x hx => (mem_filter.mp hx).2)
  have hlift : F.image (Pattern.lift (Function.Embedding.refl _)) ⊆ F' := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP
    have e : Q.lift (Function.Embedding.refl _) = Q := Pattern.eq_of_fixed_eq (by
      show Q.fixed.image (fun ib => ((Function.Embedding.refl _) ib.1, ib.2)) = Q.fixed
      simp)
    rw [e]
    exact mem_union_left _ hQ
  obtain ⟨L', hL', hsz⟩ :=
    Magnify.erRefutes_place (cubeEmb h) hL (Function.Embedding.refl _) hlift
  obtain ⟨E', hE', hsz'⟩ := Clausal.er_translate _ L' hL'
  have h3 : n ≤ 3 * (n + N) := by omega
  have e : embed h3 (Systems.cnfOf F') =
      ((F'.image (Pattern.lift (cubeEmb (Nat.le_add_right n N)))).image fun P =>
        (Clausal.clauseOf P).image fun l =>
          ((Fin.castLE (by omega) l.1 : Fin (3 * (n + N))), l.2)) := by
    rw [embed, Systems.cnfOf, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun P _ => ?_
    simp only [Function.comp_apply, Clausal.clauseOf_lift, Finset.image_image]
    rfl
  rw [← e] at hE'
  have hocc : ∀ x, Occurs (Systems.cnfOf F') x := by
    intro x
    by_cases hx : x ∈ U
    · refine ⟨_, mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hx)), true, ?_⟩
      rw [Clausal.mem_clauseOf]
      exact DRATvsER.mem_unitFace_fixed.mpr rfl
    · have hx' : ∃ P ∈ F, x ∈ P.support := by
        by_contra hno
        push Not at hno
        exact hx (mem_filter.mpr ⟨mem_univ _, hno⟩)
      obtain ⟨P, hP, hxP⟩ := hx'
      obtain ⟨c, hc⟩ := (P.mem_support_iff x).mp hxP
      refine ⟨_, mem_image_of_mem _ (mem_union_left _ hP), !c, ?_⟩
      rw [Clausal.mem_clauseOf]
      simpa [Lit.neg] using hc
  obtain ⟨D, hD, hDl⟩ := hq n _ h3 _ (Systems.not_tautology_cnfOf F') hocc E' hE'
  obtain ⟨G, k, hG, he, hk⟩ := delChecked_of_dRefutation (base := F') D (Systems.cnfOf F') 0
    (by rw [Systems.pats_cnfOf]; exact .start) hD
  refine ⟨G, U.card + k, hpre.trans hG, he, ?_⟩
  have hUc : U.card ≤ n := by simpa using card_le_univ U
  have hc : (Systems.cnfOf F').card ≤ F.card + n :=
    card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans hUc) _))
  have hD2 : D.length ≤ q (7 * (N + F.card + faceERSize L)) := hDl.trans (hmono (by omega))
  show U.card + k ≤ N + F.card + faceERSize L + q (7 * (N + F.card + faceERSize L))
  omega

/-- In-place ER in the own cube simulating the ER of the library simulates textbook ER. -/
theorem inPlaceSimTB_of_extSpaceSim {q : ℕ → ℕ} (hmono : Monotone q)
    (hq : ERSpace.ExtSpaceSim q) : InPlaceSimTB fun x => q (2 * x) := by
  intro n N h F hF _ E hE
  have hemb : embed h F =
      Systems.cnfOf ((Clausal.pats F).image (Pattern.lift (cubeEmb h))) := by
    rw [← Systems.embed_cnfOf, cnfOf_pats hF]
  have hnt : ∀ C ∈ embed h F, ¬ Taut C := by
    rw [hemb]
    exact Systems.not_tautology_cnfOf _
  obtain ⟨L, hL, he, hlen, -⟩ := erChecked_of_textbook E _ (embed h F) hnt
    (fun C hC => ⟨C, hC, subset_rfl⟩) (fun B hB l hl => ⟨B, hB, l, hl, rfl⟩) hE
  have hp : Clausal.pats (embed h F) =
      (Clausal.pats F).image (Pattern.lift (cubeEmb h)) := by
    rw [hemb]
    exact Systems.pats_cnfOf _
  rw [hp] at hL he
  obtain ⟨G, k, hG, heG, hk⟩ := hq n N h (Clausal.pats F) L ⟨hL, he⟩
  exact ⟨G, k, hG, heG, hk.trans (hmono (by rw [card_pats hF]; omega))⟩

/-- In-place ER on the own names lies inside DRAT⁻ (`ERLive.dratMinus`). -/
theorem dratSimTB_of_inPlaceSimTB {q : ℕ → ℕ} (hq : InPlaceSimTB q) : DratSimTB q := by
  intro n N h F hF hocc E hE
  obtain ⟨G, k, hG, he, hk⟩ := hq n N h F hF hocc E hE
  obtain ⟨k', hk', h2⟩ := hG.dratMinus
  have hcnf := cnfOf_pats hF
  obtain ⟨D, hD, hlen⟩ := Systems.dRefutation_of_delChecked_oneLit (R := .RAT)
    (by simp [Rule.rank]) (by rw [hcnf]; exact hocc) h2 he
  rw [hcnf] at hD
  exact ⟨D, hD, by omega⟩

/-- **DRAT⁻ polynomially simulates textbook ER iff in-place ER on the formula's own names
does**, for formulas in which every variable occurs. -/
theorem dratSimTB_iff :
    (∃ q, PolyBound q ∧ DratSimTB q) ↔ ∃ q, PolyBound q ∧ InPlaceSimTB q := by
  constructor
  · rintro ⟨q, ⟨C, k, hC⟩, hq⟩
    have hq0 : DratSimTB fun x => C * (x + 1) ^ k := fun n N h F hF hocc E hE => by
      obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
      exact ⟨D, hD, hl.trans (hC _)⟩
    have hm0 : Monotone fun x : ℕ => C * (x + 1) ^ k := fun a b hab => by
      show C * (a + 1) ^ k ≤ C * (b + 1) ^ k
      gcongr
    have hm1 : Monotone fun x : ℕ => x + C * (7 * x + 1) ^ k := fun a b hab => by
      show a + C * (7 * a + 1) ^ k ≤ b + C * (7 * b + 1) ^ k
      gcongr
    have hp1 : PolyBound fun x : ℕ => x + C * (7 * x + 1) ^ k :=
      polyBound_add polyBound_id (polyBound_comp (f := fun x => C * (x + 1) ^ k)
        ⟨C, k, fun _ => le_rfl⟩ (polyBound_mul (polyBound_const 7) polyBound_id))
    obtain ⟨C', k', hC'⟩ := polyBound_ipBound hp1
    have hext := extSpaceSim_of_dratSimulatesER hm1 (dratSimulatesER_of_tb hm0 hq0)
    have hext2 : ERSpace.ExtSpaceSim fun x => C' * (x + 1) ^ k' := fun n N h F L hL => by
      obtain ⟨G, j, a, b, c⟩ := hext n N h F L hL
      exact ⟨G, j, a, b, c.trans (hC' _)⟩
    have hm2 : Monotone fun x : ℕ => C' * (x + 1) ^ k' := fun a b hab => by
      show C' * (a + 1) ^ k' ≤ C' * (b + 1) ^ k'
      gcongr
    exact ⟨_, polyBound_comp (f := fun x => C' * (x + 1) ^ k') ⟨C', k', fun _ => le_rfl⟩
      (polyBound_mul (polyBound_const 2) polyBound_id), inPlaceSimTB_of_extSpaceSim hm2 hext2⟩
  · rintro ⟨q, hp, hq⟩
    exact ⟨q, hp, dratSimTB_of_inPlaceSimTB hq⟩

end Sim

end Redundancy.Clausal.ER

/-! ### The cube of the ER refutation of a 3-XOR system is polynomial -/

