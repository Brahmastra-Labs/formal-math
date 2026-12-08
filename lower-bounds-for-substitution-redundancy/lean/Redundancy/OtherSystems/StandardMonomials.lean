import Redundancy.OtherSystems.PCDegreeLowerBound

/-!
# Standard monomials

Standard monomials of a space of functions on the cube and the step `K · codim_K ≤ (n + 1) ·
codim_{K−1}` (Pang, Lemma 4.1). Serves Proposition 11(b) and
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## Standard monomials and the Macaulay step

`degSub K n k` is the space of functions on the cube of degree `≤ k`
(`degLE_iff_mem_degSub`: the same as `DegLE` ). For a subspace `Z`, a monomial `x_S` is
*standard* if it is not in `Z` plus the span of the earlier monomials, in the graded
colexicographic order (`gkey`, `Std`).

* `finrank_degSub_eq`: `dim V_k = dim (Z ∩ V_k) + #{standard monomials of size ≤ k}`.
* `erase_mem_Std`: if `Z` is closed under multiplication by variables one level down, the
  standard monomials are closed under removing a variable.
* **`macaulay_step`**: then `m · codim (Z ∩ V_m) ≤ (n + 1) · codim (Z ∩ V_{m-1})`, by the local
  LYM inequality on the shadow of the standard monomials of size `m`.

This is the content of Lemma 4.1 of S. Pang, "A degree–size relation for resolution over
polynomials" (arXiv:2610.00837), in the form used . Any field. -/

namespace Redundancy

namespace DegreeSize

open Finset ARLowerBound DRATNonlin Module

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Degree subspaces -/

/-- **The functions of degree `≤ k`**: the span of the monomials on at most `k` variables. -/
def degSub (K : Type*) [Field K] (n k : ℕ) : Submodule K (Vertex n → K) :=
  monoSpan K (fun T : Finset (Fin n) => T.card ≤ k)

theorem mono_eq_lits (T : Finset (Fin n)) :
    mono K T = lits K (T.image fun i => (i, true)) := by
  funext v
  unfold mono lits
  refine if_congr ?_ rfl rfl
  constructor
  · intro h ib hib
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hib
    exact h i hi
  · intro h i hi
    exact h (i, true) (Finset.mem_image_of_mem _ hi)

theorem degLE_iff_mem_degSub {k : ℕ} {f : Vertex n → K} : DegLE K k f ↔ f ∈ degSub K n k := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := h.exists_poly
    exact cornerFn_mem_monoSpan hp
  · intro h
    have hle : degSub K n k ≤ Submodule.span K
        {g : Vertex n → K | ∃ s : Finset (Fin n × Bool), s.card ≤ k ∧ g = lits K s} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨T, hT, rfl⟩
      rw [mono_eq_lits]
      exact degLE_lits (Finset.card_image_le.trans hT)
    exact hle h

theorem degSub_mono {k k' : ℕ} (h : k ≤ k') : degSub K n k ≤ degSub K n k' :=
  monoSpan_mono fun _ hT => hT.trans h

theorem mono_mem_degSub {T : Finset (Fin n)} {k : ℕ} (h : T.card ≤ k) :
    mono K T ∈ degSub K n k := mono_mem_monoSpan h

theorem finrank_span_mono (A : Finset (Finset (Fin n))) :
    finrank K (Submodule.span K (mono K '' (A : Set (Finset (Fin n))))) = A.card := by
  have hli : LinearIndependent K (fun S : A => mono K (S : Finset (Fin n))) :=
    (linearIndependent_mono (K := K) (n := n)).comp _ Subtype.val_injective
  have h := finrank_span_eq_card hli
  have e : Set.range (fun S : A => mono K (S : Finset (Fin n))) =
      mono K '' (A : Set (Finset (Fin n))) := by
    ext f
    constructor
    · rintro ⟨S, rfl⟩
      exact ⟨S, S.2, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨S, hS⟩, rfl⟩
  rw [e, Fintype.card_coe] at h
  exact h

/-! ### The graded order and standard monomials -/

/-- The graded colexicographic key: size first, then colex. -/
def gkey (S : Finset (Fin n)) : ℕ ×ₗ Colex (Finset (Fin n)) := toLex (S.card, toColex S)

theorem gkey_lt_iff {T S : Finset (Fin n)} :
    gkey T < gkey S ↔ T.card < S.card ∨ T.card = S.card ∧ toColex T < toColex S :=
  Prod.Lex.toLex_lt_toLex

theorem gkey_injective : Function.Injective (gkey : Finset (Fin n) → _) := by
  intro S T h
  have := congrArg (fun x => (ofLex x).2) h
  exact toColex_inj.mp this

theorem card_le_of_gkey_lt {T S : Finset (Fin n)} (h : gkey T < gkey S) : T.card ≤ S.card := by
  rcases gkey_lt_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

theorem gkey_insert_lt {T' T : Finset (Fin n)} {i : Fin n} (h : gkey T' < gkey T)
    (hi : i ∉ T) : gkey (insert i T') < gkey (insert i T) := by
  rw [gkey_lt_iff] at h ⊢
  rw [Finset.card_insert_of_notMem hi]
  by_cases hi' : i ∈ T'
  · rw [Finset.insert_eq_of_mem hi']
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rw [Finset.card_insert_of_notMem hi']
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Finset.Colex.toColex_lt_toColex] at h2 ⊢
      refine ⟨fun heq => h2.1 ?_, fun a ha ha' => ?_⟩
      · have := congrArg (fun s => s.erase i) heq
        simpa [Finset.erase_insert hi, Finset.erase_insert hi'] using this
      · have hai : a ≠ i := fun h => ha' (h ▸ Finset.mem_insert_self i T)
        have haT' : a ∈ T' := Finset.mem_of_mem_insert_of_ne ha hai
        have haT : a ∉ T := fun h => ha' (Finset.mem_insert_of_mem h)
        obtain ⟨b, hb, hb', hab⟩ := h2.2 haT' haT
        refine ⟨b, Finset.mem_insert_of_mem hb, fun hbi => ?_, hab⟩
        rcases Finset.mem_insert.mp hbi with h | h
        · exact hi (h ▸ hb)
        · exact hb' h

/-- The monomials before `S` in the graded order. -/
def gbelow (K : Type*) [Field K] (S : Finset (Fin n)) : Submodule K (Vertex n → K) :=
  monoSpan K (fun T => gkey T < gkey S)

theorem gbelow_le_degSub (S : Finset (Fin n)) : gbelow K S ≤ degSub K n S.card :=
  monoSpan_mono fun _ hT => card_le_of_gkey_lt hT

/-- `x_S` is reducible modulo `Z` in the graded order. -/
def GRed (Z : Submodule K (Vertex n → K)) (S : Finset (Fin n)) : Prop :=
  mono K S ∈ Z ⊔ gbelow K S

open Classical in
/-- **The standard monomials** of `Z`: the irreducible ones. -/
noncomputable def Std (Z : Submodule K (Vertex n → K)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => ¬ GRed Z S

theorem mem_Std {Z : Submodule K (Vertex n → K)} {S : Finset (Fin n)} :
    S ∈ Std Z ↔ ¬ GRed Z S := by
  unfold Std
  simp

open Classical in
/-- The standard monomials of size `≤ k`. -/
noncomputable def StdLE (Z : Submodule K (Vertex n → K)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (Std Z).filter fun S => S.card ≤ k

/-- No nonzero element of `Z` is a combination of standard monomials. -/
theorem eq_zero_of_mem_span_std (Z : Submodule K (Vertex n → K)) :
    ∀ A : Finset (Finset (Fin n)), (∀ S ∈ A, ¬ GRed Z S) →
      ∀ g ∈ Z, g ∈ Submodule.span K (mono K '' (A : Set (Finset (Fin n)))) → g = 0 := by
  classical
  intro A
  induction A using Finset.induction_on_max_value (fun S : Finset (Fin n) => gkey S) with
  | empty =>
    intro _ g _ hg
    simpa using hg
  | insert a s ha hmax ih =>
    intro hirr g hgI hg
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_span_insert] at hg
    obtain ⟨c, z, hz, rfl⟩ := hg
    have hzb : z ∈ gbelow K a := by
      refine Submodule.span_mono ?_ hz
      rintro _ ⟨T, hT, rfl⟩
      refine ⟨T, ?_, rfl⟩
      have hTa : T ≠ a := fun h => ha (h ▸ hT)
      exact lt_of_le_of_ne (hmax T hT) fun h => hTa (gkey_injective h)
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, zero_add] at hgI ⊢
      exact ih (fun S hS => hirr S (Finset.mem_insert_of_mem hS)) z hgI hz
    · exfalso
      apply hirr a (Finset.mem_insert_self a s)
      have e : mono K a = c⁻¹ • (c • mono K a + z) + (-(c⁻¹ • z)) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        abel
      unfold GRed
      rw [e]
      exact Submodule.add_mem_sup (Z.smul_mem _ hgI)
        ((gbelow K a).neg_mem ((gbelow K a).smul_mem _ hzb))

/-- Every monomial of size `≤ k` is in `Z ∩ V_k` plus the standard monomials of size `≤ k`. -/
theorem mono_mem_sup_stdLE (Z : Submodule K (Vertex n → K)) (k : ℕ) (S : Finset (Fin n))
    (hS : S.card ≤ k) :
    mono K S ∈ (Z ⊓ degSub K n k) ⊔
      Submodule.span K (mono K '' (StdLE Z k : Set (Finset (Fin n)))) := by
  classical
  have hwf : WellFounded fun T S : Finset (Fin n) => gkey T < gkey S := by
    have : IsTrans (Finset (Fin n)) (fun T S => gkey T < gkey S) := ⟨fun _ _ _ => lt_trans⟩
    have : Std.Irrefl (fun T S : Finset (Fin n) => gkey T < gkey S) := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction S using hwf.induction with
  | h S ih =>
    by_cases hr : GRed Z S
    · obtain ⟨z, hz, b, hb, hzb⟩ := Submodule.mem_sup.mp hr
      have hbk : b ∈ degSub K n k := degSub_mono hS (gbelow_le_degSub S hb)
      have hzk : z ∈ degSub K n k := by
        have : z = mono K S - b := by rw [← hzb]; abel
        rw [this]
        exact Submodule.sub_mem _ (mono_mem_degSub hS) hbk
      have hb' : b ∈ (Z ⊓ degSub K n k) ⊔
          Submodule.span K (mono K '' (StdLE Z k : Set (Finset (Fin n)))) := by
        have hle : gbelow K S ≤ (Z ⊓ degSub K n k) ⊔
            Submodule.span K (mono K '' (StdLE Z k : Set (Finset (Fin n)))) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨T, hT, rfl⟩
          exact ih T hT ((card_le_of_gkey_lt hT).trans hS)
        exact hle hb
      rw [← hzb]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hz, hzk⟩) hb'
    · refine Submodule.mem_sup_right (Submodule.subset_span ⟨S, ?_, rfl⟩)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_Std.mpr hr, hS⟩)

/-- **The codimension of `Z ∩ V_k` in `V_k` is the number of standard monomials of size
`≤ k`.** -/
theorem finrank_degSub_eq (Z : Submodule K (Vertex n → K)) (k : ℕ) :
    finrank K (degSub K n k) =
      finrank K ↥(Z ⊓ degSub K n k) + (StdLE Z k).card := by
  classical
  set B := Submodule.span K (mono K '' (StdLE Z k : Set (Finset (Fin n)))) with hB
  have hBle : B ≤ degSub K n k := by
    refine Submodule.span_mono (Set.image_mono ?_)
    intro S hS
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
  have hsup : (Z ⊓ degSub K n k) ⊔ B = degSub K n k := by
    refine le_antisymm (sup_le inf_le_right hBle) ?_
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hS, rfl⟩
    exact mono_mem_sup_stdLE Z k S hS
  have hinf : (Z ⊓ degSub K n k) ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    exact eq_zero_of_mem_span_std Z (StdLE Z k)
      (fun S hS => mem_Std.mp (Finset.mem_filter.mp hS).1) g hg.1.1 hg.2
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Z ⊓ degSub K n k) B
  rw [hsup, hinf, finrank_bot, add_zero, hB, finrank_span_mono] at h
  exact h

/-! ### Down-closure and the Macaulay step -/

/-- **The standard monomials are closed under removing a variable**, when `Z` is closed under
multiplication by variables one level down. -/
theorem erase_mem_Std {Z : Submodule K (Vertex n → K)} {S : Finset (Fin n)} {i : Fin n}
    (hmul : ∀ (j : Fin n) (u : Vertex n → K), u ∈ Z → u ∈ degSub K n (S.card - 1) →
      (fun v => cubePoint K v j * u v) ∈ Z)
    (hS : S ∈ Std Z) (hi : i ∈ S) : S.erase i ∈ Std Z := by
  rw [mem_Std] at hS ⊢
  intro hr
  apply hS
  obtain ⟨z, hz, b, hb, hzb⟩ := Submodule.mem_sup.mp hr
  have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
  have hbk : b ∈ degSub K n (S.card - 1) := by
    rw [← hcard]; exact gbelow_le_degSub _ hb
  have hzk : z ∈ degSub K n (S.card - 1) := by
    have : z = mono K (S.erase i) - b := by rw [← hzb]; abel
    rw [this]
    exact Submodule.sub_mem _ (mono_mem_degSub hcard.le) hbk
  set xi : Vertex n → K := fun v => cubePoint K v i with hxi
  have h1 : xi * z ∈ Z := hmul i z hz hzk
  have h2 : xi * b ∈ gbelow K S := by
    refine map_mem_monoSpan (LinearMap.mulLeft K xi) (fun T hT => ?_) hb
    rw [LinearMap.mulLeft_apply]
    have e : xi * mono K T = mono K (insert i T) := mono_insert i T
    rw [e]
    refine mono_mem_monoSpan ?_
    have := gkey_insert_lt hT (Finset.notMem_erase i S)
    rwa [Finset.insert_erase hi] at this
  have h3 : mono K S = xi * z + xi * b := by
    rw [← mul_add, hzb]
    have e : xi * mono K (S.erase i) = mono K (insert i (S.erase i)) := mono_insert i _
    rw [e, Finset.insert_erase hi]
  unfold GRed
  rw [h3]
  exact Submodule.add_mem_sup h1 h2

/-- **The Macaulay step.** If `Z` is closed under multiplication by variables below level `m`,
then `m · codim (Z ∩ V_m) ≤ (n + 1) · codim (Z ∩ V_{m-1})`. -/
theorem macaulay_step (Z : Submodule K (Vertex n → K)) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hmul : ∀ (j : Fin n) (u : Vertex n → K), u ∈ Z → u ∈ degSub K n (m - 1) →
      (fun v => cubePoint K v j * u v) ∈ Z) :
    m * (finrank K (degSub K n m) - finrank K ↥(Z ⊓ degSub K n m)) ≤
      (n + 1) * (finrank K (degSub K n (m - 1)) - finrank K ↥(Z ⊓ degSub K n (m - 1))) := by
  classical
  rw [finrank_degSub_eq Z m, finrank_degSub_eq Z (m - 1), Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]
  set 𝒜 := (Std Z).filter fun S => S.card = m with h𝒜
  have hsized : (𝒜 : Set (Finset (Fin n))).Sized m := fun S hS =>
    (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
  have hshadow : Finset.shadow 𝒜 ⊆ StdLE Z (m - 1) := by
    intro T hT
    obtain ⟨S, hS, a, ha, rfl⟩ := Finset.mem_shadow_iff.mp hT
    have hS' := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨erase_mem_Std (fun j u hu hud => ?_) hS'.1 ha, ?_⟩
    · rw [hS'.2] at hud
      exact hmul j u hu hud
    · rw [Finset.card_erase_of_mem ha, hS'.2]
  have hlym := Finset.local_lubell_yamamoto_meshalkin_inequality_mul hsized
  rw [Fintype.card_fin] at hlym
  have hsh := Finset.card_le_card hshadow
  have hsplit : (StdLE Z m).card = (StdLE Z (m - 1)).card + 𝒜.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext S
      simp only [StdLE, h𝒜, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : S.card = m
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, h2.le⟩
    · rw [Finset.disjoint_left]
      intro S h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  rw [hsplit]
  have h4 : (Finset.shadow 𝒜).card * (n - m + 1) ≤ (StdLE Z (m - 1)).card * (n - m + 1) :=
    Nat.mul_le_mul_right _ hsh
  have h5 : m + (n - m + 1) = n + 1 := by omega
  calc m * ((StdLE Z (m - 1)).card + 𝒜.card)
      = m * (StdLE Z (m - 1)).card + 𝒜.card * m := by ring
    _ ≤ m * (StdLE Z (m - 1)).card + (StdLE Z (m - 1)).card * (n - m + 1) :=
        Nat.add_le_add_left (hlym.trans h4) _
    _ = (m + (n - m + 1)) * (StdLE Z (m - 1)).card := by ring
    _ = (n + 1) * (StdLE Z (m - 1)).card := by rw [h5]

end DegreeSize

end Redundancy
