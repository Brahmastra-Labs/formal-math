import Redundancy.Deletion.DRATRestrictionTradeoff

/-!
# Lines that read few released variables

Settings of a face off a set `X` of released variables, lines that read at most one variable of `X`,
and witnesses that send no variable to a literal of `X`. Used for Theorem 4.
-/

/-! ## The pair invariant for released variables

`X` is a set of variables (the *released* variables: every clause of the
formula reading one of them may be erased, after which the variable is a free name). The system
is `DelBud S ok F G L D`. Instead of eliminating the variables of `X` one at a time by
the product simulation, the usual
invariant "no current line is a member of the family" is replaced by its projection along `X`:

* (`RelInv.free`) the part off `X` of a current line that reads no variable of `X` lies in no
  member of the family;
* (`RelInv.pair`) for `x ∈ X`, the parts off `X` of a current line containing `x` and of a
  current line containing `¬x` do not lie together in a member.

This is "no member falsifies a clause of the Davis–Putnam elimination of `X`", but the
resolvents are never written: a wide line costs one index of the family, not one per partner.
The invariant is inductive when **every line reads at most one variable of `X`** (`XW1`; then
two complementary lines are the only way to cover the cube of `X`) and the witnesses send no
variable to a literal of another released variable (`NoXImg`; partial assignments, hence all
witnesses of BC, RAT, SPR and PR, have this property). The hypothesis on the family is
pointwise rigidity, for the formula without the erasable clauses, of the witnesses made to fix
`X` (`fixX`) — exactly what provides.

* `upContraX`: unit propagation from a family with the invariant does not refute a face whose
  settings off `X` lie in a member and whose settings on `X` are *safe* (no line containing
  them can become active above the member).
* **`DelBud.relInv`**: the invariant.
* **`release_local_core`**: the counting: `2^b ≤ |L|`. -/

namespace Redundancy

namespace Cnf

namespace TableRel

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-! ### Vocabulary -/

/-- The settings of a face off `X`. -/
def offX (X : Finset (Fin n)) (C : Pattern n) : Finset (Fin n × Bool) :=
  C.fixed.filter fun ib => ib.1 ∉ X

theorem mem_offX {X : Finset (Fin n)} {C : Pattern n} {ib : Fin n × Bool} :
    ib ∈ offX X C ↔ ib ∈ C.fixed ∧ ib.1 ∉ X := mem_filter

/-- The face of the settings off `X`. -/
def offP (X : Finset (Fin n)) (C : Pattern n) : Pattern n :=
  subPat C (offX X C) (filter_subset _ _)

theorem offX_mono {X : Finset (Fin n)} {P A : Pattern n} (h : P.fixed ⊆ A.fixed) :
    offX X P ⊆ offX X A := filter_subset_filter _ h

theorem offX_sub_of_insert {X : Finset (Fin n)} {P A : Pattern n} {i : Fin n} {c : Bool}
    (hi : i ∈ X) (h : P.fixed ⊆ insert (i, c) A.fixed) : offX X P ⊆ offX X A := by
  intro ib hib
  obtain ⟨h1, h2⟩ := mem_offX.mp hib
  rcases mem_insert.mp (h h1) with rfl | h3
  · exact absurd hi h2
  · exact mem_offX.mpr ⟨h3, h2⟩

/-- **The line reads at most one variable of `X`.** -/
def XW1 (X : Finset (Fin n)) (C : Pattern n) : Prop := (C.support ∩ X).card ≤ 1

theorem bool_cases (a b : Bool) : a = b ∨ a = !b := by cases a <;> cases b <;> simp

theorem XW1.eq {X : Finset (Fin n)} {C : Pattern n} (h : XW1 X C) {x : Fin n} {c : Bool}
    (hx : x ∈ X) (hxc : (x, c) ∈ C.fixed) {ib : Fin n × Bool} (hib : ib ∈ C.fixed)
    (hibX : ib.1 ∈ X) : ib = (x, c) := by
  have h1 : ib.1 = x := card_le_one.mp h ib.1
    (mem_inter.mpr ⟨(Pattern.mem_support_iff C ib.1).mpr ⟨ib.2, hib⟩, hibX⟩) x
    (mem_inter.mpr ⟨(Pattern.mem_support_iff C x).mpr ⟨c, hxc⟩, hx⟩)
  obtain ⟨i, b⟩ := ib
  simp only at h1
  subst h1
  rcases bool_cases b c with rfl | rfl
  · rfl
  · exfalso
    cases c
    · exact C.consistent i ⟨hib, hxc⟩
    · exact C.consistent i ⟨hxc, hib⟩

/-- The witness made to fix the variables of `X`. -/
def fixX (X : Finset (Fin n)) (σ : LitSubst n) : LitSubst n := fun i =>
  if i ∈ X then .inr (i, false) else σ i

theorem fixX_of_not_mem {X : Finset (Fin n)} (σ : LitSubst n) {i : Fin n} (h : i ∉ X) :
    fixX X σ i = σ i := if_neg h

theorem fixX_fix {X : Finset (Fin n)} (σ : LitSubst n) {i : Fin n} (h : i ∈ X) :
    fixX X σ i = .inr (i, false) := if_pos h

/-- **No variable is sent to a literal of a variable of `X` other than itself.** -/
def NoXImg (X : Finset (Fin n)) (σ : LitSubst n) : Prop :=
  ∀ (y : Fin n) (p : Fin n × Bool), σ y = .inr p → p.1 ∈ X → p.1 = y

theorem mem_litPull {t : Bool ⊕ (Fin n × Bool)} {b : Bool} {jb : Fin n × Bool} :
    jb ∈ LitSubst.litPull t b ↔ ∃ p, t = .inr p ∧ jb = (p.1, b ^^ p.2) := by
  cases t with
  | inl c => simp [LitSubst.litPull]
  | inr p => simp [LitSubst.litPull]

theorem mem_pull {σ : LitSubst n} {s : Finset (Fin n × Bool)} {jb : Fin n × Bool} :
    jb ∈ σ.pull s ↔ ∃ ib ∈ s, jb ∈ LitSubst.litPull (σ ib.1) ib.2 := by
  unfold LitSubst.pull
  exact mem_biUnion

theorem pull_fixX {X : Finset (Fin n)} (σ : LitSubst n) {s : Finset (Fin n × Bool)}
    (hs : ∀ ib ∈ s, ib.1 ∉ X) : (fixX X σ).pull s = σ.pull s := by
  ext jb
  rw [mem_pull, mem_pull]
  constructor
  · rintro ⟨ib, hib, h⟩
    exact ⟨ib, hib, by rwa [fixX_of_not_mem σ (hs ib hib)] at h⟩
  · rintro ⟨ib, hib, h⟩
    exact ⟨ib, hib, by rwa [fixX_of_not_mem σ (hs ib hib)]⟩

theorem kills_fixX {X : Finset (Fin n)} (σ : LitSubst n) {s : Finset (Fin n × Bool)}
    (hs : ∀ ib ∈ s, ib.1 ∉ X) : (fixX X σ).Kills s ↔ σ.Kills s := by
  constructor
  · rintro ⟨ib, hib, h⟩
    exact ⟨ib, hib, by rwa [fixX_of_not_mem σ (hs ib hib)] at h⟩
  · rintro ⟨ib, hib, h⟩
    exact ⟨ib, hib, by rwa [fixX_of_not_mem σ (hs ib hib)]⟩

theorem pull_notX {X : Finset (Fin n)} {σ : LitSubst n} (hσ : NoXImg X σ)
    {s : Finset (Fin n × Bool)} (hs : ∀ ib ∈ s, ib.1 ∉ X) :
    ∀ jb ∈ σ.pull s, jb.1 ∉ X := by
  intro jb hjb hX
  obtain ⟨ib, hib, h⟩ := mem_pull.mp hjb
  obtain ⟨p, hp, rfl⟩ := mem_litPull.mp h
  exact hs ib hib (hσ ib.1 p hp hX ▸ hX)

/-! ### The invariant -/

/-- **The pair invariant.** -/
structure RelInv {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k)
    (X : Finset (Fin n)) (G : Finset (Pattern n)) : Prop where
  free : ∀ C ∈ G, (∀ ib ∈ C.fixed, ib.1 ∉ X) → ∀ γ, H.mem γ → ¬ offX X C ⊆ γ.fixed
  pair : ∀ C ∈ G, ∀ C' ∈ G, ∀ x ∈ X, ∀ c : Bool, (x, c) ∈ C.fixed → (x, !c) ∈ C'.fixed →
    ∀ γ, H.mem γ → offX X C ⊆ γ.fixed → offX X C' ⊆ γ.fixed → False

variable {F : Finset (Pattern n)} {k : ℕ} {H : ConsistencyFamily F k} {X : Finset (Fin n)}
  {G : Finset (Pattern n)}

theorem RelInv.mono (hinv : RelInv H X G) {G' : Finset (Pattern n)} (h : G' ⊆ G) :
    RelInv H X G' :=
  ⟨fun C hC => hinv.free C (h hC), fun C hC C' hC' => hinv.pair C (h hC) C' (h hC')⟩

/-- A current line whose part off `X` lies in a member, each of whose settings on `X` has a
complementary partner active at the same member: impossible. -/
theorem RelInv.absurd_of_act (hinv : RelInv H X G) {P : Pattern n} (hP : P ∈ G) {γ : Pattern n}
    (hγ : H.mem γ) (hact : offX X P ⊆ γ.fixed)
    (hx : ∀ ib ∈ P.fixed, ib.1 ∈ X → ∃ C' ∈ G, (ib.1, !ib.2) ∈ C'.fixed ∧
      offX X C' ⊆ γ.fixed) : False := by
  by_cases hfree : ∀ ib ∈ P.fixed, ib.1 ∉ X
  · exact hinv.free P hP hfree γ hγ hact
  · push Not at hfree
    obtain ⟨ib, hib, hibX⟩ := hfree
    obtain ⟨C', hC', h1, h2⟩ := hx ib hib hibX
    exact hinv.pair P hP C' hC' ib.1 hibX ib.2 hib h1 γ hγ hact h2

theorem RelInv.addLine (hinv : RelInv H X G) {A : Pattern n}
    (hfree : (∀ ib ∈ A.fixed, ib.1 ∉ X) → ∀ γ, H.mem γ → ¬ offX X A ⊆ γ.fixed)
    (hpair : ∀ x ∈ X, ∀ c : Bool, (x, c) ∈ A.fixed → ∀ C' ∈ G, (x, !c) ∈ C'.fixed →
      ∀ γ, H.mem γ → offX X A ⊆ γ.fixed → offX X C' ⊆ γ.fixed → False) :
    RelInv H X (insert A G) := by
  refine ⟨fun C hC hf γ hγ => ?_, fun C hC C' hC' x hx c h1 h2 γ hγ a1 a2 => ?_⟩
  · rcases mem_insert.mp hC with e | hCG
    · rw [e] at hf ⊢
      exact hfree hf γ hγ
    · exact hinv.free C hCG hf γ hγ
  · rcases mem_insert.mp hC with e | hCG
    · rw [e] at h1 a1
      rcases mem_insert.mp hC' with e' | hCG'
      · rw [e'] at h2
        cases c
        · exact A.consistent x ⟨h2, h1⟩
        · exact A.consistent x ⟨h1, h2⟩
      · exact hpair x hx c h1 C' hCG' h2 γ hγ a1 a2
    · rcases mem_insert.mp hC' with e' | hCG'
      · rw [e'] at h2 a2
        exact hpair x hx (!c) h2 C hCG (by rwa [Bool.not_not]) γ hγ a2 a1
      · exact hinv.pair C hCG C' hCG' x hx c h1 h2 γ hγ a1 a2

/-! ### Unit propagation -/

/-- **Unit propagation from a family with the invariant.** A face whose settings off `X` lie
in a member `β`, and each of whose settings on `X` is contained in no line that is active at a
member above `β`, is not refuted by unit propagation. -/
theorem upContraX {ρ : Pattern n} (H : ConsistencyFamily F k)
    (hclash : ∀ P, H.mem P → Compat ρ P) (hinv : RelInv H X G) {M : ℕ} (hM : 1 ≤ M)
    (hGw : ∀ B ∈ G, Compat ρ (offP X B) → (offX X B).card ≤ M)
    {β : Pattern n} (hβ : H.mem β) (hβk : β.width + 2 * M + 1 < k)
    {s : Finset (Fin n × Bool)} (hup : UnitRefutable G s)
    (hsV : ∀ ib ∈ s, ib.1 ∉ X → ib ∈ β.fixed)
    (hsX : ∀ ib ∈ s, ib.1 ∈ X → ∀ C ∈ G, ib ∈ C.fixed → ∀ γ, H.mem γ →
      β.fixed ⊆ γ.fixed → ¬ offX X C ⊆ γ.fixed)
    (hsC : ∀ x ∈ X, (x, true) ∈ s → (x, false) ∈ s → False) : False := by
  classical
  set Bd := β.width + 2 * M + 1 with hBd
  -- forced settings off `X`, safe settings on `X`
  let Forced : Fin n × Bool → Prop := fun ib =>
    ∀ γ, H.mem γ → β.fixed ⊆ γ.fixed → γ.width ≤ Bd → (ib.1, !ib.2) ∉ γ.fixed
  let Safe : Fin n × Bool → Prop := fun ib =>
    ∀ C ∈ G, ib ∈ C.fixed → ∀ γ, H.mem γ → β.fixed ⊆ γ.fixed → γ.width ≤ Bd →
      ¬ offX X C ⊆ γ.fixed
  -- covering the part off `X` of a line by a member
  have cover : ∀ B ∈ G, ∀ γ₀, H.mem γ₀ → β.fixed ⊆ γ₀.fixed → γ₀.width + M ≤ Bd →
      (∀ ib ∈ offX X B, ib ∈ γ₀.fixed ∨ Forced ib) →
      ∃ γ₁, H.mem γ₁ ∧ γ₀.fixed ⊆ γ₁.fixed ∧ γ₁.width ≤ Bd ∧ offX X B ⊆ γ₁.fixed := by
    intro B hB γ₀ hγ₀ hβγ hw hf
    by_cases hc : Compat ρ (offP X B)
    · have hcard := hGw B hB hc
      have hci : ((offX X B).image Prod.fst).card ≤ M := card_image_le.trans hcard
      obtain ⟨γ₁, h1, hle, hw1, hsup⟩ := H.extend_to ((offX X B).image Prod.fst) hγ₀ (by omega)
      refine ⟨γ₁, h1, hle, by omega, fun ib hib => ?_⟩
      rcases hf ib hib with h | h
      · exact hle h
      · have hi : ib.1 ∈ γ₁.support := hsup (mem_image_of_mem _ hib)
        obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff γ₁ ib.1).mp hi
        rcases bool_cases b' ib.2 with e | e
        · rw [e] at hb'
          exact hb'
        · rw [e] at hb'
          exact absurd hb' (h γ₁ h1 (hβγ.trans hle) (by omega))
    · exfalso
      unfold Compat at hc
      push Not at hc
      obtain ⟨ib, hib, hρ⟩ := hc
      rcases hf ib hib with h | h
      · exact hclash γ₀ hγ₀ ib h hρ
      · obtain ⟨γ₂, h2, hle2, hw2, hi2⟩ := H.exists_fixing hγ₀ (by omega) ib.1
        obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff γ₂ ib.1).mp hi2
        rcases bool_cases b' ib.2 with e | e
        · rw [e] at hb'
          exact hclash γ₂ h2 ib hb' hρ
        · rw [e] at hb'
          exact h γ₂ h2 (hβγ.trans hle2) (by omega) hb'
  -- a line active at a member above `β` whose settings on `X` are safe: impossible
  have dead : ∀ B ∈ G, ∀ γ₁, H.mem γ₁ → β.fixed ⊆ γ₁.fixed → γ₁.width ≤ Bd →
      offX X B ⊆ γ₁.fixed → (∀ ib ∈ B.fixed, ib.1 ∈ X → Safe ib) → False := by
    intro B hB γ₁ h1 hle hw hact hsafe
    by_cases hfree : ∀ ib ∈ B.fixed, ib.1 ∉ X
    · exact hinv.free B hB hfree γ₁ h1 hact
    · push Not at hfree
      obtain ⟨ib, hib, hibX⟩ := hfree
      exact hsafe ib hib hibX B hB hib γ₁ h1 hle hw hact
  have confl : ∀ (s : Finset (Fin n × Bool)) (B : Pattern n), B ∈ G → B.fixed ⊆ s →
      (∀ ib ∈ s, ib.1 ∉ X → Forced ib) → (∀ ib ∈ s, ib.1 ∈ X → Safe ib) → False := by
    intro s B hB hsub gV gX
    obtain ⟨γ₁, h1, hle, hw1, hact⟩ := cover B hB β hβ subset_rfl (by omega)
      (fun ib hib => Or.inr (gV ib (hsub (mem_offX.mp hib).1) (mem_offX.mp hib).2))
    exact dead B hB γ₁ h1 hle hw1 hact fun ib hib hX => gX ib (hsub hib) hX
  have key : ∀ s : Finset (Fin n × Bool), UnitRefutable G s →
      (∀ ib ∈ s, ib.1 ∉ X → Forced ib) → (∀ ib ∈ s, ib.1 ∈ X → Safe ib) →
      (∀ x ∈ X, (x, true) ∈ s → (x, false) ∈ s → False) → False := by
    intro s hs
    induction hs with
    | conflict hB hsub => exact fun gV gX _ => confl _ _ hB hsub gV gX
    | clash i ht hf =>
      intro gV _ gC
      by_cases hiX : i ∈ X
      · exact gC i hiX ht hf
      · obtain ⟨γ, h1, hle, hw, hi⟩ := H.exists_fixing hβ (by omega) i
        obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff γ i).mp hi
        cases b'
        · exact gV (i, true) ht hiX γ h1 hle (by omega) hb'
        · exact gV (i, false) hf hiX γ h1 hle (by omega) hb'
    | @unit s B i b hB hsub _ ih =>
      intro gV gX gC
      by_cases hiX : i ∈ X
      · by_cases hmemB : (i, b) ∈ B.fixed
        · have hoff : ∀ ib ∈ offX X B, Forced ib := by
            intro ib hib
            obtain ⟨h1, h2⟩ := mem_offX.mp hib
            rcases mem_insert.mp (hsub h1) with rfl | h3
            · exact absurd hiX h2
            · exact gV ib h3 h2
          obtain ⟨γB, hB1, hBle, hBw, hBact⟩ := cover B hB β hβ subset_rfl (by omega)
            (fun ib hib => Or.inr (hoff ib hib))
          have hnot : (i, b) ∉ s := fun h =>
            gX (i, b) h hiX B hB hmemB γB hB1 hBle hBw hBact
          refine ih (fun ib hib hX => ?_) (fun ib hib hX => ?_) (fun x hx ht hf => ?_)
          · rcases mem_insert.mp hib with rfl | h
            · exact absurd hiX hX
            · exact gV ib h hX
          · rcases mem_insert.mp hib with rfl | h
            · intro C hC hCmem γ hγ hβγ hw hact
              have hmC : H.mem (offP X C) := H.down hγ hact
              have hcC := hGw C hC (hclash _ hmC)
              set γ₀ := subPat γ (β.fixed ∪ offX X C) (union_subset hβγ hact) with hγ₀
              have hγ₀m : H.mem γ₀ := H.down hγ (subPat_le _ _ _)
              have hγ₀w : γ₀.width ≤ β.width + M :=
                (card_union_le _ _).trans (Nat.add_le_add_left hcC _)
              obtain ⟨γ₁, h1, hle, hw1, hact1⟩ := cover B hB γ₀ hγ₀m subset_union_left
                (by omega) (fun ib hib => Or.inr (hoff ib hib))
              exact hinv.pair B hB C hC i hiX b hmemB hCmem γ₁ h1 hact1
                (subset_union_right.trans hle)
            · exact gX ib h hX
          · rcases mem_insert.mp ht with e | ht'
            · obtain ⟨hxi, hbv⟩ := Prod.mk.inj e
              subst hxi
              cases b with
              | true => exact absurd hbv (by decide)
              | false =>
                rcases mem_insert.mp hf with e' | hf'
                · exact absurd (Prod.mk.inj e').2 (by decide)
                · exact hnot hf'
            · rcases mem_insert.mp hf with e | hf'
              · obtain ⟨hxi, hbv⟩ := Prod.mk.inj e
                subst hxi
                cases b with
                | false => exact absurd hbv (by decide)
                | true => exact hnot ht'
              · exact gC x hx ht' hf'
        · refine confl s B hB (fun ib hib => ?_) gV gX
          rcases mem_insert.mp (hsub hib) with rfl | h
          · exact absurd hib hmemB
          · exact h
      · refine ih (fun ib hib hX => ?_) (fun ib hib hX => ?_) (fun x hx ht hf => ?_)
        · rcases mem_insert.mp hib with rfl | h
          · intro γ hγ hβγ hw hmem
            rw [Bool.not_not] at hmem
            set γ₀ := subPat γ (insert (i, b) β.fixed) (insert_subset hmem hβγ) with hγ₀
            have hγ₀m : H.mem γ₀ := H.down hγ (subPat_le _ _ _)
            have hγ₀w : γ₀.width ≤ β.width + 1 := card_insert_le _ _
            obtain ⟨γ₁, h1, hle, hw1, hact1⟩ := cover B hB γ₀ hγ₀m (subset_insert _ _)
              (by omega) (fun ib hib => by
                obtain ⟨h1, h2⟩ := mem_offX.mp hib
                rcases mem_insert.mp (hsub h1) with rfl | h3
                · exact Or.inl (mem_insert_self _ _)
                · exact Or.inr (gV ib h3 h2))
            refine dead B hB γ₁ h1 ((subset_insert _ _).trans hle) hw1 hact1
              fun ib hib hX => ?_
            rcases mem_insert.mp (hsub hib) with rfl | h3
            · exact absurd hX hiX
            · exact gX ib h3 hX
          · exact gV ib h hX
        · rcases mem_insert.mp hib with rfl | h
          · exact absurd hX hiX
          · exact gX ib h hX
        · rcases mem_insert.mp ht with e | ht'
          · exact absurd ((Prod.mk.inj e).1 ▸ hx) hiX
          · rcases mem_insert.mp hf with e | hf'
            · exact absurd ((Prod.mk.inj e).1 ▸ hx) hiX
            · exact gC x hx ht' hf'
  refine key s hup (fun ib hib hX γ _ hβγ _ hmem => ?_)
    (fun ib hib hX C hC hCmem γ hγ hβγ _ => hsX ib hib hX C hC hCmem γ hγ hβγ) hsC
  have h1 := hβγ (hsV ib hib hX)
  obtain ⟨i, b⟩ := ib
  cases b
  · exact γ.consistent i ⟨hmem, h1⟩
  · exact γ.consistent i ⟨h1, hmem⟩

/-! ### The invariant along a derivation -/

/-- A sieve step is a subsumption, or a resolution on a variable that the new line leaves
free. -/
theorem sieve_cases {G : Finset (Pattern n)} {A : Pattern n} (h : FamilySieveStep G A) :
    (∃ P ∈ G, P.fixed ⊆ A.fixed) ∨ ∃ i : Fin n, ∃ P0 ∈ G, ∃ P1 ∈ G,
      P0.fixed ⊆ insert (i, false) A.fixed ∧ P1.fixed ⊆ insert (i, true) A.fixed := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P, hP, hle⟩
  · by_cases hfree : A.Free i
    · refine Or.inr ⟨i, P0, hP0, P1, hP1, ?_, ?_⟩
      · exact le_of_covers (R := A.assign i false hfree) fun v hv =>
          h0 v ⟨Pattern.covers_of_le (Pattern.le_assign A i false hfree) v hv,
            hv (i, false) (mem_insert_self _ _)⟩
      · exact le_of_covers (R := A.assign i true hfree) fun v hv =>
          h1 v ⟨Pattern.covers_of_le (Pattern.le_assign A i true hfree) v hv,
            hv (i, true) (mem_insert_self _ _)⟩
    · unfold Pattern.Free at hfree
      by_cases ht : (i, true) ∈ A.fixed
      · exact Or.inl ⟨P1, hP1, le_of_covers fun v hv => h1 v ⟨hv, hv (i, true) ht⟩⟩
      · have hf : (i, false) ∈ A.fixed := by tauto
        exact Or.inl ⟨P0, hP0, le_of_covers fun v hv => h0 v ⟨hv, hv (i, false) hf⟩⟩

/-- A line containing a current line inherits the invariant. -/
theorem RelInv.insert_of_sub (hinv : RelInv H X G) {A P : Pattern n} (hAX : XW1 X A)
    (hP : P ∈ G) (hle : P.fixed ⊆ A.fixed) : RelInv H X (insert A G) := by
  refine hinv.addLine (fun hf γ hγ hact => ?_) (fun x hx c hxc C' hC' hC'x γ hγ a1 a2 => ?_)
  · exact hinv.absurd_of_act hP hγ ((offX_mono hle).trans hact)
      fun ib hib hX => absurd hX (hf ib (hle hib))
  · refine hinv.absurd_of_act hP hγ ((offX_mono hle).trans a1) fun ib hib hX => ?_
    have e := hAX.eq hx hxc (hle hib) hX
    subst e
    exact ⟨C', hC', hC'x, a2⟩

open Classical in
/-- **The pair invariant along a derivation.** `H` is a consistency family for `F`, compatible
with `ρ`; `F' ⊆ F` reads no variable of `X` and is never erased; every clause of `F` and every
line reads at most one variable of `X`; the witnesses send no variable to a literal of another
variable of `X`; and for a witness `σ` of the derivation, `fixX X σ` is rigid for `F'` at every
member of width at most `2 max w q`. Then the current family has the pair invariant, as long
as the lines whose part off `X` is compatible with `ρ` have at most `w` settings off `X`. -/
theorem DelBud.relInv {F' : Finset (Pattern n)} {q w : ℕ} {ρ : Pattern n}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    (hF'X : ∀ Q ∈ F', ∀ ib ∈ Q.fixed, ib.1 ∉ X) (hFX : ∀ Q ∈ F, XW1 X Q)
    (H : ConsistencyFamily F k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hk : 6 * max w q + 3 < k)
    {S : Pattern n → LitSubst n → Prop} (hSX : ∀ A σ, S A σ → NoXImg X σ)
    (hrig : ∀ (A E : Pattern n) (σ : LitSubst n), S A σ → E.width ≤ 2 * max w q → H.mem E →
      ∃ Q ∈ insert E F', ¬ (fixX X σ).Kills Q.fixed ∧
        ∃ β, H.mem β ∧ E.fixed ∪ (fixX X σ).pull Q.fixed ⊆ β.fixed)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (hLX : ∀ A ∈ L, XW1 X A)
    (hLw : ∀ A ∈ L, Compat ρ (offP X A) → (offX X A).card ≤ w) : RelInv H X G := by
  have hW1 : 1 ≤ max w q := hq.trans (le_max_right _ _)
  -- general facts about a current family
  have facts : ∀ {G : Finset (Pattern n)} {L : List (Pattern n)}, G ⊆ F ∪ L.toFinset →
      (∀ A ∈ L, XW1 X A) → (∀ A ∈ L, Compat ρ (offP X A) → (offX X A).card ≤ w) →
      (∀ B ∈ G, XW1 X B) ∧ (∀ B ∈ G, Compat ρ (offP X B) → (offX X B).card ≤ max w q) := by
    intro G L hsub hX hw
    refine ⟨fun B hB => ?_, fun B hB hc => ?_⟩
    · rcases mem_union.mp (hsub hB) with h | h
      · exact hFX B h
      · exact hX B (List.mem_toFinset.mp h)
    · rcases mem_union.mp (hsub hB) with h | h
      · exact ((card_le_card (filter_subset _ _)).trans (hFw B h)).trans (le_max_right _ _)
      · exact (hw B (List.mem_toFinset.mp h) hc).trans (le_max_left _ _)
  -- the width of an active part
  have actw : ∀ {G : Finset (Pattern n)}, (∀ B ∈ G, Compat ρ (offP X B) →
      (offX X B).card ≤ max w q) → ∀ B ∈ G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed →
      (offX X B).card ≤ max w q := fun hGw B hB γ hγ hact =>
    hGw B hB (hclash _ (H.down (R := offP X B) hγ hact))
  induction hL with
  | start =>
    refine ⟨fun C hC hf γ hγ hact => ?_, fun C hC C' hC' x hx c h1 h2 γ hγ a1 a2 => ?_⟩
    · refine H.avoids C hC (H.down hγ fun ib hib => hact (mem_offX.mpr ⟨hib, hf ib hib⟩))
    · set γ₀ := subPat γ (offX X C ∪ offX X C') (union_subset a1 a2) with hγ₀
      have hγ₀m : H.mem γ₀ := H.down hγ (subPat_le _ _ _)
      have hγ₀w : γ₀.width ≤ q + q := (card_union_le _ _).trans (Nat.add_le_add
        ((card_le_card (filter_subset _ _)).trans (hFw C hC))
        ((card_le_card (filter_subset _ _)).trans (hFw C' hC')))
      have hqm : q ≤ max w q := le_max_right _ _
      obtain ⟨γ₁, hm1, hle, -, hi⟩ := H.exists_fixing hγ₀m (by omega) x
      obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff γ₁ x).mp hi
      rcases bool_cases b' c with e | e
      · rw [e] at hb'
        refine H.avoids C hC (H.down hm1 fun ib hib => ?_)
        by_cases hX : ib.1 ∈ X
        · rw [(hFX C hC).eq hx h1 hib hX]
          exact hb'
        · exact hle (subset_union_left (mem_offX.mpr ⟨hib, hX⟩))
      · rw [e] at hb'
        refine H.avoids C' hC' (H.down hm1 fun ib hib => ?_)
        by_cases hX : ib.1 ∈ X
        · rw [(hFX C' hC').eq hx h2 hib hX]
          exact hb'
        · exact hle (subset_union_right (mem_offX.mpr ⟨hib, hX⟩))
  | @sieve G L D A h' hstep ih =>
    have hLX' : ∀ B ∈ L, XW1 X B := fun B hB => hLX B (List.mem_cons_of_mem _ hB)
    have hLw' : ∀ B ∈ L, Compat ρ (offP X B) → (offX X B).card ≤ w :=
      fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    have ih' := ih hD hLX' hLw'
    obtain ⟨-, hGw⟩ := facts h'.subset hLX' hLw'
    have hAX : XW1 X A := hLX A List.mem_cons_self
    have hAw : ∀ γ, H.mem γ → offX X A ⊆ γ.fixed → (offX X A).card ≤ w := fun γ hγ hact =>
      hLw A List.mem_cons_self (hclash _ (H.down (R := offP X A) hγ hact))
    rcases sieve_cases hstep with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
    · exact ih'.insert_of_sub hAX hP hle
    · by_cases hiX : i ∈ X
      · by_cases m0 : (i, false) ∈ P0.fixed
        · by_cases m1 : (i, true) ∈ P1.fixed
          · have o0 := offX_sub_of_insert hiX h0
            have o1 := offX_sub_of_insert hiX h1
            exact ih'.addLine
              (fun _ γ hγ hact => ih'.pair P0 hP0 P1 hP1 i hiX false m0 m1 γ hγ
                (o0.trans hact) (o1.trans hact))
              (fun _ _ _ _ _ _ _ γ hγ a1 _ => ih'.pair P0 hP0 P1 hP1 i hiX false m0 m1 γ hγ
                (o0.trans a1) (o1.trans a1))
          · refine ih'.insert_of_sub hAX hP1 fun ib hib => ?_
            rcases mem_insert.mp (h1 hib) with rfl | h
            · exact absurd hib m1
            · exact h
        · refine ih'.insert_of_sub hAX hP0 fun ib hib => ?_
          rcases mem_insert.mp (h0 hib) with rfl | h
          · exact absurd hib m0
          · exact h
      · -- resolution on a variable outside `X`: extend the member by that variable
        have step : ∀ γ₀, H.mem γ₀ → γ₀.width < k → offX X A ⊆ γ₀.fixed →
            (∀ ib ∈ A.fixed, ib.1 ∈ X → ∃ C' ∈ G, (ib.1, !ib.2) ∈ C'.fixed ∧
              offX X C' ⊆ γ₀.fixed) → False := by
          intro γ₀ hγ₀ hw hact hx
          obtain ⟨γ₁, hm1, hle, -, hi⟩ := H.exists_fixing hγ₀ hw i
          obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff γ₁ i).mp hi
          have main : ∀ P ∈ G, P.fixed ⊆ insert (i, b') A.fixed → False := by
            intro P hP hsub
            refine ih'.absurd_of_act hP hm1 (fun ib hib => ?_) (fun ib hib hX => ?_)
            · obtain ⟨h1', h2'⟩ := mem_offX.mp hib
              rcases mem_insert.mp (hsub h1') with rfl | h
              · exact hb'
              · exact hle (hact (mem_offX.mpr ⟨h, h2'⟩))
            · rcases mem_insert.mp (hsub hib) with rfl | h
              · exact absurd hX hiX
              · obtain ⟨C', hC', h3, h4⟩ := hx ib h hX
                exact ⟨C', hC', h3, h4.trans hle⟩
          cases b'
          · exact main P0 hP0 h0
          · exact main P1 hP1 h1
        refine ih'.addLine (fun hf γ hγ hact => ?_)
          (fun x hx c hxc C' hC' hC'x γ hγ a1 a2 => ?_)
        · have hw := hAw γ hγ hact
          have : w ≤ max w q := le_max_left _ _
          exact step (offP X A) (H.down hγ hact) (by
            show (offX X A).card < k
            omega) subset_rfl fun ib hib hX => absurd hX (hf ib hib)
        · set γ₀ := subPat γ (offX X A ∪ offX X C') (union_subset a1 a2) with hγ₀
          have hγ₀m : H.mem γ₀ := H.down hγ (subPat_le _ _ _)
          have hw1 := hAw γ hγ a1
          have hw2 := actw hGw C' hC' γ hγ a2
          have hγ₀w : γ₀.width ≤ (offX X A).card + (offX X C').card := card_union_le _ _
          have : w ≤ max w q := le_max_left _ _
          refine step γ₀ hγ₀m (by omega) subset_union_left fun ib hib hX => ?_
          have e := hAX.eq hx hxc hib hX
          subst e
          exact ⟨C', hC', hC'x, subset_union_right⟩
  | @subst G L D A σ hσ h' hcheck _ ih =>
    have hLX' : ∀ B ∈ L, XW1 X B := fun B hB => hLX B (List.mem_cons_of_mem _ hB)
    have hLw' : ∀ B ∈ L, Compat ρ (offP X B) → (offX X B).card ≤ w :=
      fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    have ih' := ih hD hLX' hLw'
    obtain ⟨hGX, hGw⟩ := facts h'.subset hLX' hLw'
    have hAX : XW1 X A := hLX A List.mem_cons_self
    have hAw : ∀ γ, H.mem γ → offX X A ⊆ γ.fixed → (offX X A).card ≤ w := fun γ hγ hact =>
      hLw A List.mem_cons_self (hclash _ (H.down (R := offP X A) hγ hact))
    have hbase := h'.base_subset
    have hN := hSX A σ hσ
    have hwm : w ≤ max w q := le_max_left _ _
    have hqm : q ≤ max w q := le_max_right _ _
    have hF'G : ∀ Q ∈ F', Q ∈ G := fun Q hQ => by
      rcases mem_union.mp (hbase (hF' hQ)) with h | h
      · exact h
      · exact absurd hQ (hD Q h)
    refine ih'.addLine (fun hf γ hγ hact => ?_) (fun x hx c hxc C' hC' hC'x γ hγ a1 a2 => ?_)
    · -- the line reads no variable of `X`: the classical argument
      have hAoff : offX X A = A.fixed := filter_true_of_mem hf
      have hAγ : A.fixed ⊆ γ.fixed := hAoff ▸ hact
      have hmemA : H.mem A := H.down hγ hAγ
      have hAw' : A.width ≤ w := by
        have := hAw γ hγ hact
        rwa [hAoff] at this
      obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hrig A A σ hσ (by omega) hmemA
      have hQfree : ∀ ib ∈ Q.fixed, ib.1 ∉ X := by
        rcases mem_insert.mp hQ with e | hQF
        · rw [e]; exact hf
        · exact hF'X Q hQF
      have hQG : Q ∈ insert A G := by
        rcases mem_insert.mp hQ with e | hQF
        · rw [e]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (hF'G Q hQF)
      have hQw : Q.width ≤ max w q := by
        rcases mem_insert.mp hQ with e | hQF
        · rw [e]; omega
        · exact (hFw Q (hF' hQF)).trans hqm
      rcases hcheck Q hQG with hk' | hup
      · exact hkill ((kills_fixX σ hQfree).mpr hk')
      · rw [← pull_fixX σ hQfree] at hup
        set β₁ := subPat β (A.fixed ∪ (fixX X σ).pull Q.fixed) hsub with hβ₁
        have hβ₁m : H.mem β₁ := H.down hβ (subPat_le _ _ _)
        have hβ₁w : β₁.width ≤ w + max w q := by
          have h1 := card_union_le A.fixed ((fixX X σ).pull Q.fixed)
          have h2 := card_pull_le (fixX X σ) Q.fixed
          have h3 : A.fixed.card ≤ w := hAw'
          have h4 : Q.fixed.card ≤ max w q := hQw
          show (A.fixed ∪ (fixX X σ).pull Q.fixed).card ≤ _
          omega
        have hnotX : ∀ ib ∈ A.fixed ∪ (fixX X σ).pull Q.fixed, ib.1 ∉ X := by
          intro ib hib
          rcases mem_union.mp hib with h | h
          · exact hf ib h
          · rw [pull_fixX σ hQfree] at h
            exact pull_notX hN hQfree ib h
        exact upContraX H hclash ih' hW1 hGw hβ₁m (by omega) hup (fun ib hib _ => hib)
          (fun ib hib hX => absurd hX (hnotX ib hib))
          (fun x hx ht _ => absurd hx (hnotX _ ht))
    · -- the line contains `(x, c)`, and `C'` contains the complementary setting
      set E := subPat γ (offX X A ∪ offX X C') (union_subset a1 a2) with hE
      have hEm : H.mem E := H.down hγ (subPat_le _ _ _)
      have hw1 := hAw γ hγ a1
      have hw2 := actw hGw C' hC' γ hγ a2
      have hEw : E.width ≤ 2 * max w q := by
        have : E.width ≤ (offX X A).card + (offX X C').card := card_union_le _ _
        omega
      have hC'X : XW1 X C' := hGX C' hC'
      obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hrig A E σ hσ hEw hEm
      -- the end of both cases: a face whose settings are `(x, c)` or lie off `X` in a member
      -- above `E` is not refuted by unit propagation
      have fin : ∀ (β₂ : Pattern n) (s : Finset (Fin n × Bool)), H.mem β₂ →
          β₂.width ≤ 4 * max w q + 1 → E.fixed ⊆ β₂.fixed →
          (∀ ib ∈ s, ib = (x, c) ∨ (ib.1 ∉ X ∧ ib ∈ β₂.fixed)) → UnitRefutable G s → False := by
        intro β₂ s hm2 hw2' hE2 hs hup
        refine upContraX H hclash ih' hW1 hGw hm2 (by omega) hup (fun ib hib hX => ?_)
          (fun ib hib hX C hC hCmem γ' hγ' hβγ hact => ?_) (fun x' hx' ht hf => ?_)
        · rcases hs ib hib with e | h
          · rw [e] at hX
            exact absurd hx hX
          · exact h.2
        · rcases hs ib hib with e | h
          · rw [e] at hCmem
            exact ih'.pair C hC C' hC' x hx c hCmem hC'x γ' hγ' hact
              ((subset_union_right.trans hE2).trans hβγ)
          · exact h.1 hX
        · rcases hs _ ht with e | h
          · rcases hs _ hf with e' | h'
            · exact absurd ((Prod.mk.inj e).2.trans (Prod.mk.inj e').2.symm) (by decide)
            · exact h'.1 hx'
          · exact h.1 hx'
      have hAs : ∀ ib ∈ A.fixed, ib = (x, c) ∨ (ib.1 ∉ X ∧ ib ∈ E.fixed) := by
        intro ib hib
        by_cases hX : ib.1 ∈ X
        · exact Or.inl (hAX.eq hx hxc hib hX)
        · exact Or.inr ⟨hX, subset_union_left (mem_offX.mpr ⟨hib, hX⟩)⟩
      rcases mem_insert.mp hQ with e | hQF
      · -- the obstruction is `E` itself: the image of the corner lies under `A` or under `C'`
        rw [e] at hkill hsub
        set β₁ := subPat β (E.fixed ∪ (fixX X σ).pull E.fixed) hsub with hβ₁
        have hβ₁m : H.mem β₁ := H.down hβ (subPat_le _ _ _)
        have hβ₁w : β₁.width ≤ 4 * max w q := by
          have h1 := card_union_le E.fixed ((fixX X σ).pull E.fixed)
          have h2 := card_pull_le (fixX X σ) E.fixed
          have h3 : E.fixed.card ≤ 2 * max w q := hEw
          show (E.fixed ∪ (fixX X σ).pull E.fixed).card ≤ _
          omega
        have hEβ₁ : E.fixed ⊆ β₁.fixed := subset_union_left
        -- the value of the image at `x`
        obtain ⟨c', β₂, hm2, hw2', hle2, hne, hlp⟩ : ∃ (c' : Bool) (β₂ : Pattern n),
            H.mem β₂ ∧ β₂.width ≤ 4 * max w q + 1 ∧ β₁.fixed ⊆ β₂.fixed ∧
            σ x ≠ .inl (!c') ∧ ∀ jb ∈ LitSubst.litPull (σ x) c',
              jb = (x, c) ∨ (jb.1 ∉ X ∧ jb ∈ β₂.fixed) := by
          rcases hσx : σ x with c0 | ⟨j, e'⟩
          · refine ⟨c0, β₁, hβ₁m, by omega, subset_rfl, ?_, ?_⟩
            · intro h
              have := Sum.inl.inj h
              cases c0 <;> simp at this
            · intro jb hjb
              simp [LitSubst.litPull] at hjb
          · by_cases hj : j ∈ X
            · have hjx : j = x := hN x (j, e') hσx hj
              subst hjx
              refine ⟨c ^^ e', β₁, hβ₁m, by omega, subset_rfl, by simp, ?_⟩
              intro jb hjb
              obtain ⟨p, hp, rfl⟩ := mem_litPull.mp hjb
              obtain rfl := Sum.inr.inj hp
              left
              simp
            · obtain ⟨β₂, hm2, hle2, hw2', hi2⟩ := H.exists_fixing hβ₁m (by omega) j
              obtain ⟨d, hd⟩ := (Pattern.mem_support_iff β₂ j).mp hi2
              refine ⟨d ^^ e', β₂, hm2, by omega, hle2, by simp, ?_⟩
              intro jb hjb
              obtain ⟨p, hp, rfl⟩ := mem_litPull.mp hjb
              obtain rfl := Sum.inr.inj hp
              right
              refine ⟨hj, ?_⟩
              have : ((d ^^ e') ^^ e') = d := by cases d <;> cases e' <;> rfl
              show (j, (d ^^ e') ^^ e') ∈ β₂.fixed
              rw [this]
              exact hd
        -- the line under which the image falls
        obtain ⟨P, hP, hPx, hPoff, hPX⟩ : ∃ P ∈ insert A G, (x, c') ∈ P.fixed ∧
            offX X P ⊆ E.fixed ∧ XW1 X P := by
          rcases bool_cases c' c with e'' | e''
          · exact ⟨A, mem_insert_self _ _, e'' ▸ hxc, subset_union_left, hAX⟩
          · exact ⟨C', mem_insert_of_mem hC', e'' ▸ hC'x, subset_union_right, hC'X⟩
        have hPfix : ∀ ib ∈ P.fixed, ib = (x, c') ∨ ib ∈ offX X P := by
          intro ib hib
          by_cases hX : ib.1 ∈ X
          · exact Or.inl (hPX.eq hx hPx hib hX)
          · exact Or.inr (mem_offX.mpr ⟨hib, hX⟩)
        rcases hcheck P hP with hk' | hup
        · obtain ⟨ib, hib, hk⟩ := hk'
          rcases hPfix ib hib with e'' | h
          · rw [e''] at hk
            exact hne hk
          · exact hkill ⟨ib, hPoff h, by
              rw [fixX_of_not_mem σ (mem_offX.mp h).2]
              exact hk⟩
        · refine fin β₂ _ hm2 hw2' (hEβ₁.trans hle2) (fun ib hib => ?_) hup
          rcases mem_union.mp hib with h | h
          · rcases hAs ib h with e'' | ⟨h1, h2⟩
            · exact Or.inl e''
            · exact Or.inr ⟨h1, hle2 (hEβ₁ h2)⟩
          · obtain ⟨jb, hjb, hmem⟩ := mem_pull.mp h
            rcases hPfix jb hjb with e'' | h'
            · rw [e''] at hmem
              exact hlp ib hmem
            · have hjX := (mem_offX.mp h').2
              refine Or.inr ⟨?_, hle2 (subset_union_right ?_)⟩
              · obtain ⟨p, hp, rfl⟩ := mem_litPull.mp hmem
                exact fun hX => hjX (hN jb.1 p hp hX ▸ hX)
              · exact mem_pull.mpr ⟨jb, hPoff h', by rwa [fixX_of_not_mem σ hjX]⟩
      · -- the obstruction is a clause of `F'`
        have hQfree := hF'X Q hQF
        rcases hcheck Q (mem_insert_of_mem (hF'G Q hQF)) with hk' | hup
        · exact hkill ((kills_fixX σ hQfree).mpr hk')
        · set β₁ := subPat β (E.fixed ∪ (fixX X σ).pull Q.fixed) hsub with hβ₁
          have hβ₁m : H.mem β₁ := H.down hβ (subPat_le _ _ _)
          have hβ₁w : β₁.width ≤ 4 * max w q + 1 := by
            have h1 := card_union_le E.fixed ((fixX X σ).pull Q.fixed)
            have h2 := card_pull_le (fixX X σ) Q.fixed
            have h3 : E.fixed.card ≤ 2 * max w q := hEw
            have h4 : Q.fixed.card ≤ q := hFw Q (hF' hQF)
            show (E.fixed ∪ (fixX X σ).pull Q.fixed).card ≤ _
            omega
          refine fin β₁ _ hβ₁m hβ₁w subset_union_left (fun ib hib => ?_) hup
          rcases mem_union.mp hib with h | h
          · rcases hAs ib h with e'' | ⟨h1, h2⟩
            · exact Or.inl e''
            · exact Or.inr ⟨h1, subset_union_left h2⟩
          · refine Or.inr ⟨pull_notX hN hQfree ib h, subset_union_right ?_⟩
            rwa [pull_fixX σ hQfree]
  | @delDerived G L D P _ _ ih => exact (ih hD hLX hLw).mono (erase_subset _ _)
  | @delInit G L D P _ _ ih =>
    exact (ih (fun Q hQ => hD Q (mem_insert_of_mem hQ)) hLX hLw).mono (erase_subset _ _)

/-! ### The counting -/

open Classical in
/-- **The lower bound for released variables read one at a time.** Families for `F` indexed by
`Fin M`, compatible with restrictions `ρ i` such that a face wider than `w` is compatible with
at most `M / 2^b` of them, and rigid for `F'` as in `DelBud.relInv`. Every derivation of the
empty clause from `F` that never erases a clause of `F'`, whose lines read at most one variable
of `X` and whose witnesses send no variable to a literal of another variable of `X`, has
`2^b ≤ |L|`. -/
theorem release_local_core {F' : Finset (Pattern n)} {q w b M : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    (hF'X : ∀ Q ∈ F', ∀ ib ∈ Q.fixed, ib.1 ∉ X) (hFX : ∀ Q ∈ F, XW1 X Q)
    {ρ : Fin M → Pattern n} {fam : Fin M → ConsistencyFamily F k} (hM : 0 < M)
    (hclash : ∀ i P, (fam i).mem P → Compat (ρ i) P)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ M)
    (hk : 6 * max w q + 3 < k)
    {S : Pattern n → LitSubst n → Prop} (hSX : ∀ A σ, S A σ → NoXImg X σ)
    (hrig : ∀ (i : Fin M) (A E : Pattern n) (σ : LitSubst n), S A σ → E.width ≤ 2 * max w q →
      (fam i).mem E → ∃ Q ∈ insert E F', ¬ (fixX X σ).Kills Q.fixed ∧
        ∃ β, (fam i).mem β ∧ E.fixed ∪ (fixX X σ).pull Q.fixed ⊆ β.fixed)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (hLX : ∀ A ∈ L, XW1 X A) (href : Pattern.empty n ∈ G) :
    2 ^ b ≤ L.length := by
  by_contra hlt
  push Not at hlt
  set Wide := L.toFinset.filter fun A => w < (offX X A).card with hWide
  set Bad := Wide.biUnion fun A => (univ : Finset (Fin M)).filter fun i =>
    Compat (ρ i) (offP X A) with hBad
  have hWidec : Wide.card ≤ L.length := (card_filter_le _ _).trans (List.toFinset_card_le L)
  have h1 : 2 ^ b * Bad.card ≤ Wide.card * M := by
    calc 2 ^ b * Bad.card ≤ 2 ^ b * ∑ A ∈ Wide,
          ((univ : Finset (Fin M)).filter fun i => Compat (ρ i) (offP X A)).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ A ∈ Wide, 2 ^ b *
          ((univ : Finset (Fin M)).filter fun i => Compat (ρ i) (offP X A)).card := by
          rw [mul_sum]
      _ ≤ ∑ _A ∈ Wide, M := sum_le_sum fun A hA => hspread (offP X A) (mem_filter.mp hA).2
      _ = Wide.card * M := by rw [sum_const, smul_eq_mul]
  have hlt2 : Bad.card < M := by
    by_contra hge
    push Not at hge
    have h2 : 2 ^ b * M ≤ L.length * M :=
      (Nat.mul_le_mul_left _ hge).trans (h1.trans (Nat.mul_le_mul_right _ hWidec))
    have := Nat.le_of_mul_le_mul_right h2 hM
    omega
  obtain ⟨i, hiBad⟩ : ∃ i : Fin M, i ∉ Bad := by
    by_contra hno
    push Not at hno
    have : M ≤ Bad.card := by
      have h := card_le_card (fun i _ => hno i : (univ : Finset (Fin M)) ⊆ Bad)
      rwa [card_univ, Fintype.card_fin] at h
    omega
  have hLw : ∀ A ∈ L, Compat (ρ i) (offP X A) → (offX X A).card ≤ w := by
    intro A hA hc
    by_contra hw
    push Not at hw
    exact hiBad (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨List.mem_toFinset.mpr hA, hw⟩,
      mem_filter.mpr ⟨mem_univ _, hc⟩⟩)
  have hinv := DelBud.relInv hq hFw hF' hF'X hFX (fam i) (hclash i) hk hSX (hrig i) hL hD hLX hLw
  exact hinv.free _ href (by simp [Pattern.empty]) (Pattern.empty n) (fam i).empty_mem
    (by simp [offX, Pattern.empty])

end TableRel

end Cnf

end Redundancy
