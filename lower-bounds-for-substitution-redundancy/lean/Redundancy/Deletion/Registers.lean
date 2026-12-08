import Redundancy.Deletion.FreedVariables

/-!
# Released variables read as registers

The invariant of the released-variable lower bound for added clauses that read a whole register
(a block of at most `r` released variables) at a time; the loss is a factor `2^r` in the width
(`register_local_core`). Serves the supporting register lower bound (not in the paper).
-/

namespace Redundancy

namespace Registers

open Cnf

open Counting NearAutomorphism XorExpansion XorRigidity Finset Cnf.TableRel

variable {n : ℕ}

/-- The released variables of the line lie in `R`. -/
def InReg (X R : Finset (Fin n)) (C : Pattern n) : Prop := ∀ ib ∈ C.fixed, ib.1 ∈ X → ib.1 ∈ R

/-- The settings of the line on `X` agree with the corner `v`. -/
def CovX (X : Finset (Fin n)) (C : Pattern n) (v : Vertex n) : Prop :=
  ∀ ib ∈ C.fixed, ib.1 ∈ X → v ib.1 = ib.2

/-- **The lines of `G` active at `γ` cover the subcube of `{0,1}^R` cut out by the settings of
`t` on `R`.** -/
def RegCover (X R : Finset (Fin n)) (G : Finset (Pattern n)) (γ : Pattern n)
    (t : Finset (Fin n × Bool)) : Prop :=
  ∀ v : Vertex n, (∀ ib ∈ t, ib.1 ∈ R → v ib.1 = ib.2) →
    ∃ C ∈ G, InReg X R C ∧ offX X C ⊆ γ.fixed ∧ CovX X C v

/-- `R` is a register (or empty). -/
def ValidReg (X : Finset (Fin n)) (bl : Fin n → Finset (Fin n)) (R : Finset (Fin n)) : Prop :=
  R ⊆ X ∧ ∀ x ∈ R, bl x = R

/-- **The registers**: `bl` partitions `X` into blocks of at most `r` variables. -/
structure BlkOK (X : Finset (Fin n)) (bl : Fin n → Finset (Fin n)) (r : ℕ) : Prop where
  self : ∀ x ∈ X, x ∈ bl x
  sub : ∀ x ∈ X, bl x ⊆ X
  card : ∀ x ∈ X, (bl x).card ≤ r
  eq : ∀ x ∈ X, ∀ y ∈ bl x, bl y = bl x

/-- **The line is register-local**: all its released variables lie in one register. -/
def LineReg (X : Finset (Fin n)) (bl : Fin n → Finset (Fin n)) (C : Pattern n) : Prop :=
  ∀ ib ∈ C.fixed, ib.1 ∈ X → InReg X (bl ib.1) C

/-- **The line is atomic**: if it reads a variable of a register, it reads the whole register. -/
def Atomic (X : Finset (Fin n)) (bl : Fin n → Finset (Fin n)) (C : Pattern n) : Prop :=
  ∀ ib ∈ C.fixed, ib.1 ∈ X → bl ib.1 ⊆ C.support

/-- **The witness respects the registers**: a variable sent to a literal of a released variable
is a released variable of the same register. -/
def RegImg (X : Finset (Fin n)) (bl : Fin n → Finset (Fin n)) (σ : LitSubst n) : Prop :=
  ∀ (y : Fin n) (p : Fin n × Bool), σ y = .inr p → p.1 ∈ X → y ∈ X ∧ p.1 ∈ bl y

/-- **The register invariant.** -/
def RegInv {F : Finset (Pattern n)} {k : ℕ} (H : ConsistencyFamily F k) (X : Finset (Fin n))
    (bl : Fin n → Finset (Fin n)) (G : Finset (Pattern n)) : Prop :=
  ∀ γ, H.mem γ → ∀ R, ValidReg X bl R → ¬ RegCover X R G γ ∅

variable {X : Finset (Fin n)} {bl : Fin n → Finset (Fin n)} {r : ℕ}

theorem noXImg_regImg {σ : LitSubst n} (hB : BlkOK X bl r) (h : NoXImg X σ) :
    RegImg X bl σ := by
  intro y p hp hX
  have e := h y p hp hX
  rw [e] at hX ⊢
  exact ⟨hX, hB.self y hX⟩

theorem validReg_empty : ValidReg X bl ∅ := ⟨empty_subset _, fun _ h => absurd h (notMem_empty _)⟩

theorem validReg_bl (hB : BlkOK X bl r) {x : Fin n} (hx : x ∈ X) : ValidReg X bl (bl x) :=
  ⟨hB.sub x hx, fun y hy => hB.eq x hx y hy⟩

theorem ValidReg.card_le (hB : BlkOK X bl r) {R : Finset (Fin n)} (hR : ValidReg X bl R) :
    R.card ≤ r := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [← hR.2 x hx]
    exact hB.card x (hR.1 hx)

theorem ValidReg.eq_of_mem {R R' : Finset (Fin n)} (hR : ValidReg X bl R)
    (hR' : ValidReg X bl R') {x : Fin n} (hx : x ∈ R) (hx' : x ∈ R') : R = R' :=
  (hR.2 x hx).symm.trans (hR'.2 x hx')

theorem LineReg.exists_reg (hB : BlkOK X bl r) {C : Pattern n} (h : LineReg X bl C) :
    ∃ R, ValidReg X bl R ∧ InReg X R C := by
  by_cases hx : ∃ ib ∈ C.fixed, ib.1 ∈ X
  · obtain ⟨ib, hib, hX⟩ := hx
    exact ⟨bl ib.1, validReg_bl hB hX, h ib hib hX⟩
  · push Not at hx
    exact ⟨∅, validReg_empty, fun ib hib hX => absurd hX (hx ib hib)⟩

theorem RegCover.mono_t {R : Finset (Fin n)} {G : Finset (Pattern n)} {γ : Pattern n}
    {t t' : Finset (Fin n × Bool)} (h : ∀ ib ∈ t, ib.1 ∈ R → ib ∈ t')
    (hc : RegCover X R G γ t) : RegCover X R G γ t' :=
  fun v hv => hc v fun ib hib hR => hv ib (h ib hib hR) hR

theorem RegCover.mono_G {R : Finset (Fin n)} {G G' : Finset (Pattern n)} {γ : Pattern n}
    {t : Finset (Fin n × Bool)} (h : G ⊆ G') (hc : RegCover X R G γ t) :
    RegCover X R G' γ t := fun v hv => by
  obtain ⟨C, hC, h1, h2, h3⟩ := hc v hv
  exact ⟨C, h hC, h1, h2, h3⟩

theorem RegInv.mono {F : Finset (Pattern n)} {k : ℕ} {H : ConsistencyFamily F k}
    {G G' : Finset (Pattern n)} (hinv : RegInv H X bl G) (h : G' ⊆ G) : RegInv H X bl G' :=
  fun γ hγ R hR hc => hinv γ hγ R hR (hc.mono_G h)

/-- The corners that vanish off `R`. -/
noncomputable def normCorners (R : Finset (Fin n)) : Finset (Vertex n) := by
  classical
  exact univ.filter fun v : Vertex n => ∀ x, x ∉ R → v x = false

theorem card_normCorners_le (R : Finset (Fin n)) : (normCorners R).card ≤ 2 ^ R.card := by
  classical
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun v => R.filter fun x => v x = true) ?_ ?_
  · intro v _
    exact mem_powerset.mpr (filter_subset _ _)
  · intro v hv v' hv' he
    have hv0 : ∀ x, x ∉ R → v x = false := by simpa [normCorners] using hv
    have hv0' : ∀ x, x ∉ R → v' x = false := by simpa [normCorners] using hv'
    funext x
    by_cases hx : x ∈ R
    · have h1 : x ∈ R.filter (fun x => v x = true) ↔ x ∈ R.filter (fun x => v' x = true) := by
        simp only at he
        rw [he]
      simp only [mem_filter, hx, true_and] at h1
      cases h : v x <;> cases h' : v' x <;> simp_all
    · rw [hv0 x hx, hv0' x hx]

/-- **At most `2^|R|` lines cover the cube of a register.** -/
theorem RegCover.shrink {R : Finset (Fin n)} {G : Finset (Pattern n)} {γ : Pattern n}
    {t : Finset (Fin n × Bool)} (hc : RegCover X R G γ t) :
    ∃ Sel ⊆ G, Sel.card ≤ 2 ^ R.card ∧ (∀ C ∈ Sel, InReg X R C ∧ offX X C ⊆ γ.fixed) ∧
      ∀ v : Vertex n, (∀ ib ∈ t, ib.1 ∈ R → v ib.1 = ib.2) → ∃ C ∈ Sel, CovX X C v := by
  classical
  let good : Vertex n → Prop := fun v => ∃ C ∈ G, InReg X R C ∧ offX X C ⊆ γ.fixed ∧ CovX X C v
  let f : Vertex n → Pattern n := fun v => if h : good v then h.choose else Pattern.empty n
  have hf : ∀ v, good v → f v ∈ G ∧ InReg X R (f v) ∧ offX X (f v) ⊆ γ.fixed ∧ CovX X (f v) v :=
    fun v h => by
      simp only [f, dif_pos h]
      exact h.choose_spec
  let T := (normCorners R).filter fun v => ∀ ib ∈ t, ib.1 ∈ R → v ib.1 = ib.2
  refine ⟨T.image f, fun C hC => ?_, ?_, fun C hC => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hvT, rfl⟩ := mem_image.mp hC
    exact (hf v (hc v (mem_filter.mp hvT).2)).1
  · exact card_image_le.trans ((card_filter_le _ _).trans (card_normCorners_le R))
  · obtain ⟨v, hvT, rfl⟩ := mem_image.mp hC
    obtain ⟨-, h2, h3, -⟩ := hf v (hc v (mem_filter.mp hvT).2)
    exact ⟨h2, h3⟩
  · let v' : Vertex n := fun x => if x ∈ R then v x else false
    have hv' : ∀ ib ∈ t, ib.1 ∈ R → v' ib.1 = ib.2 := fun ib hib hR => by
      simp only [v', if_pos hR]
      exact hv ib hib hR
    have hT : v' ∈ T := by
      refine mem_filter.mpr ⟨?_, hv'⟩
      simp only [normCorners, mem_filter, mem_univ, true_and]
      intro x hx
      simp [v', hx]
    obtain ⟨-, h2, -, h4⟩ := hf v' (hc v' hv')
    refine ⟨f v', mem_image_of_mem _ hT, fun ib hib hX => ?_⟩
    have hR := h2 ib hib hX
    have := h4 ib hib hX
    simpa [v', hR] using this

/-- The face of the union of the parts off `X` of a set of lines active at `γ`. -/
theorem exists_sub_member {F : Finset (Pattern n)} {k : ℕ} {H : ConsistencyFamily F k}
    {γ : Pattern n} (hγ : H.mem γ) {Sel : Finset (Pattern n)} {M : ℕ}
    (hact : ∀ C ∈ Sel, offX X C ⊆ γ.fixed) (hw : ∀ C ∈ Sel, (offX X C).card ≤ M)
    (base : Finset (Fin n × Bool)) (hbase : base ⊆ γ.fixed) :
    ∃ E : Pattern n, H.mem E ∧ E.fixed ⊆ γ.fixed ∧ base ⊆ E.fixed ∧
      E.width ≤ base.card + Sel.card * M ∧ ∀ C ∈ Sel, offX X C ⊆ E.fixed := by
  classical
  have hsub : base ∪ Sel.biUnion (offX X) ⊆ γ.fixed :=
    union_subset hbase (biUnion_subset.mpr hact)
  refine ⟨subPat γ _ hsub, H.down hγ (subPat_le _ _ _), hsub, subset_union_left, ?_,
    fun C hC => subset_union_right.trans' (subset_biUnion_of_mem _ hC)⟩
  show (base ∪ Sel.biUnion (offX X)).card ≤ _
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine card_biUnion_le.trans ?_
  calc ∑ C ∈ Sel, (offX X C).card ≤ ∑ _C ∈ Sel, M := sum_le_sum fun C hC => hw C hC
    _ = Sel.card * M := by rw [sum_const, smul_eq_mul]

/-- **Unit propagation from a family with the register invariant.** A face whose settings off
`X` lie in a member `β`, and whose settings on `X` cut out, in every register, a subcube that no
member above `β` (of width at most `β.width + (2^r + 1) M + 1`) covers by active lines, is not
refuted by unit propagation. -/
theorem upContraR {F : Finset (Pattern n)} {k : ℕ} {ρ : Pattern n} (H : ConsistencyFamily F k)
    (hclash : ∀ P, H.mem P → Compat ρ P) (hBl : BlkOK X bl r) {G : Finset (Pattern n)}
    {M : ℕ} (hM : 1 ≤ M) (hGw : ∀ B ∈ G, Compat ρ (offP X B) → (offX X B).card ≤ M)
    (hGX : ∀ B ∈ G, LineReg X bl B)
    {β : Pattern n} (hβ : H.mem β) (hβk : β.width + 2 ^ r * M + M + 1 < k)
    {s : Finset (Fin n × Bool)} (hup : UnitRefutable G s)
    (hsV : ∀ ib ∈ s, ib.1 ∉ X → ib ∈ β.fixed)
    (hsX : ∀ γ, H.mem γ → β.fixed ⊆ γ.fixed → γ.width ≤ β.width + 2 ^ r * M + M + 1 →
      ∀ R, ValidReg X bl R → ¬ RegCover X R G γ s) : False := by
  classical
  set Bd := β.width + 2 ^ r * M + M + 1 with hBd
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hMT : M ≤ 2 ^ r * M := Nat.le_mul_of_pos_left M (by omega)
  let Forced : Fin n × Bool → Prop := fun ib =>
    ∀ γ, H.mem γ → β.fixed ⊆ γ.fixed → γ.width ≤ Bd → (ib.1, !ib.2) ∉ γ.fixed
  let Safe : Finset (Fin n × Bool) → Prop := fun s =>
    ∀ γ, H.mem γ → β.fixed ⊆ γ.fixed → γ.width ≤ Bd → ∀ R, ValidReg X bl R →
      ¬ RegCover X R G γ s
  have actw : ∀ B ∈ G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed → (offX X B).card ≤ M :=
    fun B hB γ hγ hact => hGw B hB (hclash _ (H.down (R := offP X B) hγ hact))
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
  -- a line active at a member above `β` whose settings on `X` are in `s`: not safe
  have lineCov : ∀ (s : Finset (Fin n × Bool)) (B : Pattern n), B ∈ G → ∀ γ₁, H.mem γ₁ →
      β.fixed ⊆ γ₁.fixed → γ₁.width ≤ Bd → offX X B ⊆ γ₁.fixed →
      (∀ ib ∈ B.fixed, ib.1 ∈ X → ib ∈ s) → Safe s → False := by
    intro s B hB γ₁ h1 hle hw hact hXs hS
    obtain ⟨R, hR, hBR⟩ := (hGX B hB).exists_reg hBl
    exact hS γ₁ h1 hle hw R hR fun v hv =>
      ⟨B, hB, hBR, hact, fun ib hib hX => hv ib (hXs ib hib hX) (hBR ib hib hX)⟩
  have confl : ∀ (s : Finset (Fin n × Bool)) (B : Pattern n), B ∈ G → B.fixed ⊆ s →
      (∀ ib ∈ s, ib.1 ∉ X → Forced ib) → Safe s → False := by
    intro s B hB hsub gV hS
    obtain ⟨γ₁, h1, hle, hw1, hact⟩ := cover B hB β hβ subset_rfl (by omega)
      (fun ib hib => Or.inr (gV ib (hsub (mem_offX.mp hib).1) (mem_offX.mp hib).2))
    exact lineCov s B hB γ₁ h1 hle hw1 hact (fun ib hib _ => hsub hib) hS
  have key : ∀ s : Finset (Fin n × Bool), UnitRefutable G s →
      (∀ ib ∈ s, ib.1 ∉ X → Forced ib) → Safe s → False := by
    intro s hs
    induction hs with
    | conflict hB' hsub => exact fun gV hS => confl _ _ hB' hsub gV hS
    | clash i ht hf =>
      intro gV hS
      by_cases hiX : i ∈ X
      · refine hS β hβ subset_rfl (by omega) (bl i) (validReg_bl hBl hiX) fun v hv => ?_
        have h1 := hv _ ht (hBl.self i hiX)
        have h2 := hv _ hf (hBl.self i hiX)
        rw [h1] at h2
        simp at h2
      · obtain ⟨γ, h1, hle, hw, hi⟩ := H.exists_fixing hβ (by omega) i
        obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff γ i).mp hi
        cases b'
        · exact gV (i, true) ht hiX γ h1 hle (by omega) hb'
        · exact gV (i, false) hf hiX γ h1 hle (by omega) hb'
    | @unit s B i b hB' hsub _ ih =>
      intro gV hS
      by_cases hiX : i ∈ X
      · by_cases hmemB : (i, b) ∈ B.fixed
        · have hoff : ∀ ib ∈ offX X B, Forced ib := by
            intro ib hib
            obtain ⟨h1, h2⟩ := mem_offX.mp hib
            rcases mem_insert.mp (hsub h1) with rfl | h3
            · exact absurd hiX h2
            · exact gV ib h3 h2
          refine ih (fun ib hib hX => ?_) (fun γ hγ hβγ hw R hR hc => ?_)
          · rcases mem_insert.mp hib with rfl | h
            · exact absurd hiX hX
            · exact gV ib h hX
          · by_cases hiR : i ∈ R
            · obtain ⟨Sel, hSel, hSc, hSa, hSv⟩ := hc.shrink
              have hScard : Sel.card ≤ 2 ^ r :=
                hSc.trans (Nat.pow_le_pow_right (by norm_num) (hR.card_le hBl))
              obtain ⟨γ₀, hγ₀, hγ₀γ, hβγ₀, hγ₀w, hSγ₀⟩ := exists_sub_member hγ
                (fun C hC => (hSa C hC).2)
                (fun C hC => actw C (hSel hC) γ hγ (hSa C hC).2) β.fixed hβγ
              have hγ₀w' : γ₀.width + M ≤ Bd := by
                have : Sel.card * M ≤ 2 ^ r * M := Nat.mul_le_mul_right _ hScard
                have : β.fixed.card = β.width := rfl
                omega
              obtain ⟨γ₁, h1, hle, hw1, hact⟩ := cover B hB' γ₀ hγ₀ hβγ₀ hγ₀w'
                (fun ib hib => Or.inr (hoff ib hib))
              refine hS γ₁ h1 (hβγ₀.trans hle) hw1 R hR fun v hv => ?_
              have hBR : InReg X R B := by
                have := (hGX B hB') _ hmemB hiX
                rwa [hR.2 i hiR] at this
              by_cases hvi : v i = b
              · refine ⟨B, hB', hBR, hact, fun ib hib hX => ?_⟩
                rcases mem_insert.mp (hsub hib) with e | h
                · rw [e]; exact hvi
                · exact hv ib h (hBR ib hib hX)
              · obtain ⟨C, hC, hCv⟩ := hSv v fun ib hib hibR => by
                  rcases mem_insert.mp hib with e | h
                  · rw [e]
                    show v i = !b
                    revert hvi
                    cases v i <;> cases b <;> decide
                  · exact hv ib h hibR
                exact ⟨C, hSel hC, (hSa C hC).1, (hSγ₀ C hC).trans hle, hCv⟩
            · exact hS γ hγ hβγ hw R hR (hc.mono_t fun ib hib hibR => by
                rcases mem_insert.mp hib with e | h
                · rw [e] at hibR; exact absurd hibR hiR
                · exact h)
        · refine confl s B hB' (fun ib hib => ?_) gV hS
          rcases mem_insert.mp (hsub hib) with rfl | h
          · exact absurd hib hmemB
          · exact h
      · refine ih (fun ib hib hX => ?_) (fun γ hγ hβγ hw R hR hc => ?_)
        · rcases mem_insert.mp hib with rfl | h
          · intro γ hγ hβγ hw hmem
            rw [Bool.not_not] at hmem
            set γ₀ := subPat γ (insert (i, b) β.fixed) (insert_subset hmem hβγ) with hγ₀
            have hγ₀m : H.mem γ₀ := H.down hγ (subPat_le _ _ _)
            have hγ₀w : γ₀.width ≤ β.width + 1 := card_insert_le _ _
            obtain ⟨γ₁, h1, hle, hw1, hact1⟩ := cover B hB' γ₀ hγ₀m (subset_insert _ _)
              (by omega) (fun ib hib => by
                obtain ⟨h1, h2⟩ := mem_offX.mp hib
                rcases mem_insert.mp (hsub h1) with rfl | h3
                · exact Or.inl (mem_insert_self _ _)
                · exact Or.inr (gV ib h3 h2))
            refine lineCov s B hB' γ₁ h1 ((subset_insert _ _).trans hle) hw1 hact1
              (fun ib hib hX => ?_) hS
            rcases mem_insert.mp (hsub hib) with rfl | h3
            · exact absurd hX hiX
            · exact h3
          · exact gV ib h hX
        · exact hS γ hγ hβγ hw R hR (hc.mono_t fun ib hib hibR => by
            rcases mem_insert.mp hib with e | h
            · rw [e] at hibR; exact absurd (hR.1 hibR) hiX
            · exact h)
  refine key s hup (fun ib hib hX γ _ hβγ _ hmem => ?_) hsX
  have h1 := hβγ (hsV ib hib hX)
  obtain ⟨i, b⟩ := ib
  cases b
  · exact γ.consistent i ⟨hmem, h1⟩
  · exact γ.consistent i ⟨h1, hmem⟩

/-- A cover of a register by lines active at a member shrinks to at most `2^r` lines active at
a member of width at most `2^r M`. -/
theorem shrink_member {F : Finset (Pattern n)} {k : ℕ} {H : ConsistencyFamily F k}
    (hBl : BlkOK X bl r) {G : Finset (Pattern n)} {M : ℕ}
    (hw : ∀ B ∈ G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed → (offX X B).card ≤ M)
    {γ : Pattern n} (hγ : H.mem γ) {R : Finset (Fin n)} (hR : ValidReg X bl R)
    (hc : RegCover X R G γ ∅) :
    ∃ Sel ⊆ G, ∃ E : Pattern n, H.mem E ∧ E.fixed ⊆ γ.fixed ∧ E.width ≤ 2 ^ r * M ∧
      (∀ C ∈ Sel, InReg X R C ∧ offX X C ⊆ E.fixed) ∧ ∀ v, ∃ C ∈ Sel, CovX X C v := by
  obtain ⟨Sel, hSel, hSc, hSa, hSv⟩ := hc.shrink
  have hScard : Sel.card ≤ 2 ^ r :=
    hSc.trans (Nat.pow_le_pow_right (by norm_num) (hR.card_le hBl))
  obtain ⟨E, hE, hEγ, -, hEw, hSE⟩ := exists_sub_member hγ (fun C hC => (hSa C hC).2)
    (fun C hC => hw C (hSel hC) γ hγ (hSa C hC).2) ∅ (empty_subset _)
  refine ⟨Sel, hSel, E, hE, hEγ, ?_, fun C hC => ⟨(hSa C hC).1, hSE C hC⟩, fun v =>
    hSv v fun ib hib => absurd hib (notMem_empty _)⟩
  rw [card_empty, zero_add] at hEw
  exact hEw.trans (Nat.mul_le_mul_right _ hScard)

/-- **Start.** The clauses of the formula have the register invariant. -/
theorem regInv_start {F : Finset (Pattern n)} {k q : ℕ} (H : ConsistencyFamily F k)
    (hBl : BlkOK X bl r) (hFw : ∀ P ∈ F, P.width ≤ q) (hk : 2 ^ r * q + r ≤ k) :
    RegInv H X bl F := by
  intro γ hγ R hR hc
  obtain ⟨Sel, hSel, E, hE, -, hEw, hSa, hSv⟩ := shrink_member hBl (M := q)
    (fun B hB _ _ _ => (card_le_card (filter_subset _ _)).trans (hFw B hB)) hγ hR hc
  have hRc := hR.card_le hBl
  obtain ⟨β, hβ, hEβ, -, hRβ⟩ := H.extend_to R hE (by omega)
  obtain ⟨C, hC, hCv⟩ := hSv (vtx β)
  refine H.avoids C (hSel hC) (H.down hβ fun ib hib => ?_)
  by_cases hX : ib.1 ∈ X
  · have hiR := (hSa C hC).1 ib hib hX
    have h1 := hCv ib hib hX
    have hm := mem_fixed_vtx (hRβ hiR)
    rw [h1] at hm
    exact hm
  · exact hEβ ((hSa C hC).2 (mem_offX.mpr ⟨hib, hX⟩))

/-- **Sieve steps keep the register invariant.** -/
theorem regInv_sieve {F : Finset (Pattern n)} {k M : ℕ} {H : ConsistencyFamily F k}
    (hBl : BlkOK X bl r) {G : Finset (Pattern n)} {A : Pattern n} (hinv : RegInv H X bl G)
    (hstep : FamilySieveStep G A) (hGX : ∀ B ∈ G, LineReg X bl B)
    (hIw : ∀ B ∈ insert A G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed → (offX X B).card ≤ M)
    (hk : 2 ^ r * M < k) : RegInv H X bl (insert A G) := by
  intro γ hγ R hR hc
  by_cases hAu : InReg X R A ∧ offX X A ⊆ γ.fixed
  swap
  · exact hinv γ hγ R hR fun v hv => by
      obtain ⟨C, hC, h1, h2, h3⟩ := hc v hv
      rcases mem_insert.mp hC with rfl | hCG
      · exact absurd ⟨h1, h2⟩ hAu
      · exact ⟨C, hCG, h1, h2, h3⟩
  obtain ⟨hAR, hAγ⟩ := hAu
  have repl : (∀ v, CovX X A v → ∃ C ∈ G, InReg X R C ∧ offX X C ⊆ γ.fixed ∧ CovX X C v) →
      False := fun hA => hinv γ hγ R hR fun v hv => by
    obtain ⟨C, hC, h1, h2, h3⟩ := hc v hv
    rcases mem_insert.mp hC with rfl | hCG
    · exact hA v h3
    · exact ⟨C, hCG, h1, h2, h3⟩
  have sub : ∀ P ∈ G, P.fixed ⊆ A.fixed → False := fun P hP hle =>
    repl fun v hv => ⟨P, hP, fun ib hib hX => hAR ib (hle hib) hX,
      (offX_mono hle).trans hAγ, fun ib hib hX => hv ib (hle hib) hX⟩
  rcases sieve_cases hstep with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact sub P hP hle
  have notin : ∀ (b : Bool) (Pb : Pattern n), Pb ∈ G → Pb.fixed ⊆ insert (i, b) A.fixed →
      (i, b) ∉ Pb.fixed → False := fun b Pb hPb hle hm => sub Pb hPb fun ib hib => by
    rcases mem_insert.mp (hle hib) with e | h
    · rw [e] at hib; exact absurd hib hm
    · exact h
  by_cases hiX : i ∈ X
  · have hPoff : ∀ (b : Bool) (Pb : Pattern n), Pb.fixed ⊆ insert (i, b) A.fixed →
        offX X Pb ⊆ γ.fixed := fun b Pb h => (offX_sub_of_insert hiX h).trans hAγ
    by_cases hiR : i ∈ R
    · refine repl fun v hv => ?_
      have gen : ∀ (b : Bool) (Pb : Pattern n), Pb ∈ G → Pb.fixed ⊆ insert (i, b) A.fixed →
          v i = b → ∃ C ∈ G, InReg X R C ∧ offX X C ⊆ γ.fixed ∧ CovX X C v := by
        intro b Pb hPb hle hvi
        refine ⟨Pb, hPb, fun ib hib hX => ?_, hPoff b Pb hle, fun ib hib hX => ?_⟩
        · rcases mem_insert.mp (hle hib) with e | h
          · rw [e]; exact hiR
          · exact hAR ib h hX
        · rcases mem_insert.mp (hle hib) with e | h
          · rw [e]; exact hvi
          · exact hv ib h hX
      cases hvi : v i
      · exact gen false P0 hP0 h0 hvi
      · exact gen true P1 hP1 h1 hvi
    · by_cases m0 : (i, false) ∈ P0.fixed
      · by_cases m1 : (i, true) ∈ P1.fixed
        · have hone : ∀ (b : Bool) (Pb : Pattern n), Pb ∈ G → (i, b) ∈ Pb.fixed →
              Pb.fixed ⊆ insert (i, b) A.fixed → ∀ ib ∈ Pb.fixed, ib.1 ∈ X → ib = (i, b) := by
            intro b Pb hPb hm hle ib hib hX
            rcases mem_insert.mp (hle hib) with e | h
            · exact e
            · exfalso
              have e1 : bl ib.1 = R := hR.2 _ (hAR ib h hX)
              have e2 : bl ib.1 = bl i := hBl.eq i hiX _ ((hGX Pb hPb) _ hm hiX ib hib hX)
              exact hiR (e1 ▸ e2 ▸ hBl.self i hiX)
          refine hinv γ hγ (bl i) (validReg_bl hBl hiX) fun v _ => ?_
          have gen : ∀ (b : Bool) (Pb : Pattern n), Pb ∈ G → (i, b) ∈ Pb.fixed →
              Pb.fixed ⊆ insert (i, b) A.fixed → v i = b →
              ∃ C ∈ G, InReg X (bl i) C ∧ offX X C ⊆ γ.fixed ∧ CovX X C v := by
            intro b Pb hPb hm hle hvi
            refine ⟨Pb, hPb, fun ib hib hX => ?_, hPoff b Pb hle, fun ib hib hX => ?_⟩
            · rw [hone b Pb hPb hm hle ib hib hX]; exact hBl.self i hiX
            · rw [hone b Pb hPb hm hle ib hib hX]; exact hvi
          cases hvi : v i
          · exact gen false P0 hP0 m0 h0 hvi
          · exact gen true P1 hP1 m1 h1 hvi
        · exact notin true P1 hP1 h1 m1
      · exact notin false P0 hP0 h0 m0
  · -- resolution on a variable off `X`: extend a narrow member by that variable
    obtain ⟨Sel, hSel, E, hE, -, hEw, hSa, hSv⟩ := shrink_member hBl hIw hγ hR hc
    by_cases hASel : A ∈ Sel
    · have hAE : offX X A ⊆ E.fixed := (hSa A hASel).2
      obtain ⟨γ₁, hm1, hle, -, hi⟩ := H.exists_fixing hE (by omega) i
      obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff γ₁ i).mp hi
      refine hinv γ₁ hm1 R hR fun v _ => ?_
      obtain ⟨C, hC, hCv⟩ := hSv v
      by_cases hCA : C = A
      · subst hCA
        have gen : ∀ Pb : Pattern n, Pb ∈ G → Pb.fixed ⊆ insert (i, b') C.fixed →
            ∃ C' ∈ G, InReg X R C' ∧ offX X C' ⊆ γ₁.fixed ∧ CovX X C' v := by
          intro Pb hPb hsub
          refine ⟨Pb, hPb, fun ib hib hX => ?_, fun ib hib => ?_, fun ib hib hX => ?_⟩
          · rcases mem_insert.mp (hsub hib) with e | h
            · rw [e] at hX; exact absurd hX hiX
            · exact hAR ib h hX
          · obtain ⟨h1', h2'⟩ := mem_offX.mp hib
            rcases mem_insert.mp (hsub h1') with e | h
            · rw [e]; exact hb'
            · exact hle (hAE (mem_offX.mpr ⟨h, h2'⟩))
          · rcases mem_insert.mp (hsub hib) with e | h
            · rw [e] at hX; exact absurd hX hiX
            · exact hCv ib h hX
        cases b'
        · exact gen P0 hP0 h0
        · exact gen P1 hP1 h1
      · exact ⟨C, (mem_insert.mp (hSel hC)).resolve_left hCA, (hSa C hC).1,
          (hSa C hC).2.trans hle, hCv⟩
    · exact hinv E hE R hR fun v _ => by
        obtain ⟨C, hC, hCv⟩ := hSv v
        have hCA : C ≠ A := fun e => hASel (e ▸ hC)
        exact ⟨C, (mem_insert.mp (hSel hC)).resolve_left hCA, (hSa C hC).1, (hSa C hC).2, hCv⟩

/-- The end of a substitution step: a face whose settings off `X` lie in a member above the
narrow member `E` of a cover, and whose settings on `X` are settings of the new line `A`, is not
refuted by unit propagation. -/
theorem subst_fin {F : Finset (Pattern n)} {k M : ℕ} {ρ : Pattern n} (H : ConsistencyFamily F k)
    (hclash : ∀ P, H.mem P → Compat ρ P) (hBl : BlkOK X bl r) {G : Finset (Pattern n)}
    {A : Pattern n} (hinv : RegInv H X bl G) (hGX : ∀ B ∈ G, LineReg X bl B)
    (hGw : ∀ B ∈ G, Compat ρ (offP X B) → (offX X B).card ≤ M) (hM : 1 ≤ M)
    {R : Finset (Fin n)} (hR : ValidReg X bl R) (hAR : InReg X R A)
    {Sel : Finset (Pattern n)} (hSel : Sel ⊆ insert A G) {E : Pattern n}
    (hSa : ∀ C ∈ Sel, InReg X R C ∧ offX X C ⊆ E.fixed) (hSv : ∀ v, ∃ C ∈ Sel, CovX X C v)
    {β₂ : Pattern n} {s : Finset (Fin n × Bool)} (hm2 : H.mem β₂)
    (hk : β₂.width + 2 ^ r * M + M + 1 < k) (hE2 : E.fixed ⊆ β₂.fixed)
    (hsV : ∀ ib ∈ s, ib.1 ∉ X → ib ∈ β₂.fixed) (hsX : ∀ ib ∈ s, ib.1 ∈ X → ib ∈ A.fixed)
    (hup : UnitRefutable G s) : False := by
  refine upContraR H hclash hBl hM hGw hGX hm2 hk hup hsV fun γ' hγ' hle _ R' hR' hc' => ?_
  by_cases hRR : R' = R
  · subst hRR
    refine hinv γ' hγ' R' hR' fun v _ => ?_
    by_cases hAv : CovX X A v
    · exact hc' v fun ib hib hibR => hAv ib (hsX ib hib (hR'.1 hibR)) (hR'.1 hibR)
    · obtain ⟨C, hC, hCv⟩ := hSv v
      have hCA : C ≠ A := fun e => hAv (e ▸ hCv)
      exact ⟨C, (mem_insert.mp (hSel hC)).resolve_left hCA, (hSa C hC).1,
        (hSa C hC).2.trans (hE2.trans hle), hCv⟩
  · refine hinv γ' hγ' R' hR' (hc'.mono_t fun ib hib hibR => ?_)
    exfalso
    have hX : ib.1 ∈ X := hR'.1 hibR
    exact hRR (hR'.eq_of_mem hR hibR (hAR ib (hsX ib hib hX) hX))

/-- **The corner argument.** When the rigid obstruction for the witness is the narrow member `E`
itself, the image of a corner of `A` lies under a line of the cover, and the check of that line
contradicts the invariant. -/
theorem subst_corner {F : Finset (Pattern n)} {k M : ℕ} {ρ : Pattern n}
    (H : ConsistencyFamily F k) (hclash : ∀ P, H.mem P → Compat ρ P) (hBl : BlkOK X bl r)
    {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n} (hinv : RegInv H X bl G)
    (hcheck : SRCheck G A σ) (hGX : ∀ B ∈ G, LineReg X bl B) (hAat : Atomic X bl A)
    (hGw : ∀ B ∈ G, Compat ρ (offP X B) → (offX X B).card ≤ M) (hM : 1 ≤ M)
    (hk : 4 * (2 ^ r * M) + r + 2 < k) (hN : RegImg X bl σ)
    {R : Finset (Fin n)} (hR : ValidReg X bl R) (hAR : InReg X R A)
    {Sel : Finset (Pattern n)} (hSel : Sel ⊆ insert A G) {E : Pattern n}
    (hSa : ∀ C ∈ Sel, InReg X R C ∧ offX X C ⊆ E.fixed) (hSv : ∀ v, ∃ C ∈ Sel, CovX X C v)
    (hAE : offX X A ⊆ E.fixed) (hEw : E.width ≤ 2 ^ r * M)
    (hkill : ¬ (fixX X σ).Kills E.fixed) {β : Pattern n} (hβ : H.mem β)
    (hsub : E.fixed ∪ (fixX X σ).pull E.fixed ⊆ β.fixed) : False := by
  classical
  have hMT : M ≤ 2 ^ r * M := Nat.le_mul_of_pos_left M Nat.one_le_two_pow
  have offimg : ∀ (y : Fin n) (p : Fin n × Bool), σ y = .inr p → y ∉ X → p.1 ∉ X :=
    fun y p hp hy hX => hy (hN y p hp hX).1
  set β₁ := subPat β (E.fixed ∪ (fixX X σ).pull E.fixed) hsub with hβ₁
  have hβ₁m : H.mem β₁ := H.down hβ (subPat_le _ _ _)
  have hβ₁w : β₁.width ≤ 2 * (2 ^ r * M) := by
    have h1 := card_union_le E.fixed ((fixX X σ).pull E.fixed)
    have h2 := card_pull_le (fixX X σ) E.fixed
    have h3 : E.fixed.card ≤ 2 ^ r * M := hEw
    show (E.fixed ∪ (fixX X σ).pull E.fixed).card ≤ _
    omega
  have hEβ₁ : E.fixed ⊆ β₁.fixed := subset_union_left
  have hpE : (fixX X σ).pull E.fixed ⊆ β₁.fixed := subset_union_right
  -- the variables off `X` that `σ` puts on the register
  obtain ⟨img, himg⟩ : ∃ img : Fin n → Fin n, ∀ z p, σ z = .inr p → img z = p.1 :=
    ⟨fun z => Sum.elim (fun _ => z) Prod.fst (σ z), fun z p hp => by simp [hp]⟩
  set Y := (R.image img).filter fun y => y ∉ X with hY
  have hYc : Y.card ≤ r :=
    (card_filter_le _ _).trans (card_image_le.trans (hR.card_le hBl))
  obtain ⟨β₂, hm2, hle2, hw2, hY2⟩ := H.extend_to Y hβ₁m (by omega)
  obtain ⟨w0, hw0⟩ : ∃ w0 : Vertex n, ∀ y, w0 y = if y ∈ X then vtx A y else vtx β₂ y :=
    ⟨_, fun _ => rfl⟩
  have hv : ∀ z, σ.apply w0 z = LitSubst.eval w0 (σ z) := fun _ => rfl
  -- the line `P` covering the image corner, and the registers it reads
  obtain ⟨P, hP, hPR, hPE, hPv, hPbl⟩ : ∃ P ∈ insert A G, InReg X R P ∧
      offX X P ⊆ E.fixed ∧ CovX X P (σ.apply w0) ∧
        ∀ z ∈ X, z ∈ P.support → bl z ⊆ A.support := by
    by_cases hAv : CovX X A (σ.apply w0)
    · refine ⟨A, mem_insert_self _ _, hAR, hAE, hAv, fun z hz hzA => ?_⟩
      obtain ⟨c, hc⟩ := (Pattern.mem_support_iff A z).mp hzA
      exact hAat (z, c) hc hz
    · obtain ⟨C, hC, hCv⟩ := hSv (σ.apply w0)
      have hCA : C ≠ A := fun e => hAv (e ▸ hCv)
      refine ⟨C, mem_insert_of_mem ((mem_insert.mp (hSel hC)).resolve_left hCA),
        (hSa C hC).1, (hSa C hC).2, hCv, fun z hz hzC => ?_⟩
      unfold CovX at hAv
      push Not at hAv
      obtain ⟨ib, hib, hibX, -⟩ := hAv
      obtain ⟨c, hc⟩ := (Pattern.mem_support_iff C z).mp hzC
      have hzR := (hSa C hC).1 (z, c) hc hz
      have hxR := hAR ib hib hibX
      rw [hR.2 z hzR, ← hR.2 _ hxR]
      exact hAat ib hib hibX
  -- a pulled setting of a released setting of `P` is the value of `w0`
  have hpull : ∀ jb ∈ P.fixed, jb.1 ∈ X → ∀ p : Fin n × Bool, σ jb.1 = .inr p →
      (p.1, jb.2 ^^ p.2) = (p.1, w0 p.1) := by
    intro jb hjb hjX p hp
    have hpv := hPv jb hjb hjX
    rw [hv, hp] at hpv
    simp only [LitSubst.eval] at hpv
    rw [← hpv]
    cases w0 p.1 <;> cases p.2 <;> rfl
  rcases hcheck P hP with hk' | hup
  · obtain ⟨ib, hib, hkb⟩ := hk'
    by_cases hX : ib.1 ∈ X
    · have h1 := hPv ib hib hX
      rw [hv, hkb] at h1
      simp only [LitSubst.eval] at h1
      cases h : ib.2 <;> simp_all
    · exact hkill ⟨ib, hPE (mem_offX.mpr ⟨hib, hX⟩), by
        rw [fixX_of_not_mem σ hX]; exact hkb⟩
  · refine subst_fin H hclash hBl hinv hGX hGw hM hR hAR hSel hSa hSv hm2 (by omega)
      (hEβ₁.trans hle2) (fun ib hib hX => ?_) (fun ib hib hX => ?_) hup
    · rcases mem_union.mp hib with h | h
      · exact hle2 (hEβ₁ (hAE (mem_offX.mpr ⟨h, hX⟩)))
      · obtain ⟨jb, hjb, hmem⟩ := mem_pull.mp h
        by_cases hjX : jb.1 ∈ X
        · obtain ⟨p, hp, rfl⟩ := mem_litPull.mp hmem
          rw [hpull jb hjb hjX p hp, hw0, if_neg hX]
          refine mem_fixed_vtx (hY2 (mem_filter.mpr ⟨mem_image.mpr ⟨jb.1, hPR jb hjb hjX,
            himg jb.1 p hp⟩, hX⟩))
        · exact hle2 (hpE (mem_pull.mpr ⟨jb, hPE (mem_offX.mpr ⟨hjb, hjX⟩),
            by rwa [fixX_of_not_mem σ hjX]⟩))
    · rcases mem_union.mp hib with h | h
      · exact h
      · obtain ⟨jb, hjb, hmem⟩ := mem_pull.mp h
        obtain ⟨p, hp, rfl⟩ := mem_litPull.mp hmem
        have hjX : jb.1 ∈ X := by
          by_contra hjX
          exact offimg jb.1 p hp hjX hX
        have hpA : p.1 ∈ A.support :=
          hPbl jb.1 hjX ((Pattern.mem_support_iff P jb.1).mpr ⟨jb.2, hjb⟩) (hN jb.1 p hp hX).2
        rw [hpull jb hjb hjX p hp, hw0, if_pos hX]
        exact mem_fixed_vtx hpA

/-- **Substitution steps keep the register invariant**, for an atomic line and a witness that
respects the registers and is rigid (after fixing `X`) for the never-erased clauses `F'`. -/
theorem regInv_subst {F F' : Finset (Pattern n)} {k q M : ℕ} {ρ : Pattern n}
    (H : ConsistencyFamily F k) (hclash : ∀ P, H.mem P → Compat ρ P) (hBl : BlkOK X bl r)
    {G : Finset (Pattern n)} {A : Pattern n} {σ : LitSubst n} (hinv : RegInv H X bl G)
    (hcheck : SRCheck G A σ) (hGX : ∀ B ∈ G, LineReg X bl B) (hAat : Atomic X bl A)
    (hGw : ∀ B ∈ G, Compat ρ (offP X B) → (offX X B).card ≤ M)
    (hIw : ∀ B ∈ insert A G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed → (offX X B).card ≤ M)
    (hM : 1 ≤ M) (hqM : q ≤ M) (hk : 4 * (2 ^ r * M) + r + 2 < k) (hN : RegImg X bl σ)
    (hF'G : ∀ Q ∈ F', Q ∈ G) (hF'X : ∀ Q ∈ F', ∀ ib ∈ Q.fixed, ib.1 ∉ X)
    (hF'w : ∀ Q ∈ F', Q.width ≤ q)
    (hrig : ∀ E : Pattern n, E.width ≤ 2 ^ r * M → H.mem E →
      ∃ Q ∈ insert E F', ¬ (fixX X σ).Kills Q.fixed ∧
        ∃ β, H.mem β ∧ E.fixed ∪ (fixX X σ).pull Q.fixed ⊆ β.fixed) :
    RegInv H X bl (insert A G) := by
  have hMT : M ≤ 2 ^ r * M := Nat.le_mul_of_pos_left M Nat.one_le_two_pow
  intro γ hγ R hR hc
  obtain ⟨Sel, hSel, E, hE, -, hEw, hSa, hSv⟩ := shrink_member hBl hIw hγ hR hc
  by_cases hASel : A ∈ Sel
  swap
  · exact hinv E hE R hR fun v _ => by
      obtain ⟨C, hC, hCv⟩ := hSv v
      have hCA : C ≠ A := fun e => hASel (e ▸ hC)
      exact ⟨C, (mem_insert.mp (hSel hC)).resolve_left hCA, (hSa C hC).1, (hSa C hC).2, hCv⟩
  obtain ⟨hAR, hAE⟩ := hSa A hASel
  obtain ⟨Q, hQ, hkill, β, hβ, hsub⟩ := hrig E hEw hE
  rcases mem_insert.mp hQ with e | hQF
  · rw [e] at hkill hsub
    exact subst_corner H hclash hBl hinv hcheck hGX hAat hGw hM hk hN hR hAR hSel hSa hSv hAE
      hEw hkill hβ hsub
  · -- the obstruction is a clause of `F'`
    have hQfree := hF'X Q hQF
    rcases hcheck Q (mem_insert_of_mem (hF'G Q hQF)) with hk' | hup
    · exact hkill ((kills_fixX σ hQfree).mpr hk')
    · set β₁ := subPat β (E.fixed ∪ (fixX X σ).pull Q.fixed) hsub with hβ₁
      have hβ₁m : H.mem β₁ := H.down hβ (subPat_le _ _ _)
      have hβ₁w : β₁.width ≤ 2 ^ r * M + q := by
        have h1 := card_union_le E.fixed ((fixX X σ).pull Q.fixed)
        have h2 := card_pull_le (fixX X σ) Q.fixed
        have h3 : E.fixed.card ≤ 2 ^ r * M := hEw
        have h4 : Q.fixed.card ≤ q := hF'w Q hQF
        show (E.fixed ∪ (fixX X σ).pull Q.fixed).card ≤ _
        omega
      refine subst_fin H hclash hBl hinv hGX hGw hM hR hAR hSel hSa hSv hβ₁m (by omega)
        subset_union_left (fun ib hib hX => ?_) (fun ib hib hX => ?_) hup
      · rcases mem_union.mp hib with h | h
        · exact subset_union_left (hAE (mem_offX.mpr ⟨h, hX⟩))
        · exact subset_union_right (by rwa [pull_fixX σ hQfree])
      · rcases mem_union.mp hib with h | h
        · exact h
        · exfalso
          obtain ⟨jb, hjb, hmem⟩ := mem_pull.mp h
          obtain ⟨p, hp, rfl⟩ := mem_litPull.mp hmem
          exact hQfree jb hjb (hN jb.1 p hp hX).1

open Classical in
/-- **The register invariant along a derivation.** `H` is a consistency family for `F`,
compatible with `ρ`; `F' ⊆ F` reads no variable of `X` and is never erased; every clause of `F`
and every line is register-local, every line is atomic; the witnesses respect the registers;
and for a witness `σ` of the derivation, `fixX X σ` is rigid for `F'` at every member of width at
most `2^r max w q`. Then the current family has the register invariant, as long as the lines
whose part off `X` is compatible with `ρ` have at most `w` settings off `X`. -/
theorem DelBud.regInv {F : Finset (Pattern n)} {k : ℕ} {F' : Finset (Pattern n)} {q w : ℕ}
    {ρ : Pattern n} (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    (hF'X : ∀ Q ∈ F', ∀ ib ∈ Q.fixed, ib.1 ∉ X) (hFX : ∀ Q ∈ F, LineReg X bl Q)
    (hBl : BlkOK X bl r) (H : ConsistencyFamily F k) (hclash : ∀ P, H.mem P → Compat ρ P)
    (hk : 2 ^ (r + 2) * max w q + r + 2 < k)
    {S : Pattern n → LitSubst n → Prop} (hSX : ∀ A σ, S A σ → RegImg X bl σ)
    (hrig : ∀ (A E : Pattern n) (σ : LitSubst n), S A σ → E.width ≤ 2 ^ r * max w q →
      H.mem E → ∃ Q ∈ insert E F', ¬ (fixX X σ).Kills Q.fixed ∧
        ∃ β, H.mem β ∧ E.fixed ∪ (fixX X σ).pull Q.fixed ⊆ β.fixed)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (hLX : ∀ A ∈ L, LineReg X bl A ∧ Atomic X bl A)
    (hLw : ∀ A ∈ L, Compat ρ (offP X A) → (offX X A).card ≤ w) : RegInv H X bl G := by
  set M := max w q with hMdef
  have hqM : q ≤ M := le_max_right _ _
  have hwM : w ≤ M := le_max_left _ _
  have hk' : 4 * (2 ^ r * M) + r + 2 < k := by
    have e : 2 ^ (r + 2) * M = 4 * (2 ^ r * M) := by rw [pow_add]; ring
    rw [← e]; exact hk
  have hMT : M ≤ 2 ^ r * M := Nat.le_mul_of_pos_left M Nat.one_le_two_pow
  have hqT : 2 ^ r * q ≤ 2 ^ r * M := Nat.mul_le_mul_left _ hqM
  have hM1 : 1 ≤ M := hq.trans hqM
  -- general facts about a current family
  have facts : ∀ {G : Finset (Pattern n)} {L : List (Pattern n)}, G ⊆ F ∪ L.toFinset →
      (∀ A ∈ L, LineReg X bl A ∧ Atomic X bl A) →
      (∀ A ∈ L, Compat ρ (offP X A) → (offX X A).card ≤ w) →
      (∀ B ∈ G, LineReg X bl B) ∧ (∀ B ∈ G, Compat ρ (offP X B) → (offX X B).card ≤ M) := by
    intro G L hsub hX hw
    refine ⟨fun B hB => ?_, fun B hB hc => ?_⟩
    · rcases mem_union.mp (hsub hB) with h | h
      · exact hFX B h
      · exact (hX B (List.mem_toFinset.mp h)).1
    · rcases mem_union.mp (hsub hB) with h | h
      · exact ((card_le_card (filter_subset _ _)).trans (hFw B h)).trans hqM
      · exact (hw B (List.mem_toFinset.mp h) hc).trans hwM
  have actw : ∀ {G : Finset (Pattern n)}, (∀ B ∈ G, Compat ρ (offP X B) →
      (offX X B).card ≤ M) → ∀ B ∈ G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed →
      (offX X B).card ≤ M := fun hGw B hB γ hγ hact =>
    hGw B hB (hclash _ (H.down (R := offP X B) hγ hact))
  induction hL with
  | start => exact regInv_start H hBl hFw (by omega)
  | @sieve G L D A h' hstep ih =>
    have hLX' : ∀ B ∈ L, LineReg X bl B ∧ Atomic X bl B :=
      fun B hB => hLX B (List.mem_cons_of_mem _ hB)
    have hLw' : ∀ B ∈ L, Compat ρ (offP X B) → (offX X B).card ≤ w :=
      fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    obtain ⟨hGX, hGw⟩ := facts h'.subset hLX' hLw'
    have hAw : ∀ γ, H.mem γ → offX X A ⊆ γ.fixed → (offX X A).card ≤ M := fun γ hγ hact =>
      (hLw A List.mem_cons_self (hclash _ (H.down (R := offP X A) hγ hact))).trans hwM
    have hIw : ∀ B ∈ insert A G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed → (offX X B).card ≤ M :=
      fun B hB => by
        rcases mem_insert.mp hB with rfl | h
        · exact hAw
        · exact actw hGw B h
    exact regInv_sieve hBl (ih hD hLX' hLw') hstep hGX hIw (by omega)
  | @subst G L D A σ hσ h' hcheck _ ih =>
    have hLX' : ∀ B ∈ L, LineReg X bl B ∧ Atomic X bl B :=
      fun B hB => hLX B (List.mem_cons_of_mem _ hB)
    have hLw' : ∀ B ∈ L, Compat ρ (offP X B) → (offX X B).card ≤ w :=
      fun B hB => hLw B (List.mem_cons_of_mem _ hB)
    obtain ⟨hGX, hGw⟩ := facts h'.subset hLX' hLw'
    have hAw : ∀ γ, H.mem γ → offX X A ⊆ γ.fixed → (offX X A).card ≤ M := fun γ hγ hact =>
      (hLw A List.mem_cons_self (hclash _ (H.down (R := offP X A) hγ hact))).trans hwM
    have hIw : ∀ B ∈ insert A G, ∀ γ, H.mem γ → offX X B ⊆ γ.fixed → (offX X B).card ≤ M :=
      fun B hB => by
        rcases mem_insert.mp hB with rfl | h
        · exact hAw
        · exact actw hGw B h
    have hbase := h'.base_subset
    have hF'G : ∀ Q ∈ F', Q ∈ G := fun Q hQ => by
      rcases mem_union.mp (hbase (hF' hQ)) with h | h
      · exact h
      · exact absurd hQ (hD Q h)
    exact regInv_subst H hclash hBl (ih hD hLX' hLw') hcheck hGX (hLX A List.mem_cons_self).2
      hGw hIw hM1 hqM hk' (hSX A σ hσ) hF'G hF'X
      (fun Q hQ => hFw Q (hF' hQ)) (fun E hEw hE => hrig A E σ hσ hEw hE)
  | @delDerived G L D P _ _ ih => exact (ih hD hLX hLw).mono (erase_subset _ _)
  | @delInit G L D P _ _ ih =>
    exact (ih (fun Q hQ => hD Q (mem_insert_of_mem hQ)) hLX hLw).mono (erase_subset _ _)

open Classical in
/-- **The lower bound for released variables read as registers.** Families for `F` indexed by
`Fin M`, compatible with restrictions `ρ i` such that a face wider than `w` is compatible with
at most `M / 2^b` of them, and rigid for `F'` as in `DelBud.regInv`. Every derivation of the
empty clause from `F` that never erases a clause of `F'`, whose lines are register-local and
atomic for registers of at most `r` variables, and whose witnesses respect the registers, has
`2^b ≤ |L|`. -/
theorem register_local_core {F F' : Finset (Pattern n)} {k q w b M : ℕ}
    (hq : 1 ≤ q) (hFw : ∀ P ∈ F, P.width ≤ q) (hF' : F' ⊆ F)
    (hF'X : ∀ Q ∈ F', ∀ ib ∈ Q.fixed, ib.1 ∉ X) (hFX : ∀ Q ∈ F, LineReg X bl Q)
    (hBl : BlkOK X bl r)
    {ρ : Fin M → Pattern n} {fam : Fin M → ConsistencyFamily F k} (hM : 0 < M)
    (hclash : ∀ i P, (fam i).mem P → Compat (ρ i) P)
    (hspread : ∀ A : Pattern n, w < A.width →
      2 ^ b * (univ.filter fun i => Compat (ρ i) A).card ≤ M)
    (hk : 2 ^ (r + 2) * max w q + r + 2 < k)
    {S : Pattern n → LitSubst n → Prop} (hSX : ∀ A σ, S A σ → RegImg X bl σ)
    (hrig : ∀ (i : Fin M) (A E : Pattern n) (σ : LitSubst n), S A σ →
      E.width ≤ 2 ^ r * max w q → (fam i).mem E → ∃ Q ∈ insert E F',
        ¬ (fixX X σ).Kills Q.fixed ∧ ∃ β, (fam i).mem β ∧ E.fixed ∪ (fixX X σ).pull Q.fixed ⊆
            β.fixed)
    {ok : Finset (Pattern n) → Finset (Pattern n) → Pattern n → LitSubst n → Prop}
    {G D : Finset (Pattern n)} {L : List (Pattern n)} (hL : DelBud S ok F G L D)
    (hD : ∀ Q ∈ D, Q ∉ F') (hLX : ∀ A ∈ L, LineReg X bl A ∧ Atomic X bl A)
    (href : Pattern.empty n ∈ G) :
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
  have hinv := DelBud.regInv hq hFw hF' hF'X hFX hBl (fam i) (hclash i) hk hSX (hrig i) hL hD
    hLX hLw
  refine hinv (Pattern.empty n) (fam i).empty_mem ∅ validReg_empty fun v _ =>
    ⟨Pattern.empty n, href, fun ib hib => by simp [Pattern.empty] at hib,
      by simp [offX, Pattern.empty], fun ib hib => by simp [Pattern.empty] at hib⟩

end Registers

end Redundancy
