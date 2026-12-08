import Redundancy.Spare.FreshGlue
import Redundancy.Xor.Expansion

/-!
# One spare variable costs at most a square

The product simulation of SR with one spare variable by SR with witnesses that fix that variable.
Serves Theorem 9 and Proposition 17.
-/

/-! ## The product simulation

Let `p` be a variable that no face of `base` reads. A family `G` on the cube is
seen as two families on the two *worlds* `p = 0` and `p = 1`: the world-`b` part of a face `R`
that does not set `p` to `!b` is `R` with its setting on `p` removed. The corners of the cube that
are covered in *both* worlds are covered by the *product family*, whose faces are unions
`A ∪ B` of a world-0 part `A` and a world-1 part `B`. Neither world part reads `p`.

Given an SR derivation `L` from `base` with arbitrary witnesses (they may move `p`, send `p` to a
system literal, or send system variables to `±p`), we build a derivation `L'` from `base` whose
witnesses fix `p`, by maintaining the invariant "`L'` covers every product face of `L`" and "every
line of `L'` contains a world-0 and a world-1 part of a line of `L`".

* `emulate`: under the settings of a world-1 part `B`, the product faces `A ∪ B` act as the
  world-0 faces `A` for unit propagation.
* `core`: the SR check of `C` with witness `σ`, read in the world `b` of the preimage and the
  world `c` of the image, is a unit refutation in the world-`b` family with the witness
  `tauW p b σ` (literals `±p` replaced by the constants they take in world `b`, and `p` fixed).
* `kline`, `sieve_join`: a new product face `C|b ∪ B` passes the SR check (resp. is a sieve step)
  against the product family. When `σ p` is a system literal `±x`, the image world depends on
  `x`, and the face is split on `x` first (two SR lines and one merge).

The constant: a line of `L` adds at most `3` product lines per line of `L` in each world. -/

namespace Redundancy

namespace FreshProduct

open Finset FreshVariables

variable {N : ℕ}

/-! ### Settings, product faces, emulation -/

/-- A set of settings fixing some variable both ways. -/
def Incons (s : Finset (Fin N × Bool)) : Prop := ∃ i, (i, true) ∈ s ∧ (i, false) ∈ s

/-- A consistent set of settings as a face. -/
def ofSet (s : Finset (Fin N × Bool)) (h : ¬ Incons s) : Pattern N where
  fixed := s
  consistent := fun i hi => h ⟨i, hi⟩

@[simp] theorem ofSet_fixed (s : Finset (Fin N × Bool)) (h : ¬ Incons s) : (ofSet s h).fixed = s :=
  rfl

theorem not_incons (P : Pattern N) : ¬ Incons P.fixed := fun ⟨i, h1, h2⟩ => P.consistent i ⟨h1, h2⟩

theorem incons_mono {s t : Finset (Fin N × Bool)} (h : Incons s) (hst : s ⊆ t) : Incons t := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, hst h1, hst h2⟩

/-- **Emulation.** If every face `A` of `H` has a face of `K` inside `A ∪ Z` (or clashes with
`Z`), then a unit refutation from `H` of settings containing `Z` is one from `K`. -/
theorem emulate {H K : Finset (Pattern N)} {Z : Finset (Fin N × Bool)}
    (hE : ∀ A ∈ H, Incons (A.fixed ∪ Z) ∨ ∃ Q ∈ K, Q.fixed ⊆ A.fixed ∪ Z)
    {s : Finset (Fin N × Bool)} (h : UnitRefutable H s) (hZ : Z ⊆ s) : UnitRefutable K s := by
  induction h with
  | @conflict s B hB hsub =>
    rcases hE B hB with ⟨i, h1, h2⟩ | ⟨Q, hQ, hQs⟩
    · exact .clash i (union_subset hsub hZ h1) (union_subset hsub hZ h2)
    · exact .conflict hQ (hQs.trans (union_subset hsub hZ))
  | clash i ht hf => exact .clash i ht hf
  | @unit s B i b hB hsub _ ih =>
    have ih' := ih (hZ.trans (subset_insert _ _))
    have hs : B.fixed ∪ Z ⊆ insert (i, b) s := union_subset hsub (hZ.trans (subset_insert _ _))
    rcases hE B hB with ⟨j, h1, h2⟩ | ⟨Q, hQ, hQs⟩
    · rcases mem_insert.mp (hs h1) with e1 | e1 <;> rcases mem_insert.mp (hs h2) with e2 | e2
      · rw [← e2] at e1; simp at e1
      · simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        rwa [Bool.not_true, insert_eq_of_mem e2] at ih'
      · simp only [Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        rwa [Bool.not_false, insert_eq_of_mem e1] at ih'
      · exact .clash j e1 e2
    · exact .unit i b hQ (hQs.trans hs) ih'

/-! ### The world witness and the core transfer -/

/-- **The world-`b` witness.** Literals `±p` become the constants they take in world `b`; the
variable `p` itself is fixed. -/
def tauW (p : Fin N) (b : Bool) (σ : LitSubst N) : LitSubst N := fun i =>
  if i = p then .inr (p, false) else
  match σ i with
  | .inl c => .inl c
  | .inr (j, f) => if j = p then .inl (b ^^ f) else .inr (j, f)

theorem tauW_self (p : Fin N) (b : Bool) (σ : LitSubst N) : tauW p b σ p = .inr (p, false) := by
  simp [tauW]

/-- The world witness never mentions `p` on settings avoiding `p`. -/
theorem tauW_pull_ne {p : Fin N} {b : Bool} {σ : LitSubst N} {s : Finset (Fin N × Bool)}
    (hs : ∀ ib ∈ s, ib.1 ≠ p) : ∀ jb ∈ (tauW p b σ).pull s, jb.1 ≠ p := by
  intro jb hjb
  obtain ⟨⟨i, a⟩, hia, hmem⟩ := mem_biUnion.mp hjb
  have hip : i ≠ p := hs _ hia
  simp only [tauW, hip, if_false] at hmem
  cases hσ : σ i with
  | inl c => simp [hσ, LitSubst.litPull] at hmem
  | inr q =>
    obtain ⟨j, f⟩ := q
    rw [hσ] at hmem
    by_cases hj : j = p
    · simp [hj, LitSubst.litPull] at hmem
    · simp only [hj, if_false, LitSubst.litPull, mem_singleton] at hmem
      subst hmem
      exact hj

/-- **The core transfer.** Read the SR check of `C` (witness `σ`) on a face `R` in the preimage
world `b` and the image world `c`; `E` holds the settings that decide the image world (`σ p`
evaluated in world `b` gives `c` once `E` holds). Then the world witness kills the world-`c`
part of `R`, or unit propagation in the world-`b` family refutes the world-`b` part of `C`, the
pulled world-`c` part of `R`, and `E`. -/
theorem core {G : Finset (Pattern N)} {C : Pattern N} {σ : LitSubst N} (hsr : SRCheck G C σ)
    {p : Fin N} {b c : Bool} (hC : (p, !b) ∉ C.fixed) {E : Finset (Fin N × Bool)}
    (hEp : ∀ ib ∈ E, ib.1 ≠ p) (hσk : σ p ≠ .inl (!c))
    (hσl : LitSubst.litPull (σ p) c ⊆ insert (p, b) E)
    {R : Pattern N} (hR : R ∈ insert C G) (hRc : (p, !c) ∉ R.fixed) :
    (tauW p b σ).Kills (R.fixed \ {(p, c)}) ∨
      UnitRefutable (PatternFamily.restrictBy G (Pattern.lit p b))
        ((C.fixed \ {(p, b)}) ∪ (tauW p b σ).pull (R.fixed \ {(p, c)}) ∪ E) := by
  by_cases hk : (tauW p b σ).Kills (R.fixed \ {(p, c)})
  · exact Or.inl hk
  right
  have hRp : ∀ a, (p, a) ∈ R.fixed → a = c := by
    intro a ha
    by_contra hne
    apply hRc
    have : a = !c := by cases a <;> cases c <;> simp_all
    rw [← this]; exact ha
  rcases hsr R hR with ⟨⟨i, a⟩, hia, hσi⟩ | hur
  · exfalso
    apply hk
    have hip : i ≠ p := by
      rintro rfl
      have := hRp a hia
      subst this
      exact hσk hσi
    refine ⟨(i, a), mem_sdiff.mpr ⟨hia, by simp [hip]⟩, ?_⟩
    simp only at hσi ⊢
    simp [tauW, hip, hσi]
  · set τ := tauW p b σ
    set S := insert (p, b) ((C.fixed \ {(p, b)}) ∪ τ.pull (R.fixed \ {(p, c)}) ∪ E) with hS
    have hsub : C.fixed ∪ σ.pull R.fixed ⊆ S := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · by_cases hxe : x = (p, b)
        · rw [hxe]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _
            (mem_sdiff.mpr ⟨hx, by simpa using hxe⟩)))
      · obtain ⟨⟨i, a⟩, hia, hmem⟩ := mem_biUnion.mp hx
        by_cases hip : i = p
        · subst hip
          have := hRp a hia
          subst this
          rcases mem_insert.mp (hσl hmem) with h | h
          · rw [h]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_right _ h)
        · have hia' : (i, a) ∈ R.fixed \ {(p, c)} := mem_sdiff.mpr ⟨hia, by simp [hip]⟩
          cases hσ : σ i with
          | inl d => simp [hσ, LitSubst.litPull] at hmem
          | inr q =>
            obtain ⟨j, f⟩ := q
            rw [hσ] at hmem
            simp only [LitSubst.litPull, mem_singleton] at hmem
            subst hmem
            by_cases hj : j = p
            · subst hj
              have hτ : τ i = .inl (b ^^ f) := by simp [τ, tauW, hip, hσ]
              have hba : (b ^^ f) = a := by
                by_contra hne
                exact hk ⟨(i, a), hia', by rw [hτ]; cases a <;> cases b <;> cases f <;> simp_all⟩
              have : (a ^^ f) = b := by rw [← hba]; cases b <;> cases f <;> rfl
              rw [this]; exact mem_insert_self _ _
            · have hτ : τ i = .inr (j, f) := by simp [τ, tauW, hip, hσ, hj]
              exact mem_insert_of_mem (mem_union_left _ (mem_union_right _
                (LitSubst.mem_pull hia' hτ)))
    have hsS : ∀ ib ∈ S, (ib.1, !ib.2) ∉ (Pattern.lit p b).fixed := by
      intro ib hib
      simp only [Pattern.lit_fixed, mem_singleton]
      rcases mem_insert.mp hib with rfl | hib
      · simp
      rcases mem_union.mp hib with hib | hib
      · rcases mem_union.mp hib with hib | hib
        · intro he
          apply hC
          have := (mem_sdiff.mp hib).1
          obtain ⟨i, a⟩ := ib
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, h2⟩ := he
          have : a = !b := by cases a <;> cases b <;> simp_all
          rwa [← this]
        · intro he
          have hne := tauW_pull_ne (p := p) (b := b) (σ := σ) (s := R.fixed \ {(p, c)})
            (fun x hx => by
              obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
              intro hxp
              obtain ⟨xi, xa⟩ := x
              simp only at hxp
              subst hxp
              have := hRp xa hx1
              subst this
              exact hx2 (mem_singleton_self _)) ib hib
          exact hne (by rw [show ib.1 = p from congrArg Prod.fst he])
      · intro he
        exact hEp ib hib (congrArg Prod.fst he)
    refine ((hur.mono_set hsub).restrictBy (Pattern.lit p b) hsS).mono_set ?_
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp hx1 with h | h
    · exact absurd (by rw [h]; simp) hx2
    · exact h

/-! ### One product line -/

/-- Witnesses fixing `p`. -/
def FixP (p : Fin N) (τ : LitSubst N) : Prop := τ p = .inr (p, false)

/-- **The product form.** `Q` contains a world-`c` part of a face of `G`, for both worlds `c`. -/
def Form (p : Fin N) (G : Finset (Pattern N)) (Q : Pattern N) : Prop :=
  ∀ c : Bool, ∃ R ∈ G, (p, !c) ∉ R.fixed ∧ R.fixed \ {(p, c)} ⊆ Q.fixed

theorem Form.mono {p : Fin N} {G G' : Finset (Pattern N)} {Q Q' : Pattern N} (h : Form p G Q)
    (hG : G ⊆ G') (hQ : Q.fixed ⊆ Q'.fixed) : Form p G' Q' := by
  intro c
  obtain ⟨R, hR, h1, h2⟩ := h c
  exact ⟨R, hG hR, h1, h2.trans hQ⟩

/-- The emulation hypothesis for a product face `Nf` against the world-`b` family. -/
def Emu (p : Fin N) (b : Bool) (G K : Finset (Pattern N)) (Nf : Pattern N) : Prop :=
  ∀ A ∈ PatternFamily.restrictBy G (Pattern.lit p b),
    Incons (A.fixed ∪ Nf.fixed) ∨ ∃ Q ∈ K, Q.fixed ⊆ A.fixed ∪ Nf.fixed

theorem Emu.mono {p : Fin N} {b : Bool} {G K K' : Finset (Pattern N)} {Nf Nf' : Pattern N}
    (h : Emu p b G K Nf) (hK : K ⊆ K') (hN : Nf.fixed ⊆ Nf'.fixed) : Emu p b G K' Nf' := by
  intro A hA
  rcases h A hA with h | ⟨Q, hQ, hQs⟩
  · exact Or.inl (incons_mono h (union_subset_union subset_rfl hN))
  · exact Or.inr ⟨Q, hK hQ, hQs.trans (union_subset_union subset_rfl hN)⟩

/-- **A product line passes the SR check** with the world witness. -/
theorem kline {G K : Finset (Pattern N)} {C : Pattern N} {σ : LitSubst N} (hsr : SRCheck G C σ)
    {p : Fin N} {b c : Bool} (hC : (p, !b) ∉ C.fixed) {E : Finset (Fin N × Bool)}
    (hEp : ∀ ib ∈ E, ib.1 ≠ p) (hσk : σ p ≠ .inl (!c))
    (hσl : LitSubst.litPull (σ p) c ⊆ insert (p, b) E) {Nf : Pattern N}
    (hN : (C.fixed \ {(p, b)}) ∪ E ⊆ Nf.fixed)
    (hform : ∀ Q ∈ insert Nf K, Form p (insert C G) Q) (hemu : Emu p b G K Nf) :
    SRCheck K Nf (tauW p b σ) := by
  intro Q hQ
  obtain ⟨R, hR, hRc, hRQ⟩ := hform Q hQ c
  rcases core hsr hC hEp hσk hσl hR hRc with hk | hu
  · exact Or.inl (FreshNames.kills_mono hk hRQ)
  · right
    refine emulate hemu (hu.mono_set ?_) subset_union_left
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ (hN (mem_union_left _ hx))
      · exact mem_union_right _ (FreshNames.pull_mono _ hRQ hx)
    · exact mem_union_left _ (hN (mem_union_right _ hx))

theorem compat_lit {p : Fin N} {b : Bool} {C : Pattern N} (hC : (p, !b) ∉ C.fixed) :
    C.Compat (Pattern.lit p b) := by
  rintro ⟨i, a⟩ hib hn
  simp only [Pattern.lit_fixed, mem_singleton, Prod.mk.injEq] at hn
  obtain ⟨rfl, h⟩ := hn
  apply hC
  have : a = !b := by cases a <;> cases b <;> simp_all
  rwa [← this]

/-- **A product line of a sieve step is a sieve step.** -/
theorem sieve_join {G K : Finset (Pattern N)} {C : Pattern N} (hs : FamilySieveStep G C)
    {p : Fin N} {b : Bool} (hC : (p, !b) ∉ C.fixed) {Nf : Pattern N}
    (hN : C.fixed \ {(p, b)} ⊆ Nf.fixed) (hemu : Emu p b G K Nf) : FamilySieveStep K Nf := by
  have hr := hs.restrictBy (compat_lit hC)
  have hCN : (C.restrictBy (Pattern.lit p b)).fixed ⊆ Nf.fixed := by simpa using hN
  have hCv : ∀ v, Nf.Covers v → (C.restrictBy (Pattern.lit p b)).Covers v :=
    fun v hv ib hib => hv ib (hCN hib)
  have key : ∀ A ∈ PatternFamily.restrictBy G (Pattern.lit p b), ∀ v, Nf.Covers v →
      A.Covers v → ∃ Q ∈ K, ∀ w, Nf.Covers w → A.Covers w → Q.Covers w := by
    intro A hA v hNv hAv
    rcases hemu A hA with ⟨i, h1, h2⟩ | ⟨Q, hQ, hQs⟩
    · exfalso
      have e1 : v i = true := by
        rcases mem_union.mp h1 with h | h
        · exact hAv _ h
        · exact hNv _ h
      have e2 : v i = false := by
        rcases mem_union.mp h2 with h | h
        · exact hAv _ h
        · exact hNv _ h
      rw [e1] at e2; cases e2
    · refine ⟨Q, hQ, fun w hNw hAw ib hib => ?_⟩
      rcases mem_union.mp (hQs hib) with h | h
      · exact hAw _ h
      · exact hNw _ h
  rcases hr with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · have hPv : ∀ v, Nf.Covers v → P.Covers v := fun v hv =>
      Pattern.covers_of_le hle v (hCv v hv)
    obtain ⟨Q, hQ, hQv⟩ :=
        key P hP _ (XorExpansion.covers_vtx Nf) (hPv _ (XorExpansion.covers_vtx Nf))
    exact Or.inl ⟨Q, hQ, XorExpansion.le_of_covers fun v hv => hQv v hv (hPv v hv)⟩
  · have half : ∀ (a : Bool) (Pa : Pattern N), Pa ∈ PatternFamily.restrictBy G (Pattern.lit p b) →
        (∀ v, (C.restrictBy (Pattern.lit p b)).Covers v ∧ v i = a → Pa.Covers v) →
        (∀ v, Nf.Covers v → v i ≠ a) ∨ ∃ Q ∈ K, ∀ v, Nf.Covers v ∧ v i = a → Q.Covers v := by
      intro a Pa hPa hh
      by_cases hex : ∃ v, Nf.Covers v ∧ v i = a
      · obtain ⟨v0, hv0, hv0i⟩ := hex
        obtain ⟨Q, hQ, hQv⟩ := key Pa hPa v0 hv0 (hh v0 ⟨hCv v0 hv0, hv0i⟩)
        exact Or.inr ⟨Q, hQ, fun v ⟨hv, hvi⟩ => hQv v hv (hh v ⟨hCv v hv, hvi⟩)⟩
      · exact Or.inl fun v hv hvi => hex ⟨v, hv, hvi⟩
    rcases half false P0 hP0 h0 with hv0 | ⟨Q0, hQ0, hQ0v⟩ <;>
      rcases half true P1 hP1 h1 with hv1 | ⟨Q1, hQ1, hQ1v⟩
    · exfalso
      have := XorExpansion.covers_vtx Nf
      cases hx : XorExpansion.vtx Nf i
      · exact hv0 _ this hx
      · exact hv1 _ this hx
    · refine Or.inl ⟨Q1, hQ1, XorExpansion.le_of_covers fun v hv => hQ1v v ⟨hv, ?_⟩⟩
      cases hx : v i
      · exact absurd hx (hv0 v hv)
      · rfl
    · refine Or.inl ⟨Q0, hQ0, XorExpansion.le_of_covers fun v hv => hQ0v v ⟨hv, ?_⟩⟩
      cases hx : v i
      · rfl
      · exact absurd hx (hv1 v hv)
    · exact Or.inr ⟨i, Q0, hQ0, Q1, hQ1, hQ0v, hQ1v⟩

/-! ### One partner: at most three product lines -/

/-- **The product lines for one partner.** For a new line `C` (a sieve step or an SR line) and a
product face `Nf ⊇ C|b` satisfying the emulation hypothesis, at most three lines with witnesses
fixing `p` put `Nf` into the derivation. When `σ p = ±x` with `x` free in `Nf`, the two halves
of `Nf` on `x` are SR lines and `Nf` is their merge. -/
theorem partner {S : LitSubst N → Prop} {base G : Finset (Pattern N)} {C : Pattern N}
    {p : Fin N} {b : Bool}
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hC : (p, !b) ∉ C.fixed) {Nf : Pattern N} (hN : C.fixed \ {(p, b)} ⊆ Nf.fixed)
    (hNform : Form p (insert C G) Nf) {L' : List (Pattern N)}
    (hL' : RedundancyCheckedBy S base L')
    (hform : ∀ Q ∈ base ∪ L'.toFinset, Form p (insert C G) Q)
    (hemu : Emu p b G (base ∪ L'.toFinset) Nf) :
    ∃ ext : List (Pattern N), RedundancyCheckedBy S base (ext ++ L') ∧ ext.length ≤ 3 ∧
      Nf ∈ ext ∧ ∀ Q ∈ ext, Nf.fixed ⊆ Q.fixed := by
  rcases hstep with hs | ⟨σ, hsr, hS⟩
  · exact ⟨[Nf], .sieve hL' (sieve_join hs hC hN hemu), by simp, by simp, by simp⟩
  have single : ∀ (Nf' : Pattern N) (L'' : List (Pattern N)) (c : Bool)
      (E : Finset (Fin N × Bool)), RedundancyCheckedBy S base L'' →
      L'.toFinset ⊆ L''.toFinset → (∀ Q ∈ base ∪ L''.toFinset, Form p (insert C G) Q) →
      Nf.fixed ⊆ Nf'.fixed → (∀ ib ∈ E, ib.1 ≠ p) → σ p ≠ .inl (!c) →
      LitSubst.litPull (σ p) c ⊆ insert (p, b) E → E ⊆ Nf'.fixed →
      RedundancyCheckedBy S base (Nf' :: L'') := by
    intro Nf' L'' c E hL'' hsub hform'' hNN hEp hσk hσl hE
    refine .subst _ (hS b) hL'' (kline hsr hC hEp hσk hσl
      (union_subset (hN.trans hNN) hE) ?_ (hemu.mono (union_subset_union subset_rfl hsub) hNN))
    intro Q hQ
    rcases mem_insert.mp hQ with rfl | hQ
    · exact hNform.mono subset_rfl hNN
    · exact hform'' Q hQ
  cases hσp : σ p with
  | inl c0 =>
    refine ⟨[Nf], single Nf L' c0 ∅ hL' subset_rfl hform subset_rfl (by simp) (by simp [hσp])
      (by simp [hσp, LitSubst.litPull]) (empty_subset _), by simp, by simp, by simp⟩
  | inr q =>
    obtain ⟨x, f⟩ := q
    by_cases hx : x = p
    · subst hx
      refine ⟨[Nf],
          single Nf L' (b ^^ f) ∅ hL' subset_rfl hform subset_rfl (by simp) (by simp [hσp])
        ?_ (empty_subset _), by simp, by simp, by simp⟩
      simp [hσp, LitSubst.litPull]
    have hEp : ∀ e : Bool, ∀ ib ∈ ({(x, e)} : Finset (Fin N × Bool)), ib.1 ≠ p := by
      intro e ib hib; rw [mem_singleton] at hib; subst hib; exact hx
    have hσl : ∀ e : Bool, LitSubst.litPull (Sum.inr (x, f)) (e ^^ f) ⊆
        insert (p, b) ({(x, e)} : Finset (Fin N × Bool)) := by
      intro e; simp [LitSubst.litPull]
    by_cases hfree : Nf.Free x
    · set N0 := Nf.assign x false hfree
      set N1 := Nf.assign x true hfree
      have hN0 : Nf.fixed ⊆ N0.fixed := subset_insert _ _
      have hN1 : Nf.fixed ⊆ N1.fixed := subset_insert _ _
      have h0 : RedundancyCheckedBy S base (N0 :: L') :=
        single N0 L' (false ^^ f) {(x, false)} hL' subset_rfl hform hN0 (hEp false) (by simp [hσp])
          (by rw [hσp]; exact hσl false) (by simp [N0, Pattern.assign])
      have hform0 : ∀ Q ∈ base ∪ (N0 :: L').toFinset, Form p (insert C G) Q := by
        intro Q hQ
        rw [union_toFinset_cons] at hQ
        rcases mem_insert.mp hQ with rfl | hQ
        · exact hNform.mono subset_rfl hN0
        · exact hform Q hQ
      have h1 : RedundancyCheckedBy S base (N1 :: N0 :: L') :=
        single N1 (N0 :: L') (true ^^ f) {(x, true)} h0 (by simp [subset_insert]) hform0 hN1
          (hEp true) (by simp [hσp]) (by rw [hσp]; exact hσl true) (by simp [N1, Pattern.assign])
      refine ⟨[Nf, N1, N0], .sieve h1 (Or.inr ⟨x, N0, ?_, N1, ?_, ?_, ?_⟩), by simp, by simp, ?_⟩
      · simp
      · simp
      · rintro v ⟨hv, hvx⟩ ib hib
        rcases mem_insert.mp hib with rfl | hib
        · exact hvx
        · exact hv _ hib
      · rintro v ⟨hv, hvx⟩ ib hib
        rcases mem_insert.mp hib with rfl | hib
        · exact hvx
        · exact hv _ hib
      · intro Q hQ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl
        · exact subset_rfl
        · exact hN1
        · exact hN0
    · have he : ∃ e, (x, e) ∈ Nf.fixed := by
        by_contra hne
        exact hfree ⟨fun h => hne ⟨true, h⟩, fun h => hne ⟨false, h⟩⟩
      obtain ⟨e, he⟩ := he
      exact ⟨[Nf], single Nf L' (e ^^ f) {(x, e)} hL' subset_rfl hform subset_rfl (hEp e)
        (by simp [hσp]) (by rw [hσp]; exact hσl e) (by simpa using he), by simp, by simp, by simp⟩

/-! ### One world: a batch of partners -/

/-- **One world of a step.** The product faces `C|b ∪ R|!b` for a list of partners `R`, each
covered after at most three lines per partner. -/
theorem batch {S : LitSubst N → Prop} {base G : Finset (Pattern N)} {C : Pattern N}
    {p : Fin N} {b : Bool}
    (hstep : FamilySieveStep G C ∨ ∃ σ, SRCheck G C σ ∧ ∀ b', S (tauW p b' σ))
    (hC : (p, !b) ∉ C.fixed) :
    ∀ (Rs L' : List (Pattern N)), (∀ R ∈ Rs, R ∈ insert C G ∧ (p, b) ∉ R.fixed) →
      RedundancyCheckedBy S base L' →
      (∀ Q ∈ base ∪ L'.toFinset, Form p (insert C G) Q) →
      (∀ R ∈ Rs, ∀ R' ∈ G, (p, !b) ∉ R'.fixed →
        Incons (R'.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∨
        ∃ Q ∈ base ∪ L'.toFinset, Q.fixed ⊆ R'.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) →
      ∃ ext : List (Pattern N), RedundancyCheckedBy S base (ext ++ L') ∧
        ext.length ≤ 3 * Rs.length ∧
        (∀ Q ∈ base ∪ (ext ++ L').toFinset, Form p (insert C G) Q) ∧
        ∀ R ∈ Rs, Incons (C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∨
          ∃ Q ∈ base ∪ (ext ++ L').toFinset, Q.fixed ⊆ C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)} :=
              by
  intro Rs
  induction Rs with
  | nil => intro L' _ hL' hform _; exact ⟨[], by simpa using hL', by simp, by simpa using hform,
      by simp⟩
  | cons R Rs ih =>
    intro L' hRs hL' hform hpair
    obtain ⟨hRG, hRb⟩ := hRs R (List.mem_cons_self ..)
    -- the first partner
    have first : ∃ ext : List (Pattern N), RedundancyCheckedBy S base (ext ++ L') ∧
        ext.length ≤ 3 ∧ (∀ Q ∈ base ∪ (ext ++ L').toFinset, Form p (insert C G) Q) ∧
        (Incons (C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) ∨
          ∃ Q ∈ base ∪ (ext ++ L').toFinset,
            Q.fixed ⊆ C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)}) := by
      by_cases hinc : Incons (C.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)})
      · exact ⟨[], by simpa using hL', by simp, by simpa using hform, Or.inl hinc⟩
      set Nf := ofSet _ hinc
      have hNform : Form p (insert C G) Nf := by
        intro c
        cases hcb : (c == b)
        · have hc : c = !b := by cases c <;> cases b <;> simp_all
          subst hc
          exact ⟨R, hRG, by simpa using hRb, subset_union_right⟩
        · have hc : c = b := by simpa using hcb
          subst hc
          exact ⟨C, mem_insert_self _ _, hC, subset_union_left⟩
      have hemu : Emu p b G (base ∪ L'.toFinset) Nf := by
        intro A hA
        obtain ⟨R', hR', hc, rfl⟩ := PatternFamily.mem_restrictBy.mp hA
        have hR'b : (p, !b) ∉ R'.fixed := fun h => hc _ h (by simp)
        have e : (R'.restrictBy (Pattern.lit p b)).fixed = R'.fixed \ {(p, b)} := by simp
        rw [e]
        have hsub : R'.fixed \ {(p, b)} ∪ R.fixed \ {(p, !b)} ⊆
            R'.fixed \ {(p, b)} ∪ Nf.fixed :=
          union_subset_union subset_rfl (by simp [Nf])
        rcases hpair R (List.mem_cons_self ..) R' hR' hR'b with h | ⟨Q, hQ, hQs⟩
        · exact Or.inl (incons_mono h hsub)
        · exact Or.inr ⟨Q, hQ, hQs.trans hsub⟩
      obtain ⟨ext, hext, hlen, hmem, hsup⟩ := partner hstep hC (by simp [Nf]) hNform hL' hform hemu
      refine ⟨ext, hext, hlen, ?_, Or.inr ⟨Nf, ?_, by simp [Nf]⟩⟩
      · intro Q hQ
        rcases mem_union.mp hQ with hQ | hQ
        · exact hform Q (mem_union_left _ hQ)
        · rw [List.mem_toFinset, List.mem_append] at hQ
          rcases hQ with hQ | hQ
          · exact hNform.mono subset_rfl (hsup Q hQ)
          · exact hform Q (mem_union_right _ (List.mem_toFinset.mpr hQ))
      · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ hmem))
    obtain ⟨e1, he1, hl1, hf1, hc1⟩ := first
    have hK : base ∪ L'.toFinset ⊆ base ∪ (e1 ++ L').toFinset :=
      union_subset_union subset_rfl (by intro x; simp; tauto)
    obtain ⟨e2, he2, hl2, hf2, hc2⟩ := ih (e1 ++ L') (fun R hR => hRs R (List.mem_cons_of_mem _ hR))
      he1 hf1 (fun R hR R' hR' hb => by
        rcases hpair R (List.mem_cons_of_mem _ hR) R' hR' hb with h | ⟨Q, hQ, hQs⟩
        · exact Or.inl h
        · exact Or.inr ⟨Q, hK hQ, hQs⟩)
    have hK2 : base ∪ (e1 ++ L').toFinset ⊆ base ∪ (e2 ++ (e1 ++ L')).toFinset :=
      union_subset_union subset_rfl (by intro x; simp; tauto)
    refine ⟨e2 ++ e1, by simpa using he2, by simp; omega, by simpa using hf2, ?_⟩
    intro R0 hR0
    rw [List.append_assoc]
    rcases List.mem_cons.mp hR0 with rfl | hR0
    · rcases hc1 with h | ⟨Q, hQ, hQs⟩
      · exact Or.inl h
      · exact Or.inr ⟨Q, hK2 hQ, hQs⟩
    · exact hc2 R0 hR0

/-! ### The step and the simulation -/

/-- **The coverage invariant.** Every product face of `G` (a world-0 part of one face and a
world-1 part of another) has a face of `K` inside it, or is inconsistent. -/
def Cov (p : Fin N) (G K : Finset (Pattern N)) : Prop :=
  ∀ R0 ∈ G, ∀ R1 ∈ G, (p, true) ∉ R0.fixed → (p, false) ∉ R1.fixed →
    Incons (R0.fixed \ {(p, false)} ∪ R1.fixed \ {(p, true)}) ∨
    ∃ Q ∈ K, Q.fixed ⊆ R0.fixed \ {(p, false)} ∪ R1.fixed \ {(p, true)}

theorem kmono (base : Finset (Pattern N)) (X Y : List (Pattern N)) :
    base ∪ X.toFinset ⊆ base ∪ (Y ++ X).toFinset :=
  union_subset_union subset_rfl (by intro x; simp; tauto)

theorem cov_or_mono {s : Finset (Fin N × Bool)} {K K' : Finset (Pattern N)} (hK : K ⊆ K')
    (h : Incons s ∨ ∃ Q ∈ K, Q.fixed ⊆ s) : Incons s ∨ ∃ Q ∈ K', Q.fixed ⊆ s := by
  rcases h with h | ⟨Q, hQ, hQs⟩
  · exact Or.inl h
  · exact Or.inr ⟨Q, hK hQ, hQs⟩

theorem cov_or_comm {s t : Finset (Fin N × Bool)} {K : Finset (Pattern N)}
    (h : Incons (s ∪ t) ∨ ∃ Q ∈ K, Q.fixed ⊆ s ∪ t) : Incons (t ∪ s) ∨ ∃ Q ∈ K, Q.fixed ⊆ t ∪ s :=
        by
  rwa [union_comm]

/-! ### The lower bound with one fresh variable -/

end FreshProduct

end Redundancy
