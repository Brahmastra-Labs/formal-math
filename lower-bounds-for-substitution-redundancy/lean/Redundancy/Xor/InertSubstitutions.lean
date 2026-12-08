import Redundancy.Xor.Residual
import Redundancy.Xor.FlipWitnesses

/-!
# Inert substitutions on locally sparse systems

Constraint by constraint, constants force folds, and the moved core of an inert substitution has no
unique neighbour. Used for Theorem 1 and Proposition 10.
-/

/-! ## The structure of inert substitutions

Let `σ` be inert on a parity system in which two constraints share
at most one variable (`LocallySparse T 2`).

* **Violations pull back** (`Inert.pull_violated`): if `σ(v)` violates `u`, then `v` violates a
  constraint `u'` whose variables are among the variables that `σ` reads on `u`.
* **Constraint by constraint** (`Inert.satBy_or_onto`): every constraint is either satisfied by
  `σ(v)` at every corner `v` (`SatBy`), or `σ` reads exactly the three variables of some `u'` on
  it, and every violation of `u` at `σ(v)` is a violation of `u'` at `v`.
* **Constants** (`Inert.satBy_of_const`): a constraint that reads a variable sent to a constant is
  satisfied identically. With two constants and one literal, or with one constant and two
  literals on different variables, this is impossible (`exists_violated_of_unique_src`). So a
  constant at `x` forces, on every constraint through `x` that is not wholly constant, a
  **fold**: its two other variables go to literals of one variable (`FoldsAt`).
* **The moved core** `coreMoved σ`: variables sent to a constant or to a literal of *another*
  variable. **No constraint meets it in exactly one variable**
  (`Inert.card_inter_coreMoved_ne_one`):
  a constant there would need a fold, and a renamed variable there would make `u` and its image
  share two variables.

**What this does not do.** It does not exclude inert substitutions with a large moved core
(nontrivial signed endomorphisms, or folds); that is the probabilistic asymmetry statement. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions -/

/-- **`σ` satisfies `u` identically**: at every corner `v`, the image `σ(v)` satisfies `u`. -/
def SatBy (T : ParityBoard n ι) (σ : LitSubst n) (u : ι) : Prop :=
  ∀ v : Vertex n, u ∉ T.violated (σ.apply v)

/-- **The moved core**: the variables sent to a constant or to a literal of another variable. -/
def coreMoved (σ : LitSubst n) : Finset (Fin n) :=
  univ.filter fun i => ∀ f, σ i ≠ .inr (i, f)

theorem mem_coreMoved {σ : LitSubst n} {i : Fin n} : i ∈ coreMoved σ ↔ ∀ f, σ i ≠ .inr (i, f) := by
  simp [coreMoved]

theorem not_mem_coreMoved {σ : LitSubst n} {i : Fin n} :
    i ∉ coreMoved σ ↔ ∃ f, σ i = .inr (i, f) := by
  rw [mem_coreMoved]
  push Not
  rfl

theorem coreMoved_subset_moved (σ : LitSubst n) : coreMoved σ ⊆ moved σ := by
  intro i hi
  simp only [moved, mem_filter, mem_univ, true_and]
  exact (mem_coreMoved.mp hi) false

/-! ### Corners -/

theorem eval_update_of_not_mem {e : Bool ⊕ (Fin n × Bool)} {p : Fin n} (h : p ∉ srcVar e)
    (v : Vertex n) (b : Bool) : LitSubst.eval (Function.update v p b) e = LitSubst.eval v e := by
  cases e with
  | inl c => rfl
  | inr q =>
    simp only [srcVar, mem_singleton] at h
    simp only [LitSubst.eval]
    rw [Function.update_of_ne (Ne.symm h)]

omit [Fintype ι] [DecidableEq ι] in
theorem vars_cases {T : ParityBoard n ι} {u : ι} {x : Fin n} (hx : x ∈ vars T u) :
    x = T.i u ∨ x = T.j u ∨ x = T.k u := by
  simpa [vars] using hx

omit [Fintype ι] [DecidableEq ι] in
theorem i_mem_vars (T : ParityBoard n ι) (u : ι) : T.i u ∈ vars T u := by simp [vars]
omit [Fintype ι] [DecidableEq ι] in
theorem j_mem_vars (T : ParityBoard n ι) (u : ι) : T.j u ∈ vars T u := by simp [vars]
omit [Fintype ι] [DecidableEq ι] in
theorem k_mem_vars (T : ParityBoard n ι) (u : ι) : T.k u ∈ vars T u := by simp [vars]

omit [DecidableEq ι] in
/-- **A variable read only once on `u` frees the parity.** If `σ` sends `x ∈ u` to a literal of
`p`, and no other variable of `u` is sent to a literal of `p`, some image corner violates `u`. -/
theorem exists_violated_of_unique_src {T : ParityBoard n ι} {σ : LitSubst n} {u : ι}
    {x : Fin n} (hx : x ∈ vars T u) {p : Fin n} {f : Bool} (hσx : σ x = .inr (p, f))
    (huniq : ∀ y ∈ vars T u, y ≠ x → p ∉ srcVar (σ y)) :
    ∃ v, u ∈ T.violated (σ.apply v) := by
  set v0 : Vertex n := fun _ => false
  have key : ∀ b, σ.apply (Function.update v0 p b) x = (b ^^ f) := by
    intro b
    simp [LitSubst.apply, hσx, LitSubst.eval]
  have other : ∀ y ∈ vars T u, y ≠ x → ∀ b,
      σ.apply (Function.update v0 p b) y = σ.apply v0 y := fun y hy hyx b =>
    eval_update_of_not_mem (huniq y hy hyx) v0 b
  have hij := T.hij u
  have hik := T.hik u
  have hjk := T.hjk u
  rcases vars_cases hx with rfl | rfl | rfl
  · refine ⟨Function.update v0 p (((T.charge u ^^ f) ^^ σ.apply v0 (T.j u)) ^^
      σ.apply v0 (T.k u)), ?_⟩
    rw [mem_violated, key, other _ (j_mem_vars T u) (Ne.symm hij),
      other _ (k_mem_vars T u) (Ne.symm hik)]
    generalize σ.apply v0 (T.j u) = a
    generalize σ.apply v0 (T.k u) = c
    cases T.charge u <;> cases f <;> cases a <;> cases c <;> rfl
  · refine ⟨Function.update v0 p (((T.charge u ^^ f) ^^ σ.apply v0 (T.i u)) ^^
      σ.apply v0 (T.k u)), ?_⟩
    rw [mem_violated, key, other _ (i_mem_vars T u) hij,
      other _ (k_mem_vars T u) (Ne.symm hjk)]
    generalize σ.apply v0 (T.i u) = a
    generalize σ.apply v0 (T.k u) = c
    cases T.charge u <;> cases f <;> cases a <;> cases c <;> rfl
  · refine ⟨Function.update v0 p (((T.charge u ^^ f) ^^ σ.apply v0 (T.i u)) ^^
      σ.apply v0 (T.j u)), ?_⟩
    rw [mem_violated, key, other _ (i_mem_vars T u) hik,
      other _ (j_mem_vars T u) hjk]
    generalize σ.apply v0 (T.i u) = a
    generalize σ.apply v0 (T.j u) = c
    cases T.charge u <;> cases f <;> cases a <;> cases c <;> rfl

omit [DecidableEq ι] in
/-- **A constraint with no constant is violated at some image corner** (a constant corner). -/
theorem exists_violated_of_noConst {T : ParityBoard n ι} {σ : LitSubst n} {u : ι}
    (h : ∀ x ∈ vars T u, ∃ p, σ x = .inr p) : ∃ v, u ∈ T.violated (σ.apply v) := by
  obtain ⟨⟨p₁, f₁⟩, h₁⟩ := h _ (i_mem_vars T u)
  obtain ⟨⟨p₂, f₂⟩, h₂⟩ := h _ (j_mem_vars T u)
  obtain ⟨⟨p₃, f₃⟩, h₃⟩ := h _ (k_mem_vars T u)
  refine ⟨fun _ => ((T.charge u ^^ f₁) ^^ f₂) ^^ f₃, ?_⟩
  rw [mem_violated]
  simp only [LitSubst.apply, h₁, h₂, h₃, LitSubst.eval]
  cases T.charge u <;> cases f₁ <;> cases f₂ <;> cases f₃ <;> rfl

omit [DecidableEq ι] in
/-- Every constraint is satisfied at some corner. -/
theorem exists_not_violated (T : ParityBoard n ι) (u : ι) : ∃ v : Vertex n, u ∉ T.violated v := by
  refine ⟨fun _ => !T.charge u, ?_⟩
  rw [mem_violated]
  cases T.charge u <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- Two different constraints of a `LocallySparse T 2` system read at least five variables. -/
theorem five_le_card_union {T : ParityBoard n ι} (hLS : LocallySparse T 2) {u u' : ι}
    (hne : u' ≠ u) : 5 ≤ (vars T u ∪ vars T u').card := by
  classical
  have h := hLS {u, u'} (by simp) (card_le_two)
  rw [card_pair (Ne.symm hne)] at h
  have e : ({u, u'} : Finset ι).biUnion (vars T) = vars T u ∪ vars T u' := by
    rw [biUnion_insert]; simp
  rw [e] at h
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- On a `LocallySparse T 2` system, a constraint whose variables lie among those of `u` is `u`. -/
theorem eq_of_vars_subset {T : ParityBoard n ι} (hLS : LocallySparse T 2) {u u' : ι}
    (h : vars T u' ⊆ vars T u) : u' = u := by
  by_contra hne
  have := five_le_card_union hLS hne
  rw [union_eq_left.mpr h, card_vars] at this
  omega

/-! ### Inert substitutions, constraint by constraint -/

theorem src_of_mem_litPull {e : Bool ⊕ (Fin n × Bool)} {c : Bool} {ib : Fin n × Bool}
    (h : ib ∈ LitSubst.litPull e c) : ib.1 ∈ srcVar e := by
  cases e with
  | inl d => simp [LitSubst.litPull] at h
  | inr q =>
    simp only [LitSubst.litPull, mem_singleton] at h
    subst h
    simp [srcVar]

omit [DecidableEq ι] in
/-- **Violations pull back through an inert substitution.** -/
theorem Inert.pull_violated {T : ParityBoard n ι} {σ : LitSubst n} (hI : Inert T σ)
    {v : Vertex n} {u : ι} (hu : u ∈ T.violated (σ.apply v)) :
    ∃ u', u' ∈ T.violated v ∧ vars T u' ⊆ sources σ (vars T u) := by
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hu
  have hQ : B.toPattern ∈ board T := mem_board.mpr ⟨u, B, hB, rfl⟩
  have hcov : ∀ ib ∈ B.toPattern.fixed, σ.apply v ib.1 = ib.2 :=
    (Blocker.toPattern_covers_iff B _).mpr hBc
  obtain ⟨hK, hpull⟩ := LitSubst.holds_pull hcov
  rcases hI _ hQ with h | ⟨i, h1, h2⟩ | ⟨Q', hQ', hsub⟩
  · exact absurd h hK
  · have e1 := hpull _ h1
    have e2 := hpull _ h2
    simp only at e1 e2
    rw [e1] at e2
    exact absurd e2 (by decide)
  · obtain ⟨u', B', hB', rfl⟩ := mem_board.mp hQ'
    refine ⟨u', (T.mem_violated_iff _ u').mpr ⟨B', hB', ?_⟩, ?_⟩
    · rw [← Blocker.toPattern_covers_iff]
      intro ib hib
      exact hpull ib (hsub hib)
    · intro p hp
      have hB'u := mem_group.mp hB'
      have hmem : ∃ b, (p, b) ∈ B'.toPattern.fixed := by
        rcases vars_cases hp with rfl | rfl | rfl
        · exact ⟨B'.bi, by simp [Blocker.toPattern, ← hB'u.1]⟩
        · exact ⟨B'.bj, by simp [Blocker.toPattern, ← hB'u.2.1]⟩
        · exact ⟨B'.bk, by simp [Blocker.toPattern, ← hB'u.2.2.1]⟩
      obtain ⟨b, hb⟩ := hmem
      obtain ⟨jb, hjb, hlit⟩ := mem_biUnion.mp (hsub hb)
      exact mem_biUnion.mpr ⟨jb.1, mem_vars_of_blocker hB hjb, src_of_mem_litPull hlit⟩

omit [DecidableEq ι] in
/-- **A constraint through a constant is satisfied identically** by an inert substitution. -/
theorem Inert.satBy_of_const {T : ParityBoard n ι} {σ : LitSubst n} (hI : Inert T σ) {u : ι}
    {x : Fin n} (hx : x ∈ vars T u) {c : Bool} (hc : σ x = .inl c) : SatBy T σ u := by
  intro v hv
  obtain ⟨u', -, hsub⟩ := hI.pull_violated hv
  have h1 : sources σ (vars T u) ⊆ sources σ ((vars T u).erase x) := by
    intro p hp
    obtain ⟨y, hy, hpy⟩ := mem_biUnion.mp hp
    by_cases hyx : y = x
    · subst hyx
      rw [hc] at hpy
      simp [srcVar] at hpy
    · exact mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyx, hy⟩, hpy⟩
  have h2 := card_le_card (hsub.trans h1)
  have h3 := card_sources_le σ ((vars T u).erase x)
  rw [card_erase_of_mem hx, card_vars] at h3
  rw [card_vars] at h2
  omega

omit [DecidableEq ι] in
/-- **Inert substitutions, constraint by constraint.** Each constraint is satisfied identically,
or `σ` reads on it exactly the variables of a constraint `u'` and pulls its violations back to
violations of `u'`. -/
theorem Inert.satBy_or_onto {T : ParityBoard n ι} (hLS : LocallySparse T 2) {σ : LitSubst n}
    (hI : Inert T σ) (u : ι) :
    SatBy T σ u ∨ ∃ u', vars T u' = sources σ (vars T u) ∧
      ∀ v, u ∈ T.violated (σ.apply v) → u' ∈ T.violated v := by
  by_cases hS : SatBy T σ u
  · exact Or.inl hS
  · right
    unfold SatBy at hS
    push Not at hS
    obtain ⟨v₀, hv₀⟩ := hS
    obtain ⟨u', -, hsub⟩ := hI.pull_violated hv₀
    have hcard := card_sources_le σ (vars T u)
    rw [card_vars] at hcard
    have heq : vars T u' = sources σ (vars T u) :=
      eq_of_subset_of_card_le hsub (by rw [card_vars]; exact hcard)
    refine ⟨u', heq, fun v hv => ?_⟩
    obtain ⟨u'', hu'', hsub'⟩ := hI.pull_violated hv
    rw [← heq] at hsub'
    rwa [eq_of_vars_subset hLS hsub'] at hu''

/-! ### The moved core has no unique neighbour -/

omit [DecidableEq ι] in
/-- **No constraint meets the moved core of an inert substitution in exactly one variable.** -/
theorem Inert.card_inter_coreMoved_ne_one {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    {σ : LitSubst n} (hI : Inert T σ) (u : ι) : (vars T u ∩ coreMoved σ).card ≠ 1 := by
  intro h1
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have hxin : x ∈ vars T u ∩ coreMoved σ := by rw [hx]; exact mem_singleton_self x
  have hxu : x ∈ vars T u := (mem_inter.mp hxin).1
  have hxD : x ∈ coreMoved σ := (mem_inter.mp hxin).2
  have hfix : ∀ y ∈ vars T u, y ≠ x → ∃ f, σ y = .inr (y, f) := by
    intro y hy hyx
    apply not_mem_coreMoved.mp
    intro hyD
    have : y ∈ vars T u ∩ coreMoved σ := mem_inter.mpr ⟨hy, hyD⟩
    rw [hx] at this
    exact hyx (mem_singleton.mp this)
  cases hσx : σ x with
  | inl c =>
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ vars T u, y ≠ x := by
      by_contra hno
      push Not at hno
      have : vars T u ⊆ {x} := fun y hy => mem_singleton.mpr (hno y hy)
      have := card_le_card this
      rw [card_vars, card_singleton] at this
      omega
    obtain ⟨f, hf⟩ := hfix y hy hyx
    obtain ⟨v, hv⟩ := exists_violated_of_unique_src hy hf fun z hz hzy => by
      by_cases hzx : z = x
      · subst hzx
        rw [hσx]
        simp [srcVar]
      · obtain ⟨g, hg⟩ := hfix z hz hzx
        rw [hg]
        simp only [srcVar, mem_singleton]
        exact fun e => hzy e.symm
    exact hI.satBy_of_const hxu hσx v hv
  | inr q =>
    obtain ⟨p, h⟩ := q
    have hpx : p ≠ x := by
      rintro rfl
      exact (mem_coreMoved.mp hxD) h hσx
    obtain ⟨v, hv⟩ := exists_violated_of_noConst (T := T) (σ := σ) (u := u) fun y hy => by
      by_cases hyx : y = x
      · subst hyx; exact ⟨_, hσx⟩
      · obtain ⟨f, hf⟩ := hfix y hy hyx; exact ⟨_, hf⟩
    obtain ⟨u', -, hsub⟩ := hI.pull_violated hv
    have hS : sources σ (vars T u) ⊆ insert p ((vars T u).erase x) := by
      intro r hr
      obtain ⟨y, hy, hry⟩ := mem_biUnion.mp hr
      by_cases hyx : y = x
      · subst hyx
        rw [hσx] at hry
        simp only [srcVar, mem_singleton] at hry
        rw [hry]
        exact mem_insert_self _ _
      · obtain ⟨f, hf⟩ := hfix y hy hyx
        rw [hf] at hry
        simp only [srcVar, mem_singleton] at hry
        subst hry
        exact mem_insert_of_mem (mem_erase.mpr ⟨hyx, hy⟩)
    have hne : u' ≠ u := by
      rintro rfl
      rcases mem_insert.mp (hS (hsub hxu)) with h' | h'
      · exact hpx h'.symm
      · exact (notMem_erase x _) h'
    have h5 := five_le_card_union hLS hne
    have hU : vars T u ∪ vars T u' ⊆ insert p (vars T u) := by
      refine union_subset (subset_insert _ _) (fun r hr => ?_)
      rcases mem_insert.mp (hS (hsub hr)) with h' | h'
      · rw [h']; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_of_mem_erase h')
    have := (card_le_card hU).trans (card_insert_le _ _)
    rw [card_vars] at this
    omega

omit [DecidableEq ι] in
/-- An inert substitution has no local core `({u}, vars u)` on a `LocallySparse T 2` system. -/
theorem Inert.not_hasLocalCore_single {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    {σ : LitSubst n} (hI : Inert T σ) (u : ι) : ¬ HasLocalCore T σ {u} (vars T u) := by
  rintro ⟨-, h⟩
  obtain ⟨v, hv⟩ := exists_not_violated T u
  obtain ⟨w, hw, hsrc⟩ := h v (by simpa using hv)
  obtain ⟨w', hw', hsub⟩ := hI.pull_violated hw
  have : vars T w' ⊆ vars T u := hsub.trans (biUnion_subset.mpr hsrc)
  rw [eq_of_vars_subset hLS this] at hw'
  exact hv hw'

/-- A substitution with empty moved core is a flip. -/
theorem eq_flipOn_of_coreMoved_empty {σ : LitSubst n} (h : coreMoved σ = ∅) :
    σ = LitSubst.flipOn (univ.filter fun i => σ i = .inr (i, true)) := by
  funext i
  have hi : i ∉ coreMoved σ := by rw [h]; exact notMem_empty i
  obtain ⟨f, hf⟩ := not_mem_coreMoved.mp hi
  rw [hf]
  cases f <;> simp [LitSubst.flipOn, hf]

omit [DecidableEq ι] in
/-- **An inert substitution with empty moved core moves nothing**, on a `LocallySparse T 2`
system with a trivial kernel. -/
theorem Inert.moved_eq_empty_of_coreMoved_empty {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hK : TrivialKernel T) {σ : LitSubst n} (hI : Inert T σ) (h : coreMoved σ = ∅) :
    moved σ = ∅ := by
  have hσ := eq_flipOn_of_coreMoved_empty h
  set E := univ.filter fun i => σ i = .inr (i, true)
  rcases E.eq_empty_or_nonempty with hE | hE
  · rw [hσ, hE]; exact moved_flipOn_empty
  · obtain ⟨u, hu⟩ := hK E hE
    rw [hσ] at hI
    exact absurd (hasLocalCore_flipOn hu) (hI.not_hasLocalCore_single hLS u)

omit [DecidableEq ι] in
/-- **The dichotomy for inert substitutions.** With unique neighbours up to `t` and a trivial
kernel, an inert substitution moves nothing or has a moved core of more than `t` variables. -/
theorem Inert.moved_empty_or_lt {T : ParityBoard n ι} (hLS : LocallySparse T 2) {t : ℕ}
    (hU : HasUniqueNbr T t) (hK : TrivialKernel T) {σ : LitSubst n} (hI : Inert T σ) :
    moved σ = ∅ ∨ t < (coreMoved σ).card := by
  rcases (coreMoved σ).eq_empty_or_nonempty with h | h
  · exact Or.inl (hI.moved_eq_empty_of_coreMoved_empty hLS hK h)
  · right
    by_contra hle
    push Not at hle
    obtain ⟨u, hu⟩ := hU _ h hle
    exact hI.card_inter_coreMoved_ne_one hLS u hu

/-! ### Constants force folds -/

end XorRigidity

end Redundancy
