import Redundancy.Foundations.MinimalCovers

/-!
# Resolution, substitution redundancy and extended resolution on faces

The library's basic systems on faces: resolution with weakening (sieve steps), the checked SR and PR
steps, Tseitin and pigeonhole formulas, extended resolution on faces (`FaceERStep`,
`FaceERRefutes`), and the width bounds of Ben-Sasson and Wigderson. Used throughout.
-/

open Computability Turing

universe u

namespace Redundancy

section SieveLowerBound

variable {n : ℕ}

/-! ### Faces lying under a set of blankets -/

/-- A corner of the face `P`: on the variables `P` fixes it takes the fixed value, elsewhere it
copies the default corner `d`. -/
def Pattern.cornerWith (P : Pattern n) (d : Vertex n) : Vertex n := fun j =>
  if (j, true) ∈ P.fixed then true else if (j, false) ∈ P.fixed then false else d j

/-- Every face has a corner. -/
theorem Pattern.cornerWith_covers (P : Pattern n) (d : Vertex n) :
    P.Covers (P.cornerWith d) := by
  rintro ⟨j, b⟩ hib
  cases b
  · have hnot : (j, true) ∉ P.fixed := fun h => P.consistent j ⟨h, hib⟩
    simp [Pattern.cornerWith, hnot, hib]
  · simp [Pattern.cornerWith, hib]

/-- **Containment of faces is syntactic.** If every corner of `R` is a corner of `P`, then `R`
fixes everything `P` fixes. -/
theorem Pattern.le_of_forall_covers {P R : Pattern n}
    (h : ∀ v, R.Covers v → P.Covers v) : P.Le R := by
  rintro ⟨j, b⟩ hib
  by_contra hnot
  have hval := h (R.cornerWith fun _ => !b) (R.cornerWith_covers _) (j, b) hib
  cases b <;> simp [Pattern.cornerWith, hnot] at hval

/-! ### The sieve with a width budget -/

/-- **The merge/split sieve inside a face, with a width budget.** `NarrowDerivable base k Q R`
says: the face `R` is derived as a bad region by a sieve that works inside the face `Q` (every
line fixes what `Q` fixes) and never writes a line fixing more than `k` variables beyond those
of `Q`. The rules are the three rules .1/:

* `hyp`: a face lying inside an original blanket of `base`;
* `refine`: subsumption, a face lying inside an already derived face;
* `merge`: the merge rule, where the half of `R` with variable `i` at `b` lies in one derived
  face and the other half in another.

With `Q` the whole cube this is resolution with weakening, and `k` bounds the width of every
line. The general `Q` is what a restriction becomes in the cube. -/
inductive NarrowDerivable (base : List (Pattern n)) (k : ℕ) (Q : Pattern n) :
    Pattern n → Prop where
  | hyp {R P : Pattern n} : P ∈ base → Q.Le R → (R.fixed \ Q.fixed).card ≤ k →
      (∀ v, R.Covers v → P.Covers v) → NarrowDerivable base k Q R
  | refine {R P : Pattern n} : NarrowDerivable base k Q P → Q.Le R →
      (R.fixed \ Q.fixed).card ≤ k → (∀ v, R.Covers v → P.Covers v) →
      NarrowDerivable base k Q R
  | merge {R P0 P1 : Pattern n} (i : Fin n) (b : Bool) : NarrowDerivable base k Q P0 →
      NarrowDerivable base k Q P1 → Q.Le R → (R.fixed \ Q.fixed).card ≤ k →
      (∀ v, R.Covers v → v i = b → P0.Covers v) →
      (∀ v, R.Covers v → v i = !b → P1.Covers v) → NarrowDerivable base k Q R

/-! ### The width lower bound -/

/-! ### Rule-checked bad-region derivations -/

/-! ### Tree-like sieves: size at least `2 ^ (width − 3)` -/

/-! ### Groups of blankets that act as one constraint: parity systems -/

section Groups

variable {ι : Type*} [DecidableEq ι]

/-- **A parity system (Tseitin form).** Each constraint `u` reads three distinct variables and
forbids one parity of their sum: its blankets are the parity class `charge u` on that triple.
The Tseitin formula of a 3-regular graph is the case where the constraints are the vertices, the
variables are the edges, and each variable is read by the two ends of its edge. -/
structure ParityBoard (n : ℕ) (ι : Type*) where
  /-- First variable read by a constraint. -/
  i : ι → Fin n
  /-- Second variable read by a constraint. -/
  j : ι → Fin n
  /-- Third variable read by a constraint. -/
  k : ι → Fin n
  hij : ∀ u, i u ≠ j u
  hik : ∀ u, i u ≠ k u
  hjk : ∀ u, j u ≠ k u
  /-- The forbidden parity of the three variables. -/
  charge : ι → Bool

/-- The four blankets of one parity constraint. -/
def ParityBoard.group (T : ParityBoard n ι) (u : ι) : Finset (Blocker n) :=
  Blocker.parityClass (T.i u) (T.j u) (T.k u) (T.hij u) (T.hik u) (T.hjk u) (T.charge u)

omit [DecidableEq ι] in
/-- A corner avoids the blankets of a parity constraint iff it satisfies a linear equation
over `𝔽₂`. This is why Gaussian elimination decides every parity system in polynomial time. -/
theorem ParityBoard.avoids_group_iff (T : ParityBoard n ι) (u : ι) (v : Vertex n) :
    (∀ B ∈ T.group u, ¬ B.Covers v) ↔
      ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = !T.charge u :=
  Blocker.avoids_parityClass_iff _ _ _ _ _ _ _ _

end Groups

end SieveLowerBound

end Redundancy

/-! ## Redundant blankets: PR/SR, and a proven separation from the sieve

**In plain terms.** The sieve of only ever writes down faces all of whose corners already
lie under a blanket. A *redundant blanket* is different: it may cover holes. It is allowed
when every hole it covers can be *moved* to a hole it does not cover. Adding it can destroy
holes, but never the last one, so the question "is there a hole?" keeps its answer. In clause
terms the new blanket `C` is the new clause `¬C`; the rule is propagation redundancy (PR,
Heule–Kiesl–Biere 2017) when the move overwrites some variables with constants, and
substitution redundancy (SR) when the move is a substitution of variables, for instance a
symmetry of the cube.

**What is proved.**

* **Soundness, checked** (`SRCheck.nonempty_iff`, `PRCheck.nonempty_iff`): the rule a proof
  checker runs. The witness is a literal substitution `σ` (`LitSubst`); for every blanket `P`
  of the family and for `C`, either `σ` never lands in `P`, or the face "inside `C` and sent
  into `P`" is refuted by unit propagation (`UnitRefutable`). This is `F|α ⊢₁ F|ω` read on the
  cube.
* **The proof system** (`RedundancyChecked`): a list of blanket additions, each a sieve step
  over blankets of any width (`FamilySieveStep`; it contains the step,
  `SieveStep.familySieveStep`) or a checked redundant blanket. A derivation that writes down the
  whole cube proves there is no hole (`RedundancyChecked.patternHoles_eq_empty`).

**Haken's theorem.** For the sieve *with* reuse of lines the lower bound on `PHP(n)` is Haken's
theorem. It is stated here as the proposition `HakenPigeonholeLowerBound`, with the conditional
separation `php_redundancy_vs_sieve_of_haken`; both are proved . The width lower bound of does not
apply
to
`PHP(n)`: its wide blankets already fix `n` of the `(n + 1) n` variables, and is stated for
systems of three-variable blankets that expand.

**No lower bound is known under redundant blankets.** No superpolynomial lower bound is known for
PR, SR or extended resolution on any family of systems; finding one is a major open problem.
So a claim that some system is hard "even with redundant blankets" can only be empirical.

Contents: moving holes; unit propagation; substitutions and the checked rule;
the proof system; the pigeonhole system; the short refutation; its size;
the tree-like lower bound; the separation and Haken's theorem. -/

namespace Redundancy

section RedundantBlankets

variable {n : ℕ}

/-! ### Moving holes out of a new blanket -/

/-- Adding a blanket can only remove holes. -/
theorem patternHoles_insert_subset (F : Finset (Pattern n)) (C : Pattern n) :
    patternHoles (insert C F) ⊆ patternHoles F := by
  intro v hv
  rw [mem_patternHoles] at hv ⊢
  exact fun P hP => hv P (Finset.mem_insert_of_mem hP)

/-- A corner is a hole of the family with one more blanket exactly when it is a hole of the
family and the new blanket does not cover it. -/
theorem mem_patternHoles_insert {F : Finset (Pattern n)} {C : Pattern n} {v : Vertex n} :
    v ∈ patternHoles (insert C F) ↔ v ∈ patternHoles F ∧ ¬ C.Covers v := by
  simp only [mem_patternHoles, Finset.forall_mem_insert]
  exact and_comm

/-- **The holes under a new blanket can be moved away.** The map `f` sends every hole of the
family `F` that the new blanket `C` would cover to a hole of `F` that `C` does not cover.
(Technically: the semantic form of propagation redundancy. In clause terms the new clause is
`¬C`, and `f` repairs every model of `F` that falsifies it.) -/
def EscapesFrom (F : Finset (Pattern n)) (C : Pattern n) (f : Vertex n → Vertex n) : Prop :=
  ∀ v ∈ patternHoles F, C.Covers v → f v ∈ patternHoles F ∧ ¬ C.Covers (f v)

/-- **A redundant blanket is safe to add.** If every hole under the new blanket `C` can be
moved to a hole outside `C`, then the family with `C` has a hole exactly when the family
without `C` has one. A blanket that only covers corners you can move away from never decides
the question "is there a hole?". -/
theorem EscapesFrom.nonempty_iff {F : Finset (Pattern n)} {C : Pattern n}
    {f : Vertex n → Vertex n} (h : EscapesFrom F C f) :
    (patternHoles (insert C F)).Nonempty ↔ (patternHoles F).Nonempty := by
  constructor
  · exact fun hne => hne.mono (patternHoles_insert_subset F C)
  · rintro ⟨v, hv⟩
    by_cases hC : C.Covers v
    · exact ⟨f v, mem_patternHoles_insert.mpr (h v hv hC)⟩
    · exact ⟨v, mem_patternHoles_insert.mpr ⟨hv, hC⟩⟩

/-! ### Unit propagation on the cube -/

/-- **Unit propagation refutes a face.** The set `s` of variable settings describes a face (or
nothing, if it sets one variable both ways). The face is *unit-refutable* from the blankets `F`
when one of three things holds: the face lies inside a blanket of `F` (`conflict`); `s` sets
one variable both ways (`clash`); or some blanket of `F` contains the half of the face with
variable `i` at `b`, and the other half, with variable `i` at `!b`, is unit-refutable (`unit`).
(Technically: `F ∧ s ⊢₁ ⊥`, the check used by RUP and PR proof checkers. It is a sieve run
in which one side of every merge is an original blanket.) -/
inductive UnitRefutable (F : Finset (Pattern n)) : Finset (Fin n × Bool) → Prop where
  | conflict {s : Finset (Fin n × Bool)} {B : Pattern n} : B ∈ F → B.fixed ⊆ s →
      UnitRefutable F s
  | clash {s : Finset (Fin n × Bool)} (i : Fin n) : (i, true) ∈ s → (i, false) ∈ s →
      UnitRefutable F s
  | unit {s : Finset (Fin n × Bool)} {B : Pattern n} (i : Fin n) (b : Bool) : B ∈ F →
      B.fixed ⊆ insert (i, b) s → UnitRefutable F (insert (i, !b) s) → UnitRefutable F s

/-- Unit propagation is sound: every corner of a unit-refutable face lies under a blanket. -/
theorem UnitRefutable.sound {F : Finset (Pattern n)} {s : Finset (Fin n × Bool)}
    (h : UnitRefutable F s) :
    ∀ v : Vertex n, (∀ ib ∈ s, v ib.1 = ib.2) → ∃ B ∈ F, B.Covers v := by
  induction h with
  | conflict hB hsub => exact fun v hv => ⟨_, hB, fun ib hib => hv ib (hsub hib)⟩
  | clash i ht hf =>
    intro v hv
    have h1 := hv _ ht
    have h2 := hv _ hf
    simp only at h1 h2
    rw [h1] at h2
    cases h2
  | @unit s B i b hB hsub _ ih =>
    intro v hv
    by_cases hvi : v i = b
    · refine ⟨B, hB, fun ib hib => ?_⟩
      rcases Finset.mem_insert.mp (hsub hib) with rfl | hmem
      · exact hvi
      · exact hv ib hmem
    · refine ih v fun ib hib => ?_
      rcases Finset.mem_insert.mp hib with rfl | hmem
      · cases b <;> cases hvb : v i <;> simp_all
      · exact hv ib hmem

/-- More blankets refute at least as much. -/
theorem UnitRefutable.mono {F G : Finset (Pattern n)} {s : Finset (Fin n × Bool)}
    (h : UnitRefutable F s) (hFG : F ⊆ G) : UnitRefutable G s := by
  induction h with
  | conflict hB hsub => exact .conflict (hFG hB) hsub
  | clash i ht hf => exact .clash i ht hf
  | unit i b hB hsub _ ih => exact .unit i b (hFG hB) hsub ih

/-! ### Substitutions and the checked rule -/

/-- **A literal substitution.** Each variable is given either a constant (`Sum.inl c`) or the
value of some variable, possibly negated (`Sum.inr (j, f)`: the value of variable `j`, flipped
when `f` is true). A partial assignment (the witness of a PR step) and a symmetry of the cube
are the two special cases `LitSubst.ofPattern` and `LitSubst.ofSymmetry`. -/
abbrev LitSubst (n : ℕ) := Fin n → Bool ⊕ (Fin n × Bool)

/-- The value a substituted variable takes at the corner `v`. -/
def LitSubst.eval (v : Vertex n) : Bool ⊕ (Fin n × Bool) → Bool
  | .inl c => c
  | .inr p => v p.1 ^^ p.2

/-- **The map of corners induced by a substitution.** -/
def LitSubst.apply (σ : LitSubst n) (v : Vertex n) : Vertex n := fun i => LitSubst.eval v (σ i)

/-- The setting that the requirement "the substituted variable has value `b`" puts on the
original corner: none if the variable was given a constant. -/
def LitSubst.litPull : Bool ⊕ (Fin n × Bool) → Bool → Finset (Fin n × Bool)
  | .inl _, _ => ∅
  | .inr p, b => {(p.1, b ^^ p.2)}

/-- **Pulling a face back.** The settings a corner `v` must have for its image under `σ` to
have the settings `s`, apart from the settings that `σ` decides by a constant. -/
def LitSubst.pull (σ : LitSubst n) (s : Finset (Fin n × Bool)) : Finset (Fin n × Bool) :=
  s.biUnion fun ib => LitSubst.litPull (σ ib.1) ib.2

/-- **The substitution never lands in the face.** Some variable that `s` sets is given the
opposite constant by `σ`. (In clause terms: `σ` satisfies the clause.) -/
def LitSubst.Kills (σ : LitSubst n) (s : Finset (Fin n × Bool)) : Prop :=
  ∃ ib ∈ s, σ ib.1 = .inl (!ib.2)

/-- If the image of `v` has the settings `s`, then `σ` does not kill `s` and `v` has the
pulled-back settings. -/
theorem LitSubst.holds_pull {σ : LitSubst n} {s : Finset (Fin n × Bool)} {v : Vertex n}
    (h : ∀ ib ∈ s, σ.apply v ib.1 = ib.2) :
    ¬ σ.Kills s ∧ ∀ jb ∈ σ.pull s, v jb.1 = jb.2 := by
  constructor
  · rintro ⟨ib, hib, hk⟩
    have := h ib hib
    simp [LitSubst.apply, LitSubst.eval, hk] at this
  · intro jb hjb
    obtain ⟨ib, hib, hmem⟩ := Finset.mem_biUnion.mp hjb
    have := h ib hib
    unfold LitSubst.apply at this
    cases hσ : σ ib.1 with
    | inl c => simp [hσ, LitSubst.litPull] at hmem
    | inr p =>
      rw [hσ] at this hmem
      simp only [LitSubst.litPull, Finset.mem_singleton] at hmem
      subst hmem
      simp only [LitSubst.eval] at this
      rw [← this]
      cases v p.1 <;> cases p.2 <;> rfl

/-- A setting of `s` on a variable that `σ` renames gives a setting of the pulled-back face. -/
theorem LitSubst.mem_pull {σ : LitSubst n} {s : Finset (Fin n × Bool)} {x y : Fin n}
    {b f : Bool} (h : (x, b) ∈ s) (hσ : σ x = .inr (y, f)) : (y, b ^^ f) ∈ σ.pull s :=
  Finset.mem_biUnion.mpr ⟨(x, b), h, by simp [hσ, LitSubst.litPull]⟩

/-- The substitution that changes nothing. -/
def LitSubst.id (n : ℕ) : LitSubst n := fun i => .inr (i, false)

/-- **A partial assignment as a substitution** (the witness `ω` of a PR step): the variables
that `ω` fixes get its constants, the others stay. -/
def LitSubst.ofPattern (ω : Pattern n) : LitSubst n := fun i =>
  if (i, true) ∈ ω.fixed then .inl true
  else if (i, false) ∈ ω.fixed then .inl false
  else .inr (i, false)

/-- **The checked rule for a redundant blanket (SR).** The blanket `C` may be added to the
family `F` with witness `σ` when, for every blanket `P` of `F` and for `C` itself, either `σ`
never lands in `P`, or the face "inside `C`, and sent into `P` by `σ`" is refuted by unit
propagation from `F`. (Technically: substitution redundancy, `F ∧ α ⊢₁ (F ∧ ¬C)σ` with `α` the
assignment of the face `C`, checked clause by clause. With `σ` a partial assignment this is
propagation redundancy, `PRCheck`. The check costs one unit propagation per blanket.) -/
def SRCheck (F : Finset (Pattern n)) (C : Pattern n) (σ : LitSubst n) : Prop :=
  ∀ P ∈ insert C F, σ.Kills P.fixed ∨ UnitRefutable F (C.fixed ∪ σ.pull P.fixed)

/-- The checked rule moves every hole under `C` to a hole of the larger family: the substitution
is the map. -/
theorem SRCheck.apply_mem_patternHoles {F : Finset (Pattern n)} {C : Pattern n}
    {σ : LitSubst n} (h : SRCheck F C σ) {v : Vertex n} (hv : v ∈ patternHoles F)
    (hC : C.Covers v) : σ.apply v ∈ patternHoles (insert C F) := by
  rw [mem_patternHoles]
  intro P hP hcov
  obtain ⟨hkill, hpull⟩ := LitSubst.holds_pull (σ := σ) (s := P.fixed) (v := v) hcov
  rcases h P hP with hk | hunit
  · exact hkill hk
  · obtain ⟨B, hB, hBv⟩ := hunit.sound v fun ib hib => by
      rcases Finset.mem_union.mp hib with h1 | h2
      · exact hC ib h1
      · exact hpull ib h2
    exact mem_patternHoles.mp hv B hB hBv

/-- The checked rule is an instance of the semantic one. -/
theorem SRCheck.escapesFrom {F : Finset (Pattern n)} {C : Pattern n} {σ : LitSubst n}
    (h : SRCheck F C σ) : EscapesFrom F C σ.apply := fun _ hv hC =>
  mem_patternHoles_insert.mp (h.apply_mem_patternHoles hv hC)

/-- **A checked redundant blanket is safe to add (SR soundness).** The family with `C` has a
hole exactly when the family without `C` has one. -/
theorem SRCheck.nonempty_iff {F : Finset (Pattern n)} {C : Pattern n} {σ : LitSubst n}
    (h : SRCheck F C σ) : (patternHoles (insert C F)).Nonempty ↔ (patternHoles F).Nonempty :=
  h.escapesFrom.nonempty_iff

/-- A face fixing the variables of `s` to the one value `b`. -/
def Pattern.sameSign (b : Bool) (s : Finset (Fin n)) : Pattern n where
  fixed := s.image fun x => (x, b)
  consistent := by
    intro i h
    simp only [Finset.mem_image, Prod.mk.injEq] at h
    obtain ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩ := h
    rw [h1] at h2
    cases h2

theorem Pattern.mem_sameSign_fixed {b : Bool} {s : Finset (Fin n)} {x : Fin n} {c : Bool} :
    (x, c) ∈ (Pattern.sameSign b s).fixed ↔ x ∈ s ∧ c = b := by
  simp only [Pattern.sameSign, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl, rfl⟩

/-! ### The proof system: sieve steps and redundant blankets -/

/-- **One sieve step over a family of faces.** The face `A` lies inside a face of the family
`G`, or its two halves along a variable `i` lie inside two faces of `G`. This is the step of
with the original blankets and the earlier lines put in one family, and
with blankets of any width. -/
def FamilySieveStep (G : Finset (Pattern n)) (A : Pattern n) : Prop :=
  (∃ P ∈ G, P.Le A) ∨ ∃ i : Fin n, ∃ P0 ∈ G, ∃ P1 ∈ G,
    (∀ v, A.Covers v ∧ v i = false → P0.Covers v) ∧
    (∀ v, A.Covers v ∧ v i = true → P1.Covers v)

/-- Every corner of a face written by a sieve step already lies under the family. -/
theorem FamilySieveStep.exists_covers {G : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep G A) {v : Vertex n} (hv : A.Covers v) : ∃ P ∈ G, P.Covers v := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact ⟨P, hP, Pattern.covers_of_le hle v hv⟩
  · cases hvi : v i
    · exact ⟨P0, hP0, h0 v ⟨hv, hvi⟩⟩
    · exact ⟨P1, hP1, h1 v ⟨hv, hvi⟩⟩

/-- A sieve step changes no hole. -/
theorem FamilySieveStep.patternHoles_insert {G : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep G A) : patternHoles (insert A G) = patternHoles G := by
  refine Finset.Subset.antisymm (patternHoles_insert_subset G A) fun v hv => ?_
  refine mem_patternHoles_insert.mpr ⟨hv, fun hA => ?_⟩
  obtain ⟨P, hP, hPv⟩ := h.exists_covers hA
  exact mem_patternHoles.mp hv P hP hPv

/-- **A checked sieve run over blankets of any width**, newest line first: every line is a
sieve step from the original blankets `base` and the lines after it. Lines may be reused. -/
inductive FamilySieveChecked (base : Finset (Pattern n)) : List (Pattern n) → Prop where
  | nil : FamilySieveChecked base []
  | cons {A : Pattern n} {L : List (Pattern n)} : FamilySieveChecked base L →
      FamilySieveStep (base ∪ L.toFinset) A → FamilySieveChecked base (A :: L)

/-- **A checked derivation with redundant blankets** (a PR/SR derivation), newest line first.
Every line is added to the original blankets `base` and the lines after it either by a sieve
step, or as a redundant blanket with a substitution `σ` passing the check `SRCheck`. -/
inductive RedundancyChecked (base : Finset (Pattern n)) : List (Pattern n) → Prop where
  | nil : RedundancyChecked base []
  | sieve {A : Pattern n} {L : List (Pattern n)} : RedundancyChecked base L →
      FamilySieveStep (base ∪ L.toFinset) A → RedundancyChecked base (A :: L)
  | subst {A : Pattern n} {L : List (Pattern n)} (σ : LitSubst n) :
      RedundancyChecked base L → SRCheck (base ∪ L.toFinset) A σ →
      RedundancyChecked base (A :: L)

theorem union_toFinset_cons (base : Finset (Pattern n)) (A : Pattern n)
    (L : List (Pattern n)) : base ∪ (A :: L).toFinset = insert A (base ∪ L.toFinset) := by
  rw [List.toFinset_cons, Finset.union_insert]

/-- **Soundness of derivations with redundant blankets.** The original blankets together with
all the lines leave a hole exactly when the original blankets alone leave one. -/
theorem RedundancyChecked.nonempty_iff {base : Finset (Pattern n)} {L : List (Pattern n)}
    (h : RedundancyChecked base L) :
    (patternHoles (base ∪ L.toFinset)).Nonempty ↔ (patternHoles base).Nonempty := by
  induction h with
  | nil => simp
  | @sieve A L _ hstep ih => rw [union_toFinset_cons, hstep.patternHoles_insert, ih]
  | @subst A L σ _ hcheck ih => rw [union_toFinset_cons, hcheck.nonempty_iff, ih]

/-- **A refutation.** The derivation has written down the whole cube (or the whole cube was
an original blanket). -/
def RedundancyRefutes (base : Finset (Pattern n)) (L : List (Pattern n)) : Prop :=
  Pattern.empty n ∈ base ∪ L.toFinset

/-- **A PR/SR refutation proves there is no hole.** If a checked derivation with redundant
blankets writes down the whole cube, the original blankets cover every corner. -/
theorem RedundancyChecked.patternHoles_eq_empty {base : Finset (Pattern n)}
    {L : List (Pattern n)} (h : RedundancyChecked base L) (href : RedundancyRefutes base L) :
    patternHoles base = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := h.nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  exact mem_patternHoles.mp hv _ href (Pattern.empty_covers v)

end RedundantBlankets

end Redundancy

/-! ## Tseitin formulas: exponentially hard for the sieve, one line of linear algebra

**In plain terms.** Take a graph in which every vertex has three edges. Make one variable for
each edge. At each vertex put a parity constraint: the three variables of its edges must add up
to a prescribed parity, the *charge* of the vertex. On the cube this is four blankets per
vertex, a full parity class on the three variables (`ParityBoard`). This is the
*Tseitin formula* of the graph (`ParityBoard.IsTseitin`: every variable is read by exactly two
constraints, the two ends of its edge).

proved a width lower bound and a tree-like size lower bound for the project's
merge/split/subsumption
sieve on parity systems, relative to two hypotheses: no small set of constraints is
contradictory, and the constraint groups expand. This section proves both hypotheses from
properties of the graph, and proves that the same systems have a refutation by linear algebra
over `𝔽₂` of linear size.

**What is proved.**

**What is assumed and what is not.** The lower bounds are stated for any Tseitin formula whose graph
satisfies the proposition `ParityBoard.IsEdgeExpander T h`. An infinite family of 3-regular
expanders is constructed by counting ; explicit
families (Margulis, Gabber–Galil, Lubotzky–Phillips–Sarnak) are not formalized. To show that the
hypotheses can be
met, edge expansion is checked by `decide` for three explicit graphs: `K₄` with `h = 2`, the
cube graph `Q₃` with `h = 1`, and the Petersen graph with `h = 1`
(`tseitinK4_isEdgeExpander`, `tseitinQ3_isEdgeExpander`, `tseitinPetersen_isEdgeExpander`,
`tseitinPetersen_separation`). On graphs this small the lower bounds are numerically trivial. The
size lower bound here is for tree-like refutations; for refutations that reuse lines the width lower
bound
gives a size lower bound through `sieveSizeWidthTradeoff`.

**The graph.** A Tseitin formula is given by its incidence list: each vertex `u` lists its three
edges `i u, j u, k u`, and every edge is listed by exactly two vertices. This is a 3-regular
graph without loops in which two vertices may share more than one edge. Connectivity is that
of the Mathlib `SimpleGraph` `ParityBoard.graph`. Note the sign convention inherited : `charge u` is
the *forbidden* parity at `u`, so the constraint asks for the parity
`1 + charge u`, and "odd total charge" is `Odd T.oddVertices.card`, where `oddVertices` are
the vertices with `charge u = false`.

Contents: reading variables and the violated set; pushing violations and Tseitin's
criterion; edge expansion and the lower bounds; the `𝔽₂` certificate and the separation;
three explicit graphs. -/

namespace Redundancy

section TseitinBoards

open MvPolynomial

variable {n : ℕ} {ι : Type*}

/-! ### Reading variables and the violated set -/

/-- **A constraint reads a variable.** The parity constraint `u` reads the variable `x` when `x` is
one of its three variables. On the Tseitin formula of a graph the constraints are the vertices,
the variables are the edges, and `u` reads `x` when the edge `x` ends at the vertex `u`. -/
def ParityBoard.Reads (T : ParityBoard n ι) (u : ι) (x : Fin n) : Prop :=
  x = T.i u ∨ x = T.j u ∨ x = T.k u

/-- Reading a variable is decidable. -/
instance (T : ParityBoard n ι) (u : ι) (x : Fin n) : Decidable (T.Reads u x) :=
  inferInstanceAs (Decidable (x = T.i u ∨ x = T.j u ∨ x = T.k u))

/-- Adding a quantity over the variables read by one constraint adds its three values. -/
theorem ParityBoard.sum_reads_ite {M : Type*} [AddCommMonoid M] (T : ParityBoard n ι) (u : ι)
    (f : Fin n → M) :
    ∑ x, (if T.Reads u x then f x else 0) = f (T.i u) + f (T.j u) + f (T.k u) := by
  have hset : (Finset.univ.filter fun x => T.Reads u x) = {T.i u, T.j u, T.k u} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rfl
  rw [← Finset.sum_filter, hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    add_assoc]
  · simpa using T.hjk u
  · simp [T.hij u, T.hik u]

/-- **The violated constraints at a corner.** The constraints whose blankets lie over the corner
`v`: those `u` for which the sum of the three variables of `u` at `v` has the forbidden
parity. -/
def ParityBoard.violated (T : ParityBoard n ι) [Fintype ι] (v : Vertex n) : Finset ι :=
  Finset.univ.filter fun u => ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = T.charge u

/-- A constraint is not violated at a corner iff none of its four blankets lies over the corner. -/
theorem ParityBoard.not_mem_violated_iff (T : ParityBoard n ι) [Fintype ι] (v : Vertex n)
    (u : ι) : u ∉ T.violated v ↔ ∀ B ∈ T.group u, ¬ B.Covers v := by
  rw [T.avoids_group_iff]
  simp only [ParityBoard.violated, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = a
  cases a <;> cases T.charge u <;> simp

/-- A constraint is violated at a corner iff one of its four blankets lies over the corner. -/
theorem ParityBoard.mem_violated_iff (T : ParityBoard n ι) [Fintype ι] (v : Vertex n)
    (u : ι) : u ∈ T.violated v ↔ ∃ B ∈ T.group u, B.Covers v := by
  rw [← not_iff_not, T.not_mem_violated_iff]
  push Not
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- The constraints that read a variable: the ends of an edge. -/
def ParityBoard.readers (T : ParityBoard n ι) (x : Fin n) : Finset ι :=
  Finset.univ.filter fun u => T.Reads u x

omit [DecidableEq ι] in
/-- Membership in the set of readers of a variable. -/
theorem ParityBoard.mem_readers (T : ParityBoard n ι) (x : Fin n) (u : ι) :
    u ∈ T.readers x ↔ T.Reads u x := by
  simp [ParityBoard.readers]

omit [DecidableEq ι] in
/-- **Double counting.** Adding `f` over the three variables of every constraint counts each
variable once for each constraint that reads it. -/
theorem ParityBoard.sum_triples {M : Type*} [AddCommMonoid M] (T : ParityBoard n ι)
    (f : Fin n → M) :
    ∑ u, (f (T.i u) + f (T.j u) + f (T.k u)) = ∑ x, (T.readers x).card • f x := by
  simp_rw [← T.sum_reads_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  rfl

/-- **Flipping a variable toggles its readers.** After flipping the variable `x`, a constraint is
violated iff it was violated before and does not read `x`, or was satisfied before and reads
`x`. Constraints that do not read `x` do not notice the flip. -/
theorem ParityBoard.violated_flip (T : ParityBoard n ι) (v : Vertex n) (x : Fin n) :
    T.violated (flipVertex v x) = symmDiff (T.violated v) (T.readers x) := by
  ext u
  simp only [ParityBoard.violated, ParityBoard.readers, Finset.mem_symmDiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hx : T.Reads u x
  · rcases hx with rfl | rfl | rfl
    · have hr : T.Reads u (T.i u) := Or.inl rfl
      rw [flipVertex_at, flipVertex_ne v (T.hij u).symm, flipVertex_ne v (T.hik u).symm]
      simp only [hr]
      cases v (T.i u) <;> cases v (T.j u) <;> cases v (T.k u) <;> cases T.charge u <;> simp
    · have hr : T.Reads u (T.j u) := Or.inr (Or.inl rfl)
      rw [flipVertex_at, flipVertex_ne v (T.hij u), flipVertex_ne v (T.hjk u).symm]
      simp only [hr]
      cases v (T.i u) <;> cases v (T.j u) <;> cases v (T.k u) <;> cases T.charge u <;> simp
    · have hr : T.Reads u (T.k u) := Or.inr (Or.inr rfl)
      rw [flipVertex_at, flipVertex_ne v (T.hik u), flipVertex_ne v (T.hjk u)]
      simp only [hr]
      cases v (T.i u) <;> cases v (T.j u) <;> cases v (T.k u) <;> cases T.charge u <;> simp
  · have hi : T.i u ≠ x := fun h => hx (Or.inl h.symm)
    have hj : T.j u ≠ x := fun h => hx (Or.inr (Or.inl h.symm))
    have hk : T.k u ≠ x := fun h => hx (Or.inr (Or.inr h.symm))
    rw [flipVertex_ne v hi, flipVertex_ne v hj, flipVertex_ne v hk]
    simp [hx]

/-! ### Pushing violations and Tseitin's criterion -/

/-- The vertices of odd charge: the constraints that ask for an odd sum of their three variables
(the forbidden parity `charge` is even). -/
def ParityBoard.oddVertices (T : ParityBoard n ι) : Finset ι :=
  Finset.univ.filter fun u => T.charge u = false

/-- All the blankets of a parity system: four for each constraint. -/
def ParityBoard.blockers (T : ParityBoard n ι) : Finset (Blocker n) :=
  Finset.univ.biUnion T.group

/-! ### Edge expansion and the sieve lower bounds -/

/-! ### The `𝔽₂` certificate and the separation -/

/-- The blankets of a parity system as a list: the four blankets of each constraint in turn. -/
noncomputable def ParityBoard.blockerList (T : ParityBoard n ι) : List (Blocker n) :=
  (Finset.univ : Finset ι).toList.flatMap fun u => (T.group u).toList

omit [DecidableEq ι] in
/-- A blanket is on the list iff it belongs to the group of some constraint. -/
theorem ParityBoard.mem_blockerList (T : ParityBoard n ι) (B : Blocker n) :
    B ∈ T.blockerList ↔ ∃ u, B ∈ T.group u := by
  simp [ParityBoard.blockerList]

omit [DecidableEq ι] in
/-- The list and the set of blankets of a parity system agree. -/
theorem ParityBoard.blockerList_toFinset (T : ParityBoard n ι) :
    T.blockerList.toFinset = T.blockers := by
  ext B
  simp [ParityBoard.mem_blockerList, ParityBoard.blockers]

end TseitinBoards

end Redundancy

/-! ## Haken's theorem: the pigeonhole system needs exponentially many sieve lines

**In plain terms.** On the pigeonhole system `PHP(n)` (`n + 1` pigeons, `n` holes) every
checked sieve run that writes down the whole cube has at least `2 ^ (n / 2200) - 1` lines,
even when lines are reused freely. The sieve here is the one : a
line lies inside an earlier face (subsumption, i.e. weakening), or its two halves along one
variable lie inside two earlier faces (resolution followed by weakening). Both kinds of step are
covered.

The proof (Beame–Pitassi 1996) looks only at *critical seatings*: every pigeon but one sits in
its own hole (`phpSeat`, `PhpCritical`). A critical seating lies under exactly one blanket of
the system, the wide blanket of the left-out pigeon.

**What is proved.** -/

namespace Redundancy

/-! ### Variant morphs: moving an SR refutation to a system with more blankets -/

section VariantMorph

variable {n : ℕ}

/-- More blankets allow at least the same sieve steps. -/
theorem FamilySieveStep.mono {G G' : Finset (Pattern n)} {A : Pattern n}
    (h : FamilySieveStep G A) (hGG : G ⊆ G') : FamilySieveStep G' A := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact Or.inl ⟨P, hGG hP, hle⟩
  · exact Or.inr ⟨i, P0, hGG hP0, P1, hGG hP1, h0, h1⟩

/-- **A checked derivation with redundant blankets whose witnesses all satisfy `S`.** The same
rule as `RedundancyChecked`, recording which substitutions were used. -/
inductive RedundancyCheckedBy (S : LitSubst n → Prop) (base : Finset (Pattern n)) :
    List (Pattern n) → Prop where
  | nil : RedundancyCheckedBy S base []
  | sieve {A : Pattern n} {L : List (Pattern n)} : RedundancyCheckedBy S base L →
      FamilySieveStep (base ∪ L.toFinset) A → RedundancyCheckedBy S base (A :: L)
  | subst {A : Pattern n} {L : List (Pattern n)} (σ : LitSubst n) : S σ →
      RedundancyCheckedBy S base L → SRCheck (base ∪ L.toFinset) A σ →
      RedundancyCheckedBy S base (A :: L)

end VariantMorph

/-! ### The weak pigeonhole system -/

end Redundancy

/-! ## Extended resolution: lifting the cube along definitions

**In plain terms.** The sieve of and writes down faces of one fixed cube. Extended
resolution gives it one more move: *add a variable*. Pick a function `g` of the present variables
(here a gate of two variables, for instance `z ↔ ℓ₁ ∧ ℓ₂`), add a new variable `z` to the cube,
and add the blankets that forbid every corner where `z` differs from `g`. The cube has grown by
one dimension, but the corners that are still allowed are exactly the corners `(v, g v)`: the
old cube has been **lifted along the graph of the function `g`**. Nothing has been decided
about the old variables. The sieve then continues on the larger cube, and it may now write down
faces that fix `z`, that is, faces that speak about `g` as if it were a single variable.

**Parsimony.** The map `v ↦ (v, g v)` is a bijection from the holes of the family on the
`n`-cube onto the holes of the lifted family on the `(n + 1)`-cube (`graphLift_bijOn`). So the
number of holes is unchanged (`patternHoleCount_liftAlong`) and satisfiability is preserved
(`patternHoles_liftAlong_nonempty_iff`). This holds for any function `g` and any blankets that
cover exactly the corners off its graph (`DefinesGraph`); a gate of two variables needs at most
four blankets (`defBlankets`, `card_defBlankets_le`, `definesGraph_defBlankets`). A tower of
such lifts, with sieve steps in between, keeps the number of holes (`CubeLift`,
`CubeLift.patternHoleCount_eq`): the cube gains one dimension per definition and the holes are
carried along one-to-one.

**The proof system.** For building refutations it is easier to fix one large cube in
advance and keep the variables not yet used in reserve. A run is a list of steps (`FaceERStep`):
a sieve line (`FamilySieveStep` : subsumption or merge), or the definition of a *fresh*
variable, one that no present blanket fixes, as a gate of two other variables. `ERChecked` checks
a run, `faceERSize` counts its lines (four per definition), `FaceERRefutes` says it wrote down the
whole cube. Seen inside the fixed cube, a definition halves the number of holes, because the
fresh variable was free before and is determined after
(`patternHoleCount_union_defBlankets`); a run with `k` definitions divides the number of holes
by exactly `2 ^ k` (`ERChecked.patternHoleCount_eq`). Hence soundness: a refutation shows the
original blankets cover the cube (`FaceERRefutes.patternHoles_eq_empty`), also for a system placed
on the first variables of a larger cube (`FaceERRefutes.patternHoles_eq_empty_of_lift`). A sieve run
is a run without definitions (`FamilySieveChecked.erChecked`), and without definitions the
system is already complete, at exponential cost
(`exists_erRefutation_of_patternHoles_eq_empty`).

**How runs are built.** The sieve is complete *locally*: if every corner of a face lies
under present blankets that use only a set `W` of variables, the sieve writes the face down in
fewer than `2 ^ (d + 1)` lines, `d` the number of variables of `W` the face leaves free
(`ERReach.local`). So any truth-table argument about a bounded number of variables costs a
bounded number of lines (`ERReach.knows`).

**What definitions buy.** On the Tseitin formula of a 3-regular graph with `K`
vertices, `n` edges and odd total charge, extended resolution has a refutation with at most
`612 (K + 1) (n + 1)` lines, in a cube with `(K + 1) (n + 1)` extra variables
(`ParityBoard.IsTseitin.exists_erRefutation`, `..._le`). The extra variables `t k j` are defined
to hold the partial sums of the first `k` vertex equations over the first `j` edges; the run
adds the equations one vertex at a time, each step a truth-table argument on at most eight
variables, and ends with `0 = 1`. This is the `𝔽₂` summation, carried out by the sieve.
With the lower bounds of this is a proved separation (`ParityBoard.IsTseitin.er_vs_sieve`): on
an expanding graph the tree-like sieve needs `2 ^ Ω(K)` leaves and every sieve run needs
width `Ω(K)`, while the sieve with definitions needs `O(K · n)` lines. (Edge expansion is a
hypothesis, .)

**Not proved: the pigeonhole system.** Cook's polynomial refutation of `phpBoard n` (1976) is
stated as the proposition `CookPigeonholeER` and not formalized; neither is the simulation of
the redundant-blanket steps of by definitions (Kiesl–Rebola-Pardo–Heule 2018). So the
pigeonhole separation of is still between redundant
blankets and the tree-like sieve, not between extended resolution and the tree-like sieve.

* The method that gives lower bounds for the sieve with cuts, feasible interpolation, cannot
  work here: extended resolution has no feasible interpolation unless standard cryptography
  (RSA, Diffie–Hellman) is insecure (Krajíček–Pudlák 1998; Bonet–Pitassi–Raz 2000). The width
  method of fails as well, since one defined variable can stand for a function of all
  variables.
* A defined variable is a gate, and a run's definitions together are a Boolean circuit over the
  original variables, one gate per definition. Extended resolution is the sieve run over the
  wires of a circuit it builds itself (it is equivalent to Extended Frege). This is why its
  lower bounds are as far away as circuit lower bounds: compare the circuit sections .

Contents: definition blankets and one lift; the proof system in a fixed cube;
local completeness; the Tseitin refutation; the separation and the frontier. -/

namespace Redundancy

section ExtendedResolution

variable {n : ℕ}

/-! ### Definition blankets, and one lift of the cube along a graph -/

/-- Every corner lies on the face cut out by its own values. -/
theorem Pattern.slice_covers_self (U : Finset (Fin n)) (w : Vertex n) :
    (Pattern.slice U w).Covers w :=
  (Pattern.slice_covers_iff U w w).mpr fun _ _ => rfl

/-- **The blankets of a definition.** The new variable `z` is defined to be `g` of the variables
`a` and `b`. The definition forbids every corner where `z` disagrees with `g (a, b)`: one
blanket, fixing `z`, `a` and `b`, for each such combination of values. For `z ↔ ℓ₁ ∧ ℓ₂` take
`g = erAnd s₁ s₂`; these are then the corners forbidden by the three clauses
`¬z ∨ ℓ₁`, `¬z ∨ ℓ₂`, `z ∨ ¬ℓ₁ ∨ ¬ℓ₂`. Any Boolean function `g` of two variables is allowed, so
the two variables may be read with either sign. There are at most four blankets
(`card_defBlankets_le`). -/
def defBlankets (z a b : Fin n) (g : Bool → Bool → Bool) : Finset (Pattern n) :=
  (Finset.univ.filter fun v : Vertex n => v z ≠ g (v a) (v b)).image (Pattern.slice {z, a, b})

/-- **The gate "and of two literals".** The literal on the first variable is true when the variable
has the value `s₁`, the literal on the second when it has the value `s₂`. -/
def erAnd (s₁ s₂ : Bool) : Bool → Bool → Bool := fun α β => (α == s₁) && (β == s₂)

/-- A corner that breaks the definition lies under a definition blanket: the face of its own
values on `z`, `a`, `b`. -/
theorem mem_defBlankets_of_ne {z a b : Fin n} {g : Bool → Bool → Bool} {w : Vertex n}
    (h : w z ≠ g (w a) (w b)) : Pattern.slice {z, a, b} w ∈ defBlankets z a b g :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- **What the definition blankets cover.** A corner lies under a blanket of the definition
exactly when its variable `z` disagrees with `g` of its variables `a` and `b`. So the corners left
uncovered are the graph of the function `v ↦ g (v a) (v b)`. -/
theorem covers_defBlankets_iff {z a b : Fin n} {g : Bool → Bool → Bool} {w : Vertex n} :
    (∃ P ∈ defBlankets z a b g, P.Covers w) ↔ w z ≠ g (w a) (w b) := by
  constructor
  · rintro ⟨P, hP, hc⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
    have hv' : v z ≠ g (v a) (v b) := (Finset.mem_filter.mp hv).2
    have h := (Pattern.slice_covers_iff _ _ _).mp hc
    rw [h z (by simp), h a (by simp), h b (by simp)]
    exact hv'
  · intro h
    exact ⟨_, mem_defBlankets_of_ne h, Pattern.slice_covers_self _ _⟩

/-- A definition blanket fixes exactly the three variables of the definition. -/
theorem support_of_mem_defBlankets {z a b : Fin n} {g : Bool → Bool → Bool} {P : Pattern n}
    (hP : P ∈ defBlankets z a b g) : P.support = {z, a, b} := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
  exact Pattern.slice_support _ _

/-- A definition has at most four blankets: one for each pair of values of `a` and `b`. -/
theorem card_defBlankets_le (z a b : Fin n) (g : Bool → Bool → Bool) :
    (defBlankets z a b g).card ≤ 4 := by
  classical
  let canon : Bool × Bool → Vertex n := fun p i =>
    if i = z then !g p.1 p.2 else if i = a then p.1 else p.2
  have hsub : defBlankets z a b g ⊆
      (Finset.univ : Finset (Bool × Bool)).image fun p => Pattern.slice {z, a, b} (canon p) := by
    intro P hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
    have hv' : v z ≠ g (v a) (v b) := (Finset.mem_filter.mp hv).2
    refine Finset.mem_image.mpr ⟨(v a, v b), Finset.mem_univ _, ?_⟩
    apply Pattern.eq_of_fixed_eq
    simp only [Pattern.slice]
    refine Finset.image_congr fun i hi => ?_
    have hval : canon (v a, v b) i = v i := by
      simp only [canon]
      by_cases hiz : i = z
      · rw [if_pos hiz, hiz]
        generalize g (v a) (v b) = y at hv' ⊢
        generalize v z = x at hv' ⊢
        cases x <;> cases y <;> simp at hv' ⊢
      · rw [if_neg hiz]
        by_cases hia : i = a
        · rw [if_pos hia, hia]
        · rw [if_neg hia]
          have hib : i = b := by simpa [hiz, hia] using hi
          rw [hib]
    simp only [hval]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- **Lifting a face to a larger cube.** The variables of the small cube are placed among the
variables of the large cube by `e`; the lifted face fixes the same variables to the same values
and leaves every other variable of the large cube free. -/
def Pattern.lift {m : ℕ} (e : Fin n ↪ Fin m) (P : Pattern n) : Pattern m where
  fixed := P.fixed.image fun ib => (e ib.1, ib.2)
  consistent := by
    rintro i ⟨h1, h2⟩
    obtain ⟨⟨j, b⟩, hj, hjeq⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨j', b'⟩, hj', hjeq'⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at hjeq hjeq'
    obtain ⟨rfl, rfl⟩ := hjeq
    obtain ⟨hjj, rfl⟩ := hjeq'
    have hjj' := e.injective hjj
    subst hjj'
    exact P.consistent _ ⟨hj, hj'⟩

/-- A corner of the large cube lies in a lifted face iff its shadow on the small cube lies in
the face. -/
theorem Pattern.lift_covers {m : ℕ} (e : Fin n ↪ Fin m) (P : Pattern n) (w : Vertex m) :
    (P.lift e).Covers w ↔ P.Covers fun i => w (e i) := by
  constructor
  · intro h ib hib
    exact h (e ib.1, ib.2) (Finset.mem_image_of_mem _ hib)
  · intro h ib hib
    obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.mp hib
    exact h jb hjb

/-- A lifted face uses only variables of the small cube. -/
theorem Pattern.exists_of_mem_support_lift {m : ℕ} {e : Fin n ↪ Fin m} {P : Pattern n}
    {i : Fin m} (hi : i ∈ (P.lift e).support) : ∃ j ∈ P.support, e j = i := by
  obtain ⟨b, hb⟩ := ((P.lift e).mem_support_iff i).mp hi
  obtain ⟨⟨j, c⟩, hj, hjeq⟩ := Finset.mem_image.mp hb
  simp only [Prod.mk.injEq] at hjeq
  exact ⟨j, (P.mem_support_iff j).mpr ⟨c, hj⟩, hjeq.1⟩

/-- The `n`-cube as the first `n` variables of a larger cube. -/
def cubeEmb {n N : ℕ} (h : n ≤ N) : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩

/-! ### Extended resolution in a fixed cube -/

/-- **One step of extended resolution** on the `n`-cube: a sieve line, or the definition of a
variable `z` as the gate `g` of the variables `a` and `b`. -/
inductive FaceERStep (n : ℕ) where
  /-- Write down the face `A` by a sieve step (subsumption or merge). -/
  | sieve (A : Pattern n)
  /-- Define the variable `z` as `g` of the variables `a` and `b`. -/
  | extend (z a b : Fin n) (g : Bool → Bool → Bool)

/-- The family of blankets after a step. -/
def FaceERStep.apply (G : Finset (Pattern n)) : FaceERStep n → Finset (Pattern n)
  | .sieve A => insert A G
  | .extend z a b g => G ∪ defBlankets z a b g

/-- **A step is allowed.** A sieve line must be a sieve step of from the present family
(`FamilySieveStep`: it lies inside a present face, or its two halves along a variable lie inside
two present faces). A definition must use a *fresh* variable `z`: no present blanket fixes `z`,
and the two variables read by the gate are not `z`. -/
def FaceERStep.Ok (G : Finset (Pattern n)) : FaceERStep n → Prop
  | .sieve A => FamilySieveStep G A
  | .extend z a b _ => a ≠ z ∧ b ≠ z ∧ ∀ P ∈ G, z ∉ P.support

/-- Lines written by a step: one for a sieve line, four for a definition (it has at most four
blankets, `card_defBlankets_le`). -/
def FaceERStep.lines : FaceERStep n → ℕ
  | .sieve _ => 1
  | .extend _ _ _ _ => 4

/-- Variables defined by a step. -/
def FaceERStep.exts : FaceERStep n → ℕ
  | .sieve _ => 0
  | .extend _ _ _ _ => 1

/-- The family of blankets after a run of steps, oldest step first. -/
def erFamily (G : Finset (Pattern n)) (L : List (FaceERStep n)) : Finset (Pattern n) :=
  L.foldl FaceERStep.apply G

/-- **A checked run of extended resolution**, oldest step first: every step is allowed for the
family present when it is made. Lines may be reused. -/
def ERChecked : Finset (Pattern n) → List (FaceERStep n) → Prop
  | _, [] => True
  | G, s :: L => s.Ok G ∧ ERChecked (s.apply G) L

/-- **The size of a run**: the number of lines written. -/
def faceERSize (L : List (FaceERStep n)) : ℕ := (L.map FaceERStep.lines).sum

/-- The number of variables defined by a run. -/
def erExtCount (L : List (FaceERStep n)) : ℕ := (L.map FaceERStep.exts).sum

/-- **A refutation by extended resolution.** A checked run that writes down the whole cube. -/
def FaceERRefutes (F : Finset (Pattern n)) (L : List (FaceERStep n)) : Prop :=
  ERChecked F L ∧ Pattern.empty n ∈ erFamily F L

theorem erFamily_append (G : Finset (Pattern n)) (L₁ L₂ : List (FaceERStep n)) :
    erFamily G (L₁ ++ L₂) = erFamily (erFamily G L₁) L₂ :=
  List.foldl_append

theorem erChecked_append {G : Finset (Pattern n)} {L₁ L₂ : List (FaceERStep n)} :
    ERChecked G (L₁ ++ L₂) ↔ ERChecked G L₁ ∧ ERChecked (erFamily G L₁) L₂ := by
  induction L₁ generalizing G with
  | nil => simp [ERChecked, erFamily]
  | cons s L ih => simp [ERChecked, erFamily, ih, and_assoc]

theorem erSize_append (L₁ L₂ : List (FaceERStep n)) : faceERSize (L₁ ++ L₂) = faceERSize L₁ +
    faceERSize L₂ := by
  simp [faceERSize]

theorem erExtCount_append (L₁ L₂ : List (FaceERStep n)) :
    erExtCount (L₁ ++ L₂) = erExtCount L₁ + erExtCount L₂ := by
  simp [erExtCount]

/-- A step only adds blankets. -/
theorem FaceERStep.subset_apply (G : Finset (Pattern n)) (s : FaceERStep n) : G ⊆ s.apply G := by
  cases s with
  | sieve A => exact Finset.subset_insert _ _
  | extend z a b g => exact Finset.subset_union_left

/-- A run only adds blankets. -/
theorem subset_erFamily (G : Finset (Pattern n)) (L : List (FaceERStep n)) : G ⊆ erFamily G L := by
  induction L generalizing G with
  | nil => exact Finset.Subset.refl _
  | cons s L ih => exact (s.subset_apply G).trans (ih (s.apply G))

/-- **Extended resolution contains the sieve.** A checked sieve run, read oldest line
first, is a checked run of extended resolution that defines no variable. -/
theorem FamilySieveChecked.erChecked {base : Finset (Pattern n)} {M : List (Pattern n)}
    (h : FamilySieveChecked base M) :
    ERChecked base (M.reverse.map FaceERStep.sieve) ∧
      erFamily base (M.reverse.map FaceERStep.sieve) = base ∪ M.toFinset ∧
      faceERSize (M.reverse.map FaceERStep.sieve) = M.length ∧
      erExtCount (M.reverse.map FaceERStep.sieve) = 0 := by
  induction h with
  | nil => simp [ERChecked, erFamily, faceERSize, erExtCount]
  | @cons A L _ hstep ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [List.reverse_cons, List.map_append]
    refine ⟨erChecked_append.mpr ⟨h1, ?_⟩, ?_, ?_, ?_⟩
    · rw [h2]
      exact ⟨hstep, trivial⟩
    · rw [erFamily_append, h2, union_toFinset_cons]
      rfl
    · rw [erSize_append, h3]
      simp [faceERSize, FaceERStep.lines]
    · rw [erExtCount_append, h4]
      simp [erExtCount, FaceERStep.exts]

/-! ### Tools for building runs: local completeness of the sieve -/

/-- **Reachability.** From the family `G`, some checked run that defines `k` variables and writes
at most `s` lines ends with the family `G'`. -/
def ERReach (G : Finset (Pattern n)) (k s : ℕ) (G' : Finset (Pattern n)) : Prop :=
  ∃ L : List (FaceERStep n), ERChecked G L ∧ erFamily G L = G' ∧ erExtCount L = k ∧ faceERSize L ≤ s

theorem ERReach.refl (G : Finset (Pattern n)) : ERReach G 0 0 G :=
  ⟨[], trivial, rfl, rfl, le_rfl⟩

theorem ERReach.trans {G G₁ G₂ : Finset (Pattern n)} {k₁ k₂ s₁ s₂ : ℕ}
    (h₁ : ERReach G k₁ s₁ G₁) (h₂ : ERReach G₁ k₂ s₂ G₂) : ERReach G (k₁ + k₂) (s₁ + s₂) G₂ := by
  obtain ⟨L₁, c₁, rfl, rfl, hs₁⟩ := h₁
  obtain ⟨L₂, c₂, rfl, rfl, hs₂⟩ := h₂
  exact ⟨L₁ ++ L₂, erChecked_append.mpr ⟨c₁, c₂⟩, erFamily_append _ _ _,
    erExtCount_append _ _, by rw [erSize_append]; omega⟩

theorem ERReach.mono {G G' : Finset (Pattern n)} {k s s' : ℕ} (h : ERReach G k s G')
    (hs : s ≤ s') : ERReach G k s' G' := by
  obtain ⟨L, c, hf, hk, hsz⟩ := h
  exact ⟨L, c, hf, hk, hsz.trans hs⟩

theorem ERReach.subset {G G' : Finset (Pattern n)} {k s : ℕ} (h : ERReach G k s G') :
    G ⊆ G' := by
  obtain ⟨L, -, rfl, -, -⟩ := h
  exact subset_erFamily G L

theorem ERReach.sieve {G : Finset (Pattern n)} {A : Pattern n} (h : FamilySieveStep G A) :
    ERReach G 0 1 (insert A G) :=
  ⟨[.sieve A], ⟨h, trivial⟩, rfl, rfl, le_rfl⟩

theorem ERReach.extend {G : Finset (Pattern n)} {z a b : Fin n} (g : Bool → Bool → Bool)
    (ha : a ≠ z) (hb : b ≠ z) (hfresh : ∀ P ∈ G, z ∉ P.support) :
    ERReach G 1 4 (G ∪ defBlankets z a b g) :=
  ⟨[.extend z a b g], ⟨⟨ha, hb, hfresh⟩, trivial⟩, rfl, rfl, le_rfl⟩

/-- A reachable family that contains the whole cube gives a refutation. -/
theorem ERReach.exists_refutation {G G' : Finset (Pattern n)} {k s : ℕ}
    (h : ERReach G k s G') (hG' : Pattern.empty n ∈ G') :
    ∃ L : List (FaceERStep n), FaceERRefutes G L ∧ erExtCount L = k ∧ faceERSize L ≤ s := by
  obtain ⟨L, c, rfl, hk, hs⟩ := h
  exact ⟨L, ⟨c, hG'⟩, hk, hs⟩

/-- A face that fixes every variable of `W`, and whose corners lie under faces using only
variables of `W`, lies inside one of those faces. -/
theorem familySieveStep_of_subset_support {G : Finset (Pattern n)} {W : Finset (Fin n)}
    {A : Pattern n} (hW : W ⊆ A.support)
    (hcov : ∀ v, A.Covers v → ∃ P ∈ G, P.support ⊆ W ∧ P.Covers v) : FamilySieveStep G A := by
  obtain ⟨P, hP, hPW, hPv⟩ := hcov _ (A.cornerWith_covers fun _ => false)
  refine Or.inl ⟨P, hP, ?_⟩
  rintro ⟨i, b⟩ hib
  obtain ⟨c, hc⟩ := (A.mem_support_iff i).mp (hW (hPW ((P.mem_support_iff i).mpr ⟨b, hib⟩)))
  have h1 : A.cornerWith (fun _ => false) i = b := hPv (i, b) hib
  have h2 : A.cornerWith (fun _ => false) i = c := A.cornerWith_covers (fun _ => false) (i, c) hc
  have hbc : b = c := h1.symm.trans h2
  rw [hbc]
  exact hc

/-- **Local completeness of the sieve.** Let `W` be a set of variables and `A` a face fixing
only variables of `W`. If every corner of `A` lies under a present face that uses only variables
of `W`, the sieve writes down `A` in fewer than `2 ^ (d + 1)` lines, where `d` is the number of
variables of `W` that `A` leaves free: split `A` along those variables, find each piece inside a
present face, and merge back. -/
theorem ERReach.local {W : Finset (Fin n)} : ∀ (d : ℕ) (G : Finset (Pattern n)) (A : Pattern n),
    (W \ A.support).card ≤ d → A.support ⊆ W →
    (∀ v, A.Covers v → ∃ P ∈ G, P.support ⊆ W ∧ P.Covers v) →
    ∃ G', ERReach G 0 (2 ^ (d + 1) - 1) G' ∧ A ∈ G' := by
  intro d
  induction d with
  | zero =>
    intro G A hd hA hcov
    have hW : W ⊆ A.support :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hd))
    exact ⟨insert A G, ERReach.sieve (familySieveStep_of_subset_support hW hcov),
      Finset.mem_insert_self _ _⟩
  | succ d ih =>
    intro G A hd hA hcov
    by_cases hW : W ⊆ A.support
    · refine ⟨insert A G, (ERReach.sieve (familySieveStep_of_subset_support hW hcov)).mono ?_,
        Finset.mem_insert_self _ _⟩
      have := Nat.one_le_two_pow (n := d + 1)
      rw [pow_succ 2 (d + 1)]
      omega
    · obtain ⟨i, hiW, hiA⟩ := Finset.not_subset.mp hW
      have hfree : A.Free i := ⟨fun h => hiA ((A.mem_support_iff i).mpr ⟨true, h⟩),
        fun h => hiA ((A.mem_support_iff i).mpr ⟨false, h⟩)⟩
      have hsupp : ∀ b, (A.assign i b hfree).support = insert i A.support := fun b => by
        simp [Pattern.support, Pattern.assign, Finset.image_insert]
      have hcard : ∀ b, (W \ (A.assign i b hfree).support).card ≤ d := by
        intro b
        rw [hsupp, Finset.sdiff_insert,
          Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hiW, hiA⟩)]
        omega
      have hsub : ∀ b, (A.assign i b hfree).support ⊆ W := fun b => by
        rw [hsupp]
        exact Finset.insert_subset hiW hA
      obtain ⟨G₁, hr₁, hA₀⟩ := ih G (A.assign i false hfree) (hcard false) (hsub false)
        fun v hv => hcov v ((A.assign_covers_iff i false hfree v).mp hv).1
      obtain ⟨G₂, hr₂, hA₁⟩ := ih G₁ (A.assign i true hfree) (hcard true) (hsub true)
        fun v hv =>
          let ⟨P, hP, hh⟩ := hcov v ((A.assign_covers_iff i true hfree v).mp hv).1
          ⟨P, hr₁.subset hP, hh⟩
      have hstep : FamilySieveStep G₂ A := Or.inr ⟨i, _, hr₂.subset hA₀, _, hA₁,
        fun v hv => (A.assign_covers_iff i false hfree v).mpr hv,
        fun v hv => (A.assign_covers_iff i true hfree v).mpr hv⟩
      refine ⟨insert A G₂, ((hr₁.trans hr₂).trans (ERReach.sieve hstep)).mono ?_,
        Finset.mem_insert_self _ _⟩
      have := Nat.one_le_two_pow (n := d + 1)
      rw [pow_succ 2 (d + 1)]
      omega

/-- Local completeness for several faces at once. -/
theorem ERReach.local_many {W : Finset (Fin n)} {d : ℕ} (G : Finset (Pattern n))
    (S : Finset (Pattern n))
    (h : ∀ A ∈ S, (W \ A.support).card ≤ d ∧ A.support ⊆ W ∧
      ∀ v, A.Covers v → ∃ P ∈ G, P.support ⊆ W ∧ P.Covers v) :
    ∃ G', ERReach G 0 (S.card * (2 ^ (d + 1) - 1)) G' ∧ S ⊆ G' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨G, by simpa using ERReach.refl G, Finset.empty_subset _⟩
  | insert A S hAS ih =>
    obtain ⟨G₁, hr₁, hS⟩ := ih fun B hB => h B (Finset.mem_insert_of_mem hB)
    obtain ⟨hd, hsub, hcov⟩ := h A (Finset.mem_insert_self _ _)
    obtain ⟨G₂, hr₂, hA⟩ := ERReach.local d G₁ A hd hsub fun v hv =>
      let ⟨P, hP, hh⟩ := hcov v hv
      ⟨P, hr₁.subset hP, hh⟩
    refine ⟨G₂, (hr₁.trans hr₂).mono ?_, Finset.insert_subset hA (hS.trans hr₂.subset)⟩
    rw [Finset.card_insert_of_notMem hAS, Nat.succ_mul]

/-- **The family knows a local fact.** `R` is a condition on corners. The family knows `R` on
the variables `W` when, for every corner `v` breaking `R`, the face of the values of `v` on `W`
is a blanket of the family. (So the family forbids every corner breaking `R`, with blankets
that use only the variables `W`.) -/
def Knows (G : Finset (Pattern n)) (W : Finset (Fin n)) (R : Vertex n → Bool) : Prop :=
  ∀ v : Vertex n, R v = false → Pattern.slice W v ∈ G

theorem Knows.mono {G G' : Finset (Pattern n)} {W : Finset (Fin n)} {R : Vertex n → Bool}
    (h : Knows G W R) (hG : G ⊆ G') : Knows G' W R := fun v hv => hG (h v hv)

/-- A weaker fact is known too. -/
theorem Knows.weaken {G : Finset (Pattern n)} {W : Finset (Fin n)} {R R' : Vertex n → Bool}
    (h : Knows G W R) (hR : ∀ v, R' v = false → R v = false) : Knows G W R' :=
  fun v hv => h v (hR v hv)

/-- A corner breaking a known fact lies under a blanket on the variables of that fact. -/
theorem Knows.exists_covers {G : Finset (Pattern n)} {W W' : Finset (Fin n)}
    {R : Vertex n → Bool} (h : Knows G W R) (hW : W ⊆ W') {w : Vertex n} (hw : R w = false) :
    ∃ P ∈ G, P.support ⊆ W' ∧ P.Covers w :=
  ⟨_, h w hw, by rw [Pattern.slice_support]; exact hW, Pattern.slice_covers_self _ _⟩

/-- A corner breaking a definition lies under a definition blanket. -/
theorem exists_covers_of_defBlankets_subset {G : Finset (Pattern n)} {z a b : Fin n}
    {g : Bool → Bool → Bool} (hD : defBlankets z a b g ⊆ G) {W' : Finset (Fin n)}
    (hW : {z, a, b} ⊆ W') {w : Vertex n} (hw : w z ≠ g (w a) (w b)) :
    ∃ P ∈ G, P.support ⊆ W' ∧ P.Covers w :=
  ⟨_, hD (mem_defBlankets_of_ne hw), by rw [Pattern.slice_support]; exact hW,
    Pattern.slice_covers_self _ _⟩

/-- There are at most `2 ^ |W|` faces fixing exactly the variables `W`. -/
theorem card_image_slice_le (W : Finset (Fin n)) (S : Finset (Vertex n)) :
    (S.image (Pattern.slice W)).card ≤ 2 ^ W.card := by
  classical
  have hsub : S.image (Pattern.slice W) ⊆ (Finset.univ : Finset (W → Bool)).image fun f =>
      Pattern.slice W fun i => if h : i ∈ W then f ⟨i, h⟩ else false := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    refine Finset.mem_image.mpr ⟨fun i => v i.1, Finset.mem_univ _, ?_⟩
    apply Pattern.eq_of_fixed_eq
    simp only [Pattern.slice]
    refine Finset.image_congr fun i hi => ?_
    simp [Finset.mem_coe.mp hi]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- **Deriving a local fact.** Let `W' ⊆ W` be sets of variables with `|W| ≤ c`, and `R'` a
condition that depends only on the variables `W'`. If every corner breaking `R'` lies under a
present blanket that uses only variables of `W`, then at most `2 ^ (c + 1)` sieve lines make the
family know `R'` on `W'`. This is how a run of extended resolution reasons: each step is a
small truth-table argument on a bounded set of variables. -/
theorem ERReach.knows (G : Finset (Pattern n)) {W' W : Finset (Fin n)} {c : ℕ}
    (R' : Vertex n → Bool) (hW : W' ⊆ W) (hc : W.card ≤ c)
    (hloc : ∀ v w : Vertex n, (∀ i ∈ W', w i = v i) → R' w = R' v)
    (hsem : ∀ w, R' w = false → ∃ P ∈ G, P.support ⊆ W ∧ P.Covers w) :
    ∃ G', ERReach G 0 (2 ^ (c + 1)) G' ∧ Knows G' W' R' := by
  classical
  obtain ⟨G', hr, hsub⟩ := ERReach.local_many (W := W) (d := W.card - W'.card) G
    ((Finset.univ.filter fun v => R' v = false).image (Pattern.slice W')) (by
      intro A hA
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hA
      have hv' : R' v = false := (Finset.mem_filter.mp hv).2
      rw [Pattern.slice_support]
      refine ⟨by rw [Finset.card_sdiff_of_subset hW], hW, fun w hw => hsem w ?_⟩
      rw [hloc v w ((Pattern.slice_covers_iff _ _ _).mp hw)]
      exact hv')
  refine ⟨G', hr.mono ?_, fun v hv =>
    hsub (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))⟩
  have h1 := card_image_slice_le W' (Finset.univ.filter fun v => R' v = false)
  have h2 : W'.card ≤ W.card := Finset.card_le_card hW
  calc _ ≤ 2 ^ W'.card * 2 ^ (W.card - W'.card + 1) := Nat.mul_le_mul h1 (Nat.sub_le _ _)
    _ = 2 ^ (W.card + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **A run of definitions.** Starting from a family that uses only the first `n₀` variables,
define the next `M` variables one after another, the `m`-th as a gate of two variables below it.
Each definition is allowed because its variable is fresh. The run defines `M` variables in `4 M`
lines, and the new family contains the blankets of every definition. -/
theorem ERReach.define_many {G : Finset (Pattern n)} (n₀ : ℕ)
    (gate : ℕ → Fin n × Fin n × (Bool → Bool → Bool))
    (hG : ∀ P ∈ G, ∀ i ∈ P.support, i.val < n₀) :
    ∀ (M : ℕ) (hM : n₀ + M ≤ n),
      (∀ m < M, (gate m).1.val < n₀ + m ∧ (gate m).2.1.val < n₀ + m) →
      ∃ G', ERReach G M (4 * M) G' ∧ (∀ P ∈ G', ∀ i ∈ P.support, i.val < n₀ + M) ∧
        ∀ (m : ℕ) (hm : m < M), defBlankets ⟨n₀ + m, by omega⟩ (gate m).1 (gate m).2.1
          (gate m).2.2 ⊆ G' := by
  intro M
  induction M with
  | zero =>
    intro hM _
    exact ⟨G, ERReach.refl G, by simpa using hG, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ M ih =>
    intro hM hin
    obtain ⟨G₁, hr, hsupp, hdefs⟩ := ih (by omega) fun m hm => hin m (by omega)
    obtain ⟨ha, hb⟩ := hin M (Nat.lt_succ_self M)
    have hza : (gate M).1 ≠ (⟨n₀ + M, by omega⟩ : Fin n) := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    have hzb : (gate M).2.1 ≠ (⟨n₀ + M, by omega⟩ : Fin n) := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    have hfresh : ∀ P ∈ G₁, (⟨n₀ + M, by omega⟩ : Fin n) ∉ P.support := fun P hP hz => by
      have := hsupp P hP _ hz
      simp at this
    refine ⟨G₁ ∪ defBlankets ⟨n₀ + M, by omega⟩ (gate M).1 (gate M).2.1 (gate M).2.2,
      (hr.trans (ERReach.extend (gate M).2.2 hza hzb hfresh)).mono (by omega), ?_, ?_⟩
    · intro P hP i hi
      rcases Finset.mem_union.mp hP with hP | hP
      · have := hsupp P hP i hi
        omega
      · rw [support_of_mem_defBlankets hP] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · simp
        · omega
        · omega
    · intro m hm
      by_cases hmM : m = M
      · subst hmM
        exact Finset.subset_union_right
      · exact (hdefs m (by omega)).trans Finset.subset_union_left

end ExtendedResolution

end Redundancy

namespace Redundancy

section TseitinER

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Tseitin formulas: a polynomial run that adds the equations -/

/-- The number of constraints with property `Q` among the first `k` constraints, in a fixed
order of the constraints. -/
noncomputable def erPrefixCount (Q : ι → Prop) [DecidablePred Q] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun u : ι => (Fintype.equivFin ι u).val < k ∧ Q u).card

omit [DecidableEq ι] in
theorem erPrefixCount_zero (Q : ι → Prop) [DecidablePred Q] : erPrefixCount Q 0 = 0 := by
  simp [erPrefixCount]

omit [DecidableEq ι] in
theorem erPrefixCount_succ (Q : ι → Prop) [DecidablePred Q] {k : ℕ}
    (hk : k < Fintype.card ι) :
    erPrefixCount Q (k + 1) =
      erPrefixCount Q k + if Q ((Fintype.equivFin ι).symm ⟨k, hk⟩) then 1 else 0 := by
  classical
  have hu : ∀ u : ι, ((Fintype.equivFin ι).symm ⟨k, hk⟩ = u) ↔
      (Fintype.equivFin ι u).val = k := by
    intro u
    rw [Equiv.symm_apply_eq, Fin.ext_iff]
    exact eq_comm
  have hsum : (∑ u : ι, if (Fintype.equivFin ι).symm ⟨k, hk⟩ = u then
      (if Q u then 1 else 0) else 0) =
      if Q ((Fintype.equivFin ι).symm ⟨k, hk⟩) then 1 else 0 := by
    simp
  simp only [erPrefixCount, Finset.card_filter]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hu u]
  by_cases hQ : Q u <;> simp only [hQ, and_true, and_false, if_true, if_false] <;>
    split_ifs <;> omega

omit [DecidableEq ι] in
theorem erPrefixCount_card (Q : ι → Prop) [DecidablePred Q] :
    erPrefixCount Q (Fintype.card ι) = (Finset.univ.filter Q).card := by
  unfold erPrefixCount
  congr 1
  ext u
  simp [Fin.is_lt]

theorem decide_add_ite_mod_two (a : ℕ) (q : Prop) [Decidable q] :
    decide ((a + if q then 1 else 0) % 2 = 1) = (decide (a % 2 = 1) ^^ decide q) := by
  by_cases hq : q
  · rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [hq, Nat.add_mod, h]
  · simp [hq]

/-- **The cube used to refute a Tseitin formula with `n` variables and `K` constraints.** The `n`
variables of the system, and `(K + 1) (n + 1)` further variables to be defined. -/
def tseitinERDim (n K : ℕ) : ℕ := n + (K + 1) * (n + 1)

theorem tseitinERDim_pos (n K : ℕ) : 0 < tseitinERDim n K := by
  have : 0 < (K + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos n)
  unfold tseitinERDim
  omega

theorem le_tseitinERDim (n K : ℕ) : n ≤ tseitinERDim n K := Nat.le_add_right _ _

/-- The variable number `i` of the large cube. -/
def erSw (n K i : ℕ) : Fin (tseitinERDim n K) :=
  ⟨i % tseitinERDim n K, Nat.mod_lt _ (tseitinERDim_pos n K)⟩

/-- **The partial-sum variable `t k j`.** It will be defined to hold the sum over `𝔽₂` of the
first `j` variables of the system, each counted once for every one of the first `k` constraints
that reads it. -/
def erTs (n K k j : ℕ) : Fin (tseitinERDim n K) := erSw n K (n + (k * (n + 1) + j))

theorem erSw_val_le (n K i : ℕ) : (erSw n K i).val ≤ i := Nat.mod_le _ _

theorem cubeEmb_eq_erSw (n K : ℕ) (i : Fin n) :
    cubeEmb (le_tseitinERDim n K) i = erSw n K i.val :=
  Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (le_tseitinERDim n K))).symm

theorem erTs_eq (n K k j : ℕ) (h : n + (k * (n + 1) + j) < tseitinERDim n K) :
    erTs n K k j = ⟨n + (k * (n + 1) + j), h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

/-- **Is variable `j` counted in the sum of the first `k` constraints?** True when an odd number
of the first `k` constraints read the variable `j`. -/
noncomputable def ParityBoard.erC (T : ParityBoard n ι) (k j : ℕ) : Bool :=
  decide (erPrefixCount
    (fun u => j = (T.i u).val ∨ j = (T.j u).val ∨ j = (T.k u).val) k % 2 = 1)

/-- **The value the sum of the first `k` constraints must have**: the number of those
constraints that ask for an odd sum, modulo two. -/
noncomputable def ParityBoard.erP (T : ParityBoard n ι) (k : ℕ) : Bool :=
  decide (erPrefixCount (fun u => T.charge u = false) k % 2 = 1)

omit [DecidableEq ι] in
theorem ParityBoard.erC_zero (T : ParityBoard n ι) (j : ℕ) : T.erC 0 j = false := by
  simp [ParityBoard.erC, erPrefixCount_zero]

omit [DecidableEq ι] in
theorem ParityBoard.erC_succ (T : ParityBoard n ι) {k : ℕ} (hk : k < Fintype.card ι) (j : ℕ) :
    T.erC (k + 1) j = (T.erC k j ^^
      decide (j = (T.i ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val ∨
        j = (T.j ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val ∨
        j = (T.k ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val)) := by
  unfold ParityBoard.erC
  rw [erPrefixCount_succ _ hk, decide_add_ite_mod_two]

omit [DecidableEq ι] in
theorem ParityBoard.erP_zero (T : ParityBoard n ι) : T.erP 0 = false := by
  simp [ParityBoard.erP, erPrefixCount_zero]

omit [DecidableEq ι] in
theorem ParityBoard.erP_succ (T : ParityBoard n ι) {k : ℕ} (hk : k < Fintype.card ι) :
    T.erP (k + 1) = (T.erP k ^^ !T.charge ((Fintype.equivFin ι).symm ⟨k, hk⟩)) := by
  unfold ParityBoard.erP
  rw [erPrefixCount_succ _ hk, decide_add_ite_mod_two]
  cases T.charge ((Fintype.equivFin ι).symm ⟨k, hk⟩) <;> simp

omit [DecidableEq ι] in
theorem ParityBoard.erP_card (T : ParityBoard n ι) (hodd : Odd T.oddVertices.card) :
    T.erP (Fintype.card ι) = true := by
  unfold ParityBoard.erP
  rw [erPrefixCount_card]
  have h := Nat.odd_iff.mp hodd
  unfold ParityBoard.oddVertices at h
  simp [h]

/-- **The definitions of the partial-sum variables**, in the order in which they are made:
`t k 0` is defined to be off, and `t k (j + 1)` is `t k j` plus the system variable `j` if that
variable is counted in the sum of the first `k` constraints, and `t k j` otherwise. -/
noncomputable def ParityBoard.erGate (T : ParityBoard n ι) (m : ℕ) :
    Fin (tseitinERDim n (Fintype.card ι)) × Fin (tseitinERDim n (Fintype.card ι)) ×
      (Bool → Bool → Bool) :=
  if m % (n + 1) = 0 then
    (erSw n (Fintype.card ι) 0, erSw n (Fintype.card ι) 0, fun _ _ => false)
  else
    (erTs n (Fintype.card ι) (m / (n + 1)) (m % (n + 1) - 1),
      erSw n (Fintype.card ι) (m % (n + 1) - 1),
      if T.erC (m / (n + 1)) (m % (n + 1) - 1) then xor else fun α _ => α)

omit [DecidableEq ι] in
theorem ParityBoard.erGate_zero (T : ParityBoard n ι) (k : ℕ) :
    T.erGate (k * (n + 1) + 0) =
      (erSw n (Fintype.card ι) 0, erSw n (Fintype.card ι) 0, fun _ _ => false) := by
  simp [ParityBoard.erGate]

omit [DecidableEq ι] in
theorem ParityBoard.erGate_succ (T : ParityBoard n ι) (k : ℕ) {j : ℕ} (hj : j < n) :
    T.erGate (k * (n + 1) + (j + 1)) =
      (erTs n (Fintype.card ι) k j, erSw n (Fintype.card ι) j,
        if T.erC k j then xor else fun α _ => α) := by
  have h1 : (k * (n + 1) + (j + 1)) % (n + 1) = j + 1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (k * (n + 1) + (j + 1)) / (n + 1) = k :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  unfold ParityBoard.erGate
  rw [h1, h2, if_neg (by omega)]
  rfl

/-- **The Tseitin formula placed in the large cube**: its blankets, as faces on the first `n`
variables. -/
noncomputable def ParityBoard.erBoard (T : ParityBoard n ι) :
    Finset (Pattern (tseitinERDim n (Fintype.card ι))) :=
  (T.blockers.image Blocker.toPattern).image
    (Pattern.lift (cubeEmb (le_tseitinERDim n (Fintype.card ι))))

/-- **What the run starts from.** The family contains the system (every corner violating a
constraint lies under a blanket on the three variables of that constraint) and the blankets of
all the definitions of the partial-sum variables. -/
structure ParityBoard.ERBase (T : ParityBoard n ι)
    (G : Finset (Pattern (tseitinERDim n (Fintype.card ι)))) : Prop where
  board : ∀ (u : ι) (w : Vertex (tseitinERDim n (Fintype.card ι))),
    ((w (erSw n (Fintype.card ι) (T.i u).val) ^^ w (erSw n (Fintype.card ι) (T.j u).val)) ^^
      w (erSw n (Fintype.card ι) (T.k u).val)) = T.charge u →
    ∃ P ∈ G, P.support ⊆ {erSw n (Fintype.card ι) (T.i u).val,
      erSw n (Fintype.card ι) (T.j u).val, erSw n (Fintype.card ι) (T.k u).val} ∧ P.Covers w
  def0 : ∀ k ≤ Fintype.card ι, defBlankets (erTs n (Fintype.card ι) k 0)
    (erSw n (Fintype.card ι) 0) (erSw n (Fintype.card ι) 0) (fun _ _ => false) ⊆ G
  defS : ∀ k ≤ Fintype.card ι, ∀ j < n, defBlankets (erTs n (Fintype.card ι) k (j + 1))
    (erTs n (Fintype.card ι) k j) (erSw n (Fintype.card ι) j)
    (if T.erC k j then xor else fun α _ => α) ⊆ G

omit [DecidableEq ι] in
theorem ParityBoard.ERBase.mono {T : ParityBoard n ι}
    {G G' : Finset (Pattern (tseitinERDim n (Fintype.card ι)))} (h : T.ERBase G)
    (hG : G ⊆ G') : T.ERBase G' where
  board u w hw := let ⟨P, hP, hh⟩ := h.board u w hw; ⟨P, hG hP, hh⟩
  def0 k hk := (h.def0 k hk).trans hG
  defS k hk j hj := (h.defS k hk j hj).trans hG

omit [DecidableEq ι] in
/-- The placed system forbids, on the three variables of a constraint, every corner violating
that constraint. -/
theorem ParityBoard.erBoard_board (T : ParityBoard n ι) (u : ι)
    (w : Vertex (tseitinERDim n (Fintype.card ι)))
    (hw : ((w (erSw n (Fintype.card ι) (T.i u).val) ^^
      w (erSw n (Fintype.card ι) (T.j u).val)) ^^
      w (erSw n (Fintype.card ι) (T.k u).val)) = T.charge u) :
    ∃ P ∈ T.erBoard, P.support ⊆ {erSw n (Fintype.card ι) (T.i u).val,
      erSw n (Fintype.card ι) (T.j u).val, erSw n (Fintype.card ι) (T.k u).val} ∧
      P.Covers w := by
  have hv : u ∈ T.violated fun i => w (cubeEmb (le_tseitinERDim n (Fintype.card ι)) i) := by
    simp only [ParityBoard.violated, Finset.mem_filter, Finset.mem_univ, true_and,
      cubeEmb_eq_erSw]
    exact hw
  obtain ⟨B, hB, hBv⟩ := (T.mem_violated_iff _ u).mp hv
  obtain ⟨hi, hj, hk, -⟩ := Blocker.mem_parityClass.mp hB
  refine ⟨B.toPattern.lift _, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
    (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hB⟩)), ?_,
    (Pattern.lift_covers _ _ _).mpr ((B.toPattern_covers_iff _).mpr hBv)⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Pattern.exists_of_mem_support_lift hx
  rw [B.toPattern_support, Blocker.mem_support, hi, hj, hk] at hy
  rw [cubeEmb_eq_erSw]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hy with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem card_insert_le_succ {α : Type*} [DecidableEq α] {s : Finset α} {c : ℕ}
    (h : s.card ≤ c) (a : α) : (insert a s).card ≤ c + 1 :=
  (Finset.card_insert_le a s).trans (Nat.succ_le_succ h)

omit [DecidableEq ι] in
/-- **A sum with nothing in it is zero.** If no variable is counted in the sum of the first `k`
constraints, the run learns `t k j = 0` for each `j` in turn, sixteen lines at a time. -/
theorem ParityBoard.ERBase.zeroChain {T : ParityBoard n ι}
    {G : Finset (Pattern (tseitinERDim n (Fintype.card ι)))} (hB : T.ERBase G) {k : ℕ}
    (hk : k ≤ Fintype.card ι) (hc : ∀ j < n, T.erC k j = false) :
    ∀ j ≤ n, ∃ G', ERReach G 0 ((j + 1) * 16) G' ∧
      Knows G' {erTs n (Fintype.card ι) k j} fun w => !w (erTs n (Fintype.card ι) k j) := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨G', hr, hK⟩ := ERReach.knows G (W' := {erTs n (Fintype.card ι) k 0})
      (W := {erTs n (Fintype.card ι) k 0, erSw n (Fintype.card ι) 0,
        erSw n (Fintype.card ι) 0}) (c := 3)
      (fun w => !w (erTs n (Fintype.card ι) k 0)) (by simp) Finset.card_le_three
      (fun v w h => congrArg (fun x => !x) (h _ (Finset.mem_singleton_self _)))
      (fun w hw => exists_covers_of_defBlankets_subset (hB.def0 k hk) (Finset.Subset.refl _)
        (by simpa using hw))
    exact ⟨G', hr.mono (by norm_num), hK⟩
  | succ j ih =>
    intro hj
    obtain ⟨G₁, hr₁, hK₁⟩ := ih (by omega)
    obtain ⟨G', hr, hK⟩ := ERReach.knows G₁ (W' := {erTs n (Fintype.card ι) k (j + 1)})
      (W := {erTs n (Fintype.card ι) k (j + 1), erTs n (Fintype.card ι) k j,
        erSw n (Fintype.card ι) j}) (c := 3)
      (fun w => !w (erTs n (Fintype.card ι) k (j + 1))) (by simp) Finset.card_le_three
      (fun v w h => congrArg (fun x => !x) (h _ (Finset.mem_singleton_self _)))
      (fun w hw => by
        by_cases h0 : w (erTs n (Fintype.card ι) k j) = true
        · exact hK₁.exists_covers (by simp) (by simp [h0])
        · refine exists_covers_of_defBlankets_subset ((hB.defS k hk j (by omega)).trans
            hr₁.subset) (Finset.Subset.refl _) ?_
          rw [hc j (by omega)]
          simp only [Bool.not_eq_true] at h0
          simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at hw
          simp [h0, hw])
    exact ⟨G', (hr₁.trans hr).mono (by norm_num; omega), hK⟩

/-- **The relation between two neighbouring sums.** `t (k+1) j + t k j` equals the sum of those
variables among `a`, `b`, `c` (the three variables of the constraint number `k`) that come
before `j`. -/
def erRel (n K k j a b c : ℕ) (w : Vertex (tseitinERDim n K)) : Bool :=
  (w (erTs n K (k + 1) j) ^^ w (erTs n K k j)) ==
    (((decide (a < j) && w (erSw n K a)) ^^ (decide (b < j) && w (erSw n K b))) ^^
      (decide (c < j) && w (erSw n K c)))

/-- The five variables of the relation `erRel`. -/
def erRelSet (n K k j a b c : ℕ) : Finset (Fin (tseitinERDim n K)) :=
  {erTs n K (k + 1) j, erTs n K k j, erSw n K a, erSw n K b, erSw n K c}

theorem erRel_local (n K k j a b c : ℕ) (v w : Vertex (tseitinERDim n K))
    (h : ∀ i ∈ erRelSet n K k j a b c, w i = v i) :
    erRel n K k j a b c w = erRel n K k j a b c v := by
  have h1 := h (erTs n K (k + 1) j) (by simp [erRelSet])
  have h2 := h (erTs n K k j) (by simp [erRelSet])
  have h3 := h (erSw n K a) (by simp [erRelSet])
  have h4 := h (erSw n K b) (by simp [erRelSet])
  have h5 := h (erSw n K c) (by simp [erRelSet])
  simp only [erRel, h1, h2, h3, h4, h5]

theorem decide_lt_succ_eq (a j : ℕ) :
    decide (a < j + 1) = (decide (a < j) || decide (j = a)) := by
  by_cases h1 : a < j <;> by_cases h2 : j = a <;> simp [h1, h2] <;> omega

/-- Passing the variable `j` adds it to the sum of the three variables exactly when it is one of
them. -/
theorem erSum_succ {N : ℕ} (w : Vertex N) (x : ℕ → Fin N) {a b c : ℕ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (j : ℕ) :
    (((decide (a < j + 1) && w (x a)) ^^ (decide (b < j + 1) && w (x b))) ^^
      (decide (c < j + 1) && w (x c))) =
    ((((decide (a < j) && w (x a)) ^^ (decide (b < j) && w (x b))) ^^
      (decide (c < j) && w (x c))) ^^ (decide (j = a ∨ j = b ∨ j = c) && w (x j))) := by
  simp only [decide_lt_succ_eq]
  by_cases hja : j = a
  · subst hja
    have hb : ¬ j = b := hab
    have hc : ¬ j = c := hac
    simp only [hb, hc, lt_irrefl, decide_false, decide_true, Bool.or_false, Bool.false_or,
      or_false, Bool.true_and, Bool.false_and]
    generalize w (x j) = p
    generalize (decide (b < j) && w (x b)) = q
    generalize (decide (c < j) && w (x c)) = r
    cases p <;> cases q <;> cases r <;> rfl
  · by_cases hjb : j = b
    · subst hjb
      have hc : ¬ j = c := hbc
      simp only [hja, hc, lt_irrefl, decide_false, decide_true, Bool.or_false, Bool.false_or,
        or_false, false_or, Bool.true_and, Bool.false_and]
      generalize w (x j) = p
      generalize (decide (a < j) && w (x a)) = q
      generalize (decide (c < j) && w (x c)) = r
      cases p <;> cases q <;> cases r <;> rfl
    · by_cases hjc : j = c
      · subst hjc
        simp only [hja, hjb, lt_irrefl, decide_false, decide_true, Bool.or_false,
          Bool.false_or, or_true, Bool.true_and, Bool.false_and]
        generalize w (x j) = p
        generalize (decide (a < j) && w (x a)) = q
        generalize (decide (b < j) && w (x b)) = r
        cases p <;> cases q <;> cases r <;> rfl
      · simp [hja, hjb, hjc]

theorem er_step_bool : ∀ t1 t0 s e x ck t1' t0' : Bool,
    ((t1 ^^ t0) == s) = true →
    t1' = (if (ck ^^ e) = true then xor else fun α _ => α) t1 x →
    t0' = (if ck = true then xor else fun α _ => α) t0 x →
    ((t1' ^^ t0') == (s ^^ (e && x))) = true := by
  decide

theorem er_finish_bool : ∀ t1 t0 xa xb xc p ch : Bool,
    ((t1 ^^ t0) == (((true && xa) ^^ (true && xb)) ^^ (true && xc))) = true →
    (t0 == p) = true → ¬ ((xa ^^ xb) ^^ xc) = ch → (t1 == (p ^^ !ch)) = true := by
  decide

omit [DecidableEq ι] in
/-- **Adding one constraint, variable by variable.** For the constraint number `k`, with variables
`a`, `b`, `c`, the run learns the relation `erRel` between the sums `t (k+1) ·` and `t k ·` at
each position `j` in turn. Each step is a truth-table argument on at most eight variables, so
it costs at most `2 ^ 9 = 512` lines. -/
theorem ParityBoard.ERBase.stepChain {T : ParityBoard n ι}
    {G : Finset (Pattern (tseitinERDim n (Fintype.card ι)))} (hB : T.ERBase G) {k : ℕ}
    (hk : k < Fintype.card ι) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hstep : ∀ j, T.erC (k + 1) j = (T.erC k j ^^ decide (j = a ∨ j = b ∨ j = c))) :
    ∀ j ≤ n, ∃ G', ERReach G 0 ((j + 1) * 512) G' ∧
      Knows G' (erRelSet n (Fintype.card ι) k j a b c)
        (erRel n (Fintype.card ι) k j a b c) := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨G', hr, hK⟩ := ERReach.knows G
      (W' := erRelSet n (Fintype.card ι) k 0 a b c)
      (W := insert (erSw n (Fintype.card ι) 0) (erRelSet n (Fintype.card ι) k 0 a b c))
      (c := 8) (erRel n (Fintype.card ι) k 0 a b c) (Finset.subset_insert _ _)
      ((card_insert_le_succ Finset.card_le_five _).trans (by norm_num))
      (erRel_local n (Fintype.card ι) k 0 a b c)
      (fun w hw => by
        simp only [erRel, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.xor_false,
          beq_eq_false_iff_ne, ne_eq, Bool.not_eq_false] at hw
        by_cases h1 : w (erTs n (Fintype.card ι) (k + 1) 0) = true
        · exact exists_covers_of_defBlankets_subset (hB.def0 (k + 1) hk)
            (by intro i hi
                simp only [erRelSet, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                tauto)
            (by simp [h1])
        · refine exists_covers_of_defBlankets_subset (hB.def0 k hk.le)
            (by intro i hi
                simp only [erRelSet, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                tauto) ?_
          simp only [Bool.not_eq_true] at h1
          rw [h1] at hw
          simpa using hw)
    exact ⟨G', hr.mono (by norm_num), hK⟩
  | succ j ih =>
    intro hj
    obtain ⟨G₁, hr₁, hK₁⟩ := ih (by omega)
    obtain ⟨G', hr, hK⟩ := ERReach.knows G₁
      (W' := erRelSet n (Fintype.card ι) k (j + 1) a b c)
      (W := insert (erTs n (Fintype.card ι) (k + 1) (j + 1))
        (insert (erTs n (Fintype.card ι) k (j + 1))
          (insert (erSw n (Fintype.card ι) j) (erRelSet n (Fintype.card ι) k j a b c))))
      (c := 8) (erRel n (Fintype.card ι) k (j + 1) a b c)
      (by intro i hi
          simp only [erRelSet, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          tauto)
      (card_insert_le_succ (card_insert_le_succ (card_insert_le_succ
        Finset.card_le_five _) _) _)
      (erRel_local n (Fintype.card ι) k (j + 1) a b c)
      (fun w hw => by
        by_cases hR : erRel n (Fintype.card ι) k j a b c w = false
        · exact hK₁.exists_covers
            (by intro i hi
                simp only [Finset.mem_insert]
                tauto) hR
        by_cases hD1 : w (erTs n (Fintype.card ι) (k + 1) (j + 1)) ≠
            (if T.erC (k + 1) j then xor else fun α _ => α)
              (w (erTs n (Fintype.card ι) (k + 1) j)) (w (erSw n (Fintype.card ι) j))
        · exact exists_covers_of_defBlankets_subset
            ((hB.defS (k + 1) hk j (by omega)).trans hr₁.subset)
            (by intro i hi
                simp only [erRelSet, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                tauto) hD1
        by_cases hD0 : w (erTs n (Fintype.card ι) k (j + 1)) ≠
            (if T.erC k j then xor else fun α _ => α)
              (w (erTs n (Fintype.card ι) k j)) (w (erSw n (Fintype.card ι) j))
        · exact exists_covers_of_defBlankets_subset
            ((hB.defS k hk.le j (by omega)).trans hr₁.subset)
            (by intro i hi
                simp only [erRelSet, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                tauto) hD0
        exfalso
        have hR' : erRel n (Fintype.card ι) k j a b c w = true := by simpa using hR
        have hD1' := not_not.mp hD1
        have hD0' := not_not.mp hD0
        rw [hstep j] at hD1'
        unfold erRel at hR' hw
        have key := er_step_bool _ _ _ _ _ _ _ _ hR' hD1' hD0'
        rw [← erSum_succ w (erSw n (Fintype.card ι)) hab hac hbc j] at key
        rw [key] at hw
        exact Bool.noConfusion hw)
    exact ⟨G', (hr₁.trans hr).mono (by norm_num; omega), hK⟩

omit [DecidableEq ι] in
/-- **Adding one constraint: the conclusion.** From the value of the sum of the first `k`
constraints, the relation `erRel` at the end of the row, and the blankets of the constraint
number `k` itself, the run learns the value of the sum of the first `k + 1` constraints, in at
most `64` lines. -/
theorem ParityBoard.ERBase.stepFinish {T : ParityBoard n ι}
    {G : Finset (Pattern (tseitinERDim n (Fintype.card ι)))} (hB : T.ERBase G) {k : ℕ}
    (hk : k < Fintype.card ι)
    (hK₀ : Knows G {erTs n (Fintype.card ι) k n}
      fun w => w (erTs n (Fintype.card ι) k n) == T.erP k)
    (hK₁ : Knows G (erRelSet n (Fintype.card ι) k n
        (T.i ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
        (T.j ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
        (T.k ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val)
      (erRel n (Fintype.card ι) k n
        (T.i ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
        (T.j ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
        (T.k ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val)) :
    ∃ G', ERReach G 0 64 G' ∧ Knows G' {erTs n (Fintype.card ι) (k + 1) n}
      fun w => w (erTs n (Fintype.card ι) (k + 1) n) == T.erP (k + 1) := by
  obtain ⟨G', hr, hK⟩ := ERReach.knows G
    (W' := {erTs n (Fintype.card ι) (k + 1) n})
    (W := erRelSet n (Fintype.card ι) k n
        (T.i ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
        (T.j ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
        (T.k ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val)
    (c := 5) (fun w => w (erTs n (Fintype.card ι) (k + 1) n) == T.erP (k + 1))
    (by simp [erRelSet]) Finset.card_le_five
    (fun v w h => congrArg (fun x => x == T.erP (k + 1)) (h _ (Finset.mem_singleton_self _)))
    (fun w hw => by
      by_cases hR : erRel n (Fintype.card ι) k n
          (T.i ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
          (T.j ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
          (T.k ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val w = false
      · exact hK₁.exists_covers (Finset.Subset.refl _) hR
      by_cases h0 : (w (erTs n (Fintype.card ι) k n) == T.erP k) = false
      · exact hK₀.exists_covers (by simp [erRelSet]) h0
      by_cases hV : ((w (erSw n (Fintype.card ι)
            (T.i ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val) ^^
          w (erSw n (Fintype.card ι) (T.j ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val)) ^^
          w (erSw n (Fintype.card ι) (T.k ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val)) =
          T.charge ((Fintype.equivFin ι).symm ⟨k, hk⟩)
      · obtain ⟨P, hP, hPs, hPc⟩ := hB.board _ w hV
        refine ⟨P, hP, hPs.trans ?_, hPc⟩
        intro i hi
        simp only [erRelSet, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        tauto
      exfalso
      have hR' : erRel n (Fintype.card ι) k n
          (T.i ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
          (T.j ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val
          (T.k ((Fintype.equivFin ι).symm ⟨k, hk⟩)).val w = true := by simpa using hR
      have h0' : (w (erTs n (Fintype.card ι) k n) == T.erP k) = true := by simpa using h0
      simp only [erRel, Fin.is_lt, decide_true] at hR'
      have key := er_finish_bool _ _ _ _ _ _ _ hR' h0' hV
      rw [← T.erP_succ hk] at key
      rw [key] at hw
      exact Bool.noConfusion hw)
  exact ⟨G', hr.mono (by norm_num), hK⟩

omit [DecidableEq ι] in
/-- **Phase two: adding the constraints one by one.** After the constraint number `k` has been
added, the family knows the value of the sum `t k n` of the first `k` constraints: it is the
parity `erP k` those constraints ask for. This is Gaussian elimination's running total, held
in one defined variable. -/
theorem ParityBoard.ERBase.parityChain {T : ParityBoard n ι}
    {G : Finset (Pattern (tseitinERDim n (Fintype.card ι)))} (hB : T.ERBase G) :
    ∀ k ≤ Fintype.card ι, ∃ G', ERReach G 0 (16 * (n + 1) + k * (512 * (n + 1) + 64)) G' ∧
      Knows G' {erTs n (Fintype.card ι) k n}
        fun w => w (erTs n (Fintype.card ι) k n) == T.erP k := by
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨G', hr, hK⟩ := hB.zeroChain hk (fun j _ => T.erC_zero j) n le_rfl
    refine ⟨G', hr.mono (by omega), hK.weaken fun v hv => ?_⟩
    rw [T.erP_zero] at hv
    revert hv
    cases v (erTs n (Fintype.card ι) 0 n) <;> simp
  | succ k ih =>
    intro hk
    obtain ⟨G₁, hr₁, hK₁⟩ := ih (by omega)
    have hB₁ := hB.mono hr₁.subset
    have hk' : k < Fintype.card ι := hk
    obtain ⟨G₂, hr₂, hK₂⟩ := hB₁.stepChain hk'
      (a := (T.i ((Fintype.equivFin ι).symm ⟨k, hk'⟩)).val)
      (b := (T.j ((Fintype.equivFin ι).symm ⟨k, hk'⟩)).val)
      (c := (T.k ((Fintype.equivFin ι).symm ⟨k, hk'⟩)).val)
      (fun h => T.hij _ (Fin.ext h)) (fun h => T.hik _ (Fin.ext h))
      (fun h => T.hjk _ (Fin.ext h)) (fun j => T.erC_succ hk' j) n le_rfl
    obtain ⟨G₃, hr₃, hK₃⟩ := (hB₁.mono hr₂.subset).stepFinish hk' (hK₁.mono hr₂.subset) hK₂
    refine ⟨G₃, ((hr₁.trans hr₂).trans hr₃).mono ?_, hK₃⟩
    have e : (k + 1) * (512 * (n + 1) + 64) =
        k * (512 * (n + 1) + 64) + (512 * (n + 1) + 64) := Nat.succ_mul _ _
    omega

end TseitinER

end Redundancy

/-! ## Symmetries of the cube

A symmetry of the cube renames the variables and flips some of them. Checked redundant steps,
sieve steps, derivations and refutations are transported along symmetries, with the conjugated
witness `CubeSymmetry.conjSubst` and the same number of lines (`SRCheck.map`,
`FamilySieveStep.map`, `RedundancyChecked.map`, `RedundancyRefutes.map`). -/

namespace Redundancy

section CubeSymmetries

variable {n : ℕ}

/-! ### The twist group -/

/-! ### The golden cube -/

/-- A blanket is cut out by the values of any corner under it, on the variables it uses. -/
theorem Pattern.eq_slice_support_of_covers {P : Pattern n} {a : Vertex n} (h : P.Covers a) :
    P = Pattern.slice P.support a := by
  apply Pattern.eq_of_fixed_eq
  ext ⟨i, b⟩
  rw [Pattern.mem_slice_fixed, Pattern.mem_support_iff]
  constructor
  · exact fun hib => ⟨⟨b, hib⟩, h (i, b) hib⟩
  · rintro ⟨⟨c, hc⟩, hab⟩
    have : a i = c := h (i, c) hc
    rw [← hab, this]
    exact hc

/-- A blanket uses as many variables as its width. -/
theorem Pattern.card_support_eq_width (P : Pattern n) : P.support.card = P.width := by
  have h := P.eq_slice_support_of_covers (P.cornerWith_covers fun _ => false)
  conv_rhs => rw [h, Pattern.slice_width]

/-! ### Derivations with redundant blankets transport along twists -/

/-! ### Untwisting to the golden cube -/

/-- Sieve runs can be run one after the other. -/
theorem FamilySieveChecked.append {base : Finset (Pattern n)} {L₁ L₂ : List (Pattern n)}
    (h₁ : FamilySieveChecked base L₁) (h₂ : FamilySieveChecked (base ∪ L₁.toFinset) L₂) :
    FamilySieveChecked base (L₂ ++ L₁) := by
  induction h₂ with
  | nil => simpa using h₁
  | @cons A L _ hstep ih =>
    refine .cons ih ?_
    show FamilySieveStep (base ∪ (L ++ L₁).toFinset) A
    rwa [List.toFinset_append, Finset.union_comm L.toFinset, ← Finset.union_assoc]

/-- A run of extended resolution that defines no variable is a sieve run with the same lines. -/
theorem exists_familySieveChecked_of_erChecked : ∀ (L : List (FaceERStep n))
    (G : Finset (Pattern n)), ERChecked G L → erExtCount L = 0 →
    ∃ L' : List (Pattern n), FamilySieveChecked G L' ∧ G ∪ L'.toFinset = erFamily G L ∧
      L'.length = faceERSize L := by
  intro L
  induction L with
  | nil => exact fun G _ _ => ⟨[], .nil, by simp [erFamily], rfl⟩
  | cons s L ih =>
    intro G hc hk
    cases s with
    | sieve A =>
      obtain ⟨hstep, hrest⟩ := hc
      have hk' : erExtCount L = 0 := by simpa [erExtCount, FaceERStep.exts] using hk
      obtain ⟨L', hL', hfam, hlen⟩ := ih (insert A G) hrest hk'
      have h1 : FamilySieveChecked G [A] := .cons .nil (by
        simp only [List.toFinset_nil, Finset.union_empty]
        exact hstep)
      have hG : G ∪ [A].toFinset = insert A G := by
        simp
      refine ⟨L' ++ [A], h1.append (by rwa [hG]), ?_, ?_⟩
      · rw [List.toFinset_append, Finset.union_comm L'.toFinset, ← Finset.union_assoc, hG, hfam]
        rfl
      · simp [faceERSize, FaceERStep.lines, hlen, Nat.add_comm]
    | extend z a b g =>
      simp [erExtCount, FaceERStep.exts] at hk

/-! ### The move count -/

/-! ### Hall extraction: a hole of the extended system is a hole of the original -/

end CubeSymmetries

section ImpliedBlankets

/-- An implied blanket passes the check of a redundant blanket with any witness. -/
theorem UnitRefutable.superset {n : ℕ} {F : Finset (Pattern n)} {s t : Finset (Fin n × Bool)}
    (h : UnitRefutable F s) (hst : s ⊆ t) : UnitRefutable F t := by
  induction h generalizing t with
  | conflict hB hsub => exact .conflict hB (hsub.trans hst)
  | clash i ht hf => exact .clash i (hst ht) (hst hf)
  | unit i b hB hsub _ ih =>
    exact .unit i b hB (hsub.trans (Finset.insert_subset_insert _ hst))
      (ih (Finset.insert_subset_insert _ hst))

/-- **An implied blanket is a redundant blanket for every twist.** If unit propagation refutes
the face `C`, then `C` passes the check with any substitution as witness. On a system with no
hole every blanket is implied semantically; the witness matters for the *length* of the
derivation, since it replaces a long sieve derivation of `C` by one line. -/
theorem srCheck_of_unitRefutable {n : ℕ} {F : Finset (Pattern n)} {C : Pattern n}
    (h : UnitRefutable F C.fixed) (σ : LitSubst n) : SRCheck F C σ :=
  fun _ _ => Or.inr (h.superset Finset.subset_union_left)

end ImpliedBlankets

end Redundancy

/-! ## What the untwisting game teaches: shapes of optimal play and where it must grow

The untwisting game : start from a system of blankets, add one blanket
per line, each one legal (a sieve step, a RUP line refuted by unit propagation, or a redundant
blanket whose witness moves every corner it covers to a corner that stays open), until the
system contains a golden cube (eight blankets on three variables), or until unit propagation
refutes. Exhaustive searches at `n ≤ 7` (computational; `scripts/untwist`, not part of the
proof) found three things: optimal play is always *one WLOG unit justified by flipping one
variable, then one RUP unit, then unit propagation*; reaching a golden cube costs exactly the
missing golden blankets, because each of them is a RUP line; and on the Tseitin formula of `K₄`
SR needs half the lines of RUP. This section proves what can be proved of these shapes, and
proves where the game must grow.

**What is proved.**

Contents: runs inside a face; size–width; RUP play is the sieve; the
single-flip witness and extended resolution; exact distance; the two-line shape;
Tseitin; constant untwisting; lessons. -/

namespace Redundancy

section UntwistLessons

variable {n : ℕ}

/-! ### Runs inside a face, and restriction to a half -/

/-! ### Ben-Sasson–Wigderson size–width for the sieve that reuses lines -/

theorem Pattern.width_assign {Q : Pattern n} {x : Fin n} (c : Bool) (hfree : Q.Free x) :
    (Q.assign x c hfree).width = Q.width + 1 := by
  unfold Pattern.width Pattern.assign
  refine Finset.card_insert_of_notMem fun h => ?_
  cases c
  · exact hfree.2 h
  · exact hfree.1 h

/-! Back and forth between the sieve, narrow sieves and runs inside a face. -/

/-! ### RUP-only play is the sieve -/

theorem Pattern.covers_of_fixed_subset_insert {A B : Pattern n} {s : Finset (Fin n × Bool)}
    {i : Fin n} {β : Bool} (hB : B.fixed ⊆ insert (i, β) s) (hs : s ⊆ A.fixed) {v : Vertex n}
    (hv : A.Covers v) (hvi : v i = β) : B.Covers v := by
  intro ib hib
  rcases Finset.mem_insert.mp (hB hib) with rfl | h
  · exact hvi
  · exact hv ib (hs h)

/-- **A RUP line is a short input derivation of the sieve.** If unit propagation refutes `s`,
every face `A` fixing `s` is written down by at most `n + 1 − width A` sieve lines: one merge
for each unit that sets a new variable, and one line at the conflict. -/
theorem UnitRefutable.exists_familySieveChecked {G : Finset (Pattern n)}
    {s : Finset (Fin n × Bool)} (h : UnitRefutable G s) :
    ∀ A : Pattern n, s ⊆ A.fixed → ∃ L : List (Pattern n), FamilySieveChecked G L ∧
      A ∈ G ∪ L.toFinset ∧ L.length + A.width ≤ n + 1 := by
  induction h with
  | @conflict s B hB hsub =>
    intro A hA
    refine ⟨[A], .cons .nil (Or.inl ⟨B, by simp [hB], hsub.trans hA⟩), by simp, ?_⟩
    have := A.width_le
    simp only [List.length_singleton]
    omega
  | clash i ht hf =>
    intro A hA
    exact absurd ⟨hA ht, hA hf⟩ (A.consistent i)
  | @unit s B i b hB hsub _ ih =>
    intro A hA
    by_cases h1 : (i, b) ∈ A.fixed
    · refine ⟨[A], .cons .nil (Or.inl ⟨B, by simp [hB],
        hsub.trans (Finset.insert_subset h1 hA)⟩), by simp, ?_⟩
      have := A.width_le
      simp only [List.length_singleton]
      omega
    by_cases h2 : (i, !b) ∈ A.fixed
    · exact ih A (Finset.insert_subset h2 hA)
    have hfree : A.Free i := by
      cases b
      · exact ⟨h2, h1⟩
      · exact ⟨h1, h2⟩
    obtain ⟨L0, hL0, hmem0, hlen0⟩ := ih (A.assign i (!b) hfree)
      (Finset.insert_subset_insert _ hA)
    rw [Pattern.width_assign _ hfree] at hlen0
    have hBm : B ∈ G ∪ L0.toFinset := Finset.mem_union_left _ hB
    have hcB := fun v (hv : A.Covers v) (hvi : v i = b) =>
      Pattern.covers_of_fixed_subset_insert hsub hA hv hvi
    have hcA := fun v (hv : A.Covers v) (hvi : v i = !b) =>
      (A.assign_covers_iff i (!b) hfree v).mpr ⟨hv, hvi⟩
    have hstep : FamilySieveStep (G ∪ L0.toFinset) A := by
      cases b
      · exact Or.inr ⟨i, B, hBm, _, hmem0, fun v hv => hcB v hv.1 hv.2,
          fun v hv => hcA v hv.1 hv.2⟩
      · exact Or.inr ⟨i, _, hmem0, B, hBm, fun v hv => hcA v hv.1 hv.2,
          fun v hv => hcB v hv.1 hv.2⟩
    refine ⟨A :: L0, .cons hL0 hstep, by simp, ?_⟩
    simp only [List.length_cons]
    omega

/-! ### The single-flip witness, and extended resolution as SR lines -/

/-! ### Exact distance when the golden blankets are cheap -/

/-! ### The two-line shape: a WLOG flip, a RUP unit, then unit propagation -/

end UntwistLessons

section UntwistConstant

/-! ### Constant untwisting -/

theorem Pattern.lift_cubeEmb_refl {n : ℕ} (P : Pattern n) : P.lift (cubeEmb le_rfl) = P := by
  obtain ⟨f, hf⟩ := P
  simp only [Pattern.lift, cubeEmb, Pattern.mk.injEq]
  ext ib
  simp

end UntwistConstant

/-! ### Lessons

**What the untwisting game teaches, in plain words; proved and computational kept apart.**

* **Flat counts at small `n`, because unit propagation is strong.** *Computational*: the
  counts are flat (two lines to refute; to reach golden, exactly the missing golden blankets).
  *Proved*: when every missing golden blanket on a best triple is RUP, the distance is exactly
  the lower bound `8 − |F ∩ golden|` . Small systems
  are flat because unit propagation already sees almost everything there. -/

end Redundancy

/-! ## Three more systems: ordering, mod-3 counting, mod-`m` Tseitin

**In plain terms.** Three classic systems, each refuted by something short, and each placed
against the lower bounds, .

  turns this into `k + 2` sieve lines per blanket (`gtLevel`). Totality is never used.

* Exponential resolution lower bounds for `Count₃(n)`, `3 ∤ n` (by the width method of
  Ben-Sasson–Wigderson 2001; for bounded-depth Frege, Ajtai 1990 and
  Beame–Impagliazzo–Krajíček–Pitassi–Pudlák 1994).
* Polynomial calculus over a field of characteristic `≠ 3` needs degree `Ω(n)` on `Count₃(n)`
  (Buss–Grigoriev–Impagliazzo–Pitassi 1999). Likewise Tseitin mod `p` on expanders needs
  linear degree over characteristic `≠ p` (Buss–Grigoriev–Impagliazzo–Pitassi 2001,
  Alekhnovich–Razborov 2001).
* `GT(n)`: polynomial-size resolution (Stålmarck 1996; proved here for the sieve), but tree-like
  resolution needs size `2^{Ω(n)}` (Bonet–Galesi 2001). So `GT` separates tree-like from DAG
  resolution.

**Placement in the `NP` vs `coNP` picture.** All three systems are easy for strong systems.
`GT` has polynomial resolution proofs. `Count_p` and Tseitin mod `m` have polynomial Frege
proofs, and so polynomial extended resolution proofs (; cited). For Tseitin mod 2 the file
proves a polynomial untwisting with helper variables,
`ParityBoard.IsTseitin.untwistDistance_erBoard_le` . None of them is a candidate for
an extended resolution or SR lower bound, the kind of bound would need. What they do
is separate the weak systems. `GT` separates tree-like from DAG resolution: the tree-like
lower bound of does not transfer to the line-reusing sieve. `Count₃` and mod-6 Tseitin
separate resolution and `GF(2)` algebra from `GF(3)` algebra, as separates the sieve
from `GF(2)`.

Contents: the ordering system and Stålmarck's refutation; constant multipliers and
CRT; the counting system; Tseitin with labels in `ℤ/m`; mod 5 and mod 7 on the
Petersen graph. -/

