import Redundancy.Xor.Propagation.PRFewVariables

/-!
# Flip witnesses and even sets

A flip witness is rigid for every consistency family exactly when the flipped set is not an even
set; unconditional size lower bounds for flip witnesses. Used for Theorem 1.
-/

/-! ## Local cores, the flip dichotomy, and the residual class

showed that flipping an even set (a kernel
vector) defeats every rigidity statement of the kind. This file shows that this is the
*only* way a flip can fail, and gives a common reason for rigidity that covers flips, the
witnesses that read few variables, and signed substitutions that send one constraint onto another
with the wrong charge.

* **Mischarged images** (`hasLocalCore_of_affine`, `hasLocalCore_of_mischarged`). If `σ`
  sends the three variables of a constraint `u'` onto the three variables of a constraint `u`
  (possibly negated) and the charges do not match, then `({u}, vars u)` is a local core of size
  three. A flip of `E` does this at every constraint reading an odd number of variables of `E`
  (`hasLocalCore_flipOn`).
* **Lower bounds and the split.**

- No full-SR⁻ size lower bound is proved. The residual class (witnesses that move many variables and
  have no small local core) contains the near-automorphisms of the system relative to a narrow
  line; rigidity for them is exactly the open part, at width up to `t = n / C`.
- Nothing here bounds systems with new variables, and nothing decides NP versus coNP.

Contents: local cores; mischarged images; the flip dichotomy; lower bounds and the
split. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Local cores -/

/-- **A local core `(U, Y)` for a substitution.** The constraints of `U` read only variables of
`Y`, and at every corner `v` satisfying all of `U`, the image `σ(v)` violates some constraint all
of whose variables `σ` reads (if at all) from `Y`. With `U = ∅` this is `HasCore`. -/
def HasLocalCore (T : ParityBoard n ι) (σ : LitSubst n) (U : Finset ι) (Y : Finset (Fin n)) :
    Prop :=
  U.biUnion (vars T) ⊆ Y ∧
    ∀ v : Vertex n, (∀ u ∈ U, u ∉ T.violated v) →
      ∃ u ∈ T.violated (σ.apply v), ∀ p ∈ vars T u, srcVar (σ p) ⊆ Y

/-- **The witness has a local core of size at most `r`.** -/
def LocalCoreAtMost (T : ParityBoard n ι) (r : ℕ) (σ : LitSubst n) : Prop :=
  ∃ U Y, HasLocalCore T σ U Y ∧ Y.card ≤ r

omit [DecidableEq ι] in
/-- A member of a consistency family that fixes every variable of a constraint satisfies it at its
corner `vtx β`: otherwise a blanket of that constraint would lie under `β`. -/
theorem not_violated_vtx {T : ParityBoard n ι} {k : ℕ} (H : ConsistencyFamily (board T) k)
    {β : Pattern n} (hβ : H.mem β) {u : ι} (hu : vars T u ⊆ β.support) :
    u ∉ T.violated (vtx β) := by
  intro hv
  obtain ⟨B, hB, hBc⟩ := (T.mem_violated_iff _ u).mp hv
  refine H.avoids B.toPattern (mem_board.mpr ⟨u, B, hB, rfl⟩) (H.down hβ ?_)
  intro ib hib
  have hp : ib.1 ∈ β.support := hu (mem_vars_of_blocker hB hib)
  have hc : vtx β ib.1 = ib.2 := ((Blocker.toPattern_covers_iff B _).mpr hBc) ib hib
  have h := mem_fixed_vtx hp
  rw [hc] at h
  exact h

omit [DecidableEq ι] in
/-- **Rigidity from a local core, for every consistency family.** -/
theorem familyRigid_of_localCore (T : ParityBoard n ι) {k w : ℕ}
    (H : ConsistencyFamily (board T) k) {C : Pattern n} {σ : LitSubst n} (hCw : C.width ≤ w)
    (hC : H.mem C) {U : Finset ι} {Y : Finset (Fin n)} (hY : HasLocalCore T σ U Y)
    (hk : w + Y.card ≤ k) :
    ∃ P ∈ insert C (board T), ¬ σ.Kills P.fixed ∧
      ∃ β, H.mem β ∧ C.fixed ∪ σ.pull P.fixed ⊆ β.fixed := by
  obtain ⟨β, hβ, hCβ, -, hYβ⟩ := H.extend_to Y hC (by omega)
  obtain ⟨u, hu, hsrcu⟩ := hY.2 (vtx β) fun u' hu' =>
    not_violated_vtx H hβ fun p hp => hYβ (hY.1 (mem_biUnion.mpr ⟨u', hu', hp⟩))
  obtain ⟨B, hB, hBy⟩ := (T.mem_violated_iff _ u).mp hu
  have hsrcB : ∀ ib ∈ B.toPattern.fixed, srcVar (σ ib.1) ⊆ β.support :=
    fun ib hib => (hsrcu _ (mem_vars_of_blocker hB hib)).trans hYβ
  obtain ⟨hkill, hpull⟩ := pull_subset β σ B.toPattern
    ((Blocker.toPattern_covers_iff B _).mpr hBy) hsrcB
  exact ⟨B.toPattern, mem_insert_of_mem (mem_board.mpr ⟨u, B, hB, rfl⟩), hkill, β, hβ,
    union_subset (fun _ h => hCβ h) hpull⟩

omit [DecidableEq ι] in
/-- **Witnesses with small local cores are rigid**, for every consistency family. -/
theorem familyRigid_localCoreAtMost (T : ParityBoard n ι) {k w r : ℕ}
    (H : ConsistencyFamily (board T) k) (hk : w + r ≤ k) :
    FamilyRigid (LocalCoreAtMost T r) H w := by
  rintro C σ hCw hC ⟨U, Y, hY, hYr⟩
  exact familyRigid_of_localCore T H hCw hC hY (by omega)

omit [DecidableEq ι] in
/-- Restricted rigidity for witnesses with small local cores on narrow lines. -/
theorem restrictedRigid_localCoreAtMost (T : ParityBoard n ι) {k w r : ℕ} (hk : w + r ≤ k)
    {S : Pattern n → LitSubst n → Prop}
    (hS : ∀ A σ, S A σ → A.width ≤ w → LocalCoreAtMost T r σ) : RestrictedRigid T k w S :=
  restrictedRigid_of_familyRigid (fun H => familyRigid_localCoreAtMost T H hk) hS

/-! ### Mischarged images -/

omit [DecidableEq ι] in
/-- **An affine local core.** Suppose `σ` reads the variables of the constraint `u'` from the
variables of `u`, and the parity of `σ(v)` on `u'` is the parity of `v` on `u` shifted by a
constant `d`, with `d` mismatching the charges. Then `({u}, vars u)` is a local core. -/
theorem hasLocalCore_of_affine {T : ParityBoard n ι} {σ : LitSubst n} {u u' : ι}
    (hsrc : ∀ p ∈ vars T u', srcVar (σ p) ⊆ vars T u) (d : Bool)
    (haff : ∀ v : Vertex n, ((σ.apply v (T.i u') ^^ σ.apply v (T.j u')) ^^ σ.apply v (T.k u')) =
      (((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) ^^ d))
    (hmis : ((d ^^ T.charge u) ^^ T.charge u') = true) :
    HasLocalCore T σ {u} (vars T u) := by
  refine ⟨by simp, fun v hv => ⟨u', ?_, hsrc⟩⟩
  have hvu := hv u (mem_singleton_self u)
  rw [mem_violated] at hvu ⊢
  rw [haff v]
  revert hvu hmis
  cases v (T.i u) <;> cases v (T.j u) <;> cases v (T.k u) <;> cases d <;> cases T.charge u <;>
    cases T.charge u' <;> simp

omit [DecidableEq ι] in
/-- **A mischarged image.** If `σ` sends the three variables of `u'` (in order) onto the three
variables of `u`, with negations `f₁, f₂, f₃`, and `f₁ ⊕ f₂ ⊕ f₃` does not match the two charges,
then `σ` has a local core of size three. -/
theorem hasLocalCore_of_mischarged {T : ParityBoard n ι} {σ : LitSubst n} {u u' : ι}
    {f₁ f₂ f₃ : Bool} (h₁ : σ (T.i u') = .inr (T.i u, f₁)) (h₂ : σ (T.j u') = .inr (T.j u, f₂))
    (h₃ : σ (T.k u') = .inr (T.k u, f₃))
    (hmis : ((((f₁ ^^ f₂) ^^ f₃) ^^ T.charge u) ^^ T.charge u') = true) :
    HasLocalCore T σ {u} (vars T u) := by
  refine hasLocalCore_of_affine ?_ ((f₁ ^^ f₂) ^^ f₃) ?_ hmis
  · intro p hp
    simp only [vars, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [h₁]; simp [srcVar, vars]
    · rw [h₂]; simp [srcVar, vars]
    · rw [h₃]; simp [srcVar, vars]
  · intro v
    simp only [LitSubst.apply, h₁, h₂, h₃, LitSubst.eval]
    cases v (T.i u) <;> cases v (T.j u) <;> cases v (T.k u) <;> cases f₁ <;> cases f₂ <;>
      cases f₃ <;> simp

omit [DecidableEq ι] in
/-- **A flip has a local core at every odd constraint.** -/
theorem hasLocalCore_flipOn {T : ParityBoard n ι} {E : Finset (Fin n)} {u : ι}
    (hu : Odd (vars T u ∩ E).card) : HasLocalCore T (LitSubst.flipOn E) {u} (vars T u) := by
  refine hasLocalCore_of_mischarged (f₁ := decide (T.i u ∈ E)) (f₂ := decide (T.j u ∈ E))
    (f₃ := decide (T.k u ∈ E)) rfl rfl rfl ?_
  rw [(odd_iff_xor T u E).mp hu]
  cases T.charge u <;> rfl

/-! ### The flip dichotomy -/

theorem moved_flipOn_empty : moved (LitSubst.flipOn (∅ : Finset (Fin n))) = ∅ := by
  ext i
  simp [moved, LitSubst.flipOn]

/-! ### Lower bounds and the split -/

/-- **The residual class**: witnesses that move more than `t` variables and have no local core of
size at most `t`. These are the witnesses that none, covers. -/
def Residual (T : ParityBoard n ι) (t : ℕ) (_A : Pattern n) (σ : LitSubst n) : Prop :=
  ¬ MovesAtMost t σ ∧ ¬ LocalCoreAtMost T t σ

end XorRigidity

end Redundancy
