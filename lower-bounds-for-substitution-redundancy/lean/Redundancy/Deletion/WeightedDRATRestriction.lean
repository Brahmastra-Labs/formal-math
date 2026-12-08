import Redundancy.Models.Regular.RegularOtherSystems
import Redundancy.Deletion.DRATRepairDegree
import Redundancy.Xor.FixedValues
import Redundancy.OtherSystems.DegreeCoverPoints
import Redundancy.Foundations.ExtensionDepth
import Redundancy.Cnf.MapBound.CoveredHeavy

/-!
# Restrictions of Res(PC) refutations on a set of variables

Lower bounds for `Res(PC_r)` refutations survive the restriction of a set `U` of variables,
with a loss of `|U|` in the degree; and the replay of DRAT⁻ lines as `Res(PC)` lines. Used for
Proposition 14.
-/

namespace Redundancy

namespace DRATNonlin

open Finset HelperDepth DeletionLemmas DeletionLowerBound LocalER XorExpansion Counting Cnf
    NearAutomorphism XorRigidity

variable {n : ℕ} {K : Type*} [Field K]

theorem DegLE.sub {d : ℕ} {f g : Vertex n → K} (hf : DegLE K d f) (hg : DegLE K d g) :
    DegLE K d (f - g) := Submodule.sub_mem _ hf hg

/-- **The coordinates of `Φ` have degree `≤ d` over `K`.** -/
def CoordDeg (K : Type*) [Field K] (d : ℕ) (Φ : Vertex n → Vertex n) : Prop :=
  ∀ i, DegLE K d (fun v => if Φ v i = true then (1 : K) else 0)

/-- **The flip of a RAT line** `A` on `x := c`: inside the face `A` the switch `x` is set to
`c`. -/
def flipAt (A : Pattern n) (x : Fin n) (c : Bool) (v : Vertex n) : Vertex n :=
  if A.Covers v then Function.update v x c else v

end DRATNonlin

end Redundancy

namespace Redundancy

namespace DRATDeg

open Finset SolverCertificates DRATNonlin Cnf Counting DegreeSize

variable {n : ℕ}

theorem litF_eq_zero_iff (Φ : Vertex n → Vertex n) (ib : Fin n × Bool) (v : Vertex n) :
    litF Φ ib v = 0 ↔ Φ v ib.1 = ib.2 := by
  unfold litF bitVal
  cases Φ v ib.1 <;> cases ib.2 <;> decide

theorem litF_mem_litL {Φ : Vertex n → Vertex n} {s : Finset (Fin n × Bool)}
    {ib : Fin n × Bool} (h : ib ∈ s) : litF Φ ib ∈ litL Φ s :=
  mem_litL.mpr ⟨ib, h, rfl⟩

theorem litL_empty (Φ : Vertex n → Vertex n) : litL Φ ∅ = [] := by
  simp [litL]

theorem sol_litL (Φ : Vertex n → Vertex n) (s : Finset (Fin n × Bool)) (v : Vertex n) :
    (litL Φ s).Sol v ↔ ∀ ib ∈ s, Φ v ib.1 = ib.2 := by
  constructor
  · intro h ib hib
    exact (litF_eq_zero_iff Φ ib v).mp (h _ (litF_mem_litL hib))
  · intro h g hg
    obtain ⟨ib, hib, rfl⟩ := mem_litL.mp hg
    exact (litF_eq_zero_iff Φ ib v).mpr (h ib hib)

theorem degLE_bitVal_coord {d : ℕ} {Φ : Vertex n → Vertex n} (hΦ : CoordDeg (ZMod 2) d Φ)
    (i : Fin n) : DegLE (ZMod 2) d (fun v => bitVal (Φ v i)) := hΦ i

theorem degLE_litF {d : ℕ} {Φ : Vertex n → Vertex n} (hΦ : CoordDeg (ZMod 2) d Φ)
    (ib : Fin n × Bool) : DegLE (ZMod 2) d (litF Φ ib) := by
  have e : litF Φ ib = (fun v => bitVal (Φ v ib.1)) + bitVal ib.2 • (1 : Vertex n → ZMod 2) := by
    funext v
    simp [litF]
  rw [e]
  exact (degLE_bitVal_coord hΦ ib.1).add ((degLE_one d).smul _)

theorem degLE_litL {d : ℕ} {Φ : Vertex n → Vertex n} (hΦ : CoordDeg (ZMod 2) d Φ)
    (s : Finset (Fin n × Bool)) : ∀ g ∈ litL Φ s, DegLE (ZMod 2) d g := by
  intro g hg
  obtain ⟨ib, -, rfl⟩ := mem_litL.mp hg
  exact degLE_litF hΦ ib

theorem litF_not (Φ : Vertex n → Vertex n) (i : Fin n) (b : Bool) :
    litF Φ (i, b) = 1 + litF Φ (i, !b) := by
  funext v
  simp only [litF, Pi.add_apply, Pi.one_apply]
  exact zmod2_bit_not _ b

theorem one_eq_litF_add (Φ : Vertex n → Vertex n) (i : Fin n) :
    (1 : Vertex n → ZMod 2) = litF Φ (i, true) + litF Φ (i, false) := by
  rw [litF_not Φ i true]
  simp only [Bool.not_true]
  linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self (litF Φ (i, false))

section Build

variable {d E : ℕ} {F : Finset (Pattern n)}

theorem _root_.Redundancy.DegreeSize.PChecked.null {L : List (PLine n)} (hL : PChecked d E F L)
    {A : PLine n}
    (h1 : (1 : Vertex n → ZMod 2) ∈ errSpan A E) (hA : ∀ g ∈ A, DegLE (ZMod 2) d g) :
    PChecked d E F (A :: L) :=
  .cons hA (Or.inr (Or.inl h1)) hL

/-- Weakening by inclusion of literals. -/
theorem _root_.Redundancy.DegreeSize.PChecked.weak_sub {L : List (PLine n)} (hL : PChecked d E F L)
    {Φ : Vertex n → Vertex n} (hΦ : CoordDeg (ZMod 2) d Φ) {s t : Finset (Fin n × Bool)}
    (hs : litL Φ s ∈ L) (hst : s ⊆ t) : PChecked d E F (litL Φ t :: L) := by
  refine hL.weak hs (fun g hg => ?_) (degLE_litL hΦ t)
  obtain ⟨ib, hib, rfl⟩ := mem_litL.mp hg
  exact mem_errSpan_of_mem E (litF_mem_litL (hst hib))

theorem errSpan_le_of_span {G N : PLine n} {m m' : ℕ} (hmm : m ≤ m')
    (h : ∀ g ∈ G, g ∈ Submodule.span (ZMod 2) {x | x ∈ N}) : errSpan G m ≤ errSpan N m' :=
  Submodule.span_le.2 fun x hx => by
    obtain ⟨g, hg, U, hU, rfl⟩ := hx
    exact mul_mem_errSpan (hU.mono hmm) (h g hg)

end Build

/-- **A RUP check is at most `n + 1` lines**: a unit on a switch already set costs nothing. -/
theorem rup_replay {d E : ℕ} {F G : Finset (Pattern n)} {Φ : Vertex n → Vertex n}
    (hΦ : CoordDeg (ZMod 2) d Φ) {L : List (PLine n)} (hL : PChecked d E F L)
    (hG : ∀ P ∈ G, litL Φ P.fixed ∈ L) {s : Finset (Fin n × Bool)} (h : UnitRefutable G s) :
    ∃ L' : List (PLine n), PChecked d E F (L' ++ L) ∧
      L'.length + (s.image Prod.fst).card ≤ n + 1 ∧ litL Φ s ∈ L' ++ L := by
  have hcard : ∀ s : Finset (Fin n × Bool), (s.image Prod.fst).card ≤ n := fun s => by
    simpa using Finset.card_le_univ (s.image Prod.fst)
  induction h with
  | @conflict s B hB hsub =>
    refine ⟨[litL Φ s], hL.weak_sub hΦ (hG B hB) hsub, ?_, by simp⟩
    have := hcard s
    simp only [List.length_singleton]
    omega
  | @clash s i ht hf =>
    refine ⟨[litL Φ s], hL.null ?_ (degLE_litL hΦ s), ?_, by simp⟩
    · rw [one_eq_litF_add Φ i]
      exact Submodule.add_mem _ (mem_errSpan_of_mem E (litF_mem_litL ht))
        (mem_errSpan_of_mem E (litF_mem_litL hf))
    · have := hcard s
      simp only [List.length_singleton]
      omega
  | @unit s B i b hB hsub _ ih =>
    by_cases h1 : (i, !b) ∈ s
    · rw [Finset.insert_eq_of_mem h1] at ih
      exact ih
    by_cases h2 : (i, b) ∈ s
    · rw [Finset.insert_eq_of_mem h2] at hsub
      refine ⟨[litL Φ s], hL.weak_sub hΦ (hG B hB) hsub, ?_, by simp⟩
      have := hcard s
      simp only [List.length_singleton]
      omega
    obtain ⟨L1, hc1, hlen, hmem⟩ := ih
    have hi : i ∉ s.image Prod.fst := by
      intro hm
      obtain ⟨⟨j, c⟩, hjc, hji⟩ := Finset.mem_image.mp hm
      simp only at hji
      subst hji
      cases c <;> cases b <;> simp_all
    have himg : ((insert (i, !b) s).image Prod.fst).card = (s.image Prod.fst).card + 1 := by
      rw [Finset.image_insert, Finset.card_insert_of_notMem hi]
    have hres : PChecked d E F (litL Φ s :: (L1 ++ L)) := by
      refine hc1.res (u := litF Φ (i, !b)) (degLE_litF hΦ _) hmem
        (List.mem_append_right _ (hG B hB)) (fun g hg => ?_) (fun g hg => ?_) (degLE_litL hΦ s)
      · obtain ⟨jb, hjb, rfl⟩ := mem_litL.mp hg
        rcases Finset.mem_insert.mp hjb with rfl | hjb
        · exact Or.inl rfl
        · exact Or.inr (litF_mem_litL hjb)
      · obtain ⟨jb, hjb, rfl⟩ := mem_litL.mp hg
        rcases Finset.mem_insert.mp (hsub hjb) with rfl | hjb'
        · exact Or.inl (litF_not Φ i b)
        · exact Or.inr (litF_mem_litL hjb')
    refine ⟨litL Φ s :: L1, hres, ?_, by simp⟩
    simp only [List.length_cons]
    omega

/-- **A sieve step is at most one line.** -/
theorem sieve_replay {d E : ℕ} {F G : Finset (Pattern n)} {Φ : Vertex n → Vertex n}
    (hΦ : CoordDeg (ZMod 2) d Φ) {L : List (PLine n)} (hL : PChecked d E F L)
    (hG : ∀ P ∈ G, litL Φ P.fixed ∈ L) {A : Pattern n} (h : FamilySieveStep G A) :
    ∃ L' : List (PLine n), PChecked d E F (L' ++ L) ∧ L'.length ≤ 1 ∧
      litL Φ A.fixed ∈ L' ++ L := by
  rcases h with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · exact ⟨[litL Φ A.fixed], hL.weak_sub hΦ (hG P hP) hle, by simp, by simp⟩
  by_cases ht : (i, true) ∈ A.fixed
  · have hle : P1.Le A := XorExpansion.le_of_covers fun v hv => h1 v ⟨hv, hv _ ht⟩
    exact ⟨[litL Φ A.fixed], hL.weak_sub hΦ (hG P1 hP1) hle, by simp, by simp⟩
  by_cases hf : (i, false) ∈ A.fixed
  · have hle : P0.Le A := XorExpansion.le_of_covers fun v hv => h0 v ⟨hv, hv _ hf⟩
    exact ⟨[litL Φ A.fixed], hL.weak_sub hΦ (hG P0 hP0) hle, by simp, by simp⟩
  have hfree : A.Free i := ⟨ht, hf⟩
  have hle0 : P0.Le (A.assign i false hfree) := XorExpansion.le_of_covers fun v hv =>
    h0 v ⟨fun ib hib => hv ib (Finset.mem_insert_of_mem hib),
      hv _ (Finset.mem_insert_self _ _)⟩
  have hle1 : P1.Le (A.assign i true hfree) := XorExpansion.le_of_covers fun v hv =>
    h1 v ⟨fun ib hib => hv ib (Finset.mem_insert_of_mem hib),
      hv _ (Finset.mem_insert_self _ _)⟩
  refine ⟨[litL Φ A.fixed], ?_, by simp, by simp⟩
  refine hL.res (u := litF Φ (i, false)) (degLE_litF hΦ _) (hG P0 hP0) (hG P1 hP1)
    (fun g hg => ?_) (fun g hg => ?_) (degLE_litL hΦ _)
  · obtain ⟨jb, hjb, rfl⟩ := mem_litL.mp hg
    rcases Finset.mem_insert.mp (hle0 hjb) with rfl | hjb'
    · exact Or.inl rfl
    · exact Or.inr (litF_mem_litL hjb')
  · obtain ⟨jb, hjb, rfl⟩ := mem_litL.mp hg
    rcases Finset.mem_insert.mp (hle1 hjb) with rfl | hjb'
    · exact Or.inl (litF_not Φ i true)
    · exact Or.inr (litF_mem_litL hjb')

/-- **The firing certificate**: `1 + [Φ ∈ A]` is in the degree-`e` ideal of the literals of `A`
read through `Φ` ("`Φ ∈ A` implies the flip fired", provable in degree `e`). -/
def FireCert (e : ℕ) (Φ : Vertex n → Vertex n) (A : Pattern n) : Prop :=
  (fun v => if A.Covers (Φ v) then (0 : ZMod 2) else 1) ∈ errSpan (litL Φ A.fixed) e

/-- "The flip fired": `Φ_x + Φ'_x`. -/
def firedF (Φ Φ' : Vertex n → Vertex n) (x : Fin n) : Vertex n → ZMod 2 :=
  fun v => bitVal (Φ v x) + bitVal (Φ' v x)

section RAT

variable {Φ : Vertex n → Vertex n} {A : Pattern n} {x : Fin n} {c : Bool}

theorem flipAt_ne (v : Vertex n) {i : Fin n} (hi : i ≠ x) : flipAt A x c (Φ v) i = Φ v i := by
  unfold flipAt
  split_ifs
  · exact Function.update_of_ne hi _ _
  · rfl

theorem zmod2_bit_ne : ∀ c : Bool, bitVal (!c) + bitVal c = 1 := by decide

theorem firedF_apply (hx : (x, !c) ∈ A.fixed) (v : Vertex n) :
    firedF Φ (flipAt A x c ∘ Φ) x v = if A.Covers (Φ v) then 1 else 0 := by
  unfold firedF
  simp only [Function.comp_apply]
  by_cases hA : A.Covers (Φ v)
  · have hxv : Φ v x = !c := hA _ hx
    rw [if_pos hA]
    unfold flipAt
    rw [if_pos hA, Function.update_self, hxv]
    exact zmod2_bit_ne c
  · rw [if_neg hA]
    unfold flipAt
    rw [if_neg hA]
    exact XorRigidity.zmod2_add_self _

theorem degLE_firedF {d : ℕ} {Φ Φ' : Vertex n → Vertex n} (hΦ : CoordDeg (ZMod 2) d Φ)
    (hΦ' : CoordDeg (ZMod 2) d Φ') (x : Fin n) : DegLE (ZMod 2) d (firedF Φ Φ' x) :=
  (degLE_bitVal_coord hΦ x).add (degLE_bitVal_coord hΦ' x)

theorem zmod2_split3 : ∀ a b c : ZMod 2, a + c = a + b + (b + c) := by decide

/-- Every literal of `Φ` is a literal of `Φ'`, or `h` plus one. -/
theorem litF_old (ib : Fin n × Bool) :
    litF Φ ib = litF (flipAt A x c ∘ Φ) ib ∨
      litF Φ ib = firedF Φ (flipAt A x c ∘ Φ) x + litF (flipAt A x c ∘ Φ) ib := by
  by_cases hix : ib.1 = x
  · right
    funext v
    simp only [litF, firedF, Pi.add_apply]
    rw [hix]
    exact zmod2_split3 _ _ _
  · left
    funext v
    simp only [litF, Function.comp_apply]
    rw [flipAt_ne v hix]

theorem litF_old_mem_span {s : Finset (Fin n × Bool)} {ib : Fin n × Bool} (hib : ib ∈ s) :
    litF Φ ib ∈ Submodule.span (ZMod 2)
      {g | g ∈ firedF Φ (flipAt A x c ∘ Φ) x :: litL (flipAt A x c ∘ Φ) s} := by
  have hm : litF (flipAt A x c ∘ Φ) ib ∈ Submodule.span (ZMod 2)
      {g | g ∈ firedF Φ (flipAt A x c ∘ Φ) x :: litL (flipAt A x c ∘ Φ) s} :=
    Submodule.subset_span (List.mem_cons_of_mem _ (litF_mem_litL hib))
  rcases litF_old (A := A) (c := c) (Φ := Φ) (x := x) ib with e | e <;> rw [e]
  · exact hm
  · exact Submodule.add_mem _ (Submodule.subset_span List.mem_cons_self) hm

/-- On the fired set the literals of `A` hold: `ℓ = (1 + h) ℓ`. -/
theorem litF_A_eq (hx : (x, !c) ∈ A.fixed) {a : Fin n × Bool} (ha : a ∈ A.fixed) :
    litF Φ a = litF Φ a * (1 + firedF Φ (flipAt A x c ∘ Φ) x) := by
  funext v
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, firedF_apply hx v]
  by_cases hA : A.Covers (Φ v)
  · rw [(litF_eq_zero_iff Φ a v).mpr (hA a ha)]
    simp
  · simp [hA]

/-- After the flip, `Φ'_x = c` on the fired set: `h (Φ'_x + !c) = h`. -/
theorem fired_mul_litF (hx : (x, !c) ∈ A.fixed) :
    firedF Φ (flipAt A x c ∘ Φ) x * litF (flipAt A x c ∘ Φ) (x, !c) =
      firedF Φ (flipAt A x c ∘ Φ) x := by
  funext v
  simp only [Pi.mul_apply, firedF_apply hx v]
  by_cases hA : A.Covers (Φ v)
  · rw [if_pos hA, one_mul]
    simp only [litF, Function.comp_apply]
    unfold flipAt
    rw [if_pos hA, Function.update_self]
    cases c <;> decide
  · simp [hA]

/-- The fired line of a face killed by the flip is a degree-`d` Nullstellensatz line. -/
theorem one_mem_fired_killed {d E : ℕ} (hdE : d ≤ E) (hΦ : CoordDeg (ZMod 2) d Φ)
    (hΦ' : CoordDeg (ZMod 2) d (flipAt A x c ∘ Φ)) (hx : (x, !c) ∈ A.fixed)
    {s : Finset (Fin n × Bool)} (hs : (x, !c) ∈ s) :
    (1 : Vertex n → ZMod 2) ∈
      errSpan ((1 + firedF Φ (flipAt A x c ∘ Φ) x) :: litL (flipAt A x c ∘ Φ) s) E := by
  set h := firedF Φ (flipAt A x c ∘ Φ) x
  have e : (1 + h) + h * litF (flipAt A x c ∘ Φ) (x, !c) = (1 : Vertex n → ZMod 2) := by
    rw [fired_mul_litF hx]
    linear_combination f2_add_self h
  have hX : (1 + h) + h * litF (flipAt A x c ∘ Φ) (x, !c) ∈
      errSpan ((1 + h) :: litL (flipAt A x c ∘ Φ) s) E :=
    Submodule.add_mem _ (mem_errSpan_of_mem E List.mem_cons_self)
      (Submodule.subset_span ⟨_, List.mem_cons_of_mem _ (litF_mem_litL hs), h,
        (degLE_firedF hΦ hΦ' x).mono hdE, rfl⟩)
  rw [e] at hX
  exact hX

/-- **A RAT line against one face**: at most `n + 4` lines. -/
theorem rat_replay_one {d E : ℕ} (hdE : d ≤ E) {F G : Finset (Pattern n)}
    (hΦ : CoordDeg (ZMod 2) d Φ) (hΦ' : CoordDeg (ZMod 2) d (flipAt A x c ∘ Φ))
    (hx : (x, !c) ∈ A.fixed) (hck : SRCheck G A (constAt x c)) {L : List (PLine n)}
    (hL : PChecked d E F L) (hG : ∀ P ∈ G, litL Φ P.fixed ∈ L) {P : Pattern n} (hP : P ∈ G) :
    ∃ L' : List (PLine n), PChecked d E F (L' ++ L) ∧ L'.length ≤ n + 4 ∧
      litL (flipAt A x c ∘ Φ) P.fixed ∈ L' ++ L := by
  set Φ' := flipAt A x c ∘ Φ with hΦ'def
  set h := firedF Φ Φ' x with hh
  have hhd : DegLE (ZMod 2) d h := degLE_firedF hΦ hΦ' x
  have hdN : ∀ g ∈ h :: litL Φ' P.fixed, DegLE (ZMod 2) d g := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    exacts [hhd, degLE_litL hΦ' _ g hg]
  have hdY : ∀ g ∈ (1 + h) :: litL Φ' P.fixed, DegLE (ZMod 2) d g := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    exacts [(degLE_one d).add hhd, degLE_litL hΦ' _ g hg]
  -- the line "not fired"
  have hN : PChecked d E F ((h :: litL Φ' P.fixed) :: L) := by
    refine hL.weak (hG P hP) (fun g hg => ?_) hdN
    obtain ⟨ib, hib, rfl⟩ := mem_litL.mp hg
    have := litF_old_mem_span (A := A) (c := c) (Φ := Φ) (x := x) hib
    have e : litF Φ ib = 1 * litF Φ ib := (one_mul _).symm
    rw [e]
    exact mul_mem_errSpan (degLE_one E) this
  -- the line "fired"
  have hY : ∃ L₁ : List (PLine n), PChecked d E F (L₁ ++ (h :: litL Φ' P.fixed) :: L) ∧
      L₁.length ≤ n + 2 ∧ ((1 + h) :: litL Φ' P.fixed) ∈ L₁ ++ (h :: litL Φ' P.fixed) :: L := by
    rcases hck P (mem_insert_of_mem hP) with hk | hup
    · have hxP : (x, !c) ∈ P.fixed := constAt_kills_iff.mp hk
      exact ⟨[(1 + h) :: litL Φ' P.fixed],
        hN.null (one_mem_fired_killed hdE hΦ hΦ' hx hxP) hdY, by simp, by simp⟩
    · obtain ⟨L1, hc1, hl1, hm1⟩ := rup_replay hΦ hN
        (fun Q hQ => List.mem_cons_of_mem _ (hG Q hQ)) hup
      refine ⟨((1 + h) :: litL Φ' P.fixed) :: L1, hc1.weak hm1 (fun g hg => ?_) hdY, ?_,
        by simp⟩
      · obtain ⟨jb, hjb, rfl⟩ := mem_litL.mp hg
        rcases Finset.mem_union.mp hjb with ha | hp
        · rw [litF_A_eq hx ha]
          exact Submodule.subset_span ⟨_, List.mem_cons_self, litF Φ jb,
            (degLE_litF hΦ jb).mono hdE, rfl⟩
        · rw [pull_constAt_eq_filter, Finset.mem_filter] at hp
          have e : litF Φ jb = litF Φ' jb := by
            funext v
            simp only [litF, hΦ'def, Function.comp_apply]
            rw [flipAt_ne v hp.2]
          rw [e]
          exact mem_errSpan_of_mem E (List.mem_cons_of_mem _ (litF_mem_litL hp.1))
      · simp only [List.length_cons]
        omega
  obtain ⟨L₁, hc₁, hl₁, hm₁⟩ := hY
  have hres : PChecked d E F (litL Φ' P.fixed :: (L₁ ++ (h :: litL Φ' P.fixed) :: L)) := by
    refine hc₁.res (u := h) hhd (List.mem_append_right _ List.mem_cons_self) hm₁
      (fun g hg => ?_) (fun g hg => ?_) (degLE_litL hΦ' _)
    · rcases List.mem_cons.mp hg with rfl | hg
      exacts [Or.inl rfl, Or.inr hg]
    · rcases List.mem_cons.mp hg with rfl | hg
      exacts [Or.inl rfl, Or.inr hg]
  refine ⟨litL Φ' P.fixed :: (L₁ ++ [h :: litL Φ' P.fixed]), ?_, ?_, by simp⟩
  · simpa using hres
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega

/-- **A RAT line against the faces of `Gs`**: at most `(n + 4) |Gs|` lines. -/
theorem rat_replay_all {d E : ℕ} (hdE : d ≤ E) {F G : Finset (Pattern n)}
    (hΦ : CoordDeg (ZMod 2) d Φ) (hΦ' : CoordDeg (ZMod 2) d (flipAt A x c ∘ Φ))
    (hx : (x, !c) ∈ A.fixed) (hck : SRCheck G A (constAt x c)) {L : List (PLine n)}
    (hL : PChecked d E F L) (hG : ∀ P ∈ G, litL Φ P.fixed ∈ L) (Gs : Finset (Pattern n)) :
    Gs ⊆ G → ∃ L' : List (PLine n), PChecked d E F (L' ++ L) ∧
      L'.length ≤ Gs.card * (n + 4) ∧ ∀ P ∈ Gs, litL (flipAt A x c ∘ Φ) P.fixed ∈ L' ++ L := by
  classical
  induction Gs using Finset.induction_on with
  | empty => exact fun _ => ⟨[], hL, by simp, by simp⟩
  | insert P Gs hP ih =>
    intro hsub
    obtain ⟨L1, hc1, hl1, hm1⟩ := ih ((Finset.subset_insert _ _).trans hsub)
    obtain ⟨L2, hc2, hl2, hm2⟩ := rat_replay_one hdE hΦ hΦ' hx hck (L := L1 ++ L) hc1
      (fun Q hQ => List.mem_append_right _ (hG Q hQ)) (hsub (Finset.mem_insert_self _ _))
    refine ⟨L2 ++ L1, by rwa [List.append_assoc], ?_, fun Q hQ => ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem hP, Nat.add_mul, Nat.one_mul]
      omega
    · rw [List.append_assoc]
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact hm2
      · exact List.mem_append_right _ (hm1 Q hQ)

/-- **The new RAT line itself**: three lines, from the firing certificate. -/
theorem rat_replay_new {d e E : ℕ} (hdE : d ≤ E) (heE : e ≤ E) {F : Finset (Pattern n)}
    (hΦ : CoordDeg (ZMod 2) d Φ) (hΦ' : CoordDeg (ZMod 2) d (flipAt A x c ∘ Φ))
    (hx : (x, !c) ∈ A.fixed) (hcert : FireCert e Φ A) {L : List (PLine n)}
    (hL : PChecked d E F L) :
    ∃ L' : List (PLine n), PChecked d E F (L' ++ L) ∧ L'.length ≤ 3 ∧
      litL (flipAt A x c ∘ Φ) A.fixed ∈ L' ++ L := by
  set Φ' := flipAt A x c ∘ Φ with hΦ'def
  set h := firedF Φ Φ' x with hh
  have hhd : DegLE (ZMod 2) d h := degLE_firedF hΦ hΦ' x
  have hdN : ∀ g ∈ h :: litL Φ' A.fixed, DegLE (ZMod 2) d g := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    exacts [hhd, degLE_litL hΦ' _ g hg]
  have hdY : ∀ g ∈ (1 + h) :: litL Φ' A.fixed, DegLE (ZMod 2) d g := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    exacts [(degLE_one d).add hhd, degLE_litL hΦ' _ g hg]
  have hcN : (fun v => if A.Covers (Φ v) then (0 : ZMod 2) else 1) ∈
      errSpan (h :: litL Φ' A.fixed) E :=
    errSpan_le_of_span heE (fun g hg => by
      obtain ⟨ib, hib, rfl⟩ := mem_litL.mp hg
      exact litF_old_mem_span hib) hcert
  have e1 : (fun v => if A.Covers (Φ v) then (0 : ZMod 2) else 1) = 1 + h := by
    funext v
    simp only [Pi.add_apply, Pi.one_apply, hh, hΦ'def, firedF_apply hx v]
    by_cases hA : A.Covers (Φ v)
    · simp [hA]
      decide
    · simp [hA]
  rw [e1] at hcN
  have hN : PChecked d E F ((h :: litL Φ' A.fixed) :: L) := by
    refine hL.null ?_ hdN
    have e : (1 : Vertex n → ZMod 2) = h + (1 + h) := by
      linear_combination (-1 : Vertex n → ZMod 2) * f2_add_self h
    rw [e]
    exact Submodule.add_mem _ (mem_errSpan_of_mem E List.mem_cons_self) hcN
  have hY : PChecked d E F (((1 + h) :: litL Φ' A.fixed) :: (h :: litL Φ' A.fixed) :: L) :=
    hN.null (one_mem_fired_killed hdE hΦ hΦ' hx hx) hdY
  have hres := hY.res (A := litL Φ' A.fixed) (u := h) hhd
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      exacts [Or.inl rfl, Or.inr hg])
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      exacts [Or.inl rfl, Or.inr hg]) (degLE_litL hΦ' _)
  exact ⟨[litL Φ' A.fixed, (1 + h) :: litL Φ' A.fixed, h :: litL Φ' A.fixed], hres, by simp,
    by simp⟩

end RAT

end DRATDeg

end Redundancy

namespace Redundancy

namespace Clausal

namespace Parity

open Finset Clausal Redundancy Cnf DRATNonlin

variable {n : ℕ}

theorem width_patOf (C : Clause n) (h : ¬ Taut C) : (patOf C h).width ≤ C.card :=
  Finset.card_image_le

end Parity

end Clausal

end Redundancy

namespace Redundancy

namespace WeightedDRAT

open Finset DRATNonlin DegreeSize SolverCertificates

variable {n : ℕ}

theorem fixU_of_mem {U : Finset (Fin n)} {β v : Vertex n} {i : Fin n} (h : i ∈ U) :
    Cnf.fixOn U β v i = β i := if_pos h

theorem fixU_of_not_mem {U : Finset (Fin n)} {β v : Vertex n} {i : Fin n} (h : i ∉ U) :
    Cnf.fixOn U β v i = v i := if_neg h

/-- `Q` agrees with `β` on `U`. -/
def AgreeU (U : Finset (Fin n)) (β : Vertex n) (Q : Pattern n) : Prop :=
  ∀ ib ∈ Q.fixed, ib.1 ∈ U → β ib.1 = ib.2

instance (U : Finset (Fin n)) (β : Vertex n) : DecidablePred (AgreeU U β) := fun Q => by
  unfold AgreeU; infer_instance

/-- **The restriction of `F` by `β` on `U`.** -/
def restrictF (U : Finset (Fin n)) (β : Vertex n) (F : Finset (Pattern n)) :
    Finset (Pattern n) :=
  (F.filter fun Q => AgreeU U β Q).image (HelperDepth.eraseOn U)

theorem card_restrictF_le (U : Finset (Fin n)) (β : Vertex n) (F : Finset (Pattern n)) :
    (restrictF U β F).card ≤ F.card :=
  card_image_le.trans (card_filter_le _ _)

theorem restrictF_width {U : Finset (Fin n)} {β : Vertex n} {F : Finset (Pattern n)} {w : ℕ}
    (hw : ∀ Q ∈ F, Q.fixed.card ≤ w) : ∀ Q ∈ restrictF U β F, Q.fixed.card ≤ w := by
  intro Q hQ
  obtain ⟨Q₀, hQ₀, rfl⟩ := mem_image.mp hQ
  exact (card_filter_le _ _).trans (hw Q₀ (mem_filter.mp hQ₀).1)

theorem card_bset (U : Finset (Fin n)) (β : Vertex n) : (DegreeCover.ptLits U β).card = U.card :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

theorem lits_bset_of_agree {K : Type*} [Field K] {U : Finset (Fin n)} {β v : Vertex n}
    (h : ∀ j ∈ U, v j = β j) : lits K (DegreeCover.ptLits U β) v = 1 :=
  lits_of_pos fun ib hib => by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hib
    exact h j hj

theorem lits_bset_of_not_agree {K : Type*} [Field K] {U : Finset (Fin n)} {β v : Vertex n}
    {j : Fin n} (hj : j ∈ U) (hne : v j ≠ β j) : lits K (DegreeCover.ptLits U β) v = 0 :=
  lits_of_neg fun hall => hne (hall _ (mem_image_of_mem _ hj))

section Lift

variable {K : Type*} [Field K]

theorem lits_bset_mul_drop {U : Finset (Fin n)} {β : Vertex n} {Q : Pattern n}
    (hQ : AgreeU U β Q) :
    lits K (DegreeCover.ptLits U β) * lits K (HelperDepth.eraseOn U Q).fixed = lits K
        (DegreeCover.ptLits U β) * lits K Q.fixed := by
  funext v
  simp only [Pi.mul_apply]
  by_cases hv : ∀ j ∈ U, v j = β j
  · rw [lits_bset_of_agree hv, one_mul, one_mul]
    by_cases hc : ∀ ib ∈ Q.fixed, v ib.1 = ib.2
    · rw [lits_of_pos hc,
        lits_of_pos (s := (HelperDepth.eraseOn U Q).fixed) fun ib hib => hc ib (mem_filter.mp
            hib).1]
    · rw [lits_of_neg hc]
      refine lits_of_neg fun hd => hc fun ib hib => ?_
      by_cases hU : ib.1 ∈ U
      · rw [hv _ hU]; exact hQ ib hib hU
      · exact hd ib (mem_filter.mpr ⟨hib, hU⟩)
  · push Not at hv
    obtain ⟨j, hj, hne⟩ := hv
    rw [lits_bset_of_not_agree hj hne, zero_mul, zero_mul]

/-- **One restriction, lifted**: a line of degree `d` from the restricted family, multiplied by
the indicator of `β` on `U`, is a line of degree `d + |U|` from `F`. -/
theorem pcf_lift {F : Finset (Pattern n)} {U : Finset (Fin n)} {β : Vertex n} {d : ℕ}
    (hw : ∀ Q ∈ F, Q.fixed.card ≤ d) {f : Vertex n → K}
    (h : PCF K (faceAx K (restrictF U β F)) d f) :
    PCF K (faceAx K F) (d + U.card) (lits K (DegreeCover.ptLits U β) * f) := by
  have hB : DegLE K U.card (lits K (DegreeCover.ptLits U β)) := degLE_lits (card_bset U β).le
  induction h with
  | ax hf _ =>
    obtain ⟨Q', hQ', rfl⟩ := hf
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hQ'
    obtain ⟨hQF, hag⟩ := mem_filter.mp hQ
    rw [lits_bset_mul_drop hag]
    have hQd : DegLE K d (lits K Q.fixed) := degLE_lits (hw Q hQF)
    exact .mul _ d U.card (.ax ⟨Q, hQF, rfl⟩ (hQd.mono (Nat.le_add_right _ _))) hQd hB le_rfl
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ihf ihg => rw [mul_add]; exact ihf.add ihg
  | @mul f₀ g a b _ ha hb hab ih =>
    have e : lits K (DegreeCover.ptLits U β) * (g * f₀) = g * (lits K (DegreeCover.ptLits U β) *
        f₀) := by ring
    rw [e]
    refine .mul g (a + U.card) b ih ?_ hb (by omega)
    exact (hB.mul ha).mono (by omega)

open Classical in
/-- The indicators of the patterns on `U` add up to `1`. -/
theorem sum_lits_bset (U : Finset (Fin n)) :
    (∑ B ∈ (univ : Finset (Vertex n)).image (DegreeCover.ptLits U), lits K B) = 1 := by
  funext v
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (DegreeCover.ptLits U v) (mem_image_of_mem _
      (mem_univ v))]
  · exact lits_bset_of_agree fun _ _ => rfl
  · intro B hB hne
    obtain ⟨β, -, rfl⟩ := mem_image.mp hB
    by_contra h0
    have hv : ∀ j ∈ U, v j = β j := by
      intro j hj
      by_contra hne'
      exact h0 (lits_bset_of_not_agree hj hne')
    apply hne
    unfold DegreeCover.ptLits
    exact image_congr fun j hj => by simp [hv j hj]

/-- **The lifting lemma.** -/
theorem refutes_of_restrict {F : Finset (Pattern n)} {U : Finset (Fin n)} {d : ℕ}
    (hw : ∀ Q ∈ F, Q.fixed.card ≤ d) (h : ∀ β, DRATNonlin.Refutes K (restrictF U β F) d) :
    DRATNonlin.Refutes K F (d + U.card) := by
  classical
  have hall : ∀ S : Finset (Finset (Fin n × Bool)),
      S ⊆ (univ : Finset (Vertex n)).image (DegreeCover.ptLits U) →
      PCF K (faceAx K F) (d + U.card) (∑ B ∈ S, lits K B) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using PCF.zero
    | insert B S hB ih =>
      intro hsub
      rw [Finset.sum_insert hB]
      refine PCF.add ?_ (ih ((subset_insert _ _).trans hsub))
      obtain ⟨β, -, rfl⟩ := mem_image.mp (hsub (mem_insert_self _ _))
      have := pcf_lift hw (h β)
      rwa [mul_one] at this
  have := hall _ subset_rfl
  rwa [sum_lits_bset] at this

/-- **A degree lower bound survives restriction on `U`, with loss `|U|`.** -/
theorem exists_restrict_lowerBound {F : Finset (Pattern n)} {U : Finset (Fin n)} {D : ℕ}
    (hfl : ¬ DRATNonlin.Refutes K F D) (hu : U.card ≤ D) (hw : ∀ Q ∈ F, Q.fixed.card ≤ D - U.card) :
    ∃ β, ¬ DRATNonlin.Refutes K (restrictF U β F) (D - U.card) := by
  by_contra hne
  push Not at hne
  have := refutes_of_restrict hw hne
  rw [Nat.sub_add_cancel hu] at this
  exact hfl this

end Lift

/-- **The restricted line, through the repair-map literals** (`DRATDeg.litF`): for `Q ∈ F` and a
map that reads `fixOn U β` on the formula's switches, the line of `Q` is a null step or a
weakening of the axiom line of the restricted face. -/
theorem restrict_lineF {U : Finset (Fin n)} {β : Vertex n} {F : Finset (Pattern n)} {E : ℕ}
    {Q : Pattern n} (hQ : Q ∈ F) :
    (1 : Vertex n → ZMod 2) ∈ errSpan (DRATDeg.litL (Cnf.fixOn U β) Q.fixed) E ∨
      ∃ Q' ∈ restrictF U β F, ∀ g ∈ Q'.toXorLine.map hfun,
        g ∈ errSpan (DRATDeg.litL (Cnf.fixOn U β) Q.fixed) E := by
  classical
  by_cases hag : AgreeU U β Q
  · right
    refine ⟨HelperDepth.eraseOn U Q, mem_image_of_mem _ (mem_filter.mpr ⟨hQ, hag⟩), fun g hg => ?_⟩
    rw [DRATDeg.toXorLine_map_hfun] at hg
    obtain ⟨ib, hib, rfl⟩ := DRATDeg.mem_litL.mp hg
    obtain ⟨hib, hU⟩ := mem_filter.mp hib
    refine mem_errSpan_of_mem E (DRATDeg.mem_litL.mpr ⟨ib, hib, ?_⟩)
    funext v
    simp [DRATDeg.litF, fixU_of_not_mem hU]
  · left
    unfold AgreeU at hag
    push Not at hag
    obtain ⟨ib, hib, hU, hne⟩ := hag
    refine mem_errSpan_of_mem E (DRATDeg.mem_litL.mpr ⟨ib, hib, ?_⟩)
    funext v
    simp only [DRATDeg.litF, fixU_of_mem hU, Pi.one_apply]
    revert hne
    cases β ib.1 <;> cases ib.2 <;> decide

open Cnf.Sparse in
/-- The clean exponent with a loss `u ≤ D/2`. -/
theorem ratio_ge_loss {P N u r : ℕ} (hP : 1 ≤ P) (h2u : 2 * u ≤ pcDegree P N)
    (h8 : 8 * r ≤ pcDegree P N - u) :
    1 / (2 * ((16 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r) ≤
      ((((pcDegree P N - u) / 4 + 1 - r) ^ r : ℕ) : ℝ) / (2 * (((N * 3 : ℕ) : ℝ) + 1) ^ r) := by
  set D := pcDegree P N with hDdef
  set c := 28 * (108 * P) ^ (4 * P + 1) with hc
  have hlin := pcDegree_linear hP N
  rw [← hDdef, ← hc] at hlin
  have ha : D + 1 ≤ 16 * ((D - u) / 4 + 1 - r) := by omega
  have hb : N * 3 + 1 ≤ (D + 1) * c := by omega
  have key : N * 3 + 1 ≤ ((D - u) / 4 + 1 - r) * (16 * c) := by
    calc N * 3 + 1 ≤ (D + 1) * c := hb
      _ ≤ (16 * ((D - u) / 4 + 1 - r)) * c := Nat.mul_le_mul_right _ ha
      _ = ((D - u) / 4 + 1 - r) * (16 * c) := by ring
  have keyR : ((N * 3 : ℕ) : ℝ) + 1 ≤ (((D - u) / 4 + 1 - r : ℕ) : ℝ) * ((16 * c : ℕ) : ℝ) := by
    exact_mod_cast key
  have hpow : (((N * 3 : ℕ) : ℝ) + 1) ^ r ≤
      (((D - u) / 4 + 1 - r : ℕ) : ℝ) ^ r * ((16 * c : ℕ) : ℝ) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) keyR r
  have h8c : (0 : ℝ) < ((16 * c : ℕ) : ℝ) ^ r := by positivity
  have hn : (0 : ℝ) < (((N * 3 : ℕ) : ℝ) + 1) ^ r := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  push_cast at hpow
  nlinarith

open Cnf.Sparse in
/-- **The lower bound for restricted `Res(PC_r)` refutations**, with a loss `u ≥ |U|`. -/
theorem hammer_lowerBoundU {P N : ℕ} {F : Finset (Pattern (N * 3))} (hF : RegExp P N F) (hP : 1 ≤ P)
    (U : Finset (Fin (N * 3))) {u r e S : ℕ} (hu : U.card ≤ u) (hr : 1 ≤ r)
    (h2u : 2 * u ≤ pcDegree P N)
    (h8 : 8 * r ≤ pcDegree P N - u) (he : 2 * (e + r) ≤ pcDegree P N - u)
    (hβ : ∀ β, ∃ Lp : List (PLine (N * 3)), PRefutation r e (restrictF U β F) Lp ∧
      Lp.length ≤ S) :
    Real.exp ((((pcDegree P N - u) / (4 * r) : ℕ) : ℝ) /
        (2 * ((16 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)) ≤ (S : ℝ) := by
  set D := pcDegree P N with hDdef
  set D' := D - u with hD'
  have hD3 : 3 ≤ D := by omega
  have hfl := hF.not_refutes (ZMod 2) hP hD3
  obtain ⟨β, hβfl0⟩ := exists_restrict_lowerBound (K := ZMod 2) (U := U) hfl (by omega)
    (fun Q hQ => (hF.fixed_card Q hQ).trans (by omega))
  have hβfl : ¬ DRATNonlin.Refutes (ZMod 2) (restrictF U β F) D' := fun h => hβfl0 (h.mono (by
      omega))
  obtain ⟨Lp, hLp, hlen⟩ := hβ β
  have hX : 4 * (r * (D' / (4 * r))) ≤ D' := by
    have := Nat.mul_div_le D' (4 * r)
    calc 4 * (r * (D' / (4 * r))) = 4 * r * (D' / (4 * r)) := by ring
      _ ≤ D' := this
  generalize hXd : r * (D' / (4 * r)) = X at hX
  have hK4 : 4 * (D' / 4) ≤ D' := Nat.mul_div_le D' 4
  have hD'8 : 8 * r ≤ D' := h8
  have he' : 2 * (e + r) ≤ D' := he
  have hpc := pc_size_exp (Kk := D' / 4) (t := D' / (4 * r)) (w := 3) hβfl
    (restrictF_width hF.fixed_card) hr (by omega) (by rw [hXd]; omega) (by rw [hXd]; omega)
    (by rw [hXd]; omega) hLp
  have hlenR : (Lp.length : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlen
  have hat := hpc.trans hlenR
  refine le_trans (Real.exp_le_exp.mpr ?_) hat
  have hrat := ratio_ge_loss (N := N) (u := u) hP h2u h8
  have h0 : (0 : ℝ) ≤ ((D' / (4 * r) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc]
  calc ((D' / (4 * r) : ℕ) : ℝ) / (2 * ((16 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)
      = ((D' / (4 * r) : ℕ) : ℝ) *
          (1 / (2 * ((16 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrat h0

open Cnf.Sparse in
/-- **The lower bound for restricted `Res(PC_r)` refutations.** -/
theorem hammer_lowerBound {P N : ℕ} {F : Finset (Pattern (N * 3))} (hF : RegExp P N F) (hP : 1 ≤ P)
    (U : Finset (Fin (N * 3))) {r e S : ℕ} (hr : 1 ≤ r) (h2u : 2 * U.card ≤ pcDegree P N)
    (h8 : 8 * r ≤ pcDegree P N - U.card) (he : 2 * (e + r) ≤ pcDegree P N - U.card)
    (hβ : ∀ β, ∃ Lp : List (PLine (N * 3)), PRefutation r e (restrictF U β F) Lp ∧
      Lp.length ≤ S) :
    Real.exp ((((pcDegree P N - U.card) / (4 * r) : ℕ) : ℝ) /
        (2 * ((16 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)) ≤ (S : ℝ) :=
  hammer_lowerBoundU hF hP U le_rfl hr h2u h8 he hβ

end WeightedDRAT

end Redundancy
