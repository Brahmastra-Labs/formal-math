import Redundancy.Bridge.Main
import Redundancy.Hosting.SpareHosts
import Redundancy.InPlace.Equivalence
import Redundancy.InPlace.Renaming
import Redundancy.InPlace.SpareElimination

/-!
# DRAT⁻ inside in-place extended resolution on the formula's own names (Theorem 7(a))

A DRAT⁻ refutation of `F` is converted into an in-place extended resolution refutation of `F`
whose pool is the set of the `n` variables of `F`; no further name is used.

The Davis–Putnam simulation `SpareElimination.eliminate_spare_run` (Lemma 15 and Section 5.2 of
the paper) transforms a DRAT run from `Γ` into a run from `DP p Γ` that never mentions `p`, and it
does not require that `p` is absent from `Γ`. Applied to two variables `x`, `y` of `F` it gives a
DRAT refutation of `DP y (DP x F)` on the remaining `n − 2` variables. In-place extended
resolution reaches `DP y (DP x F)` from `F` by resolution steps and deletions (`inPlaceER_DP`),
after which `x` and `y` occur in no clause, and it replays the refutation with `x` and `y` as the
two free names of `InPlaceER.erLive_of_dratMinus` (`inPlaceER_of_dratMinus`). A formula on at most
one variable is refuted directly.

The converse is `Bridge.inPlace_to_drat`: with the variables of `F` as pool, an in-place
refutation is a DRAT⁻ refutation of no larger size. The statement is `DRATToInPlace`.
-/

namespace Redundancy

namespace OwnNames

open Finset Systems SpareElimination

variable {n : ℕ}

/-! ### In-place runs: composition, sets of additions, sets of deletions -/

/-- In-place runs compose. -/
theorem inPlaceER_trans {X : Finset (Fin n)} {F Γ Δ : CNF n} {j k : ℕ}
    (h1 : InPlaceER X F Γ j) (h2 : InPlaceER X Γ Δ k) : InPlaceER X F Δ (j + k) := by
  induction h2 with
  | start => exact h1
  | res _ hr ih => exact .res ih hr
  | del C _ hC ih => exact .del C ih hC
  | define z a b g _ hz ha hb ho ih => exact .define z a b g ih hz ha hb ho

theorem resStep_mono {Γ Γ' : CNF n} {C : Clause n} (h : Γ ⊆ Γ') (hs : ResStep Γ C) :
    ResStep Γ' C := by
  obtain ⟨ht, hs⟩ := hs
  refine ⟨ht, ?_⟩
  rcases hs with ⟨B, hB, hBC⟩ | ⟨p, B₀, hB₀, B₁, hB₁, h1, h2, h3, h4⟩
  · exact Or.inl ⟨B, h hB, hBC⟩
  · exact Or.inr ⟨p, B₀, h hB₀, B₁, h hB₁, h1, h2, h3, h4⟩

/-- Adding a set of clauses, each obtained from the current set by resolution or weakening. -/
theorem inPlaceER_adds {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ} (h : InPlaceER X F Γ k)
    (S : Finset (Clause n)) (hS : ∀ C ∈ S, ResStep Γ C) :
    InPlaceER X F (Γ ∪ S) (k + S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert C S hC ih =>
    have ih' := ih fun D hD => hS D (mem_insert_of_mem hD)
    have hstep := InPlaceER.res ih'
      (resStep_mono subset_union_left (hS C (mem_insert_self _ _)))
    rw [card_insert_of_notMem hC, union_insert]
    exact hstep

/-- Deleting a set of present clauses. -/
theorem inPlaceER_dels {X : Finset (Fin n)} {F Γ : CNF n} {k : ℕ} (h : InPlaceER X F Γ k)
    (S : Finset (Clause n)) (hS : S ⊆ Γ) : InPlaceER X F (Γ \ S) (k + S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert C S hC ih =>
    have ih' := ih ((subset_insert _ _).trans hS)
    have hstep := InPlaceER.del C ih' (mem_sdiff.mpr ⟨hS (mem_insert_self _ _), hC⟩)
    rw [card_insert_of_notMem hC, sdiff_insert]
    exact hstep

/-! ### Davis–Putnam elimination in place -/

/-- Every clause of `DP p Γ` is obtained from `Γ` by one resolution or weakening step. -/
theorem resStep_of_mem_DP {p : Fin n} {Γ : CNF n} (hΓ : TautFree Γ) {C : Clause n}
    (hC : C ∈ DP p Γ) : ResStep Γ C := by
  rcases mem_DP.mp hC with ⟨h1, -⟩ | ⟨q, A, B, -, hA, hB, hqA, hqB, ht, rfl⟩
  · exact ⟨hΓ C h1, Or.inl ⟨C, h1, subset_rfl⟩⟩
  · exact ⟨ht, Or.inr ⟨q, A, hA, B, hB, hqA, hqB, subset_union_left, subset_union_right⟩⟩

/-- **Davis–Putnam elimination of one variable is an in-place run**: add the clauses of
`DP p Γ`, delete the others. No definition is used, so the pool is arbitrary. -/
theorem inPlaceER_DP (X : Finset (Fin n)) (p : Fin n) {Γ : CNF n} (hΓ : TautFree Γ) :
    ∃ k, InPlaceER X Γ (DP p Γ) k ∧ k ≤ dpCard Γ.card + Γ.card := by
  classical
  have h1 := inPlaceER_adds (X := X) (InPlaceER.start (F := Γ)) (DP p Γ)
    fun C hC => resStep_of_mem_DP hΓ hC
  have h2 := inPlaceER_dels h1 (Γ \ DP p Γ) (sdiff_subset.trans subset_union_left)
  have e : (Γ ∪ DP p Γ) \ (Γ \ DP p Γ) = DP p Γ := by
    ext C
    simp only [mem_sdiff, mem_union]
    tauto
  rw [e] at h2
  refine ⟨_, h2, ?_⟩
  have a1 := card_DP_le p Γ
  have a2 : (Γ \ DP p Γ).card ≤ Γ.card := card_le_card sdiff_subset
  omega

/-! ### Formulas on fewer variables -/

/-- A set of clauses whose variables lie in the range of `f` is a renamed set of clauses. -/
theorem exists_mapF_eq {a b : ℕ} {f : Fin a → Fin b} {Γ : CNF b}
    (h : ∀ C ∈ Γ, ∀ l ∈ C, ∃ x, f x = l.1) : ∃ Γ₀ : CNF a, mapF f Γ₀ = Γ := by
  classical
  refine ⟨univ.filter fun C₀ => mapC f C₀ ∈ Γ, ?_⟩
  ext C
  constructor
  · intro hC
    obtain ⟨C₀, hC₀, rfl⟩ := mem_image.mp hC
    exact (mem_filter.mp hC₀).2
  · intro hC
    obtain ⟨C₀, rfl, -⟩ := exists_mapC_eq (f := f) (V := fun _ => True)
      (V' := fun y => ∃ x, f x = y) (fun y hy => by
        obtain ⟨x, hx⟩ := hy
        exact ⟨x, hx, trivial⟩) (h C hC)
    exact mem_image.mpr ⟨C₀, mem_filter.mpr ⟨mem_univ _, hC⟩, rfl⟩

/-! ### The simulation -/

/-- **In-place extended resolution on the formula's own names simulates DRAT⁻.** A DRAT⁻
refutation of `F` with `k` steps gives an in-place extended resolution refutation of `F` whose
pool is the set of the `n` variables of `F`, with at most `ownNamesCost n |F| k` steps. -/
theorem inPlaceER_of_dratMinus {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) {E : List (DStep n)}
    (hE : DRefutation .RAT F E) :
    ∃ (Γ : CNF n) (k : ℕ), InPlaceER univ F Γ k ∧ (∅ : Clause n) ∈ Γ ∧
      k ≤ ownNamesCost n F.card E.length := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- at most one variable: the trivial refutation
    obtain ⟨G, k, hG, he, -⟩ := Clausal.ER.delChecked_of_dRefutation
      (base := Clausal.pats F) E F 0 .start hE
    have hholes : patternHoles (Clausal.pats F) = ∅ := hG.sound he
    obtain ⟨G', -, hmem, j, hj, hrun⟩ :=
      InPlaceER.sv_of_unsat hholes n (Pattern.empty n) (by omega) (Clausal.pats F) subset_rfl
    obtain ⟨j', hj', hrun'⟩ := inPlaceER_of_erLive hrun
    rw [cnfOf_pats hF] at hrun'
    refine ⟨_, j', hrun', Systems.empty_mem_cnfOf hmem, ?_⟩
    have h2 : 2 ^ (n + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold ownNamesCost
    omega
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨Γ', hrun, he⟩ := (dRefutationOf_iff E F).mp hE
  -- eliminate the last two variables from the refutation
  set x : Fin (n' + 2) := ⟨n' + 1, by omega⟩ with hx
  set y : Fin (n' + 2) := ⟨n', by omega⟩ with hy
  obtain ⟨E₁, hE₁, hl₁⟩ := eliminate_spare_run x hF (varsIn_occurs F) hrun
  have hF₁ : TautFree (DP x F) := DP_tautFree hF
  have hV₁ := DP_varsIn (p := x) hF (varsIn_occurs F)
  obtain ⟨E₂, hE₂, hl₂⟩ := eliminate_spare_run y hF₁ hV₁ hE₁
  have hF₂ : TautFree (DP y (DP x F)) := DP_tautFree hF₁
  have hV₂ := DP_varsIn (p := y) hF₁ hV₁
  -- the reduct lives on the first `n'` variables
  have hf : Function.Injective (Fin.castLE (Nat.le_add_right n' 2)) := Fin.castLE_injective _
  have hlt : ∀ z : Fin (n' + 2), z ≠ x → z ≠ y →
      ∃ w : Fin n', Fin.castLE (Nat.le_add_right n' 2) w = z := by
    intro z hzx hzy
    have h1 : z.val ≠ n' + 1 := fun h => hzx (Fin.ext h)
    have h2 : z.val ≠ n' := fun h => hzy (Fin.ext h)
    have h3 := z.isLt
    exact ⟨⟨z.val, by omega⟩, Fin.ext rfl⟩
  obtain ⟨F₃, hF₃⟩ := exists_mapF_eq (f := Fin.castLE (Nat.le_add_right n' 2))
    (Γ := DP y (DP x F)) fun C hC l hl => hlt l.1 (hV₂ C hC l hl).1.2 (hV₂ C hC l hl).2
  have hF₃t : ∀ C ∈ F₃, ¬ Taut C := fun C hC ht =>
    hF₂ (mapC _ C) (by rw [← hF₃]; exact mem_image_of_mem _ hC) ((taut_map hf).mpr ht)
  have hc₃ : F₃.card = (DP y (DP x F)).card := by
    rw [← hF₃]
    exact (card_image_of_injective _ (mapC_injective hf)).symm
  rw [← hF₃] at hE₂
  obtain ⟨E₃, Γ₃, e₃, hE₃, hl₃⟩ := run_unmap hf (V := Occurs (full n'))
    (fun z hz => by
      obtain ⟨w, hw⟩ := hlt z hz.1.2 hz.2
      exact ⟨w, hw, Hosting.occurs_full _ _⟩) E₂ F₃ _ hE₂
  have he₃ : (∅ : Clause n') ∈ Γ₃ := by
    have h := empty_mem_DP (p := y) (empty_mem_DP (p := x) he)
    rw [e₃] at h
    exact empty_mem_mapF.mp h
  -- replay on `n' + 2` names, with `x` and `y` free
  obtain ⟨G, k, hG, heG, hk⟩ := Clausal.ER.delChecked_of_dRefutation
    (base := Clausal.pats F₃) (F := full n') E₃ F₃ 0 .start
    ((dRefutationOf_iff E₃ F₃).mpr ⟨Γ₃, hE₃, he₃⟩)
  obtain ⟨G', k', hG', he', hk'⟩ := Redundancy.InPlaceER.erLive_of_dratMinus hG heG
  obtain ⟨k'', hk'', hrun₃⟩ := inPlaceER_of_erLive hG'
  have hbase : Systems.cnfOf ((Clausal.pats F₃).image
      (Pattern.lift (cubeEmb (Nat.le_add_right n' 2)))) = DP y (DP x F) := by
    rw [← Systems.embed_cnfOf, cnfOf_pats hF₃t, embed_eq_mapF, hF₃]
  rw [hbase] at hrun₃
  -- the two eliminations, in place
  obtain ⟨j₁, hj₁, hc₁⟩ := inPlaceER_DP (univ : Finset (Fin (n' + 2))) x hF
  obtain ⟨j₂, hj₂, hc₂⟩ := inPlaceER_DP (univ : Finset (Fin (n' + 2))) y hF₁
  refine ⟨_, j₁ + j₂ + k'', inPlaceER_trans (inPlaceER_trans hj₁ hj₂) hrun₃,
    Systems.empty_mem_cnfOf he', ?_⟩
  -- arithmetic
  have c1 : (DP x F).card ≤ dpCard F.card := card_DP_le x F
  have c2 : (DP y (DP x F)).card ≤ dpCard (dpCard F.card) :=
    (card_DP_le y _).trans (dpCard_mono c1)
  have a1 : E₁.length ≤ SpareElimination.elimBound F.card E.length := hl₁
  have a2 : E₂.length ≤
      SpareElimination.elimBound (dpCard F.card) (SpareElimination.elimBound F.card E.length) :=
    le_trans hl₂ (elimBound_mono c1 a1)
  have a3 : k ≤
      SpareElimination.elimBound (dpCard F.card) (SpareElimination.elimBound F.card E.length) := by
    omega
  have a4 : (Clausal.pats F₃).card ≤ dpCard (dpCard F.card) := by
    rw [card_pats hF₃t, hc₃]
    exact c2
  have a5 := (Nat.mul_le_mul a3 (InPlaceER.ratCost_mono₂ (le_refl (n' + 2))
    (Nat.add_le_add a4 a3))).trans' hk'
  have a6 := dpCard_mono c1
  show j₁ + j₂ + k'' ≤ 3 + (F.card + 2 * dpCard F.card + dpCard (dpCard F.card)) +
    SpareElimination.elimBound (dpCard F.card) (SpareElimination.elimBound F.card E.length) *
      InPlaceER.ratCost (n' + 2) (dpCard (dpCard F.card) +
        SpareElimination.elimBound (dpCard F.card) (SpareElimination.elimBound F.card E.length))
  omega

end OwnNames

/-- `OwnNames.inPlaceER_of_dratMinus`. -/
theorem Bridge.drat_to_inPlace : DRATToInPlace := fun _ _ E hF hE =>
  OwnNames.inPlaceER_of_dratMinus hF ((dRefutes_iff .RAT _ E).mp hE)

end Redundancy
