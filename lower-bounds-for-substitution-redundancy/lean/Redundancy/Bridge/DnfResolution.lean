import Statement
import Redundancy.InPlace.FewPivots
import Redundancy.InPlace.DagToDnf

/-!
# Theorem 16: DNF-resolution and DRAT⁻

* `dnf_sound`: a formula with a DNF-resolution refutation (`DNFRefutes`) is unsatisfiable.
* `Bridge.dratSimulatesDNFResolution`: Theorem 16(a) for DRAT⁻ when at least `2K` variables
  occur, from
  `PointerWalk.drat_minus_simulates_dnf_resolution'`; the cost `dnfCost` of
  `PaperDefinitions.lean` is `PointerWalk.inplaceBound` written out.
* `few_pivots_dnf_resolution`: a DRAT run whose non-RUP steps are RAT on `k` pivot names gives a
  DNF-resolution refutation (`few_pivots_decision_dag`, then `dag_dnf_resolution`).
* `Bridge.fewPivotsToDNFResolution`: Theorem 16(b).
-/

namespace Redundancy

open Finset SpareElimination TwoWorlds PointerWalk

variable {n : ℕ}

/-! ### Soundness -/

/-- The assignment `v` makes the line `Λ` true: every literal of some term is true. -/
def DNFTrue (v : Fin n → Bool) (Λ : DNFLine n) : Prop := ∃ T ∈ Λ, ∀ l ∈ T, v l.1 = l.2

/-- Every line of a DNF-resolution refutation of `F` is true under an assignment satisfying
`F`. -/
theorem dnf_lines_true {F : CNF n} {V : Fin n → Prop} {N w p : ℕ} {L : ℕ → DNFLine n}
    {J : ℕ → DNFInference n} (hπ : DNFRefutes F V N w p L J) {v : Fin n → Bool}
    (hv : ∀ C ∈ F, Satisfies v C) : ∀ k < N, DNFTrue v (L k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hok := hπ.ok k hk
    cases hJ : J k with
    | ax C =>
      rw [hJ] at hok
      obtain ⟨hC, e⟩ := hok
      obtain ⟨l, hl, hvl⟩ := hv C hC
      refine ⟨{l}, ?_, fun l' hl' => ?_⟩
      · rw [e]
        exact mem_image_of_mem _ hl
      · rw [mem_singleton.mp hl']
        exact hvl
    | em l =>
      rw [hJ] at hok
      have e : L k = {{l}, {l.neg}} := hok
      by_cases h : v l.1 = l.2
      · refine ⟨{l}, by rw [e]; exact mem_insert_self _ _, fun l' hl' => ?_⟩
        rw [mem_singleton.mp hl']
        exact h
      · refine ⟨{l.neg}, by rw [e]; exact mem_insert_of_mem (mem_singleton_self _),
          fun l' hl' => ?_⟩
        rw [mem_singleton.mp hl']
        show v l.1 = !l.2
        revert h
        cases v l.1 <;> cases l.2 <;> simp
    | top =>
      rw [hJ] at hok
      exact ⟨∅, hok, fun l hl => absurd hl (notMem_empty l)⟩
    | sub i =>
      rw [hJ] at hok
      obtain ⟨hi, hs⟩ := hok
      obtain ⟨T, hT, hTv⟩ := ih i hi (hi.trans hk)
      obtain ⟨T', hT', hsub⟩ := hs T hT
      exact ⟨T', hT', fun l hl => hTv l (hsub hl)⟩
    | cut i j T =>
      rw [hJ] at hok
      obtain ⟨hi, hj, -, -, -, h1, h2⟩ := hok
      obtain ⟨T₁, hT₁, hv₁⟩ := ih i hi (hi.trans hk)
      rcases mem_insert.mp (h1 hT₁) with e | h
      · subst e
        obtain ⟨T₂, hT₂, hv₂⟩ := ih j hj (hj.trans hk)
        rcases mem_union.mp (h2 hT₂) with h | h
        · exact ⟨T₂, h, hv₂⟩
        · obtain ⟨l, hl, rfl⟩ := mem_image.mp h
          have a := hv₁ l hl
          have b : v l.1 = !l.2 := hv₂ l.neg (mem_singleton_self _)
          rw [a] at b
          cases hb : l.2 <;> rw [hb] at b <;> cases b
      · exact ⟨T₁, h, hv₁⟩
    | andI i j T₁ T₂ =>
      rw [hJ] at hok
      obtain ⟨hi, hj, hm, h1, h2⟩ := hok
      obtain ⟨A, hA, hvA⟩ := ih i hi (hi.trans hk)
      obtain ⟨B, hB, hvB⟩ := ih j hj (hj.trans hk)
      rcases mem_insert.mp (h1 hA) with e | h
      · rcases mem_insert.mp (h2 hB) with e' | h'
        · subst e
          subst e'
          refine ⟨A ∪ B, hm, fun l hl => ?_⟩
          rcases mem_union.mp hl with hl | hl
          · exact hvA l hl
          · exact hvB l hl
        · exact ⟨B, h', hvB⟩
      · exact ⟨A, h, hvA⟩

/-- **DNF-resolution is sound.** -/
theorem dnf_sound {F : CNF n} {V : Fin n → Prop} {N w p : ℕ} {L : ℕ → DNFLine n}
    {J : ℕ → DNFInference n} (hπ : DNFRefutes F V N w p L J) : Unsat F := by
  intro v
  by_contra hcon
  have hv : ∀ C ∈ F, Satisfies v C := by
    intro C hC
    by_contra hs
    exact hcon ⟨C, hC, hs⟩
  obtain ⟨T, hT, -⟩ := dnf_lines_true hπ hv (N - 1) (Nat.sub_lt hπ.pos Nat.one_pos)
  rw [hπ.last] at hT
  exact absurd hT (notMem_empty T)

theorem Bridge.dnfResolutionSound : DNFResolutionSound :=
  fun _ _ _ _ _ _ _ _ hπ => dnf_sound hπ

/-! ### Theorem 16(a), for DRAT⁻ when at least `2K` variables occur -/

theorem dnfCost_eq (K w p f : ℕ) : dnfCost K w p f = inplaceBound K (w + 1) (max p 1) f := rfl

theorem Bridge.dratSimulatesDNFResolution : DRATSimulatesDNFResolution := by
  intro n F hF K N w p L J S hS hK hN hπ
  rw [dnfCost_eq]
  exact drat_minus_simulates_dnf_resolution' hF hS hK hπ hN

/-! ### Theorem 16(b) -/

/-- **Few pivot names ⇒ DNF-resolution.** A DRAT run with deletion from `F` to the empty clause,
`T = E.length` steps, in which every non-RUP step is RAT on a pivot whose name is one of the `k`
names `m 0, …, m (k - 1)`, gives a DNF-resolution refutation of `F` with at most
`2 ^ K * bNode n (2n+2) (k + |F| + T + 1) |F|` lines for any `K` with
`2 ^ k * (T + k + 2) ≤ 2 ^ K`. -/
theorem few_pivots_dnf_resolution {k : ℕ} {F : CNF n} {V : Fin n → Prop} (hF : TautFree F)
    (hV : VarsIn V F) (m : Fin k → Fin n) (hm : Function.Injective m) (hmV : ∀ c, V (m c))
    {E : List (DStep n)} {Γ' : CNF n} (hrun : Run (PivotStep (univ.image m)) V F E Γ')
    (hbot : (∅ : Clause n) ∈ Γ') {K : ℕ} (hK : 2 ^ k * (E.length + k + 2) ≤ 2 ^ K) :
    ∃ N L J, DNFRefutes F V N (2 * n) (2 * (k + (F.card + E.length) + 1) + 6 * n + 2) L J ∧
      N ≤ 2 ^ K * bNode n (2 * n + 2) (k + (F.card + E.length) + 1) F.card := by
  obtain ⟨P, br, hD⟩ := few_pivots_decision_dag hF hV m hm hmV hrun hbot hK
  exact dag_dnf_resolution hV hD

/-- A refutation with pivots in `M` is a run that reaches the empty clause. -/
theorem run_of_pivotDRefutesFrom {M : Finset (Fin n)} {F : CNF n} :
    ∀ (E : List (DStep n)) (Γ : CNF n), PivotDRefutesFrom M F Γ E →
      ∃ Γ', Run (PivotStep M) (Occurs F) Γ E Γ' ∧ (∅ : Clause n) ∈ Γ'
  | [], Γ, h => ⟨Γ, rfl, h⟩
  | .add _ :: E, _, ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨Γ', r, hb⟩ := run_of_pivotDRefutesFrom E _ h4
    exact ⟨Γ', ⟨h1, h2, h3, r⟩, hb⟩
  | .del _ :: E, _, ⟨h1, h2⟩ => by
    obtain ⟨Γ', r, hb⟩ := run_of_pivotDRefutesFrom E _ h2
    exact ⟨Γ', ⟨h1, r⟩, hb⟩

theorem pivotLines_eq (n k f t : ℕ) :
    pivotLines n k f t = bNode n (2 * n + 2) (k + (f + t) + 1) f := rfl

theorem Bridge.fewPivotsToDNFResolution : FewPivotsToDNFResolution := by
  intro n F hF M E K hM hE hK
  obtain ⟨Γ', hrun, hbot⟩ := run_of_pivotDRefutesFrom E F hE
  have e : univ.image (M.orderEmbOfFin rfl) = M := image_orderEmbOfFin_univ M rfl
  rw [← e] at hrun
  rw [pivotLines_eq]
  exact few_pivots_dnf_resolution hF (varsIn_occurs F) (M.orderEmbOfFin rfl)
    (M.orderEmbOfFin rfl).injective (fun c => hM _ (orderEmbOfFin_mem M rfl c)) hrun hbot hK

end Redundancy
