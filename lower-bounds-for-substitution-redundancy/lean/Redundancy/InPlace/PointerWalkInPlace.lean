import Redundancy.InPlace.PointerWalk
import Redundancy.InPlace.Renaming

/-!
# The pointer walk in place

`F` is a CNF in which the `2K` names of two banks `Z`, `Z'` occur.  If for every total
assignment `ρ` of the bank names the restriction `F|ρ` has a decision DAG (`IsDAG`: `2 ^ K`
nodes, at most `g` branches and `p` pieces per node), then
`F` has a DRAT⁻ refutation of length polynomial in `2 ^ K`, `g`, `p`, `K`, `|F|`.

* `branch_run`: `F ∪ ρ ⟶ ⊥` on the names of `F`: add the clauses of `F|ρ`, delete the rest, and
  walk with the banks `Z`, `Z'` (free in `F|ρ`).
* `cover_inplace`: cube cover with a guard name outside the `n` names (`TwoWorlds.cover` over
  `n + 1` names), elimination of the guard name (`eliminate_spare_run`), and return to `n` names.
* **`walk_inplace`**: `cover_inplace` over all `ρ`.
-/

namespace Redundancy.PointerWalk

open Finset SpareElimination TwoWorlds

variable {n K : ℕ}

/-- The names of the two banks. -/
def bank (Z Z' : Fin K → Fin n) : Finset (Fin n) := univ.image Z ∪ univ.image Z'

/-- **`F|ρ`** for the total assignment `ρ = cube B U` of the names `B`: drop the satisfied
clauses, remove the falsified literals. -/
def restr (B U : Finset (Fin n)) (F : CNF n) : CNF n :=
  (F.filter fun C => Disjoint C (cube B U)).image fun C => C.filter fun l => l.1 ∉ B

theorem mem_restr {B U : Finset (Fin n)} {F : CNF n} {D : Clause n} :
    D ∈ restr B U F ↔ ∃ C ∈ F, Disjoint C (cube B U) ∧ D = C.filter fun l => l.1 ∉ B := by
  unfold restr
  constructor
  · intro h
    obtain ⟨C, hC, rfl⟩ := mem_image.mp h
    exact ⟨C, (mem_filter.mp hC).1, (mem_filter.mp hC).2, rfl⟩
  · rintro ⟨C, h1, h2, rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨h1, h2⟩)

theorem card_restr_le (B U : Finset (Fin n)) (F : CNF n) : (restr B U F).card ≤ F.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem card_bank_le (Z Z' : Fin K → Fin n) : (bank Z Z').card ≤ 2 * K := by
  have h1 : (univ.image Z).card ≤ K := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
  have h2 : (univ.image Z').card ≤ K := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
  have h3 := card_union_le (univ.image Z) (univ.image Z')
  unfold bank
  omega

theorem neg_mem_cube {B U : Finset (Fin n)} {l : Lit n} (h1 : l.1 ∈ B) (h2 : l ∉ cube B U) :
    l.neg ∈ cube B U := by
  refine mem_cube.mpr ⟨h1, ?_⟩
  have h3 : l.2 ≠ decide (l.1 ∈ U) := fun e => h2 (mem_cube.mpr ⟨h1, e⟩)
  show (!l.2) = decide (l.1 ∈ U)
  revert h3
  cases l.2 <;> cases decide (l.1 ∈ U) <;> simp

theorem walkBound_mono {g p f f' : ℕ} (h : f ≤ f') :
    walkBound K g p f ≤ walkBound K g p f' := by
  unfold walkBound initCost stepCost
  exact Nat.add_le_add_right
    (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))) _

/-- A run that reaches the empty clause is a refutation with deletion. -/
theorem dRefutes_of_run {R : Rule} {F : CNF n} : ∀ (E : List (DStep n)) (Γ Γ' : CNF n),
    Run (Step R) (Occurs F) Γ E Γ' → (∅ : Clause n) ∈ Γ' → DRefutesFrom R F Γ E := by
  intro E
  induction E with
  | nil =>
    intro Γ Γ' h hb
    have e : Γ = Γ' := h
    subst e
    exact hb
  | cons st E ih =>
    intro Γ Γ' h hb
    cases st with
    | add C => exact ⟨h.1, h.2.1, h.2.2.1, ih _ _ h.2.2.2 hb⟩
    | del C => exact ⟨h.1, ih _ _ h.2 hb⟩

/-! ### Costs -/

/-- Steps of `branch_run`. -/
def branchCost (K g p f : ℕ) : ℕ := f + (f + 2 * K) + walkBound K g p f

/-- Steps of the cube cover with the guard name. -/
def coverCost (K g p f : ℕ) : ℕ :=
  2 ^ (2 * K) * (2 * branchCost K g p f + 7 * f + 9 * 2 ^ (2 * K) + 2 * (2 * K) + 4)
    + 2 ^ (2 * K + 1)

/-- The bound of `walk_inplace`. -/
def inplaceBound (K g p f : ℕ) : ℕ := coverCost K g p f * elimCost (f + coverCost K g p f)

/-! ### One branch -/

/-- **One branch.** From `F` and the units of a total assignment of the bank names: a DRAT run
to the empty clause on the names of `F`. -/
theorem branch_run {F : CNF n} (hF : TautFree F) {Z Z' : Fin K → Fin n}
    (hZ : Function.Injective Z) (hZ' : Function.Injective Z') (hZZ' : ∀ c c', Z c ≠ Z' c')
    (hZo : ∀ c, Occurs F (Z c)) (hZ'o : ∀ c, Occurs F (Z' c)) {g p : ℕ}
    {U : Finset (Fin n)} {P : ℕ → CNF n} {br : ℕ → Finset (Finset (Lit n) × Option ℕ)}
    (hD : IsDAG (restr (bank Z Z') U F) (fun x => Occurs F x ∧ x ∉ bank Z Z') K g p P br) :
    ∃ E Δ', Run (Step .RAT) (Occurs F) (F ∪ units (cube (bank Z Z') U)) E Δ' ∧
      (∅ : Clause n) ∈ Δ' ∧ E.length ≤ branchCost K g p F.card := by
  have hZB : ∀ c, Z c ∈ bank Z Z' := fun c =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ c))
  have hZ'B : ∀ c, Z' c ∈ bank Z Z' := fun c =>
    mem_union_right _ (mem_image_of_mem _ (mem_univ c))
  -- add the restricted clauses
  obtain ⟨L1, r1, len1⟩ := run_adds_finset (I := Step .RAT) (V := Occurs F)
    (restr (bank Z Z') U F) (F ∪ units (cube (bank Z Z') U)) (by
      intro D hD' Γ' h1 _
      obtain ⟨C, hC, hdis, rfl⟩ := mem_restr.mp hD'
      refine ⟨fun ht => hF C hC (taut_mono (filter_subset _ _) ht),
        fun l hl => ⟨C, hC, l.2, (mem_filter.mp hl).1⟩, Or.inl ?_⟩
      refine rup_of_false fun b hb hf => ?_
      refine hb.not_all_false (h1 (mem_union_left _ hC)) fun l hl => ?_
      by_cases hlB : l.1 ∈ bank Z Z'
      · have hn : l.neg ∈ cube (bank Z Z') U :=
          neg_mem_cube hlB (Finset.disjoint_left.mp hdis hl)
        have hu : ({l.neg} : Clause n) ∈ Γ' :=
          h1 (mem_union_right _ (mem_image_of_mem _ hn))
        exact hb.unit hu fun l' h1 h2 => absurd (mem_singleton.mp h1) h2
      · exact hf l (mem_filter.mpr ⟨hl, hlB⟩))
  -- walk
  have hFV : VarsIn (fun x => Occurs F x ∧ x ∉ bank Z Z') (restr (bank Z Z') U F) := by
    intro D hD' l hl
    obtain ⟨C, hC, -, rfl⟩ := mem_restr.mp hD'
    exact ⟨⟨C, hC, l.2, (mem_filter.mp hl).1⟩, (mem_filter.mp hl).2⟩
  obtain ⟨L2, Γ2, r2, m2, len2⟩ := walk hFV hD hZ (fun c h => h.2 (hZB c)) hZ'
    (fun c h => h.2 (hZ'B c)) hZZ'
  have len2' : L2.length ≤ walkBound K g p (restr (bank Z Z') U F).card := len2
  obtain ⟨L3, r3, len3⟩ := run_from_superset
    (X := F ∪ units (cube (bank Z Z') U) ∪ restr (bank Z Z') U F) subset_union_right r2
  have r3' : Run (Step .RAT) (Occurs F)
      (F ∪ units (cube (bank Z Z') U) ∪ restr (bank Z Z') U F) L3 Γ2 := by
    refine run_mono (fun _ _ _ h => h) (fun x hx => ?_) r3
    rcases hx with h | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact h.1
    · exact hZo c
    · exact hZ'o c
  refine ⟨L1 ++ L3, Γ2, run_append r1 r3', m2, ?_⟩
  have c1 := card_restr_le (bank Z Z') U F
  have c2 : ((F ∪ units (cube (bank Z Z') U) ∪ restr (bank Z Z') U F) \
      restr (bank Z Z') U F).card ≤ F.card + 2 * K := by
    have h1 : (F ∪ units (cube (bank Z Z') U) ∪ restr (bank Z Z') U F) \
        restr (bank Z Z') U F ⊆ F ∪ units (cube (bank Z Z') U) := by
      intro D hD'
      rcases mem_sdiff.mp hD' with ⟨h1, h2⟩
      rcases mem_union.mp h1 with h1 | h1
      · exact h1
      · exact absurd h1 h2
    have h2 := card_le_card h1
    have h3 := card_union_le F (units (cube (bank Z Z') U))
    have h4 : (units (cube (bank Z Z') U)).card ≤ (bank Z Z').card :=
      card_image_le.trans card_image_le
    have h5 := card_bank_le Z Z'
    omega
  have c3 := walkBound_mono (K := K) (g := g) (p := p) c1
  rw [List.length_append]
  unfold branchCost
  omega

/-! ### Cube cover without a spare name -/

theorem negc_mapC {a b : ℕ} (f : Fin a → Fin b) (T : Finset (Lit a)) :
    negc (mapC f T) = mapC f (negc T) := by
  unfold negc mapC
  rw [image_image, image_image]
  exact image_congr fun l _ => rfl

theorem mapF_units {a b : ℕ} (f : Fin a → Fin b) (T : Finset (Lit a)) :
    mapF f (units T) = units (mapC f T) := by
  unfold units mapF mapC
  rw [image_image, image_image]
  exact image_congr fun l _ => image_singleton _ _

/-- The cost of `cover_inplace`. -/
def coverSteps (S K f m r : ℕ) : ℕ := m * (2 * S + 7 * f + 9 * m + 2 * K + 4) + r

/-- **Cube cover on the names of `F`.** For each cube `T` of the list (at most `K` literals, on
names of `F`), `F` with the units of `T` has a DRAT refutation of at most `S` steps on the names
of `F`; and `F` with the clauses excluding the cubes has one of `r` steps.  Then `F` has a DRAT⁻
refutation.  The guard name of `TwoWorlds.cover` is a further index (`F` is read over `n + 1`
names); it is eliminated by `eliminate_spare_run`, and the refutation is read over the `n` names
again. -/
theorem cover_inplace {F : CNF n} (hF : TautFree F) (S K : ℕ) (Ts : List (Finset (Lit n)))
    (h : ∀ T ∈ Ts, (∀ l ∈ T, Occurs F l.1) ∧ ¬ Taut (negc T) ∧ T.card ≤ K ∧
      ∃ E Δ', Run (Step .RAT) (Occurs F) (F ∪ units T) E Δ' ∧ (∅ : Clause n) ∈ Δ' ∧
        E.length ≤ S)
    {Efin : List (DStep n)} {Δ : CNF n}
    (hfin : Run (Step .RAT) (Occurs F) (F ∪ (Ts.map negc).toFinset) Efin Δ)
    (hbot : (∅ : Clause n) ∈ Δ) :
    ∃ E, DRefutes .RAT F E ∧
      E.length ≤ coverSteps S K F.card Ts.length Efin.length
        * elimCost (F.card + coverSteps S K F.card Ts.length Efin.length) := by
  classical
  have hf : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) :=
    Fin.castSucc_injective n
  have hG : TautFree (mapF Fin.castSucc F) := by
    intro D hD ht
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    exact hF C hC ((taut_map hf).mp ht)
  have hocc : ∀ x, Occurs F x → Occurs (mapF Fin.castSucc F) (Fin.castSucc x) :=
    fun x hx => (occurs_mapF hf).mpr hx
  have hsV : ∀ x, Occurs (mapF Fin.castSucc F) x → x ≠ Fin.last n := by
    intro x hx e
    obtain ⟨y, hy, -⟩ := occurs_mapF_range hx
    rw [e] at hy
    exact (Fin.castSucc_lt_last y).ne hy
  have hcard : (mapF Fin.castSucc F).card ≤ F.card := card_image_le
  have hTs : ∀ T ∈ Ts.map (mapC Fin.castSucc),
      (∀ l ∈ T, Occurs (mapF Fin.castSucc F) l.1) ∧ ¬ Taut (negc T) ∧ T.card ≤ K ∧
      ∃ E Δ', Run (Step .RAT) (Occurs (mapF Fin.castSucc F))
          (mapF Fin.castSucc F ∪ units T) E Δ' ∧ (∅ : Clause (n + 1)) ∈ Δ' ∧ E.length ≤ S := by
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hT'
    obtain ⟨h1, h2, h3, E, Δ', hrun, hb, hl⟩ := h T hT
    refine ⟨?_, ?_, card_image_le.trans h3, E.map (mapS Fin.castSucc), mapF Fin.castSucc Δ',
      ?_, empty_mem_mapF.mpr hb, by rw [List.length_map]; exact hl⟩
    · intro l hl
      obtain ⟨l₀, h0, rfl⟩ := mem_image.mp hl
      exact hocc _ (h1 l₀ h0)
    · rw [negc_mapC]
      exact fun ht => h2 ((taut_map hf).mp ht)
    · have r := run_map hf hocc E _ _ hrun
      have e : mapF Fin.castSucc (F ∪ units T)
          = mapF Fin.castSucc F ∪ units (mapC Fin.castSucc T) := by
        rw [← mapF_units]
        exact image_union _ _
      rwa [e] at r
  have rfin : Run (Step .RAT) (fun x => Occurs (mapF Fin.castSucc F) x ∨ x = Fin.last n)
      (mapF Fin.castSucc F ∪ ((Ts.map (mapC Fin.castSucc)).map negc).toFinset)
      (Efin.map (mapS Fin.castSucc)) (mapF Fin.castSucc Δ) := by
    have r := run_map hf (V' := fun x => Occurs (mapF Fin.castSucc F) x ∨ x = Fin.last n)
      (fun x hx => Or.inl (hocc x hx)) Efin _ _ hfin
    have e : mapF Fin.castSucc (F ∪ (Ts.map negc).toFinset)
        = mapF Fin.castSucc F ∪ ((Ts.map (mapC Fin.castSucc)).map negc).toFinset := by
      have e1 : (Ts.map (mapC Fin.castSucc)).map negc
          = (Ts.map negc).map (mapC Fin.castSucc) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun T _ => negc_mapC _ T
      have e2 : ((Ts.map negc).map (mapC Fin.castSucc)).toFinset
          = mapF Fin.castSucc (Ts.map negc).toFinset := by
        ext D
        simp [mapF]
      rw [e1, e2]
      exact image_union _ _
    rwa [e] at r
  obtain ⟨E1, Δ1, r1, m1, len1⟩ := cover hsV S K hG (varsIn_occurs _) _ hTs rfin
    (empty_mem_mapF.mpr hbot)
  obtain ⟨E2, r2, len2⟩ := eliminate_spare_run (Fin.last n) hG
    (fun D hD l hl => Or.inl (varsIn_occurs _ D hD l hl)) r1
  rw [DP_eq_self (fun C hC l hl => hsV _ ⟨C, hC, l.2, hl⟩)] at r2
  have r3 : Run (Step .RAT) (Occurs (mapF Fin.castSucc F)) (mapF Fin.castSucc F) E2
      (DP (Fin.last n) Δ1) :=
    run_mono (fun _ _ _ h => h) (fun x hx => hx.1.resolve_right hx.2) r2
  obtain ⟨E, Γ', e, hE, hl⟩ := run_unmap hf (V := Occurs F)
    (fun y hy => occurs_mapF_range hy) E2 F _ r3
  have hb : (∅ : Clause n) ∈ Γ' := empty_mem_mapF.mp (e ▸ empty_mem_DP m1)
  refine ⟨E, dRefutes_of_run _ _ _ hE hb, ?_⟩
  rw [List.length_map, List.length_map] at len1
  have hM : E1.length ≤ coverSteps S K F.card Ts.length Efin.length := by
    have h1 := Nat.mul_le_mul_left Ts.length
      (show 2 * S + 7 * (mapF Fin.castSucc F).card + 9 * Ts.length + 2 * K + 4
        ≤ 2 * S + 7 * F.card + 9 * Ts.length + 2 * K + 4 from by omega)
    unfold coverSteps
    omega
  rw [hl]
  exact len2.trans (Nat.mul_le_mul hM (elimCost_mono (by omega)))

/-! ### The theorem -/

/-- **The pointer walk in place.** `F` without tautologies, two disjoint banks `Z`, `Z'` of `K`
names that occur in `F`.  If every restriction of `F` by a total assignment of the bank names
has a decision DAG with `2 ^ K` nodes, at most `g` branches and at most `p` pieces per node,
then `F` has a DRAT⁻ refutation of length at most `inplaceBound K g p |F|`. -/
theorem walk_inplace {F : CNF n} (hF : TautFree F)
    {Z Z' : Fin K → Fin n} (hZ : Function.Injective Z) (hZ' : Function.Injective Z')
    (hZZ' : ∀ c c', Z c ≠ Z' c') (hZo : ∀ c, Occurs F (Z c)) (hZ'o : ∀ c, Occurs F (Z' c))
    {g p : ℕ}
    (hDAG : ∀ U ⊆ bank Z Z', ∃ P br, IsDAG (restr (bank Z Z') U F)
      (fun x => Occurs F x ∧ x ∉ bank Z Z') K g p P br) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ inplaceBound K g p F.card := by
  have hBo : ∀ x ∈ bank Z Z', Occurs F x := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨c, -, rfl⟩ := mem_image.mp h
      exact hZo c
    · obtain ⟨c, -, rfl⟩ := mem_image.mp h
      exact hZ'o c
  have cB := card_bank_le Z Z'
  have hTs : ∀ T ∈ (bank Z Z').powerset.toList.map (cube (bank Z Z')),
      (∀ l ∈ T, Occurs F l.1) ∧ ¬ Taut (negc T) ∧ T.card ≤ 2 * K ∧
      ∃ E Δ', Run (Step .RAT) (Occurs F) (F ∪ units T) E Δ' ∧ (∅ : Clause n) ∈ Δ' ∧
        E.length ≤ branchCost K g p F.card := by
    intro T hT
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
    obtain ⟨P, br, hD⟩ := hDAG U (mem_powerset.mp (mem_toList.mp hU))
    exact ⟨fun l hl => hBo _ (mem_cube.mp hl).1, not_taut_negc_cube _ _,
      card_image_le.trans cB, branch_run hF hZ hZ' hZZ' hZo hZ'o hD⟩
  obtain ⟨Lf, Δf, rf, -, mf, lenf⟩ := case_split (V := Occurs F)
    (bank Z Z') ∅
    (F ∪ (((bank Z Z').powerset.toList.map (cube (bank Z Z'))).map negc).toFinset)
    not_taut_empty (fun l hl => absurd hl (notMem_empty l)) hBo
    (fun U hU => rup_of_subset (mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨cube (bank Z Z') U, List.mem_map.mpr
        ⟨U, mem_toList.mpr (mem_powerset.mpr hU), rfl⟩, rfl⟩))) subset_union_right)
  obtain ⟨E, hE, len⟩ := cover_inplace hF (branchCost K g p F.card) (2 * K) _ hTs rf mf
  refine ⟨E, hE, ?_⟩
  have hTl : ((bank Z Z').powerset.toList.map (cube (bank Z Z'))).length ≤ 2 ^ (2 * K) := by
    rw [List.length_map, length_toList, card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) cB
  have hpf := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.add_le_add_right cB 1)
  have hM : coverSteps (branchCost K g p F.card) (2 * K) F.card
      ((bank Z Z').powerset.toList.map (cube (bank Z Z'))).length Lf.length
      ≤ coverCost K g p F.card := by
    have h1 := Nat.mul_le_mul hTl (show 2 * branchCost K g p F.card + 7 * F.card
      + 9 * ((bank Z Z').powerset.toList.map (cube (bank Z Z'))).length + 2 * (2 * K) + 4
      ≤ 2 * branchCost K g p F.card + 7 * F.card + 9 * 2 ^ (2 * K) + 2 * (2 * K) + 4
      from by omega)
    unfold coverSteps coverCost
    omega
  unfold inplaceBound
  exact len.trans (Nat.mul_le_mul hM (elimCost_mono (by omega)))

end Redundancy.PointerWalk

