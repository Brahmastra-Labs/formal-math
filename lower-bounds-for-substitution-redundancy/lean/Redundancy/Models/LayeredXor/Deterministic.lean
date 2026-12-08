import Redundancy.Models.LayeredXor.Model

/-!
# Random 3-XOR systems: the deterministic step

From four events on a sample to every property of the parity system used by the lower bound. Used
for Theorem 1.
-/

/-! ## From events to system properties

Four events on a sample `ω` of give all the system properties that
`TKBoardFamily` asks for, whatever the sample:

* `NoExcess ω`: no `j ≤ 8` positions read at most `2j − 1` variables;
* `ExpOK ω R`: every `5 ≤ j ≤ R` positions read at least `5j/3` variables;
* `DelOK ω L`: at most `L` positions are deleted;
* `TKOK ω L s₀`: every set `S` of at least `s₀` variables is read oddly by some position outside
  any `L` given positions.

**The variable-side lemma** (`exists_unique_of_expansion`). On any parity system whose variables
are read between five and six times, with `5/3` constraint-side expansion up to `R`, every
nonempty variable set `S` with `6 |S| ≤ R` is read *exactly once* by some constraint. Proof: if
every constraint meeting `S` met it at least twice, the `e` incidences of `S` satisfy
`5|S| ≤ e`, `2|F| ≤ e` (`F` the constraints meeting `S`) and `|N(F)| ≤ |S| + 3|F| − e`; with
`5|F| ≤ 3|N(F)|` this gives `e ≤ 3|S|`, a contradiction. So the kept system has unique
neighbours up to `t` (if `6t ≤ R`) and no small even set; large even sets are excluded by
`TKOK` with the deleted positions as the exceptions.

**Odd dependency** (`exists_evenRows`): more kept rows than variables, so by pigeonhole some
nonempty set `D` of kept positions reads every variable evenly; the charges are then chosen
`false` at one position of `D` and `true` elsewhere (`oddDependency_chargeAt`). -/

namespace Redundancy

namespace RandomXor

open Finset NearAutomorphism

/-! ### The variable-side lemma, on any parity system -/

section SwitchSide

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Incidences counted from both sides. -/
theorem sum_card_inter_eq (T : ParityBoard n ι) (S : Finset (Fin n)) :
    ∑ u, (vars T u ∩ S).card = ∑ p ∈ S, (univ.filter fun u => p ∈ vars T u).card := by
  have h1 : ∀ u, (vars T u ∩ S).card = ∑ p ∈ S, if p ∈ vars T u then 1 else 0 := by
    intro u
    rw [← Finset.card_filter, Finset.inter_comm]
    congr 1
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.card_filter]

omit [DecidableEq ι] in
/-- **The variable-side lemma.** Variables read five or six times and `5/3` expansion up to `R`
give a constraint reading exactly one variable of any nonempty `S` with `6 |S| ≤ R`. -/
theorem exists_unique_of_expansion (T : ParityBoard n ι) {R : ℕ}
    (hexp : ∀ E : Finset ι, E.Nonempty → E.card ≤ R →
      5 * E.card ≤ 3 * (E.biUnion (vars T)).card)
    (hlo : ∀ p, 5 ≤ (univ.filter fun u => p ∈ vars T u).card)
    (hhi : ∀ p, (univ.filter fun u => p ∈ vars T u).card ≤ 6)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hR : 6 * S.card ≤ R) :
    ∃ u, (vars T u ∩ S).card = 1 := by
  classical
  by_contra hno
  push Not at hno
  set F := univ.filter fun u => (vars T u ∩ S).Nonempty
  set e := ∑ u, (vars T u ∩ S).card
  have he : e = ∑ p ∈ S, (univ.filter fun u => p ∈ vars T u).card := sum_card_inter_eq T S
  have he5 : 5 * S.card ≤ e := by
    rw [he, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p _ => hlo p
  have he6 : e ≤ 6 * S.card := by
    rw [he, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p _ => hhi p
  have heF : e = ∑ u ∈ F, (vars T u ∩ S).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
  have h2F : 2 * F.card ≤ e := by
    rw [heF, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu => ?_
    have hpos := (Finset.mem_filter.mp hu).2.card_pos
    have := hno u
    omega
  have hsub : F.biUnion (vars T) ⊆ S ∪ F.biUnion fun u => vars T u \ S := by
    intro p hp
    obtain ⟨u, hu, hpu⟩ := Finset.mem_biUnion.mp hp
    by_cases hpS : p ∈ S
    · exact Finset.mem_union_left _ hpS
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_sdiff.mpr ⟨hpu, hpS⟩⟩)
  have hrest : (F.biUnion fun u => vars T u \ S).card + e ≤ 3 * F.card := by
    refine (Nat.add_le_add_right Finset.card_biUnion_le _).trans ?_
    rw [heF, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.card_sdiff_add_card_inter, card_vars]
  have hN := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  obtain ⟨p, hp⟩ := hS
  have hFne : F.Nonempty := by
    have := hlo p
    obtain ⟨u, hu⟩ : (univ.filter fun u => p ∈ vars T u).Nonempty :=
      Finset.card_pos.mp (by omega)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).2, hp⟩⟩⟩⟩
  have hFR : F.card ≤ R := by omega
  have hE := hexp F hFne hFR
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

end SwitchSide

/-! ### The events -/

variable {N : ℕ}

/-- `5/3` expansion of the raw positions from five up to `R`. -/
def ExpOK (ω : Sample N) (R : ℕ) : Prop :=
  ∀ F : Finset (Pos N), 5 ≤ F.card → F.card ≤ R → 5 * F.card ≤ 3 * (F.biUnion (rv ω)).card

/-- At most `L` deletions. -/
def DelOK (ω : Sample N) (L : ℕ) : Prop := (deleted (rv ω)).card ≤ L

/-- Every set of at least `s₀` variables is read oddly by some position outside any `L`
given positions. -/
def TKOK (ω : Sample N) (L s₀ : ℕ) : Prop :=
  ∀ S : Finset (Fin (N * 3)), s₀ ≤ S.card → ∀ O : Finset (Pos N), O.card ≤ L →
    ∃ k, k ∉ O ∧ Odd (rv ω k ∩ S).card

/-! ### The kept system under the events -/

/-- **Expansion of the kept system** up to `R`: local sparsity for at most four positions, the
raw event beyond. -/
theorem kept_expansion {ω : Sample N} {R : ℕ} (h : ExpOK ω R) (χ : Kept ω → Bool) :
    ∀ E : Finset (Kept ω), E.Nonempty → E.card ≤ R →
      5 * E.card ≤ 3 * (E.biUnion (vars (keptBoard ω χ))).card := by
  intro E hE hR
  by_cases h4 : E.card ≤ 4
  · have := keptBoard_locallySparse ω χ E hE h4
    omega
  · have := h (E.map (Function.Embedding.subtype _)) (by rw [Finset.card_map]; omega)
      (by rwa [Finset.card_map])
    rwa [Finset.card_map, ← biUnion_kept ω χ] at this

theorem kept_exists_unique {ω : Sample N} {R : ℕ} (hx : NoExcess ω) (h : ExpOK ω R)
    (χ : Kept ω → Bool) {S : Finset (Fin (N * 3))} (hS : S.Nonempty) (hR : 6 * S.card ≤ R) :
    ∃ u, (vars (keptBoard ω χ) u ∩ S).card = 1 :=
  exists_unique_of_expansion _ (kept_expansion h χ) (five_le_card_readers hx χ)
    (card_readers_le_six ω χ) hS hR

/-- **Unique neighbours of the kept system** up to `t`, when `6t ≤ R`. -/
theorem kept_hasUniqueNbr {ω : Sample N} {R t : ℕ} (hx : NoExcess ω) (h : ExpOK ω R)
    (ht : 6 * t ≤ R) (χ : Kept ω → Bool) : XorExpansion.HasUniqueNbr (keptBoard ω χ) t :=
  fun _ hD hc => kept_exists_unique hx h χ hD (by omega)

/-- **The kept system has a trivial kernel**: small sets by the variable-side lemma, large sets by
`TKOK` with the deleted positions as the exceptions. -/
theorem kept_trivialKernel {ω : Sample N} {R L s₀ : ℕ} (hx : NoExcess ω) (h : ExpOK ω R)
    (hd : DelOK ω L) (htk : TKOK ω L s₀) (hs₀ : ∀ s, s < s₀ → 6 * s ≤ R) (χ : Kept ω → Bool) :
    TrivialKernel (keptBoard ω χ) := by
  intro S hS
  by_cases hsm : S.card < s₀
  · obtain ⟨u, hu⟩ := kept_exists_unique hx h χ hS (hs₀ _ hsm)
    exact ⟨u, by rw [hu]; exact odd_one⟩
  · obtain ⟨k, hk, hodd⟩ := htk S (not_lt.mp hsm) (deleted (rv ω)) hd
    exact ⟨⟨k, hk⟩, hodd⟩

/-! ### Odd dependency -/

/-- **An even set of kept rows.** If there are more kept positions than variables, some
nonempty set of kept positions reads every variable an even number of times. -/
theorem exists_evenRows (ω : Sample N) (hcard : N * 3 < Fintype.card (Kept ω)) :
    ∃ D : Finset (Kept ω), D.Nonempty ∧
      ∀ p, Even (D.filter fun w => p ∈ rv ω w.1).card := by
  classical
  let f : Finset (Kept ω) → (Fin (N * 3) → Bool) := fun A p =>
    decide (Even (A.filter fun w => p ∈ rv ω w.1).card)
  have hc : Fintype.card (Fin (N * 3) → Bool) < Fintype.card (Finset (Kept ω)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset]
    exact Nat.pow_lt_pow_right (by norm_num) hcard
  obtain ⟨A, B, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨symmDiff A B, Finset.symmDiff_nonempty.mpr hne, fun p => ?_⟩
  have hp : Even (A.filter fun w => p ∈ rv ω w.1).card ↔
      Even (B.filter fun w => p ∈ rv ω w.1).card := by
    have := congrFun heq p
    simp only [f, decide_eq_decide] at this
    exact this
  set X := A.filter fun w => p ∈ rv ω w.1
  set Y := B.filter fun w => p ∈ rv ω w.1
  have hsd : ((symmDiff A B).filter fun w => p ∈ rv ω w.1) = symmDiff X Y := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_symmDiff, X, Y]
    tauto
  rw [hsd, symmDiff_def, Finset.sup_eq_union,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hX := Finset.card_sdiff_add_card_inter X Y
  have hY := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at hY
  rw [← hX, ← hY, Nat.even_add, Nat.even_add] at hp
  rw [Nat.even_add]
  tauto

/-- The charges `false` at `d` and `true` elsewhere. -/
def chargeAt {ω : Sample N} (d : Kept ω) : Kept ω → Bool := fun u => !decide (u = d)

theorem oddDependency_chargeAt {ω : Sample N} {D : Finset (Kept ω)} {d : Kept ω} (hd : d ∈ D)
    (hD : ∀ p, Even (D.filter fun w => p ∈ rv ω w.1).card) :
    OddDependency (keptBoard ω (chargeAt d)) D := by
  refine ⟨fun p => hD p, ?_⟩
  have : (D.filter fun w => (keptBoard ω (chargeAt d)).charge w = false) = {d} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton, keptBoard, chargeAt,
      Bool.not_eq_false', decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hd, rfl⟩
  rw [this, Finset.card_singleton]
  exact odd_one

theorem card_kept (ω : Sample N) :
    Fintype.card (Kept ω) = 6 * N - (deleted (rv ω)).card := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_coe]

/-! ### Everything together -/

/-- **The system facts of a good sample.** Under the four events (with `L < 3N`, `6t ≤ R`,
and every size below `s₀` small enough for the variable-side lemma), some charges make the kept
system have an odd dependency and a trivial kernel, unique neighbours up to `t`, variable degree
at most six, `5/3` expansion up to `R` and local sparsity at four. -/
theorem kept_facts {ω : Sample N} {R L s₀ t : ℕ} (hx : NoExcess ω) (h : ExpOK ω R)
    (hd : DelOK ω L) (htk : TKOK ω L s₀) (hs₀ : ∀ s, s < s₀ → 6 * s ≤ R) (ht : 6 * t ≤ R)
    (hL : L < 3 * N) :
    ∃ (χ : Kept ω → Bool) (D : Finset (Kept ω)),
      OddDependency (keptBoard ω χ) D ∧ TrivialKernel (keptBoard ω χ) ∧
      XorExpansion.HasUniqueNbr (keptBoard ω χ) t ∧
      (∀ p, (univ.filter fun u => p ∈ vars (keptBoard ω χ) u).card ≤ 6) ∧
      (∀ E : Finset (Kept ω), E.Nonempty → E.card ≤ R →
        5 * E.card ≤ 3 * (E.biUnion (vars (keptBoard ω χ))).card) ∧
      LocallySparse (keptBoard ω χ) 4 := by
  have hcard : N * 3 < Fintype.card (Kept ω) := by
    rw [card_kept]
    unfold DelOK at hd
    omega
  obtain ⟨D, ⟨d, hdD⟩, hD⟩ := exists_evenRows ω hcard
  exact ⟨chargeAt d, D, oddDependency_chargeAt hdD hD,
    kept_trivialKernel hx h hd htk hs₀ _, kept_hasUniqueNbr hx h ht _,
    card_readers_le_six ω _, kept_expansion h _, keptBoard_locallySparse ω _⟩

end RandomXor

end Redundancy
