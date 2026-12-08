import Redundancy.Bridge.Main
import Redundancy.Clausal.ER
import Redundancy.InPlace.FreeCost
import Redundancy.InPlace.RatSimulation
import Redundancy.InPlace.Renaming

/-!
# DRAT⁻ on `n` names inside in-place extended resolution with wide definitions on `n + 1` names

`IPER_w(N)`: in-place extended resolution on the `N`-cube (sieve steps = resolution/weakening,
erasures, binary definitions of unread names) plus **wide definitions**
`z ↔ (x = c) ∨ ⋀_{j ∈ U} (j = w j)` of an unread name `z` (`z ≠ x`, `z, x ∉ U`), whose
canonical CNF has `|U| + 2` clauses (`wideOr`).

* `rup_target`: after the wide definition `s ↔ p ∨ ⋀ c̄`, every face of `insert A H` with `x`
  renamed to `s` is a RUP line (this is where the RAT condition is used).
* `rat_wide`: a RAT line is replayed with ONE spare name.
* `wreach_of_dratMinus`: a DRAT⁻ derivation on the `n`-cube is replayed in `IPER_w(n + 1)`.
* `srCheck_wideOr_const`, `ERW.dratMinus`: conversely every `IPER_w` run is a DRAT⁻ run on the
  same cube (wide definitions of an unread name are RAT lines with one-constant witnesses), and
  `dratMinus_of_erw`: `IPER_w(n + 1)` → DRAT⁻(n) by one Davis–Putnam spare elimination.
* `reach_wideOr_small`, `erLive_of_narrowDratMinus`: a wide definition with `|U| ≤ 1` is a binary
  one, so DRAT⁻ with RAT lines of width ≤ 2 is replayed by the paper's binary in-place ER on
  `n + 1` names; `dratMinus_of_erLive_succ`: binary in-place ER on `n + 1` names → DRAT⁻(n).
-/

namespace Redundancy

namespace InPlaceER

namespace NPlusOne

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER

variable {M : ℕ}

/-! ### The wide definition `z = c ↔ (x = c) ∨ (every variable of U has its value in w)` -/

/-- "`z = !c` although `x = c`". -/
def wW1 (z x : Fin M) (c : Bool) (w : Vertex M) : Pattern M :=
  Pattern.slice {z, x} (Function.update (Function.update w x c) z (!c))

/-- "`z = !c` although every variable of `U` has its value in `w`". -/
def wW2 (z : Fin M) (c : Bool) (U : Finset (Fin M)) (w : Vertex M) : Pattern M :=
  Pattern.slice (insert z U) (Function.update w z (!c))

/-- "`z = c` although `x = !c` and `j` does not have its value in `w`". -/
def wW3 (z x : Fin M) (c : Bool) (w : Vertex M) (j : Fin M) : Pattern M :=
  Pattern.slice {z, x, j}
    (Function.update (Function.update (Function.update w j (!w j)) x (!c)) z c)

/-- **The wide definition**, `|U| + 2` faces. -/
def wideOr (z x : Fin M) (c : Bool) (U : Finset (Fin M)) (w : Vertex M) : Finset (Pattern M) :=
  insert (wW1 z x c w) (insert (wW2 z c U w) (U.image (wW3 z x c w)))

theorem card_wideOr_le (z x : Fin M) (c : Bool) (U : Finset (Fin M)) (w : Vertex M) :
    (wideOr z x c U w).card ≤ U.card + 2 := by
  unfold wideOr
  have h1 := card_insert_le (wW1 z x c w) (insert (wW2 z c U w) (U.image (wW3 z x c w)))
  have h2 := card_insert_le (wW2 z c U w) (U.image (wW3 z x c w))
  have h3 : (U.image (wW3 z x c w)).card ≤ U.card := card_image_le
  omega

theorem slice_fixed_subset {V : Finset (Fin M)} {u : Vertex M} {S : Finset (Fin M × Bool)}
    (h : ∀ i ∈ V, (i, u i) ∈ S) : (Pattern.slice V u).fixed ⊆ S := by
  intro ib hib
  obtain ⟨hi, hb⟩ := HelperDepth.mem_slice_fixed.mp hib
  obtain ⟨i, b⟩ := ib
  simp only at hi hb
  rw [hb]
  exact h i hi

theorem mem_ren_fixed {x s : Fin M} {Q : Pattern M} {i : Fin M} {b : Bool} :
    (i, b) ∈ (ren x s Q).fixed ↔ (Equiv.swap x s i, b) ∈ Q.fixed := by
  show (i, b) ∈ Q.fixed.image (fun ib => ((Equiv.swap x s) ib.1, ib.2)) ↔ _
  constructor
  · intro h
    obtain ⟨⟨j, d⟩, hj, he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    rw [← he.1, ← he.2, Equiv.swap_apply_self]
    exact hj
  · intro h
    exact mem_image.mpr ⟨_, h, by simp⟩

theorem bool_cases (b c : Bool) : b = c ∨ b = !c := by
  cases b <;> cases c <;> simp

theorem not_both {Q : Pattern M} {i : Fin M} {c : Bool} (h1 : (i, c) ∈ Q.fixed)
    (h2 : (i, !c) ∈ Q.fixed) : False := by
  cases c
  · exact Q.consistent i ⟨h2, h1⟩
  · exact Q.consistent i ⟨h1, h2⟩

/-- **Every renamed face is a RUP line** over `H` with the wide definition of `s`. -/
theorem rup_target {H B : Finset (Pattern M)} {A : Pattern M} {x s : Fin M} {c : Bool}
    (hsx : s ≠ x) (hHs : ∀ Q ∈ H, s ∉ Q.support) (hAs : s ∉ A.support)
    (hAx : (x, !c) ∈ A.fixed)
    (hrat : ∀ P ∈ H, (x, c) ∈ P.fixed → UnitRefutable H (A.fixed ∪ P.fixed.erase (x, c)))
    (hHB : H ⊆ B)
    (hWB : wideOr s x c (A.support.erase x) (A.cornerWith fun _ => false) ⊆ B) :
    ∀ Q ∈ insert A H, UnitRefutable B (ren x s Q).fixed := by
  set w := A.cornerWith fun _ => false with hwdef
  set U := A.support.erase x with hU
  have hw : A.Covers w := A.cornerWith_covers _
  have hW1 : wW1 s x c w ∈ B := hWB (mem_insert_self _ _)
  have hW2 : wW2 s c U w ∈ B := hWB (mem_insert_of_mem (mem_insert_self _ _))
  have hW3 : ∀ j ∈ U, wW3 s x c w j ∈ B := fun j hj =>
    hWB (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hj)))
  have hsU : s ∉ U := fun h => hAs (mem_of_mem_erase h)
  have hxU : ∀ j ∈ U, j ≠ x := fun j hj => (mem_erase.mp hj).1
  have hsupp : ∀ {Q : Pattern M} {i : Fin M} {b : Bool}, (i, b) ∈ Q.fixed → i ∈ Q.support :=
    fun h => (Pattern.mem_support_iff _ _).mpr ⟨_, h⟩
  -- a setting of a face of `H` away from `x` survives the renaming
  have hkeep : ∀ Q ∈ H, ∀ i b, (i, b) ∈ Q.fixed → i ≠ x → (i, b) ∈ (ren x s Q).fixed := by
    intro Q hQ i b hib hix
    have his : i ≠ s := fun h => hHs Q hQ (h ▸ hsupp hib)
    rw [mem_ren_fixed, Equiv.swap_apply_of_ne_of_ne hix his]
    exact hib
  have hxs : ∀ Q ∈ insert A H, ∀ b, (x, b) ∈ Q.fixed → (s, b) ∈ (ren x s Q).fixed := by
    intro Q _ b hb
    rw [mem_ren_fixed, Equiv.swap_apply_right]
    exact hb
  intro Q hQ
  set S := (ren x s Q).fixed with hS
  rcases mem_insert.mp hQ with rfl | hQH
  · -- the new face: `s ∨ C'` is a definition face
    refine .conflict hW2 (slice_fixed_subset fun i hi => ?_)
    rcases mem_insert.mp hi with rfl | hi
    · simpa using hxs _ hQ _ hAx
    · have his : i ≠ s := fun h => hsU (h ▸ hi)
      rw [Function.update_of_ne his, hS, mem_ren_fixed,
        Equiv.swap_apply_of_ne_of_ne (hxU i hi) his]
      exact fixed_of_covers hw (mem_of_mem_erase hi)
  · by_cases h1 : (x, !c) ∈ Q.fixed
    · -- `p ∨ D'` becomes `s ∨ D'`: `s = !c` gives `x = !c` by `W1`
      have hsS : (s, !c) ∈ S := hxs Q hQ _ h1
      refine .unit x c hW1 (slice_fixed_subset fun i hi => ?_) (.conflict (hHB hQH) ?_)
      · simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · simp only [Function.update_self]
          exact mem_insert_of_mem hsS
        · rw [Function.update_of_ne hsx.symm, Function.update_self]
          exact mem_insert_self _ _
      · rintro ⟨i, b⟩ hib
        by_cases hix : i = x
        · subst hix
          rcases bool_cases b c with rfl | rfl
          · exact (not_both hib h1).elim
          · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hkeep Q hQH i b hib hix)
    · by_cases h2 : (x, c) ∈ Q.fixed
      · -- `p̄ ∨ D'` becomes `s̄ ∨ D'`: the RAT condition
        have hsS : (s, c) ∈ S := hxs Q hQ _ h2
        refine .unit x c (hHB hQH) ?_ ?_
        · rintro ⟨i, b⟩ hib
          by_cases hix : i = x
          · subst hix
            rcases bool_cases b c with rfl | rfl
            · exact mem_insert_self _ _
            · exact absurd hib h1
          · exact mem_insert_of_mem (hkeep Q hQH i b hib hix)
        · set S1 := insert (x, !c) S with hS1
          refine UnitRefutable.of_units (U.image fun j => (j, w j)) ?_ ?_
          · intro l hl
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
            have hjx := hxU j hj
            have hjs : j ≠ s := fun h => hsU (h ▸ hj)
            refine ⟨wW3 s x c w j, hW3 j hj, slice_fixed_subset fun i hi => ?_⟩
            simp only [mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simp only [Function.update_self]
              exact mem_insert_of_mem (mem_insert_of_mem hsS)
            · rw [Function.update_of_ne hsx.symm, Function.update_self]
              exact mem_insert_of_mem (mem_insert_self _ _)
            · rw [Function.update_of_ne hjs, Function.update_of_ne hjx, Function.update_self]
              exact mem_insert_self _ _
          · refine ((hrat Q hQH h2).mono hHB).mono_settings ?_
            rintro ⟨i, b⟩ hib
            rcases mem_union.mp hib with hA | hQ'
            · by_cases hix : i = x
              · subst hix
                rcases bool_cases b c with rfl | rfl
                · exact (not_both hA hAx).elim
                · exact mem_union_left _ (mem_insert_self _ _)
              · have hiU : i ∈ U := mem_erase.mpr ⟨hix, hsupp hA⟩
                have hb : w i = b := hw (i, b) hA
                exact mem_union_right _ (mem_image.mpr ⟨i, hiU, by rw [hb]⟩)
            · obtain ⟨hne, hmem⟩ := mem_erase.mp hQ'
              have hix : i ≠ x := by
                intro hix
                subst hix
                rcases bool_cases b c with rfl | rfl
                · exact hne rfl
                · exact h1 hmem
              exact mem_union_left _ (mem_insert_of_mem (hkeep Q hQH i b hmem hix))
      · -- faces that do not read `x` are untouched
        refine .conflict (hHB hQH) ?_
        rintro ⟨i, b⟩ hib
        have hix : i ≠ x := by
          intro hix
          subst hix
          rcases bool_cases b c with rfl | rfl
          · exact h2 hib
          · exact h1 hib
        exact hkeep Q hQH i b hib hix

/-! ### A RAT line with one spare name -/

/-- **A RAT line with ONE spare name and a wide definition.** If no face of `H` and not `A`
reads `s`, and `A` passes the RAT check on `x := c`, then from `H` with the wide definition
`s ↔ (x = c) ∨ (A without x is violated)` the family `insert A H` is reached by RUP lines
(as sieve derivations), erasures and a binary renaming. -/
theorem rat_wide {H : Finset (Pattern M)} {A : Pattern M} {x s : Fin M} {c : Bool}
    (hsx : s ≠ x) (hHs : ∀ Q ∈ H, s ∉ Q.support) (hAs : s ∉ A.support)
    (hAx : (x, !c) ∈ A.fixed)
    (hrat : ∀ P ∈ H, (x, c) ∈ P.fixed → UnitRefutable H (A.fixed ∪ P.fixed.erase (x, c))) :
    Reach (H ∪ wideOr s x c (A.support.erase x) (A.cornerWith fun _ => false)) (insert A H)
      (2 * ((H.card + 1) * (M + 1)) + 4 * H.card + M + 14) := by
  set W := wideOr s x c (A.support.erase x) (A.cornerWith fun _ => false) with hWdef
  set S0 := H ∪ W with hS0
  have hK : ∀ Q ∈ (insert A H).image (ren x s), Sv S0 Q (M + 1) := by
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hQ'
    exact Sv.rup (rup_target hsx hHs hAs hAx hrat subset_union_left subset_union_right Q hQ)
      subset_rfl
  obtain ⟨G₂, h2, h3, h4⟩ := Sv.all _ hK S0 subset_rfl
  have h5 := Reach.restrict h3
  have hKx : ∀ Q ∈ (insert A H).image (ren x s), x ∉ Q.support := by
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hQ'
    rw [mem_support_ren, Equiv.swap_apply_left]
    rcases mem_insert.mp hQ with rfl | hP
    · exact hAs
    · exact hHs Q hP
  have h9 := rename_reach hsx.symm hKx
  have hback : ((insert A H).image (ren x s)).image (ren x s) = insert A H := by
    rw [image_image]
    conv_rhs => rw [← image_id (s := insert A H)]
    exact image_congr fun P _ => ren_ren x s P
  rw [hback] at h9
  have hcU := card_le_cube (A.support.erase x)
  have hcW : W.card ≤ (A.support.erase x).card + 2 := card_wideOr_le _ _ _ _ _
  have hc0 : S0.card ≤ H.card + W.card := card_union_le _ _
  have hc2 := h4.card_le
  have hcK : ((insert A H).image (ren x s)).card ≤ H.card + 1 :=
    card_image_le.trans (card_insert_le _ _)
  have hX : ((insert A H).image (ren x s)).card * (M + 1) ≤ (H.card + 1) * (M + 1) :=
    Nat.mul_le_mul_right _ hcK
  refine (((h4.trans h5).trans h9)).mono ?_
  generalize ((insert A H).image (ren x s)).card * (M + 1) = X at *
  generalize (H.card + 1) * (M + 1) = X' at *
  omega

/-! ### In-place ER with wide definitions -/

/-- **`IPER_w`**: sieve steps, erasures, binary definitions of unread names, and wide
definitions `z ↔ (x = c) ∨ ⋀_{j∈U} (j = w j)` of unread names (cost `|U| + 2`, the number of
clauses). -/
inductive ERW (base : Finset (Pattern M)) : Finset (Pattern M) → ℕ → Prop where
  | start : ERW base base 0
  | sieve {G : Finset (Pattern M)} {k : ℕ} {A : Pattern M} : ERW base G k →
      FamilySieveStep G A → ERW base (insert A G) (k + 1)
  | del {G : Finset (Pattern M)} {k : ℕ} (P : Pattern M) : ERW base G k →
      ERW base (G.erase P) (k + 1)
  | define {G : Finset (Pattern M)} {k : ℕ} (z a b : Fin M) (g : Bool → Bool → Bool) :
      ERW base G k → a ≠ z → b ≠ z → (∀ Q ∈ G, z ∉ Q.support) →
      ERW base (G ∪ defBlankets z a b g) (k + 4)
  | wdefine {G : Finset (Pattern M)} {k : ℕ} (z x : Fin M) (c : Bool) (U : Finset (Fin M))
      (w : Vertex M) : ERW base G k → z ≠ x → z ∉ U → x ∉ U → (∀ Q ∈ G, z ∉ Q.support) →
      ERW base (G ∪ wideOr z x c U w) (k + (U.card + 2))

theorem ERW.trans {A B C : Finset (Pattern M)} {j k : ℕ} (h : ERW A B j) (h' : ERW B C k) :
    ERW A C (j + k) := by
  induction h' with
  | start => simpa using h
  | sieve _ hs ih => rw [← Nat.add_assoc]; exact ih.sieve hs
  | del P _ ih => rw [← Nat.add_assoc]; exact ih.del P
  | define z a b g _ ha hb hz ih => rw [← Nat.add_assoc]; exact ih.define z a b g ha hb hz
  | wdefine z x c U w _ hzx hzU hxU hz ih =>
    rw [← Nat.add_assoc]; exact ih.wdefine z x c U w hzx hzU hxU hz

theorem ERW.of_erLive {A B : Finset (Pattern M)} {k : ℕ} (h : ERLive univ A B k) : ERW A B k := by
  induction h with
  | start => exact .start
  | sieve _ hs ih => exact ih.sieve hs
  | del P _ ih => exact ih.del P
  | define z a b g _ _ ha hb hz ih => exact ih.define z a b g ha hb hz

/-- An `IPER_w` run of at most `j` steps. -/
def WReach (G G' : Finset (Pattern M)) (j : ℕ) : Prop := ∃ j', j' ≤ j ∧ ERW G G' j'

theorem WReach.mono {G G' : Finset (Pattern M)} {j j' : ℕ} (h : WReach G G' j) (hj : j ≤ j') :
    WReach G G' j' := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi.trans hj, h⟩

theorem WReach.trans {A B C : Finset (Pattern M)} {j k : ℕ} (h : WReach A B j)
    (h' : WReach B C k) : WReach A C (j + k) := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨i', hi', h'⟩ := h'
  exact ⟨i + i', by omega, h.trans h'⟩

theorem WReach.of_reach {A B : Finset (Pattern M)} {k : ℕ} (h : Reach A B k) : WReach A B k := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi, ERW.of_erLive h⟩

/-- The cost of one replayed step with one spare name. -/
def wcost (M h : ℕ) : ℕ := 2 * ((h + 1) * (M + 1)) + 4 * h + 2 * M + 20

theorem wcost_mono (M : ℕ) {h h' : ℕ} (hh : h ≤ h') : wcost M h ≤ wcost M h' := by
  unfold wcost
  have := Nat.mul_le_mul_right (M + 1) (show h + 1 ≤ h' + 1 by omega)
  omega

theorem le_wcost (M h : ℕ) : h + 2 * (M + 1) ≤ wcost M h := by
  unfold wcost
  have := Nat.le_mul_of_pos_right (h + 1) (show 0 < M + 1 by omega)
  omega

/-- **A RAT line in `IPER_w` with one spare name.** -/
theorem wreach_rat_step {H : Finset (Pattern M)} {A : Pattern M} {x s : Fin M} {c : Bool}
    (hsx : s ≠ x) (hHs : ∀ Q ∈ H, s ∉ Q.support) (hAs : s ∉ A.support)
    (hAx : (x, !c) ∈ A.fixed)
    (hrat : ∀ P ∈ H, (x, c) ∈ P.fixed → UnitRefutable H (A.fixed ∪ P.fixed.erase (x, c))) :
    WReach H (insert A H) (wcost M H.card) := by
  have hsU : s ∉ A.support.erase x := fun h => hAs (mem_of_mem_erase h)
  have hxU : x ∉ A.support.erase x := fun h => (mem_erase.mp h).1 rfl
  have h1 : WReach H (H ∪ wideOr s x c (A.support.erase x) (A.cornerWith fun _ => false))
      ((A.support.erase x).card + 2) :=
    by
      have h0 := ERW.wdefine (base := H) s x c (A.support.erase x)
        (A.cornerWith fun _ => false) ERW.start hsx hsU hxU hHs
      rw [Nat.zero_add] at h0
      exact ⟨_, le_rfl, h0⟩
  have h2 := WReach.of_reach (rat_wide hsx hHs hAs hAx hrat)
  have hcU := card_le_cube (A.support.erase x)
  refine (h1.trans h2).mono ?_
  unfold wcost
  omega

/-- **DRAT⁻ on `n` names is replayed by `IPER_w` on `n + 1` names.** A DRAT⁻ derivation of `k`
steps from `F` to `G` on the `n`-cube gives an `IPER_w` run on the `(n + 1)`-cube from the lifted
`F` to the lifted `G`, with at most `k · wcost (n + 1) (|F| + m)` steps, for any `m ≥ k`. -/
theorem wreach_of_dratMinus {n : ℕ} {F G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked OneLitOrId F G k) : ∀ m, k ≤ m →
      WReach (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n 1))))
        (G.image (Pattern.lift (cubeEmb (Nat.le_add_right n 1))))
        (k * wcost (n + 1) (F.card + m)) := by
  set e : Fin n ↪ Fin (n + 1) := cubeEmb (Nat.le_add_right n 1) with he
  induction h with
  | start => exact fun m _ => ⟨0, Nat.zero_le _, by simpa using ERW.start⟩
  | @sieve G k A hprev hstep ih =>
    intro m hm
    have h1 := ih m (by omega)
    rw [image_insert]
    refine (h1.trans (WReach.of_reach (Reach.sieve (hstep.lift e)))).mono ?_
    have := le_wcost (n + 1) (F.card + m)
    rw [Nat.add_one_mul]
    omega
  | @subst G k A σ hσ hprev hcheck ih =>
    intro m hm
    have h1 := ih m (by omega)
    have hcard : (G.image (Pattern.lift e)).card ≤ F.card + m :=
      card_image_le.trans ((FreeCost.DelChecked.card_le hprev).trans (by omega))
    have hle := le_wcost (n + 1) (F.card + m)
    rw [image_insert]
    have hstep : WReach (G.image (Pattern.lift e)) (insert (A.lift e) (G.image (Pattern.lift e)))
        (wcost (n + 1) (F.card + m)) := by
      have hrup : ∀ s : Finset (Fin n × Bool), UnitRefutable G s → s ⊆ A.fixed →
          WReach (G.image (Pattern.lift e)) (insert (A.lift e) (G.image (Pattern.lift e)))
            (wcost (n + 1) (F.card + m)) := fun s hs hsub =>
        WReach.of_reach ((rup_reach (hs.lift e) (image_subset_image hsub)).mono (by omega))
      rcases hσ with rfl | ⟨x, c, rfl⟩
      · rcases hcheck A (mem_insert_self _ _) with hk | hu
        · obtain ⟨ib, -, hk⟩ := hk
          simp [LitSubst.id] at hk
        · rw [pull_id, union_self] at hu
          exact hrup _ hu subset_rfl
      · by_cases hAx : (x, !c) ∈ A.fixed
        · have hA' : (e x, !c) ∈ (A.lift e).fixed :=
            mem_image_of_mem (fun ib : Fin n × Bool => (e ib.1, ib.2)) hAx
          have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ e x := by
            intro h
            have := congrArg Fin.val h
            simp only [he, cubeEmb, Function.Embedding.coeFn_mk, Fin.val_castLE] at this
            omega
          have hun : ∀ Q ∈ G.image (Pattern.lift e), (⟨n, by omega⟩ : Fin (n + 1)) ∉ Q.support := by
            intro Q hQ
            obtain ⟨P, -, rfl⟩ := mem_image.mp hQ
            exact unread_lift_ge _ P le_rfl
          refine (wreach_rat_step hne hun (unread_lift_ge _ A le_rfl) hA' ?_).mono
            (wcost_mono _ hcard)
          intro P' hP' hPx'
          obtain ⟨P, hP, rfl⟩ := mem_image.mp hP'
          have hPx : (x, c) ∈ P.fixed := by
            obtain ⟨⟨j, d⟩, hj, heq⟩ := mem_image.mp hPx'
            simp only [Prod.mk.injEq] at heq
            rw [← e.injective heq.1, ← heq.2]
            exact hj
          rcases hcheck P (mem_insert_of_mem hP) with hk | hu
          · have := constAt_kills_iff.mp hk
            exact absurd (by cases c <;> simp_all) (P.consistent x)
          · rw [pull_constAt_eq_filter] at hu
            refine (hu.lift e).mono_settings ?_
            intro y hy
            obtain ⟨⟨j, d⟩, hjd, rfl⟩ := mem_image.mp hy
            rcases mem_union.mp hjd with h | h
            · exact mem_union_left _ (mem_image_of_mem _ h)
            · obtain ⟨h, hne'⟩ := mem_filter.mp h
              exact mem_union_right _ (mem_erase.mpr ⟨fun heq =>
                hne' (e.injective (Prod.ext_iff.mp heq).1), mem_image_of_mem _ h⟩)
        · rcases hcheck A (mem_insert_self _ _) with hk | hu
          · exact absurd (constAt_kills_iff.mp hk) hAx
          · rw [pull_constAt_eq_filter] at hu
            exact hrup _ hu (union_subset subset_rfl (filter_subset _ _))
    refine (h1.trans hstep).mono ?_
    rw [Nat.add_one_mul]
  | @del G k P hprev ih =>
    intro m hm
    have h1 := ih m (by omega)
    have hcard : (G.image (Pattern.lift e)).card ≤ F.card + m :=
      card_image_le.trans ((FreeCost.DelChecked.card_le hprev).trans (by omega))
    have hle := le_wcost (n + 1) (F.card + m)
    have h2 := Reach.restrict (image_subset_image (f := Pattern.lift e) (erase_subset P G))
    refine (h1.trans (WReach.of_reach h2)).mono ?_
    rw [Nat.add_one_mul]
    omega

/-- **Theorem (one spare name with wide definitions).** A DRAT⁻ refutation of `F` (on the
`n`-cube) with `k` steps gives an `IPER_w` refutation of `F` placed on the first `n` variables of
the `(n + 1)`-cube, with at most `k · wcost (n + 1) (|F| + k)` steps, i.e.
`O(k · n · (|F| + k))`. -/
theorem erw_of_dratMinus {n : ℕ} {F G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked OneLitOrId F G k) (he : Pattern.empty n ∈ G) :
    ∃ (G' : Finset (Pattern (n + 1))) (k' : ℕ),
      ERW (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n 1)))) G' k' ∧
        Pattern.empty (n + 1) ∈ G' ∧ k' ≤ k * wcost (n + 1) (F.card + k) := by
  obtain ⟨k', hk', hrun⟩ := wreach_of_dratMinus h k le_rfl
  refine ⟨_, k', hrun, ?_, hk'⟩
  rw [← lift_empty (cubeEmb (Nat.le_add_right n 1))]
  exact mem_image_of_mem _ he

/-- **Clause-level form.** A DRAT⁻ refutation (Buss–Thapen `DRefutes .RAT`) of a tautology-free
CNF `F` on `n` variables with `k` steps gives an `IPER_w` refutation of `F`, read on the
`(n + 1)`-cube, with at most `k · wcost (n + 1) (|F| + k)` steps. -/
theorem erw_of_dRefutes {n : ℕ} (F : CNF n) (E : List (DStep n)) (hF : ∀ C ∈ F, ¬ Taut C)
    (hE : DRefutes .RAT F E) :
    ∃ (G' : Finset (Pattern (n + 1))) (k' : ℕ),
      ERW ((Clausal.pats F).image (Pattern.lift (cubeEmb (Nat.le_add_right n 1)))) G' k' ∧
        Pattern.empty (n + 1) ∈ G' ∧ k' ≤ E.length * wcost (n + 1) (F.card + E.length) := by
  obtain ⟨G, k, hG, he, hk⟩ := Clausal.ER.delChecked_of_dRefutation (base := Clausal.pats F)
    E F 0 .start ((dRefutes_iff .RAT F E).mp hE)
  obtain ⟨G', k', hG', he', hk'⟩ := erw_of_dratMinus hG he
  refine ⟨G', k', hG', he', hk'.trans ?_⟩
  rw [Nat.zero_add] at hk
  rw [Clausal.ER.card_pats hF] at *
  exact Nat.mul_le_mul hk (wcost_mono _ (by omega))

/-! ### Conversely: `IPER_w` runs are DRAT⁻ runs on the same cube -/

theorem mem_wW1 {z x : Fin M} {c : Bool} {w : Vertex M} (hzx : z ≠ x) :
    (z, !c) ∈ (wW1 z x c w).fixed ∧ (x, c) ∈ (wW1 z x c w).fixed := by
  refine ⟨HelperDepth.mem_slice_fixed.mpr ⟨by simp, by simp⟩,
    HelperDepth.mem_slice_fixed.mpr ⟨by simp, ?_⟩⟩
  simp [Function.update_of_ne hzx.symm]

theorem mem_wW2 {z : Fin M} {c : Bool} {U : Finset (Fin M)} {w : Vertex M} (hzU : z ∉ U) :
    (z, !c) ∈ (wW2 z c U w).fixed ∧ ∀ j ∈ U, (j, w j) ∈ (wW2 z c U w).fixed := by
  refine ⟨HelperDepth.mem_slice_fixed.mpr ⟨by simp, by simp⟩, fun j hj =>
    HelperDepth.mem_slice_fixed.mpr ⟨mem_insert_of_mem hj, ?_⟩⟩
  have : j ≠ z := fun h => hzU (h ▸ hj)
  simp [Function.update_of_ne this]

theorem mem_wW3 {z x : Fin M} {c : Bool} {w : Vertex M} {j : Fin M} (hzx : z ≠ x)
    (hjz : j ≠ z) (hjx : j ≠ x) :
    (z, c) ∈ (wW3 z x c w j).fixed ∧ (x, !c) ∈ (wW3 z x c w j).fixed ∧
      (j, !w j) ∈ (wW3 z x c w j).fixed := by
  refine ⟨HelperDepth.mem_slice_fixed.mpr ⟨by simp, by simp⟩,
    HelperDepth.mem_slice_fixed.mpr ⟨by simp, ?_⟩, HelperDepth.mem_slice_fixed.mpr ⟨by simp, ?_⟩⟩
  · simp [Function.update_of_ne hzx.symm]
  · simp [Function.update_of_ne hjz, Function.update_of_ne hjx]

/-- **A wide definition face is a RAT line on its defined variable**, with a one-constant
witness, against any family whose faces either do not read `z` or are wide definition faces. -/
theorem srCheck_wideOr_const {H : Finset (Pattern M)} {z x : Fin M} {c : Bool}
    {U : Finset (Fin M)} {w : Vertex M} (hzx : z ≠ x) (hzU : z ∉ U) (hxU : x ∉ U)
    (hH : ∀ Q ∈ H, z ∉ Q.support ∨ Q ∈ wideOr z x c U w) {P : Pattern M}
    (hP : P ∈ wideOr z x c U w) : ∃ d, SRCheck H P (constAt z d) := by
  have hsupp : ∀ {Q : Pattern M} {i : Fin M} {b : Bool}, (i, b) ∈ Q.fixed → i ∈ Q.support :=
    fun h => (Pattern.mem_support_iff _ _).mpr ⟨_, h⟩
  have hjz : ∀ j ∈ U, j ≠ z := fun j hj h => hzU (h ▸ hj)
  have hjx : ∀ j ∈ U, j ≠ x := fun j hj h => hxU (h ▸ hj)
  -- the faces reading `z` with `z = c` are the `W3`, with `z = !c` the `W1, W2`
  have hpos : ∀ Q ∈ H, (z, c) ∈ Q.fixed → ∃ j ∈ U, Q = wW3 z x c w j := by
    intro Q hQ hz
    rcases hH Q hQ with hn | hd
    · exact absurd (hsupp hz) hn
    rcases mem_insert.mp hd with rfl | hd
    · exact (not_both hz (mem_wW1 hzx).1).elim
    rcases mem_insert.mp hd with rfl | hd
    · exact (not_both hz (mem_wW2 hzU).1).elim
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    exact ⟨j, hj, rfl⟩
  have hneg : ∀ Q ∈ H, (z, !c) ∈ Q.fixed → Q = wW1 z x c w ∨ Q = wW2 z c U w := by
    intro Q hQ hz
    rcases hH Q hQ with hn | hd
    · exact absurd (hsupp hz) hn
    rcases mem_insert.mp hd with rfl | hd
    · exact Or.inl rfl
    rcases mem_insert.mp hd with rfl | hd
    · exact Or.inr rfl
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    exact (not_both (mem_wW3 hzx (hjz j hj) (hjx j hj)).1 (by simpa using hz)).elim
  rcases mem_insert.mp hP with rfl | hP
  · refine ⟨c, srCheck_const_of (mem_wW1 hzx).1 fun Q hQ hz => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hpos Q hQ hz
    exact ⟨(x, !c), (mem_wW3 hzx (hjz j hj) (hjx j hj)).2.1, hzx.symm, by
      simpa using (mem_wW1 hzx).2⟩
  rcases mem_insert.mp hP with rfl | hP
  · refine ⟨c, srCheck_const_of (mem_wW2 hzU).1 fun Q hQ hz => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hpos Q hQ hz
    exact ⟨(j, !w j), (mem_wW3 hzx (hjz j hj) (hjx j hj)).2.2, hjz j hj, by
      simpa using (mem_wW2 hzU).2 j hj⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hP
  have h3 := mem_wW3 (c := c) (w := w) hzx (hjz j hj) (hjx j hj)
  refine ⟨!c, srCheck_const_of (by simpa using h3.1) fun Q hQ hz => ?_⟩
  rcases hneg Q hQ hz with rfl | rfl
  · exact ⟨(x, c), (mem_wW1 hzx).2, hzx.symm, h3.2.1⟩
  · exact ⟨(j, w j), (mem_wW2 hzU).2 j hj, hjz j hj, by simpa using h3.2.2⟩

/-- Adding a wide definition of an unread variable, one face at a time, each as a RAT line. -/
theorem wdefine_rat {base G : Finset (Pattern M)} {z x : Fin M} {c : Bool}
    {U : Finset (Fin M)} {w : Vertex M} (hzx : z ≠ x) (hzU : z ∉ U) (hxU : x ∉ U)
    (hG : ∀ Q ∈ G, z ∉ Q.support) :
    ∀ (D : List (Pattern M)) {k : ℕ}, (∀ P ∈ D, P ∈ wideOr z x c U w) →
      DelChecked OneLitOrId base G k →
        DelChecked OneLitOrId base (G ∪ D.toFinset) (k + D.length)
  | [], _, _, h => by simpa using h
  | P :: D, k, hD, h => by
    rw [union_toFinset_cons, List.length_cons, ← add_assoc]
    have ih := wdefine_rat hzx hzU hxU hG D (fun Q hQ => hD Q (List.mem_cons_of_mem _ hQ)) h
    obtain ⟨d, hd⟩ := srCheck_wideOr_const (H := G ∪ D.toFinset) hzx hzU hxU
      (fun Q hQ => by
        rcases mem_union.mp hQ with hQ | hQ
        · exact Or.inl (hG Q hQ)
        · exact Or.inr (hD Q (List.mem_cons_of_mem _ (List.mem_toFinset.mp hQ))))
      (hD P List.mem_cons_self)
    exact .subst (constAt z d) (oneLitOrId_const _ _ _) ih hd

/-- **`IPER_w` lies in DRAT⁻ on the same cube**: every `IPER_w` run is a DRAT⁻ derivation
(`DelChecked OneLitOrId`, no new variable) with at most as many steps. -/
theorem ERW.dratMinus {base G : Finset (Pattern M)} {k : ℕ} (h : ERW base G k) :
    ∃ k', k' ≤ k ∧ DelChecked OneLitOrId base G k' := by
  induction h with
  | start => exact ⟨0, le_rfl, .start⟩
  | sieve _ hs ih =>
    obtain ⟨k', hk', h'⟩ := ih
    exact ⟨k' + 1, by omega, .sieve h' hs⟩
  | del P _ ih =>
    obtain ⟨k', hk', h'⟩ := ih
    exact ⟨k' + 1, by omega, .del P h'⟩
  | define z a b g _ ha hb hz ih =>
    obtain ⟨k', hk', h'⟩ := ih
    have h2 := define_rat (fun A x c => oneLitOrId_const A x c) ha hb (g := g) hz
      (defBlankets z a b g).toList (fun P hP => mem_toList.mp hP) h'
    rw [toList_toFinset, length_toList] at h2
    exact ⟨_, by have := card_defBlankets_le z a b g; omega, h2⟩
  | wdefine z x c U w _ hzx hzU hxU hz ih =>
    obtain ⟨k', hk', h'⟩ := ih
    have h2 := wdefine_rat (c := c) (w := w) hzx hzU hxU hz (wideOr z x c U w).toList
      (fun P hP => mem_toList.mp hP) h'
    rw [toList_toFinset, length_toList] at h2
    exact ⟨_, by have := card_wideOr_le z x c U w; omega, h2⟩

/-! ### Back to `n` names: one Davis–Putnam spare elimination -/

theorem run_add {N : ℕ} {I : CNF N → Clause N → Prop} {V : Fin N → Prop} {Γ Γ' : CNF N}
    {C : Clause N} (h1 : ¬ Taut C) (h2 : ∀ l ∈ C, V l.1) (h3 : I Γ C) (h4 : insert C Γ = Γ') :
    SpareElimination.Run I V Γ [.add C] Γ' := by
  unfold SpareElimination.Run SpareElimination.Run
  exact ⟨h1, h2, h3, h4⟩

theorem run_del {N : ℕ} {I : CNF N → Clause N → Prop} {V : Fin N → Prop} {Γ Γ' : CNF N}
    {C : Clause N} (h1 : C ∈ Γ) (h2 : Γ.erase C = Γ') :
    SpareElimination.Run I V Γ [.del C] Γ' := by
  unfold SpareElimination.Run SpareElimination.Run
  exact ⟨h1, h2⟩

/-- A `DelChecked OneLitOrId` derivation is a run of Buss–Thapen RAT steps, with no restriction
on the variables. -/
theorem run_of_delChecked {N : ℕ} {base G : Finset (Pattern N)} {k : ℕ}
    (h : DelChecked OneLitOrId base G k) :
    ∃ E : List (DStep N), SpareElimination.Run (Step .RAT) (fun _ => True)
      (Systems.cnfOf base) E (Systems.cnfOf G) ∧ E.length ≤ k := by
  classical
  induction h with
  | start => exact ⟨[], rfl, le_rfl⟩
  | @sieve G k A _ hstep ih =>
    obtain ⟨E, hE, hl⟩ := ih
    refine ⟨E ++ [.add (Clausal.clauseOf A)], SpareElimination.run_append hE
      (run_add (Clausal.not_tautology_clauseOf A) (fun _ _ => trivial)
        (Or.inl (Systems.rup_of_sieve hstep)) (Systems.cnfOf_insert A G).symm), by simp; omega⟩
  | @subst G k A σ hσ _ hcheck ih =>
    obtain ⟨E, hE, hl⟩ := ih
    refine ⟨E ++ [.add (Clausal.clauseOf A)], SpareElimination.run_append hE
      (run_add (Clausal.not_tautology_clauseOf A) (fun _ _ => trivial)
        (Systems.inference_of_ucls (R := .RAT) (Or.inl hσ) hcheck)
        (Systems.cnfOf_insert A G).symm), by simp; omega⟩
  | @del G k P _ ih =>
    obtain ⟨E, hE, hl⟩ := ih
    by_cases hP : P ∈ G
    · refine ⟨E ++ [.del (Clausal.clauseOf P)], SpareElimination.run_append hE
        (run_del (mem_image_of_mem _ hP) (Systems.cnfOf_erase G P).symm), by simp; omega⟩
    · rw [erase_eq_of_notMem hP]
      exact ⟨E, hE, by omega⟩

/-- **`IPER_w(n + 1)` → DRAT⁻(n).** If every variable occurs in the tautology-free CNF `F`, an
`IPER_w` refutation of `F` read on the `(n + 1)`-cube with `k` steps gives a DRAT⁻ refutation of
`F` on its own variables with at most `elimBound |F| k` steps (one Davis–Putnam spare
elimination, cubic per step). -/
theorem dratMinus_of_erw {n : ℕ} {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C)
    (hocc : ∀ x, Occurs F x) {G : Finset (Pattern (n + 1))} {k : ℕ}
    (h : ERW ((Clausal.pats F).image (Pattern.lift (cubeEmb (Nat.le_add_right n 1)))) G k)
    (he : Pattern.empty (n + 1) ∈ G) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ SpareElimination.elimBound F.card k := by
  classical
  obtain ⟨k', hk', hd⟩ := h.dratMinus
  obtain ⟨E, hE, hl⟩ := run_of_delChecked hd
  have hbase : Systems.cnfOf ((Clausal.pats F).image
      (Pattern.lift (cubeEmb (Nat.le_add_right n 1)))) = embed (Nat.le_add_right n 1) F := by
    rw [← Systems.embed_cnfOf, cnfOf_pats hF]
  rw [hbase] at hE
  have hf : Function.Injective (Fin.castLE (Nat.le_add_right n 1)) := Fin.castLE_injective _
  have hF' : SpareElimination.TautFree (embed (Nat.le_add_right n 1) F) := by
    intro D hD
    rw [SpareElimination.embed_eq_mapF] at hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    exact fun ht => hF C hC ((SpareElimination.taut_map hf).mp ht)
  set p : Fin (n + 1) := ⟨n, by omega⟩ with hp
  obtain ⟨E', Γ'', hE', he'', hl'⟩ := SpareElimination.elim_or_skip p hF'
    (W := fun _ => True) (fun _ _ _ _ => trivial) hE (Systems.empty_mem_cnfOf he)
  have hocc' : ∀ x : Fin (n + 1), (x ≠ p ∨ Occurs (embed (Nat.le_add_right n 1) F) p) →
      Occurs (embed (Nat.le_add_right n 1) F) x := by
    rintro x (hx | hx)
    · have hxn : x.val < n := by
        have := x.isLt
        have : x.val ≠ n := fun h => hx (Fin.ext h)
        omega
      have e : x = Fin.castLE (Nat.le_add_right n 1) ⟨x.val, hxn⟩ := Fin.ext rfl
      rw [e, SpareElimination.embed_eq_mapF]
      exact (SpareElimination.occurs_mapF hf).mpr (hocc _)
    · by_cases hxp : x = p
      · rw [hxp]; exact hx
      · have hxn : x.val < n := by
          have := x.isLt
          have : x.val ≠ n := fun h => hxp (Fin.ext h)
          omega
        have e : x = Fin.castLE (Nat.le_add_right n 1) ⟨x.val, hxn⟩ := Fin.ext rfl
        rw [e, SpareElimination.embed_eq_mapF]
        exact (SpareElimination.occurs_mapF hf).mpr (hocc _)
  have hrun := SpareElimination.run_mono (fun _ _ _ h => h) (fun x hx => hocc' x hx.2) hE'
  have hdr : Systems.DRefutation .RAT (embed (Nat.le_add_right n 1) F) E' :=
    (SpareElimination.dRefutationOf_iff E' _).mpr ⟨Γ'', hrun, he''⟩
  rw [SpareElimination.embed_eq_mapF] at hdr
  obtain ⟨E'', hE'', hl''⟩ := SpareElimination.dRefutation_unmap hf hdr
  refine ⟨E'', dRefutes_of_bt hE'', ?_⟩
  have hc : (embed (Nat.le_add_right n 1) F).card ≤ F.card := card_image_le
  rw [hl'']
  exact hl'.trans (SpareElimination.elimBound_mono hc (hl.trans hk'))

/-! ### Width-two RAT lines need only binary definitions: DRAT⁻₂(n) inside IPER(n + 1) -/

/-- A face all of whose corners break a binary definition is one sieve step away from the
definition faces, by splitting along a variable that pins both halves. -/
theorem sv_of_blankets {G : Finset (Pattern M)} {z a b : Fin M} {g : Bool → Bool → Bool}
    (hD : defBlankets z a b g ⊆ G) (haz : a ≠ z) (hbz : b ≠ z) {W : Pattern M} (i : Fin M)
    (hfix : ∀ d : Bool, ∃ α β γ : Bool, (a = b → β = γ) ∧ α ≠ g β γ ∧
      ∀ v : Vertex M, W.Covers v → v i = d → v z = α ∧ v a = β ∧ v b = γ) :
    Sv G W 1 := by
  have h : ∀ d : Bool, ∃ P ∈ G, ∀ v : Vertex M, W.Covers v → v i = d → P.Covers v := by
    intro d
    obtain ⟨α, β, γ, hab, hne, hv⟩ := hfix d
    obtain ⟨P, hP, hc⟩ := blanket_covers hD haz hbz hab hne
    exact ⟨P, hP, fun v hW hvi => by
      obtain ⟨h1, h2, h3⟩ := hv v hW hvi
      exact hc v h1 h2 h3⟩
  exact Sv.split i true (h true) (h false)

theorem covers_wW1 {z x : Fin M} {c : Bool} {w v : Vertex M} (hzx : z ≠ x)
    (h : (wW1 z x c w).Covers v) : v z = !c ∧ v x = c :=
  ⟨h _ (mem_wW1 hzx).1, h _ (mem_wW1 hzx).2⟩

theorem covers_wW3 {z x : Fin M} {c : Bool} {w v : Vertex M} {j : Fin M} (hzx : z ≠ x)
    (hjz : j ≠ z) (hjx : j ≠ x) (h : (wW3 z x c w j).Covers v) :
    v z = c ∧ v x = !c ∧ v j = !w j :=
  ⟨h _ (mem_wW3 hzx hjz hjx).1, h _ (mem_wW3 hzx hjz hjx).2.1, h _ (mem_wW3 hzx hjz hjx).2.2⟩

/-- Reaching the wide definition from a binary one: every face of `wideOr` is one sieve step
from the binary definition faces; the leftover faces are erased. -/
theorem reach_wideOr_of_sv {G : Finset (Pattern M)} {z a b x : Fin M} {c : Bool}
    {U : Finset (Fin M)} {w : Vertex M} {g : Bool → Bool → Bool} (haz : a ≠ z) (hbz : b ≠ z)
    (hG : ∀ Q ∈ G, z ∉ Q.support)
    (hsv : ∀ W ∈ wideOr z x c U w, Sv (G ∪ defBlankets z a b g) W 1) (hU : U.card ≤ 1) :
    Reach G (G ∪ wideOr z x c U w) (G.card + 20) := by
  have h1 := Reach.define (G := G) z a b g haz hbz hG
  obtain ⟨G₂, h2, h3, h4⟩ := Sv.all _ hsv _ subset_rfl
  have hsub : G ∪ wideOr z x c U w ⊆ G₂ := union_subset (subset_union_left.trans h2) h3
  have h5 := Reach.restrict hsub
  have hc1 : (G ∪ defBlankets z a b g).card ≤ G.card + 4 :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_defBlankets_le z a b g) _)
  have hcW := card_wideOr_le z x c U w
  have hc2 := h4.card_le
  rw [mul_one] at h4 hc2
  refine ((h1.trans h4).trans h5).mono ?_
  omega

/-- **A wide definition with `|U| ≤ 1` is a binary definition.** From `G` (not reading `z`) the
family `G ∪ wideOr z x c U w` is reached by one binary definition, sieve steps and erasures. -/
theorem reach_wideOr_small {G : Finset (Pattern M)} {z x : Fin M} {c : Bool}
    {U : Finset (Fin M)} {w : Vertex M} (hzx : z ≠ x) (hzU : z ∉ U) (hxU : x ∉ U)
    (hU : U.card ≤ 1) (hG : ∀ Q ∈ G, z ∉ Q.support) :
    Reach G (G ∪ wideOr z x c U w) (G.card + 20) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · -- `z ↔ c`, the constant gate on `x, x`
    refine reach_wideOr_of_sv (a := x) (b := x) (g := fun _ _ => c) hzx.symm hzx.symm hG
      (fun W hW => ?_) hU
    have hD : defBlankets z x x (fun _ _ => c) ⊆ G ∪ defBlankets z x x (fun _ _ => c) :=
      subset_union_right
    rcases mem_insert.mp hW with rfl | hW
    · refine sv_of_blankets hD hzx.symm hzx.symm x fun d => ⟨!c, c, c, fun _ => rfl,
        by cases c <;> simp, fun v hv _ => ?_⟩
      obtain ⟨h1, h2⟩ := covers_wW1 hzx hv
      exact ⟨h1, h2, h2⟩
    rcases mem_insert.mp hW with rfl | hW
    · refine sv_of_blankets hD hzx.symm hzx.symm x fun d => ⟨!c, d, d, fun _ => rfl,
        by cases c <;> simp, fun v hv hvx => ⟨?_, hvx, hvx⟩⟩
      exact hv _ (mem_wW2 hzU).1
    · simp at hW
  · have hUj : U = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj, fun k hk => Finset.card_le_one.mp hU k hk j hj⟩
    subst hUj
    have hjz : j ≠ z := fun h => hzU (h ▸ hj)
    have hjx : j ≠ x := fun h => hxU (h ▸ hj)
    set g : Bool → Bool → Bool := fun α β => if (α == c || β == w j) then c else !c with hg
    refine reach_wideOr_of_sv (a := x) (b := j) (g := g) hzx.symm hjz hG (fun W hW => ?_) hU
    have hD : defBlankets z x j g ⊆ G ∪ defBlankets z x j g := subset_union_right
    have hxj : x = j → ∀ β γ : Bool, β = γ := fun h => absurd h.symm hjx
    rcases mem_insert.mp hW with rfl | hW
    · refine sv_of_blankets hD hzx.symm hjz j fun d => ⟨!c, c, d, fun h => hxj h _ _,
        by simp [hg], fun v hv hvj => ?_⟩
      obtain ⟨h1, h2⟩ := covers_wW1 hzx hv
      exact ⟨h1, h2, hvj⟩
    rcases mem_insert.mp hW with rfl | hW
    · refine sv_of_blankets hD hzx.symm hjz x fun d => ⟨!c, d, w j, fun h => hxj h _ _,
        by simp [hg], fun v hv hvx => ⟨hv _ (mem_wW2 hzU).1, hvx, hv _ ((mem_wW2 hzU).2 j hj)⟩⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hW
      rw [mem_singleton.mp hk]
      refine sv_of_blankets hD hzx.symm hjz x fun _ => ⟨c, !c, !w j, fun h => hxj h _ _,
        by cases c <;> simp [hg], fun v hv _ => ?_⟩
      exact covers_wW3 hzx hjz hjx hv

/-- **DRAT⁻₂**: witnesses of DRAT⁻ (identity = RUP, or one constant = RAT), the RAT lines of
width at most two. -/
def NarrowRat (A : Pattern M) (σ : LitSubst M) : Prop :=
  σ = LitSubst.id M ∨ ((∃ x c, σ = constAt x c) ∧ A.fixed.card ≤ 2)

/-- The cost of one replayed step of DRAT⁻₂ in binary in-place ER with one spare name. -/
def ncost (M h : ℕ) : ℕ := 2 * ((h + 1) * (M + 1)) + 5 * h + 2 * M + 40

theorem ncost_mono (M : ℕ) {h h' : ℕ} (hh : h ≤ h') : ncost M h ≤ ncost M h' := by
  unfold ncost
  have := Nat.mul_le_mul_right (M + 1) (show h + 1 ≤ h' + 1 by omega)
  omega

theorem le_ncost (M h : ℕ) : h + 2 * (M + 1) ≤ ncost M h := by
  unfold ncost
  have := Nat.le_mul_of_pos_right (h + 1) (show 0 < M + 1 by omega)
  omega

/-- **A RAT line of width at most two with ONE spare name and binary definitions only.** -/
theorem reach_rat_step_narrow {H : Finset (Pattern M)} {A : Pattern M} {x s : Fin M} {c : Bool}
    (hsx : s ≠ x) (hHs : ∀ Q ∈ H, s ∉ Q.support) (hAs : s ∉ A.support)
    (hAx : (x, !c) ∈ A.fixed) (hw : A.fixed.card ≤ 2)
    (hrat : ∀ P ∈ H, (x, c) ∈ P.fixed → UnitRefutable H (A.fixed ∪ P.fixed.erase (x, c))) :
    Reach H (insert A H) (ncost M H.card) := by
  have hsU : s ∉ A.support.erase x := fun h => hAs (mem_of_mem_erase h)
  have hxU : x ∉ A.support.erase x := fun h => (mem_erase.mp h).1 rfl
  have hxA : x ∈ A.support := (Pattern.mem_support_iff _ _).mpr ⟨_, hAx⟩
  have hU : (A.support.erase x).card ≤ 1 := by
    rw [card_erase_of_mem hxA]
    have := A.support_card_le_width
    unfold Pattern.width at this
    omega
  have h1 := reach_wideOr_small (c := c) (w := A.cornerWith fun _ => false) hsx hsU hxU hU hHs
  have h2 := rat_wide hsx hHs hAs hAx hrat
  refine (h1.trans h2).mono ?_
  unfold ncost
  omega

/-- **DRAT⁻₂ on `n` names is replayed by binary in-place ER on `n + 1` names** (`ERLive univ`,
the paper's system, gates `g(a, b)` only): a derivation of `k` steps whose RAT lines have width
at most two gives a run with at most `k · ncost (n + 1) (|F| + m)` steps, for any `m ≥ k`. -/
theorem reach_of_narrowDratMinus {n : ℕ} {F G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked NarrowRat F G k) : ∀ m, k ≤ m →
      Reach (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n 1))))
        (G.image (Pattern.lift (cubeEmb (Nat.le_add_right n 1))))
        (k * ncost (n + 1) (F.card + m)) := by
  set e : Fin n ↪ Fin (n + 1) := cubeEmb (Nat.le_add_right n 1) with he
  induction h with
  | start => exact fun m _ => by simpa using Reach.refl _
  | @sieve G k A hprev hstep ih =>
    intro m hm
    have h1 := ih m (by omega)
    rw [image_insert]
    refine (h1.trans (Reach.sieve (hstep.lift e))).mono ?_
    have := le_ncost (n + 1) (F.card + m)
    rw [Nat.add_one_mul]
    omega
  | @subst G k A σ hσ hprev hcheck ih =>
    intro m hm
    have h1 := ih m (by omega)
    have hcard : (G.image (Pattern.lift e)).card ≤ F.card + m :=
      card_image_le.trans ((FreeCost.DelChecked.card_le hprev).trans (by omega))
    have hle := le_ncost (n + 1) (F.card + m)
    rw [image_insert]
    have hstep : Reach (G.image (Pattern.lift e)) (insert (A.lift e) (G.image (Pattern.lift e)))
        (ncost (n + 1) (F.card + m)) := by
      have hrup : ∀ s : Finset (Fin n × Bool), UnitRefutable G s → s ⊆ A.fixed →
          Reach (G.image (Pattern.lift e)) (insert (A.lift e) (G.image (Pattern.lift e)))
            (ncost (n + 1) (F.card + m)) := fun s hs hsub =>
        (rup_reach (hs.lift e) (image_subset_image hsub)).mono (by omega)
      rcases hσ with rfl | ⟨⟨x, c, rfl⟩, hwid⟩
      · rcases hcheck A (mem_insert_self _ _) with hk | hu
        · obtain ⟨ib, -, hk⟩ := hk
          simp [LitSubst.id] at hk
        · rw [pull_id, union_self] at hu
          exact hrup _ hu subset_rfl
      · by_cases hAx : (x, !c) ∈ A.fixed
        · have hA' : (e x, !c) ∈ (A.lift e).fixed :=
            mem_image_of_mem (fun ib : Fin n × Bool => (e ib.1, ib.2)) hAx
          have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ e x := by
            intro h
            have := congrArg Fin.val h
            simp only [he, cubeEmb, Function.Embedding.coeFn_mk, Fin.val_castLE] at this
            omega
          have hun : ∀ Q ∈ G.image (Pattern.lift e), (⟨n, by omega⟩ : Fin (n + 1)) ∉ Q.support := by
            intro Q hQ
            obtain ⟨P, -, rfl⟩ := mem_image.mp hQ
            exact unread_lift_ge _ P le_rfl
          have hwid' : (A.lift e).fixed.card ≤ 2 := card_image_le.trans hwid
          refine (reach_rat_step_narrow hne hun (unread_lift_ge _ A le_rfl) hA' hwid' ?_).mono
            (ncost_mono _ hcard)
          intro P' hP' hPx'
          obtain ⟨P, hP, rfl⟩ := mem_image.mp hP'
          have hPx : (x, c) ∈ P.fixed := by
            obtain ⟨⟨j, d⟩, hj, heq⟩ := mem_image.mp hPx'
            simp only [Prod.mk.injEq] at heq
            rw [← e.injective heq.1, ← heq.2]
            exact hj
          rcases hcheck P (mem_insert_of_mem hP) with hk | hu
          · have := constAt_kills_iff.mp hk
            exact absurd (by cases c <;> simp_all) (P.consistent x)
          · rw [pull_constAt_eq_filter] at hu
            refine (hu.lift e).mono_settings ?_
            intro y hy
            obtain ⟨⟨j, d⟩, hjd, rfl⟩ := mem_image.mp hy
            rcases mem_union.mp hjd with h | h
            · exact mem_union_left _ (mem_image_of_mem _ h)
            · obtain ⟨h, hne'⟩ := mem_filter.mp h
              exact mem_union_right _ (mem_erase.mpr ⟨fun heq =>
                hne' (e.injective (Prod.ext_iff.mp heq).1), mem_image_of_mem _ h⟩)
        · rcases hcheck A (mem_insert_self _ _) with hk | hu
          · exact absurd (constAt_kills_iff.mp hk) hAx
          · rw [pull_constAt_eq_filter] at hu
            exact hrup _ hu (union_subset subset_rfl (filter_subset _ _))
    refine (h1.trans hstep).mono ?_
    rw [Nat.add_one_mul]
  | @del G k P hprev ih =>
    intro m hm
    have h1 := ih m (by omega)
    have hcard : (G.image (Pattern.lift e)).card ≤ F.card + m :=
      card_image_le.trans ((FreeCost.DelChecked.card_le hprev).trans (by omega))
    have hle := le_ncost (n + 1) (F.card + m)
    have h2 := Reach.restrict (image_subset_image (f := Pattern.lift e) (erase_subset P G))
    refine (h1.trans h2).mono ?_
    rw [Nat.add_one_mul]
    omega

/-- **Refutation form.** A DRAT⁻₂ refutation of `F` (on the `n`-cube) with `k` steps gives a
binary in-place ER refutation (`ERLive univ`, all `n + 1` names in the pool) of `F` placed on
the first `n` variables of the `(n + 1)`-cube, with at most `k · ncost (n + 1) (|F| + k)` steps. -/
theorem erLive_of_narrowDratMinus {n : ℕ} {F G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked NarrowRat F G k) (he : Pattern.empty n ∈ G) :
    ∃ (G' : Finset (Pattern (n + 1))) (k' : ℕ),
      ERLive univ (F.image (Pattern.lift (cubeEmb (Nat.le_add_right n 1)))) G' k' ∧
        Pattern.empty (n + 1) ∈ G' ∧ k' ≤ k * ncost (n + 1) (F.card + k) := by
  obtain ⟨k', hk', hrun⟩ := reach_of_narrowDratMinus h k le_rfl
  refine ⟨_, k', hrun, ?_, hk'⟩
  rw [← lift_empty (cubeEmb (Nat.le_add_right n 1))]
  exact mem_image_of_mem _ he

/-- **Binary in-place ER on `n + 1` names → DRAT⁻ on `n` names** (one spare elimination): the
sandwich `DRAT⁻₂(n) ≤ IPER(n + 1) ≤ DRAT⁻(n)`. -/
theorem dratMinus_of_erLive_succ {n : ℕ} {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C)
    (hocc : ∀ x, Occurs F x) {G : Finset (Pattern (n + 1))} {k : ℕ}
    (h : ERLive univ ((Clausal.pats F).image (Pattern.lift (cubeEmb (Nat.le_add_right n 1))))
      G k)
    (he : Pattern.empty (n + 1) ∈ G) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ SpareElimination.elimBound F.card k :=
  dratMinus_of_erw hF hocc (ERW.of_erLive h) he

end NPlusOne

end InPlaceER

end Redundancy
