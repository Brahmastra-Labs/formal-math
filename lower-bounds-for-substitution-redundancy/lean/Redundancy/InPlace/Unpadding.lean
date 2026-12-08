import Redundancy.InPlace.ConstantSpare
import Redundancy.Bridge.SystemSoundness

/-!
# Chain padding and unpadding (Corollary 8(iv))

**Chain padding.** For `F : CNF n`, a variable `u` and `m ≥ 0`, `pad F u m : CNF (n + m)` keeps
every positive occurrence of `u`, replaces every negative occurrence `ū` by `w̄_m`, and adds the
implication chain `ū ∨ w₁`, `w̄₁ ∨ w₂`, …, `w̄_{m−1} ∨ w_m` on the new variables `w₁, …, w_m`
(the variables `n, …, n + m − 1`). The definitions are in `PaperDefinitions.lean`.

**`Unpad q`.** Every DRAT⁻ refutation of `pad F u m` with `s` steps gives a DRAT⁻ refutation of
`F` with at most `q (n + m + |F| + s)` steps (`F` without tautology, every variable occurring).

* `reach_unpad`: `pad F u m ⟶ F` in at most `2|F| + m` DRAT⁻ steps (`m > 0`): the negative
  clauses of `u` are added back (unit propagation along the chain), then the padded clauses and
  the chain are deleted.
* `reach_pad`: `F ⟶ pad F u m` in at most `2|F| + 3m + 1` DRAT steps over `n + m` variables: the
  padded negative clauses are blocked on `w̄_m`, the clause `ū ∨ w_m` is RAT, the old negative
  clauses are deleted, and the chain is grown backwards, three steps per link (`grow`).
* `pad_of_er`: an extended resolution refutation of `F` of size `s` with `t` extension variables
  gives a DRAT⁻ refutation of `pad F u t` with at most `2s + 2|F| + t` steps.
* `spare_of_pad`, `pad_of_spare`: a DRAT⁻ refutation of `pad F u m` is a DRAT refutation of `F`
  with `m` new variables, up to `2|F| + 3m + 1` additional steps, and conversely up to
  `2|F| + m`.
* **`unpad_iff_dratSimulatesER`**: `(∃ q, Poly q ∧ Unpad q) ↔ ∃ q, Poly q ∧ DratSimulatesER q`.

The statements are `DratSimulatesERIffUnpad`, `PadOfER` and `PadIsSpare`. The collapse of the
chain (Proposition 18) is in `Redundancy/InPlace/Collapse.lean`.
-/

namespace Redundancy.Unpadding

open Finset Systems Clausal DeletionLemmas Cnf DRATvsER ConstantSpare

variable {n : ℕ}

/-! ### Extended resolution as DRAT with new variables -/

/-- A checked face derivation is a DRAT refutation with deletion whose lines may use every
variable of an occurrence set `O` in which all variables occur (generalises
`Systems.dRefutationOf_of_delChecked_aux`, whose occurrence set is the base itself). -/
theorem dRefutationOf_of_delChecked_occ {I : CNF n → Clause n → Prop}
    {S : Pattern n → LitSubst n → Prop} {O : CNF n} {base G : Finset (Pattern n)} {k : ℕ}
    (hrup : ∀ (Γ : CNF n) (C : Clause n), RUP Γ C → I Γ C)
    (hI : ∀ (G : Finset (Pattern n)) (A : Pattern n) (σ : LitSubst n), S A σ → SRCheck G A σ →
      I (cnfOf G) (clauseOf A))
    (hocc : ∀ x, Occurs O x) (h : DelChecked S base G k) :
    ∃ E₁ : List (DStep n), E₁.length ≤ k ∧ ∀ E₂ : List (DStep n),
      DRefutationOf I O (cnfOf G) E₂ → DRefutationOf I O (cnfOf base) (E₁ ++ E₂) := by
  classical
  induction h with
  | start => exact ⟨[], le_rfl, fun E₂ h => h⟩
  | @sieve G k A _ hstep ih =>
    obtain ⟨E₁, hl, hE⟩ := ih
    refine ⟨E₁ ++ [.add (clauseOf A)], by simp; omega, fun E₂ h2 => ?_⟩
    rw [List.append_assoc, List.singleton_append]
    refine hE _ ⟨not_tautology_clauseOf A, fun l _ => hocc _, hrup _ _ (rup_of_sieve hstep), ?_⟩
    rwa [← cnfOf_insert]
  | @subst G k A σ hσ _ hcheck ih =>
    obtain ⟨E₁, hl, hE⟩ := ih
    refine ⟨E₁ ++ [.add (clauseOf A)], by simp; omega, fun E₂ h2 => ?_⟩
    rw [List.append_assoc, List.singleton_append]
    refine hE _ ⟨not_tautology_clauseOf A, fun l _ => hocc _, hI _ _ σ hσ hcheck, ?_⟩
    rwa [← cnfOf_insert]
  | @del G k P _ ih =>
    obtain ⟨E₁, hl, hE⟩ := ih
    by_cases hP : P ∈ G
    · refine ⟨E₁ ++ [.del (clauseOf P)], by simp; omega, fun E₂ h2 => ?_⟩
      rw [List.append_assoc, List.singleton_append]
      refine hE _ ⟨Finset.mem_image_of_mem _ hP, ?_⟩
      rwa [← cnfOf_erase]
    · refine ⟨E₁, by omega, fun E₂ h2 => hE _ ?_⟩
      rwa [Finset.erase_eq_of_notMem hP] at h2

/-- A one-literal face derivation reaching the empty face is a DRAT refutation from
`cnfOf base` whose lines may use all variables. -/
theorem dRefutesFrom_full_of_delChecked {base G : Finset (Pattern n)} {k : ℕ}
    (h : DelChecked OneLitOrId base G k) (he : Pattern.empty n ∈ G) :
    ∃ D : List (DStep n), DRefutesFrom .RAT (full n) (cnfOf base) D ∧ D.length ≤ k := by
  obtain ⟨E₁, hl, hE⟩ := dRefutationOf_of_delChecked_occ (I := Step .RAT) (O := full n)
    (fun _ _ h => Or.inl h) (fun _ _ _ hσ hc => inference_of_ucls hσ hc)
    (Hosting.occurs_full n) (delChecked_mono_witness (fun _ _ h => Or.inl h) h)
  refine ⟨E₁ ++ [], ?_, by simpa using hl⟩
  exact (dRefutesFrom_iff .RAT (full n) _ _).mpr (hE [] (empty_mem_cnfOf he))

/-- **An ER refutation is a DRAT refutation with the extension variables as spare names**, of at
most twice the size. -/
theorem drat_spare_of_er {N : ℕ} {Γ : CNF N} (hΓ : ∀ C ∈ Γ, ¬ Taut C) {E : List (ERStep N)}
    (hE : ERRefutes Γ E) : ∃ D, DRefutesFrom .RAT (full N) Γ D ∧ D.length ≤ 2 * erSize E := by
  obtain ⟨L, hL, he, hlen, -⟩ := Clausal.ER.erChecked_of_textbook E Γ Γ hΓ
    (fun C hC => ⟨C, hC, subset_rfl⟩) (fun B hB l hl => ⟨B, hB, l, hl, rfl⟩) hE
  obtain ⟨G, k, hG, heG, hk⟩ := erRefutes_dratMinus (F := Clausal.pats Γ) ⟨hL, he⟩
  obtain ⟨D, hD, hDl⟩ := dRefutesFrom_full_of_delChecked hG heG
  rw [Clausal.ER.cnfOf_pats hΓ] at hD
  exact ⟨D, hD, by omega⟩

/-- **Polynomial elimination of any number of spare names** (bound `p`): a DRAT refutation of
`G` read over `n + t` variables with `s` steps gives one over the `n` variables with at most
`p (n + t + |G| + s)` steps. -/
def MultiNameElim (p : ℕ → ℕ) : Prop :=
  ∀ (n t : ℕ) (G : CNF n), (∀ C ∈ G, ¬ Taut C) → ∀ D : List (DStep (n + t)),
    DRefutesFrom .RAT (full (n + t)) (embed (Nat.le_add_right n t) G) D →
      ∃ D' : List (DStep n), DRefutesFrom .RAT (full n) G D' ∧
        D'.length ≤ p (n + t + G.card + D.length)

theorem pats_embed {N : ℕ} (h : n ≤ N) {G : CNF n} (hG : ∀ C ∈ G, ¬ Taut C) :
    Clausal.pats (embed h G) = (Clausal.pats G).image (Pattern.lift (cubeEmb h)) := by
  conv_lhs => rw [← Clausal.ER.cnfOf_pats hG]
  rw [Systems.embed_cnfOf, Systems.pats_cnfOf]

/-- **The simulation gives name elimination** (through the library's
`nameElim_of_dratSimulatesER`, which goes through ER ⊇ DSR⁻). -/
theorem multi_of_dratSimulatesER {q : ℕ → ℕ} (hp : Poly q) (hq : DratSimulatesER q) :
    ∃ p, Poly p ∧ MultiNameElim p := by
  obtain ⟨C, k, hC⟩ := hp
  set q0 : ℕ → ℕ := fun x => C * (x + 1) ^ k with hq0
  have hm0 : Monotone q0 := fun a b hab => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have htb : Clausal.ER.DratSimTB q0 := by
    intro n N h F hF hocc E hE
    obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
    exact ⟨D, (dRefutes_iff .RAT F D).mp hD, hl.trans (hC _)⟩
  set q1 : ℕ → ℕ := fun x => x + q0 (7 * x) with hq1
  have hm1 : Monotone q1 := fun a b hab => Nat.add_le_add hab (hm0 (by omega))
  have hlib := DRATvsER.nameElim_of_dratSimulatesER hm1 (Clausal.ER.dratSimulatesER_of_tb hm0 htb)
  set p : ℕ → ℕ := fun x => q1 (InPlaceER.nePoly x) with hpdef
  have hpm : Monotone p := fun a b hab => hm1 (InPlaceER.nePoly_mono hab)
  have hpp : PolyBound p := by
    have hp1 : PolyBound q1 := InPlaceER.polyBound_add InPlaceER.polyBound_id
      (InPlaceER.polyBound_comp (f := q0) ⟨C, k, fun _ => le_rfl⟩
        (InPlaceER.polyBound_mul (InPlaceER.polyBound_const 7) InPlaceER.polyBound_id))
    exact InPlaceER.polyBound_comp hp1 InPlaceER.polyBound_nePoly
  obtain ⟨Cp, kp, hCp⟩ := hpp
  refine ⟨p, ⟨Cp, kp, hCp⟩, ?_⟩
  intro n t G hG D hD
  obtain ⟨G1, k1, hG1, he1, hk1⟩ := Clausal.ER.delChecked_of_dRefutation
    (base := Clausal.pats (embed (Nat.le_add_right n t) G)) D _ 0 .start
    ((dRefutesFrom_iff .RAT _ D _).mp hD)
  rw [pats_embed _ hG] at hG1
  obtain ⟨G', k', hG', he', hk'⟩ := hlib n (n + t) (Nat.le_add_right n t) (Clausal.pats G) G1 k1
    hG1 he1
  obtain ⟨D', hD', hl⟩ := dRefutesFrom_full_of_delChecked hG' he'
  rw [Clausal.ER.cnfOf_pats hG] at hD'
  refine ⟨D', hD', hl.trans (hk'.trans ?_)⟩
  rw [Clausal.ER.card_pats hG]
  exact hpm (by omega)

/-! ### The chain padding -/

/-- A clause of `F` read over `n + m` variables. -/
def liftClause (m : ℕ) (C : Clause n) : Clause (n + m) := C.image (liftLit m)

/-! ### Basic facts -/

section Basic

variable {m : ℕ}

theorem embed_eq (F : CNF n) : embed (Nat.le_add_right n m) F = F.image (liftClause m) := rfl

theorem eL_val (l : Lit n) : (liftLit m l).1.val = l.1.val := rfl

theorem eL_injective : Function.Injective (liftLit (n := n) m) := by
  rintro ⟨x, b⟩ ⟨y, c⟩ h
  simp only [liftLit, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (Fin.castLE_injective _ h1) h2

theorem lt_of_mem_embC {C : Clause n} {l : Lit (n + m)} (h : l ∈ liftClause m C) : l.1.val < n := by
  obtain ⟨l₀, -, rfl⟩ := mem_image.mp h
  exact l₀.1.isLt

theorem mem_embC_iff {C : Clause n} {l : Lit n} : liftLit m l ∈ liftClause m C ↔ l ∈ C :=
  ⟨fun h => by
    obtain ⟨l', hl', e⟩ := mem_image.mp h
    rwa [← eL_injective e], fun h => mem_image_of_mem _ h⟩

theorem cu_val (u : Fin n) : (liftVar m u).val = u.val := rfl

theorem eL_u (u : Fin n) (b : Bool) : liftLit m (u, b) = (liftVar m u, b) := rfl

theorem le_of_mem_ws {b : Fin (n + m)} (h : b ∈ chainNames n m) : n ≤ b.val := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  simp

theorem ws_nodup : (chainNames n m).Nodup := by
  refine List.nodup_ofFn.mpr fun i j h => Fin.ext ?_
  have := congrArg Fin.val h
  simp at this
  exact this

theorem ws_length : (chainNames n m).length = m := by simp [chainNames]

theorem ws_zero : chainNames n 0 = [] := by simp [chainNames]

theorem getLastD_cases {α : Type*} (a : α) :
    ∀ l : List α, l.getLastD a = a ∨ l.getLastD a ∈ l
  | [] => Or.inl rfl
  | b :: bs => by
    rw [List.getLastD_cons]
    rcases getLastD_cases b bs with h | h
    · exact Or.inr (by rw [h]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem top_mem (hm : 0 < m) (u : Fin n) : chainTop m u ∈ chainNames n m := by
  rcases getLastD_cases (liftVar m u) (chainNames n m) with h | h
  · exfalso
    have hne : chainNames n m ≠ [] := by
      intro e; have := congrArg List.length e; rw [ws_length] at this; simp at this; omega
    obtain ⟨b, bs, e⟩ := List.exists_cons_of_ne_nil hne
    rw [e, List.getLastD_cons] at h
    rcases getLastD_cases b bs with h' | h'
    · rw [h'] at h
      have h1 := le_of_mem_ws (e ▸ List.mem_cons_self : b ∈ chainNames n m)
      have := congrArg Fin.val h
      rw [cu_val] at this
      have := u.isLt
      omega
    · rw [h] at h'
      have h1 := le_of_mem_ws (e ▸ List.mem_cons_of_mem b h' : liftVar m u ∈ chainNames n m)
      rw [cu_val] at h1
      have := u.isLt
      omega
  · exact h

theorem top_ge (hm : 0 < m) (u : Fin n) : n ≤ (chainTop m u).val := le_of_mem_ws (top_mem hm u)

theorem top_zero (u : Fin n) : chainTop 0 u = liftVar 0 u := by
  unfold chainTop; rw [ws_zero]; rfl

theorem cu_notMem_ws (u : Fin n) : liftVar m u ∉ chainNames n m := fun h => by
  have := le_of_mem_ws h; rw [cu_val] at this; have := u.isLt; omega

/-! #### Padded clauses -/

theorem padL_of_ne {u : Fin n} {l : Lit n} (h : l ≠ (u, false)) : padLit m u l = liftLit m l := by
  simp [padLit, h]

theorem padL_u (u : Fin n) : padLit m u (u, false) = (chainTop m u, false) := by simp [padLit]

theorem mem_padC_cases {u : Fin n} {C : Clause n} {l : Lit (n + m)} (h : l ∈ padClause m u C) :
    l = (chainTop m u, false) ∨ (l.1.val < n ∧ l ∈ liftClause m C) := by
  obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp h
  by_cases e : l₀ = (u, false)
  · left; rw [e, padL_u]
  · right; rw [padL_of_ne e]; exact ⟨l₀.1.isLt, mem_image_of_mem _ hl₀⟩

theorem padC_of_not {u : Fin n} {C : Clause n} (h : (u, false) ∉ C) : padClause m u C = liftClause m C := by
  refine image_congr fun l hl => padL_of_ne ?_
  rintro rfl; exact h hl

theorem top_false_mem {u : Fin n} {C : Clause n} (h : (u, false) ∈ C) :
    (chainTop m u, false) ∈ padClause m u C :=
  mem_image.mpr ⟨_, h, padL_u u⟩

theorem padC_zero (u : Fin n) (C : Clause n) : padClause 0 u C = liftClause 0 C := by
  refine image_congr fun l _ => ?_
  by_cases e : l = (u, false)
  · rw [e, padL_u, top_zero]; rfl
  · exact padL_of_ne e

theorem padC_not_taut {u : Fin n} {C : Clause n} (hC : ¬ Taut C) : ¬ Taut (padClause m u C) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨l₁, hl₁, e₁⟩ := mem_image.mp h1
  obtain ⟨l₂, hl₂, e₂⟩ := mem_image.mp h2
  have n1 : l₁ ≠ (u, false) := by rintro rfl; rw [padL_u] at e₁; simp at e₁
  rw [padL_of_ne n1] at e₁
  by_cases n2 : l₂ = (u, false)
  · subst n2
    rw [padL_u] at e₂
    have ex : x = chainTop m u := (congrArg Prod.fst e₂).symm
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [top_zero] at ex
      have : l₁ = (u, true) := eL_injective (by rw [e₁, ex]; rfl)
      exact hC ⟨u, this ▸ hl₁, hl₂⟩
    · have := top_ge hm u
      have h3 : x.val < n := by
        rw [show x = (liftLit m l₁).1 from (congrArg Prod.fst e₁).symm]; exact l₁.1.isLt
      rw [ex] at h3; omega
  · rw [padL_of_ne n2] at e₂
    have a1 : l₁ = (l₁.1, true) := Prod.ext rfl (by have := congrArg Prod.snd e₁; simpa [liftLit] using this)
    have a2 : l₂ = (l₁.1, false) := by
      have hs : l₂.2 = false := by have := congrArg Prod.snd e₂; simpa [liftLit] using this
      have hv : l₂.1 = l₁.1 := Fin.castLE_injective (Nat.le_add_right n m)
        ((congrArg Prod.fst e₂).trans (congrArg Prod.fst e₁).symm)
      exact Prod.ext hv hs
    exact hC ⟨l₁.1, a1 ▸ hl₁, a2 ▸ hl₂⟩

/-! #### Chains -/

theorem mem_path_var {N : ℕ} :
    ∀ {a : Fin N} {bs : List (Fin N)} {Y : Clause N}, Y ∈ implicationChain a bs → ∀ l ∈ Y,
      l.1 = a ∨ l.1 ∈ bs
  | a, [], Y, h, _, _ => by simp [implicationChain] at h
  | a, b :: bs, Y, h, l, hl => by
    rcases mem_insert.mp h with rfl | h
    · simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr List.mem_cons_self
    · rcases mem_path_var h l hl with e | e
      · exact Or.inr (e ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ e)

theorem mem_path_pos {N : ℕ} :
    ∀ {a : Fin N} {bs : List (Fin N)} {Y : Clause N}, Y ∈ implicationChain a bs → ∃ b ∈ bs, (b, true) ∈ Y
  | a, [], Y, h => by simp [implicationChain] at h
  | a, b :: bs, Y, h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨b, List.mem_cons_self, by simp⟩
    · obtain ⟨c, hc, h'⟩ := mem_path_pos h
      exact ⟨c, List.mem_cons_of_mem _ hc, h'⟩

theorem occurs_path {N : ℕ} :
    ∀ {a : Fin N} {bs : List (Fin N)} {b : Fin N}, b ∈ bs → ∃ Y ∈ implicationChain a bs, (b, true) ∈ Y
  | a, [], b, h => by simp at h
  | a, c :: bs, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, mem_insert_self _ _, by simp⟩
    · obtain ⟨Y, hY, h'⟩ := occurs_path (a := c) h
      exact ⟨Y, mem_insert_of_mem hY, h'⟩

theorem card_path {N : ℕ} : ∀ (a : Fin N) (bs : List (Fin N)), (implicationChain a bs).card ≤ bs.length
  | a, [] => by simp [implicationChain]
  | a, b :: bs => by
    simp only [implicationChain, List.length_cons]
    exact (card_insert_le _ _).trans (by have := card_path b bs; omega)

theorem unitRes_path {N : ℕ} {Γ : CNF N} :
    ∀ (a : Fin N) (bs : List (Fin N)), implicationChain a bs ⊆ Γ → UnitRes Γ {(a, true)} →
      UnitRes Γ {(bs.getLastD a, true)}
  | a, [], _, h => h
  | a, b :: bs, hs, h => by
    rw [List.getLastD_cons]
    refine unitRes_path b bs (fun Y hY => hs (mem_insert_of_mem hY)) ?_
    have h1 := UnitRes.res (a, true) h (UnitRes.ax (hs (mem_insert_self _ _)))
      (show (a, false) ∈ ({(a, false), (b, true)} : Clause N) by simp)
    have e : ({(a, false), (b, true)} : Clause N).erase (a, false) = {(b, true)} := by
      ext l; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
      · rintro rfl; exact ⟨by simp, Or.inr rfl⟩
    exact e ▸ h1

end Basic

/-! ### From the padded formula back to `F` (`m > 0`) -/

section Reach

variable {m : ℕ}

/-- The clauses of `F` containing `ū`. -/
def negF (F : CNF n) (u : Fin n) : CNF n := F.filter fun C => (u, false) ∈ C

theorem occurs_embC {F : CNF n} (hocc : ∀ x, Occurs F x) (x : Fin (n + m)) (hx : x.val < n) :
    Occurs (F.image (liftClause m)) x := by
  obtain ⟨C, hC, b, hb⟩ := hocc ⟨x.val, hx⟩
  exact ⟨liftClause m C, mem_image_of_mem _ hC, b, mem_image_of_mem (liftLit m) hb⟩

/-- A negative clause of `F` is RUP from the padded formula: `u` propagates along the chain to
`w_m`, and the padded clause `w̄_m ∨ D` then propagates to a conflict. -/
theorem rup_neg (F : CNF n) (u : Fin n) {C : Clause n} (hC : C ∈ F) (hn : (u, false) ∈ C) :
    RUP (pad F u m) (liftClause m C) := by
  unfold RUP UP
  have hunit : ∀ l ∈ liftClause m C, UnitRes (pad F u m ∪ (liftClause m C).image fun l => {l.neg})
      {l.neg} := fun l hl => .ax (mem_union_right _ (mem_image.mpr ⟨l, hl, rfl⟩))
  have hu : UnitRes (pad F u m ∪ (liftClause m C).image fun l => {l.neg}) {(liftVar m u, true)} :=
    hunit (liftVar m u, false) (mem_image_of_mem (liftLit m) hn)
  have ht := unitRes_path _ _ (fun Y hY => mem_union_left _ (mem_union_right _ hY)) hu
  have hP : padClause m u C ∈ pad F u m ∪ (liftClause m C).image fun l => {l.neg} :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hC))
  have h1 : UnitRes (pad F u m ∪ (liftClause m C).image fun l => {l.neg})
      ((padClause m u C).erase (chainTop m u, false)) :=
    UnitRes.res ((chainNames n m).getLastD (liftVar m u), true) ht (UnitRes.ax hP)
      (top_false_mem (m := m) (u := u) hn)
  have h2 := Hosting.unitRes_sdiff h1 ((padClause m u C).erase (chainTop m u, false)) fun l hl => by
    obtain ⟨hne, hl⟩ := mem_erase.mp hl
    rcases mem_padC_cases hl with e | ⟨-, h⟩
    · exact absurd e hne
    · exact hunit l h
  simpa using h2

theorem unpad_set (hm : 0 < m) (F : CNF n) (u : Fin n) :
    (pad F u m ∪ (negF F u).image (liftClause m)) \
      ((negF F u).image (padClause m u) ∪ implicationChain (liftVar m u) (chainNames n m)) = F.image (liftClause m) := by
  ext X
  constructor
  · intro hX
    obtain ⟨hX, hX'⟩ := mem_sdiff.mp hX
    rcases mem_union.mp hX with hX | hX
    · rcases mem_union.mp hX with hX | hX
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
        by_cases hn : (u, false) ∈ C
        · exact absurd (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hC, hn⟩))) hX'
        · rw [padC_of_not hn]; exact mem_image_of_mem _ hC
      · exact absurd (mem_union_right _ hX) hX'
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
      exact mem_image_of_mem _ (mem_filter.mp hC).1
  · intro hX
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · by_cases hn : (u, false) ∈ C
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hC, hn⟩))
      · rw [← padC_of_not hn]
        exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hC))
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨C', hC', e⟩ := mem_image.mp h
        have h1 := lt_of_mem_embC (e ▸ top_false_mem (m := m) (mem_filter.mp hC').2)
        have h2 := top_ge hm u
        dsimp only at h1
        omega
      · obtain ⟨b, hb, hY⟩ := mem_path_pos h
        have h1 := lt_of_mem_embC hY
        have h2 := le_of_mem_ws hb
        dsimp only at h1
        omega

/-- **`Pad_m(F, u) ⟶ F` in at most `2|F| + m` DRAT⁻ steps** (`m > 0`). -/
theorem reach_unpad (hm : 0 < m) (F : CNF n) (u : Fin n) (hF : ∀ C ∈ F, ¬ Taut C) :
    ∃ k, Hosting.Reach (full (n + m)) (pad F u m) (embed (Nat.le_add_right n m) F) k ∧
      k ≤ 2 * F.card + m := by
  have h1 := Hosting.Reach.addRup (F := full (n + m)) (pad F u m) ((negF F u).image (liftClause m))
    (Hosting.occurs_full _) fun C hC => by
      obtain ⟨C₀, hC₀, rfl⟩ := mem_image.mp hC
      obtain ⟨hC₀, hn⟩ := mem_filter.mp hC₀
      exact ⟨Hosting.embed_not_taut (Nat.le_add_right n m) hF _ (mem_image_of_mem _ hC₀),
        rup_neg F u hC₀ hn⟩
  have h2 := Hosting.Reach.delSet (F := full (n + m)) (pad F u m ∪ (negF F u).image (liftClause m))
    ((negF F u).image (padClause m u) ∪ implicationChain (liftVar m u) (chainNames n m)) (by
      intro Y hY
      rcases mem_union.mp hY with hY | hY
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hY
        exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hC).1))
      · exact mem_union_left _ (mem_union_right _ hY))
  refine ⟨_, (h1.trans h2).cast (by rw [unpad_set hm]; rfl) rfl, ?_⟩
  have a1 : ((negF F u).image (liftClause m)).card ≤ F.card :=
    card_image_le.trans (card_filter_le _ _)
  have a2 : ((negF F u).image (padClause m u) ∪ implicationChain (liftVar m u) (chainNames n m)).card ≤ F.card + m :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_filter_le _ _))
      ((card_path _ _).trans (by rw [ws_length])))
  omega

/-! ### Growing a chain backwards (three DRAT steps per link) -/

theorem grow_step {N : ℕ} {O X : CNF N} (hO : ∀ x, Occurs O x) {u c d : Fin N}
    {rest : List (Fin N)} (hX : ∀ Y ∈ X, (u, false) ∉ Y) (hcX : ∀ Y ∈ X, ∀ l ∈ Y, l.1 ≠ c)
    (hcu : c ≠ u) (hcd : c ∉ d :: rest) (hu : u ∉ d :: rest) :
    Hosting.Reach O (X ∪ implicationChain u (d :: rest)) (X ∪ implicationChain u (c :: d :: rest)) 3 := by
  obtain ⟨K0, hK0⟩ : ∃ K : Clause N, K = {(u, false), (d, true)} := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K : Clause N, K = {(c, false), (d, true)} := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : Clause N, K = {(u, false), (c, true)} := ⟨_, rfl⟩
  have e1 : implicationChain u (d :: rest) = insert K0 (implicationChain d rest) := by rw [hK0]; rfl
  have e2 : implicationChain u (c :: d :: rest) = insert K2 (insert K1 (implicationChain d rest)) := by
    rw [hK2, hK1]; rfl
  rw [e1, e2]
  have hcd' : c ≠ d := fun e => hcd (e ▸ List.mem_cons_self)
  have hfresh : ∀ Y ∈ X ∪ insert K0 (implicationChain d rest), ∀ l ∈ Y, l.1 ≠ c := by
    intro Y hY l hl
    rcases mem_union.mp hY with hY | hY
    · exact hcX Y hY l hl
    rcases mem_insert.mp hY with rfl | hY
    · rw [hK0] at hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hcu.symm
      · exact hcd'.symm
    · rcases mem_path_var hY l hl with e | e
      · rw [e]; exact hcd'.symm
      · intro e'; rw [e'] at e; exact hcd (List.mem_cons_of_mem _ e)
  have nt1 : ¬ Taut K1 := by
    rintro ⟨x, h1, h2⟩
    rw [hK1] at h1 h2
    simp at h1 h2
    exact hcd' (by rw [← h2]; exact h1)
  have nt2 : ¬ Taut K2 := by
    rintro ⟨x, h1, h2⟩
    rw [hK2] at h1 h2
    simp at h1 h2
    exact hcu (by rw [← h1]; exact h2)
  have r1 := Hosting.Reach.add (F := O) (Hosting.Reach.refl (Γ := X ∪ insert K0 (implicationChain d rest)))
    nt1 (fun l _ => hO l.1)
    (.inr ⟨(c, false), by rw [hK1]; simp, fun D hD h => absurd rfl (hfresh D hD _ h)⟩)
  have hK0mem : K0 ∈ insert K1 (X ∪ insert K0 (implicationChain d rest)) :=
    mem_insert_of_mem (mem_union_right _ (mem_insert_self _ _))
  have r2 := Hosting.Reach.add r1 nt2 (fun l _ => hO l.1)
    (.inr ⟨(c, true), by rw [hK2]; simp, fun D hD h => by
      rcases mem_insert.mp hD with rfl | hD
      · right
        refine Hosting.rup_of_subset hK0mem ?_
        intro l hl
        rw [hK0] at hl
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl
        · rw [hK2]; simp
        · rw [hK1]; simp [Lit.neg]
      · exact absurd rfl (hfresh D hD _ h)⟩)
  have r3 := Hosting.Reach.del r2 (C := K0) (mem_insert_of_mem hK0mem)
  have n0X : K0 ∉ X := fun h => hX K0 h (by rw [hK0]; simp)
  have n01 : K0 ≠ K1 := fun e => by
    have : (u, false) ∈ K1 := e ▸ (by rw [hK0]; simp)
    rw [hK1] at this; simp at this; exact hcu this.symm
  have n02 : K0 ≠ K2 := fun e => by
    have : (d, true) ∈ K2 := e ▸ (by rw [hK0]; simp)
    rw [hK2] at this; simp at this; exact hcd' this.symm
  have n0p : K0 ∉ implicationChain d rest := fun h => by
    rcases mem_path_var h (u, false) (by rw [hK0]; simp) with e | e
    · exact hu (List.mem_cons.mpr (Or.inl e))
    · exact hu (List.mem_cons_of_mem _ e)
  refine r3.cast ?_ rfl
  ext Y
  simp only [mem_erase, mem_insert, mem_union]
  constructor
  · rintro ⟨hne, h | h | (h | h | h)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨fun e => n0X (e ▸ h), Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨fun e => n02 (e.symm.trans h), Or.inl h⟩
    · exact ⟨fun e => n01 (e.symm.trans h), Or.inr (Or.inl h)⟩
    · exact ⟨fun e => n0p (e ▸ h), Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

theorem grow {N : ℕ} {O X : CNF N} (hO : ∀ x, Occurs O x) {u : Fin N}
    (hX : ∀ Y ∈ X, (u, false) ∉ Y) :
    ∀ (pre : List (Fin N)) (b : Fin N) (bs : List (Fin N)), (pre ++ b :: bs).Nodup →
      u ∉ pre ++ b :: bs → (∀ c ∈ pre, ∀ Y ∈ X, ∀ l ∈ Y, l.1 ≠ c) →
      Hosting.Reach O (X ∪ implicationChain u (b :: bs)) (X ∪ implicationChain u (pre ++ b :: bs)) (3 * pre.length)
  | [], b, bs, _, _, _ => Hosting.Reach.refl.cast (by simp) (by simp)
  | c :: pre, b, bs, hnd, hu, hc => by
    have hnd' : (pre ++ b :: bs).Nodup := (List.nodup_cons.mp hnd).2
    have hc0 : c ∉ pre ++ b :: bs := (List.nodup_cons.mp hnd).1
    have hu' : u ∉ pre ++ b :: bs := fun h => hu (List.mem_cons_of_mem _ h)
    have hcu : c ≠ u := fun e => hu (e ▸ List.mem_cons_self)
    have ih := grow hO hX pre b bs hnd' hu' fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
    obtain ⟨d, rest, e⟩ : ∃ d rest, pre ++ b :: bs = d :: rest := by
      cases pre with
      | nil => exact ⟨b, bs, rfl⟩
      | cons d pre => exact ⟨d, pre ++ b :: bs, rfl⟩
    rw [e] at ih hc0 hu'
    have st := grow_step hO hX (hc c List.mem_cons_self) hcu hc0 hu'
    refine (ih.trans st).cast ?_ (by rw [List.length_cons]; ring)
    rw [List.cons_append, e]

/-! ### From `F` to the padded formula, over `n + m` names -/

theorem pad_zero (F : CNF n) (u : Fin n) : pad F u 0 = embed (Nat.le_add_right n 0) F := by
  unfold pad
  rw [ws_zero, embed_eq]
  simp only [implicationChain, union_empty]
  exact image_congr fun C _ => padC_zero u C

theorem ws_ne_nil (hm : 0 < m) : chainNames n m ≠ [] := by
  intro e; have := congrArg List.length e; rw [ws_length] at this; simp at this; omega

theorem ws_split (hm : 0 < m) (u : Fin n) : (chainNames n m).dropLast ++ [chainTop m u] = chainNames n m := by
  have : chainTop m u = (chainNames n m).getLast (ws_ne_nil hm) := by
    unfold chainTop; rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (ws_ne_nil hm)]; rfl
  rw [this]; exact List.dropLast_append_getLast _

theorem pad_set (hm : 0 < m) (F : CNF n) (u : Fin n) :
    insert {(liftVar m u, false), (chainTop m u, true)} (F.image (liftClause m) ∪ (negF F u).image (padClause m u)) \
      (negF F u).image (liftClause m) = F.image (padClause m u) ∪ implicationChain (liftVar m u) [chainTop m u] := by
  have hpath : implicationChain (liftVar m u) [chainTop m u] = insert {(liftVar m u, false), (chainTop m u, true)} ∅ := rfl
  rw [hpath]
  ext Y
  simp only [mem_sdiff, mem_insert, mem_union, notMem_empty, or_false]
  constructor
  · rintro ⟨h | h | h, hY⟩
    · exact Or.inr h
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
      by_cases hn : (u, false) ∈ C
      · exact absurd (mem_image_of_mem _ (mem_filter.mpr ⟨hC, hn⟩)) hY
      · rw [← padC_of_not hn]; exact Or.inl (mem_image_of_mem _ hC)
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
      exact Or.inl (mem_image_of_mem _ (mem_filter.mp hC).1)
  · rintro (h | rfl)
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
      by_cases hn : (u, false) ∈ C
      · refine ⟨Or.inr (Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨hC, hn⟩))), fun h' => ?_⟩
        obtain ⟨C', -, e⟩ := mem_image.mp h'
        have h1 := lt_of_mem_embC (e ▸ top_false_mem (m := m) hn)
        have h2 := top_ge hm u
        dsimp only at h1
        omega
      · rw [padC_of_not hn]
        refine ⟨Or.inr (Or.inl (mem_image_of_mem _ hC)), fun h' => ?_⟩
        obtain ⟨C', hC', e⟩ := mem_image.mp h'
        have : liftLit m (u, false) ∈ liftClause m C := e ▸ mem_image_of_mem (liftLit m) (mem_filter.mp hC').2
        exact hn (mem_embC_iff.mp this)
    · refine ⟨Or.inl rfl, fun h' => ?_⟩
      obtain ⟨C', -, e⟩ := mem_image.mp h'
      have h1 := lt_of_mem_embC (show (chainTop m u, true) ∈ liftClause m C' by rw [e]; simp)
      have h2 := top_ge hm u
      dsimp only at h1
      omega

/-- **`F ⟶ Pad_m(F, u)` in at most `2|F| + 3m + 1` DRAT steps over `n + m` names.** -/
theorem reach_pad (F : CNF n) (u : Fin n) (hF : ∀ C ∈ F, ¬ Taut C) :
    ∃ k, Hosting.Reach (full (n + m)) (embed (Nat.le_add_right n m) F) (pad F u m) k ∧
      k ≤ 2 * F.card + 3 * m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, Hosting.Reach.refl.cast (pad_zero F u).symm rfl, by omega⟩
  have hO := Hosting.occurs_full (n + m)
  have hA := Hosting.Reach.addSet (F := full (n + m)) (F.image (liftClause m))
    ((negF F u).image (padClause m u)) fun C hC T hT _ => by
      obtain ⟨C₀, hC₀, rfl⟩ := mem_image.mp hC
      refine ⟨padC_not_taut (hF _ (mem_filter.mp hC₀).1), fun l _ => hO l.1,
        .inr ⟨(chainTop m u, false), top_false_mem (mem_filter.mp hC₀).2, fun D hD h => ?_⟩⟩
      exfalso
      rcases mem_union.mp hD with hD | hD
      · obtain ⟨C₁, -, rfl⟩ := mem_image.mp hD
        have h1 := lt_of_mem_embC h
        have h2 := top_ge hm u
        simp only [Hosting.neg_fst] at h1
        omega
      · obtain ⟨C₁, -, rfl⟩ := mem_image.mp (hT hD)
        rcases mem_padC_cases h with e | ⟨h1, -⟩
        · simp [Lit.neg] at e
        · have h2 := top_ge hm u
          simp only [Hosting.neg_fst] at h1
          omega
  have ntK : ¬ Taut ({(liftVar m u, false), (chainTop m u, true)} : Clause (n + m)) := by
    rintro ⟨x, h1, h2⟩
    simp at h1 h2
    have h3 := top_ge hm u
    have h4 := congrArg Fin.val (h1.symm.trans h2)
    rw [cu_val] at h4
    have := u.isLt
    omega
  have hB := Hosting.Reach.add hA ntK (fun l _ => hO l.1)
    (.inr ⟨(chainTop m u, true), by simp, fun D hD h => by
      rcases mem_union.mp hD with hD | hD
      · exfalso
        obtain ⟨C₁, -, rfl⟩ := mem_image.mp hD
        have h1 := lt_of_mem_embC h
        have h2 := top_ge hm u
        simp only [Hosting.neg_fst] at h1
        omega
      · right
        obtain ⟨C₁, hC₁, rfl⟩ := mem_image.mp hD
        obtain ⟨hC₁, hn⟩ := mem_filter.mp hC₁
        refine Hosting.rup_of_subset (mem_union_left _ (mem_image_of_mem _ hC₁)) ?_
        intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
        by_cases e : l₀ = (u, false)
        · subst e; exact mem_union_left _ (by simp [eL_u])
        · refine mem_union_right _ (mem_erase.mpr ⟨fun e' => ?_, ?_⟩)
          · have h1 := congrArg (fun l : Lit (n + m) => l.1.val) e'
            have h2 := top_ge hm u
            simp only [eL_val, Hosting.neg_fst] at h1
            have := l₀.1.isLt
            omega
          · rw [← padL_of_ne e]; exact mem_image_of_mem _ hl₀⟩)
  have hC := hB.trans (Hosting.Reach.delSet (F := full (n + m)) _ ((negF F u).image (liftClause m))
    (fun Y hY => by
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hY
      exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hC).1))))
  have hC' := hC.cast (pad_set hm F u) rfl
  have hX : ∀ Y ∈ F.image (padClause m u), (liftVar m u, false) ∉ Y := by
    intro Y hY h
    obtain ⟨C, -, rfl⟩ := mem_image.mp hY
    obtain ⟨l₀, hl₀, e⟩ := mem_image.mp h
    by_cases e' : l₀ = (u, false)
    · rw [e', padL_u] at e
      have h1 := congrArg (fun l : Lit (n + m) => l.1.val) e
      have h2 := top_ge hm u
      simp only [cu_val] at h1
      have := u.isLt
      omega
    · rw [padL_of_ne e'] at e
      exact e' (eL_injective (m := m) (e.trans (eL_u u false).symm))
  have hsplit := ws_split hm u
  have hnd : ((chainNames n m).dropLast ++ [chainTop m u]).Nodup := by rw [hsplit]; exact ws_nodup
  have hD := grow hO hX (chainNames n m).dropLast (chainTop m u) [] hnd
    (by rw [hsplit]; exact cu_notMem_ws u) (by
      intro c hc Y hY l hl e
      obtain ⟨C, -, rfl⟩ := mem_image.mp hY
      have hcw : c ∈ chainNames n m := List.mem_of_mem_dropLast hc
      have hct : c ≠ chainTop m u := by
        have := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
        intro e'; rw [e'] at hc; exact this (by simpa using hc)
      rcases mem_padC_cases hl with e' | ⟨h1, -⟩
      · rw [e'] at e; exact hct e.symm
      · have := le_of_mem_ws hcw; rw [e] at h1; omega)
  rw [hsplit] at hD
  refine ⟨_, hC'.trans hD, ?_⟩
  have a1 : ((negF F u).image (padClause m u)).card ≤ F.card := card_image_le.trans (card_filter_le _ _)
  have a2 : ((negF F u).image (liftClause m)).card ≤ F.card := card_image_le.trans (card_filter_le _ _)
  have a3 : (chainNames n m).dropLast.length = m - 1 := by rw [List.length_dropLast, ws_length]
  rw [a3]
  omega

theorem pad_occurs (hm : 0 < m) {F : CNF n} (u : Fin n) (hocc : ∀ x, Occurs F x) :
    ∀ x, Occurs (pad F u m) x := by
  intro x
  by_cases hx : x.val < n
  · obtain ⟨C, hC, b, hb⟩ := hocc ⟨x.val, hx⟩
    by_cases e : (⟨x.val, hx⟩ : Fin n) = u
    · obtain ⟨w, rest, ew⟩ := List.exists_cons_of_ne_nil (ws_ne_nil (n := n) hm)
      refine ⟨{(liftVar m u, false), (w, true)}, mem_union_right _ ?_, false, ?_⟩
      · rw [ew]; exact mem_insert_self _ _
      · have : x = liftVar m u := Fin.ext (by rw [cu_val, ← e])
        rw [this]; simp
    · refine ⟨padClause m u C, mem_union_left _ (mem_image_of_mem _ hC), b,
        mem_image.mpr ⟨(⟨x.val, hx⟩, b), hb, ?_⟩⟩
      rw [padL_of_ne (fun h => e (congrArg Prod.fst h))]
      rfl
  · have hx' : x ∈ chainNames n m := List.mem_ofFn.mpr ⟨⟨x.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨Y, hY, h⟩ := occurs_path (a := liftVar m u) hx'
    exact ⟨Y, mem_union_right _ hY, true, h⟩

end Reach

/-! ### Corollary 8, (i) ⇔ (iv) -/

theorem poly_lin (C k a b : ℕ) : Poly fun x => C * (a * x + b) ^ k := by
  refine ⟨C * (a + b) ^ k, k, fun x => ?_⟩
  calc C * (a * x + b) ^ k ≤ C * ((a + b) * (x + 1)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = C * (a + b) ^ k * (x + 1) ^ k := by rw [mul_pow, mul_assoc]

/-- **On padded formulas DRAT⁻ simulates extended resolution linearly.** An ER refutation of
`F` over `n + t` variables (extensions on the `t` names after `n`) of size `s` gives a DRAT⁻
refutation of `Pad_t(F, u)` of size `≤ 2s + 2|F| + t`: undo the padding, then run the ER
refutation with the chain names as extension variables. -/
theorem pad_of_er {t : ℕ} {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    (u : Fin n) {E : List (ERStep (n + t))} (hE : ERRefutes (embed (Nat.le_add_right n t) F) E) :
    ∃ D, DRefutes .RAT (pad F u t) D ∧ D.length ≤ 2 * erSize E + 2 * F.card + t := by
  obtain ⟨D, hD, hDl⟩ := drat_spare_of_er (Hosting.embed_not_taut _ hF) hE
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨D, ?_, by omega⟩
    unfold DRefutes
    rw [pad_zero]
    exact dRefutesFrom_occ_mono (fun x _ => occurs_embC hocc x x.isLt) D _ hD
  · obtain ⟨k, hR, hk⟩ := reach_unpad ht F u hF
    obtain ⟨D1, hD1, hl1⟩ := hR.dRefutesFrom D hD
    exact ⟨D1, dRefutesFrom_occ_mono (fun x _ => pad_occurs ht u hocc x) D1 _ hD1, by omega⟩

open SpareElimination in
/-- **Padding costs at most `2|F| + m` steps**: a DRAT⁻ refutation of `F` with `s` steps gives
one of `Pad_m(F, u)` with at most `s + 2|F| + m` steps. -/
theorem pad_of_drat {m : ℕ} (hm : 0 < m) {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C)
    (hocc : ∀ x, Occurs F x) (u : Fin n) {D : List (DStep n)} (h : DRefutes .RAT F D) :
    ∃ D', DRefutes .RAT (pad F u m) D' ∧ D'.length ≤ D.length + 2 * F.card + m := by
  have h1 := dRefutation_map (Fin.castLE_injective (Nat.le_add_right n m))
    ((dRefutes_iff .RAT F D).mp h)
  rw [← embed_eq_mapF] at h1
  have h2 := dRefutesFrom_occ_mono (fun x _ => Hosting.occurs_full _ x) _ _
    ((dRefutesFrom_iff .RAT _ _ _).mpr h1)
  obtain ⟨k, hR, hk⟩ := reach_unpad hm F u hF
  obtain ⟨D1, hD1, hl1⟩ := hR.dRefutesFrom _ h2
  refine ⟨D1, dRefutesFrom_occ_mono (fun x _ => pad_occurs hm u hocc x) D1 _ hD1, ?_⟩
  rw [hl1, List.length_map]
  omega

/-- **If DRAT⁻ undoes chain padding at polynomial cost, it polynomially simulates extended
resolution**: pad with one chain name per extension variable (`pad_of_er`), then unpad. -/
theorem dratSimulatesER_of_unpad {q : ℕ → ℕ} (hp : Poly q) (hu : Unpad q) :
    ∃ q', Poly q' ∧ DratSimulatesER q' := by
  obtain ⟨C, k, hC⟩ := hp
  refine ⟨fun x => C * (3 * x + 1) ^ k, poly_lin C k 3 1, ?_⟩
  intro n N h F hF hocc E hE
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨[], ?_, by simp⟩
    by_cases he : (∅ : Clause 0) ∈ F
    · exact he
    · exfalso
      refine SystemSoundness.er_sound_aux E _ (fun _ => true) ?_ hE
      intro C' hC'
      obtain ⟨C₀, hC₀, -⟩ := mem_image.mp hC'
      have : C₀ = ∅ := Finset.eq_empty_of_forall_notMem fun l _ => l.1.elim0
      exact absurd (this ▸ hC₀) he
  · obtain ⟨D, hD, hl⟩ := pad_of_er hF hocc (⟨0, hn⟩ : Fin n) hE
    obtain ⟨D', hD', hl'⟩ := hu n t F ⟨0, hn⟩ hF hocc D hD
    refine ⟨D', hD', hl'.trans ((hC _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))⟩
    omega

/-- **If DRAT⁻ polynomially simulates extended resolution, it undoes chain padding at polynomial
cost**: a refutation of the padded formula is a refutation of `F` with new variables
(`reach_pad`), and these are removed by `multi_of_dratSimulatesER`. -/
theorem unpad_of_dratSimulatesER {q : ℕ → ℕ} (hp : Poly q) (hq : DratSimulatesER q) :
    ∃ q', Poly q' ∧ Unpad q' := by
  obtain ⟨p, ⟨Cp, kp, hCp⟩, hm⟩ := multi_of_dratSimulatesER hp hq
  refine ⟨fun x => Cp * (4 * x + 2) ^ kp, poly_lin Cp kp 4 2, ?_⟩
  intro n m F u hF hocc D hD
  obtain ⟨k, hR, hk⟩ := reach_pad (m := m) F u hF
  have hD' : DRefutesFrom .RAT (full (n + m)) (pad F u m) D :=
    dRefutesFrom_occ_mono (fun x _ => Hosting.occurs_full _ x) D _ hD
  obtain ⟨D1, hD1, hl1⟩ := hR.dRefutesFrom D hD'
  obtain ⟨D'', hD'', hl''⟩ := hm n m F hF D1 hD1
  refine ⟨D'', dRefutes_of_full hocc hD'',
    hl''.trans ((hCp _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))⟩
  omega

/-- **Corollary 8, (i) ⇔ (iv).** DRAT⁻ polynomially simulates extended resolution if and only
if DRAT⁻ undoes chain padding at polynomial cost. -/
theorem unpad_iff_dratSimulatesER :
    (∃ q, Poly q ∧ Unpad q) ↔ ∃ q, Poly q ∧ DratSimulatesER q :=
  ⟨fun ⟨_, hp, hu⟩ => dratSimulatesER_of_unpad hp hu,
    fun ⟨_, hp, hq⟩ => unpad_of_dratSimulatesER hp hq⟩

/-! ### Instance-wise additive equivalence with spare-name elimination -/

/-- A refutation of the padded formula is a refutation of `F` with `m` spare names, at additive
cost `2|F| + 3m + 1`. -/
theorem spare_of_pad {m : ℕ} {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (u : Fin n)
    {D : List (DStep (n + m))} (hD : DRefutes .RAT (pad F u m) D) :
    ∃ D', DRefutesFrom .RAT (full (n + m)) (embed (Nat.le_add_right n m) F) D' ∧
      D'.length ≤ D.length + 2 * F.card + 3 * m + 1 := by
  obtain ⟨k, hR, hk⟩ := reach_pad (m := m) F u hF
  obtain ⟨D1, hD1, hl1⟩ := hR.dRefutesFrom D
    (dRefutesFrom_occ_mono (fun x _ => Hosting.occurs_full _ x) D _ hD)
  exact ⟨D1, hD1, by omega⟩

/-- A refutation of `F` with `m ≥ 1` spare names is a refutation of the padded formula, at
additive cost `2|F| + m`. -/
theorem pad_of_spare {m : ℕ} (hm : 0 < m) {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C)
    (hocc : ∀ x, Occurs F x) (u : Fin n) {D : List (DStep (n + m))}
    (hD : DRefutesFrom .RAT (full (n + m)) (embed (Nat.le_add_right n m) F) D) :
    ∃ D', DRefutes .RAT (pad F u m) D' ∧ D'.length ≤ D.length + 2 * F.card + m := by
  obtain ⟨k, hR, hk⟩ := reach_unpad hm F u hF
  obtain ⟨D1, hD1, hl1⟩ := hR.dRefutesFrom D hD
  exact ⟨D1, dRefutesFrom_occ_mono (fun x _ => pad_occurs hm u hocc x) D1 _ hD1, by omega⟩

end Redundancy.Unpadding

namespace Redundancy

/-- `Unpadding.unpad_iff_dratSimulatesER`. -/
theorem Bridge.dratSimulatesER_iff_unpad : DratSimulatesERIffUnpad :=
  Unpadding.unpad_iff_dratSimulatesER.symm

/-- `Unpadding.pad_of_er`. -/
theorem Bridge.pad_of_er : PadOfER := fun _ _ _ u hF hocc _ hE =>
  Unpadding.pad_of_er hF hocc u hE

/-- `Unpadding.spare_of_pad` and `Unpadding.pad_of_spare`. -/
theorem Bridge.pad_isSpare : PadIsSpare := fun _ _ _ u hF =>
  ⟨fun _ hD => Unpadding.spare_of_pad hF u hD,
    fun hm hocc _ hD => Unpadding.pad_of_spare hm hF hocc u hD⟩

end Redundancy
