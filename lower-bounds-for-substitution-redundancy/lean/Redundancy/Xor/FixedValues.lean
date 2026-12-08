import Redundancy.Xor.Charge

/-!
# Parity systems with fixed values

Parity defects of clusters, the `𝔽₂` alternative for parity systems with fixed values, and inertness
modulo a pattern. Used for Theorem 1.
-/

/-! ## Value-sensitive boundness

* **The defect.** The *defect* of a set `K` of constraints at a corner `v` is the parity
  of the number of constraints of `K` that `v` violates (`defect`). It depends only on the
  values of `v` on the *odd boundary* `oddBdry T K`, the variables read an odd number of times by
  `K` (`defect_eq`, `defect_congr`). It is additive under symmetric difference
  (`defect_symmDiff`), and flipping one odd-boundary variable flips it (`defect_flip`). A corner
  satisfying `K` has defect `0`.
* **The 𝔽₂ alternative** (`exists_sat_or_defect`). Given values `w` on a set `P` of
  variables, either some corner agreeing with `w` on `P` satisfies every constraint of `F`, or
  some `K ⊆ F` has its odd boundary inside `P` and odd defect at `w`. Proof: a linear map
  `(𝔽₂)^{switches off P} → (𝔽₂)^F` and a separating dual vector; its support is `K`.
* **`InertModV`.** The bound disjunct of `InertModC` with the set `S` replaced by a
  pattern `β`. A blanket `Q` is bound when its pull-back has at most two variables, misses
  `supp β`, puts a constant on `Q`, and some `K` with fewer than `r` constraints has odd
  boundary inside `supp β ∪ pull`, meeting the pull-back, and odd defect at every corner that
  agrees with `β` and the pull-back. `NoNormInertRuinV` asks this only for patterns `β` that are
  *locally consistent* at radius `2r`: no `K` with fewer than `2r` constraints and odd boundary
  inside `supp β` has odd defect at a corner covering `β`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The defect of a cluster -/

/-- A Boolean as an element of `𝔽₂`. -/
def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem b2z_xor (a b : Bool) : b2z (a ^^ b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_not (a : Bool) : b2z (!a) = b2z a + 1 := by cases a <;> decide

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- The variables read an odd number of times by `K`. -/
def oddBdry (T : ParityBoard n ι) (K : Finset ι) : Finset (Fin n) :=
  univ.filter fun p => Odd (K.filter fun u => p ∈ vars T u).card

omit [Fintype ι] [DecidableEq ι] in
theorem mem_oddBdry {T : ParityBoard n ι} {K : Finset ι} {p : Fin n} :
    p ∈ oddBdry T K ↔ Odd (K.filter fun u => p ∈ vars T u).card := by
  simp [oddBdry]

omit [Fintype ι] [DecidableEq ι] in
/-- The boundary variables (read once) are odd-boundary variables. -/
theorem bdry_subset_oddBdry (T : ParityBoard n ι) (K : Finset ι) : bdry T K ⊆ oddBdry T K := by
  intro p hp
  simp only [bdry, mem_filter, mem_univ, true_and] at hp
  rw [mem_oddBdry, hp]
  exact odd_one

/-- `1` if `v` violates `u`, else `0`. -/
def viol (T : ParityBoard n ι) (v : Vertex n) (u : ι) : ZMod 2 :=
  if u ∈ T.violated v then 1 else 0

/-- **The defect** of `K` at `v`: the parity of the number of violated constraints of `K`. -/
def defect (T : ParityBoard n ι) (K : Finset ι) (v : Vertex n) : ZMod 2 :=
  ∑ u ∈ K, viol T v u

omit [Fintype ι] [DecidableEq ι] in
theorem b2z_par (T : ParityBoard n ι) (v : Vertex n) (u : ι) :
    b2z ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = ∑ p ∈ vars T u, b2z (v p) := by
  have h1 : T.i u ∉ ({T.j u, T.k u} : Finset (Fin n)) := by simp [T.hij u, T.hik u]
  have h2 : T.j u ∉ ({T.k u} : Finset (Fin n)) := by simp [T.hjk u]
  rw [vars, sum_insert h1, sum_insert h2, sum_singleton, b2z_xor, b2z_xor, add_assoc]

theorem viol_eq (T : ParityBoard n ι) (v : Vertex n) (u : ι) :
    viol T v u = ∑ p ∈ vars T u, b2z (v p) + (1 + b2z (T.charge u)) := by
  rw [← b2z_par, viol]
  split_ifs with h
  · rw [mem_violated] at h
    rw [h]
    generalize b2z (T.charge u) = a
    fin_cases a <;> decide
  · rw [mem_violated] at h
    revert h
    generalize ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = a
    generalize T.charge u = c
    cases a <;> cases c <;> decide

omit [Fintype ι] [DecidableEq ι] in
/-- **Counting reads mod 2.** `∑_{u ∈ K} ∑_{p ∈ u} x_p = ∑_{p ∈ ∂_odd K} x_p` in `𝔽₂`. -/
theorem sum_vars_eq_oddBdry (T : ParityBoard n ι) (K : Finset ι) (x : Fin n → ZMod 2) :
    ∑ u ∈ K, ∑ p ∈ vars T u, x p = ∑ p ∈ oddBdry T K, x p := by
  classical
  have h1 : ∀ u ∈ K, ∑ p ∈ vars T u, x p = ∑ p, if p ∈ vars T u then x p else 0 := by
    intro u _
    rw [sum_ite_mem, univ_inter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ p : Fin n, (∑ u ∈ K, if p ∈ vars T u then x p else 0) =
      ((K.filter fun u => p ∈ vars T u).card : ZMod 2) * x p := by
    intro p
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun p _ => h2 p, oddBdry, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [(ZMod.natCast_eq_one_iff_odd).mpr h, one_mul]
  · rw [(ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp h), zero_mul]

/-- **The defect depends only on the odd boundary.** -/
theorem defect_eq (T : ParityBoard n ι) (K : Finset ι) (v : Vertex n) :
    defect T K v = ∑ p ∈ oddBdry T K, b2z (v p) + ∑ u ∈ K, (1 + b2z (T.charge u)) := by
  rw [defect]
  simp only [viol_eq]
  rw [sum_add_distrib, sum_vars_eq_oddBdry T K fun p => b2z (v p)]

theorem defect_congr (T : ParityBoard n ι) (K : Finset ι) {v v' : Vertex n}
    (h : ∀ p ∈ oddBdry T K, v p = v' p) : defect T K v = defect T K v' := by
  rw [defect_eq, defect_eq, sum_congr rfl fun p hp => by rw [h p hp]]

/-- **Flipping one odd-boundary variable flips the defect.** -/
theorem defect_flip (T : ParityBoard n ι) (K : Finset ι) {v v' : Vertex n} {y : Fin n}
    (hy : y ∈ oddBdry T K) (hvy : v' y = !v y) (h : ∀ p, p ≠ y → v p = v' p) :
    defect T K v' = defect T K v + 1 := by
  have hs : ∑ p ∈ (oddBdry T K).erase y, b2z (v' p) =
      ∑ p ∈ (oddBdry T K).erase y, b2z (v p) :=
    sum_congr rfl fun p hp => by rw [h p (ne_of_mem_erase hp)]
  rw [defect_eq, defect_eq, ← add_sum_erase _ _ hy, ← add_sum_erase _ _ hy, hvy, b2z_not, hs]
  ring

theorem defect_eq_zero_of_sat (T : ParityBoard n ι) {K : Finset ι} {v : Vertex n}
    (h : ∀ u ∈ K, u ∉ T.violated v) : defect T K v = 0 := by
  rw [defect]
  exact sum_eq_zero fun u hu => by simp [viol, h u hu]

theorem defect_symmDiff (T : ParityBoard n ι) (K₀ K₁ : Finset ι) (v : Vertex n) :
    defect T (symmDiff K₀ K₁) v = defect T K₀ v + defect T K₁ v := by
  unfold defect
  rw [symmDiff_def, sup_eq_union, sum_union disjoint_sdiff_sdiff]
  have e0 := sum_inter_add_sum_sdiff K₀ K₁ (viol T v)
  have e1 := sum_inter_add_sum_sdiff K₁ K₀ (viol T v)
  rw [inter_comm] at e1
  rw [← e0, ← e1]
  have := zmod2_add_self (∑ u ∈ K₀ ∩ K₁, viol T v u)
  linear_combination (-1 : ZMod 2) * this

omit [Fintype ι] in
theorem mem_oddBdry_symmDiff {T : ParityBoard n ι} {K₀ K₁ : Finset ι} {p : Fin n} :
    p ∈ oddBdry T (symmDiff K₀ K₁) ↔ (p ∈ oddBdry T K₀ ↔ p ∉ oddBdry T K₁) := by
  simp only [mem_oddBdry]
  have hf : (symmDiff K₀ K₁).filter (fun u => p ∈ vars T u) =
      symmDiff (K₀.filter fun u => p ∈ vars T u) (K₁.filter fun u => p ∈ vars T u) := by
    ext u; simp [mem_symmDiff]; tauto
  rw [hf]
  set A := K₀.filter fun u => p ∈ vars T u
  set B := K₁.filter fun u => p ∈ vars T u
  have hAB : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at h2
    omega
  have : Odd (symmDiff A B).card ↔ Odd (A.card + B.card) := by
    rw [← hAB, Nat.odd_add]; simp only [even_two_mul, iff_true]
  rw [this, Nat.odd_add, Nat.not_odd_iff_even]

omit [Fintype ι] in
theorem oddBdry_symmDiff_subset (T : ParityBoard n ι) (K₀ K₁ : Finset ι) :
    oddBdry T (symmDiff K₀ K₁) ⊆ oddBdry T K₀ ∪ oddBdry T K₁ := by
  intro p hp
  rw [mem_oddBdry_symmDiff] at hp
  by_cases h : p ∈ oddBdry T K₀
  · exact mem_union_left _ h
  · exact mem_union_right _ (by tauto)

/-! ### The 𝔽₂ alternative -/

/-- Flip the corner `w` where `z = 1`. -/
def flipBy (w : Vertex n) (z : Fin n → ZMod 2) : Vertex n := fun p => w p ^^ decide (z p = 1)

theorem b2z_flipBy (w : Vertex n) (z : Fin n → ZMod 2) (p : Fin n) :
    b2z (flipBy w z p) = b2z (w p) + z p := by
  unfold flipBy
  rw [b2z_xor]
  congr 1
  generalize z p = a
  fin_cases a <;> rfl

theorem viol_flipBy (T : ParityBoard n ι) (w : Vertex n) (z : Fin n → ZMod 2) (u : ι) :
    viol T (flipBy w z) u = viol T w u + ∑ p ∈ vars T u, z p := by
  rw [viol_eq, viol_eq]
  simp only [b2z_flipBy, sum_add_distrib]
  ring

/-- The parity equations of `F`, as a linear map. -/
noncomputable def eqMap (T : ParityBoard n ι) (F : Finset ι) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
  LinearMap.pi fun u => if u ∈ F then ∑ p ∈ vars T u, LinearMap.proj p else 0

omit [Fintype ι] in
theorem eqMap_apply (T : ParityBoard n ι) (F : Finset ι) (z : Fin n → ZMod 2) (u : ι) :
    eqMap T F z u = if u ∈ F then ∑ p ∈ vars T u, z p else 0 := by
  simp only [eqMap, LinearMap.pi_apply]
  split_ifs <;> simp [LinearMap.sum_apply]

/-- The vectors vanishing on `P`. -/
def offP (P : Finset (Fin n)) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {z | ∀ p ∈ P, z p = 0}
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' p _ := rfl
  smul_mem' c z hz p hp := by simp [hz p hp]

/-- **The 𝔽₂ alternative.** Either some corner agreeing with `w` on `P` satisfies every
constraint of `F`, or some `K ⊆ F` has its odd boundary inside `P` and odd defect at `w`. -/
theorem exists_sat_or_defect (T : ParityBoard n ι) (F : Finset ι) (P : Finset (Fin n))
    (w : Vertex n) :
    (∃ v : Vertex n, (∀ p ∈ P, v p = w p) ∧ ∀ u ∈ F, u ∉ T.violated v) ∨
      ∃ K ⊆ F, oddBdry T K ⊆ P ∧ defect T K w ≠ 0 := by
  classical
  set b : ι → ZMod 2 := fun u => if u ∈ F then viol T w u else 0 with hbdef
  by_cases hb : b ∈ (offP P).map (eqMap T F)
  · left
    obtain ⟨z, hz, hzb⟩ := Submodule.mem_map.mp hb
    refine ⟨flipBy w z, fun p hp => ?_, fun u hu hv => ?_⟩
    · have : z p = 0 := hz p hp
      simp [flipBy, this]
    · have h1 := congrFun hzb u
      rw [eqMap_apply, if_pos hu] at h1
      simp only [hbdef, if_pos hu] at h1
      have h2 : viol T (flipBy w z) u = 0 := by rw [viol_flipBy, h1, zmod2_add_self]
      simp [viol, hv] at h2
  · right
    obtain ⟨f, hfb, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
    set y : ι → ZMod 2 := fun u => f (Pi.single u 1) with hydef
    have hfx : ∀ x : ι → ZMod 2, f x = ∑ u, x u * y u := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine sum_congr rfl fun u _ => ?_
      have : (Pi.single u (x u) : ι → ZMod 2) = x u • (Pi.single u (1 : ZMod 2) : ι → ZMod 2) := by
        ext j
        by_cases h : j = u
        · subst h; simp
        · simp [h]
      rw [this, map_smul, smul_eq_mul]
    set K := F.filter fun u => y u = 1 with hKdef
    have hsumK : ∀ g : ι → ZMod 2, (∑ u, (if u ∈ F then g u else 0) * y u) = ∑ u ∈ K, g u := by
      intro g
      have e1 : (∑ u, (if u ∈ F then g u else 0) * y u) = ∑ u, if u ∈ F then g u * y u else 0 :=
        sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [e1, sum_ite_mem, univ_inter, hKdef, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      split_ifs with h
      · rw [h, mul_one]
      · have : y u = 0 := (zmod2_eq_zero_or_one (y u)).resolve_right h
        rw [this, mul_zero]
    refine ⟨K, filter_subset _ _, fun q hq => ?_, ?_⟩
    · by_contra hqP
      have hmem : (Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) ∈ offP P := by
        intro p hp
        have : p ≠ q := fun h => hqP (h ▸ hp)
        simp [this]
      have h0 : f (eqMap T F (Pi.single q 1)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.mem_map_of_mem (f := eqMap T F) hmem)
        exact (Submodule.eq_bot_iff _).mp hf0 _ this
      rw [hfx] at h0
      have hs : ∀ u, eqMap T F (Pi.single q (1 : ZMod 2)) u =
          if u ∈ F then (if q ∈ vars T u then 1 else 0) else 0 := by
        intro u
        rw [eqMap_apply, sum_pi_single']
      simp_rw [hs] at h0
      rw [hsumK, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h0
      rw [mem_oddBdry] at hq
      exact (Nat.not_even_iff_odd.mpr hq) ((ZMod.natCast_eq_zero_iff_even).mp h0)
    · rw [hfx] at hfb
      have : (∑ u, b u * y u) = ∑ u ∈ K, viol T w u := hsumK (viol T w)
      rw [this] at hfb
      exact hfb

/-! ### Inert modulo a pattern, value-sensitively -/

/-- **The value-sensitive bound disjunct.** -/
def BoundV (T : ParityBoard n ι) (r : ℕ) (β : Pattern n) (σ : LitSubst n) (Q : Pattern n) :
    Prop :=
  (∃ ib ∈ Q.fixed, ∃ c, σ ib.1 = .inl c) ∧ (litVars (σ.pull Q.fixed)).card ≤ 2 ∧
    Disjoint (litVars (σ.pull Q.fixed)) β.support ∧
    ∃ K : Finset ι, K.Nonempty ∧ K.card < r ∧
      oddBdry T K ⊆ β.support ∪ litVars (σ.pull Q.fixed) ∧
      ¬ Disjoint (oddBdry T K) (litVars (σ.pull Q.fixed)) ∧
      ∀ v : Vertex n, β.Covers v → (∀ jb ∈ σ.pull Q.fixed, v jb.1 = jb.2) → defect T K v ≠ 0

/-- **Inert modulo a pattern `β`**, value-sensitively. -/
def InertModV (T : ParityBoard n ι) (r : ℕ) (β : Pattern n) (σ : LitSubst n) : Prop :=
  ∀ Q ∈ board T, σ.Kills Q.fixed ∨ Contra (σ.pull Q.fixed) ∨
    (∃ Q' ∈ board T, Q'.fixed ⊆ σ.pull Q.fixed) ∨ BoundV T r β σ Q

/-- **Local consistency of `β` at radius `r`**: no cluster of fewer than `r` constraints with
odd boundary inside `supp β` has odd defect at a corner covering `β`. -/
def LocConsistent (T : ParityBoard n ι) (r : ℕ) (β : Pattern n) : Prop :=
  ∀ K : Finset ι, K.card < r → oddBdry T K ⊆ β.support → ∀ v : Vertex n, β.Covers v →
    defect T K v = 0

/-- **Without constants, inert modulo a pattern is inert** (the bound disjunct asks for a
constant): case (b1) is unaffected. -/
theorem InertModV.inert_of_noConst {T : ParityBoard n ι} {r : ℕ} {β : Pattern n}
    {σ : LitSubst n} (hσ : ∀ x, ∃ q, σ x = .inr q) (h : InertModV T r β σ) : Inert T σ := by
  intro Q hQ
  rcases h Q hQ with h | h | h | ⟨⟨ib, -, c, hc⟩, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · obtain ⟨q, hq⟩ := hσ ib.1
    rw [hq] at hc
    exact absurd hc (by simp)

/-! ### Collapses onto one variable are not bound -/

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

end XorRigidity

end Redundancy
