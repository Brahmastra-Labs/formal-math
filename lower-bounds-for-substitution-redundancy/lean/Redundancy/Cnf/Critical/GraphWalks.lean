import Redundancy.Cnf.Critical.RobustCentres

/-!
# Counting connected sets by walks

Lazy walks in a graph of bounded degree and the bound on the number of connected sets grown from a
root. Used to bound the failure probability of the restrictions of Theorem 2.
-/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Sparse SafeRestrictions

/-! ### Connected sets in an arbitrary graph -/

section Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → Prop) [DecidableRel G]

/-- A lazy walk in `G`. -/
def GIsWalk : List ι → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => G a b ∧ GIsWalk (b :: l)

omit [Fintype ι] [DecidableEq ι] [DecidableRel G] in
theorem gIsWalk_splice {w v : ι} (hwv : G w v) (hvw : G v w) :
    ∀ (l1 l2 : List ι), GIsWalk G (l1 ++ w :: l2) → GIsWalk G (l1 ++ w :: v :: w :: l2)
  | [], [], _ => ⟨hwv, hvw, trivial⟩
  | [], _ :: _, h => ⟨hwv, hvw, h⟩
  | [_], l2, h => ⟨h.1, gIsWalk_splice hwv hvw [] l2 h.2⟩
  | _ :: b :: l1, l2, h => ⟨h.1, gIsWalk_splice hwv hvw (b :: l1) l2 h.2⟩

/-- The `G`-neighbours of `u`. -/
def gNbr (u : ι) : Finset ι := univ.filter (G u)

/-- The lazy walks with `L` steps from `u`. -/
def gWalks : ℕ → ι → Finset (List ι)
  | 0, u => {[u]}
  | L + 1, u => (gNbr G u).biUnion fun v => (gWalks L v).image (u :: ·)

theorem card_gWalks_le {D : ℕ} (hD : ∀ u, (gNbr G u).card ≤ D) :
    ∀ (L : ℕ) (u : ι), (gWalks G L u).card ≤ D ^ L
  | 0, u => by simp [gWalks]
  | L + 1, u => by
    simp only [gWalks]
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ gNbr G u, ((gWalks G L v).image (u :: ·)).card
        ≤ ∑ _v ∈ gNbr G u, D ^ L :=
          sum_le_sum fun v _ => card_image_le.trans (card_gWalks_le hD L v)
      _ = (gNbr G u).card * D ^ L := by rw [sum_const, smul_eq_mul]
      _ ≤ D * D ^ L := Nat.mul_le_mul_right _ (hD u)
      _ = D ^ (L + 1) := by rw [pow_succ, mul_comm]

theorem mem_gWalks_of : ∀ (L : ℕ) (u : ι) (l : List ι), l.length = L + 1 → l.head? = some u →
    GIsWalk G l → l ∈ gWalks G L u
  | 0, u, l, hl, hh, _ => by
    match l, hl, hh with
    | [a], _, hh => simp at hh; simp [gWalks, hh]
  | L + 1, u, l, hl, hh, hw => by
    match l, hl, hh, hw with
    | a :: b :: l', hl, hh, hw =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [gWalks, mem_biUnion, mem_image]
      refine ⟨b, mem_filter.mpr ⟨mem_univ _, hw.1⟩, b :: l', ?_, rfl⟩
      exact mem_gWalks_of L b (b :: l') (by simpa using hl) rfl hw.2

/-- **Sets grown from a root along a symmetric relation.** -/
inductive GGrown (u : ι) : Finset ι → Prop where
  | single : GGrown u {u}
  | step {K : Finset ι} {v w : ι} : GGrown u K → w ∈ K → G w v → G v w → GGrown u (insert v K)

omit [Fintype ι] [DecidableRel G] in
theorem GGrown.root_mem {u : ι} {K : Finset ι} (h : GGrown G u K) : u ∈ K := by
  induction h with
  | single => exact mem_singleton_self u
  | step _ _ _ _ ih => exact mem_insert_of_mem ih

omit [Fintype ι] [DecidableRel G] in
theorem GGrown.exists_walk {u : ι} {K : Finset ι} (h : GGrown G u K) :
    ∃ l : List ι, GIsWalk G l ∧ l.head? = some u ∧ l.toFinset = K ∧
      l.length + 1 = 2 * K.card := by
  induction h with
  | single => exact ⟨[u], trivial, rfl, by simp, by simp⟩
  | @step K v w _ hw hwv hvw ih =>
    obtain ⟨l, hl, hh, hK, hlen⟩ := ih
    by_cases hv : v ∈ K
    · rw [insert_eq_of_mem hv]
      exact ⟨l, hl, hh, hK, hlen⟩
    · have hwl : w ∈ l := by rw [← List.mem_toFinset, hK]; exact hw
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hwl
      refine ⟨l1 ++ w :: v :: w :: l2, gIsWalk_splice G hwv hvw l1 l2 hl, ?_, ?_, ?_⟩
      · cases l1 <;> simp_all
      · rw [← hK]
        ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, mem_insert]
        tauto
      · rw [card_insert_of_notMem hv]
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega

/-- The grown sets of size `k` from `u`. -/
noncomputable def gGrownSets (u : ι) (k : ℕ) : Finset (Finset ι) := by
  classical
  exact univ.filter fun K : Finset ι => GGrown G u K ∧ K.card = k

omit [DecidableRel G] in
theorem mem_gGrownSets {u : ι} {k : ℕ} {K : Finset ι} :
    K ∈ gGrownSets G u k ↔ GGrown G u K ∧ K.card = k := by
  classical
  unfold gGrownSets
  convert mem_filter (s := univ) using 1
  simp

/-- **Connected sets are few, in any graph.** -/
theorem card_gGrownSets_le {D : ℕ} (hD : ∀ u, (gNbr G u).card ≤ D) (u : ι) (k : ℕ) :
    (gGrownSets G u k).card ≤ D ^ (2 * (k - 1)) := by
  classical
  refine le_trans (card_le_card (t := (gWalks G (2 * (k - 1)) u).image List.toFinset) ?_)
    (card_image_le.trans (card_gWalks_le G hD (2 * (k - 1)) u))
  intro K hK
  obtain ⟨hKg, hKk⟩ := (mem_gGrownSets G).mp hK
  obtain ⟨l, hl, hh, hlK, hlen⟩ := hKg.exists_walk
  have hpos : 0 < K.card := card_pos.mpr ⟨u, hKg.root_mem⟩
  exact mem_image.mpr ⟨l, mem_gWalks_of G _ u l (by omega) hh hl, hlK⟩

end Graph

/-! ### The centre graph -/

variable {n : ℕ}

/-- **Centres are adjacent** when their neighbourhoods meet. -/
def CAdj (F : Finset (Pattern n)) (x y : Fin n) : Prop := (nbhd F x ∩ nbhd F y).Nonempty

noncomputable instance (F : Finset (Pattern n)) : DecidableRel (CAdj F) := fun x y => by
  unfold CAdj; infer_instance

/-- The centres whose neighbourhood contains `v` are at most `1 + 3Δ`. -/
theorem card_mem_nbhd_le {F : Finset (Pattern n)} {Δ R : ℕ} (hF : CNF3SparseD F Δ R)
    (v : Fin n) : (univ.filter fun y => v ∈ nbhd F y).card ≤ 1 + 3 * Δ := by
  classical
  have hsub : (univ.filter fun y => v ∈ nbhd F y) ⊆ nbhd F v := by
    intro y hy
    have hv := (mem_filter.mp hy).2
    rcases mem_nbhd_iff.mp hv with rfl | ⟨Q, hQ, hyQ, hvQ⟩
    · exact mem_nbhd_self F _
    · exact support_subset_nbhd hQ hvQ hyQ
  exact (card_le_card hsub).trans (card_nbhd_le hF.supp3 v (hF.deg v))

/-- **The centre graph has degree at most `(1 + 3Δ)²`.** -/
theorem card_cNbr_le {F : Finset (Pattern n)} {Δ R : ℕ} (hF : CNF3SparseD F Δ R) (x : Fin n) :
    (gNbr (CAdj F) x).card ≤ (1 + 3 * Δ) ^ 2 := by
  classical
  have hsub : gNbr (CAdj F) x ⊆ (nbhd F x).biUnion fun v => univ.filter fun y => v ∈ nbhd F y := by
    intro y hy
    obtain ⟨v, hv⟩ := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hv).2⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ v ∈ nbhd F x, (univ.filter fun y => v ∈ nbhd F y).card
      ≤ ∑ _v ∈ nbhd F x, (1 + 3 * Δ) := sum_le_sum fun v _ => card_mem_nbhd_le hF v
    _ = (nbhd F x).card * (1 + 3 * Δ) := by rw [sum_const, smul_eq_mul]
    _ ≤ (1 + 3 * Δ) * (1 + 3 * Δ) :=
        Nat.mul_le_mul_right _ (card_nbhd_le hF.supp3 x (hF.deg x))
    _ = (1 + 3 * Δ) ^ 2 := by ring

theorem cAdj_symm {F : Finset (Pattern n)} {x y : Fin n} (h : CAdj F x y) : CAdj F y x := by
  unfold CAdj at *; rwa [inter_comm]

/-- **A connected centre set is grown from each of its points.** -/
theorem gGrown_of_nConn {F : Finset (Pattern n)} {E : Finset (Fin n)} (hc : NConn F E)
    {r : Fin n} (hr : r ∈ E) : GGrown (CAdj F) r E := by
  classical
  obtain ⟨K, hK, hmax⟩ := ((E.powerset.filter fun K => GGrown (CAdj F) r K)).exists_max_image
    card ⟨{r}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr), GGrown.single⟩⟩
  obtain ⟨hKE, hKg⟩ := mem_filter.mp hK
  rw [mem_powerset] at hKE
  by_cases hKeq : K = E
  · exact hKeq ▸ hKg
  exfalso
  have hne2 : (E \ K).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact fun h => hKeq (Subset.antisymm hKE h)
  have hnd := hc K hKE ⟨r, hKg.root_mem⟩ hne2
  rw [not_disjoint_iff] at hnd
  obtain ⟨v, hv1, hv2⟩ := hnd
  obtain ⟨x, hx, hvx⟩ := mem_biUnion.mp hv1
  obtain ⟨y, hy, hvy⟩ := mem_biUnion.mp hv2
  have hadj : CAdj F x y := ⟨v, mem_inter.mpr ⟨hvx, hvy⟩⟩
  have hg := GGrown.step hKg hx hadj (cAdj_symm hadj)
  have hyK : y ∉ K := (mem_sdiff.mp hy).2
  have := hmax (insert y K) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset (mem_sdiff.mp hy).1 hKE), hg⟩)
  rw [card_insert_of_notMem hyK] at this
  omega

open Classical in
/-- **The connected centre sets of size `k` are at most `n (1+3Δ)^{4(k-1)}`.** -/
theorem card_conn_le {F : Finset (Pattern n)} {Δ R : ℕ} (hF : CNF3SparseD F Δ R) (k : ℕ) :
    ((univ : Finset (Finset (Fin n))).filter fun E => NConn F E ∧ E.card = k ∧ E.Nonempty).card ≤
      n * ((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) := by
  have hsub : ((univ : Finset (Finset (Fin n))).filter fun E => NConn F E ∧ E.card = k ∧
      E.Nonempty) ⊆ (univ : Finset (Fin n)).biUnion fun r => gGrownSets (CAdj F) r k := by
    intro E hE
    obtain ⟨hc, hk, ⟨r, hr⟩⟩ := (mem_filter.mp hE).2
    exact mem_biUnion.mpr ⟨r, mem_univ _, (mem_gGrownSets (CAdj F)).mpr ⟨gGrown_of_nConn hc hr, hk⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ r : Fin n, (gGrownSets (CAdj F) r k).card
      ≤ ∑ _r : Fin n, ((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) :=
        sum_le_sum fun r _ => card_gGrownSets_le _ (card_cNbr_le hF) r k
    _ = n * ((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### The summation -/

theorem card_cenN_le {F : Finset (Pattern n)} {Δ R : ℕ} (hF : CNF3SparseD F Δ R)
    (E : Finset (Fin n)) : (cenN F E).card ≤ (1 + 3 * Δ) * E.card := by
  unfold cenN
  refine card_biUnion_le.trans ?_
  calc ∑ x ∈ E, (nbhd F x).card ≤ ∑ _x ∈ E, (1 + 3 * Δ) :=
        sum_le_sum fun x _ => card_nbhd_le hF.supp3 x (hF.deg x)
    _ = (1 + 3 * Δ) * E.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem qPeel_empty (F : Finset (Pattern n)) (R c a : ℕ) : qPeel F R c a ∅ = 0 := by
  classical
  unfold qPeel
  rw [filter_false_of_mem fun u _ (h : PeelBad F R c ∅ (sel u)) => Finset.not_nonempty_empty h.1]
  simp

/-- **The per-set bound in closed form**: `qPeel E ≤ 2^{(1+3Δ)|E|} p^{2 + ⌊|E| / 4c₀⌋}`. -/
theorem qPeel_le_pow {F : Finset (Pattern n)} {Δ R d R₀ R' a : ℕ} (hF : CNF3SparseD F Δ R)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R₀ → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * Δ < d) (hR : Δ * R' ≤ R₀) (hsr : SmallRobust F 2 (2 * (d * (3 * Δ + 3))))
    (E : Finset (Fin n)) :
    qPeel F R' (2 * (d * (3 * Δ + 3))) a E ≤
      (2 : ℝ) ^ ((1 + 3 * Δ) * E.card) *
        ((1 / 2 : ℝ) ^ a) ^ (2 + E.card / (4 * (d * (3 * Δ + 3)))) := by
  set c₀ := d * (3 * Δ + 3) with hc₀
  set k := E.card with hk
  set q := k / (4 * c₀) with hq
  clear_value q
  have hc0 : 0 < c₀ := Nat.mul_pos (by omega) (by omega)
  have hj : (k ≤ 2 * c₀ ∧ 2 + q ≤ 2) ∨ 2 * c₀ * (2 + q - 1) ≤ k := by
    by_cases hk2 : k ≤ 2 * c₀
    · left
      refine ⟨hk2, ?_⟩
      have : q = 0 := by rw [hq]; exact Nat.div_eq_of_lt (by omega)
      omega
    · right
      have h4 : 4 * c₀ * q ≤ k := by rw [hq]; exact Nat.mul_div_le k (4 * c₀)
      have e : 2 + q - 1 = 1 + q := by omega
      have h5 : 2 * c₀ * (1 + q) = 2 * c₀ + 2 * (c₀ * q) := by ring
      have h4' : 4 * (c₀ * q) ≤ k := by rw [← mul_assoc]; exact h4
      rw [e, h5]
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · rw [h0, mul_zero, mul_zero, add_zero]; omega
      · have : c₀ ≤ c₀ * q := Nat.le_mul_of_pos_right _ hpos
        omega
  refine (qPeel_le (a := a) hF.supp3 hF.deg hlit hexp hd hR le_rfl hsr le_rfl E hj).trans ?_
  have h1 : ((cenN F E).card.choose (2 + q) : ℝ) ≤ 2 ^ ((1 + 3 * Δ) * k) := by
    have := (Nat.choose_le_two_pow _ (2 + q)).trans
      (Nat.pow_le_pow_right (by norm_num) (card_cenN_le hF E))
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **One slice.** For `k ≥ 1`, with `M = 1 + 3Δ`, `A = M⁴ 2^M`, `2A ≤ 2^{a₁}`, `8 c₀ a₁ ≤ a`:
`(M²)^{2(k-1)} 2^{Mk} p^{2 + ⌊k/4c₀⌋} ≤ p² (2A)^{4c₀} 2^{-k}`. -/
theorem slice_le {Δ c₀ a a₁ k : ℕ} (hc0 : 0 < c₀) (hk : 1 ≤ k)
    (hA : 2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) ≤ 2 ^ a₁) (ha : 8 * c₀ * a₁ ≤ a) :
    ((((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) : ℕ) : ℝ) * (2 : ℝ) ^ ((1 + 3 * Δ) * k) *
        ((1 / 2 : ℝ) ^ a) ^ (2 + k / (4 * c₀)) ≤
      ((1 / 2 : ℝ) ^ a) ^ 2 * ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * c₀) *
        (1 / 2 : ℝ) ^ k := by
  generalize hMdef : 1 + 3 * Δ = M at hA ⊢
  set A : ℝ := ((M ^ 4 * 2 ^ M : ℕ) : ℝ) with hAdef
  set q := k / (4 * c₀) with hq
  set p : ℝ := (1 / 2 : ℝ) ^ a with hp
  have hMn : 0 < M := by omega
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMn
  clear hMdef
  have hA1 : (1 : ℝ) ≤ A := by
    rw [hAdef]; exact_mod_cast Nat.mul_pos (pow_pos hMn 4) (Nat.two_pow_pos M)
  have hp0 : 0 ≤ p := by positivity
  -- the left side is at most `A^k p^q p²`
  have hL : (((M : ℝ) ^ 2) ^ (2 * (k - 1))) * (2 : ℝ) ^ (M * k) ≤ A ^ k := by
    have h1 : ((M : ℝ) ^ 2) ^ (2 * (k - 1)) ≤ (M : ℝ) ^ (4 * k) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by omega)
    calc ((M : ℝ) ^ 2) ^ (2 * (k - 1)) * (2 : ℝ) ^ (M * k)
        ≤ (M : ℝ) ^ (4 * k) * (2 : ℝ) ^ (M * k) := by gcongr
      _ = A ^ k := by
        rw [hAdef]; push_cast
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 k, mul_comm M k]
  have hkey : A ^ k * p ^ q ≤ (2 * A) ^ (4 * c₀) * (1 / 2 : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · have hk4 : k < 4 * c₀ := by
        by_contra hc; push Not at hc
        have : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      rw [h0, pow_zero, mul_one]
      have e1 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have e : A ^ k = (2 * A) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [mul_pow, mul_comm ((2 : ℝ) ^ k), mul_assoc, e1, mul_one]
      rw [e]
      gcongr; linarith
    · have hk8 : k ≤ 8 * c₀ * q := by
        have := Nat.lt_mul_div_succ k (show 0 < 4 * c₀ by omega)
        rw [← hq] at this
        nlinarith
      have hpq : p ^ q ≤ (1 / 2 : ℝ) ^ (a₁ * k) := by
        rw [hp, ← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      have hA2 : A * (1 / 2 : ℝ) ^ a₁ ≤ 1 / 2 := by
        have h : ((2 * (M ^ 4 * 2 ^ M) : ℕ) : ℝ) ≤ ((2 ^ a₁ : ℕ) : ℝ) := by exact_mod_cast hA
        push_cast at h
        rw [hAdef]; push_cast
        have e : (2 : ℝ) ^ a₁ * (1 / 2 : ℝ) ^ a₁ = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) a₁]
      calc A ^ k * p ^ q ≤ A ^ k * (1 / 2 : ℝ) ^ (a₁ * k) := by gcongr
        _ = (A * (1 / 2 : ℝ) ^ a₁) ^ k := by rw [mul_pow, ← pow_mul, mul_comm a₁ k]
        _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hA2 k
        _ ≤ (2 * A) ^ (4 * c₀) * (1 / 2 : ℝ) ^ k := by
            have : (1 : ℝ) ≤ (2 * A) ^ (4 * c₀) := one_le_pow₀ (by linarith)
            nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) k]
  have e2 : p ^ (2 + q) = p ^ 2 * p ^ q := pow_add _ _ _
  have hcast : (((2 * (M ^ 4 * 2 ^ M) : ℕ) : ℝ)) = 2 * A := by
    rw [hAdef]; push_cast; ring
  rw [hcast]
  calc (((M ^ 2) ^ (2 * (k - 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (M * k) * p ^ (2 + q)
      = (((M : ℝ) ^ 2) ^ (2 * (k - 1)) * (2 : ℝ) ^ (M * k)) * p ^ q * p ^ 2 := by
        rw [e2]; push_cast; ring
    _ ≤ A ^ k * p ^ q * p ^ 2 := by gcongr
    _ ≤ (2 * A) ^ (4 * c₀) * (1 / 2 : ℝ) ^ k * p ^ 2 := by gcongr
    _ = p ^ 2 * (2 * A) ^ (4 * c₀) * (1 / 2 : ℝ) ^ k := by ring

open Classical in
/-- **The peeling failures over connected centre sets cost `O(n p²)`**, given `SmallRobust F 2`. -/
theorem sum_qPeel_le {F : Finset (Pattern n)} {Δ R d R₀ R' a a₁ : ℕ} (hF : CNF3SparseD F Δ R)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R₀ → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * Δ < d) (hR : Δ * R' ≤ R₀) (hsr : SmallRobust F 2 (2 * (d * (3 * Δ + 3))))
    (hA : 2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) ≤ 2 ^ a₁)
    (ha : 8 * (d * (3 * Δ + 3)) * a₁ ≤ a) :
    ∑ E ∈ (univ : Finset (Finset (Fin n))).filter (fun E => NConn F E ∧ E.card ≤ R'),
        qPeel F R' (2 * (d * (3 * Δ + 3))) a E ≤
      2 * n * ((1 / 2 : ℝ) ^ a) ^ 2 *
        ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * (d * (3 * Δ + 3))) := by
  set c₀ := d * (3 * Δ + 3) with hc₀
  have hc0 : 0 < c₀ := Nat.mul_pos (by omega) (by omega)
  set 𝒞 := (univ : Finset (Finset (Fin n))).filter (fun E => NConn F E ∧ E.card ≤ R') with h𝒞
  set p : ℝ := (1 / 2 : ℝ) ^ a with hp
  set W : ℝ := ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * c₀) with hW
  set g : ℕ → ℝ := fun k => if k = 0 then 0 else
    (2 : ℝ) ^ ((1 + 3 * Δ) * k) * p ^ (2 + k / (4 * c₀)) with hg
  have hper : ∀ E ∈ 𝒞, qPeel F R' (2 * c₀) a E ≤ g E.card := by
    intro E _
    by_cases h0 : E.card = 0
    · rw [card_eq_zero.mp h0, qPeel_empty]; simp [hg]
    · simp only [hg, if_neg h0]
      exact qPeel_le_pow hF hlit hexp hd hR hsr E
  refine (sum_le_sum hper).trans ?_
  rw [← sum_fiberwise_of_maps_to (s := 𝒞) (t := range (R' + 1)) (g := Finset.card)
    (fun E hE => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hE).2.2))]
  have hslice : ∀ k ∈ range (R' + 1), ∑ E ∈ 𝒞 with E.card = k, g E.card ≤
      n * p ^ 2 * W * (1 / 2 : ℝ) ^ k := by
    intro k _
    rw [sum_congr rfl fun E hE => by rw [(mem_filter.mp hE).2], sum_const, nsmul_eq_mul]
    by_cases hk0 : k = 0
    · simp only [hg, if_pos hk0, mul_zero]; positivity
    · have hfib : (𝒞.filter fun E => E.card = k).card ≤
          n * ((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) := by
        refine (card_le_card fun E hE => ?_).trans (card_conn_le hF k)
        obtain ⟨hE𝒞, hEk⟩ := mem_filter.mp hE
        obtain ⟨-, hc, -⟩ := mem_filter.mp hE𝒞
        exact mem_filter.mpr ⟨mem_univ _, hc, hEk, card_pos.mp (by omega)⟩
      have hfib' : ((𝒞.filter fun E => E.card = k).card : ℝ) ≤
          n * ((((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) : ℕ) : ℝ) := by exact_mod_cast hfib
      simp only [hg, if_neg hk0]
      have hs := slice_le (Δ := Δ) (a := a) hc0 (by omega) hA ha (k := k)
      rw [← hp] at hs
      calc ((𝒞.filter fun E => E.card = k).card : ℝ) *
            ((2 : ℝ) ^ ((1 + 3 * Δ) * k) * p ^ (2 + k / (4 * c₀)))
          ≤ (n * ((((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) : ℕ) : ℝ)) *
              ((2 : ℝ) ^ ((1 + 3 * Δ) * k) * p ^ (2 + k / (4 * c₀))) :=
            mul_le_mul_of_nonneg_right hfib' (by positivity)
        _ = n * (((((1 + 3 * Δ) ^ 2) ^ (2 * (k - 1)) : ℕ) : ℝ) * (2 : ℝ) ^ ((1 + 3 * Δ) * k) *
              p ^ (2 + k / (4 * c₀))) := by ring
        _ ≤ n * (p ^ 2 * W * (1 / 2 : ℝ) ^ k) := by
            gcongr
        _ = n * p ^ 2 * W * (1 / 2 : ℝ) ^ k := by ring
  refine (sum_le_sum hslice).trans ?_
  rw [← mul_sum]
  have hgeo := sum_geometric_two_le (R' + 1)
  have hnW : 0 ≤ (n : ℝ) * p ^ 2 * W := by positivity
  calc (n : ℝ) * p ^ 2 * W * ∑ i ∈ range (R' + 1), (1 / 2 : ℝ) ^ i ≤ n * p ^ 2 * W * 2 :=
        mul_le_mul_of_nonneg_left hgeo hnW
    _ = 2 * n * p ^ 2 * W := by ring

/-- **Each failure is unlikely**: `qPeel E ≤ p² (2A)^{4c₀}`. -/
theorem qPeel_le_W {F : Finset (Pattern n)} {Δ R d R₀ R' a a₁ : ℕ} (hF : CNF3SparseD F Δ R)
    (hlit : ∀ (x : Fin n) (b : Bool), 5 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R₀ → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : 2 * Δ < d) (hR : Δ * R' ≤ R₀) (hsr : SmallRobust F 2 (2 * (d * (3 * Δ + 3))))
    (hA : 2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) ≤ 2 ^ a₁)
    (ha : 8 * (d * (3 * Δ + 3)) * a₁ ≤ a) (E : Finset (Fin n)) :
    qPeel F R' (2 * (d * (3 * Δ + 3))) a E ≤ ((1 / 2 : ℝ) ^ a) ^ 2 *
      ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * (d * (3 * Δ + 3))) := by
  have hc0 : 0 < d * (3 * Δ + 3) := Nat.mul_pos (by omega) (by omega)
  by_cases h0 : E.card = 0
  · rw [card_eq_zero.mp h0, qPeel_empty]; positivity
  refine (qPeel_le_pow hF hlit hexp hd hR hsr E).trans ?_
  have hs := slice_le (Δ := Δ) (a := a) hc0 (Nat.one_le_iff_ne_zero.mpr h0) hA ha
  have h1 : (1 : ℝ) ≤ ((((1 + 3 * Δ) ^ 2) ^ (2 * (E.card - 1)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 + 3 * Δ) * E.card) *
      ((1 / 2 : ℝ) ^ a) ^ (2 + E.card / (4 * (d * (3 * Δ + 3)))) := by positivity
  have hh : (1 / 2 : ℝ) ^ E.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hW0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ a) ^ 2 *
      ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * (d * (3 * Δ + 3))) := by positivity
  nlinarith

/-- `p² (2A)^{4c₀} ≤ 1/2`. -/
theorem pW_le_half {Δ c₀ a a₁ : ℕ} (hc0 : 0 < c₀)
    (hA : 2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) ≤ 2 ^ a₁) (ha : 8 * c₀ * a₁ ≤ a) :
    ((1 / 2 : ℝ) ^ a) ^ 2 * ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * c₀) ≤
      1 / 2 := by
  have ha1 : 1 ≤ a₁ := by
    have h1 : 0 < (1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ) :=
      Nat.mul_pos (pow_pos (by omega) 4) (pow_pos (by norm_num) _)
    rcases Nat.eq_zero_or_pos a₁ with h | h
    · rw [h] at hA; simp at hA; omega
    · exact h
  have hX : 1 ≤ a₁ * (4 * c₀) := Nat.mul_pos ha1 (by omega)
  have hX2 : a₁ * (4 * c₀) + 1 ≤ 2 * a := by
    have e : 8 * c₀ * a₁ = 2 * (a₁ * (4 * c₀)) := by ring
    omega
  have hW : ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * c₀) ≤
      (2 : ℝ) ^ (a₁ * (4 * c₀)) := by
    rw [pow_mul (2 : ℝ)]
    have h : ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ a₁ := by
      exact_mod_cast hA
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _
  have he : ((1 / 2 : ℝ) ^ a) ^ 2 = (1 / 2 : ℝ) ^ (a₁ * (4 * c₀)) *
      (1 / 2 : ℝ) ^ (2 * a - a₁ * (4 * c₀)) := by
    rw [← pow_mul, ← pow_add]; congr 1
    omega
  have h1 : (2 : ℝ) ^ (a₁ * (4 * c₀)) * (1 / 2 : ℝ) ^ (a₁ * (4 * c₀)) = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℝ) ^ (2 * a - a₁ * (4 * c₀)) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (2 * a - a₁ * (4 * c₀)) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  calc ((1 / 2 : ℝ) ^ a) ^ 2 * ((2 * ((1 + 3 * Δ) ^ 4 * 2 ^ (1 + 3 * Δ)) : ℕ) : ℝ) ^ (4 * c₀)
      ≤ ((1 / 2 : ℝ) ^ a) ^ 2 * (2 : ℝ) ^ (a₁ * (4 * c₀)) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 * a - a₁ * (4 * c₀)) *
          ((2 : ℝ) ^ (a₁ * (4 * c₀)) * (1 / 2 : ℝ) ^ (a₁ * (4 * c₀))) := by rw [he]; ring
    _ ≤ 1 / 2 := by rw [h1, mul_one]; exact h2

end Critical

end Cnf

end Redundancy
