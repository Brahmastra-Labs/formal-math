import Redundancy.OtherSystems.BCClosurePeeling
import Redundancy.OtherSystems.BCXorCriticality

/-!
# Expansion of the two-sorted system

The expansion of the two-sorted constraint system from vertex expansion of the formula, and the size
lower bound for RAT over Res(⊕). Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## `CritExp` from vertex expansion

Let `Γ` be a set of constraints (clauses `C`, criticality constraints of
the centres `Z`) none of which peels relative to the window `S`. Let `C_Z` be the
clauses of `F` through a centre, `C_out` the clauses of `C` through no centre, and count the
incidences of `C⁺ = C_Z ∪ C_out`:

* a stuck centre has a sign all of whose (at least four) clauses carry a second centre, or a
  variable in `S`, or a variable in a second clause of `C⁺`.

With `X = Σ_u (deg u − 1) = 3|C⁺| − |V(C⁺)|` this gives
`2X + D|S| ≥ 2|Z| + 2|C_Z| + 3|C_out|`, and `(2 − 1/d)` expansion gives `d X ≤ (d+1)|C⁺|`.
Hence `2(d − D)|Z| + (d − 2)|C_out| ≤ d D |S|` and, for `d > D`, `d ≥ 3`:
`|Γ| ≤ d D (D + 2) |S|` (`critExp_of_expansion`). The count is the two-sorted, antitone
version ; it needs no token bookkeeping.

**Result.** `sparse_critExp`, `sparse_bcXor_size_floor`: at a sample of the layered model with
`(2 − 1/(4P+1))` expansion and no excess, `F ∪ critBoard F` has no polynomial calculus
refutation of degree `D` over any field, and every refutation in BC⁻ / RAT⁻ over Res(⊕) has
`2^{D²/(100 n)} ≤ 3 · 2^{6P+1} · S`, for every `D ≥ 32 (6P + 1)` with
`2 k D (1 + (6P+1) k) (2P + 1) ≤ bcDupRexp P N`, `k = (4P+1) 2P (2P+2)`. The hypotheses hold
with high probability (`expD_whp`, ; `LNoExcess`); the statement here is at one
sample. -/

namespace Redundancy

namespace BCXor

open Finset Cnf XorRigidity Counting NearAutomorphism XorExpansion

variable {n : ℕ}

/-! ### Counting -/

theorem two_le_degIn {C : Finset (Pattern n)} {Q Q' : Pattern n} {u : Fin n} (hQ : Q ∈ C)
    (hQ' : Q' ∈ C) (hne : Q ≠ Q') (hu : u ∈ Q.support) (hu' : u ∈ Q'.support) :
    2 ≤ degIn C u := by
  classical
  unfold degIn
  exact Finset.one_lt_card.mpr ⟨Q, mem_filter.mpr ⟨hQ, hu⟩, Q', mem_filter.mpr ⟨hQ', hu'⟩, hne⟩

theorem degIn_mono {C C' : Finset (Pattern n)} (h : C ⊆ C') (u : Fin n) :
    degIn C u ≤ degIn C' u := by
  classical
  unfold degIn
  exact card_le_card (filter_subset_filter _ h)

open Classical in
/-- The variables of `Q` off the centres that lie in a second clause. -/
noncomputable def nsOf (Cp : Finset (Pattern n)) (Z : Finset (Fin n)) (Q : Pattern n) : ℕ :=
  (Q.support.filter fun u => u ∉ Z ∧ 2 ≤ degIn Cp u).card

open Classical in
/-- The variables of `Q` in the window. -/
noncomputable def ssOf (S : Finset (Fin n)) (Q : Pattern n) : ℕ :=
  (Q.support.filter fun u => u ∈ S).card

open Classical in
/-- The centres in `Q`. -/
noncomputable def cenOf (Z : Finset (Fin n)) (Q : Pattern n) : ℕ :=
  (Z.filter fun z => z ∈ Q.support).card

open Classical in
theorem one_le_nsOf {Cp : Finset (Pattern n)} {Z : Finset (Fin n)} {Q : Pattern n} {u : Fin n}
    (hu : u ∈ Q.support) (huZ : u ∉ Z) (h2 : 2 ≤ degIn Cp u) : 1 ≤ nsOf Cp Z Q :=
  card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huZ, h2⟩⟩

open Classical in
theorem one_le_ssOf {S : Finset (Fin n)} {Q : Pattern n} {u : Fin n} (hu : u ∈ Q.support)
    (huS : u ∈ S) : 1 ≤ ssOf S Q :=
  card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huS⟩⟩

open Classical in
theorem two_le_cenOf {Z : Finset (Fin n)} {Q : Pattern n} {z z' : Fin n} (hz : z ∈ Z)
    (hz' : z' ∈ Z) (hne : z ≠ z') (h : z ∈ Q.support) (h' : z' ∈ Q.support) : 2 ≤ cenOf Z Q :=
  Finset.one_lt_card.mpr ⟨z, mem_filter.mpr ⟨hz, h⟩, z', mem_filter.mpr ⟨hz', h'⟩, hne⟩

open Classical in
theorem sum_nsOf (Cp C' : Finset (Pattern n)) (Z : Finset (Fin n)) :
    ∑ Q ∈ C', nsOf Cp Z Q = ∑ u, if u ∉ Z ∧ 2 ≤ degIn Cp u then degIn C' u else 0 :=
  sum_card_filter_support C' _

open Classical in
theorem sum_ssOf_le {F : Finset (Pattern n)} {D : ℕ}
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D) {C' : Finset (Pattern n)}
    (hC : C' ⊆ F) (S : Finset (Fin n)) : ∑ Q ∈ C', ssOf S Q ≤ D * S.card := by
  have h1 : ∑ Q ∈ C', ssOf S Q = ∑ u, if u ∈ S then degIn C' u else 0 :=
    sum_card_filter_support C' _
  rw [h1, sum_ite_mem, univ_inter]
  calc ∑ u ∈ S, degIn C' u ≤ ∑ _u ∈ S, D := sum_le_sum fun u _ => by
        refine (degIn_mono hC u).trans ?_
        unfold degIn
        exact hdeg u
    _ = D * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
theorem sum_cenOf (CZ : Finset (Pattern n)) (Z : Finset (Fin n)) :
    ∑ Q ∈ CZ, cenOf Z Q = ∑ z ∈ Z, degIn CZ z := by
  unfold cenOf degIn
  simp only [card_filter]
  rw [sum_comm]

open Classical in
/-- **`CritExp` from `(2 − 1/d)` vertex expansion.** -/
theorem critExp_of_expansion {F : Finset (Pattern n)} {D d R s : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hdeg : ∀ x, (F.filter fun Q => x ∈ Q.support).card ≤ D)
    (hlit : ∀ (x : Fin n) (b : Bool), 4 ≤ (F.filter fun Q => (x, b) ∈ Q.fixed).card)
    (hexp : ∀ C ⊆ F, C.card ≤ R → (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hd : D < d) (hd3 : 3 ≤ d) (hR : (D + 1) * s ≤ R) :
    CritExp F s (d * D * (D + 2)) := by
  intro Γ hΓ hΓs S hst
  set Z := Γ.toRight with hZdef
  set C := Γ.toLeft with hCdef
  have hCF : C ⊆ F := fun Q hQ => by
    have := hΓ (mem_toLeft.mp hQ)
    simpa using this
  set CZ := cenCl F Z with hCZdef
  set Cout := C.filter (fun Q => ∀ z ∈ Z, z ∉ Q.support) with hCoutdef
  set Cp := CZ ∪ Cout with hCpdef
  have hCZF : CZ ⊆ F := fun Q hQ => (mem_cenCl.mp hQ).1
  have hCoutF : Cout ⊆ F := fun Q hQ => hCF (mem_filter.mp hQ).1
  have hCpF : Cp ⊆ F := union_subset hCZF hCoutF
  have hdisj : Disjoint CZ Cout := by
    rw [disjoint_left]
    intro Q h1 h2
    obtain ⟨-, z, hz, hzQ⟩ := mem_cenCl.mp h1
    exact (mem_filter.mp h2).2 z hz hzQ
  have hcp : Cp.card = CZ.card + Cout.card := card_union_of_disjoint hdisj
  have hCsub : C ⊆ Cp := by
    intro Q hQ
    by_cases h : ∀ z ∈ Z, z ∉ Q.support
    · exact mem_union_right _ (mem_filter.mpr ⟨hQ, h⟩)
    · push Not at h
      obtain ⟨z, hz, hzQ⟩ := h
      exact mem_union_left _ (mem_cenCl.mpr ⟨hCF hQ, z, hz, hzQ⟩)
  have hCcard : C.card ≤ Cout.card + CZ.card :=
    (card_le_card hCsub).trans (by rw [hcp, add_comm])
  have hCoutC : Cout.card ≤ C.card := card_le_card (filter_subset _ _)
  have hΓcard : Z.card + C.card = Γ.card := by
    rw [add_comm]
    exact Finset.card_toLeft_add_card_toRight
  -- the clauses through the centres
  have hCZcard : CZ.card ≤ D * Z.card := by
    have : CZ ⊆ Z.biUnion (clThrough F) := by
      intro Q hQ
      obtain ⟨hQF, x, hx, hxQ⟩ := mem_cenCl.mp hQ
      exact mem_biUnion.mpr ⟨x, hx, mem_clThrough.mpr ⟨hQF, hxQ⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    calc ∑ x ∈ Z, (clThrough F x).card ≤ ∑ _x ∈ Z, D := sum_le_sum fun x _ => by
          unfold clThrough; exact hdeg x
      _ = D * Z.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hCpR : Cp.card ≤ R := by
    have h1 : (D + 1) * Γ.card ≤ (D + 1) * s := Nat.mul_le_mul_left _ hΓs
    have h2 : D * Z.card + C.card ≤ (D + 1) * Γ.card := by
      rw [← hΓcard]
      nlinarith
    omega
  have hex := hexp Cp hCpF hCpR
  -- incidences
  have hinc : 3 * Cp.card = ∑ u, degIn Cp u := by
    have h1 := sum_card_filter_support Cp (fun _ : Fin n => True)
    simp only [if_true, filter_true_of_mem (fun _ _ => trivial)] at h1
    rw [← h1, sum_congr rfl fun Q hQ => h3 Q (hCpF hQ), sum_const, smul_eq_mul, mul_comm]
  have hV : (Cp.biUnion Pattern.support).card = ∑ u, if 1 ≤ degIn Cp u then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext u
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    unfold degIn
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
    constructor
    · rintro ⟨Q, hQ, hu⟩
      exact ⟨Q, mem_filter.mpr ⟨hQ, hu⟩⟩
    · rintro ⟨Q, hQ⟩
      exact ⟨Q, (mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩
  set X := ∑ u, (degIn Cp u - 1) with hXdef
  have hVX : 3 * Cp.card = (Cp.biUnion Pattern.support).card + X := by
    rw [hinc, hV, hXdef, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h <;> omega
  -- expansion: d X ≤ (d + 1) |C⁺|
  have hA : d * X ≤ (d + 1) * Cp.card := by
    have h1 : d * (3 * Cp.card) = d * (Cp.biUnion Pattern.support).card + d * X := by
      rw [hVX, Nat.mul_add]
    have h2 : (2 * d - 1) * Cp.card + (d + 1) * Cp.card = d * (3 * Cp.card) := by
      rw [← Nat.add_mul, show 2 * d - 1 + (d + 1) = 3 * d by omega]
      ring
    omega
  -- the centres
  have hdegZ : ∀ z ∈ Z, degIn CZ z ≤ degIn Cp z := fun z _ => degIn_mono subset_union_left z
  have hsplit : ∑ Q ∈ Cp, nsOf Cp Z Q = ∑ Q ∈ CZ, nsOf Cp Z Q + ∑ Q ∈ Cout, nsOf Cp Z Q :=
    sum_union hdisj
  have hII : 2 * (∑ z ∈ Z, degIn CZ z) + (∑ Q ∈ CZ, nsOf Cp Z Q + ∑ Q ∈ Cout, nsOf Cp Z Q) ≤
      2 * X + 2 * Z.card := by
    rw [← hsplit, sum_nsOf, hXdef]
    have h1 : 2 * (∑ z ∈ Z, degIn CZ z) = ∑ u, if u ∈ Z then 2 * degIn CZ u else 0 := by
      rw [sum_ite_mem, univ_inter, mul_sum]
    have h2 : 2 * Z.card = ∑ u, if u ∈ Z then 2 else 0 := by
      rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    by_cases huZ : u ∈ Z
    · have := hdegZ u huZ
      simp only [huZ, not_true_eq_false, false_and, if_false, if_true]
      omega
    · simp only [huZ, not_false_eq_true, true_and, if_false]
      split_ifs with h2' <;> omega
  -- stuck clauses off the centres
  have hout : 3 * Cout.card ≤ ∑ Q ∈ Cout, nsOf Cp Z Q + ∑ Q ∈ Cout, ssOf S Q := by
    rw [← sum_add_distrib]
    calc 3 * Cout.card = ∑ _Q ∈ Cout, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ Cout, (nsOf Cp Z Q + ssOf S Q) := sum_le_sum fun Q hQ => ?_
    obtain ⟨hQC, hQZ⟩ := mem_filter.mp hQ
    have hQΓ : Sum.inl Q ∈ Γ := mem_toLeft.mp hQC
    have hsub : Q.support ⊆ (Q.support.filter fun u => u ∉ Z ∧ 2 ≤ degIn Cp u) ∪
        (Q.support.filter fun u => u ∈ S) := by
      intro u hu
      by_cases huS : u ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, huS⟩)
      · refine mem_union_left _ (mem_filter.mpr ⟨hu, fun huZ => hQZ u huZ hu, ?_⟩)
        have hc : ∃ c ∈ Γ, c ≠ Sum.inl Q ∧ u ∈ (critSys F).cv c := by
          by_contra hc
          exact hst _ hQΓ ⟨u, hu, huS, fun c hc' hne hu' => hc ⟨c, hc', hne, hu'⟩⟩
        obtain ⟨c, hcΓ, hne, huc⟩ := hc
        rcases c with Q' | z'
        · have hQ' : Q' ∈ C := mem_toLeft.mpr hcΓ
          exact two_le_degIn (mem_union_right _ hQ) (hCsub hQ') (fun e => hne (by rw [e]))
            hu huc
        · have hz' : z' ∈ Z := mem_toRight.mpr hcΓ
          rcases mem_nbhd_iff.mp huc with rfl | ⟨R', hR', hzR, huR⟩
          · exact absurd hu (hQZ u hz')
          · exact two_le_degIn (mem_union_right _ hQ)
              (mem_union_left _ (mem_cenCl.mpr ⟨hR', z', hz', hzR⟩))
              (fun e => hQZ z' hz' (by rw [e]; exact hzR)) hu huR
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [h3 Q (hCF hQC)] at this
    exact this
  have hSS : ∑ Q ∈ CZ, ssOf S Q + ∑ Q ∈ Cout, ssOf S Q ≤ D * S.card := by
    rw [← sum_union hdisj]
    exact sum_ssOf_le hdeg hCpF S
  -- stuck centres
  have hcen1 : ∀ Q ∈ CZ, 1 ≤ cenOf Z Q := fun Q hQ => by
    obtain ⟨-, z, hz, hzQ⟩ := mem_cenCl.mp hQ
    exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hzQ⟩⟩
  have hI : 4 * Z.card + 2 * CZ.card ≤
      2 * (∑ z ∈ Z, degIn CZ z) + ∑ Q ∈ CZ, nsOf Cp Z Q + ∑ Q ∈ CZ, ssOf S Q := by
    -- the weight of a clause through a centre
    set wt : Pattern n → ℕ := fun Q => if 2 ≤ cenOf Z Q then 1 else nsOf Cp Z Q + ssOf S Q
      with hwt
    have hz4 : ∀ z ∈ Z, 4 ≤ ∑ Q ∈ CZ, if z ∈ Q.support then wt Q else 0 := by
      intro z hz
      have hzΓ : Sum.inr z ∈ Γ := mem_toRight.mp hz
      have h := hst _ hzΓ
      have h' : ∃ s : Bool, ∀ Q ∈ F, (z, !s) ∈ Q.fixed → ∃ u ∈ Q.support, u ≠ z ∧
          ¬ (u ∉ S ∧ ∀ c ∈ Γ, c ≠ Sum.inr z → c ≠ Sum.inl Q → u ∉ (critSys F).cv c) := by
        by_contra hcon
        refine h fun s => ?_
        by_contra hs
        refine hcon ⟨s, fun Q hQ hx => ?_⟩
        by_contra hq
        refine hs ⟨Q, hQ, hx, fun u hu hux => ?_⟩
        by_contra hu'
        exact hq ⟨u, hu, hux, hu'⟩
      obtain ⟨s, hs⟩ := h'
      set Bad := F.filter (fun Q => (z, !s) ∈ Q.fixed) with hBad
      have hBadCZ : Bad ⊆ CZ := fun Q hQ =>
        mem_cenCl.mpr ⟨(mem_filter.mp hQ).1, z, hz, mem_support_of_fixed (mem_filter.mp hQ).2⟩
      have hone : ∀ Q ∈ Bad, 1 ≤ if z ∈ Q.support then wt Q else 0 := by
        intro Q hQ
        obtain ⟨hQF, hzQ⟩ := mem_filter.mp hQ
        have hzs : z ∈ Q.support := mem_support_of_fixed hzQ
        rw [if_pos hzs, hwt]
        by_cases h2 : 2 ≤ cenOf Z Q
        · simp only [if_pos h2]
          exact le_refl 1
        · simp only [if_neg h2]
          obtain ⟨u, hu, huz, hnot⟩ := hs Q hQF hzQ
          have huZ : u ∉ Z := fun huZ => h2 (two_le_cenOf hz huZ (Ne.symm huz) hzs hu)
          by_cases huS : u ∈ S
          · exact (one_le_ssOf hu huS).trans (Nat.le_add_left _ _)
          · have hc : ∃ c ∈ Γ, c ≠ Sum.inr z ∧ c ≠ Sum.inl Q ∧ u ∈ (critSys F).cv c := by
              by_contra hc
              exact hnot ⟨huS, fun c hc' h1 h2' hu' => hc ⟨c, hc', h1, h2', hu'⟩⟩
            obtain ⟨c, hcΓ, hne1, hne2, huc⟩ := hc
            refine (one_le_nsOf hu huZ ?_).trans (Nat.le_add_right _ _)
            rcases c with Q' | z'
            · have hQ' : Q' ∈ C := mem_toLeft.mpr hcΓ
              exact two_le_degIn (mem_union_left _ (hBadCZ hQ)) (hCsub hQ')
                (fun e => hne2 (by rw [e])) hu huc
            · have hz' : z' ∈ Z := mem_toRight.mpr hcΓ
              have hzz : z' ≠ z := fun e => hne1 (by rw [e])
              rcases mem_nbhd_iff.mp huc with rfl | ⟨R', hR', hzR, huR⟩
              · exact absurd hz' huZ
              · refine two_le_degIn (mem_union_left _ (hBadCZ hQ))
                  (mem_union_left _ (mem_cenCl.mpr ⟨hR', z', hz', hzR⟩)) (fun e => ?_) hu huR
                exact h2 (two_le_cenOf hz hz' (Ne.symm hzz) hzs (by rw [e]; exact hzR))
      calc 4 ≤ Bad.card := hlit z (!s)
        _ = ∑ _Q ∈ Bad, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ Q ∈ Bad, if z ∈ Q.support then wt Q else 0 := sum_le_sum hone
        _ ≤ ∑ Q ∈ CZ, if z ∈ Q.support then wt Q else 0 :=
            sum_le_sum_of_subset hBadCZ
    have h1 : 4 * Z.card ≤ ∑ Q ∈ CZ, cenOf Z Q * wt Q := by
      calc 4 * Z.card = ∑ _z ∈ Z, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ Z, ∑ Q ∈ CZ, if z ∈ Q.support then wt Q else 0 := sum_le_sum hz4
        _ = ∑ Q ∈ CZ, ∑ z ∈ Z, if z ∈ Q.support then wt Q else 0 := sum_comm
        _ = ∑ Q ∈ CZ, cenOf Z Q * wt Q := sum_congr rfl fun Q _ => by
            rw [← sum_filter, sum_const, smul_eq_mul]
            rfl
    have h2 : ∑ Q ∈ CZ, cenOf Z Q * wt Q + 2 * CZ.card ≤
        ∑ Q ∈ CZ, (2 * cenOf Z Q + nsOf Cp Z Q + ssOf S Q) := by
      have : 2 * CZ.card = ∑ _Q ∈ CZ, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [this, ← sum_add_distrib]
      refine sum_le_sum fun Q hQ => ?_
      have ha := hcen1 Q hQ
      rw [hwt]
      by_cases h2 : 2 ≤ cenOf Z Q
      · simp only [if_pos h2]
        omega
      · simp only [if_neg h2]
        have ha1 : cenOf Z Q = 1 := by omega
        rw [ha1]
        omega
    have h3' : ∑ Q ∈ CZ, (2 * cenOf Z Q + nsOf Cp Z Q + ssOf S Q) =
        2 * (∑ z ∈ Z, degIn CZ z) + ∑ Q ∈ CZ, nsOf Cp Z Q + ∑ Q ∈ CZ, ssOf S Q := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_cenOf]
    omega
  -- the combination
  have hstar : 2 * Z.card + 2 * CZ.card + 3 * Cout.card ≤ 2 * X + D * S.card := by omega
  have hstar' := Nat.mul_le_mul_left d hstar
  have hd1 : D + 1 ≤ d := hd
  have h5 : 2 * (D + 1) * Z.card ≤ 2 * d * Z.card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd1)
  have h6 : 3 * Cout.card ≤ d * Cout.card := Nat.mul_le_mul_right _ hd3
  have h7 : 2 * Z.card + Cout.card ≤ d * D * S.card := by nlinarith
  have h8 : (D + 1) * (2 * Z.card + Cout.card) ≤ (D + 1) * (d * D * S.card) :=
    Nat.mul_le_mul_left _ h7
  nlinarith

end BCXor

/-! ### The layered model -/

namespace Cnf

namespace Sparse

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset Filter BCXor

variable {P N : ℕ}

/-- The neighbourhood bound of the layered model. -/
def bxW (P : ℕ) : ℕ := 1 + 3 * (2 * P)

/-- The expansion constant of the two-sorted system. -/
def bxK (P : ℕ) : ℕ := (4 * P + 1) * (2 * P) * (2 * P + 2)

/-- The number of constraints up to which the two-sorted system expands. -/
def bxS (P N : ℕ) : ℕ := N * 3 / (108 * P) ^ (4 * P + 1) / (2 * P + 1)

/-- The window size. -/
def bxM (P N : ℕ) : ℕ := bxS P N / (2 * bxK P)

/-- **The degree of the lower bound**: `n / P^{O(P)}`, linear in `n = 3N`. -/
def bxD (P N : ℕ) : ℕ := bxM P N / (1 + bxW P * bxK P)

theorem bxK_pos (hP : 1 ≤ P) : 0 < bxK P := by
  unfold bxK
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem bx_params (P N : ℕ) :
    (2 * P + 1) * bxS P N ≤ N * 3 / (108 * P) ^ (4 * P + 1) ∧
      2 * (bxK P * bxM P N) ≤ bxS P N ∧
      bxD P N + bxW P * (bxK P * bxD P N) ≤ bxM P N ∧ bxD P N ≤ bxS P N := by
  refine ⟨Nat.mul_div_le _ _, ?_, ?_, ?_⟩
  · have := Nat.mul_div_le (bxS P N) (2 * bxK P)
    unfold bxM
    rw [← mul_assoc]
    exact this
  · have := Nat.mul_div_le (bxM P N) (1 + bxW P * bxK P)
    unfold bxD
    calc bxM P N / (1 + bxW P * bxK P) + bxW P * (bxK P * (bxM P N / (1 + bxW P * bxK P)))
        = (1 + bxW P * bxK P) * (bxM P N / (1 + bxW P * bxK P)) := by ring
      _ ≤ bxM P N := this
  · exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)

/-- The degree is eventually large. -/
theorem eventually_bxD_ge (hP : 1 ≤ P) (M : ℕ) : ∀ᶠ N : ℕ in atTop, M ≤ bxD P N := by
  filter_upwards [eventually_ge_atTop ((108 * P) ^ (4 * P + 1) *
    ((2 * P + 1) * (2 * bxK P * ((1 + bxW P * bxK P) * M))))] with N hN
  have hA : 0 < (108 * P) ^ (4 * P + 1) := by positivity
  have hK := bxK_pos hP
  unfold bxD bxM bxS
  rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega),
    Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le hA]
  calc M * (1 + bxW P * bxK P) * (2 * bxK P) * (2 * P + 1) * (108 * P) ^ (4 * P + 1)
      = (108 * P) ^ (4 * P + 1) *
          ((2 * P + 1) * (2 * bxK P * ((1 + bxW P * bxK P) * M))) := by ring
    _ ≤ N := hN
    _ ≤ N * 3 := by omega

end Sparse

end Cnf

end Redundancy
