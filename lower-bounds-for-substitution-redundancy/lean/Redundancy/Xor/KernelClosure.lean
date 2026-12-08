import Mathlib

/-!
# Kernel-closed sets of variables

For equations given as sets of variables: the kernels of a set `Y` (sets of variables whose flip
breaks only equations that meet `Y`), the boundary of a set, and the closure of `Y` under small
kernels when small sets have large boundaries (`exists_kernelClosure`). Used for Theorem 5
(narrow witnesses).
-/

namespace Redundancy

namespace XorKernel

open Finset

variable {α ι : Type*} [Fintype ι] [DecidableEq α]

/-- The boundary: equations meeting `S` exactly once. -/
def bd (V : ι → Finset α) (S : Finset α) : Finset ι := univ.filter fun u => (V u ∩ S).card = 1

/-- `K` is a `Y`-kernel: `K ⊄ Y`, and every equation meeting `K` oddly meets `Y`. -/
def IsKernel (V : ι → Finset α) (Y K : Finset α) : Prop :=
  ¬ K ⊆ Y ∧ ∀ u, Odd (V u ∩ K).card → ¬ Disjoint (V u) Y

/-- `Y` has no kernel of size at most `r`. -/
def KernelClosed (V : ι → Finset α) (Y : Finset α) (r : ℕ) : Prop :=
  ∀ K : Finset α, K.card ≤ r → ¬ IsKernel V Y K

/-- **Adding a kernel does not enlarge the boundary.** -/
theorem bd_union_subset (V : ι → Finset α) {Y K : Finset α}
    (hK : ∀ u, Odd (V u ∩ K).card → ¬ Disjoint (V u) Y) : bd V (Y ∪ K) ⊆ bd V Y := by
  intro u hu
  have h1 := (mem_filter.mp hu).2
  obtain ⟨z, hz⟩ := card_eq_one.mp h1
  have hzu : z ∈ V u ∩ (Y ∪ K) := by rw [hz]; exact mem_singleton_self z
  have hsub : ∀ w ∈ V u, w ∈ Y ∪ K → w = z := fun w hw hw' => by
    have : w ∈ V u ∩ (Y ∪ K) := mem_inter.mpr ⟨hw, hw'⟩
    rw [hz] at this; exact mem_singleton.mp this
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_cases hzY : z ∈ Y
  · refine card_eq_one.mpr ⟨z, ?_⟩
    ext w
    simp only [mem_inter, mem_singleton]
    exact ⟨fun ⟨hw, hwY⟩ => hsub w hw (mem_union_left _ hwY),
      fun h => h ▸ ⟨(mem_inter.mp hzu).1, hzY⟩⟩
  · exfalso
    have hzK : z ∈ K := by
      rcases mem_union.mp (mem_inter.mp hzu).2 with h | h
      · exact absurd h hzY
      · exact h
    have hVK : V u ∩ K = {z} := by
      ext w
      simp only [mem_inter, mem_singleton]
      exact ⟨fun ⟨hw, hwK⟩ => hsub w hw (mem_union_right _ hwK),
        fun h => h ▸ ⟨(mem_inter.mp hzu).1, hzK⟩⟩
    have hdis : Disjoint (V u) Y := disjoint_left.mpr fun w hw hwY => by
      have := hsub w hw (mem_union_left _ hwY)
      exact hzY (this ▸ hwY)
    exact hK u (by rw [hVK, card_singleton]; exact odd_one) hdis

omit [Fintype ι] in
/-- **A kernel-closed set leaves every small flip a kept equation to violate.** -/
theorem odd_avoid_of_closed {V : ι → Finset α} {Y : Finset α} {r : ℕ} (hY : KernelClosed V Y r)
    {K : Finset α} (hKr : K.card ≤ r) (hKY : ¬ K ⊆ Y) :
    ∃ u, Odd (V u ∩ K).card ∧ Disjoint (V u) Y := by
  have hK' : (K \ Y).card ≤ r := (card_le_card sdiff_subset).trans hKr
  have hne : ¬ K \ Y ⊆ Y := by
    intro h
    obtain ⟨w, hwK, hwY⟩ := not_subset.mp hKY
    exact hwY (h (mem_sdiff.mpr ⟨hwK, hwY⟩))
  have hnk := hY _ hK'
  unfold IsKernel at hnk
  push Not at hnk
  obtain ⟨u, hodd, hdis⟩ := hnk hne
  refine ⟨u, ?_, hdis⟩
  have heq : V u ∩ K = V u ∩ (K \ Y) := by
    ext w
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨hw, hwK⟩ => ⟨hw, hwK, disjoint_left.mp hdis hw⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [heq]; exact hodd

/-- `|∂Y| ≤ D·|Y|` when every variable lies in at most `D` equations. -/
theorem card_bd_le (V : ι → Finset α) [DecidableEq ι] {D : ℕ}
    (hdeg : ∀ x, (univ.filter fun u => x ∈ V u).card ≤ D) (Y : Finset α) :
    (bd V Y).card ≤ D * Y.card := by
  have hsub : bd V Y ⊆ Y.biUnion fun x => univ.filter fun u => x ∈ V u := by
    intro u hu
    obtain ⟨z, hz⟩ := card_eq_one.mp (mem_filter.mp hu).2
    have hz' : z ∈ V u ∩ Y := by rw [hz]; exact mem_singleton_self z
    exact mem_biUnion.mpr ⟨z, (mem_inter.mp hz').2, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp
        hz').1⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ x ∈ Y, (univ.filter fun u => x ∈ V u).card ≤ ∑ _x ∈ Y, D := sum_le_sum fun x _ => hdeg x
    _ = D * Y.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The kernel closure exists and is small**, under boundary expansion of sets of at most
`s₀` variables: every `Y` with `|∂Y| + c·r ≤ c·s₀` lies in a set `Ŷ` that has no kernel of
size `≤ r` and satisfies `c·|Ŷ| ≤ |∂Y|`. -/
theorem exists_kernelClosure [Fintype α] (V : ι → Finset α) {c s₀ r : ℕ}
    (hc : 0 < c) (hexp : ∀ S : Finset α, S.card ≤ s₀ → c * S.card ≤ (bd V S).card)
    (Y : Finset α) (hY : Y.card ≤ s₀) (hroom : (bd V Y).card + c * r ≤ c * s₀) :
    ∃ Yh : Finset α, Y ⊆ Yh ∧ KernelClosed V Yh r ∧ c * Yh.card ≤ (bd V Y).card := by
  classical
  set Zs := (univ : Finset (Finset α)).filter fun Z => Y ⊆ Z ∧ bd V Z ⊆ bd V Y ∧ Z.card ≤ s₀
  have hYZ : Y ∈ Zs := mem_filter.mpr ⟨mem_univ _, subset_rfl, subset_rfl, hY⟩
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image Zs card ⟨Y, hYZ⟩
  obtain ⟨-, hYZ', hbd, hZs⟩ := mem_filter.mp hZ
  have hcZ : c * Z.card ≤ (bd V Y).card := (hexp Z hZs).trans (card_le_card hbd)
  refine ⟨Z, hYZ', fun K hKr hK => ?_, hcZ⟩
  have hbd' := (bd_union_subset V hK.2).trans hbd
  have hcard : (Z ∪ K).card ≤ Z.card + r := (card_union_le Z K).trans (by omega)
  have hs : (Z ∪ K).card ≤ s₀ := by
    have h1 : c * (Z ∪ K).card ≤ c * Z.card + c * r := by
      calc c * (Z ∪ K).card ≤ c * (Z.card + r) := Nat.mul_le_mul_left _ hcard
        _ = c * Z.card + c * r := by ring
    have h2 : c * (Z ∪ K).card ≤ c * s₀ := by omega
    exact Nat.le_of_mul_le_mul_left h2 hc
  have hmem : Z ∪ K ∈ Zs :=
    mem_filter.mpr ⟨mem_univ _, hYZ'.trans subset_union_left, hbd', hs⟩
  have hlt : Z.card < (Z ∪ K).card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun h => hK.1 ?_⟩)
    rw [h]; exact subset_union_right
  exact absurd (hmax _ hmem) (not_le.mpr hlt)

end XorKernel

end Redundancy
