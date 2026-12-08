import Redundancy.Deletion.ExtensionLowerBound
import Redundancy.Foundations.CaseSplitER

/-!
# Hardness magnification for extended resolution

Hardness magnification for extended resolution by kernels, and how far the lower bounds of the
library are from its hypothesis. Discussed in the concluding section.
-/

namespace Redundancy

namespace Magnify

open Finset HelperDepth DeletionLowerBound

/-! ### Renaming a run along a placement -/

section Push

variable {n N : ℕ}

/-- A step, with its variables renamed by `ρ`. -/
def pushStep (ρ : Fin n ↪ Fin N) : FaceERStep n → FaceERStep N
  | .sieve A => .sieve (A.lift ρ)
  | .extend z a b g => .extend (ρ z) (ρ a) (ρ b) g

theorem lines_pushStep (ρ : Fin n ↪ Fin N) (s : FaceERStep n) : (pushStep ρ s).lines = s.lines := by
  cases s <;> rfl

theorem erSize_map_pushStep (ρ : Fin n ↪ Fin N) (L : List (FaceERStep n)) :
    faceERSize (L.map (pushStep ρ)) = faceERSize L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [faceERSize, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, lines_pushStep]

/-- **A checked run survives renaming and new axioms.** If the run `L` is checked from `G`,
the family `H` contains the renamed `G`, and no face of `H` reads a renamed helper of `L`, then
the renamed run is checked from `H` and writes every renamed face of the old run. -/
theorem ERChecked.push (ρ : Fin n ↪ Fin N) : ∀ (L : List (FaceERStep n)) (G : Finset (Pattern n))
    (H : Finset (Pattern N)), ERChecked G L → G.image (Pattern.lift ρ) ⊆ H →
    (∀ P ∈ H, ∀ z ∈ erHelpers L, ρ z ∉ P.support) →
    ERChecked H (L.map (pushStep ρ)) ∧
      (erFamily G L).image (Pattern.lift ρ) ⊆ erFamily H (L.map (pushStep ρ))
  | [], _, _, _, hsub, _ => ⟨trivial, hsub⟩
  | .sieve A :: L, G, H, hc, hsub, hfr => by
    obtain ⟨hstep, hrest⟩ := hc
    have hsub' : (insert A G).image (Pattern.lift ρ) ⊆ insert (A.lift ρ) H := by
      rw [Finset.image_insert]
      exact Finset.insert_subset_insert _ hsub
    have hfr' : ∀ P ∈ insert (A.lift ρ) H, ∀ z ∈ erHelpers L, ρ z ∉ P.support := by
      intro P hP z hz
      rcases Finset.mem_insert.mp hP with rfl | hP
      · rw [support_lift]
        intro hmem
        obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hmem
        rw [ρ.injective hiz] at hi
        exact ERChecked.helpers_fresh hrest A (Finset.mem_insert_self _ _) z hz hi
      · exact hfr P hP z (Finset.mem_union_right _ hz)
    obtain ⟨h1, h2⟩ := ERChecked.push ρ L (insert A G) (insert (A.lift ρ) H) hrest hsub' hfr'
    exact ⟨⟨sieve_mono hsub (DeletionLowerBound.FamilySieveStep.lift ρ hstep), h1⟩, h2⟩
  | .extend z a b g :: L, G, H, hc, hsub, hfr => by
    obtain ⟨⟨haz, hbz, -⟩, hrest⟩ := hc
    have hsub' : (G ∪ defBlankets z a b g).image (Pattern.lift ρ) ⊆
        H ∪ defBlankets (ρ z) (ρ a) (ρ b) g := by
      rw [Finset.image_union]
      refine Finset.union_subset_union hsub ?_
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      exact lift_mem_defBlankets ρ hQ
    have hfr' : ∀ P ∈ H ∪ defBlankets (ρ z) (ρ a) (ρ b) g, ∀ z' ∈ erHelpers L,
        ρ z' ∉ P.support := by
      intro P hP z' hz'
      rcases Finset.mem_union.mp hP with hP | hP
      · exact hfr P hP z' (Finset.mem_union_right _ hz')
      · intro hmem
        have h3 := support_subset_of_mem_defBlankets hP hmem
        have hz3 : z' ∈ ({z, a, b} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
          rcases h3 with h | h | h
          · exact Or.inl (ρ.injective h)
          · exact Or.inr (Or.inl (ρ.injective h))
          · exact Or.inr (Or.inr (ρ.injective h))
        obtain ⟨Q, hQ, hzQ⟩ := exists_defBlanket_reads g haz hbz hz3
        exact ERChecked.helpers_fresh hrest Q (Finset.mem_union_right _ hQ) z' hz' hzQ
    obtain ⟨h1, h2⟩ := ERChecked.push ρ L _ _ hrest hsub' hfr'
    exact ⟨⟨⟨fun h => haz (ρ.injective h), fun h => hbz (ρ.injective h), fun P hP =>
      hfr P hP z (Finset.mem_union_left _ (Finset.mem_singleton_self z))⟩, h1⟩, h2⟩

open Classical in
/-- **Moving a refutation to a superset system.** Let `F` be a family on the `k`-cube, placed in
an `N`-cube by `ι` and refuted there by `L`. Let `H` be a family on the `n`-cube that contains
`F` placed by `e`. Then `H`, on the first variables of the `(n + N)`-cube, has a refutation with
the same number of lines: the variables read by `F` go where `e` sends them, every other variable
of the old run goes above `n`. -/
theorem erRefutes_place {k n N : ℕ} {F : Finset (Pattern k)} (ι : Fin k ↪ Fin N)
    {L : List (FaceERStep N)} (hL : FaceERRefutes (F.image (Pattern.lift ι)) L) (e : Fin k ↪ Fin n)
    {H : Finset (Pattern n)} (hsub : F.image (Pattern.lift e) ⊆ H) :
    ∃ L' : List (FaceERStep (n + N)),
      FaceERRefutes (H.image (Pattern.lift (cubeEmb (Nat.le_add_right n N)))) L' ∧
        faceERSize L' = faceERSize L := by
  set S : Finset (Fin k) := F.biUnion Pattern.support with hS
  let f : Fin N → Fin (n + N) := fun i =>
    if hi : ∃ j, j ∈ S ∧ ι j = i then Fin.castAdd N (e hi.choose) else Fin.natAdd n i
  have hf_in : ∀ j ∈ S, f (ι j) = Fin.castAdd N (e j) := by
    intro j hj
    have hi : ∃ j', j' ∈ S ∧ ι j' = ι j := ⟨j, hj, rfl⟩
    simp only [f, dif_pos hi]
    rw [ι.injective hi.choose_spec.2]
  have hf_out : ∀ i, (¬ ∃ j, j ∈ S ∧ ι j = i) → f i = Fin.natAdd n i := fun i hi => by
    simp only [f, dif_neg hi]
  have hmix : ∀ j ∈ S, ∀ i', (¬ ∃ j, j ∈ S ∧ ι j = i') → f (ι j) ≠ f i' := by
    intro j hj i' hi' hii
    rw [hf_in j hj, hf_out i' hi'] at hii
    have h1 := congrArg Fin.val hii
    have h2 := (e j).isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  have hf_inj : Function.Injective f := by
    intro i i' hii
    by_cases hi : ∃ j, j ∈ S ∧ ι j = i <;> by_cases hi' : ∃ j, j ∈ S ∧ ι j = i'
    · obtain ⟨j, hj, rfl⟩ := hi
      obtain ⟨j', hj', rfl⟩ := hi'
      rw [hf_in j hj, hf_in j' hj'] at hii
      rw [e.injective (Fin.castAdd_injective _ _ hii)]
    · obtain ⟨j, hj, rfl⟩ := hi
      exact absurd hii (hmix j hj i' hi')
    · obtain ⟨j, hj, rfl⟩ := hi'
      exact absurd hii.symm (hmix j hj i hi)
    · rw [hf_out i hi, hf_out i' hi'] at hii
      exact Fin.natAdd_injective _ _ hii
  let ρ : Fin N ↪ Fin (n + N) := ⟨f, hf_inj⟩
  have hsub' : (F.image (Pattern.lift ι)).image (Pattern.lift ρ) ⊆
      H.image (Pattern.lift (cubeEmb (Nat.le_add_right n N))) := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ
    have hRe : (R.lift ι).lift ρ = (R.lift e).lift (cubeEmb (Nat.le_add_right n N)) := by
      rw [Pattern.lift_lift, Pattern.lift_lift]
      refine lift_congr fun i hi => ?_
      have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨R, hR, hi⟩
      show f (ι i) = cubeEmb (Nat.le_add_right n N) (e i)
      rw [hf_in i hiS]
      rfl
    rw [hRe]
    exact Finset.mem_image_of_mem _ (hsub (Finset.mem_image_of_mem _ hR))
  have hfr : ∀ P ∈ H.image (Pattern.lift (cubeEmb (Nat.le_add_right n N))),
      ∀ z ∈ erHelpers L, ρ z ∉ P.support := by
    intro P hP z hz hmem
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP
    rw [support_lift] at hmem
    obtain ⟨x, -, hxz⟩ := Finset.mem_image.mp hmem
    by_cases hi : ∃ j, j ∈ S ∧ ι j = z
    · obtain ⟨j, hj, rfl⟩ := hi
      obtain ⟨R, hR, hjR⟩ := Finset.mem_biUnion.mp hj
      refine ERChecked.helpers_fresh hL.1 (R.lift ι) (Finset.mem_image_of_mem _ hR) _ hz ?_
      rw [support_lift]
      exact Finset.mem_image_of_mem _ hjR
    · have h1 : (cubeEmb (Nat.le_add_right n N) x).val = (f z).val := congrArg Fin.val hxz
      rw [hf_out z hi] at h1
      have h2 := x.isLt
      simp only [cubeEmb, Function.Embedding.coeFn_mk, Fin.val_castLE, Fin.val_natAdd] at h1
      omega
  obtain ⟨h1, h2⟩ := ERChecked.push ρ L _ _ hL.1 hsub' hfr
  refine ⟨L.map (pushStep ρ), ⟨h1, h2 ?_⟩, erSize_map_pushStep ρ L⟩
  rw [← lift_empty ρ]
  exact Finset.mem_image_of_mem _ hL.2

end Push

/-! ### Cost, kernels, padding -/

/-! ### Magnification -/

/-! ### Magnification with a derived kernel: ER with kernel axioms -/

/-! ### Calibration: what our lower bounds see on a kernelized system -/

end Magnify

end Redundancy
