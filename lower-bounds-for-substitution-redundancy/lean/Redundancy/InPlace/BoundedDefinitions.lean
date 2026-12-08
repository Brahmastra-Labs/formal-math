import Redundancy.Deletion.ExtensionLowerBound
import Redundancy.Systems.ExtendedResolution
import Redundancy.Models.Regular.RegularOtherSystems
import Redundancy.Foundations.CaseSplitER

/-!
# In-place extended resolution with labelled definitions

Renaming every definition of an in-place run to a fresh variable gives an extended resolution
refutation of no larger size; the support, depth and Boolean function of every definition are
carried along as labels (`DelERL.erRefutes`). Serves Corollary 12.
-/

namespace Redundancy

namespace DeletionLowerBound

open Finset HelperDepth DeletionLemmas

variable {n : ℕ}

section Lift

variable {N : ℕ}

/-- Move one switch of a placement to a slot outside its range. -/
def updEmb (ρ : Fin n ↪ Fin N) (z : Fin n) (s : Fin N) (hs : ∀ i, ρ i ≠ s) : Fin n ↪ Fin N where
  toFun := Function.update ρ z s
  inj' := by
    intro i j hij
    by_cases hi : i = z <;> by_cases hj : j = z
    · rw [hi, hj]
    · simp only [hi, Function.update_self, Function.update_of_ne hj] at hij
      exact absurd hij.symm (hs j)
    · simp only [hj, Function.update_self, Function.update_of_ne hi] at hij
      exact absurd hij (hs i)
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact ρ.injective hij

theorem updEmb_apply_self (ρ : Fin n ↪ Fin N) (z : Fin n) (s : Fin N) (hs : ∀ i, ρ i ≠ s) :
    updEmb ρ z s hs z = s := by
  show Function.update ρ z s z = s
  exact Function.update_self z s ρ

theorem updEmb_apply_of_ne (ρ : Fin n ↪ Fin N) {z i : Fin n} (s : Fin N) (hs : ∀ i, ρ i ≠ s)
    (hi : i ≠ z) : updEmb ρ z s hs i = ρ i := by
  show Function.update ρ z s i = ρ i
  exact Function.update_of_ne hi s ρ

end Lift

theorem erFamily_singleton {N : ℕ} (G : Finset (Pattern N)) (s : FaceERStep N) :
    erFamily G [s] = s.apply G := rfl

theorem erChecked_singleton {N : ℕ} {G : Finset (Pattern N)} {s : FaceERStep N} (h : s.Ok G) :
    ERChecked G [s] := ⟨h, trivial⟩

end DeletionLowerBound

end Redundancy

namespace Redundancy

namespace BoundedDefinitions

open Finset HelperDepth DeletionLemmas DeletionLowerBound LocalER ERDepth ERDegree DRATNonlin

variable {n : ℕ}

/-- **Deletion with recycled, labelled definitions.** As `DeletionLowerBound.DelER` without the
width cap; `lab` is the current label of every switch; a definition `z ↔ g(a, b)` sets the label of
`z` to `κ g (lab a) (lab b)` and needs `ok` of it. -/
inductive DelERL {α : Type*} (ι : Fin n → α) (κ : (Bool → Bool → Bool) → α → α → α)
    (ok : α → Prop) (base : Finset (Pattern n)) :
    Finset (Pattern n) → (Fin n → α) → ℕ → ℕ → Prop where
  | start : DelERL ι κ ok base base ι 0 0
  | sieve {G : Finset (Pattern n)} {lab : Fin n → α} {k e : ℕ} {A : Pattern n} :
      DelERL ι κ ok base G lab k e → FamilySieveStep G A →
      DelERL ι κ ok base (insert A G) lab (k + 1) e
  | del {G : Finset (Pattern n)} {lab : Fin n → α} {k e : ℕ} (P : Pattern n) :
      DelERL ι κ ok base G lab k e → DelERL ι κ ok base (G.erase P) lab (k + 1) e
  | define {G : Finset (Pattern n)} {lab : Fin n → α} {k e : ℕ} (z a b : Fin n)
      (g : Bool → Bool → Bool) :
      DelERL ι κ ok base G lab k e → a ≠ z → b ≠ z → (∀ Q ∈ G, z ∉ Q.support) →
      ok (κ g (lab a) (lab b)) →
      DelERL ι κ ok base (G ∪ defBlankets z a b g)
        (Function.update lab z (κ g (lab a) (lab b))) (k + 4) (e + 1)

/-- One step of the label tracker of an ER run. -/
def labStep {β : Type*} {N : ℕ} (κ' : (Bool → Bool → Bool) → β → β → β) (lab : Fin N → β) :
    FaceERStep N → Fin N → β
  | .sieve _ => lab
  | .extend z a b g => Function.update lab z (κ' g (lab a) (lab b))

/-- **The labels after an ER run**, started at `ι'`. -/
def labAfter {β : Type*} {N : ℕ} (ι' : Fin N → β) (κ' : (Bool → Bool → Bool) → β → β → β)
    (L : List (FaceERStep N)) : Fin N → β :=
  L.foldl (labStep κ') ι'

theorem labAfter_append_single {β : Type*} {N : ℕ} (ι' : Fin N → β)
    (κ' : (Bool → Bool → Bool) → β → β → β) (L : List (FaceERStep N)) (s : FaceERStep N) :
    labAfter ι' κ' (L ++ [s]) = labStep κ' (labAfter ι' κ' L) s := by
  simp [labAfter, List.foldl_append]

/-- **The labelled renaming.** A `DelERL` derivation with `k` steps and `e` definitions, in a
cube with `N ≥ n + e` switches, becomes a checked ER run `L` of the placed base with at most
`k` lines, together with a placement `ρ` of the current switches, such that the ER tracker
`labAfter ι' κ' L` gives every placed switch the transported label `τ (lab i)` and satisfies
`ok'` everywhere. Hypotheses: `τ` maps the starting labels to the ER starting labels, commutes
with the gates, and maps `ok` into `ok'`; every ER starting label is `ok'`. -/
theorem DelERL.toER {α β : Type*} {ι : Fin n → α} {κ : (Bool → Bool → Bool) → α → α → α}
    {ok : α → Prop} {base G : Finset (Pattern n)} {lab : Fin n → α} {k e : ℕ}
    (h : DelERL ι κ ok base G lab k e) {N : ℕ} (hn : n ≤ N) (hN : n + e ≤ N)
    (ι' : Fin N → β) (κ' : (Bool → Bool → Bool) → β → β → β) (ok' : β → Prop) (τ : α → β)
    (h1 : ∀ i, ι' (cubeEmb hn i) = τ (ι i)) (h2 : ∀ g A B, τ (κ g A B) = κ' g (τ A) (τ B))
    (h3 : ∀ A, ok A → ok' (τ A)) (h4 : ∀ j, ok' (ι' j)) :
    ∃ (L : List (FaceERStep N)) (ρ : Fin n ↪ Fin N),
      ERChecked (base.image (Pattern.lift (cubeEmb hn))) L ∧
      G.image (Pattern.lift ρ) ⊆ erFamily (base.image (Pattern.lift (cubeEmb hn))) L ∧
      (∀ i, (ρ i : ℕ) < n + e) ∧
      (∀ P ∈ erFamily (base.image (Pattern.lift (cubeEmb hn))) L, ∀ i ∈ P.support,
        (i : ℕ) < n + e) ∧
      faceERSize L ≤ k ∧ (∀ i, labAfter ι' κ' L (ρ i) = τ (lab i)) ∧
      ∀ j, ok' (labAfter ι' κ' L j) := by
  induction h with
  | start =>
    refine ⟨[], cubeEmb hn, trivial, fun P hP => hP, fun i => by simp [cubeEmb], ?_,
      by simp [faceERSize], fun i => h1 i, fun j => h4 j⟩
    intro P hP i hi
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j, -, rfl⟩ := Pattern.exists_of_mem_support_lift hi
    simp [cubeEmb]
  | @sieve G lab k e A _ hs ih =>
    obtain ⟨L, ρ, hL, hsub, hρ, hsupp, hsize, hlab, hok⟩ := ih hN
    set E := erFamily (base.image (Pattern.lift (cubeEmb hn))) L
    have hok' : (FaceERStep.sieve (A.lift ρ)).Ok E := sieve_mono hsub
        (DeletionLowerBound.FamilySieveStep.lift ρ hs)
    have hla : labAfter ι' κ' (L ++ [.sieve (A.lift ρ)]) = labAfter ι' κ' L := by
      rw [labAfter_append_single]; rfl
    refine ⟨L ++ [.sieve (A.lift ρ)], ρ, ?_, ?_, hρ, ?_, ?_, ?_, ?_⟩
    · exact erChecked_append.mpr ⟨hL, erChecked_singleton hok'⟩
    · rw [erFamily_append, erFamily_singleton, Finset.image_insert]
      exact Finset.insert_subset_insert _ hsub
    · rw [erFamily_append, erFamily_singleton]
      intro P hP i hi
      rcases Finset.mem_insert.mp hP with rfl | hP
      · obtain ⟨j, -, rfl⟩ := Pattern.exists_of_mem_support_lift hi
        exact hρ j
      · exact hsupp P hP i hi
    · simp only [erSize_append]
      simp [faceERSize, FaceERStep.lines] at hsize ⊢
      omega
    · rw [hla]; exact hlab
    · rw [hla]; exact hok
  | @del G lab k e P _ ih =>
    obtain ⟨L, ρ, hL, hsub, hρ, hsupp, hsize, hlab, hok⟩ := ih hN
    exact ⟨L, ρ, hL, (Finset.image_subset_image (Finset.erase_subset P G)).trans hsub, hρ, hsupp,
      by omega, hlab, hok⟩
  | @define G lab k e z a b g _ ha hb hz hgood ih =>
    obtain ⟨L, ρ, hL, hsub, hρ, hsupp, hsize, hlab, hok⟩ := ih (by omega)
    set E := erFamily (base.image (Pattern.lift (cubeEmb hn))) L
    set s : Fin N := ⟨n + e, by omega⟩ with hsdef
    have hs : ∀ i, ρ i ≠ s := fun i h => by
      have := hρ i
      rw [h] at this
      simp [s] at this
    set ρ' := updEmb ρ z s hs
    have hρ'z : ρ' z = s := updEmb_apply_self ρ z s hs
    have hρ'a : ρ' a = ρ a := updEmb_apply_of_ne ρ s hs ha
    have hρ'b : ρ' b = ρ b := updEmb_apply_of_ne ρ s hs hb
    have hok' : (FaceERStep.extend s (ρ a) (ρ b) g).Ok E := by
      refine ⟨hs a, hs b, fun P hP hsP => ?_⟩
      have := hsupp P hP s hsP
      simp [s] at this
    have hla : labAfter ι' κ' (L ++ [.extend s (ρ a) (ρ b) g]) =
        Function.update (labAfter ι' κ' L) s
          (κ' g (labAfter ι' κ' L (ρ a)) (labAfter ι' κ' L (ρ b))) := by
      rw [labAfter_append_single]; rfl
    have hval : κ' g (labAfter ι' κ' L (ρ a)) (labAfter ι' κ' L (ρ b)) =
        τ (κ g (lab a) (lab b)) := by
      rw [hlab a, hlab b, h2]
    refine ⟨L ++ [.extend s (ρ a) (ρ b) g], ρ', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact erChecked_append.mpr ⟨hL, erChecked_singleton hok'⟩
    · rw [erFamily_append, erFamily_singleton]
      intro P' hP'
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hP'
      show P.lift ρ' ∈ E ∪ defBlankets s (ρ a) (ρ b) g
      rcases Finset.mem_union.mp hP with hP | hP
      · have heq : P.lift ρ' = P.lift ρ := lift_congr fun i hi =>
          updEmb_apply_of_ne ρ s hs fun hiz => hz P hP (hiz ▸ hi)
        rw [heq]
        exact Finset.mem_union_left _ (hsub (Finset.mem_image_of_mem _ hP))
      · have := lift_mem_defBlankets ρ' hP
        rw [hρ'z, hρ'a, hρ'b] at this
        exact Finset.mem_union_right _ this
    · intro i
      by_cases hiz : i = z
      · rw [hiz, hρ'z]; simp [s]
      · rw [updEmb_apply_of_ne ρ s hs hiz]; have := hρ i; omega
    · rw [erFamily_append, erFamily_singleton]
      intro P hP i hi
      rcases Finset.mem_union.mp hP with hP | hP
      · have := hsupp P hP i hi; omega
      · rw [support_of_mem_defBlankets hP] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · simp [s]
        · have := hρ a; omega
        · have := hρ b; omega
    · simp only [erSize_append]
      simp [faceERSize, FaceERStep.lines] at hsize ⊢
      omega
    · intro i
      rw [hla]
      by_cases hiz : i = z
      · rw [hiz, hρ'z, Function.update_self, Function.update_self, hval]
      · rw [updEmb_apply_of_ne ρ s hs hiz, Function.update_of_ne (hs i),
          Function.update_of_ne hiz, hlab i]
    · intro j
      rw [hla]
      by_cases hj : j = s
      · rw [hj, Function.update_self, hval]
        exact h3 _ hgood
      · rw [Function.update_of_ne hj]
        exact hok j

/-- **The labelled renaming, as a refutation.** -/
theorem DelERL.erRefutes {α β : Type*} {ι : Fin n → α} {κ : (Bool → Bool → Bool) → α → α → α}
    {ok : α → Prop} {base G : Finset (Pattern n)} {lab : Fin n → α} {k e : ℕ}
    (h : DelERL ι κ ok base G lab k e) (href : Pattern.empty n ∈ G) {N : ℕ} (hn : n ≤ N)
    (hN : n + e ≤ N)
    (ι' : Fin N → β) (κ' : (Bool → Bool → Bool) → β → β → β) (ok' : β → Prop) (τ : α → β)
    (h1 : ∀ i, ι' (cubeEmb hn i) = τ (ι i)) (h2 : ∀ g A B, τ (κ g A B) = κ' g (τ A) (τ B))
    (h3 : ∀ A, ok A → ok' (τ A)) (h4 : ∀ j, ok' (ι' j)) :
    ∃ L : List (FaceERStep N), FaceERRefutes (base.image (Pattern.lift (cubeEmb hn))) L ∧
      faceERSize L ≤ k ∧ ∀ j, ok' (labAfter ι' κ' L j) := by
  obtain ⟨L, ρ, hL, hsub, -, -, hsize, -, hok⟩ := h.toER hn hN ι' κ' ok' τ h1 h2 h3 h4
  refine ⟨L, ⟨hL, ?_⟩, hsize, hok⟩
  have := hsub (Finset.mem_image_of_mem (Pattern.lift ρ) href)
  rwa [lift_empty] at this

/-- The cone gate. -/
def coneG {N : ℕ} : (Bool → Bool → Bool) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) :=
  fun _ A B => A ∪ B

/-- The depth gate. -/
def depthG : (Bool → Bool → Bool) → ℕ → ℕ → ℕ := fun _ a b => max a b + 1

/-- The function gate. -/
def funG {V : Type*} : (Bool → Bool → Bool) → (V → Bool) → (V → Bool) → V → Bool :=
  fun g f₁ f₂ v => g (f₁ v) (f₂ v)

theorem erConeFrom_eq {N : ℕ} : ∀ (L : List (FaceERStep N)) (c : Fin N → Finset (Fin N)),
    erConeFrom L c = labAfter c coneG L
  | [], _ => rfl
  | .sieve _ :: L, c => BoundedDefinitions.erConeFrom_eq L c
  | .extend _ _ _ _ :: L, _ => BoundedDefinitions.erConeFrom_eq L _

theorem erCone_eq {N : ℕ} (L : List (FaceERStep N)) :
    erCone L = labAfter (fun x => {x}) coneG L :=
  BoundedDefinitions.erConeFrom_eq L _

theorem erDepthFn_eq {N : ℕ} (L : List (FaceERStep N)) :
    erDepthFn L = labAfter (fun _ => 0) depthG L := by
  have e : (FaceERStep.depthAfter : (Fin N → ℕ) → FaceERStep N → Fin N → ℕ) = labStep depthG := by
    funext δ s
    cases s <;> rfl
  unfold erDepthFn labAfter
  rw [e]

theorem mapAfter_eq {m N : ℕ} : ∀ (L : List (FaceERStep N)) (Φ : Vertex m → Vertex N),
    (fun j v => mapAfter Φ L v j) = labAfter (fun j v => Φ v j) funG L
  | [], _ => rfl
  | .sieve _ :: L, Φ => BoundedDefinitions.mapAfter_eq L Φ
  | .extend z a b g :: L, Φ => by
    have := BoundedDefinitions.mapAfter_eq L (stepMap Φ (.extend z a b g))
    simp only [mapAfter_cons] at this ⊢
    rw [this]
    show labAfter _ funG L = labAfter (labStep funG (fun j v => Φ v j) (.extend z a b g)) funG L
    congr 1
    funext j v
    by_cases hj : j = z
    · subst hj
      simp [labStep, stepMap, funG]
    · simp [labStep, stepMap, Function.update_of_ne hj]

/-- Read the small cube inside a larger one: the first `n₀` switches, the others `false`. -/
def extV {n₀ : ℕ} (n' : ℕ) (v : Vertex n₀) : Vertex n' :=
  fun x => if h : (x : ℕ) < n₀ then v ⟨x, h⟩ else false

/-- **Substituting `false` for the switches beyond `n₀` does not raise the degree.** -/
theorem degLE_comp_ext {n₀ n' d : ℕ} (hn : n₀ ≤ n') {f : Vertex n' → ZMod 2}
    (h : DegLE (ZMod 2) d f) :
    DegLE (ZMod 2) d (fun v : Vertex n₀ => f (extV n' v)) := by
  classical
  let Tm : (Vertex n' → ZMod 2) →ₗ[ZMod 2] (Vertex n₀ → ZMod 2) :=
    { toFun := fun f v => f (extV n' v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have key : ∀ s : Finset (Fin n' × Bool), s.card ≤ d →
      DegLE (ZMod 2) d (Tm (lits (ZMod 2) s)) := by
    intro s hs
    let up : Fin n₀ × Bool → Fin n' × Bool := fun ib => (Fin.castLE hn ib.1, ib.2)
    let s' : Finset (Fin n₀ × Bool) := univ.filter fun ib => up ib ∈ s
    by_cases hA : ∃ ib ∈ s, n₀ ≤ (ib.1 : ℕ) ∧ ib.2 = true
    · have e0 : Tm (lits (ZMod 2) s) = 0 := by
        funext v
        obtain ⟨ib, hib, hge, htrue⟩ := hA
        show lits (ZMod 2) s (extV n' v) = 0
        refine lits_of_neg fun hall => ?_
        have := hall ib hib
        simp [extV, Nat.not_lt.mpr hge, htrue] at this
      rw [e0]
      exact DegLE.zero d
    · push Not at hA
      have hiff : ∀ v : Vertex n₀,
          (∀ ib ∈ s, extV n' v ib.1 = ib.2) ↔ ∀ ib ∈ s', v ib.1 = ib.2 := by
        intro v
        constructor
        · intro hall ib hib
          have hm : up ib ∈ s := (Finset.mem_filter.mp hib).2
          have := hall _ hm
          simpa [up, extV] using this
        · intro hall ib hib
          by_cases hlt : (ib.1 : ℕ) < n₀
          · have hup : up (⟨ib.1, hlt⟩, ib.2) = ib := by
              simp [up]
            have hm : ((⟨ib.1, hlt⟩ : Fin n₀), ib.2) ∈ s' :=
              Finset.mem_filter.mpr ⟨mem_univ _, by rw [hup]; exact hib⟩
            have := hall _ hm
            simp only [extV, dif_pos hlt]
            exact this
          · have hb := hA ib hib (Nat.le_of_not_lt hlt)
            simp only [extV, dif_neg hlt]
            cases h2 : ib.2
            · rfl
            · exact absurd h2 hb
      have e : Tm (lits (ZMod 2) s) = lits (ZMod 2) s' := by
        funext v
        show lits (ZMod 2) s (extV n' v) = lits (ZMod 2) s' v
        by_cases hv : ∀ ib ∈ s', v ib.1 = ib.2
        · rw [lits_of_pos hv, lits_of_pos ((hiff v).mpr hv)]
        · rw [lits_of_neg hv, lits_of_neg fun h => hv ((hiff v).mp h)]
      rw [e]
      refine degLE_lits ((Finset.card_le_card_of_injOn up (fun ib hib => ?_) ?_).trans hs)
      · exact (Finset.mem_filter.mp hib).2
      · intro x _ y _ hxy
        simp only [up, Prod.mk.injEq] at hxy
        exact Prod.ext (Fin.castLE_injective hn hxy.1) hxy.2
  show Tm f ∈ _
  unfold DegLE at h
  refine Submodule.span_induction (p := fun f _ => Tm f ∈ Submodule.span (ZMod 2)
    {g : Vertex n₀ → ZMod 2 | ∃ s : Finset (Fin n₀ × Bool), s.card ≤ d ∧ g = lits (ZMod 2) s})
    ?_ ?_ ?_ ?_ h
  · rintro g ⟨s, hs, rfl⟩
    exact key s hs
  · simp
  · intro x y _ _ hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]; exact Submodule.smul_mem _ c hx

end BoundedDefinitions

end Redundancy
