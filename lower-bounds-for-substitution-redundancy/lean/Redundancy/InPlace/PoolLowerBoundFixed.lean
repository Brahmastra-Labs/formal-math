import Redundancy.InPlace.PoolLowerBound

/-!
# The pool of in-place extended resolution

A choice of present faces for every setting of the pool names turns an in-place run into resolution
runs, so a formula that is hard for resolution needs a pool of logarithmic size. Serves
the supporting statement `PoolLowerBound` on the pool of in-place extended resolution (not in
the paper).
-/

/-! ## Few distinct defined names give nothing

Let `X` be a set of names and take any `ERLive X` run: sieve steps,
erasures, and definitions `z ↔ g(a, b)` of names `z ∈ X` only.

* A *choice* gives, for every setting `τ` of the names of `X`, a present face `c τ` that covers
  the corner `v` with the names of `X` set to `τ` (`Sel`). The other variables read by a choice
  are `us X c`. The face `slice (us X c) v` is a clause of `∃ X. G`: over it, every setting of
  the names of `X` is forbidden by a present face.
* `InvX X G H`: for every choice, `H` holds a face that subsumes `slice (us X c) v`.
* `sieve_inv`: a sieve step on `G` costs one sieve step on `H` for each new choice
  (at most `|G| ^ (2 ^ |X|)` of them, `card_expandX_le`).
* `define_inv`: a definition of a name of `X` costs nothing. Two definition faces at the two
  settings of `z` would have to agree on the inputs and disagree with the gate both ways. So in
  every choice one of the two is an old face, and it does not read `z`.
* **`ERLive.resolution_of_names`**: for any `X`, at most
  `(|base| + k)^(2^|X|) · k + |base|^(2^|X|) · 2^(|X|+1)` steps.

**Reading.** With a pool of `n + O(1)` names, a lower bound argument for in-place ER has to be
about redefinitions of the formula's own names, and about many of them. Everything that
happens on `O(1)` names (loose names, leapfrog, recycling) is absorbed by `∃ X. G`, which is a
CNF of size `|G| ^ (2 ^ q)` over the other names. -/

namespace Redundancy

namespace PoolBound

open Finset HelperDepth DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER

variable {N : ℕ}

/-- The corner `v` with the names of `X` set to `τ`. -/
def ov (X : Finset (Fin N)) (v : Vertex N) (τ : {j // j ∈ X} → Bool) : Vertex N :=
  fun j => if h : j ∈ X then τ ⟨j, h⟩ else v j

theorem ov_of_notMem {X : Finset (Fin N)} {v : Vertex N} {τ : {j // j ∈ X} → Bool} {j : Fin N}
    (h : j ∉ X) : ov X v τ j = v j := by
  simp [ov, h]

theorem ov_of_mem {X : Finset (Fin N)} {v : Vertex N} {τ : {j // j ∈ X} → Bool} {j : Fin N}
    (h : j ∈ X) : ov X v τ j = τ ⟨j, h⟩ := by
  simp [ov, h]

/-- The base variables read by a choice of faces. -/
def us (X : Finset (Fin N)) (c : ({j // j ∈ X} → Bool) → Pattern N) : Finset (Fin N) :=
  (univ.biUnion fun τ => (c τ).support).filter (· ∉ X)

theorem mem_us {X : Finset (Fin N)} {c : ({j // j ∈ X} → Bool) → Pattern N} {j : Fin N} :
    j ∈ us X c ↔ (∃ τ, j ∈ (c τ).support) ∧ j ∉ X := by
  simp [us]

/-- **A choice**: for every setting of the names of `X`, a present face over the corner. -/
def Sel (X : Finset (Fin N)) (G : Finset (Pattern N))
    (c : ({j // j ∈ X} → Bool) → Pattern N) (v : Vertex N) : Prop :=
  ∀ τ, c τ ∈ G ∧ (c τ).Covers (ov X v τ)

/-- The invariant: the face of every choice is subsumed by a written face. -/
def InvX (X : Finset (Fin N)) (G H : Finset (Pattern N)) : Prop :=
  ∀ c v, Sel X G c v → ∃ U, U ⊆ us X c ∧ Pattern.slice U v ∈ H

open Classical in
/-- The faces of all choices. -/
noncomputable def expandX (X : Finset (Fin N)) (G : Finset (Pattern N)) : Finset (Pattern N) :=
  ((Fintype.piFinset fun _ : {j // j ∈ X} → Bool => G).filter fun c => ∃ v, Sel X G c v).image
    fun c => Pattern.slice (us X c) (if h : ∃ v, Sel X G c v then h.choose else fun _ => false)

theorem mem_expandX {X : Finset (Fin N)} {G : Finset (Pattern N)}
    {c : ({j // j ∈ X} → Bool) → Pattern N} {v : Vertex N} (h : Sel X G c v) :
    Pattern.slice (us X c) v ∈ expandX X G := by
  classical
  have hex : ∃ v, Sel X G c v := ⟨v, h⟩
  refine mem_image.mpr ⟨c, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun τ => (h τ).1, hex⟩, ?_⟩
  rw [dif_pos hex]
  refine slice_congr fun j hj => ?_
  obtain ⟨⟨τ, hτ⟩, hjX⟩ := mem_us.mp hj
  have h1 := agree_of_covers (h τ).2 (hex.choose_spec τ).2 hτ
  rwa [ov_of_notMem hjX, ov_of_notMem hjX] at h1

theorem exists_of_mem_expandX {X : Finset (Fin N)} {G : Finset (Pattern N)} {R : Pattern N}
    (h : R ∈ expandX X G) : ∃ c v, Sel X G c v ∧ R = Pattern.slice (us X c) v := by
  classical
  obtain ⟨c, hc, rfl⟩ := mem_image.mp h
  have hex := (mem_filter.mp hc).2
  exact ⟨c, hex.choose, hex.choose_spec, by rw [dif_pos hex]⟩

theorem card_expandX_le (X : Finset (Fin N)) (G : Finset (Pattern N)) :
    (expandX X G).card ≤ G.card ^ 2 ^ X.card := by
  classical
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

/-- **A sieve step** is one sieve step for the face of each choice. -/
theorem sieve_inv {X : Finset (Fin N)} {G H : Finset (Pattern N)} {A : Pattern N}
    (hInv : InvX X G H) (hstep : FamilySieveStep G A)
    {c : ({j // j ∈ X} → Bool) → Pattern N} {v : Vertex N} (hsel : Sel X (insert A G) c v) :
    FamilySieveStep H (Pattern.slice (us X c) v) := by
  classical
  have tool : ∀ (r : ({j // j ∈ X} → Bool) → Pattern N) (v' : Vertex N) (S : Finset (Fin N)),
      (∀ τ, c τ = A → r τ ∈ G ∧ (r τ).Covers (ov X v' τ) ∧
        ∀ l ∈ (r τ).support, l ∉ X → l ∈ S) →
      (∀ τ, c τ ≠ A → (c τ).Covers (ov X v' τ)) → us X c ⊆ S →
      ∃ U, U ⊆ S ∧ Pattern.slice U v' ∈ H := by
    intro r v' S hr hc hS
    obtain ⟨U, hU, hUH⟩ := hInv (fun τ => if c τ = A then r τ else c τ) v' (fun τ => by
      by_cases h : c τ = A
      · simp only [if_pos h]
        exact ⟨(hr τ h).1, (hr τ h).2.1⟩
      · simp only [if_neg h]
        exact ⟨(mem_insert.mp (hsel τ).1).resolve_left h, hc τ h⟩)
    refine ⟨U, hU.trans fun l hl => ?_, hUH⟩
    obtain ⟨⟨τ, hτ⟩, hlX⟩ := mem_us.mp hl
    by_cases h : c τ = A
    · simp only [if_pos h] at hτ
      exact (hr τ h).2.2 l hτ hlX
    · simp only [if_neg h] at hτ
      exact hS (mem_us.mpr ⟨⟨τ, hτ⟩, hlX⟩)
  rcases hstep with ⟨P, hP, hle⟩ | ⟨i, P0, hP0, P1, hP1, h0, h1⟩
  · obtain ⟨U, hU, hUH⟩ := tool (fun _ => P) v (us X c) (fun τ h => by
      have hA : A.Covers (ov X v τ) := by rw [← h]; exact (hsel τ).2
      exact ⟨hP, Pattern.covers_of_le hle _ hA, fun l hl hlX =>
        mem_us.mpr ⟨⟨τ, by rw [h]; exact support_mono hle hl⟩, hlX⟩⟩)
      (fun τ _ => (hsel τ).2) subset_rfl
    exact sub_step hUH hU
  · have hc : ∀ b : Bool, ∃ P ∈ G, ∀ u, A.Covers u → u i = b → P.Covers u := by
      intro b
      cases b
      · exact ⟨P0, hP0, fun u hu hi => h0 u ⟨hu, hi⟩⟩
      · exact ⟨P1, hP1, fun u hu hi => h1 u ⟨hu, hi⟩⟩
    choose Pb hPbG hPb using hc
    by_cases hiX : i ∈ X
    · obtain ⟨U, hU, hUH⟩ := tool (fun τ => Pb (τ ⟨i, hiX⟩)) v (us X c) (fun τ h => by
        have hA : A.Covers (ov X v τ) := by rw [← h]; exact (hsel τ).2
        refine ⟨hPbG _, hPb _ _ hA (ov_of_mem hiX), fun l hl hlX => ?_⟩
        rcases mem_insert.mp (supp_half hA (ov_of_mem hiX) (hPb _) hl) with rfl | hl'
        · exact absurd hiX hlX
        · exact mem_us.mpr ⟨⟨τ, by rw [h]; exact hl'⟩, hlX⟩)
        (fun τ _ => (hsel τ).2) subset_rfl
      exact sub_step hUH hU
    · by_cases hiU : i ∈ us X c
      · obtain ⟨U, hU, hUH⟩ := tool (fun _ => Pb (v i)) v (us X c) (fun τ h => by
          have hA : A.Covers (ov X v τ) := by rw [← h]; exact (hsel τ).2
          refine ⟨hPbG _, hPb _ _ hA (ov_of_notMem hiX), fun l hl hlX => ?_⟩
          rcases mem_insert.mp (supp_half hA (ov_of_notMem hiX) (hPb _) hl) with rfl | hl'
          · exact hiU
          · exact mem_us.mpr ⟨⟨τ, by rw [h]; exact hl'⟩, hlX⟩)
          (fun τ _ => (hsel τ).2) subset_rfl
        exact sub_step hUH hU
      · have key : ∀ b : Bool, ∃ U, U ⊆ insert i (us X c) ∧
            Pattern.slice U (Function.update v i b) ∈ H := by
          intro b
          have hcov : ∀ τ, (c τ).Covers (ov X (Function.update v i b) τ) := fun τ =>
            covers_agree (hsel τ).2 fun l hl => by
              have hli : l ≠ i := by
                rintro rfl
                exact hiU (mem_us.mpr ⟨⟨τ, hl⟩, hiX⟩)
              by_cases hlX : l ∈ X
              · rw [ov_of_mem hlX, ov_of_mem hlX]
              · rw [ov_of_notMem hlX, ov_of_notMem hlX, Function.update_of_ne hli]
          refine tool (fun _ => Pb b) _ (insert i (us X c)) (fun τ h => ?_) (fun τ _ => hcov τ)
            (subset_insert _ _)
          have hA : A.Covers (ov X (Function.update v i b) τ) := by rw [← h]; exact hcov τ
          have hib : ov X (Function.update v i b) τ i = b := by
            rw [ov_of_notMem hiX, Function.update_self]
          refine ⟨hPbG b, hPb b _ hA hib, fun l hl hlX => ?_⟩
          rcases mem_insert.mp (supp_half hA hib (hPb b) hl) with rfl | hl'
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_us.mpr ⟨⟨τ, by rw [h]; exact hl'⟩, hlX⟩)
        obtain ⟨U0, hU0, h0'⟩ := key false
        obtain ⟨U1, hU1, h1'⟩ := key true
        exact merge_step h0' h1' hU0 hU1

/-- A corner under a definition face breaks the definition. -/
theorem blanket_ne {z a b : Fin N} {g : Bool → Bool → Bool} {B : Pattern N}
    (hB : B ∈ defBlankets z a b g) {u : Vertex N} (hu : B.Covers u) :
    u z ≠ g (u a) (u b) := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hB
  have hag := (Pattern.slice_covers_iff _ _ _).mp hu
  rw [hag z (by simp), hag a (by simp), hag b (by simp)]
  exact (mem_filter.mp hw).2

/-- **A definition of a spare name costs nothing.** -/
theorem define_inv {X : Finset (Fin N)} {G H : Finset (Pattern N)} {z a b : Fin N}
    {g : Bool → Bool → Bool} (hInv : InvX X G H) (hzX : z ∈ X) (ha : a ≠ z) (hb : b ≠ z)
    (hz : ∀ Q ∈ G, z ∉ Q.support) : InvX X (G ∪ defBlankets z a b g) H := by
  classical
  intro c v hsel
  set fl : ({j // j ∈ X} → Bool) → ({j // j ∈ X} → Bool) := fun τ =>
    Function.update τ ⟨z, hzX⟩ (!τ ⟨z, hzX⟩) with hfl
  have hne : ∀ τ (l : Fin N), l ≠ z → ov X v (fl τ) l = ov X v τ l := by
    intro τ l hl
    by_cases hlX : l ∈ X
    · rw [ov_of_mem hlX, ov_of_mem hlX, hfl]
      exact Function.update_of_ne (fun h => hl (congrArg Subtype.val h)) _ _
    · rw [ov_of_notMem hlX, ov_of_notMem hlX]
  have hself : ∀ τ, ov X v (fl τ) z = !(ov X v τ z) := by
    intro τ
    rw [ov_of_mem hzX, ov_of_mem hzX, hfl]
    exact Function.update_self ..
  have hone : ∀ τ, c τ ∉ G → c (fl τ) ∈ G := by
    intro τ h1
    by_contra h2
    have hB1 := (mem_union.mp (hsel τ).1).resolve_left h1
    have hB2 := (mem_union.mp (hsel (fl τ)).1).resolve_left h2
    have e1 := blanket_ne hB1 (hsel τ).2
    have e2 := blanket_ne hB2 (hsel (fl τ)).2
    rw [hself, hne τ a ha, hne τ b hb] at e2
    revert e1 e2
    cases ov X v τ z <;> cases g (ov X v τ a) (ov X v τ b) <;> simp
  obtain ⟨U, hU, hUH⟩ := hInv (fun τ => if c τ ∈ G then c τ else c (fl τ)) v (fun τ => by
    by_cases h : c τ ∈ G
    · simp only [if_pos h]
      exact ⟨h, (hsel τ).2⟩
    · simp only [if_neg h]
      refine ⟨hone τ h, covers_agree (hsel (fl τ)).2 fun l hl => ?_⟩
      exact (hne τ l (by rintro rfl; exact hz _ (hone τ h) hl)).symm)
  refine ⟨U, hU.trans fun l hl => ?_, hUH⟩
  obtain ⟨⟨τ, hτ⟩, hlX⟩ := mem_us.mp hl
  by_cases h : c τ ∈ G
  · simp only [if_pos h] at hτ
    exact mem_us.mpr ⟨⟨τ, hτ⟩, hlX⟩
  · simp only [if_neg h] at hτ
    exact mem_us.mpr ⟨⟨fl τ, hτ⟩, hlX⟩

/-- The simulation, step by step, from any written family that has the invariant. -/
theorem ERLive.sim_from {X : Finset (Fin N)} {base H₀ : Finset (Pattern N)} {j₀ : ℕ}
    (h₀ : DelER N base H₀ j₀ 0) (hInv₀ : InvX X base H₀) {G : Finset (Pattern N)} {k : ℕ}
    (h : ERLive X base G k) : ∀ m, k ≤ m →
      ∃ H j, DelER N base H j 0 ∧ InvX X G H ∧
        j ≤ (base.card + m) ^ 2 ^ X.card * k + j₀ := by
  induction h with
  | start =>
    intro m _
    exact ⟨H₀, j₀, h₀, hInv₀, by simp⟩
  | @sieve G k A hprev hstep ih =>
    intro m hm
    obtain ⟨H, j, hH, hInv, hj⟩ := ih m (by omega)
    obtain ⟨H', j', hH', -, hKH, hj'⟩ := res_all hH (expandX X (insert A G)) fun R hR => by
      obtain ⟨c, v, hsel, rfl⟩ := exists_of_mem_expandX hR
      exact sieve_inv hInv hstep hsel
    refine ⟨H', j', hH', fun c v hsel => ⟨_, subset_rfl, hKH (mem_expandX hsel)⟩, ?_⟩
    have h1 := card_expandX_le X (insert A G)
    have h2 : (insert A G).card ≤ base.card + m := by
      have := card_insert_le A G
      have := erLive_card_le hprev
      omega
    have h3 := Nat.pow_le_pow_left h2 (2 ^ X.card)
    generalize (base.card + m) ^ 2 ^ X.card = C at *
    rw [Nat.mul_succ]
    omega
  | @del G k P _ ih =>
    intro m hm
    obtain ⟨H, j, hH, hInv, hj⟩ := ih m (by omega)
    refine ⟨H, j, hH, fun c v hsel => hInv c v fun τ =>
      ⟨mem_of_mem_erase (hsel τ).1, (hsel τ).2⟩, ?_⟩
    generalize (base.card + m) ^ 2 ^ X.card = C at *
    rw [Nat.mul_succ]
    omega
  | @define G k z a b g _ hzX ha hb hz ih =>
    intro m hm
    obtain ⟨H, j, hH, hInv, hj⟩ := ih m (by omega)
    refine ⟨H, j, hH, define_inv hInv hzX ha hb hz, ?_⟩
    generalize (base.card + m) ^ 2 ^ X.card = C at *
    rw [Nat.mul_add]
    omega

/-! ### Names that the base reads: projecting the base first -/

/-- The corner that follows `T` on `Y` and `v` elsewhere. -/
def mixV (Y : Finset (Fin N)) (v : Vertex N) (T : Finset (Fin N)) : Vertex N :=
  fun l => if l ∈ Y then decide (l ∈ T) else v l

/-- **Merging out a set `Y` of variables.** If over every corner that agrees with `v` off `Y`
a written face reads only `U ∪ Y`, a face over `v` that reads only `U` is written in at most
`2 ^ (|Y| + 1)` steps. -/
theorem project {base : Finset (Pattern N)} (v : Vertex N) (U Y : Finset (Fin N)) :
    ∀ (H : Finset (Pattern N)) (j : ℕ), DelER N base H j 0 →
      (∀ w : Vertex N, (∀ l, l ∉ Y → w l = v l) →
        ∃ U', U' ⊆ U ∪ Y ∧ Pattern.slice U' w ∈ H) →
      ∃ H' j', DelER N base H' j' 0 ∧ H ⊆ H' ∧ (∃ U', U' ⊆ U ∧ Pattern.slice U' v ∈ H') ∧
        j' ≤ j + 2 ^ (Y.card + 1) := by
  induction Y using Finset.induction_on with
  | empty =>
    intro H j h hall
    obtain ⟨U', hU', hH⟩ := hall v fun _ _ => rfl
    exact ⟨H, j, h, subset_rfl, ⟨U', by simpa using hU', hH⟩, Nat.le_add_right _ _⟩
  | insert i Y hi ih =>
    intro H j h hall
    obtain ⟨H₁, j₁, h₁, hsub, hK, hj₁⟩ := res_all h
      (Y.powerset.image fun T => Pattern.slice (U ∪ Y) (mixV Y v T)) fun R hR => by
        obtain ⟨T, -, rfl⟩ := mem_image.mp hR
        have key : ∀ b : Bool, ∃ U', U' ⊆ insert i (U ∪ Y) ∧
            Pattern.slice U' (Function.update (mixV Y v T) i b) ∈ H := by
          intro b
          obtain ⟨U', hU', hH⟩ := hall (Function.update (mixV Y v T) i b) fun l hl => by
            rw [mem_insert, not_or] at hl
            rw [Function.update_of_ne hl.1]
            simp [mixV, hl.2]
          refine ⟨U', hU'.trans fun l hl => ?_, hH⟩
          simp only [mem_union, mem_insert] at hl ⊢
          tauto
        obtain ⟨U0, hU0, h0⟩ := key false
        obtain ⟨U1, hU1, h1⟩ := key true
        exact merge_step h0 h1 hU0 hU1
    obtain ⟨H₂, j₂, h₂, hsub₂, hres, hj₂⟩ := ih H₁ j₁ h₁ fun w hw => ⟨U ∪ Y, subset_rfl, by
      have hw' : Pattern.slice (U ∪ Y) w =
          Pattern.slice (U ∪ Y) (mixV Y v (Y.filter fun l => w l = true)) :=
        slice_congr fun l _ => by
          by_cases hl : l ∈ Y
          · cases hwl : w l <;> simp [mixV, hl, hwl]
          · simp only [mixV, hl, if_false]
            exact hw l hl
      rw [hw']
      exact hK (mem_image_of_mem _ (mem_powerset.mpr (filter_subset _ _)))⟩
    refine ⟨H₂, j₂, h₂, hsub.trans hsub₂, hres, ?_⟩
    have hc : (Y.powerset.image fun T => Pattern.slice (U ∪ Y) (mixV Y v T)).card ≤
        2 ^ Y.card := card_image_le.trans (by rw [card_powerset])
    rw [card_insert_of_notMem hi]
    have h1 : 2 ^ (Y.card + 1 + 1) = 2 * 2 ^ (Y.card + 1) := pow_succ' 2 _
    have h2 : 2 ^ (Y.card + 1) = 2 * 2 ^ Y.card := pow_succ' 2 _
    omega

/-- Tasks done one after the other. -/
theorem seq_all {base : Finset (Pattern N)} (C : ℕ) (K : Finset (Pattern N))
    (hK : ∀ R ∈ K, ∀ (H : Finset (Pattern N)) (j : ℕ), DelER N base H j 0 → base ⊆ H →
      ∃ H' j', DelER N base H' j' 0 ∧ H ⊆ H' ∧ (∃ T ∈ H', T.Le R) ∧ j' ≤ j + C) :
    ∃ H j, DelER N base H j 0 ∧ base ⊆ H ∧ (∀ R ∈ K, ∃ T ∈ H, T.Le R) ∧ j ≤ K.card * C := by
  induction K using Finset.induction_on with
  | empty => exact ⟨base, 0, .start, subset_rfl, by simp, by simp⟩
  | insert R K hR ih =>
    obtain ⟨H, j, h, hb, hall, hj⟩ := ih fun R' hR' => hK R' (mem_insert_of_mem hR')
    obtain ⟨H', j', h', hsub, hT, hj'⟩ := hK R (mem_insert_self _ _) H j h hb
    refine ⟨H', j', h', hb.trans hsub, fun R' hR' => ?_, ?_⟩
    · rcases mem_insert.mp hR' with rfl | hR'
      · exact hT
      · obtain ⟨T, hT', hle⟩ := hall R' hR'
        exact ⟨T, hsub hT', hle⟩
    · rw [card_insert_of_notMem hR, Nat.succ_mul]
      omega

/-- **The base is projected in `|base| ^ (2 ^ |X|) · 2 ^ (|X| + 1)` resolution steps**, for any
set `X` of names. -/
theorem invX_start (X : Finset (Fin N)) (base : Finset (Pattern N)) :
    ∃ H j, DelER N base H j 0 ∧ InvX X base H ∧
      j ≤ base.card ^ 2 ^ X.card * 2 ^ (X.card + 1) := by
  obtain ⟨H, j, h, hb, hall, hj⟩ := seq_all (base := base) (2 ^ (X.card + 1)) (expandX X base)
    fun R hR H j h hb => by
      obtain ⟨c, v, hsel, rfl⟩ := exists_of_mem_expandX hR
      obtain ⟨H', j', h', hsub, ⟨U', hU', hH'⟩, hj'⟩ := project v (us X c) X H j h fun w hw => by
        have hov : ov X v (fun l => w l.1) = w := by
          funext l
          by_cases hl : l ∈ X
          · rw [ov_of_mem hl]
          · rw [ov_of_notMem hl]
            exact (hw l hl).symm
        obtain ⟨hmem, hcov⟩ := hsel fun l => w l.1
        rw [hov] at hcov
        refine ⟨(c fun l => w l.1).support, fun l hl => ?_, ?_⟩
        · by_cases hlX : l ∈ X
          · exact mem_union_right _ hlX
          · exact mem_union_left _ (mem_us.mpr ⟨⟨_, hl⟩, hlX⟩)
        · rw [← Pattern.eq_slice_support_of_covers hcov]
          exact hb hmem
      exact ⟨H', j', h', hsub, ⟨_, hH', slice_le hU' v⟩, hj'⟩
  refine ⟨H, j, h, fun c v hsel => ?_,
    hj.trans (Nat.mul_le_mul_right _ (card_expandX_le X base))⟩
  obtain ⟨T, hT, hle⟩ := hall _ (mem_expandX hsel)
  have hcov : T.Covers v := Pattern.covers_of_le hle v (Pattern.slice_covers_self _ v)
  refine ⟨T.support, ?_, ?_⟩
  · have := support_mono hle
    rwa [Pattern.slice_support] at this
  · rw [← Pattern.eq_slice_support_of_covers hcov]
    exact hT

/-- The empty face is written once the invariant holds for a family that contains it. -/
theorem empty_of_invX {X : Finset (Fin N)} {G H : Finset (Pattern N)} (hInv : InvX X G H)
    (he : Pattern.empty N ∈ G) : Pattern.empty N ∈ H := by
  obtain ⟨U, hU, hUH⟩ := hInv (fun _ => Pattern.empty N) (fun _ => false) fun τ =>
    ⟨he, fun ib hib => by simp [Pattern.empty] at hib⟩
  have hU0 : U = ∅ := by
    refine eq_empty_of_forall_notMem fun l hl => ?_
    obtain ⟨⟨τ, hτ⟩, -⟩ := mem_us.mp (hU hl)
    simp [Pattern.support, Pattern.empty] at hτ
  have he' : Pattern.slice (∅ : Finset (Fin N)) (fun _ => false) = Pattern.empty N :=
    Pattern.eq_of_fixed_eq (by simp [Pattern.slice, Pattern.empty])
  rwa [hU0, he'] at hUH

/-- **In-place ER that defines few distinct names is resolution.** For any set `X` of names
(the base may read them), an `ERLive X` refutation with `k` steps gives a resolution refutation
of the base with at most `(|base| + k) ^ (2 ^ |X|) · k + |base| ^ (2 ^ |X|) · 2 ^ (|X| + 1)`
steps. -/
theorem ERLive.resolution_of_names {X : Finset (Fin N)} {base G : Finset (Pattern N)} {k : ℕ}
    (h : ERLive X base G k) (he : Pattern.empty N ∈ G) :
    ∃ H j, DelER N base H j 0 ∧ Pattern.empty N ∈ H ∧
      j ≤ (base.card + k) ^ 2 ^ X.card * k + base.card ^ 2 ^ X.card * 2 ^ (X.card + 1) := by
  obtain ⟨H₀, j₀, h₀, hInv₀, hj₀⟩ := invX_start X base
  obtain ⟨H, j, hH, hInv, hj⟩ := ERLive.sim_from h₀ hInv₀ h k le_rfl
  exact ⟨H, j, hH, empty_of_invX hInv he, by omega⟩

/-! ### Any resolution lower bound transfers -/

/-- **A resolution lower bound** (named): every resolution refutation of `base` (sieve steps and
erasures only) has at least `S` steps. -/
def ResLowerBound (base : Finset (Pattern N)) (S : ℕ) : Prop :=
  ∀ (H : Finset (Pattern N)) (j : ℕ), DelER N base H j 0 → Pattern.empty N ∈ H → S ≤ j

/-- A resolution lower bound is a lower bound for in-place ER that defines only the names of `X`. -/
theorem ERLive.lowerBound_of_resLowerBound {X : Finset (Fin N)} {S : ℕ} {base G : Finset
    (Pattern N)}
    (hS : ResLowerBound base S) {k : ℕ} (h : ERLive X base G k) (he : Pattern.empty N ∈ G) :
    S ≤ (base.card + k) ^ 2 ^ X.card * k + base.card ^ 2 ^ X.card * 2 ^ (X.card + 1) := by
  obtain ⟨H, j, hH, he', hj⟩ := ERLive.resolution_of_names h he
  exact (hS H j hH he').trans hj

/-! ### Two spare names -/

/-- The spare names of the `(n + p)`-cube: the last `p`. -/
def spareNames (n p : ℕ) : Finset (Fin (n + p)) := (baseNames n p)ᶜ

theorem card_spareNames (n p : ℕ) : (spareNames n p).card = p := by
  unfold spareNames baseNames
  rw [card_compl, card_image_of_injective _ (cubeEmb _).injective, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  omega

end PoolBound

end Redundancy
