import Redundancy.OtherSystems.BCXorDegree
import Redundancy.OtherSystems.DegreeSizeForms

/-!
# Criticality constraints for RAT over Res(⊕)

The signed repair of a criticality constraint, the two-sorted peeling system, and the conditional
degree and size lower bounds. Serves
the supporting lower bounds for other systems (not in the paper).
-/

/-! ## The peeling system of `F'` -/

namespace Redundancy

namespace BCXor

open MvPolynomial Finset Functional PolyCalc DRATNonlin ARLowerBound Cnf XorRigidity

variable {n : ℕ} {K : Type*} [Field K]

/-! ### The signed repair -/

/-- A bit as a scalar. -/
def bK (K : Type*) [Field K] (p : Bool) : K := if p then 1 else 0

theorem mono_update (T : Finset (Fin n)) (v : Vertex n) (a : Fin n) (p : Bool) :
    mono K T (Function.update v a p) = (if a ∈ T then bK K p else 1) * mono K (T.erase a) v := by
  by_cases ha : a ∈ T
  · rw [if_pos ha]
    cases p
    · unfold mono bK
      rw [if_neg (by
        intro hall
        have := hall a ha
        rw [Function.update_self] at this
        exact Bool.false_ne_true this)]
      simp
    · unfold mono bK
      rw [if_pos rfl, one_mul]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h i hi
        have := h i (Finset.mem_of_mem_erase hi)
        rwa [Function.update_of_ne (Finset.ne_of_mem_erase hi)] at this
      · intro h i hi
        by_cases hix : i = a
        · subst hix; rw [Function.update_self]
        · rw [Function.update_of_ne hix]
          exact h i (Finset.mem_erase.mpr ⟨hix, hi⟩)
  · rw [if_neg ha, one_mul, Finset.erase_eq_of_notMem ha]
    unfold mono
    refine if_congr (forall₂_congr fun i hi => ?_) rfl rfl
    rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi))]

/-- **A repair of the pair `(a, b)`**, read off the centre `x`: the critical values `(α, β)`
at `x = s`, the option `o` otherwise. -/
def rep (x : Fin n) (s : Bool) (a b : Fin n) (α β : Bool) (o : Bool × Bool) (v : Vertex n) :
    Vertex n :=
  if v x = s then Function.update (Function.update v a α) b β
  else Function.update (Function.update v a o.1) b o.2

theorem rep_of_ne {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} {o : Bool × Bool}
    {v : Vertex n} {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) : rep x s a b α β o v i = v i := by
  unfold rep
  split_ifs <;> rw [Function.update_of_ne hib, Function.update_of_ne hia]

theorem rep_a {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} {o : Bool × Bool}
    {v : Vertex n} (hab : a ≠ b) : rep x s a b α β o v a = if v x = s then α else o.1 := by
  unfold rep
  split_ifs <;> rw [Function.update_of_ne hab, Function.update_self]

theorem rep_b {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} {o : Bool × Bool}
    {v : Vertex n} : rep x s a b α β o v b = if v x = s then β else o.2 := by
  unfold rep
  split_ifs <;> rw [Function.update_self]

theorem mono_rep {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} (hab : a ≠ b)
    (T : Finset (Fin n)) (o : Bool × Bool) (v : Vertex n) :
    mono K T (rep x s a b α β o v) =
      (if v x = s then (if b ∈ T then bK K β else 1) * (if a ∈ T then bK K α else 1)
        else (if b ∈ T then bK K o.2 else 1) * (if a ∈ T then bK K o.1 else 1)) *
        mono K ((T.erase b).erase a) v := by
  have hmem : a ∈ T.erase b ↔ a ∈ T := by simp [Finset.mem_erase, hab]
  unfold rep
  by_cases h1 : v x = s
  · simp only [if_pos h1]
    rw [mono_update, mono_update]
    simp only [hmem]
    ring
  · simp only [if_neg h1]
    rw [mono_update, mono_update]
    simp only [hmem]
    ring

/-- **The signed repair**: the three repairs `(¬α, β)`, `(α, ¬β)`, `(¬α, ¬β)` with signs
`+, +, −`. -/
noncomputable def pairOp (K : Type*) [Field K] (x : Fin n) (s : Bool) (a b : Fin n)
    (α β : Bool) : (Vertex n → K) →ₗ[K] (Vertex n → K) :=
  pre K (rep x s a b α β (!α, β)) + pre K (rep x s a b α β (α, !β)) -
    pre K (rep x s a b α β (!α, !β))

theorem pairOp_apply (x : Fin n) (s : Bool) (a b : Fin n) (α β : Bool) (f : Vertex n → K)
    (v : Vertex n) :
    pairOp K x s a b α β f v = f (rep x s a b α β (!α, β) v) + f (rep x s a b α β (α, !β) v) -
      f (rep x s a b α β (!α, !β) v) := rfl

theorem pairOp_apply_eq_zero {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool}
    {g : Vertex n → K} {w : Vertex n}
    (h : ∀ o : Bool × Bool, (o.1 ≠ α ∨ o.2 ≠ β) → g (rep x s a b α β o w) = 0) :
    pairOp K x s a b α β g w = 0 := by
  rw [pairOp_apply, h _ (Or.inl (by cases α <;> simp)), h _ (Or.inr (by cases β <;> simp)),
    h _ (Or.inl (by cases α <;> simp))]
  simp

/-- The coefficient of the signed repair on `x_T`, as a function of the centre. -/
def gco (K : Type*) [Field K] (s : Bool) (a b : Fin n) (α β : Bool) (T : Finset (Fin n))
    (c : Bool) : K :=
  if c = s then (if b ∈ T then bK K β else 1) * (if a ∈ T then bK K α else 1)
  else (if b ∈ T then bK K β else 1) * (if a ∈ T then bK K (!α) else 1) +
    (if b ∈ T then bK K (!β) else 1) * (if a ∈ T then bK K α else 1) -
    (if b ∈ T then bK K (!β) else 1) * (if a ∈ T then bK K (!α) else 1)

theorem pairOp_mono {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} (hab : a ≠ b)
    (T : Finset (Fin n)) :
    pairOp K x s a b α β (mono K T) =
      fun v => gco K s a b α β T (v x) * mono K ((T.erase b).erase a) v := by
  funext v
  rw [pairOp_apply, mono_rep hab, mono_rep hab, mono_rep hab]
  unfold gco
  by_cases h1 : v x = s
  · simp only [if_pos h1]
    ring
  · simp only [if_neg h1]
    ring

theorem fn_mul_mono (x : Fin n) (g : Bool → K) (T₀ : Finset (Fin n)) :
    (fun v : Vertex n => g (v x) * mono K T₀ v) =
      g false • mono K T₀ + (g true - g false) • mono K (insert x T₀) := by
  funext v
  have e := congrFun (mono_insert (K := K) x T₀) v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← e]
  cases hv : v x
  · simp [cubePoint, hv]
  · simp only [cubePoint, hv, if_true, one_mul]
    ring

/-- **The signed repair fixes the monomials off the pair.** -/
theorem pairOp_mono_fix {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} (hab : a ≠ b)
    {T : Finset (Fin n)} (ha : a ∉ T) (hb : b ∉ T) :
    pairOp K x s a b α β (mono K T) = mono K T := by
  rw [pairOp_mono hab]
  funext v
  unfold gco
  rw [Finset.erase_eq_of_notMem hb, Finset.erase_eq_of_notMem ha]
  simp [ha, hb]

/-- **The signed repair lowers the degree of every monomial through the pair.** With one
variable of the pair in `T` the two first moments agree, so the centre does not enter. -/
theorem pairOp_mono_low {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} (hab : a ≠ b)
    (T : Finset (Fin n)) (hT : a ∈ T ∨ b ∈ T) :
    pairOp K x s a b α β (mono K T) ∈ monoSpan K (fun T' => T'.card < T.card) := by
  rw [pairOp_mono hab, fn_mul_mono]
  have hc0 : ((T.erase b).erase a).card < T.card := by
    rcases hT with h | h
    · calc ((T.erase b).erase a).card < (T.erase b).card :=
            card_erase_lt_of_mem (mem_erase.mpr ⟨hab, h⟩)
        _ ≤ T.card := card_le_card (erase_subset _ _)
    · calc ((T.erase b).erase a).card ≤ (T.erase b).card := card_le_card (erase_subset _ _)
        _ < T.card := card_erase_lt_of_mem h
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (mono_mem_monoSpan hc0)) ?_
  by_cases hboth : a ∈ T ∧ b ∈ T
  · refine Submodule.smul_mem _ _ (mono_mem_monoSpan ?_)
    have h1 : (T.erase b).card + 1 = T.card := card_erase_add_one hboth.2
    have h2 : ((T.erase b).erase a).card + 1 = (T.erase b).card :=
      card_erase_add_one (mem_erase.mpr ⟨hab, hboth.1⟩)
    have h3 := card_insert_le x ((T.erase b).erase a)
    change (insert x ((T.erase b).erase a)).card < T.card
    omega
  · have hz : gco K s a b α β T true - gco K s a b α β T false = 0 := by
      unfold gco bK
      by_cases ha : a ∈ T
      · have hb : b ∉ T := fun hb => hboth ⟨ha, hb⟩
        cases α <;> cases s <;> simp [ha, hb]
      · have hb : b ∈ T := hT.resolve_left ha
        cases β <;> cases s <;> simp [ha, hb]
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

theorem pairOp_lowers {x : Fin n} {s : Bool} {a b : Fin n} {α β : Bool} (hab : a ≠ b) :
    Lowers (pairOp K x s a b α β) := by
  intro T
  by_cases hT : a ∈ T ∨ b ∈ T
  · exact monoSpan_mono (fun T' h => Or.inr h) (pairOp_mono_low hab T hT)
  · push Not at hT
    rw [pairOp_mono_fix hab hT.1 hT.2]
    exact mono_mem_monoSpan (Or.inl rfl)

/-! ### The two-sorted system -/

/-- **The constraints of `F'`**: the clauses of `F` (`inl Q`: `Q` does not cover) and the
criticality of each variable (`inr x`: flipping `x` falsifies a clause through `x`). -/
noncomputable def critSys (F : Finset (Pattern n)) : CSys n (Pattern n ⊕ Fin n) where
  holds c v := Sum.elim (fun Q => ¬ Q.Covers v) (fun x => FlipHit F x v) c
  cv := Sum.elim Pattern.support (nbhd F)
  loc := by
    rintro (Q | x) v w h hv
    · intro hc
      refine hv fun ib hib => ?_
      rw [← h ib.1 (mem_support_of_fixed hib)]
      exact hc ib hib
    · exact flipHit_congr (fun i hi => (h i hi).symm) hv

/-- **Peeling.** A clause peels at a variable outside the window that no other constraint
reads. `crit_x` peels when, for both values `s`, some clause with `x`-literal true at `s` has
its other variables outside the window and read by no other constraint except that clause. -/
def critPeel (F : Finset (Pattern n)) (Γ : Finset (Pattern n ⊕ Fin n)) :
    Pattern n ⊕ Fin n → Finset (Fin n) → Prop
  | .inl Q, S => ∃ u ∈ Q.support, u ∉ S ∧ ∀ c ∈ Γ, c ≠ .inl Q → u ∉ (critSys F).cv c
  | .inr x, S => ∀ s : Bool, ∃ Q ∈ F, (x, !s) ∈ Q.fixed ∧ ∀ u ∈ Q.support, u ≠ x →
      u ∉ S ∧ ∀ c ∈ Γ, c ≠ .inr x → c ≠ .inl Q → u ∉ (critSys F).cv c

theorem critPeel_anti {F : Finset (Pattern n)} {Γ Γ' : Finset (Pattern n ⊕ Fin n)}
    {a : Pattern n ⊕ Fin n} {S S' : Finset (Fin n)} (hp : critPeel F Γ a S) (hΓ : Γ' ⊆ Γ)
    (hS : S' ⊆ S) : critPeel F Γ' a S' := by
  cases a with
  | inl Q =>
    obtain ⟨u, hu, huS, hall⟩ := hp
    exact ⟨u, hu, fun h => huS (hS h), fun c hc hne => hall c (hΓ hc) hne⟩
  | inr x =>
    intro s
    obtain ⟨Q, hQ, hxQ, hall⟩ := hp s
    exact ⟨Q, hQ, hxQ, fun u hu hux => ⟨fun h => (hall u hu hux).1 (hS h),
      fun c hc h1 h2 => (hall u hu hux).2 c (hΓ hc) h1 h2⟩⟩

/-- **Stuck sets absorb.** A constraint that peels in `Γ ∪ Δ`, with `Δ` stuck, peels in `Γ`
with the variables of `Δ` added to the window: the critical clause it uses is not in `Δ`,
where it would peel. -/
theorem critPeel_abs {F : Finset (Pattern n)} {Γ Δ : Finset (Pattern n ⊕ Fin n)}
    {a : Pattern n ⊕ Fin n} {S : Finset (Fin n)} (hp : critPeel F (Γ ∪ Δ) a S) (haΔ : a ∉ Δ)
    (hst : Stuck (critPeel F) Δ S) : critPeel F Γ a (S ∪ (critSys F).vars Δ) := by
  cases a with
  | inl Q =>
    obtain ⟨u, hu, huS, hall⟩ := hp
    refine ⟨u, hu, fun h => ?_, fun c hc hne => hall c (mem_union_left _ hc) hne⟩
    rcases mem_union.mp h with h | h
    · exact huS h
    · obtain ⟨c, hc, huc⟩ := mem_biUnion.mp h
      exact hall c (mem_union_right _ hc) (fun e => haΔ (e ▸ hc)) huc
  | inr x =>
    intro s
    obtain ⟨Q, hQ, hxQ, hall⟩ := hp s
    refine ⟨Q, hQ, hxQ, fun u hu hux => ?_⟩
    obtain ⟨huS, hc⟩ := hall u hu hux
    have hQΔ : (Sum.inl Q : Pattern n ⊕ Fin n) ∉ Δ := fun hmem =>
      hst _ hmem ⟨u, hu, huS, fun c hc' hne =>
        hc c (mem_union_right _ hc') (fun e => haΔ (e ▸ hc')) hne⟩
    refine ⟨fun h => ?_, fun c hc' h1 h2 => hc c (mem_union_left _ hc') h1 h2⟩
    rcases mem_union.mp h with h | h
    · exact huS h
    · obtain ⟨c, hc', huc⟩ := mem_biUnion.mp h
      exact hc c (mem_union_right _ hc') (fun e => haΔ (e ▸ hc')) (fun e => hQΔ (e ▸ hc')) huc

theorem critPeel_self {F : Finset (Pattern n)} (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {Γ : Finset (Pattern n ⊕ Fin n)} {a : Pattern n ⊕ Fin n} {S : Finset (Fin n)}
    (hS : (critSys F).cv a ⊆ S) : ¬ critPeel F Γ a S := by
  cases a with
  | inl Q =>
    rintro ⟨u, hu, huS, -⟩
    exact huS (hS hu)
  | inr x =>
    intro hp
    obtain ⟨Q, hQ, hxQ, hall⟩ := hp true
    have hx : x ∈ Q.support := mem_support_of_fixed hxQ
    obtain ⟨u, hu, hux⟩ := Finset.exists_mem_ne (by rw [h3 Q hQ]; norm_num) x
    exact (hall u hu hux).1 (hS (support_subset_nbhd hQ hx hu))

/-- A 3-clause through `x`: its two other variables and their forbidden values. -/
theorem exists_others {Q : Pattern n} (h3 : Q.support.card = 3) {x : Fin n}
    (hx : x ∈ Q.support) :
    ∃ (a b : Fin n) (α β : Bool), a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ Q.support = {x, a, b} ∧
      (a, α) ∈ Q.fixed ∧ (b, β) ∈ Q.fixed := by
  have h2 : (Q.support.erase x).card = 2 := by rw [card_erase_of_mem hx, h3]
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h2
  have ha : a ∈ Q.support.erase x := by rw [he]; simp
  have hb : b ∈ Q.support.erase x := by rw [he]; simp
  obtain ⟨α, hα⟩ := (Q.mem_support_iff a).mp (mem_of_mem_erase ha)
  obtain ⟨β, hβ⟩ := (Q.mem_support_iff b).mp (mem_of_mem_erase hb)
  refine ⟨a, b, α, β, hab, ne_of_mem_erase ha, ne_of_mem_erase hb, ?_, hα, hβ⟩
  rw [← insert_erase hx, he]

theorem covers_of_three {Q : Pattern n} {x a b : Fin n} {c α β : Bool}
    (hs : Q.support = {x, a, b}) (hx : (x, c) ∈ Q.fixed) (ha : (a, α) ∈ Q.fixed)
    (hb : (b, β) ∈ Q.fixed) {v : Vertex n} (h1 : v x = c) (h2 : v a = α) (h3 : v b = β) :
    Q.Covers v := by
  have key : ∀ {j : Fin n} {e e' : Bool}, (j, e) ∈ Q.fixed → (j, e') ∈ Q.fixed → e = e' := by
    intro j e e' h h'
    by_contra hne
    have : e' = !e := by cases e <;> cases e' <;> simp_all
    subst this
    exact not_both_fixed h h'
  rintro ⟨i, e⟩ hib
  have hi : i ∈ Q.support := mem_support_of_fixed hib
  rw [hs] at hi
  simp only [mem_insert, mem_singleton] at hi
  show v i = e
  rcases hi with rfl | rfl | rfl
  · rw [h1]; exact key hx hib
  · rw [h2]; exact key ha hib
  · rw [h3]; exact key hb hib

theorem critPeel_red (K : Type*) [Field K] {F : Finset (Pattern n)}
    (h3 : ∀ Q ∈ F, Q.support.card = 3) (hm : TwoMeet F) {Γ : Finset (Pattern n ⊕ Fin n)}
    {a : Pattern n ⊕ Fin n} {S : Finset (Fin n)} (hp : critPeel F Γ a S)
    (hr : dRed ((critSys F).ideal K Γ) S) : dRed ((critSys F).ideal K (Γ.erase a)) S := by
  cases a with
  | inl Q =>
    obtain ⟨u, hu, huS, hall⟩ := hp
    obtain ⟨b, hb⟩ := (Q.mem_support_iff u).mp hu
    have hI : ∀ f ∈ (critSys F).ideal K Γ, pre K (fun v : Vertex n => Function.update v u (!b)) f ∈
        (critSys F).ideal K (Γ.erase (Sum.inl Q)) := by
      intro f hf v hv
      rw [pre_apply]
      refine hf _ fun c hc => ?_
      by_cases hcQ : c = Sum.inl Q
      · subst hcQ
        intro hcov
        have := hcov (u, b) hb
        rw [Function.update_self] at this
        cases b <;> simp at this
      · refine (critSys F).loc c v _ (fun i hi => ?_) (hv c (mem_erase.mpr ⟨hcQ, hc⟩))
        rw [Function.update_of_ne (fun h : i = u => hall c hc hcQ (h ▸ hi))]
    have hS : pre K (fun v : Vertex n => Function.update v u (!b)) (mono K S) = mono K S := by
      funext v
      rw [pre_apply]
      unfold mono
      refine if_congr (forall₂_congr fun i hi => ?_) rfl rfl
      rw [Function.update_of_ne (fun h : i = u => huS (h ▸ hi))]
    have hlow : ∀ z ∈ dbelow K S,
        pre K (fun v : Vertex n => Function.update v u (!b)) z ∈ dbelow K S := by
      intro z hz
      refine map_mem_monoSpan _ (fun T hT => ?_) hz
      obtain ⟨c, hc⟩ := pre_update_mono (K := K) u (!b) T
      rw [hc]
      exact Submodule.smul_mem _ _ (mono_mem_monoSpan
        (lt_of_le_of_lt (dkey_le_of_subset (erase_subset u T)) hT))
    exact dRed.of_op _ hI hS hlow hr
  | inr x =>
    obtain ⟨Q₁, hQ₁, hx₁, hall₁⟩ := hp true
    obtain ⟨Q₀, hQ₀, hx₀, hall₀⟩ := hp false
    simp only [Bool.not_true, Bool.not_false] at hx₁ hx₀
    have hxs₁ : x ∈ Q₁.support := mem_support_of_fixed hx₁
    have hxs₀ : x ∈ Q₀.support := mem_support_of_fixed hx₀
    obtain ⟨a₁, b₁, α₁, β₁, hab₁, hax₁, hbx₁, hs₁, hα₁, hβ₁⟩ := exists_others (h3 Q₁ hQ₁) hxs₁
    obtain ⟨a₀, b₀, α₀, β₀, hab₀, hax₀, hbx₀, hs₀, hα₀, hβ₀⟩ := exists_others (h3 Q₀ hQ₀) hxs₀
    have hne : Q₁ ≠ Q₀ := fun e => Q₀.consistent x ⟨hx₀, e ▸ hx₁⟩
    have ma₁ : a₁ ∈ Q₁.support := by rw [hs₁]; simp
    have mb₁ : b₁ ∈ Q₁.support := by rw [hs₁]; simp
    have ma₀ : a₀ ∈ Q₀.support := by rw [hs₀]; simp
    have mb₀ : b₀ ∈ Q₀.support := by rw [hs₀]; simp
    have hdis : ∀ u, u ∈ Q₁.support → u ∈ Q₀.support → u = x := fun u h1 h0 =>
      hm Q₁ hQ₁ Q₀ hQ₀ hne u x h1 h0 hxs₁ hxs₀
    have d1 : a₁ ≠ a₀ := fun e => hax₁ (hdis a₁ ma₁ (by rw [e]; exact ma₀))
    have d2 : a₁ ≠ b₀ := fun e => hax₁ (hdis a₁ ma₁ (by rw [e]; exact mb₀))
    have d3 : b₁ ≠ a₀ := fun e => hbx₁ (hdis b₁ mb₁ (by rw [e]; exact ma₀))
    have d4 : b₁ ≠ b₀ := fun e => hbx₁ (hdis b₁ mb₁ (by rw [e]; exact mb₀))
    have hI : ∀ f ∈ (critSys F).ideal K Γ,
        ((pairOp K x true a₁ b₁ α₁ β₁).comp (pairOp K x false a₀ b₀ α₀ β₀)) f ∈
          (critSys F).ideal K (Γ.erase (Sum.inr x)) := by
      intro f hf w hw
      rw [LinearMap.comp_apply]
      refine pairOp_apply_eq_zero fun o₁ ho₁ => pairOp_apply_eq_zero fun o₀ ho₀ =>
        hf _ fun c hc => ?_
      set w₁ := rep x true a₁ b₁ α₁ β₁ o₁ w with hw₁
      set v := rep x false a₀ b₀ α₀ β₀ o₀ w₁ with hv
      have ex : w₁ x = w x := rep_of_ne hax₁.symm hbx₁.symm
      have vx : v x = w x := (rep_of_ne hax₀.symm hbx₀.symm).trans ex
      have va₁ : v a₁ = if w x = true then α₁ else o₁.1 := by
        rw [hv, rep_of_ne d1 d2, hw₁, rep_a hab₁]
      have vb₁ : v b₁ = if w x = true then β₁ else o₁.2 := by
        rw [hv, rep_of_ne d3 d4, hw₁, rep_b]
      have va₀ : v a₀ = if w x = false then α₀ else o₀.1 := by
        rw [hv, rep_a hab₀, ex]
      have vb₀ : v b₀ = if w x = false then β₀ else o₀.2 := by
        rw [hv, rep_b, ex]
      have vother : ∀ i, i ≠ a₁ → i ≠ b₁ → i ≠ a₀ → i ≠ b₀ → v i = w i :=
        fun i h1 h2 h3 h4 => by rw [hv, rep_of_ne h3 h4, hw₁, rep_of_ne h1 h2]
      by_cases hcx : c = Sum.inr x
      · subst hcx
        show FlipHit F x v
        cases hwx : w x
        · refine ⟨Q₀, hQ₀, hxs₀, covers_of_three hs₀ hx₀ hα₀ hβ₀ ?_ ?_ ?_⟩
          · rw [Function.update_self, vx, hwx]; rfl
          · rw [Function.update_of_ne hax₀, va₀, if_pos hwx]
          · rw [Function.update_of_ne hbx₀, vb₀, if_pos hwx]
        · refine ⟨Q₁, hQ₁, hxs₁, covers_of_three hs₁ hx₁ hα₁ hβ₁ ?_ ?_ ?_⟩
          · rw [Function.update_self, vx, hwx]; rfl
          · rw [Function.update_of_ne hax₁, va₁, if_pos hwx]
          · rw [Function.update_of_ne hbx₁, vb₁, if_pos hwx]
      · by_cases hc₁ : c = Sum.inl Q₁
        · subst hc₁
          show ¬ Q₁.Covers v
          intro hcov
          cases hwx : w x
          · have e1 : v a₁ = α₁ := hcov (a₁, α₁) hα₁
            have e2 : v b₁ = β₁ := hcov (b₁, β₁) hβ₁
            rw [va₁, hwx, if_neg (by simp)] at e1
            rw [vb₁, hwx, if_neg (by simp)] at e2
            rcases ho₁ with h | h
            · exact h e1
            · exact h e2
          · have e : v x = false := hcov (x, false) hx₁
            rw [vx, hwx] at e
            exact Bool.noConfusion e
        · by_cases hc₀ : c = Sum.inl Q₀
          · subst hc₀
            show ¬ Q₀.Covers v
            intro hcov
            cases hwx : w x
            · have e : v x = true := hcov (x, true) hx₀
              rw [vx, hwx] at e
              exact Bool.noConfusion e
            · have e1 : v a₀ = α₀ := hcov (a₀, α₀) hα₀
              have e2 : v b₀ = β₀ := hcov (b₀, β₀) hβ₀
              rw [va₀, hwx, if_neg (by simp)] at e1
              rw [vb₀, hwx, if_neg (by simp)] at e2
              rcases ho₀ with h | h
              · exact h e1
              · exact h e2
          · have hcw := hw c (mem_erase.mpr ⟨hcx, hc⟩)
            refine (critSys F).loc c w v (fun i hi => vother i ?_ ?_ ?_ ?_) hcw
            · exact fun e => (hall₁ a₁ ma₁ hax₁).2 c hc hcx hc₁ (e ▸ hi)
            · exact fun e => (hall₁ b₁ mb₁ hbx₁).2 c hc hcx hc₁ (e ▸ hi)
            · exact fun e => (hall₀ a₀ ma₀ hax₀).2 c hc hcx hc₀ (e ▸ hi)
            · exact fun e => (hall₀ b₀ mb₀ hbx₀).2 c hc hcx hc₀ (e ▸ hi)
    have hS : ((pairOp K x true a₁ b₁ α₁ β₁).comp (pairOp K x false a₀ b₀ α₀ β₀)) (mono K S) =
        mono K S := by
      rw [LinearMap.comp_apply,
        pairOp_mono_fix hab₀ (hall₀ a₀ ma₀ hax₀).1 (hall₀ b₀ mb₀ hbx₀).1,
        pairOp_mono_fix hab₁ (hall₁ a₁ ma₁ hax₁).1 (hall₁ b₁ mb₁ hbx₁).1]
    have hlow : ∀ z ∈ dbelow K S,
        ((pairOp K x true a₁ b₁ α₁ β₁).comp (pairOp K x false a₀ b₀ α₀ β₀)) z ∈ dbelow K S := by
      intro z hz
      rw [LinearMap.comp_apply]
      exact (pairOp_lowers hab₁).below ((pairOp_lowers hab₀).below hz)
    exact dRed.of_op _ hI hS hlow hr

/-! ### The lower bounds -/

/-- **Expansion of the two-sorted system** (a hypothesis): a set of at most `s` constraints
none of which peels relative to the window `S` has at most `k |S|` constraints. -/
def CritExp (F : Finset (Pattern n)) (s k : ℕ) : Prop :=
  ∀ Γ : Finset (Pattern n ⊕ Fin n), Γ ⊆ F.disjSum univ → Γ.card ≤ s →
    ∀ S : Finset (Fin n), Stuck (critPeel F) Γ S → Γ.card ≤ k * S.card

theorem critSys_peelSys (K : Type*) [Field K] {F : Finset (Pattern n)}
    (h3 : ∀ Q ∈ F, Q.support.card = 3) (hm : TwoMeet F) {s k m w D : ℕ}
    (hexp : CritExp F s k) (hs : 2 * (k * m) ≤ s) (hs1 : 1 ≤ s) (hw3 : 3 ≤ w)
    (hw : ∀ x, (nbhd F x).card ≤ w) (hmD : D + w * (k * D) ≤ m) :
    PeelSys K (critSys F) (critPeel F) (F.disjSum univ) s k m w D where
  anti := fun hp hΓ hS => critPeel_anti hp hΓ hS
  abs := fun hp _ haΔ hst => critPeel_abs hp haΔ hst
  self := fun hS => critPeel_self h3 hS
  red := fun _ _ hp hr => critPeel_red K h3 hm hp hr
  exp := hexp
  hs := hs
  hs1 := hs1
  hw := by
    rintro (Q | x) hc
    · have hQ : Q ∈ F := by simpa using hc
      show Q.support.card ≤ w
      rw [h3 Q hQ]
      exact hw3
    · exact hw x
  hm := hmD

/-- **Step 2, conditionally: the degree lower bound for `F'` over every field.** If the two-sorted
system of a 3-CNF whose clauses meet in at most one variable expands, then `F ∪ critBoard F`
has no polynomial calculus refutation of degree `D`. -/
theorem critBoard_not_pcRefutes (K : Type*) [Field K] {F : Finset (Pattern n)}
    (h3 : ∀ Q ∈ F, Q.support.card = 3) (hm : TwoMeet F) {s k m w D : ℕ}
    (hexp : CritExp F s k) (hs : 2 * (k * m) ≤ s) (hs1 : 1 ≤ s) (hw3 : 3 ≤ w)
    (hw : ∀ x, (nbhd F x).card ≤ w) (hmD : D + w * (k * D) ≤ m) (hwD : w ≤ D) :
    ¬ PCRefutes (fun Q : (F ∪ critBoard F : Finset (Pattern n)) => litsPoly K Q.1.fixed) D := by
  intro hr
  refine (critSys_peelSys K h3 hm hexp hs hs1 hw3 hw hmD).not_cornerRefutes hwD _ ?_
    hr.toCorner
  rintro ⟨Q, hQ⟩
  simp only [cornerFn_litsPoly]
  rcases mem_union.mp hQ with hQF | hQc
  · refine ⟨Sum.inl Q, by simpa using hQF,
      fun v hv => lits_of_neg (hv _ (mem_singleton_self _)), fun v => ?_⟩
    unfold lits
    exact if_congr (covers_zeroOut (Finset.Subset.refl _) v) rfl rfl
  · obtain ⟨x, v', hv', rfl⟩ := mem_critBoard.mp hQc
    refine ⟨Sum.inr x, by simp, fun v hv => ?_, fun v => ?_⟩
    · have hfh : FlipHit F x v := hv _ (mem_singleton_self _)
      exact lits_of_neg fun hcov => hv' (flipHit_congr (covers_onPat.mp hcov) hfh)
    · unfold lits
      exact if_congr (covers_zeroOut (by rw [support_onPat]; exact Finset.Subset.refl _) v)
        rfl rfl

/-- **The size lower bound for BC⁻ / RAT⁻ over Res(⊕)**, conditional on Pang's degree–size relation
and on the expansion of the two-sorted system of `F'`. -/
theorem bcXor_size_lowerBound_of_critExp (hPang : PangDegreeSize) :
    ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (F : Finset (Pattern n)) (s k m w D : ℕ)
      (L : List (XorLine n)), (∀ Q ∈ F, Q.support.card = 3) → TwoMeet F → CritExp F s k →
      2 * (k * m) ≤ s → 1 ≤ s → 3 ≤ w → (∀ x, (nbhd F x).card ≤ w) → D + w * (k * D) ≤ m →
      32 * w ≤ D → BCXorRefutation F L → 2 ^ (D ^ 2 / (c * n)) ≤ 3 * 2 ^ w * L.length := by
  obtain ⟨c, hc, hfloor⟩ := bcXor_size_lowerBound hPang
  refine ⟨c, hc, fun n F s k m w D L h3 hm hexp hs hs1 hw3 hw hmD hD href => ?_⟩
  refine hfloor n F w w D L (fun P hP => ?_) hw (by simpa using hD)
    (critBoard_not_pcRefutes (ZMod 2) h3 hm hexp hs hs1 hw3 hw hmD (by omega)) href
  rw [← P.card_support_eq_width, h3 P hP]
  exact hw3

/-- **The size lower bound for BC⁻ / RAT⁻ over Res(⊕) from the expansion of `F'` alone**: Pang's
relation is the theorem `DegreeSize.pangDegreeSize_bcXor` . The only hypothesis left is
`CritExp`. -/
theorem bcXor_size_lowerBound_critExp :
    ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (F : Finset (Pattern n)) (s k m w D : ℕ)
      (L : List (XorLine n)), (∀ Q ∈ F, Q.support.card = 3) → TwoMeet F → CritExp F s k →
      2 * (k * m) ≤ s → 1 ≤ s → 3 ≤ w → (∀ x, (nbhd F x).card ≤ w) → D + w * (k * D) ≤ m →
      32 * w ≤ D → BCXorRefutation F L → 2 ^ (D ^ 2 / (c * n)) ≤ 3 * 2 ^ w * L.length :=
  bcXor_size_lowerBound_of_critExp DegreeSize.pangDegreeSize_bcXor

end BCXor

end Redundancy
