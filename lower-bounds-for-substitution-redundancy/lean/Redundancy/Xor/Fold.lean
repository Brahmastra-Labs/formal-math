import Redundancy.Xor.AutomorphismsGood
import Redundancy.Xor.InertRemainder

/-!
# Endomorphisms of parity systems

Fake constants of pull-backs, the source map of a substitution, and the absence of large
endomorphisms. Used for Theorem 1.
-/

/-! ## Folds: the negative, the repair, and the reduction of case (b1)

* **Case (b1) is a hypergraph statement.** An inert substitution without constants sends every
  constraint onto a constraint through its source map (`Inert.isEndo`). With no large
  automorphisms and no large non-injective endomorphisms (`NoLargeFold`), plus unique
  neighbours at the same scale and a trivial kernel, it moves nothing
  (`Inert.moved_eq_empty_of_endo`), so case (b1) holds for **every** `t`
  (`caseB1_of_noLargeFold`).
* **Folds reduce to retractions** (`IsEndo.injective_of_noLargeRetr`). Some iterate of an
  endomorphism is idempotent (`exists_idempotent_iterate`); an endomorphism moves nothing or
  more than `s₁` variables under unique neighbours up to `s₁` (`IsEndo.moved_empty_or_lt`). So
  `NoLargeRetr T s₁` (idempotent endomorphisms move at most `s₁`) makes every endomorphism
  injective, and `caseB1_of_noLargeRetr` gives case (b1) for every `t`. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism XorExpansion Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The collapse, and the negative -/

/-! ### The repair: bound blankets carry a constant -/

/-- **A pull-back meeting `supp P` puts a fake constant on the face.** -/
theorem exists_const_fake {σ : LitSubst n} {P : Pattern n} {s : Finset (Fin n × Bool)}
    (hd : ¬ Disjoint (litVars (σ.pull s)) P.support) :
    ∃ ib ∈ s, ∃ c, fakeSubst σ P.fixed ib.1 = .inl c := by
  classical
  obtain ⟨q, hq, hqP⟩ := not_disjoint_iff.mp hd
  obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hq
  obtain ⟨⟨x, b⟩, hib, hlit⟩ := mem_biUnion.mp hjb
  refine ⟨(x, b), hib, ?_⟩
  simp only [fakeSubst]
  cases hσ : σ x with
  | inl c => rw [hσ] at hlit; simp [LitSubst.litPull] at hlit
  | inr p =>
    rw [hσ] at hlit
    obtain ⟨y, f⟩ := p
    simp only [LitSubst.litPull, mem_singleton] at hlit
    subst hlit
    obtain ⟨b', hb'⟩ := (Pattern.mem_support_iff _ _).mp hqP
    simp only at hb'
    cases b' with
    | true => exact ⟨!f, by simp [fakeVal, hb']⟩
    | false =>
      by_cases ht : (y, true) ∈ P.fixed
      · exact ⟨!f, by simp [fakeVal, ht]⟩
      · exact ⟨f, by simp [fakeVal, ht, hb']⟩

/-! ### The case split under the repair, and case (b1) as a hypergraph statement -/

/-- The source map: the variable read at `x` (and `x` itself at a constant). -/
def srcMap (σ : LitSubst n) (x : Fin n) : Fin n := Sum.elim (fun _ => x) Prod.fst (σ x)

theorem srcMap_of_eq {σ : LitSubst n} {x : Fin n} {q : Fin n × Bool} (h : σ x = .inr q) :
    srcMap σ x = q.1 := by
  simp [srcMap, h]

theorem sources_eq_image_srcMap {σ : LitSubst n} (hσ : ∀ x, ∃ q, σ x = .inr q)
    (M : Finset (Fin n)) : sources σ M = M.image (srcMap σ) := by
  ext y
  simp only [sources, mem_biUnion, mem_image]
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨q, hq⟩ := hσ x
    rw [hq] at hy
    simp only [srcVar, mem_singleton] at hy
    exact ⟨x, hx, by rw [srcMap_of_eq hq, hy]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq⟩ := hσ x
    exact ⟨x, hx, by rw [hq, srcMap_of_eq hq]; simp [srcVar]⟩

theorem coreMoved_eq_filter_srcMap {σ : LitSubst n} (hσ : ∀ x, ∃ q, σ x = .inr q) :
    coreMoved σ = univ.filter fun x => srcMap σ x ≠ x := by
  ext x
  rw [mem_coreMoved, mem_filter]
  obtain ⟨⟨y, g⟩, hq⟩ := hσ x
  rw [hq, srcMap_of_eq hq]
  simp only [mem_univ, true_and, ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and]
  constructor
  · intro h e
    exact h g e rfl
  · intro h f e
    exact absurd e h

/-- **`p` is an endomorphism**: it sends the variables of every constraint onto the variables of a
constraint. -/
def IsEndo (T : ParityBoard n ι) (p : Fin n → Fin n) : Prop :=
  ∀ u, ∃ u', vars T u' = (vars T u).image p

/-- **No large endomorphisms.** -/
def NoLargeEndo (T : ParityBoard n ι) (s : ℕ) : Prop :=
  ∀ p : Fin n → Fin n, IsEndo T p → (univ.filter fun x => p x ≠ x).card ≤ s

/-- **No large folds**: every non-injective endomorphism moves at most `s` variables. -/
def NoLargeFold (T : ParityBoard n ι) (s : ℕ) : Prop :=
  ∀ p : Fin n → Fin n, ¬ Function.Injective p → IsEndo T p →
    (univ.filter fun x => p x ≠ x).card ≤ s

omit [Fintype ι] [DecidableEq ι] in
/-- **Endomorphisms are automorphisms or folds.** -/
theorem noLargeEndo_of_aut_fold {T : ParityBoard n ι} {s : ℕ} (hA : NoLargeAut T s)
    (hF : NoLargeFold T s) : NoLargeEndo T s := by
  intro p hp
  by_cases hinj : Function.Injective p
  · have hb : Function.Bijective p := Finite.injective_iff_bijective.mp hinj
    set π : Equiv.Perm (Fin n) := Equiv.ofBijective p hb
    have hsupp : π.support = univ.filter fun x => p x ≠ x := by
      ext x; simp [Equiv.Perm.mem_support, π]
    rw [← hsupp]
    exact hA π fun u => hp u
  · exact hF p hinj hp

omit [DecidableEq ι] in
/-- **An inert substitution without constants is an endomorphism** through its source map. -/
theorem Inert.isEndo {T : ParityBoard n ι} (hLS : LocallySparse T 2) {σ : LitSubst n}
    (hσ : ∀ x, ∃ q, σ x = .inr q) (hI : Inert T σ) : IsEndo T (srcMap σ) := by
  intro u
  rcases hI.satBy_or_onto hLS u with hS | ⟨u', hu', -⟩
  · exfalso
    obtain ⟨v, hv⟩ := exists_violated_of_noConst (T := T) (σ := σ) (u := u) fun x _ => hσ x
    exact hS v hv
  · exact ⟨u', by rw [hu', sources_eq_image_srcMap hσ]⟩

omit [DecidableEq ι] in
/-- **An inert substitution without constants moves nothing**, on a system with no large
endomorphisms, unique neighbours at the same scale and a trivial kernel. -/
theorem Inert.moved_eq_empty_of_endo {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hK : TrivialKernel T) {s : ℕ} (hU : HasUniqueNbr T s) (hE : NoLargeEndo T s)
    {σ : LitSubst n} (hσ : ∀ x, ∃ q, σ x = .inr q) (hI : Inert T σ) : moved σ = ∅ := by
  have hs := hE _ (hI.isEndo hLS hσ)
  rcases hI.moved_empty_or_lt hLS hU hK with h | h
  · exact h
  · rw [coreMoved_eq_filter_srcMap hσ] at h
    omega

omit [DecidableEq ι] in
/-- **Case (b1) from no large folds**, for every `t`. -/
theorem caseB1_of_noLargeFold {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hK : TrivialKernel T) {s₁ : ℕ} (hU : HasUniqueNbr T s₁) (hA : NoLargeAut T s₁)
    (hF : NoLargeFold T s₁) (t : ℕ) (σ : LitSubst n) (hσ : ∀ x, ∃ q, σ x = .inr q)
    (hI : Inert T σ) : MovesAtMost t σ := by
  have h := hI.moved_eq_empty_of_endo hLS hK hU (noLargeEndo_of_aut_fold hA hF) hσ
  unfold MovesAtMost
  rw [h, card_empty]
  exact Nat.zero_le _

/-! ### Folds reduce to retractions -/

omit [Fintype ι] [DecidableEq ι] in
theorem IsEndo.comp {T : ParityBoard n ι} {p q : Fin n → Fin n} (hp : IsEndo T p)
    (hq : IsEndo T q) : IsEndo T (p ∘ q) := by
  intro u
  obtain ⟨u₁, h₁⟩ := hq u
  obtain ⟨u₂, h₂⟩ := hp u₁
  exact ⟨u₂, by rw [h₂, h₁, image_image]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem IsEndo.iterate {T : ParityBoard n ι} {p : Fin n → Fin n} (hp : IsEndo T p) :
    ∀ k, IsEndo T p^[k]
  | 0 => fun u => ⟨u, by simp⟩
  | k + 1 => by rw [Function.iterate_succ]; exact (IsEndo.iterate hp k).comp hp

/-- **Some positive iterate is idempotent.** -/
theorem exists_idempotent_iterate (p : Fin n → Fin n) :
    ∃ M, 0 < M ∧ ∀ x, p^[M] (p^[M] x) = p^[M] x := by
  obtain ⟨a₀, b₀, he₀, hab₀⟩ :=
    Function.not_injective_iff.mp (not_injective_infinite_finite fun k : ℕ => p^[k])
  obtain ⟨a, b, he, hlt⟩ : ∃ a b, p^[a] = p^[b] ∧ a < b := by
    rcases lt_or_gt_of_ne hab₀ with h | h
    · exact ⟨a₀, b₀, he₀, h⟩
    · exact ⟨b₀, a₀, he₀.symm, h⟩
  set c := b - a with hcdef
  have hc : 0 < c := by omega
  have step : ∀ m, a ≤ m → p^[m + c] = p^[m] := by
    intro m hm
    have e1 : m + c = (m - a) + b := by omega
    have e2 : m = (m - a) + a := by omega
    rw [e1, Function.iterate_add, ← he, ← Function.iterate_add, ← e2]
  have big : ∀ j m, a ≤ m → p^[m + j * c] = p^[m] := by
    intro j
    induction j with
    | zero => intro m _; simp
    | succ j ih =>
      intro m hm
      rw [show m + (j + 1) * c = (m + j * c) + c by ring, step _ (by omega), ih m hm]
  have hM : a ≤ (a + 1) * c := by nlinarith
  refine ⟨(a + 1) * c, by positivity, fun x => ?_⟩
  rw [← Function.iterate_add_apply, big (a + 1) _ hM]

omit [Fintype ι] [DecidableEq ι] in
/-- **An endomorphism moves nothing or more than `s` variables**, with unique neighbours up to
`s`: a unique neighbour of the moved set would share two variables with its image. -/
theorem IsEndo.moved_empty_or_lt {T : ParityBoard n ι} (hLS : LocallySparse T 2) {s : ℕ}
    (hU : HasUniqueNbr T s) {p : Fin n → Fin n} (hp : IsEndo T p) :
    (univ.filter fun x => p x ≠ x) = ∅ ∨ s < (univ.filter fun x => p x ≠ x).card := by
  classical
  set D := univ.filter fun x => p x ≠ x with hD
  rcases D.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  right
  by_contra hle
  push Not at hle
  obtain ⟨u, hu⟩ := hU D h hle
  obtain ⟨x, hx⟩ := card_eq_one.mp hu
  have hxm : x ∈ vars T u ∩ D := by rw [hx]; exact mem_singleton_self x
  have hxu : x ∈ vars T u := (mem_inter.mp hxm).1
  have hxD : p x ≠ x := (mem_filter.mp (mem_inter.mp hxm).2).2
  have hfix : ∀ w ∈ vars T u, w ≠ x → p w = w := by
    intro w hw hne
    by_contra h'
    have hw' : w ∈ vars T u ∩ D := mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, h'⟩⟩
    rw [hx] at hw'
    exact hne (mem_singleton.mp hw')
  obtain ⟨u', hu'⟩ := hp u
  have hinj : Set.InjOn p (vars T u) := by
    have h3 : ((vars T u).image p).card = (vars T u).card := by
      rw [← hu', card_vars, card_vars]
    exact card_image_iff.mp h3
  have hpx : p x ∉ vars T u := by
    intro hm
    by_cases hw : p x = x
    · exact hxD hw
    · exact hxD (hinj hm hxu (hfix _ hm hw))
  have hne : u' ≠ u := by
    rintro rfl
    have hm := mem_image_of_mem p hxu
    rw [← hu'] at hm
    exact hpx hm
  have hsub : vars T u ∪ vars T u' ⊆ insert (p x) (vars T u) := by
    rw [hu']
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact mem_insert_of_mem hy
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      by_cases hwx : w = x
      · rw [hwx]; exact mem_insert_self _ _
      · rw [hfix w hw hwx]; exact mem_insert_of_mem hw
  have h4 := (card_le_card hsub).trans (card_insert_le _ _)
  have h5 := five_le_card_union hLS hne
  rw [card_vars] at h4
  omega

/-- **No large retractions**: every idempotent endomorphism moves at most `s` variables. -/
def NoLargeRetr (T : ParityBoard n ι) (s : ℕ) : Prop :=
  ∀ e : Fin n → Fin n, (∀ x, e (e x) = e x) → IsEndo T e →
    (univ.filter fun x => e x ≠ x).card ≤ s

omit [Fintype ι] [DecidableEq ι] in
/-- **Without large retractions every endomorphism is injective**, with unique neighbours at
the same scale: an idempotent iterate of a fold is a retraction moving something, hence more
than `s` variables. -/
theorem IsEndo.injective_of_noLargeRetr {T : ParityBoard n ι} (hLS : LocallySparse T 2) {s : ℕ}
    (hU : HasUniqueNbr T s) (hR : NoLargeRetr T s) {p : Fin n → Fin n} (hp : IsEndo T p) :
    Function.Injective p := by
  classical
  by_contra hinj
  obtain ⟨M, hM, hidem⟩ := exists_idempotent_iterate p
  have he := hp.iterate M
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hinj
  have hM' : p^[M] a = p^[M] b := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hab]
  have hmv : (univ.filter fun x => p^[M] x ≠ x).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hid : ∀ x, p^[M] x = x := by
      intro x
      by_contra h'
      have hx : x ∈ univ.filter fun x => p^[M] x ≠ x := mem_filter.mpr ⟨mem_univ x, h'⟩
      rw [h] at hx
      exact notMem_empty x hx
    exact hne (by rw [← hid a, ← hid b, hM'])
  rcases he.moved_empty_or_lt hLS hU with h | h
  · rw [h] at hmv
    exact not_nonempty_empty hmv
  · have := hR _ hidem he
    omega

omit [Fintype ι] [DecidableEq ι] in
/-- **No large folds from no large retractions.** -/
theorem noLargeFold_of_noLargeRetr {T : ParityBoard n ι} (hLS : LocallySparse T 2) {s : ℕ}
    (hU : HasUniqueNbr T s) (hR : NoLargeRetr T s) : NoLargeFold T s :=
  fun _ hinj hp => absurd (hp.injective_of_noLargeRetr hLS hU hR) hinj

omit [DecidableEq ι] in
/-- **Case (b1) from no large retractions** (and no large automorphisms), for every `t`. -/
theorem caseB1_of_noLargeRetr {T : ParityBoard n ι} (hLS : LocallySparse T 2)
    (hK : TrivialKernel T) {s₁ : ℕ} (hU : HasUniqueNbr T s₁) (hA : NoLargeAut T s₁)
    (hR : NoLargeRetr T s₁) (t : ℕ) (σ : LitSubst n) (hσ : ∀ x, ∃ q, σ x = .inr q)
    (hI : Inert T σ) : MovesAtMost t σ :=
  caseB1_of_noLargeFold hLS hK hU hA (noLargeFold_of_noLargeRetr hLS hU hR) t σ hσ hI

end XorRigidity

namespace RandomXor

open Finset NearAutomorphism XorRigidity XorExpansion

/-! ### The sample-level fold event -/

variable {N : ℕ}

/-- **`p` folds the kept system into itself**: every kept position is sent onto a kept position. -/
def FoldKept (ω : Sample N) (p : Fin (N * 3) → Fin (N * 3)) : Prop :=
  ∀ k, k ∉ deleted (rv ω) → ∃ k', k' ∉ deleted (rv ω) ∧ rv ω k' = (rv ω k).image p

theorem kept_noLargeRetr {ω : Sample N} {s₁ : ℕ}
    (h : ∀ e : Fin (N * 3) → Fin (N * 3), (∀ x, e (e x) = e x) → FoldKept ω e →
      (univ.filter fun x => e x ≠ x).card ≤ s₁)
    (χ : Kept ω → Bool) : NoLargeRetr (keptBoard ω χ) s₁ := by
  intro e hidem he
  refine h e hidem fun k hk => ?_
  obtain ⟨u', hu'⟩ := he ⟨k, hk⟩
  exact ⟨u'.1, u'.2, hu'⟩

theorem noLargeRetr_reindex {n : ℕ} {ι κ : Type*} {T : ParityBoard n ι} (e : κ ≃ ι) {s : ℕ}
    (h : NoLargeRetr T s) : NoLargeRetr (reindex T e) s := by
  intro p hidem hp
  refine h p hidem fun u => ?_
  obtain ⟨u', hu'⟩ := hp (e.symm u)
  rw [vars_reindex, vars_reindex, Equiv.apply_symm_apply] at hu'
  exact ⟨e u', hu'⟩

end RandomXor

end Redundancy
