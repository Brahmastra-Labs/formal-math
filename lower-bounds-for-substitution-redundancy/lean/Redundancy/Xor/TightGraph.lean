import Redundancy.Xor.TightMoves

/-!
# Variables read twice

The graph of variables read exactly twice, the witnesses that let the construction progress, and the
count of states without them. Serves Theorem 6.
-/

/-! ## Witnesses and the stuck case

`g2 S ok` joins two equations of `S` sharing a variable `x` with `ok x` that
is read exactly twice. A path of `g2` is a `TPath` (a list without repetition).

* `tok_prog` (*token witness*): two equations sharing a variable `v`, joined by a path of `g2`
  avoiding `v`. Slide `v` along the path (each slide keeps both widths); at the end the two
  equations share two variables and are merged. Cost `4128` per equation of the path.
* `w3_prog` (*width-3 witness*): two equations of width `3` joined by a path of `g2`. Slide the
  width `3` along the path (through equations of width `4`); at the end merge two equations of
  width `3` sharing one variable into one of width `4`.
* `count_le` (a forest count): if every variable read twice is a bridge of `g2` and no two marked
  equations are joined, then `#(switches read twice) + #marked ≤ |S|`. Proof: delete one variable,
  mark the endpoint whose side has no marked equation, induct. -/

namespace Redundancy

namespace XorTight

open Finset DeletionLemmas DeletionLowerBound DRATWidth Cnf
open DRATvsER DelEasy DRATXor DRATGlobal DRATTight

open scoped symmDiff

variable {n : ℕ}

/-- Equations joined by an `ok` variable read exactly twice. -/
def g2 (S : Finset (Eqn n)) (ok : Fin n → Prop) : SimpleGraph (Eqn n) where
  Adj a b := a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ x, ok x ∧ mult S x = 2 ∧ x ∈ a.1 ∧ x ∈ b.1
  symm := ⟨fun _ _ ⟨ha, hb, hab, x, h1, h2, h3, h4⟩ => ⟨hb, ha, hab.symm, x, h1, h2, h4, h3⟩⟩
  loopless := ⟨fun _ ⟨_, _, h, _⟩ => h rfl⟩

theorem g2_mono {S : Finset (Eqn n)} {ok ok' : Fin n → Prop} (h : ∀ x, ok x → ok' x) :
    g2 S ok ≤ g2 S ok' := fun _ _ ⟨ha, hb, hab, x, h1, h2, h3, h4⟩ =>
  ⟨ha, hb, hab, x, h x h1, h2, h3, h4⟩

/-! ### The forest count -/

theorem pair_of_mult_two {S : Finset (Eqn n)} {x : Fin n} (h : mult S x = 2) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ x ∈ a.1 ∧ x ∈ b.1 := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h
  have ha : a ∈ S.filter fun q => x ∈ q.1 := he ▸ mem_insert_self _ _
  have hb : b ∈ S.filter fun q => x ∈ q.1 := he ▸ mem_insert_of_mem (mem_singleton_self _)
  exact ⟨a, b, (mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, (mem_filter.mp ha).2,
    (mem_filter.mp hb).2⟩

/-- **The forest count.** -/
theorem count_le (S : Finset (Eqn n)) :
    ∀ N : Finset (Fin n), (∀ x ∈ N, mult S x = 2) → ∀ Mk : Finset (Eqn n), Mk ⊆ S →
      (∀ x ∈ N, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → x ∈ a.1 → x ∈ b.1 →
        ¬ (g2 S (· ∈ N.erase x)).Reachable a b) →
      (∀ a ∈ Mk, ∀ b ∈ Mk, a ≠ b → ¬ (g2 S (· ∈ N)).Reachable a b) →
      N.card + Mk.card ≤ S.card := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ Mk hMk _ _
    simpa using card_le_card hMk
  | @insert x N hx ih =>
    intro h2 Mk hMk hfirst hsecond
    obtain ⟨a, b, ha, hb, hab, hxa, hxb⟩ := pair_of_mult_two (h2 x (mem_insert_self _ _))
    have hN : (insert x N).erase x = N := erase_insert hx
    have hab' : ¬ (g2 S (· ∈ N)).Reachable a b := by
      have := hfirst x (mem_insert_self _ _) a ha b hb hab hxa hxb
      rwa [hN] at this
    have hmono : g2 S (· ∈ N) ≤ g2 S (· ∈ insert x N) := g2_mono fun y hy => mem_insert_of_mem hy
    have hadj : (g2 S (· ∈ insert x N)).Adj a b :=
      ⟨ha, hb, hab, x, mem_insert_self _ _, h2 x (mem_insert_self _ _), hxa, hxb⟩
    -- one side has no marked equation
    have key : ∀ c, c ∈ S → (∀ m ∈ Mk, ¬ (g2 S (· ∈ N)).Reachable c m) →
        N.card + (Mk.card + 1) ≤ S.card := by
      intro c hc hcm
      have hcMk : c ∉ Mk := fun h => hcm c h (SimpleGraph.Reachable.refl c)
      have := ih (fun y hy => h2 y (mem_insert_of_mem hy)) (insert c Mk)
        (insert_subset hc hMk)
        (fun y hy a' ha' b' hb' hab'' hya hyb hr => hfirst y (mem_insert_of_mem hy) a' ha' b' hb'
          hab'' hya hyb (hr.mono (g2_mono fun z hz => by
            obtain ⟨hzy, hzN⟩ := mem_erase.mp hz
            exact mem_erase.mpr ⟨hzy, mem_insert_of_mem hzN⟩)))
        (fun a' ha' b' hb' hne hr => by
          rcases mem_insert.mp ha' with ha1 | ha2
          · rcases mem_insert.mp hb' with hb1 | hb2
            · exact hne (ha1.trans hb1.symm)
            · exact hcm b' hb2 (ha1 ▸ hr)
          · rcases mem_insert.mp hb' with hb1 | hb2
            · exact hcm a' ha2 (hb1 ▸ hr.symm)
            · exact hsecond a' ha2 b' hb2 hne (hr.mono hmono))
      rwa [card_insert_of_notMem hcMk] at this
    have hc : (∀ m ∈ Mk, ¬ (g2 S (· ∈ N)).Reachable a m) ∨
        (∀ m ∈ Mk, ¬ (g2 S (· ∈ N)).Reachable b m) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨m, hm, hrm⟩, ⟨m', hm', hrm'⟩⟩ := hcon
      by_cases hmm : m = m'
      · subst hmm
        exact hab' (hrm.trans hrm'.symm)
      · exact hsecond m hm m' hm' hmm
          ((hrm.symm.mono hmono).trans (hadj.reachable.trans (hrm'.mono hmono)))
    rw [card_insert_of_notMem hx]
    rcases hc with hc | hc
    · have := key a ha hc; omega
    · have := key b hb hc; omega

/-! ### Paths -/

/-- **A path of `g2`**, as the list of its equations. -/
inductive TPath (S : Finset (Eqn n)) (ok : Fin n → Prop) :
    Eqn n → Eqn n → List (Eqn n) → Prop
  | one {a b : Eqn n} : (g2 S ok).Adj a b → TPath S ok a b [a, b]
  | cons {a b c : Eqn n} {l : List (Eqn n)} : (g2 S ok).Adj a b → TPath S ok b c l → a ∉ l →
      TPath S ok a c (a :: l)

section TPath

variable {S S' : Finset (Eqn n)} {ok : Fin n → Prop}

theorem TPath.mem_S {a c : Eqn n} {l : List (Eqn n)} (h : TPath S ok a c l) :
    ∀ q ∈ l, q ∈ S := by
  induction h with
  | one hab =>
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hab.1
    · exact hab.2.1
  | cons hab _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hab.1
    · exact ih q hq

theorem TPath.nodup {a c : Eqn n} {l : List (Eqn n)} (h : TPath S ok a c l) : l.Nodup := by
  induction h with
  | one hab => simpa using hab.2.2.1
  | cons _ _ ha ih => exact List.nodup_cons.mpr ⟨ha, ih⟩

theorem TPath.length_le {a c : Eqn n} {l : List (Eqn n)} (h : TPath S ok a c l) :
    l.length ≤ S.card := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup]
  exact card_le_card fun q hq => h.mem_S q (List.mem_toFinset.mp hq)

theorem TPath.head_mem {a c : Eqn n} {l : List (Eqn n)} (h : TPath S ok a c l) : a ∈ l := by
  cases h with
  | one _ => simp
  | cons _ _ _ => exact List.mem_cons_self

/-- Moving a path to a system with the same multiplicities that keeps its equations. -/
theorem TPath.transfer {a c : Eqn n} {l : List (Eqn n)} (h : TPath S ok a c l)
    (hl : ∀ q ∈ l, q ∈ S') (hm : ∀ x, mult S' x = mult S x) : TPath S' ok a c l := by
  induction h with
  | one hab =>
    obtain ⟨-, -, hne, x, h1, h2, h3, h4⟩ := hab
    exact .one ⟨hl _ (by simp), hl _ (by simp), hne, x, h1, by rw [hm]; exact h2, h3, h4⟩
  | cons hab _ ha ih =>
    obtain ⟨-, -, hne, x, h1, h2, h3, h4⟩ := hab
    refine .cons ⟨hl _ List.mem_cons_self, hl _ (List.mem_cons_of_mem _ ?_), hne, x, h1,
      by rw [hm]; exact h2, h3, h4⟩ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)) ha
    rename_i b c' l' hp
    exact hp.head_mem

theorem TPath.of_walk : ∀ {a b : Eqn n} (p : (g2 S ok).Walk a b), p.IsPath → a ≠ b →
    TPath S ok a b p.support
  | _, _, .nil, _, hab => absurd rfl hab
  | _, _, .cons h .nil, _, _ => by
    simpa using TPath.one h
  | _, _, .cons h (.cons h' p), hp, _ => by
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.support_cons]
    exact .cons h (TPath.of_walk (.cons h' p) hp.1
      (fun e => by
        have h1 := hp.1
        rw [SimpleGraph.Walk.cons_isPath_iff] at h1
        exact h1.2 (e ▸ SimpleGraph.Walk.end_mem_support p))) hp.2

theorem TPath.of_reachable {a b : Eqn n} (h : (g2 S ok).Reachable a b) (hab : a ≠ b) :
    ∃ l, TPath S ok a b l := by
  obtain ⟨p⟩ := h
  exact ⟨_, TPath.of_walk p.bypass p.bypass_isPath hab⟩

end TPath

/-! ### Moving along a path -/

theorem card_inter_union {A B : Finset (Fin n)} : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
  card_union_add_card_inter A B

/-- Merging two equations of width `≤ 4` that share at least two variables. -/
theorem merge_two_prog {base G : Finset (Pattern n)} {S : Finset (Eqn n)} {B : ℕ} (hS : Inv S)
    (hR : Rep G S) (hr : Run base G B) {e f : Eqn n} (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (h2 : 2 ≤ (e.1 ∩ f.1).card) : Prog base S (B + 2048) := by
  have h1 := card_inter_union (A := e.1) (B := f.1)
  have h3 := card_symmDiff_add e.1 f.1
  have := hS.wide e he
  have := hS.wide f hf
  exact merge_prog hS hR hr he hf hef (card_pos.mp (by omega)) (by omega) (by omega)

theorem inter_eq_singleton {A B : Finset (Fin n)} {x : Fin n} (hA : x ∈ A) (hB : x ∈ B)
    (h : ¬ 2 ≤ (A ∩ B).card) : A ∩ B = {x} := by
  have h1 : (A ∩ B).card ≤ 1 := by omega
  exact eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hA, hB⟩, fun y hy =>
    card_le_one.mp h1 y hy x (mem_inter.mpr ⟨hA, hB⟩)⟩

/-- Progress from a smaller-or-equal state of the same measure. -/
theorem Prog.of_same {base : Finset (Pattern n)} {S S' : Finset (Eqn n)} {B : ℕ}
    (h : Prog base S' B) (hmu : mu S' = mu S) (hc : S'.card = S.card) : Prog base S B := by
  rcases h with h | ⟨S'', G'', h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨S'', G'', h1, hmu ▸ h2, hc ▸ h3, h4, h5⟩

/-- The common step of the two witnesses: a slide on the first edge of a path, and the path from
the new second equation. -/
theorem slide_step {base G : Finset (Pattern n)} {S : Finset (Eqn n)} {B : ℕ} (hS : Inv S)
    (hR : Rep G S) (hr : Run base G B) {ok : Fin n → Prop} {u₀ u₁ f : Eqn n} {l : List (Eqn n)}
    {x₁ : Fin n} (h01 : u₀ ∈ S) (h11 : u₁ ∈ S) (hne : u₀ ≠ u₁) (hx₁ : mult S x₁ = 2)
    (hx0 : x₁ ∈ u₀.1) (hx1 : x₁ ∈ u₁.1) (hI : u₀.1 ∩ u₁.1 = {x₁}) (hp : TPath S ok u₁ f l)
    (hu₀ : u₀ ∉ l) (P : Finset (Fin n) → Prop)
    (hK : ∀ x₂, ok x₂ → x₂ ∈ u₁.1 → x₂ ≠ x₁ → ∃ K, K ⊆ u₀.1 ∆ u₁.1 ∧ x₂ ∈ K ∧ K.card ≤ 3 ∧
      (((insert x₁ ((u₀.1 ∆ u₁.1) \ K)).card = u₀.1.card ∧ (insert x₁ K).card = u₁.1.card) ∨
        ((insert x₁ ((u₀.1 ∆ u₁.1) \ K)).card = u₁.1.card ∧ (insert x₁ K).card = u₀.1.card)) ∧
      P (insert x₁ K)) :
    ∃ S' G' u₁', Inv S' ∧ mu S' = mu S ∧ S'.card = S.card ∧ Rep G' S' ∧
      Run base G' (B + 4128) ∧ TPath S' ok u₁' f (u₁' :: l.tail) ∧ P u₁'.1 ∧
      (∀ q ∈ S', ∃ r ∈ S, q.1.card = r.1.card) := by
  -- the first edge of the remaining path
  have hfirst : ∃ u₂ x₂, ok x₂ ∧ mult S x₂ = 2 ∧ x₂ ∈ u₁.1 ∧ x₂ ∈ u₂.1 ∧ u₂ ∈ S ∧ u₂ ≠ u₁ ∧
      u₂ ∈ l.tail ∧ (l = [u₁, f] ∧ u₂ = f ∨ ∃ l₂, l = u₁ :: l₂ ∧ TPath S ok u₂ f l₂ ∧ u₁ ∉ l₂) := by
    cases hp with
    | one hab =>
      obtain ⟨-, hb, hne', x, h1, h2, h3, h4⟩ := hab
      exact ⟨f, x, h1, h2, h3, h4, hb, hne'.symm, by simp, Or.inl ⟨rfl, rfl⟩⟩
    | cons hab hp' hu =>
      obtain ⟨-, hb, hne', x, h1, h2, h3, h4⟩ := hab
      exact ⟨_, x, h1, h2, h3, h4, hb, hne'.symm, hp'.head_mem, Or.inr ⟨_, rfl, hp', hu⟩⟩
  obtain ⟨u₂, x₂, hok, hx₂, hx₂1, hx₂2, hu₂S, hu₂1, hu₂l, hcase⟩ := hfirst
  have hu₂0 : u₂ ≠ u₀ := fun e => hu₀ (by
    rw [← e]
    rcases hcase with ⟨rfl, -⟩ | ⟨l₂, rfl, -, -⟩
    · exact List.mem_of_mem_tail hu₂l
    · exact List.mem_of_mem_tail hu₂l)
  have honly := eq_of_mult_two hx₁ h01 h11 hne hx0 hx1
  have hx₂ne : x₂ ≠ x₁ := fun e => by
    rcases honly u₂ hu₂S (e ▸ hx₂2) with h | h
    · exact hu₂0 h
    · exact hu₂1 h
  obtain ⟨K, hKP, hx₂K, hK3, hw, hPK⟩ := hK x₂ hok hx₂1 hx₂ne
  have hok' : SlideOk S u₀ u₁ x₁ K := ⟨h01, h11, hne, hx₁, hx0, hx1, hI, hKP⟩
  have hpool : (u₀.1 ∆ u₁.1).Nonempty := ⟨x₂, hKP hx₂K⟩
  have hu : (u₀.1 ∪ u₁.1).card ≤ 7 := by
    have := card_inter_union (A := u₀.1) (B := u₁.1)
    rw [hI, card_singleton] at this
    have := hS.wide u₀ h01
    have := hS.wide u₁ h11
    omega
  obtain ⟨G', hR', hr'⟩ := slide_run hR hr hok' hu hK3
  obtain ⟨hI', hmu', hc'⟩ := inv_slide hS hok' hpool hw
  have hm := hok'.mult_eq hpool
  set S' := slideSet S u₀ u₁ x₁ K
  set u₁' : Eqn n := (insert x₁ K, false)
  have hu₁'S : u₁' ∈ S' := hok'.mem_new
  have hrest : ∀ q ∈ l.tail, q ∈ S ∧ q ≠ u₀ ∧ q ≠ u₁ := by
    intro q hq
    refine ⟨hp.mem_S q (List.mem_of_mem_tail hq), fun e => hu₀ (e ▸ List.mem_of_mem_tail hq),
      fun e => ?_⟩
    rcases hcase with ⟨hl, hu₂f⟩ | ⟨l₂, hl, -, hu₁l₂⟩
    · rw [hl] at hq
      simp only [List.tail_cons, List.mem_singleton] at hq
      exact hu₂1 (hu₂f.trans (hq.symm.trans e))
    · rw [hl] at hq
      exact hu₁l₂ (e ▸ hq)
  have hnot : ∀ q ∈ l.tail, x₁ ∉ q.1 := fun q hq hxq => by
    obtain ⟨hqS, h0, h1⟩ := hrest q hq
    rcases honly q hqS hxq with e | e
    · exact h0 e
    · exact h1 e
  have hu₁'l : u₁' ∉ l.tail := fun h => hnot _ h (mem_insert_self _ _)
  have hadj : (g2 S' ok).Adj u₁' u₂ := by
    obtain ⟨hq, h0, h1⟩ := hrest u₂ hu₂l
    refine ⟨hu₁'S, hok'.mem_of hq h0 h1, fun e => hnot u₂ hu₂l (e ▸ mem_insert_self _ _), x₂,
      hok, by rw [hm]; exact hx₂, mem_insert_of_mem hx₂K, hx₂2⟩
  refine ⟨S', G', u₁', hI', hmu', hc', hR', hr', ?_, hPK, ?_⟩
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨l₂, rfl, hp₂, -⟩
    · simpa using TPath.one hadj
    · simp only [List.tail_cons] at hu₁'l hrest ⊢
      exact .cons hadj (hp₂.transfer (fun q hq => by
        obtain ⟨h1, h2, h3⟩ := hrest q hq
        exact hok'.mem_of h1 h2 h3) hm) hu₁'l
  · intro q hq
    rcases hok'.mem hq with rfl | rfl | ⟨hq, -, -⟩
    · rcases hw with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨u₀, h01, h⟩
      · exact ⟨u₁, h11, h⟩
    · rcases hw with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨u₁, h11, h⟩
      · exact ⟨u₀, h01, h⟩
    · exact ⟨q, hq, rfl⟩

theorem TPath.two_le_length {S : Finset (Eqn n)} {ok : Fin n → Prop} {a c : Eqn n}
    {l : List (Eqn n)} (h : TPath S ok a c l) : 2 ≤ l.length := by
  cases h with
  | one _ => simp
  | cons _ hp _ =>
    have := List.length_pos_of_mem hp.head_mem
    simp only [List.length_cons]
    omega

theorem length_cons_tail {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    (a :: l.tail).length = l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp

theorem two_le_inter_of {A B : Finset (Fin n)} {x v : Fin n} (hxv : x ≠ v) (hxA : x ∈ A)
    (hxB : x ∈ B) (hvA : v ∈ A) (hvB : v ∈ B) : 2 ≤ (A ∩ B).card := by
  have hsub : ({x, v} : Finset (Fin n)) ⊆ A ∩ B := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_inter.mpr ⟨hxA, hxB⟩
    · exact mem_inter.mpr ⟨hvA, hvB⟩
  have := card_le_card hsub
  rwa [card_pair hxv] at this

theorem card_pool {A B : Finset (Fin n)} {x : Fin n} (hI : A ∩ B = {x}) :
    (A ∆ B).card + 2 = A.card + B.card := by
  have := card_symmDiff_add A B
  rw [hI, card_singleton] at this
  omega

theorem notMem_pool_of {A B : Finset (Fin n)} {x : Fin n} (hI : A ∩ B = {x}) : x ∉ A ∆ B := by
  have : x ∈ A ∩ B := by rw [hI]; exact mem_singleton_self x
  rw [mem_symmDiff]
  have := mem_inter.mp this
  tauto

theorem mem_pool_right {A B : Finset (Fin n)} {x y : Fin n} (hI : A ∩ B = {x}) (hy : y ∈ B)
    (hyx : y ≠ x) : y ∈ A ∆ B := by
  refine mem_symmDiff.mpr (Or.inr ⟨hy, fun hA => hyx ?_⟩)
  have : y ∈ A ∩ B := mem_inter.mpr ⟨hA, hy⟩
  rw [hI] at this
  exact mem_singleton.mp this

/-- The widths after a slide whose new second equation is `{x} ∪ K`. -/
theorem slide_widths {A B K : Finset (Fin n)} {x : Fin n} (hI : A ∩ B = {x}) (hK : K ⊆ A ∆ B) :
    (insert x ((A ∆ B) \ K)).card + K.card = A.card + B.card - 1 ∧
      (insert x K).card = K.card + 1 := by
  have hx := notMem_pool_of hI
  have h1 := card_pool hI
  have h2 := card_sdiff_add_card_eq_card hK
  rw [card_insert_of_notMem (fun h => hx (mem_sdiff.mp h).1),
    card_insert_of_notMem (fun h => hx (hK h))]
  omega

/-- **Token witness ⇒ progress.** -/
theorem tok_prog {base : Finset (Pattern n)} :
    ∀ (L : ℕ) {S : Finset (Eqn n)} {G : Finset (Pattern n)} {B : ℕ} {v : Fin n}
      {u₀ f : Eqn n} {l : List (Eqn n)}, l.length ≤ L → Inv S → (∀ q ∈ S, 3 ≤ q.1.card) →
      Rep G S → Run base G B → TPath S (· ≠ v) u₀ f l → v ∈ u₀.1 → v ∈ f.1 →
      Prog base S (B + 4128 * l.length) := by
  intro L
  induction L with
  | zero =>
    intro S G B v u₀ f l hL _ _ _ _ hp _ _
    have := hp.two_le_length
    omega
  | succ L ih =>
    intro S G B v u₀ f l hL hS h3 hR hr hp hv0 hvf
    cases hp with
    | one hab =>
      obtain ⟨h0, h1, hne, x, hxv, -, hx0, hx1⟩ := hab
      exact (merge_two_prog hS hR hr h0 h1 hne (two_le_inter_of hxv hx0 hx1 hv0 hvf)).mono
        (by simp)
    | @cons _ u₁ _ l' hab hp' hu₀ =>
      obtain ⟨h0, h1, hne, x₁, hxv, hx₁, hx0, hx1⟩ := hab
      by_cases hI2 : 2 ≤ (u₀.1 ∩ u₁.1).card
      · exact (merge_two_prog hS hR hr h0 h1 hne hI2).mono (by simp; omega)
      have hI := inter_eq_singleton hx0 hx1 hI2
      have hvu₁ : v ∉ u₁.1 := fun h => by
        have : v ∈ u₀.1 ∩ u₁.1 := mem_inter.mpr ⟨hv0, h⟩
        rw [hI] at this
        exact hxv (mem_singleton.mp this).symm
      have hvP : v ∈ u₀.1 ∆ u₁.1 := mem_symmDiff.mpr (Or.inl ⟨hv0, hvu₁⟩)
      have hw0 := h3 u₀ h0
      have hw1 := h3 u₁ h1
      have hW0 := hS.wide u₀ h0
      have hW1 := hS.wide u₁ h1
      obtain ⟨S', G', u₁', hI', hmu', hc', hR', hr', hp'', hv', hwid⟩ :=
        slide_step hS hR hr h0 h1 hne hx₁ hx0 hx1 hI hp' hu₀ (fun q => v ∈ q)
          (fun x₂ hx₂v hx₂1 hx₂ne => by
            have hx₂P := mem_pool_right hI hx₂1 hx₂ne
            have hc := card_pool hI
            have hcd : u₁.1.card - 3 ≤ ((u₀.1 ∆ u₁.1) \ {v, x₂}).card := by
              have := card_sdiff_add_card_eq_card (s := ({v, x₂} : Finset (Fin n)))
                (t := u₀.1 ∆ u₁.1) (by
                  intro y hy
                  simp only [mem_insert, mem_singleton] at hy
                  rcases hy with rfl | rfl
                  · exact hvP
                  · exact hx₂P)
              rw [card_pair (Ne.symm hx₂v)] at this
              omega
            obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq hcd
            have hvR : v ∉ R := fun h => (mem_sdiff.mp (hR h)).2 (by simp)
            have hx₂R : x₂ ∉ R := fun h => (mem_sdiff.mp (hR h)).2 (by simp)
            refine ⟨insert v (insert x₂ R), ?_, mem_insert_of_mem (mem_insert_self _ _), ?_, ?_,
              mem_insert_of_mem (mem_insert_self _ _)⟩
            · intro y hy
              simp only [mem_insert] at hy
              rcases hy with rfl | rfl | hy
              · exact hvP
              · exact hx₂P
              · exact (mem_sdiff.mp (hR hy)).1
            · rw [card_insert_of_notMem (by simp [Ne.symm hx₂v, hvR]),
                card_insert_of_notMem hx₂R]
              omega
            · have hK : insert v (insert x₂ R) ⊆ u₀.1 ∆ u₁.1 := by
                intro y hy
                simp only [mem_insert] at hy
                rcases hy with rfl | rfl | hy
                · exact hvP
                · exact hx₂P
                · exact (mem_sdiff.mp (hR hy)).1
              have hkc : (insert v (insert x₂ R)).card = R.card + 2 := by
                rw [card_insert_of_notMem (by simp [Ne.symm hx₂v, hvR]),
                  card_insert_of_notMem hx₂R]
              obtain ⟨hw1', hw2'⟩ := slide_widths hI hK
              left
              constructor <;> omega)
      have h3' : ∀ q ∈ S', 3 ≤ q.1.card := fun q hq => by
        obtain ⟨r, hr, he⟩ := hwid q hq
        rw [he]
        exact h3 r hr
      have hlen : (u₁' :: l'.tail).length = l'.length :=
        length_cons_tail _ (List.ne_nil_of_mem hp'.head_mem)
      have := ih (by rw [hlen]; simp only [List.length_cons] at hL; omega) hI' h3' hR' hr' hp''
        hv' hvf
      rw [hlen] at this
      exact (this.of_same hmu' hc').mono (by simp; omega)

/-- **Width-3 witness ⇒ progress.** -/
theorem w3_prog {base : Finset (Pattern n)} :
    ∀ (L : ℕ) {S : Finset (Eqn n)} {G : Finset (Pattern n)} {B : ℕ}
      {u₀ f : Eqn n} {l : List (Eqn n)}, l.length ≤ L → Inv S → (∀ q ∈ S, 3 ≤ q.1.card) →
      Rep G S → Run base G B → TPath S (fun _ => True) u₀ f l → u₀.1.card = 3 →
      f.1.card = 3 → Prog base S (B + 4128 * l.length) := by
  intro L
  induction L with
  | zero =>
    intro S G B u₀ f l hL _ _ _ _ hp _ _
    have := hp.two_le_length
    omega
  | succ L ih =>
    intro S G B u₀ f l hL hS h3 hR hr hp hw0 hwf
    cases hp with
    | one hab =>
      obtain ⟨h0, h1, hne, x, -, -, hx0, hx1⟩ := hab
      have h1' := card_inter_union (A := u₀.1) (B := f.1)
      have h3' := card_symmDiff_add u₀.1 f.1
      have hpos : 0 < (u₀.1 ∩ f.1).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx0, hx1⟩⟩
      exact (merge_prog hS hR hr h0 h1 hne (card_pos.mp hpos) (by omega) (by omega)).mono
        (by simp)
    | @cons _ u₁ _ l' hab hp' hu₀ =>
      obtain ⟨h0, h1, hne, x₁, -, hx₁, hx0, hx1⟩ := hab
      by_cases hI2 : 2 ≤ (u₀.1 ∩ u₁.1).card
      · exact (merge_two_prog hS hR hr h0 h1 hne hI2).mono (by simp; omega)
      have hI := inter_eq_singleton hx0 hx1 hI2
      have hw1 := h3 u₁ h1
      have hW1 := hS.wide u₁ h1
      by_cases h13 : u₁.1.card = 3
      · have h1' := card_inter_union (A := u₀.1) (B := u₁.1)
        have h3' := card_symmDiff_add u₀.1 u₁.1
        rw [hI, card_singleton] at h1' h3'
        exact (merge_prog hS hR hr h0 h1 hne ⟨x₁, by rw [hI]; exact mem_singleton_self _⟩
          (by omega) (by omega)).mono (by simp; omega)
      have h14 : u₁.1.card = 4 := by omega
      obtain ⟨S', G', u₁', hI', hmu', hc', hR', hr', hp'', hv', hwid⟩ :=
        slide_step hS hR hr h0 h1 hne hx₁ hx0 hx1 hI hp' hu₀ (fun q => q.card = 3)
          (fun x₂ _ hx₂1 hx₂ne => by
            have hx₂P := mem_pool_right hI hx₂1 hx₂ne
            have hc := card_pool hI
            have hcd : 1 ≤ ((u₀.1 ∆ u₁.1) \ {x₂}).card := by
              have := card_sdiff_add_card_eq_card (s := ({x₂} : Finset (Fin n)))
                (t := u₀.1 ∆ u₁.1) (singleton_subset_iff.mpr hx₂P)
              rw [card_singleton] at this
              omega
            obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq hcd
            have hx₂R : x₂ ∉ R := fun h => (mem_sdiff.mp (hR h)).2 (by simp)
            have hK : insert x₂ R ⊆ u₀.1 ∆ u₁.1 := by
              intro y hy
              rcases mem_insert.mp hy with rfl | hy
              · exact hx₂P
              · exact (mem_sdiff.mp (hR hy)).1
            have hkc : (insert x₂ R).card = 2 := by
              rw [card_insert_of_notMem hx₂R]
              omega
            obtain ⟨hw1', hw2'⟩ := slide_widths hI hK
            refine ⟨insert x₂ R, hK, mem_insert_self _ _, by omega, Or.inr ⟨by omega, by omega⟩,
              by omega⟩)
      have h3' : ∀ q ∈ S', 3 ≤ q.1.card := fun q hq => by
        obtain ⟨r, hr, he⟩ := hwid q hq
        rw [he]
        exact h3 r hr
      have hlen : (u₁' :: l'.tail).length = l'.length :=
        length_cons_tail _ (List.ne_nil_of_mem hp'.head_mem)
      have := ih (by rw [hlen]; simp only [List.length_cons] at hL; omega) hI' h3' hR' hr' hp''
        hv' hwf
      rw [hlen] at this
      exact (this.of_same hmu' hc').mono (by simp; omega)

end XorTight

end Redundancy
