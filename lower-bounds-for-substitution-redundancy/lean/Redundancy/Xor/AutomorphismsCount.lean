import Redundancy.Xor.AutomorphismTools

/-!
# Large automorphisms are rare

The first moment of large automorphisms of the kept 3-XOR system: few samples have an automorphism
moving many variables. Used for Theorem 1.
-/

/-! ## Large automorphisms are rare

Fix a permutation `π` of the `n = 3N` variables with support `S`, `s = |S|`,
and a sample `ω` with at most `L` deletions on which `π` is an automorphism of the kept system
(`AutKept ω π`: every kept position is sent by `π` onto a kept position).

* **The split** (`exists_autSplit`). Let `K'` be the kept positions meeting `S`; there are at
  least `2s − L` of them (each variable lies in six positions, each position has three variables:
  `two_mul_card_le_meeting`). `π` induces an injection `ψ` of `K'` into itself (kept positions
  have distinct variable sets, by local sparsity). Its fixed points `I` are `π`-invariant triples;
  on the rest `X`, `ψ` has no fixed point, so a largest `R ⊆ X` with `R ∩ ψ(R) = ∅` has
  `|X| ≤ 3|R|`. Hence `2s ≤ |I| + 3|R| + L`.
* **The code** (`codeEx`). Record the `a = |R|` pairs `(r, ψ r)`, the `b = |I|` invariant
  positions, the ordered variables of each `r` (a triple meeting `S`: `≤ 3 s n²` choices, `triS`)
  and of each invariant position (a triple holding some `x ∈ S` and `π x`: `≤ 9 s n` choices,
  `triI`), and for each `r` how the corners of `ψ r` read `π` of the corners of `r` (`27`
  choices). A valid code pins the variables of `2a + b` distinct positions, so it holds with
  probability `≤ (3/n)^{3(2a+b)}` (`card_codeEx_mul_le`).
* **The weight** (`code_weight_le`). With `C(36N², a) ≤ (4n²)^a / a!` and `C(6N, b) ≤ (2n)^b / b!`,
  a pair costs `236196 s / n²` and an invariant position `486 s / n`; the factorials turn this
  into `e^{236682 s} n^{-(2a+b)}`. And `2a + b ≥ s + ⌊s/4⌋` as soon as `s ≥ 8L`.
* **One permutation** (`card_autBadPi_le`): at most `(6N+1)^2 (n!)^6 e^{C s} / n^{s + ⌊s/4⌋}`
  samples, with `C = asymC = 236682`.
* **All permutations** (`card_autBad_le`). At most `C(n,s) s! ≤ n^s` permutations have support
  of size `s`, so for `n ≥ e^{8C}` the samples with at most `L` deletions carrying an
  automorphism of support larger than `s₁ ≥ 8L` number at most
  `(n!)^6 (6N+1)^2 (n+1) e^{6C} e^{-(s₁+1)}`. -/

namespace Redundancy

namespace RandomXor

open Finset

variable {N : ℕ}

/-! ### Automorphisms of the kept system and the split -/

/-- **`π` is an automorphism of the kept system**: every kept position is sent onto a kept
position. -/
def AutKept (ω : Sample N) (π : Equiv.Perm (Fin (N * 3))) : Prop :=
  ∀ k, k ∉ deleted (rv ω) → ∃ k', k' ∉ deleted (rv ω) ∧ rv ω k' = (rv ω k).image π

/-- Kept positions have distinct variable sets. -/
theorem rv_inj_kept (ω : Sample N) {k k' : Pos N} (hk : k ∉ deleted (rv ω))
    (hk' : k' ∉ deleted (rv ω)) (h : rv ω k = rv ω k') : k = k' := by
  classical
  by_contra hne
  refine not_short_of_disjoint (V := rv ω) (E := {k, k'}) ?_ ⟨by simp, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hk
    · rw [mem_singleton.mp hj]; exact hk'
  · rw [card_pair hne]; norm_num
  · rw [card_pair hne, biUnion_insert, singleton_biUnion, h, union_self, card_rv]; norm_num

/-- **Each variable is in six positions**, so the positions meet `S` in `6 |S|` corners. -/
theorem sum_card_rv_inter (ω : Sample N) (S : Finset (Fin (N * 3))) :
    ∑ k : Pos N, (rv ω k ∩ S).card = 6 * S.card := by
  classical
  have h1 : ∀ k : Pos N, (rv ω k ∩ S).card = ∑ x ∈ S, if x ∈ rv ω k then 1 else 0 := by
    intro k
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ x ∈ S, (∑ k : Pos N, if x ∈ rv ω k then 1 else 0) = 6 := by
    intro x _
    rw [sum_boole, Nat.cast_id]
    exact card_readers ω x
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- **At least `2 |S|` positions meet `S`.** -/
theorem two_mul_card_le_meeting (ω : Sample N) (S : Finset (Fin (N * 3))) :
    2 * S.card ≤ (univ.filter fun k : Pos N => (rv ω k ∩ S).Nonempty).card := by
  classical
  have h := sum_card_rv_inter ω S
  have h2 : ∑ k : Pos N, (rv ω k ∩ S).card ≤
      ∑ k : Pos N, if (rv ω k ∩ S).Nonempty then 3 else 0 := by
    refine sum_le_sum fun k _ => ?_
    split_ifs with hk
    · exact (card_le_card inter_subset_left).trans (card_rv ω k).le
    · rw [not_nonempty_iff_eq_empty.mp hk, card_empty]
  rw [← sum_filter, sum_const, smul_eq_mul] at h2
  omega

/-- **The split of the kept positions meeting the support.** -/
theorem exists_autSplit {ω : Sample N} {π : Equiv.Perm (Fin (N * 3))} {L : ℕ}
    (hdel : (deleted (rv ω)).card ≤ L) (hA : AutKept ω π) :
    ∃ (R I : Finset (Pos N)) (ψ : Pos N → Pos N),
      (∀ r ∈ R, (rv ω r ∩ π.support).Nonempty ∧ rv ω (ψ r) = (rv ω r).image π) ∧
      (∀ k ∈ I, (rv ω k ∩ π.support).Nonempty ∧ (rv ω k).image π = rv ω k) ∧
      Set.InjOn ψ R ∧ Disjoint R (R.image ψ) ∧ Disjoint I R ∧ Disjoint I (R.image ψ) ∧
      2 * π.support.card ≤ I.card + 3 * R.card + L := by
  classical
  set S := π.support
  let ψ : Pos N → Pos N := fun k => if h : k ∉ deleted (rv ω) then (hA k h).choose else k
  have hψ : ∀ k, k ∉ deleted (rv ω) →
      ψ k ∉ deleted (rv ω) ∧ rv ω (ψ k) = (rv ω k).image π := by
    intro k hk
    simp only [ψ, dif_pos hk]
    exact (hA k hk).choose_spec
  set K := univ.filter fun k : Pos N => k ∉ deleted (rv ω) ∧ (rv ω k ∩ S).Nonempty with hKdef
  have hKψ : ∀ k ∈ K, ψ k ∈ K := by
    intro k hk
    obtain ⟨hk1, x, hx⟩ := (mem_filter.mp hk).2
    obtain ⟨h1, h2⟩ := hψ k hk1
    refine mem_filter.mpr ⟨mem_univ _, h1, π x, ?_⟩
    rw [h2, mem_inter]
    exact ⟨mem_image_of_mem π (mem_inter.mp hx).1,
      Equiv.Perm.apply_mem_support.mpr (mem_inter.mp hx).2⟩
  have hinj : Set.InjOn ψ K := by
    intro k hk k' hk' h
    have hk1 := (mem_filter.mp hk).2.1
    have hk1' := (mem_filter.mp hk').2.1
    have e : (rv ω k).image π = (rv ω k').image π := by
      rw [← (hψ k hk1).2, ← (hψ k' hk1').2, h]
    exact rv_inj_kept ω hk1 hk1' (image_injective π.injective e)
  set I := K.filter fun k => ψ k = k with hIdef
  set X := K.filter fun k => ¬ ψ k = k with hXdef
  have hXK : X ⊆ K := filter_subset _ _
  obtain ⟨R, hRX, hRd, hX⟩ := exists_disjoint_image X ψ (hinj.mono (by simpa using hXK))
    (fun x hx => (mem_filter.mp hx).2)
  refine ⟨R, I, ψ, fun r hr => ?_, fun k hk => ?_, hinj.mono ?_, hRd, ?_, ?_, ?_⟩
  · have hrK := hXK (hRX hr)
    exact ⟨(mem_filter.mp hrK).2.2, (hψ r (mem_filter.mp hrK).2.1).2⟩
  · obtain ⟨hkK, hfix⟩ := mem_filter.mp hk
    refine ⟨(mem_filter.mp hkK).2.2, ?_⟩
    rw [← (hψ k (mem_filter.mp hkK).2.1).2, hfix]
  · intro x hx; exact hXK (hRX hx)
  · rw [disjoint_left]
    intro k hkI hkR
    exact (mem_filter.mp (hRX hkR)).2 (mem_filter.mp hkI).2
  · rw [disjoint_left]
    intro k hkI hkR
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hkR
    have hrK := hXK (hRX hr)
    have hfix : ψ (ψ r) = ψ r := (mem_filter.mp hkI).2
    exact (mem_filter.mp (hRX hr)).2 (hinj (hKψ r hrK) hrK hfix)
  · have hsplit := card_filter_add_card_filter_not (s := K) (fun k => ψ k = k)
    have hmeet : (univ.filter fun k : Pos N => (rv ω k ∩ S).Nonempty) ⊆ K ∪ deleted (rv ω) := by
      intro k hk
      by_cases hd : k ∈ deleted (rv ω)
      · exact mem_union_right _ hd
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hd, (mem_filter.mp hk).2⟩)
    have h1 := (card_le_card hmeet).trans (card_union_le _ _)
    have h2 := two_mul_card_le_meeting ω S
    have h3 : I.card + X.card = K.card := hsplit
    omega

/-! ### Codes -/

section Codes

variable (π : Equiv.Perm (Fin (N * 3)))

/-- Ordered triples with a corner in `S`. -/
def triS (S : Finset (Fin (N * 3))) : Finset (Fin 3 → Fin (N * 3)) :=
  univ.filter fun g => ∃ c, g c ∈ S

/-- Ordered triples holding some `x` of the support of `π` and `π x`. -/
def triI : Finset (Fin 3 → Fin (N * 3)) :=
  univ.filter fun g => ∃ c c', c ≠ c' ∧ g c ∈ π.support ∧ g c' = π (g c)

theorem card_triS_le (S : Finset (Fin (N * 3))) :
    (triS S).card ≤ 3 * (S.card * (N * 3) ^ 2) := by
  classical
  have hsub : triS S ⊆ (univ : Finset (Fin 3)).biUnion fun c =>
      Fintype.piFinset fun d => if d = c then S else (univ : Finset (Fin (N * 3))) := by
    intro g hg
    obtain ⟨c, hc⟩ := (mem_filter.mp hg).2
    refine mem_biUnion.mpr ⟨c, mem_univ _, Fintype.mem_piFinset.mpr fun d => ?_⟩
    split_ifs with h
    · rw [h]; exact hc
    · exact mem_univ _
  have hc : ∀ c : Fin 3, (Fintype.piFinset fun d =>
      if d = c then S else (univ : Finset (Fin (N * 3)))).card = S.card * (N * 3) ^ 2 := by
    intro c
    rw [Fintype.card_piFinset, Fin.prod_univ_three]
    fin_cases c <;> simp <;> ring
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun c _ => hc c, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem card_triI_le : (triI π).card ≤ 9 * (π.support.card * (N * 3)) := by
  classical
  let F : (Fin 3 × Fin 3) × Fin (N * 3) × Fin (N * 3) → Fin 3 → Fin (N * 3) :=
    fun q d => if d = q.1.1 then q.2.1 else if d = q.1.2 then π q.2.1 else q.2.2
  have hsub : triI π ⊆ ((univ : Finset (Fin 3 × Fin 3)) ×ˢ (π.support ×ˢ
      (univ : Finset (Fin (N * 3))))).image F := by
    intro g hg
    obtain ⟨c, c', hcc, hS, hπ⟩ := (mem_filter.mp hg).2
    have hd : ∀ c c' : Fin 3, c ≠ c' → ∃ d, d ≠ c ∧ d ≠ c' := by decide
    obtain ⟨d₀, h1, h2⟩ := hd c c' hcc
    have key : ∀ c c' d₀ d : Fin 3, c ≠ c' → d₀ ≠ c → d₀ ≠ c' → d ≠ c → d ≠ c' → d = d₀ := by
      decide
    refine mem_image.mpr ⟨((c, c'), g c, g d₀), mem_product.mpr ⟨mem_univ _,
      mem_product.mpr ⟨hS, mem_univ _⟩⟩, funext fun d => ?_⟩
    simp only [F]
    split_ifs with e1 e2
    · rw [e1]
    · rw [e2, hπ]
    · rw [key c c' d₀ d hcc h1 h2 e1 e2]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- The samples matching a code: the pairs `(r, r')` of `P` read `g r` at `r` and `π ∘ g r ∘ τ r`
at `r'`, and the positions of `I` read `g`. -/
def codeEx (P : Finset (Pos N × Pos N)) (I : Finset (Pos N)) (g : Pos N → Fin 3 → Fin (N * 3))
    (τ : Pos N → Fin 3 → Fin 3) : Finset (Sample N) :=
  univ.filter fun ω => (∀ p ∈ P, (∀ c, sw ω p.1 c = g p.1 c) ∧
    ∀ c, sw ω p.2 c = π (g p.1 (τ p.1 c))) ∧ ∀ k ∈ I, ∀ c, sw ω k c = g k c

/-- A code is valid when its `2a + b` positions are distinct. -/
def ValidCode (a b : ℕ) (P : Finset (Pos N × Pos N)) (I : Finset (Pos N)) : Prop :=
  (P.image Prod.fst).card = a ∧ (P.image Prod.snd).card = a ∧
    Disjoint (P.image Prod.fst) (P.image Prod.snd) ∧
    Disjoint I (P.image Prod.fst ∪ P.image Prod.snd) ∧ I.card = b

/-- **A valid code pins `2a + b` positions.** -/
theorem card_codeEx_mul_le {a b : ℕ} {P : Finset (Pos N × Pos N)} {I : Finset (Pos N)}
    (hv : ValidCode a b P I) (g : Pos N → Fin 3 → Fin (N * 3)) (τ : Pos N → Fin 3 → Fin 3) :
    (codeEx π P I g τ).card * (N * 3) ^ (3 * (2 * a + b)) ≤
      3 ^ (3 * (2 * a + b)) * (N * 3).factorial ^ 6 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  rcases (codeEx π P I g τ).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
  · rw [he, card_empty, zero_mul]; exact Nat.zero_le _
  set Z := (P.image Prod.fst ∪ P.image Prod.snd) ∪ I
  have hZ : Z.card = 2 * a + b := by
    rw [card_union_of_disjoint h4.symm, card_union_of_disjoint h3, h1, h2, h5]; ring
  have h0 := (mem_filter.mp hω₀).2
  have hsub : codeEx π P I g τ ⊆ agreePos Z ω₀ := by
    intro ω hω
    have h := (mem_filter.mp hω).2
    refine mem_filter.mpr ⟨mem_univ _, fun k hk c => ?_⟩
    rcases mem_union.mp hk with hk | hk
    · rcases mem_union.mp hk with hk | hk
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
        rw [(h.1 p hp).1 c, (h0.1 p hp).1 c]
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
        rw [(h.1 p hp).2 c, (h0.1 p hp).2 c]
    · rw [h.2 k hk c, h0.2 k hk c]
  have := card_agreePos_mul_le Z ω₀
  rw [hZ] at this
  exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans this

/-- The candidate variable assignments of a code. -/
def gSet (j₀ : Fin (N * 3)) (P : Finset (Pos N × Pos N)) (I : Finset (Pos N)) :
    Finset (Pos N → Fin 3 → Fin (N * 3)) :=
  Fintype.piFinset fun k => if k ∈ P.image Prod.fst then triS π.support else
    if k ∈ I then triI π else {fun _ => j₀}

/-- The candidate corner maps of a code. -/
def tSet (P : Finset (Pos N × Pos N)) : Finset (Pos N → Fin 3 → Fin 3) :=
  Fintype.piFinset fun k => if k ∈ P.image Prod.fst then univ else {fun c => c}

omit π in
theorem prod_ite_two {α : Type*} [Fintype α] [DecidableEq α] (F I : Finset α)
    (hFI : Disjoint I F) (A B : ℕ) :
    ∏ x, (if x ∈ F then A else if x ∈ I then B else 1) = A ^ F.card * B ^ I.card := by
  classical
  rw [← prod_subset (subset_univ (F ∪ I)) (fun x _ hx => by
    simp only [mem_union, not_or] at hx; simp [hx.1, hx.2]), prod_union (disjoint_comm.mp hFI)]
  rw [prod_congr rfl (fun x hx => if_pos hx), prod_const,
    prod_congr rfl (fun x hx => by rw [if_neg (disjoint_left.mp hFI hx), if_pos hx]), prod_const]

theorem card_gSet_le (j₀ : Fin (N * 3)) {a b : ℕ} {P : Finset (Pos N × Pos N)}
    {I : Finset (Pos N)} (hv : ValidCode a b P I) :
    (gSet π j₀ P I).card ≤ (3 * (π.support.card * (N * 3) ^ 2)) ^ a *
      (9 * (π.support.card * (N * 3))) ^ b := by
  classical
  obtain ⟨h1, -, -, h4, h5⟩ := hv
  rw [gSet, Fintype.card_piFinset]
  have hFI : Disjoint I (P.image Prod.fst) := disjoint_of_subset_right subset_union_left h4
  calc ∏ k, (if k ∈ P.image Prod.fst then triS π.support else
        if k ∈ I then triI π else {fun _ => j₀}).card
      ≤ ∏ k, (if k ∈ P.image Prod.fst then 3 * (π.support.card * (N * 3) ^ 2) else
          if k ∈ I then 9 * (π.support.card * (N * 3)) else 1) := by
        refine prod_le_prod' fun k _ => ?_
        split_ifs
        · exact card_triS_le _
        · exact card_triI_le π
        · simp
    _ = _ := by rw [prod_ite_two _ _ hFI, h1, h5]

theorem card_tSet {a : ℕ} {P : Finset (Pos N × Pos N)} (h1 : (P.image Prod.fst).card = a) :
    (tSet P).card = 27 ^ a := by
  classical
  rw [tSet, Fintype.card_piFinset]
  have : ∀ k : Pos N, (if k ∈ P.image Prod.fst then (univ : Finset (Fin 3 → Fin 3)) else
      {fun c => c}).card = if k ∈ P.image Prod.fst then 27 else if k ∈ (∅ : Finset (Pos N))
        then 1 else 1 := by
    intro k
    split_ifs with h1 h2
    · rw [card_univ]; simp
    · exact absurd h2 (notMem_empty _)
    · exact card_singleton _
  rw [prod_congr rfl fun k _ => this k, prod_ite_two _ _ (disjoint_empty_left _), h1]
  simp

end Codes

/-! ### The weight of a code -/

/-- The constant of the count: `236196 + 486`. -/
def asymC : ℕ := 236682

/-- **The weight of the codes with `a` pairs and `b` invariant positions.** -/
theorem code_weight_le {a b s : ℕ} (hN : 0 < N) :
    ((36 * N ^ 2).choose a : ℝ) * ((6 * N).choose b : ℝ) *
        ((3 * (s * (N * 3) ^ 2)) ^ a * (9 * (s * (N * 3))) ^ b : ℕ) * (27 ^ a : ℕ) *
        ((3 : ℝ) ^ (3 * (2 * a + b)) / ((N * 3 : ℕ) : ℝ) ^ (3 * (2 * a + b))) ≤
      Real.exp (asymC * s) / ((N * 3 : ℕ) : ℝ) ^ (2 * a + b) := by
  set n : ℝ := ((N * 3 : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast (by omega : 0 < N * 3)
  have hc1 : ((36 * N ^ 2).choose a : ℝ) ≤ (4 * n ^ 2) ^ a / a.factorial := by
    have := Nat.choose_le_pow_div (α := ℝ) a (36 * N ^ 2)
    have e : (((36 * N ^ 2 : ℕ) : ℝ)) = 4 * n ^ 2 := by rw [hn]; push_cast; ring
    rwa [e] at this
  have hc2 : ((6 * N).choose b : ℝ) ≤ (2 * n) ^ b / b.factorial := by
    have := Nat.choose_le_pow_div (α := ℝ) b (6 * N)
    have e : (((6 * N : ℕ) : ℝ)) = 2 * n := by rw [hn]; push_cast; ring
    rwa [e] at this
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he1 := Real.pow_div_factorial_le_exp (x := 236196 * (s : ℝ)) (by positivity) a
  have he2 := Real.pow_div_factorial_le_exp (x := 486 * (s : ℝ)) (by positivity) b
  have hfa : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hfb : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hq : (0 : ℝ) < n ^ (3 * (2 * a + b)) := by positivity
  have key : (4 * n ^ 2) ^ a / a.factorial * ((2 * n) ^ b / b.factorial) *
      (((3 * (s * n ^ 2)) ^ a * (9 * (s * n)) ^ b) * 27 ^ a) *
        ((3 : ℝ) ^ (3 * (2 * a + b)) / n ^ (3 * (2 * a + b))) =
      ((236196 * (s : ℝ)) ^ a / a.factorial) * ((486 * (s : ℝ)) ^ b / b.factorial) /
        n ^ (2 * a + b) := by
    have e1 : ((236196 : ℝ) * s) ^ a = 3 ^ (7 * a) * 4 ^ a * 27 ^ a * (s : ℝ) ^ a := by
      rw [mul_pow, show (236196 : ℝ) = 3 ^ 7 * 4 * 27 by norm_num, mul_pow, mul_pow, ← pow_mul]
    have e2 : ((486 : ℝ) * s) ^ b = 2 ^ b * 3 ^ (3 * b) * 9 ^ b * (s : ℝ) ^ b := by
      rw [mul_pow, show (486 : ℝ) = 2 * 3 ^ 3 * 9 by norm_num, mul_pow, mul_pow, ← pow_mul]
    rw [e1, e2]
    field_simp
    ring
  have hexp : Real.exp (asymC * s) = Real.exp (236196 * s) * Real.exp (486 * s) := by
    rw [← Real.exp_add]; unfold asymC; push_cast; ring_nf
  calc ((36 * N ^ 2).choose a : ℝ) * ((6 * N).choose b : ℝ) *
        ((3 * (s * (N * 3) ^ 2)) ^ a * (9 * (s * (N * 3))) ^ b : ℕ) * (27 ^ a : ℕ) *
        ((3 : ℝ) ^ (3 * (2 * a + b)) / n ^ (3 * (2 * a + b)))
      = ((36 * N ^ 2).choose a : ℝ) * ((6 * N).choose b : ℝ) *
        (((3 * (s * n ^ 2)) ^ a * (9 * (s * n)) ^ b) * 27 ^ a) *
        ((3 : ℝ) ^ (3 * (2 * a + b)) / n ^ (3 * (2 * a + b))) := by
          rw [hn]; push_cast; ring
    _ ≤ (4 * n ^ 2) ^ a / a.factorial * ((2 * n) ^ b / b.factorial) *
        (((3 * (s * n ^ 2)) ^ a * (9 * (s * n)) ^ b) * 27 ^ a) *
        ((3 : ℝ) ^ (3 * (2 * a + b)) / n ^ (3 * (2 * a + b))) := by
          gcongr
    _ = ((236196 * (s : ℝ)) ^ a / a.factorial) * ((486 * (s : ℝ)) ^ b / b.factorial) /
        n ^ (2 * a + b) := key
    _ ≤ Real.exp (236196 * s) * Real.exp (486 * s) / n ^ (2 * a + b) := by
          gcongr
    _ = Real.exp (asymC * s) / n ^ (2 * a + b) := by rw [hexp]

/-! ### One permutation -/

open Classical in
/-- The samples with at most `L` deletions on which `π` is an automorphism of the kept system. -/
noncomputable def autBadPi (L : ℕ) (π : Equiv.Perm (Fin (N * 3))) : Finset (Sample N) :=
  univ.filter fun ω => (deleted (rv ω)).card ≤ L ∧ AutKept ω π

theorem card_pos_eq (N : ℕ) : Fintype.card (Pos N) = 6 * N := by simp [Pos]

/-- **One permutation.** -/
theorem card_autBadPi_le (hN : 0 < N) {L : ℕ} (π : Equiv.Perm (Fin (N * 3)))
    (h8 : 8 * L ≤ π.support.card) :
    ((autBadPi L π).card : ℝ) ≤ ((6 * N + 1) ^ 2 : ℝ) * ((N * 3).factorial : ℝ) ^ 6 *
      (Real.exp (asymC * π.support.card) /
        ((N * 3 : ℕ) : ℝ) ^ (π.support.card + π.support.card / 4)) := by
  classical
  set s := π.support.card
  set n : ℝ := ((N * 3 : ℕ) : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast (by omega : 1 ≤ N * 3)
  have j₀ : Fin (N * 3) := ⟨0, by omega⟩
  set F : ℝ := ((N * 3).factorial : ℝ) ^ 6
  set AB := ((range (6 * N + 1)) ×ˢ (range (6 * N + 1))).filter fun ab : ℕ × ℕ =>
    2 * s ≤ ab.2 + 3 * ab.1 + L
  let V : ℕ × ℕ → Finset (Finset (Pos N × Pos N) × Finset (Pos N)) := fun ab =>
    ((univ : Finset (Pos N × Pos N)).powersetCard ab.1 ×ˢ
      (univ : Finset (Pos N)).powersetCard ab.2).filter fun PI => ValidCode ab.1 ab.2 PI.1 PI.2
  have hsub : autBadPi L π ⊆ AB.biUnion fun ab => (V ab).biUnion fun PI =>
      (gSet π j₀ PI.1 PI.2).biUnion fun g => (tSet PI.1).biUnion fun τ =>
        codeEx π PI.1 PI.2 g τ := by
    intro ω hω
    simp only [autBadPi, mem_filter, mem_univ, true_and] at hω
    obtain ⟨hdel, hA⟩ := hω
    obtain ⟨R, I, ψ, hR, hI, hinj, hd1, hd2, hd3, hcount⟩ := exists_autSplit hdel hA
    set P := R.image fun r => (r, ψ r)
    have hPf : P.image Prod.fst = R := by
      rw [image_image]; exact image_id'
    have hPs : P.image Prod.snd = R.image ψ := by rw [image_image]; rfl
    have hRc : R.card ≤ 6 * N := (card_le_univ R).trans (card_pos_eq N).le
    have hIc : I.card ≤ 6 * N := (card_le_univ I).trans (card_pos_eq N).le
    have hv : ValidCode R.card I.card P I := by
      refine ⟨by rw [hPf], by rw [hPs, card_image_of_injOn hinj], by rw [hPf, hPs]; exact hd1,
        ?_, rfl⟩
      rw [hPf, hPs, disjoint_union_right]; exact ⟨hd2, hd3⟩
    have hex : ∀ k ∈ R, ∀ c, ∃ c', sw ω (ψ k) c = π (sw ω k c') := by
      intro k hk c
      have hm : sw ω (ψ k) c ∈ rv ω (ψ k) := mem_rv.mpr ⟨c, rfl⟩
      rw [(hR k hk).2] at hm
      obtain ⟨y, hy, hyc⟩ := mem_image.mp hm
      obtain ⟨c', rfl⟩ := mem_rv.mp hy
      exact ⟨c', hyc.symm⟩
    let g : Pos N → Fin 3 → Fin (N * 3) := fun k =>
      if k ∈ P.image Prod.fst then fun c => sw ω k c else
        if k ∈ I then fun c => sw ω k c else fun _ => j₀
    let τ : Pos N → Fin 3 → Fin 3 := fun k =>
      if hk : k ∈ P.image Prod.fst then fun c => (hex k (hPf ▸ hk) c).choose else fun c => c
    have hg : ∀ k, k ∈ R ∨ k ∈ I → g k = fun c => sw ω k c := by
      intro k hk
      simp only [g]
      split_ifs with h1 h2
      · rfl
      · rfl
      · rw [hPf] at h1; tauto
    refine mem_biUnion.mpr ⟨(R.card, I.card), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by simpa using hcount⟩, ?_⟩
    have hPc : P.card = R.card :=
      card_image_of_injective _ (fun r r' h => (Prod.ext_iff.mp h).1)
    refine mem_biUnion.mpr ⟨(P, I), mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, hPc⟩, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩, hv⟩, ?_⟩
    refine mem_biUnion.mpr ⟨g, Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
    · simp only [g]
      split_ifs with h1 h2
      · rw [hPf] at h1
        obtain ⟨x, hx⟩ := (hR k h1).1
        obtain ⟨c, hc⟩ := mem_rv.mp (mem_inter.mp hx).1
        exact mem_filter.mpr ⟨mem_univ _, c,
            show sw ω k c ∈ _ by rw [hc]; exact (mem_inter.mp hx).2⟩
      · obtain ⟨⟨x, hx⟩, hinv⟩ := hI k h2
        obtain ⟨c, hc⟩ := mem_rv.mp (mem_inter.mp hx).1
        have hxS := (mem_inter.mp hx).2
        have hπx : π x ∈ rv ω k := by rw [← hinv]; exact mem_image_of_mem π (mem_inter.mp hx).1
        obtain ⟨c', hc'⟩ := mem_rv.mp hπx
        refine mem_filter.mpr ⟨mem_univ _, c, c', fun e => ?_,
          show sw ω k c ∈ _ by rw [hc]; exact hxS, show sw ω k c' = π (sw ω k c) by rw [hc, hc']⟩
        rw [e, hc'] at hc
        exact Equiv.Perm.mem_support.mp hxS hc
      · exact mem_singleton_self _
    refine mem_biUnion.mpr ⟨τ, Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
    · simp only [τ]
      split_ifs
      · exact mem_univ _
      · exact mem_singleton_self _
    refine mem_filter.mpr ⟨mem_univ _, fun p hp => ?_, fun k hk c => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      have hrf : r ∈ P.image Prod.fst := hPf ▸ hr
      refine ⟨fun c => by rw [hg r (Or.inl hr)], fun c => ?_⟩
      simp only
      rw [hg r (Or.inl hr)]
      simp only [τ, dif_pos hrf]
      exact (hex r (hPf ▸ hrf) c).choose_spec
    · rw [hg k (Or.inr hk)]
  -- the sum over codes
  have hF : 0 ≤ F := by positivity
  have hnpos : (0 : ℝ) < n := by linarith
  set W : ℕ × ℕ → ℝ := fun ab => F * ((3 : ℝ) ^ (3 * (2 * ab.1 + ab.2)) /
    n ^ (3 * (2 * ab.1 + ab.2))) with hW
  have hcode : ∀ ab ∈ AB, ∀ PI ∈ V ab, ∀ g, ∀ τ,
      ((codeEx π PI.1 PI.2 g τ).card : ℝ) ≤ W ab := by
    intro ab _ PI hPI g τ
    have hv := (mem_filter.mp hPI).2
    have h := card_codeEx_mul_le π hv g τ
    have h' : ((codeEx π PI.1 PI.2 g τ).card : ℝ) * n ^ (3 * (2 * ab.1 + ab.2)) ≤
        (3 : ℝ) ^ (3 * (2 * ab.1 + ab.2)) * F := by
      rw [hn]; simp only [F]; exact_mod_cast h
    simp only [hW]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have hnat : (autBadPi L π).card ≤ ∑ ab ∈ AB, ∑ PI ∈ V ab, ∑ g ∈ gSet π j₀ PI.1 PI.2,
      ∑ τ ∈ tSet PI.1, (codeEx π PI.1 PI.2 g τ).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun ab _ =>
      card_biUnion_le.trans (sum_le_sum fun PI _ => card_biUnion_le.trans
        (sum_le_sum fun g _ => card_biUnion_le))))
  have hreal : ((autBadPi L π).card : ℝ) ≤ ∑ ab ∈ AB, ∑ PI ∈ V ab,
      ∑ g ∈ gSet π j₀ PI.1 PI.2, ∑ τ ∈ tSet PI.1, ((codeEx π PI.1 PI.2 g τ).card : ℝ) := by
    exact_mod_cast hnat
  have hab : ∀ ab ∈ AB, ∑ PI ∈ V ab, ∑ g ∈ gSet π j₀ PI.1 PI.2, ∑ τ ∈ tSet PI.1,
      ((codeEx π PI.1 PI.2 g τ).card : ℝ) ≤
        F * (Real.exp (asymC * s) / n ^ (s + s / 4)) := by
    intro ab hab
    obtain ⟨a, b⟩ := ab
    have hcnt : 2 * s ≤ b + 3 * a + L := (mem_filter.mp hab).2
    set G : ℕ := (3 * (s * (N * 3) ^ 2)) ^ a * (9 * (s * (N * 3))) ^ b
    have step1 : ∀ PI ∈ V (a, b), ∑ g ∈ gSet π j₀ PI.1 PI.2, ∑ τ ∈ tSet PI.1,
        ((codeEx π PI.1 PI.2 g τ).card : ℝ) ≤ (G : ℝ) * (27 ^ a : ℕ) * W (a, b) := by
      intro PI hPI
      have hv := (mem_filter.mp hPI).2
      calc ∑ g ∈ gSet π j₀ PI.1 PI.2, ∑ τ ∈ tSet PI.1, ((codeEx π PI.1 PI.2 g τ).card : ℝ)
          ≤ ∑ g ∈ gSet π j₀ PI.1 PI.2, ∑ τ ∈ tSet PI.1, W (a, b) :=
            sum_le_sum fun g _ => sum_le_sum fun τ _ => hcode (a, b) hab PI hPI g τ
        _ = ((gSet π j₀ PI.1 PI.2).card : ℝ) * ((tSet PI.1).card * W (a, b)) := by
            rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ (G : ℝ) * ((27 ^ a : ℕ) * W (a, b)) := by
            rw [card_tSet hv.1]
            have hW0 : 0 ≤ W (a, b) := by simp only [hW]; positivity
            gcongr
            exact_mod_cast card_gSet_le π j₀ hv
        _ = (G : ℝ) * (27 ^ a : ℕ) * W (a, b) := by ring
    have hV : ((V (a, b)).card : ℝ) ≤ ((36 * N ^ 2).choose a : ℝ) * ((6 * N).choose b : ℝ) := by
      have h : (V (a, b)).card ≤ _ := (card_filter_le _ _).trans (card_product _ _).le
      rw [card_powersetCard, card_powersetCard, card_univ, card_univ, Fintype.card_prod,
        card_pos_eq] at h
      have e : 6 * N * (6 * N) = 36 * N ^ 2 := by ring
      rw [e] at h
      exact_mod_cast h
    have hq : s + s / 4 ≤ 2 * a + b := by omega
    have hw := code_weight_le (a := a) (b := b) (s := s) hN
    have hpow : n ^ (s + s / 4) ≤ n ^ (2 * a + b) := pow_le_pow_right₀ hn1 hq
    have hG0 : (0 : ℝ) ≤ (G : ℝ) * (27 ^ a : ℕ) * W (a, b) := by simp only [hW]; positivity
    calc ∑ PI ∈ V (a, b), ∑ g ∈ gSet π j₀ PI.1 PI.2, ∑ τ ∈ tSet PI.1,
          ((codeEx π PI.1 PI.2 g τ).card : ℝ)
        ≤ ∑ PI ∈ V (a, b), (G : ℝ) * (27 ^ a : ℕ) * W (a, b) := sum_le_sum step1
      _ = ((V (a, b)).card : ℝ) * ((G : ℝ) * (27 ^ a : ℕ) * W (a, b)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (((36 * N ^ 2).choose a : ℝ) * ((6 * N).choose b : ℝ)) *
          ((G : ℝ) * (27 ^ a : ℕ) * W (a, b)) := by gcongr
      _ = F * (((36 * N ^ 2).choose a : ℝ) * ((6 * N).choose b : ℝ) * (G : ℝ) *
          (27 ^ a : ℕ) * ((3 : ℝ) ^ (3 * (2 * a + b)) / n ^ (3 * (2 * a + b)))) := by
          simp only [hW]; ring
      _ ≤ F * (Real.exp (asymC * s) / n ^ (2 * a + b)) := by
          gcongr
      _ ≤ F * (Real.exp (asymC * s) / n ^ (s + s / 4)) := by
          gcongr
  have hABc : (AB.card : ℝ) ≤ ((6 * N + 1) ^ 2 : ℝ) := by
    have h : AB.card ≤ _ := (card_filter_le _ _).trans (card_product _ _).le
    rw [card_range] at h
    have : ((AB.card : ℕ) : ℝ) ≤ (((6 * N + 1) * (6 * N + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  calc ((autBadPi L π).card : ℝ)
      ≤ ∑ ab ∈ AB, F * (Real.exp (asymC * s) / n ^ (s + s / 4)) :=
        hreal.trans (sum_le_sum hab)
    _ = (AB.card : ℝ) * (F * (Real.exp (asymC * s) / n ^ (s + s / 4))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((6 * N + 1) ^ 2 : ℝ) * (F * (Real.exp (asymC * s) / n ^ (s + s / 4))) := by
        gcongr
    _ = _ := by ring

/-! ### All permutations -/

open Classical in
/-- **The seventh bad event**: at most `L` deletions, and an automorphism of the kept system
moving more than `s₁` variables. -/
noncomputable def autBad (N L s₁ : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => (deleted (rv ω)).card ≤ L ∧
    ∃ π : Equiv.Perm (Fin (N * 3)), s₁ < π.support.card ∧ AutKept ω π

/-- At most `m^s` permutations have a support of size `s`. -/
theorem card_support_eq_le (m s : ℕ) :
    (univ.filter fun π : Equiv.Perm (Fin m) => π.support.card = s).card ≤ m ^ s := by
  classical
  have hsub : (univ.filter fun π : Equiv.Perm (Fin m) => π.support.card = s) ⊆
      ((univ : Finset (Fin m)).powersetCard s).biUnion fun S =>
        univ.filter fun π : Equiv.Perm (Fin m) => ∀ x, x ∉ S → π x = x := by
    intro π hπ
    exact mem_biUnion.mpr ⟨π.support, mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hπ).2⟩,
      mem_filter.mpr ⟨mem_univ _, fun x hx => Equiv.Perm.notMem_support.mp hx⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ S ∈ (univ : Finset (Fin m)).powersetCard s,
        (univ.filter fun π : Equiv.Perm (Fin m) => ∀ x, x ∉ S → π x = x).card
      ≤ ∑ S ∈ (univ : Finset (Fin m)).powersetCard s, s.factorial :=
        sum_le_sum fun S hS => by
          have := card_fixing_le_factorial S
          rwa [(mem_powersetCard.mp hS).2] at this
    _ = m.choose s * s.factorial := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    _ = m.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ m ^ s := Nat.descFactorial_le_pow m s

/-- The per-support term: `n^s e^{C s} / n^{s + ⌊s/4⌋} ≤ e^{6C} e^{-(s₁+1)}` once `n ≥ e^{8C}`. -/
theorem support_term_le {n : ℝ} (hn : Real.exp (8 * asymC) ≤ n) {s s₁ : ℕ} (hs : s₁ < s) :
    n ^ s * (Real.exp (asymC * s) / n ^ (s + s / 4)) ≤
      Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1)) := by
  have hn0 : 0 < n := (Real.exp_pos _).trans_le hn
  have hC : (1 : ℝ) ≤ asymC := by unfold asymC; norm_num
  have e1 : n ^ s * (Real.exp (asymC * s) / n ^ (s + s / 4)) =
      Real.exp (asymC * s) / n ^ (s / 4) := by
    rw [pow_add]; field_simp
  have h2 : Real.exp (8 * asymC) ^ (s / 4) ≤ n ^ (s / 4) :=
    pow_le_pow_left₀ (Real.exp_pos _).le hn _
  rw [← Real.exp_nat_mul] at h2
  have h3 : (2 * (s : ℝ) - 6) ≤ 8 * ((s / 4 : ℕ) : ℝ) := by
    have : 2 * s ≤ 8 * (s / 4) + 6 := by omega
    have : (2 * (s : ℝ)) ≤ 8 * ((s / 4 : ℕ) : ℝ) + 6 := by exact_mod_cast this
    linarith
  have hs' : (s₁ : ℝ) + 1 ≤ s := by exact_mod_cast hs
  rw [e1, div_le_iff₀ (by positivity)]
  calc Real.exp (asymC * s)
      = Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1)) *
          Real.exp (asymC * s - 6 * asymC + ((s₁ : ℝ) + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1)) *
          Real.exp (((s / 4 : ℕ) : ℝ) * (8 * asymC)) := by
        gcongr
        nlinarith
    _ ≤ Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1)) * n ^ (s / 4) := by gcongr

/-- **Large automorphisms are rare.** For `n ≥ e^{8C}` and `s₁ ≥ 8L`, the samples with at most
`L` deletions whose kept system has an automorphism moving more than `s₁` variables number at most
`(n!)^6 (6N+1)^2 (n+1) e^{6C} e^{-(s₁+1)}`. -/
theorem card_autBad_le (hN : 0 < N) {L s₁ : ℕ} (h8 : 8 * L ≤ s₁)
    (hn : Real.exp (8 * asymC) ≤ ((N * 3 : ℕ) : ℝ)) :
    ((autBad N L s₁).card : ℝ) ≤ ((N * 3).factorial : ℝ) ^ 6 * (((6 * N + 1) ^ 2 : ℝ) *
      (((N * 3 : ℕ) : ℝ) + 1) * (Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1)))) := by
  classical
  set n : ℝ := ((N * 3 : ℕ) : ℝ) with hn'
  set F : ℝ := ((N * 3).factorial : ℝ) ^ 6
  set big := univ.filter fun π : Equiv.Perm (Fin (N * 3)) => s₁ < π.support.card
  set B : ℕ → ℝ := fun s => ((6 * N + 1) ^ 2 : ℝ) * F * (Real.exp (asymC * s) / n ^ (s + s / 4))
  have hsub : autBad N L s₁ ⊆ big.biUnion (autBadPi L) := by
    intro ω hω
    simp only [autBad, mem_filter, mem_univ, true_and] at hω
    obtain ⟨hdel, π, hπ, hA⟩ := hω
    exact mem_biUnion.mpr ⟨π, mem_filter.mpr ⟨mem_univ _, hπ⟩,
      by simp only [autBadPi, mem_filter, mem_univ, true_and]; exact ⟨hdel, hA⟩⟩
  have h1 : ((autBad N L s₁).card : ℝ) ≤ ∑ π ∈ big, ((autBadPi L π).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ π ∈ big, ((autBadPi L π).card : ℝ) ≤ ∑ π ∈ big, B π.support.card :=
    sum_le_sum fun π hπ => card_autBadPi_le hN π (by have := (mem_filter.mp hπ).2; omega)
  rw [sum_comp B (fun π : Equiv.Perm (Fin (N * 3)) => π.support.card)] at h2
  have hF : 0 ≤ F := by positivity
  have h3 : ∀ s ∈ big.image fun π => π.support.card,
      (big.filter fun π => π.support.card = s).card • B s ≤
        ((6 * N + 1) ^ 2 : ℝ) * F * (Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1))) := by
    intro s hs
    obtain ⟨π, hπ, rfl⟩ := mem_image.mp hs
    have hlt := (mem_filter.mp hπ).2
    have hc : ((big.filter fun π' => π'.support.card = π.support.card).card : ℝ) ≤
        n ^ π.support.card := by
      have := (card_le_card (filter_subset_filter _ (subset_univ big))).trans
        (card_support_eq_le (N * 3) π.support.card)
      rw [hn']; exact_mod_cast this
    have hB0 : 0 ≤ B π.support.card := by simp only [B]; positivity
    rw [nsmul_eq_mul]
    calc ((big.filter fun π' => π'.support.card = π.support.card).card : ℝ) * B π.support.card
        ≤ n ^ π.support.card * B π.support.card := by gcongr
      _ = ((6 * N + 1) ^ 2 : ℝ) * F * (n ^ π.support.card *
          (Real.exp (asymC * π.support.card) / n ^ (π.support.card + π.support.card / 4))) := by
          simp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (support_term_le hn hlt) (by positivity)
  have himg : ((big.image fun π => π.support.card).card : ℝ) ≤ n + 1 := by
    have hs : (big.image fun π => π.support.card) ⊆ range (N * 3 + 1) := by
      intro s hs
      obtain ⟨π, -, rfl⟩ := mem_image.mp hs
      have := π.support.card_le_univ
      rw [Fintype.card_fin] at this
      exact mem_range.mpr (by omega)
    have := card_le_card hs
    rw [card_range] at this
    rw [hn']; exact_mod_cast this
  have hK : (0 : ℝ) ≤ ((6 * N + 1) ^ 2 : ℝ) * F *
      (Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1))) := by positivity
  calc ((autBad N L s₁).card : ℝ)
      ≤ ∑ s ∈ big.image fun π => π.support.card,
          ((6 * N + 1) ^ 2 : ℝ) * F * (Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1))) :=
        h1.trans (h2.trans (sum_le_sum h3))
    _ = ((big.image fun π => π.support.card).card : ℝ) *
          (((6 * N + 1) ^ 2 : ℝ) * F * (Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1)))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) * (((6 * N + 1) ^ 2 : ℝ) * F *
          (Real.exp (6 * asymC) * Real.exp (-((s₁ : ℝ) + 1)))) := by gcongr
    _ = _ := by ring

end RandomXor

end Redundancy
