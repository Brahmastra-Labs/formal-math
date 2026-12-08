import Redundancy.Xor.LightDef
import Redundancy.Xor.RetractionsCount

/-!
# Light partial maps: first moment

Maps with bounded fibres moving many variables and explaining many triples exist on few samples.
Used for Theorem 1.
-/

/-! ## Light partial maps are rare

Fix a map `q` of the `n = 3N` variables whose fibres have at most `g`
variables, and a sample `ω` on which `q` explains `E` positions (`explSet`).

* **Two kinds** (`self_or_other`). An explained position `r` is *self-explained* — two of its
  corners `c ≠ c'` satisfy `q(s_{c'}) = q(s_c)` (fold) or `s_{c'} = q(s_c)` (an invariant
  position holding a moved variable) — or `q` sends it onto **another** position `ψ r ≠ r`.
* **The colouring** (`exists_three_colouring`, `exists_disjoint_image_of_ne`). `q` is not
  idempotent, so `ψ r` may again be a position sent elsewhere, and `ψ` need not be injective.
  The graph `r — ψ r` has at most as many edges as vertices, so it is 3-colourable; one colour
  class `R` has a third of the positions and `R ∩ ψ(R) = ∅`. Each `r ∈ R` is determined by
  `ψ r` up to `g³`, and pays `2n` for the choice of `ψ r`: a gain of two powers of `n`.
* **The code** (`lpCodeEv`): the self-explained positions `W` (`9 (g+1) n²` each), the remaining
  images `Q = ψ(R) ∖ W` (`n³` each), `ψ`, the corner maps, and the variables of `R`. With
  `card_pinEx_mul_le`: `|code event| · n^{2|R| + |W|} ≤ (1458 (g+1)³)^{6N} (n!)^6`.
* **One map** (`card_explBad_mul_le`): `3 (2|R| + |W|) ≥ 2E`, so
  `#{ω : E explained positions} · n^e ≤ 8^{6N} (1458 (g+1)³)^{6N} (n!)^6` whenever `3e ≤ 2E`.
* **All maps** (`card_lightPartialBad_mul_le`). At most `2^n n^k` maps move `k` variables. With
  `4E ≥ 7k` the exponent is `⌊2E/3⌋ ≥ k + ⌊k/6⌋`:
  `|LightPartialBad N g k₀| · n^{⌊k₀/6⌋} ≤ (n+1) · lpC(g)^n · (n!)^6`. -/

namespace Redundancy

namespace RandomXor

open Finset Filter

variable {N : ℕ}

/-! ### A colour class disjoint from its image -/

/-- **A map without fixed points on `X` is 3-colourable**: no `x ∈ X` with `ψ x ∈ X` has the
colour of its image. -/
theorem exists_three_colouring {α : Type*} [DecidableEq α] (ψ : α → α) :
    ∀ X : Finset α, (∀ x ∈ X, ψ x ≠ x) →
      ∃ col : α → Fin 3, ∀ x ∈ X, ψ x ∈ X → col x ≠ col (ψ x) := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hfix
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, fun x hx => absurd hx (notMem_empty x)⟩
    obtain ⟨x, hx, hdeg⟩ : ∃ x ∈ X, (X.filter fun y => ψ y = x).card ≤ 1 := by
      by_contra hno
      push Not at hno
      have h1 : ∑ x ∈ X, (X.filter fun y => ψ y = x).card = (X.filter fun y => ψ y ∈ X).card :=
        sum_card_fiberwise_eq_card_filter X X ψ
      have h2 : ∑ _x ∈ X, 2 ≤ ∑ x ∈ X, (X.filter fun y => ψ y = x).card :=
        sum_le_sum fun x hx => hno x hx
      rw [sum_const, smul_eq_mul] at h2
      have h3 := card_filter_le X fun y => ψ y ∈ X
      have := hne.card_pos
      omega
    obtain ⟨col, hcol⟩ := ih (X.erase x) (erase_ssubset hx)
      fun y hy => hfix y (mem_of_mem_erase hy)
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, ∀ y ∈ X, ψ y = x → y = y₀ := by
      by_cases h : ∃ y ∈ X, ψ y = x
      · obtain ⟨y₀, hy₀, hy₀'⟩ := h
        exact ⟨y₀, fun y hy hyx => card_le_one.mp hdeg y (mem_filter.mpr ⟨hy, hyx⟩) y₀
          (mem_filter.mpr ⟨hy₀, hy₀'⟩)⟩
      · exact ⟨x, fun y hy hyx => absurd ⟨y, hy, hyx⟩ h⟩
    obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin 3, c ≠ col (ψ x) ∧ c ≠ col y₀ := by
      have : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
      exact this _ _
    refine ⟨Function.update col x c, fun z hz hψz => ?_⟩
    by_cases hzx : z = x
    · rw [hzx, Function.update_self, Function.update_of_ne (hfix x hx)]
      exact hc1
    · rw [Function.update_of_ne hzx]
      by_cases hψ : ψ z = x
      · rw [hψ, Function.update_self, hy₀ z hz hψ]
        exact hc2.symm
      · rw [Function.update_of_ne hψ]
        exact hcol z (mem_erase.mpr ⟨hzx, hz⟩) (mem_erase.mpr ⟨hψ, hψz⟩)

/-- **A third of a map without fixed points is disjoint from its image** (no injectivity,
compare `exists_disjoint_image`). -/
theorem exists_disjoint_image_of_ne {α : Type*} [DecidableEq α] (X : Finset α) (ψ : α → α)
    (hfix : ∀ x ∈ X, ψ x ≠ x) :
    ∃ R ⊆ X, Disjoint R (R.image ψ) ∧ X.card ≤ 3 * R.card := by
  obtain ⟨col, hcol⟩ := exists_three_colouring ψ X hfix
  have hsum : X.card = ∑ i : Fin 3, (X.filter fun x => col x = i).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ (col x))
  rw [Fin.sum_univ_three] at hsum
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, X.card ≤ 3 * (X.filter fun x => col x = i).card := by
    by_contra hno
    push Not at hno
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    omega
  refine ⟨X.filter fun x => col x = i, filter_subset _ _, ?_, hi⟩
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz'
  obtain ⟨hyX, hyc⟩ := mem_filter.mp hy
  obtain ⟨hzX, hzc⟩ := mem_filter.mp hz
  exact hcol y hyX hzX (hyc.trans hzc.symm)

/-! ### Self-explained positions -/

/-- The triples of variables explained by themselves: two corners with the same image, or one
corner the image of another. -/
def selfSet (p : Fin (N * 3) → Fin (N * 3)) : Finset (Fin 3 → Fin (N * 3)) :=
  univ.filter fun t => ∃ c c', c ≠ c' ∧ (p (t c') = p (t c) ∨ t c' = p (t c))

/-- The triple with `a` at corner `cc.1`, `s` at corner `cc.2` and `b` elsewhere. -/
def trip (cc : Fin 3 × Fin 3) (ab : Fin (N * 3) × Fin (N * 3)) (s : Fin (N * 3)) :
    Fin 3 → Fin (N * 3) :=
  fun i => if i = cc.1 then ab.1 else if i = cc.2 then s else ab.2

/-- **A self-explained triple has two free variables.** -/
theorem card_selfSet_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ}
    (hg : ∀ a, (fibre p a).card ≤ g) :
    (selfSet p).card ≤ 9 * (N * 3 * (N * 3) * (g + 1)) := by
  classical
  have hsub : selfSet p ⊆ (univ : Finset (Fin 3 × Fin 3)).biUnion fun cc =>
      (univ : Finset (Fin (N * 3) × Fin (N * 3))).biUnion fun ab =>
        (insert (p ab.1) (fibre p (p ab.1))).image (trip cc ab) := by
    intro t ht
    obtain ⟨c, c', hne, h⟩ := (mem_filter.mp ht).2
    obtain ⟨d, hd⟩ : ∃ d : Fin 3, ∀ i, i = c ∨ i = c' ∨ i = d := by
      have : ∀ c c' : Fin 3, c ≠ c' → ∃ d : Fin 3, ∀ i, i = c ∨ i = c' ∨ i = d := by decide
      exact this c c' hne
    refine mem_biUnion.mpr ⟨(c, c'), mem_univ _, mem_biUnion.mpr ⟨(t c, t d), mem_univ _,
      mem_image.mpr ⟨t c', ?_, ?_⟩⟩⟩
    · rcases h with h | h
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
      · rw [h]; exact mem_insert_self _ _
    · funext i
      simp only [trip]
      by_cases h1 : i = c
      · rw [if_pos h1, h1]
      · rw [if_neg h1]
        by_cases h2 : i = c'
        · rw [if_pos h2, h2]
        · rw [if_neg h2]
          rcases hd i with h3 | h3 | h3
          · exact absurd h3 h1
          · exact absurd h3 h2
          · rw [h3]
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ _ (N * 3 * (N * 3) * (g + 1)) fun cc _ => ?_).trans ?_
  · refine (card_biUnion_le_card_mul _ _ (g + 1) fun ab _ => ?_).trans ?_
    · exact card_image_le.trans ((card_insert_le _ _).trans (Nat.succ_le_succ (hg _)))
    · simp
  · simp

/-- The candidate variables of the self-explained positions `W` and of the other images `Q`. -/
def baseSet (p : Fin (N * 3) → Fin (N * 3)) (j₀ : Fin (N * 3)) (W Q : Finset (Pos N)) :
    Finset (Pos N → Fin 3 → Fin (N * 3)) :=
  Fintype.piFinset fun r => if r ∈ W then selfSet p else if r ∈ Q then univ else {fun _ => j₀}

theorem card_baseSet_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hg : ∀ a, (fibre p a).card ≤ g) (j₀ : Fin (N * 3)) (W Q : Finset (Pos N)) :
    (baseSet p j₀ W Q).card ≤
      (9 * (N * 3 * (N * 3) * (g + 1))) ^ W.card * ((N * 3) ^ 3) ^ Q.card := by
  rw [baseSet, Fintype.card_piFinset, ← prod_ite_const W, ← prod_ite_const Q, ← prod_mul_distrib]
  refine prod_le_prod' fun r _ => ?_
  have h1 : 1 ≤ (N * 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
  by_cases hW : r ∈ W
  · rw [if_pos hW, if_pos hW]
    refine (card_selfSet_le hg).trans (Nat.le_mul_of_pos_right _ ?_)
    split_ifs <;> omega
  · rw [if_neg hW, if_neg hW, one_mul]
    by_cases hQ : r ∈ Q
    · rw [if_pos hQ, if_pos hQ]; simp
    · rw [if_neg hQ, if_neg hQ, card_singleton]

/-! ### Codes -/

/-- The samples matching some code: `R` sent onto positions of `W ∪ Q`, `W` self-explained. -/
def lpCodeEv (p : Fin (N * 3) → Fin (N * 3)) (j₀ : Fin (N * 3)) (R W Q : Finset (Pos N)) :
    Finset (Sample N) :=
  (psiSet R univ).biUnion fun ψ => (tauSet R).biUnion fun τ => (baseSet p j₀ W Q).biUnion fun GQ =>
    (codeSet p R ψ τ GQ).biUnion fun G => pinEx (R ∪ (W ∪ Q)) G

theorem lp_arith {c n g ρ w q F : ℕ} (hn : 0 < n)
    (h : c * n ^ (3 * (ρ + w + q)) ≤ (2 * n) ^ ρ * (27 ^ ρ *
      ((9 * (n * n * (g + 1))) ^ w * (n ^ 3) ^ q *
        ((g ^ 3) ^ ρ * (3 ^ (3 * (ρ + w + q)) * F))))) :
    c * n ^ (2 * ρ + w) ≤ (1458 * g ^ 3) ^ ρ * (243 * (g + 1)) ^ w * 27 ^ q * F := by
  have e3 : 3 ^ (3 * (ρ + w + q)) = 27 ^ ρ * 27 ^ w * 27 ^ q := by
    rw [pow_mul, pow_add, pow_add]; norm_num
  have e1 : (1458 * g ^ 3) ^ ρ = 2 ^ ρ * 27 ^ ρ * 27 ^ ρ * (g ^ 3) ^ ρ := by
    rw [show (1458 : ℕ) = 2 * 27 * 27 from rfl, mul_pow, mul_pow, mul_pow]
  have e2 : (243 * (g + 1)) ^ w = 9 ^ w * 27 ^ w * (g + 1) ^ w := by
    rw [show (243 : ℕ) = 9 * 27 from rfl, mul_pow, mul_pow]
  have e4 : (9 * (n * n * (g + 1))) ^ w = 9 ^ w * n ^ (2 * w) * (g + 1) ^ w := by
    rw [mul_pow, mul_pow, ← pow_two, ← pow_mul, mul_assoc]
  have h2 : c * n ^ (2 * ρ + w) * n ^ (ρ + 2 * w + 3 * q) ≤
      ((1458 * g ^ 3) ^ ρ * (243 * (g + 1)) ^ w * 27 ^ q * F) * n ^ (ρ + 2 * w + 3 * q) := by
    calc c * n ^ (2 * ρ + w) * n ^ (ρ + 2 * w + 3 * q)
        = c * n ^ (3 * (ρ + w + q)) := by ring
      _ ≤ _ := h
      _ = _ := by rw [e3, e1, e2, e4]; ring
  exact Nat.le_of_mul_le_mul_right h2 (pow_pos hn _)

/-- The constant of one position: `1458 (g+1)³`. -/
def lpB (g : ℕ) : ℕ := 1458 * (g + 1) ^ 3

/-- **The codes on `R`, `W` and `Q`**: a gain of `n²` per position of `R` and of `n` per
position of `W`. -/
theorem card_lpCodeEv_mul_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hg : ∀ a, (fibre p a).card ≤ g) (j₀ : Fin (N * 3)) {R W Q : Finset (Pos N)}
    (hR : Disjoint R (W ∪ Q)) (hWQ : Disjoint W Q) :
    (lpCodeEv p j₀ R W Q).card * (N * 3) ^ (2 * R.card + W.card) ≤
      lpB g ^ (6 * N) * (N * 3).factorial ^ 6 := by
  have hn0 : 0 < N * 3 := by omega
  obtain ⟨F, hF⟩ : ∃ F, F = (N * 3).factorial ^ 6 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R.card := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = W.card := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = Q.card := ⟨_, rfl⟩
  rw [← hF, ← hρ, ← hw]
  have hz : (R ∪ (W ∪ Q)).card = ρ + w + q := by
    rw [card_union_of_disjoint hR, card_union_of_disjoint hWQ, hρ, hw, hq']; omega
  have hq : ρ + w + q ≤ 6 * N := by
    have := card_le_univ (R ∪ (W ∪ Q))
    rwa [card_pos_eq, hz] at this
  have h1 : (lpCodeEv p j₀ R W Q).card * (N * 3) ^ (3 * (ρ + w + q)) ≤
      (2 * (N * 3)) ^ ρ * (27 ^ ρ * ((9 * (N * 3 * (N * 3) * (g + 1))) ^ w * ((N * 3) ^ 3) ^ q *
        ((g ^ 3) ^ ρ * (3 ^ (3 * (ρ + w + q)) * F)))) := by
    obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (3 * (ρ + w + q)) * F := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (N * 3) ^ (3 * (ρ + w + q)) := ⟨_, rfl⟩
    rw [← hB, ← hm]
    have hG : ∀ G, (pinEx (R ∪ (W ∪ Q)) G).card * m ≤ B := by
      intro G
      have := card_pinEx_mul_le (R ∪ (W ∪ Q)) G
      rwa [hz, ← hF, ← hB, ← hm] at this
    have h4 : ∀ ψ τ GQ, ((codeSet p R ψ τ GQ).biUnion fun G =>
        pinEx (R ∪ (W ∪ Q)) G).card * m ≤ (g ^ 3) ^ ρ * B := by
      intro ψ τ GQ
      have hc := card_codeSet_le hg R ψ τ GQ
      rw [← hρ] at hc
      exact (card_biUnion_mul_le (codeSet p R ψ τ GQ) (fun G => pinEx (R ∪ (W ∪ Q)) G) m B
        fun G _ => hG G).trans (Nat.mul_le_mul_right B hc)
    have hb := card_baseSet_le hN hg j₀ W Q
    rw [← hw, ← hq'] at hb
    have h3 : ∀ ψ τ, ((baseSet p j₀ W Q).biUnion fun GQ =>
        (codeSet p R ψ τ GQ).biUnion fun G => pinEx (R ∪ (W ∪ Q)) G).card * m ≤
        (9 * (N * 3 * (N * 3) * (g + 1))) ^ w * ((N * 3) ^ 3) ^ q * ((g ^ 3) ^ ρ * B) :=
      fun ψ τ => (card_biUnion_mul_le _ _ m _ fun GQ _ => h4 ψ τ GQ).trans
        (Nat.mul_le_mul_right _ hb)
    have h2 : ∀ ψ, ((tauSet R).biUnion fun τ => (baseSet p j₀ W Q).biUnion fun GQ =>
        (codeSet p R ψ τ GQ).biUnion fun G => pinEx (R ∪ (W ∪ Q)) G).card * m ≤
        27 ^ ρ * ((9 * (N * 3 * (N * 3) * (g + 1))) ^ w * ((N * 3) ^ 3) ^ q *
          ((g ^ 3) ^ ρ * B)) := fun ψ =>
      (card_biUnion_mul_le _ _ m _ fun τ _ => h3 ψ τ).trans
        (le_of_eq (by rw [card_tauSet, hρ]))
    exact (card_biUnion_mul_le _ _ m _ fun ψ _ => h2 ψ).trans
      (le_of_eq (by
        rw [card_psiSet, card_univ, card_pos_eq, hρ, show 6 * N = 2 * (N * 3) by omega]))
  have h5 := lp_arith hn0 h1
  have hg3 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hb1 : 1458 * g ^ 3 ≤ lpB g :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have hb2 : 243 * (g + 1) ≤ lpB g := by
    have : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    unfold lpB
    omega
  have hb3 : 27 ≤ lpB g := by unfold lpB; omega
  have hb0 : 1 ≤ lpB g := by omega
  calc (lpCodeEv p j₀ R W Q).card * (N * 3) ^ (2 * ρ + w)
      ≤ (1458 * g ^ 3) ^ ρ * (243 * (g + 1)) ^ w * 27 ^ q * F := h5
    _ ≤ lpB g ^ ρ * lpB g ^ w * lpB g ^ q * F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb1 _)
          (Nat.pow_le_pow_left hb2 _)) (Nat.pow_le_pow_left hb3 _))
    _ = lpB g ^ (ρ + w + q) * F := by rw [pow_add, pow_add]
    _ ≤ lpB g ^ (6 * N) * F := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb0 hq)

/-! ### One map -/

/-- **An explained position is self-explained or sent onto another position.** -/
theorem self_or_other {ω : Sample N} {p : Fin (N * 3) → Fin (N * 3)} {r : Pos N}
    (hr : r ∈ explSet ω p) :
    sw ω r ∈ selfSet p ∨ ∃ r', r' ≠ r ∧ rv ω r' = (rv ω r).image p := by
  classical
  rcases mem_explSet.mp hr with h | h
  · obtain ⟨⟨a, ha⟩, k', hk'⟩ := mem_hitSet.mp h
    by_cases hk : k' = r
    · left
      rw [hk] at hk'
      obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
      obtain ⟨c, rfl⟩ := mem_rv.mp ha1
      have hmem : p (sw ω r c) ∈ rv ω r := by
        rw [hk']; exact mem_image_of_mem p ha1
      obtain ⟨c', hc'⟩ := mem_rv.mp hmem
      refine mem_filter.mpr ⟨mem_univ _, c, c', ?_, Or.inr hc'⟩
      rintro rfl
      exact (mem_filter.mp ha2).2 hc'.symm
    · exact Or.inr ⟨k', hk, hk'⟩
  · obtain ⟨-, y, hy, y', hy', hne, he⟩ := mem_foldSet.mp h
    obtain ⟨c, rfl⟩ := mem_rv.mp hy
    obtain ⟨c', rfl⟩ := mem_rv.mp hy'
    exact Or.inl (mem_filter.mpr ⟨mem_univ _, c, c', fun h => hne (by rw [h]), Or.inl he.symm⟩)

open Classical in
/-- The samples on which `p` explains at least `E` positions. -/
noncomputable def explBad (p : Fin (N * 3) → Fin (N * 3)) (E : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => E ≤ (explSet ω p).card

open Classical in
/-- The admissible triples `(R, W, Q)` of a code for `E` explained positions. -/
noncomputable def lpTriples (N E : ℕ) :
    Finset (Finset (Pos N) × Finset (Pos N) × Finset (Pos N)) :=
  univ.filter fun t => Disjoint t.1 (t.2.1 ∪ t.2.2) ∧ Disjoint t.2.1 t.2.2 ∧
    2 * E ≤ 3 * (2 * t.1.card + t.2.1.card)

theorem card_lpTriples_le (N E : ℕ) : (lpTriples N E).card ≤ (2 ^ (6 * N)) ^ 3 := by
  classical
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, card_pos_eq]
  ring

theorem explBad_subset (j₀ : Fin (N * 3)) (p : Fin (N * 3) → Fin (N * 3)) (E : ℕ) :
    explBad p E ⊆ (lpTriples N E).biUnion fun t => lpCodeEv p j₀ t.1 t.2.1 t.2.2 := by
  classical
  intro ω hω
  have hE := (mem_filter.mp hω).2
  obtain ⟨W, hW⟩ : ∃ W, W = (explSet ω p).filter fun r => sw ω r ∈ selfSet p := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (explSet ω p).filter fun r => ¬ sw ω r ∈ selfSet p := ⟨_, rfl⟩
  have hcard : W.card + H.card = (explSet ω p).card := by
    rw [hW, hH]; exact card_filter_add_card_filter_not _
  have hWs : ∀ r ∈ W, sw ω r ∈ selfSet p := fun r hr => by
    rw [hW] at hr; exact (mem_filter.mp hr).2
  have hHs : ∀ r ∈ H, sw ω r ∉ selfSet p := fun r hr => by
    rw [hH] at hr; exact (mem_filter.mp hr).2
  have hHex : ∀ r ∈ H, ∃ r', r' ≠ r ∧ rv ω r' = (rv ω r).image p := by
    intro r hr
    have hr' := hr
    rw [hH] at hr'
    exact (self_or_other (mem_filter.mp hr').1).resolve_left (hHs r hr)
  let ψ₀ : Pos N → Pos N := fun r => if h : r ∈ H then (hHex r h).choose else r
  have hψ₀ : ∀ r ∈ H, ψ₀ r ≠ r ∧ rv ω (ψ₀ r) = (rv ω r).image p := by
    intro r hr
    simp only [ψ₀, dif_pos hr]
    exact (hHex r hr).choose_spec
  obtain ⟨R, hRH, hRd, hR3⟩ := exists_disjoint_image_of_ne H ψ₀ fun r hr => (hψ₀ r hr).1
  let ψ : Pos N → Pos N := fun r => if r ∈ R then ψ₀ r else r
  have hψR : ∀ r ∈ R, ψ r = ψ₀ r := fun r hr => by simp only [ψ, if_pos hr]
  have himg : R.image ψ = R.image ψ₀ := image_congr fun r hr => hψR r hr
  rw [← himg] at hRd
  have hψ : ∀ r ∈ R, ψ r ≠ r ∧ rv ω (ψ r) = (rv ω r).image p := fun r hr => by
    rw [hψR r hr]; exact hψ₀ r (hRH hr)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = R.image ψ \ W := ⟨_, rfl⟩
  have hRW : ∀ r ∈ R, r ∉ W := fun r hr hrW => hHs r (hRH hr) (hWs r hrW)
  have hRQ : ∀ r ∈ R, r ∉ Q := fun r hr hrQ => by
    rw [hQ] at hrQ
    exact disjoint_left.mp hRd hr (mem_sdiff.mp hrQ).1
  have hRWQ : ∀ r ∈ R, r ∉ W ∪ Q := fun r hr h => by
    rcases mem_union.mp h with h | h
    · exact hRW r hr h
    · exact hRQ r hr h
  have hψWQ : ∀ r ∈ R, ψ r ∈ W ∪ Q := by
    intro r hr
    by_cases h : ψ r ∈ W
    · exact mem_union_left _ h
    · rw [hQ]
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem ψ hr, h⟩)
  have hτex : ∀ r ∈ R, ∀ c, ∃ c', sw ω (ψ r) c' = p (sw ω r c) := by
    intro r hr c
    have : p (sw ω r c) ∈ rv ω (ψ r) := by
      rw [(hψ r hr).2]; exact mem_image_of_mem p (mem_rv.mpr ⟨c, rfl⟩)
    exact mem_rv.mp this
  let τ : Pos N → Fin 3 → Fin 3 := fun r =>
    if h : r ∈ R then fun c => (hτex r h c).choose else id
  have hτ : ∀ r ∈ R, ∀ c, sw ω (ψ r) (τ r c) = p (sw ω r c) := by
    intro r hr c
    simp only [τ, dif_pos hr]
    exact (hτex r hr c).choose_spec
  let GQ : Pos N → Fin 3 → Fin (N * 3) := fun q => if q ∈ W ∪ Q then sw ω q else fun _ => j₀
  let G : Pos N → Fin 3 → Fin (N * 3) := fun r => if r ∈ R then sw ω r else GQ r
  refine mem_biUnion.mpr ⟨(R, W, Q), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
  · exact disjoint_left.mpr hRWQ
  · rw [hQ]; exact disjoint_sdiff
  · show 2 * E ≤ 3 * (2 * R.card + W.card)
    omega
  refine mem_biUnion.mpr ⟨ψ, Fintype.mem_piFinset.mpr fun r => ?_, mem_biUnion.mpr
    ⟨τ, Fintype.mem_piFinset.mpr fun r => ?_, mem_biUnion.mpr
    ⟨GQ, Fintype.mem_piFinset.mpr fun q => ?_, mem_biUnion.mpr
    ⟨G, Fintype.mem_piFinset.mpr fun r => ?_, mem_filter.mpr ⟨mem_univ _, fun k hk c => ?_⟩⟩⟩⟩⟩
  · by_cases hr : r ∈ R
    · rw [if_pos hr]; exact mem_univ _
    · rw [if_neg hr]; simp [ψ, hr]
  · by_cases hr : r ∈ R
    · rw [if_pos hr]; exact mem_univ _
    · rw [if_neg hr]; simp [τ, hr]
  · by_cases hqW : q ∈ W
    · rw [if_pos hqW]
      simp only [GQ, if_pos (mem_union_left Q hqW)]
      exact hWs q hqW
    · rw [if_neg hqW]
      by_cases hqQ : q ∈ Q
      · rw [if_pos hqQ]; exact mem_univ _
      · rw [if_neg hqQ]
        have : q ∉ W ∪ Q := fun h => (mem_union.mp h).elim hqW hqQ
        simp only [GQ, if_neg this, mem_singleton]
  · by_cases hr : r ∈ R
    · rw [if_pos hr]
      refine Fintype.mem_piFinset.mpr fun c => mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [G, GQ, if_pos hr, if_pos (hψWQ r hr)]
      exact (hτ r hr c).symm
    · rw [if_neg hr]; simp [G, hr]
  · rcases mem_union.mp hk with hk | hk
    · simp [G, hk]
    · have hk' : k ∈ W ∪ Q := hk
      have hkR : k ∉ R := fun h => hRWQ k h hk'
      simp only [G, GQ, if_neg hkR, if_pos hk']

/-- **One map**: at most a `8^{6N} lpB(g)^{6N} n^{-e}` fraction of the samples have `E`
positions explained by `p`, whenever `3e ≤ 2E`. No idempotence is assumed. -/
theorem card_explBad_mul_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hg : ∀ a, (fibre p a).card ≤ g) {E e : ℕ} (he : 3 * e ≤ 2 * E) :
    (explBad p E).card * (N * 3) ^ e ≤
      (2 ^ (6 * N)) ^ 3 * (lpB g ^ (6 * N) * (N * 3).factorial ^ 6) := by
  classical
  have j₀ : Fin (N * 3) := ⟨0, by omega⟩
  refine (Nat.mul_le_mul_right _ (card_le_card (explBad_subset j₀ p E))).trans ?_
  refine (card_biUnion_mul_le _ _ _ _ fun t ht => ?_).trans
    (Nat.mul_le_mul_right _ (card_lpTriples_le N E))
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp ht
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (card_lpCodeEv_mul_le hN hg j₀ h1 h2)

/-! ### All maps -/

open Classical in
/-- The maps with fibres of at most `g` variables moving exactly `k` variables. -/
noncomputable def movMaps (N g k : ℕ) : Finset (Fin (N * 3) → Fin (N * 3)) :=
  univ.filter fun p => (∀ a, (fibre p a).card ≤ g) ∧ (movedSet p).card = k

theorem card_movMaps_le (N g k : ℕ) : (movMaps N g k).card ≤ 2 ^ (N * 3) * (N * 3) ^ k := by
  classical
  have hsub : movMaps N g k ⊆ (powersetCard k (univ : Finset (Fin (N * 3)))).biUnion fun S =>
      Fintype.piFinset fun x => if x ∈ S then (univ : Finset (Fin (N * 3))) else {x} := by
    intro p hp
    obtain ⟨-, hk⟩ := (mem_filter.mp hp).2
    refine mem_biUnion.mpr ⟨movedSet p, mem_powersetCard.mpr ⟨subset_univ _, hk⟩,
      Fintype.mem_piFinset.mpr fun x => ?_⟩
    by_cases hx : x ∈ movedSet p
    · rw [if_pos hx]; exact mem_univ _
    · rw [if_neg hx, mem_singleton]
      by_contra hne
      exact hx (mem_filter.mpr ⟨mem_univ _, hne⟩)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hc : ∀ S ∈ powersetCard k (univ : Finset (Fin (N * 3))),
      (Fintype.piFinset fun x => if x ∈ S then (univ : Finset (Fin (N * 3))) else {x}).card =
        (N * 3) ^ k := by
    intro S hS
    rw [Fintype.card_piFinset]
    simp_rw [apply_ite Finset.card, card_singleton, card_univ, Fintype.card_fin]
    rw [prod_ite_const, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hc, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

/-- The constant of the light partial count: `2 · (8 · 1458 (g+1)³)²` per variable. -/
def lpC (g : ℕ) : ℕ := 2 * (8 * lpB g) ^ 2

theorem one_le_lpC (g : ℕ) : 1 ≤ lpC g := by
  unfold lpC
  have : 0 < (8 * lpB g) ^ 2 := pow_pos (by unfold lpB; positivity) 2
  omega

/-- **The light partial event is rare**:
`|LightPartialBad N g k₀| · n^{⌊k₀/6⌋} ≤ (n+1) · lpC(g)^n · (n!)^6`. -/
theorem card_lightPartialBad_mul_le (hN : 0 < N) (g k₀ : ℕ) :
    (LightPartialBad N g k₀).card * (N * 3) ^ (k₀ / 6) ≤
      (N * 3 + 1) * (lpC g ^ (N * 3) * (N * 3).factorial ^ 6) := by
  classical
  set n := N * 3 with hn
  have hn0 : 0 < n := by omega
  set F := n.factorial ^ 6
  set c := (2 ^ (6 * N)) ^ 3 * (lpB g ^ (6 * N) * F) with hc
  have hsub : LightPartialBad N g k₀ ⊆ (Icc k₀ n).biUnion fun k =>
      (movMaps N g k).biUnion fun p => explBad p ((7 * k + 3) / 4) := by
    intro ω hω
    obtain ⟨p, hpf, hk, hex⟩ := mem_lightPartialBad.mp hω
    have hkn : (movedSet p).card ≤ n := by
      have := card_le_univ (movedSet p)
      rwa [Fintype.card_fin] at this
    exact mem_biUnion.mpr ⟨(movedSet p).card, mem_Icc.mpr ⟨hk, hkn⟩, mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_univ _, hpf, rfl⟩, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩⟩
  have hone : ∀ k ∈ Icc k₀ n, ((movMaps N g k).biUnion fun p =>
      explBad (N := N) p ((7 * k + 3) / 4)).card * n ^ (k₀ / 6) ≤ 2 ^ n * c := by
    intro k hk
    obtain ⟨hk0, hkn⟩ := mem_Icc.mp hk
    have h1 : ((movMaps N g k).biUnion fun p =>
        explBad (N := N) p ((7 * k + 3) / 4)).card * n ^ (k + k / 6) ≤ (2 ^ n * n ^ k) * c := by
      refine (card_biUnion_mul_le _ _ _ _ fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (card_movMaps_le N g k))
      obtain ⟨hpf, -⟩ := (mem_filter.mp hp).2
      exact card_explBad_mul_le hN hpf (by omega)
    have h2 : ((movMaps N g k).biUnion fun p =>
        explBad (N := N) p ((7 * k + 3) / 4)).card * n ^ (k / 6) * n ^ k ≤
          (2 ^ n * c) * n ^ k := by
      calc _ = ((movMaps N g k).biUnion fun p =>
            explBad (N := N) p ((7 * k + 3) / 4)).card * n ^ (k + k / 6) := by ring
        _ ≤ (2 ^ n * n ^ k) * c := h1
        _ = _ := by ring
    have h3 := Nat.le_of_mul_le_mul_right h2 (pow_pos hn0 _)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0
      (Nat.div_le_div_right hk0))).trans h3
  have hfin : (LightPartialBad N g k₀).card * n ^ (k₀ / 6) ≤ (n + 1) * (2 ^ n * c) := by
    refine (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
      ((card_biUnion_mul_le _ _ _ _ hone).trans (Nat.mul_le_mul_right _ ?_))
    rw [Nat.card_Icc]
    omega
  refine hfin.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  have e8 : (8 : ℕ) ^ (2 * n) = (2 ^ (2 * n)) ^ 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, ← pow_mul, mul_comm]
  have hl : lpC g ^ n = 2 ^ n * ((2 ^ (2 * n)) ^ 3 * lpB g ^ (2 * n)) := by
    rw [lpC, mul_pow, ← pow_mul, mul_pow, e8]
  rw [hc, hl, show 6 * N = 2 * n by omega]
  ring

/-! ### The mass on the layered sample space -/

end RandomXor

end Redundancy
