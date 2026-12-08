import Redundancy.Xor.Retractions

/-!
# Large retractions: first moment

Idempotent maps with bounded fibres moving many variables and hitting many triples exist on few
samples. Used for Theorem 1.
-/

/-! ## Light partial retractions are rare

Fix an idempotent map `p` of the `n = 3N` variables whose fibres have at most
`g` variables, and `ρ` positions `R` hit by `p` on a sample `ω`: every `r ∈ R` reads a moved
variable and `p` sends its three variables onto the variables of a position `ψ r`.

* **The images are other positions** (`hitBad_subset`): `ψ r` reads only fixed variables, so
  `Q = ψ(R)` is disjoint from `R`, and the variables of `ρ + |Q|` distinct positions are pinned.
* **The code** (`retrCodeEv`). Record `R`, `Q`, the map `ψ : R → Q` (`|Q|^ρ` choices), for each
  `r` how its corners are sent to the corners of `ψ r` (`27`), the ordered variables of each
  `q ∈ Q` (`n³`), and the ordered variables of each `r`: its corner `c` lies in the fibre of the
  matching corner of `ψ r` (`g³` choices, `codeSet`). A code holds with probability at most
  `(3/n)^{3(ρ+|Q|)}` (`card_pinEx_mul_le`).
* **One map** (`card_hitBad_mul_le`): `|Q| ≤ 6N = 2n` gives
  `#{ω : ρ hit positions} · n^{2ρ} ≤ 4^{6N} 27^{6N} (1458 g³)^ρ (n!)^6`.
* **All maps** (`card_lightBad_mul_le`). At most `2^n n^k` maps move `k` variables
  (`card_retrMaps_le`); with `2ρ ≥ 3k` the power of `n` is `n^{k − 3k}`:
  `|lightBad N g k₀| · n^{2k₀} ≤ (n+1) 2^n (4 · 27 · 1458 g³)^{6N} (n!)^6`. -/

namespace Redundancy

namespace RandomXor

open Finset

variable {N : ℕ}

/-! ### Pinned positions and unions -/

/-- The samples reading `G` at the positions of `Z`. -/
def pinEx (Z : Finset (Pos N)) (G : Pos N → Fin 3 → Fin (N * 3)) : Finset (Sample N) :=
  univ.filter fun ω => ∀ k ∈ Z, ∀ c, sw ω k c = G k c

/-- **Pinning `z` positions costs `(3/n)^{3z}`.** -/
theorem card_pinEx_mul_le (Z : Finset (Pos N)) (G : Pos N → Fin 3 → Fin (N * 3)) :
    (pinEx Z G).card * (N * 3) ^ (3 * Z.card) ≤ 3 ^ (3 * Z.card) * (N * 3).factorial ^ 6 := by
  classical
  rcases (pinEx Z G).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
  · rw [he, card_empty, zero_mul]; exact Nat.zero_le _
  have h0 := (mem_filter.mp hω₀).2
  have hsub : pinEx Z G ⊆ agreePos Z ω₀ := by
    intro ω hω
    have h := (mem_filter.mp hω).2
    exact mem_filter.mpr ⟨mem_univ _, fun k hk c => by rw [h k hk c, h0 k hk c]⟩
  exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (card_agreePos_mul_le Z ω₀)

theorem card_biUnion_mul_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (c b : ℕ) (h : ∀ i ∈ s, (t i).card * c ≤ b) : (s.biUnion t).card * c ≤ s.card * b := by
  calc (s.biUnion t).card * c ≤ (∑ i ∈ s, (t i).card) * c :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i ∈ s, (t i).card * c := sum_mul _ _ _
    _ ≤ ∑ _i ∈ s, b := sum_le_sum h
    _ = s.card * b := by rw [sum_const, smul_eq_mul]

theorem prod_ite_const {α : Type*} [Fintype α] [DecidableEq α] (F : Finset α) (A : ℕ) :
    ∏ x, (if x ∈ F then A else 1) = A ^ F.card := by
  rw [prod_ite_mem, univ_inter, prod_const]

/-! ### Codes -/

/-- The candidate image maps. -/
def psiSet (R Q : Finset (Pos N)) : Finset (Pos N → Pos N) :=
  Fintype.piFinset fun r => if r ∈ R then Q else {r}

/-- The candidate corner maps. -/
def tauSet (R : Finset (Pos N)) : Finset (Pos N → Fin 3 → Fin 3) :=
  Fintype.piFinset fun r => if r ∈ R then univ else {id}

/-- The candidate variables of the image positions. -/
def gqSet (j₀ : Fin (N * 3)) (Q : Finset (Pos N)) : Finset (Pos N → Fin 3 → Fin (N * 3)) :=
  Fintype.piFinset fun q => if q ∈ Q then univ else {fun _ => j₀}

/-- The candidate variable assignments: the corners of `r ∈ R` lie in the fibres of the matching
corners of `ψ r`. -/
def codeSet (p : Fin (N * 3) → Fin (N * 3)) (R : Finset (Pos N)) (ψ : Pos N → Pos N)
    (τ : Pos N → Fin 3 → Fin 3) (GQ : Pos N → Fin 3 → Fin (N * 3)) :
    Finset (Pos N → Fin 3 → Fin (N * 3)) :=
  Fintype.piFinset fun r =>
    if r ∈ R then Fintype.piFinset (fun c => fibre p (GQ (ψ r) (τ r c))) else {GQ r}

theorem card_psiSet (R Q : Finset (Pos N)) : (psiSet R Q).card = Q.card ^ R.card := by
  rw [psiSet, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, card_singleton]
  exact prod_ite_const R _

theorem card_tauSet (R : Finset (Pos N)) : (tauSet R).card = 27 ^ R.card := by
  rw [tauSet, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, card_singleton]
  rw [prod_ite_const]
  simp

theorem card_gqSet (j₀ : Fin (N * 3)) (Q : Finset (Pos N)) :
    (gqSet j₀ Q).card = ((N * 3) ^ 3) ^ Q.card := by
  rw [gqSet, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, card_singleton]
  rw [prod_ite_const]
  simp

theorem card_codeSet_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ}
    (hg : ∀ a, (fibre p a).card ≤ g) (R : Finset (Pos N)) (ψ : Pos N → Pos N)
    (τ : Pos N → Fin 3 → Fin 3) (GQ : Pos N → Fin 3 → Fin (N * 3)) :
    (codeSet p R ψ τ GQ).card ≤ (g ^ 3) ^ R.card := by
  rw [codeSet, Fintype.card_piFinset, ← prod_ite_const R (g ^ 3)]
  refine prod_le_prod' fun r _ => ?_
  split_ifs with h
  · rw [Fintype.card_piFinset, Fin.prod_univ_three, pow_three']
    exact Nat.mul_le_mul (Nat.mul_le_mul (hg _) (hg _)) (hg _)
  · rw [card_singleton]

/-- The samples matching some code on `R` and `Q`. -/
def retrCodeEv (p : Fin (N * 3) → Fin (N * 3)) (j₀ : Fin (N * 3)) (R Q : Finset (Pos N)) :
    Finset (Sample N) :=
  (psiSet R Q).biUnion fun ψ => (tauSet R).biUnion fun τ => (gqSet j₀ Q).biUnion fun GQ =>
    (codeSet p R ψ τ GQ).biUnion fun G => pinEx (R ∪ Q) G

/-- **The codes on `R` and `Q`.** -/
theorem card_retrCodeEv_mul_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hg : ∀ a, (fibre p a).card ≤ g) (j₀ : Fin (N * 3)) {R Q : Finset (Pos N)}
    (hRQ : Disjoint R Q) :
    (retrCodeEv p j₀ R Q).card * (N * 3) ^ (2 * R.card) ≤
      (1458 * g ^ 3) ^ R.card * 27 ^ (6 * N) * (N * 3).factorial ^ 6 := by
  have hn0 : 0 < N * 3 := by omega
  obtain ⟨F, hF⟩ : ∃ F, F = (N * 3).factorial ^ 6 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R.card := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = Q.card := ⟨_, rfl⟩
  rw [← hF, ← hρ]
  have hz : (R ∪ Q).card = ρ + q := by rw [card_union_of_disjoint hRQ, hρ, hq']
  have hq : q ≤ 6 * N := by
    have := card_le_univ Q
    rwa [card_pos_eq, ← hq'] at this
  have h1 : (retrCodeEv p j₀ R Q).card * (N * 3) ^ (3 * (ρ + q)) ≤
      q ^ ρ * (27 ^ ρ * (((N * 3) ^ 3) ^ q * ((g ^ 3) ^ ρ * (3 ^ (3 * (ρ + q)) * F)))) := by
    obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (3 * (ρ + q)) * F := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (N * 3) ^ (3 * (ρ + q)) := ⟨_, rfl⟩
    rw [← hB, ← hm]
    have hG : ∀ G, (pinEx (R ∪ Q) G).card * m ≤ B := by
      intro G
      have := card_pinEx_mul_le (R ∪ Q) G
      rwa [hz, ← hF, ← hB, ← hm] at this
    have h4 : ∀ ψ τ GQ, ((codeSet p R ψ τ GQ).biUnion fun G => pinEx (R ∪ Q) G).card * m ≤
        (g ^ 3) ^ ρ * B := by
      intro ψ τ GQ
      have hc := card_codeSet_le hg R ψ τ GQ
      rw [← hρ] at hc
      exact (card_biUnion_mul_le (codeSet p R ψ τ GQ) (fun G => pinEx (R ∪ Q) G) m B
        fun G _ => hG G).trans (Nat.mul_le_mul_right B hc)
    have h3 : ∀ ψ τ, ((gqSet j₀ Q).biUnion fun GQ =>
        (codeSet p R ψ τ GQ).biUnion fun G => pinEx (R ∪ Q) G).card * m ≤
        ((N * 3) ^ 3) ^ q * ((g ^ 3) ^ ρ * B) := fun ψ τ =>
      (card_biUnion_mul_le _ _ m _ fun GQ _ => h4 ψ τ GQ).trans
        (le_of_eq (by rw [card_gqSet, hq']))
    have h2 : ∀ ψ, ((tauSet R).biUnion fun τ => (gqSet j₀ Q).biUnion fun GQ =>
        (codeSet p R ψ τ GQ).biUnion fun G => pinEx (R ∪ Q) G).card * m ≤
        27 ^ ρ * (((N * 3) ^ 3) ^ q * ((g ^ 3) ^ ρ * B)) := fun ψ =>
      (card_biUnion_mul_le _ _ m _ fun τ _ => h3 ψ τ).trans
        (le_of_eq (by rw [card_tauSet, hρ]))
    exact (card_biUnion_mul_le _ _ m _ fun ψ _ => h2 ψ).trans
      (le_of_eq (by rw [card_psiSet, hρ, hq']))
  have e3 : 3 ^ (3 * (ρ + q)) = 27 ^ ρ * 27 ^ q := by
    rw [pow_mul, pow_add]; norm_num
  have e729 : (729 * g ^ 3) ^ ρ = 27 ^ ρ * 27 ^ ρ * (g ^ 3) ^ ρ := by
    rw [show (729 : ℕ) = 27 * 27 from rfl, mul_pow, mul_pow]
  have e1458 : (1458 * g ^ 3) ^ ρ = 2 ^ ρ * (729 * g ^ 3) ^ ρ := by
    rw [show (1458 : ℕ) = 2 * 729 from rfl, mul_assoc, mul_pow]
  have h2 : (retrCodeEv p j₀ R Q).card * (N * 3) ^ (3 * ρ) * (N * 3) ^ (3 * q) ≤
      (q ^ ρ * (729 * g ^ 3) ^ ρ * 27 ^ q * F) * (N * 3) ^ (3 * q) := by
    calc (retrCodeEv p j₀ R Q).card * (N * 3) ^ (3 * ρ) * (N * 3) ^ (3 * q)
        = (retrCodeEv p j₀ R Q).card * (N * 3) ^ (3 * (ρ + q)) := by ring
      _ ≤ q ^ ρ * (27 ^ ρ * (((N * 3) ^ 3) ^ q * ((g ^ 3) ^ ρ * (3 ^ (3 * (ρ + q)) * F)))) := h1
      _ = (q ^ ρ * (729 * g ^ 3) ^ ρ * 27 ^ q * F) * (N * 3) ^ (3 * q) := by
          rw [e3, e729, ← pow_mul]
          ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (pow_pos hn0 _)
  have h4 : (retrCodeEv p j₀ R Q).card * (N * 3) ^ (2 * ρ) * (N * 3) ^ ρ ≤
      ((1458 * g ^ 3) ^ ρ * 27 ^ (6 * N) * F) * (N * 3) ^ ρ := by
    calc (retrCodeEv p j₀ R Q).card * (N * 3) ^ (2 * ρ) * (N * 3) ^ ρ
        = (retrCodeEv p j₀ R Q).card * (N * 3) ^ (3 * ρ) := by ring
      _ ≤ q ^ ρ * (729 * g ^ 3) ^ ρ * 27 ^ q * F := h3
      _ ≤ (6 * N) ^ ρ * (729 * g ^ 3) ^ ρ * 27 ^ (6 * N) * F :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left hq _)) (Nat.pow_le_pow_right (by norm_num) hq))
      _ = ((1458 * g ^ 3) ^ ρ * 27 ^ (6 * N) * F) * (N * 3) ^ ρ := by
          rw [show 6 * N = 2 * (N * 3) by omega, mul_pow, e1458]
          ring
  exact Nat.le_of_mul_le_mul_right h4 (pow_pos hn0 _)

/-! ### One map -/

open Classical in
/-- The samples on which `p` hits at least `ρ` positions. -/
noncomputable def hitBad (p : Fin (N * 3) → Fin (N * 3)) (ρ : ℕ) : Finset (Sample N) :=
  univ.filter fun ω => ρ ≤ (hitSet ω p).card

theorem hitBad_subset (j₀ : Fin (N * 3)) {p : Fin (N * 3) → Fin (N * 3)}
    (hidem : ∀ x, p (p x) = p x) (ρ : ℕ) :
    hitBad p ρ ⊆ (powersetCard ρ (univ : Finset (Pos N))).biUnion fun R =>
      (univ \ R).powerset.biUnion fun Q => retrCodeEv p j₀ R Q := by
  classical
  intro ω hω
  have hρ := (mem_filter.mp hω).2
  obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq hρ
  have hR : ∀ r ∈ R, (rv ω r ∩ movedSet p).Nonempty ∧ ∃ k', rv ω k' = (rv ω r).image p :=
    fun r hr => (mem_filter.mp (hRsub hr)).2
  let ψ : Pos N → Pos N := fun r => if h : r ∈ R then (hR r h).2.choose else r
  have hψ : ∀ r ∈ R, rv ω (ψ r) = (rv ω r).image p := by
    intro r hr
    simp only [ψ, dif_pos hr]
    exact (hR r hr).2.choose_spec
  set Q := R.image ψ with hQ
  have hdisj : ∀ q ∈ Q, q ∉ R := by
    intro q hq hqR
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    obtain ⟨x, hx⟩ := (hR _ hqR).1
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    rw [hψ r hr] at hx1
    obtain ⟨y, -, rfl⟩ := mem_image.mp hx1
    exact (mem_filter.mp hx2).2 (hidem y)
  have hτex : ∀ r ∈ R, ∀ c, ∃ c', sw ω (ψ r) c' = p (sw ω r c) := by
    intro r hr c
    have : p (sw ω r c) ∈ rv ω (ψ r) := by
      rw [hψ r hr]; exact mem_image_of_mem p (mem_rv.mpr ⟨c, rfl⟩)
    exact mem_rv.mp this
  let τ : Pos N → Fin 3 → Fin 3 := fun r =>
    if h : r ∈ R then fun c => (hτex r h c).choose else id
  have hτ : ∀ r ∈ R, ∀ c, sw ω (ψ r) (τ r c) = p (sw ω r c) := by
    intro r hr c
    simp only [τ, dif_pos hr]
    exact (hτex r hr c).choose_spec
  let GQ : Pos N → Fin 3 → Fin (N * 3) := fun q => if q ∈ Q then sw ω q else fun _ => j₀
  let G : Pos N → Fin 3 → Fin (N * 3) := fun r => if r ∈ R then sw ω r else GQ r
  refine mem_biUnion.mpr ⟨R, mem_powersetCard.mpr ⟨subset_univ _, hRc⟩, mem_biUnion.mpr
    ⟨Q, mem_powerset.mpr fun q hq => mem_sdiff.mpr ⟨mem_univ _, hdisj q hq⟩, ?_⟩⟩
  refine mem_biUnion.mpr ⟨ψ, Fintype.mem_piFinset.mpr fun r => ?_, mem_biUnion.mpr
    ⟨τ, Fintype.mem_piFinset.mpr fun r => ?_, mem_biUnion.mpr
    ⟨GQ, Fintype.mem_piFinset.mpr fun q => ?_, mem_biUnion.mpr
    ⟨G, Fintype.mem_piFinset.mpr fun r => ?_, mem_filter.mpr ⟨mem_univ _, fun k hk c => ?_⟩⟩⟩⟩⟩
  · by_cases hr : r ∈ R
    · rw [if_pos hr]; exact mem_image_of_mem ψ hr
    · rw [if_neg hr]; simp [ψ, hr]
  · by_cases hr : r ∈ R
    · rw [if_pos hr]; exact mem_univ _
    · rw [if_neg hr]; simp [τ, hr]
  · by_cases hq : q ∈ Q
    · rw [if_pos hq]; exact mem_univ _
    · rw [if_neg hq]; simp [GQ, hq]
  · by_cases hr : r ∈ R
    · rw [if_pos hr]
      refine Fintype.mem_piFinset.mpr fun c => mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hψQ : ψ r ∈ Q := mem_image_of_mem ψ hr
      simp only [G, GQ, if_pos hr, if_pos hψQ]
      exact (hτ r hr c).symm
    · rw [if_neg hr]; simp [G, hr]
  · rcases mem_union.mp hk with hk | hk
    · simp [G, hk]
    · simp [G, GQ, hdisj k hk, hk]

/-- **One map**: at most a `4^{6N} 27^{6N} (1458 g³)^ρ n^{-2ρ}` fraction of the samples have
`ρ` positions hit by `p`. -/
theorem card_hitBad_mul_le {p : Fin (N * 3) → Fin (N * 3)} {g : ℕ} (hN : 0 < N)
    (hidem : ∀ x, p (p x) = p x) (hg : ∀ a, (fibre p a).card ≤ g) (ρ : ℕ) :
    (hitBad p ρ).card * (N * 3) ^ (2 * ρ) ≤
      2 ^ (6 * N) * (2 ^ (6 * N) *
        ((1458 * g ^ 3) ^ ρ * 27 ^ (6 * N) * (N * 3).factorial ^ 6)) := by
  classical
  have j₀ : Fin (N * 3) := ⟨0, by omega⟩
  refine (Nat.mul_le_mul_right _ (card_le_card (hitBad_subset j₀ hidem ρ))).trans ?_
  have hpc : ∀ S : Finset (Pos N), S.card ≤ 6 * N := fun S => by
    have := card_le_univ S
    rwa [card_pos_eq] at this
  refine (card_biUnion_mul_le _ _ _ _ fun R hR => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · have hRc := (mem_powersetCard.mp hR).2
    refine (card_biUnion_mul_le _ _ _ _ fun Q hQ => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · have hd : Disjoint R Q := by
        rw [disjoint_left]
        intro x hx hxQ
        exact (mem_sdiff.mp (mem_powerset.mp hQ hxQ)).2 hx
      have := card_retrCodeEv_mul_le hN hg j₀ hd
      rwa [hRc] at this
    · rw [card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) (hpc _)
  · rw [card_powersetCard, card_univ, card_pos_eq]
    exact Nat.choose_le_two_pow _ _

/-! ### All maps -/

open Classical in
/-- The idempotent maps with fibres of at most `g` variables moving exactly `k` variables. -/
noncomputable def retrMaps (N g k : ℕ) : Finset (Fin (N * 3) → Fin (N * 3)) :=
  univ.filter fun p => (∀ x, p (p x) = p x) ∧ (∀ a, (fibre p a).card ≤ g) ∧
    (movedSet p).card = k

theorem card_retrMaps_le (N g k : ℕ) : (retrMaps N g k).card ≤ 2 ^ (N * 3) * (N * 3) ^ k := by
  classical
  have hsub : retrMaps N g k ⊆ (powersetCard k (univ : Finset (Fin (N * 3)))).biUnion fun S =>
      Fintype.piFinset fun x => if x ∈ S then (univ : Finset (Fin (N * 3))) else {x} := by
    intro p hp
    obtain ⟨-, -, hk⟩ := (mem_filter.mp hp).2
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

/-- The constant of the light count: `2 · (4 · 27 · 1458 g³)^2` per variable. -/
def lightC (g : ℕ) : ℕ := 2 * (4 * 27 * (1458 * g ^ 3)) ^ 2

/-- **The light event is rare**: `|lightBad N g k₀| · n^{2k₀} ≤ (n+1) · lightC(g)^n · (n!)^6`. -/
theorem card_lightBad_mul_le (hN : 0 < N) {g : ℕ} (hg1 : 1 ≤ g) (k₀ : ℕ) :
    (lightBad N g k₀).card * (N * 3) ^ (2 * k₀) ≤
      (N * 3 + 1) * (lightC g ^ (N * 3) * (N * 3).factorial ^ 6) := by
  classical
  set n := N * 3 with hn
  have hn0 : 0 < n := by omega
  set F := n.factorial ^ 6
  set c := 2 ^ (6 * N) * (2 ^ (6 * N) * ((1458 * g ^ 3) ^ (6 * N) * 27 ^ (6 * N) * F)) with hc
  have hsub : lightBad N g k₀ ⊆ (Icc k₀ n).biUnion fun k =>
      (retrMaps N g k).biUnion fun p => hitBad p ((3 * k + 1) / 2) := by
    intro ω hω
    obtain ⟨p, hpi, hpf, hk, hhit⟩ := (mem_filter.mp hω).2
    have hkn : (movedSet p).card ≤ n := by
      have := card_le_univ (movedSet p)
      rwa [Fintype.card_fin] at this
    exact mem_biUnion.mpr ⟨(movedSet p).card, mem_Icc.mpr ⟨hk, hkn⟩, mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_univ _, hpi, hpf, rfl⟩, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩⟩
  have hone : ∀ k ∈ Icc k₀ n, ((retrMaps N g k).biUnion fun p =>
      hitBad (N := N) p ((3 * k + 1) / 2)).card * n ^ (2 * k₀) ≤ 2 ^ n * c := by
    intro k hk
    obtain ⟨hk0, hkn⟩ := mem_Icc.mp hk
    have hρ : (3 * k + 1) / 2 ≤ 6 * N := by omega
    have h1 : ((retrMaps N g k).biUnion fun p =>
        hitBad (N := N) p ((3 * k + 1) / 2)).card * n ^ (3 * k) ≤ (2 ^ n * n ^ k) * c := by
      refine (card_biUnion_mul_le _ _ _ _ fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (card_retrMaps_le N g k))
      obtain ⟨hpi, hpf, -⟩ := (mem_filter.mp hp).2
      have h := card_hitBad_mul_le hN hpi hpf ((3 * k + 1) / 2)
      calc (hitBad p ((3 * k + 1) / 2)).card * n ^ (3 * k)
          ≤ (hitBad p ((3 * k + 1) / 2)).card * n ^ (2 * ((3 * k + 1) / 2)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0 (by omega))
        _ ≤ _ := h
        _ ≤ c := by
            rw [hc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ?_ hρ))))
            have : 0 < g ^ 3 := pow_pos (by omega) 3
            omega
    have h2 : ((retrMaps N g k).biUnion fun p =>
        hitBad (N := N) p ((3 * k + 1) / 2)).card * n ^ (2 * k) * n ^ k ≤ (2 ^ n * c) * n ^ k := by
      calc _ = ((retrMaps N g k).biUnion fun p =>
            hitBad (N := N) p ((3 * k + 1) / 2)).card * n ^ (3 * k) := by ring
        _ ≤ (2 ^ n * n ^ k) * c := h1
        _ = _ := by ring
    have h3 := Nat.le_of_mul_le_mul_right h2 (pow_pos hn0 _)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0 (by omega))).trans h3
  have hfin : (lightBad N g k₀).card * n ^ (2 * k₀) ≤ (n + 1) * (2 ^ n * c) := by
    refine (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
      ((card_biUnion_mul_le _ _ _ _ hone).trans (Nat.mul_le_mul_right _ ?_))
    rw [Nat.card_Icc]
    omega
  refine hfin.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  have hl : lightC g ^ n =
      2 ^ n * (2 ^ (2 * n) * (2 ^ (2 * n) * ((1458 * g ^ 3) ^ (2 * n) * 27 ^ (2 * n)))) := by
    rw [lightC, mul_pow, ← pow_mul, mul_pow, mul_pow, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
    ring
  rw [hc, hl, show 6 * N = 2 * n by omega]
  ring

end RandomXor

end Redundancy
