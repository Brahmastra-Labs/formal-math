import Redundancy.Bridge.Main
import Redundancy.Hosting.SpareHosts
import Redundancy.InPlace.Equivalence
import Redundancy.InPlace.Renaming
import Redundancy.InPlace.SpareElimination

/-!
# A constant number of new variables (Corollary 8(iii))

DRAT with `c` new variables is DRAT with deletion of `F` read over `n + c` variables, the last
`c` occurring nowhere in `F`, every added clause allowed to use all `n + c` variables
(`DRefutesFrom .RAT (full (n + c)) (embed _ F)`). One new variable is removed by Davis–Putnam
elimination (`SpareElimination.eliminate_spare_run`, Lemma 15): `s` steps become at most
`20 (|F| + s + 1)⁴` steps (`oneName_dp`, `elimCost_le`). Removing the `c` new variables one at a
time gives `|F| + s' ≤ spareBound c (|F| + s)`, where `spareBound c` is the `c`-th iterate of
`x ↦ 21 (x + 1)⁴`, a polynomial of degree `4^c` (`eliminate_spares`, `polyBound_spareBound`).
Hence, for each fixed `c`, DRAT⁻ polynomially simulates extended resolution iff DRAT with `c`
new variables does (`dratSimulatesER_iff_spare`, the statement `DratSimulatesERIffSpare`).

Sanity checks on the statement: for `c = 0` the definition `DratSpareSimulatesER` is
`DratSimulatesER` (`dratSpareSimulatesER_zero_iff`); for `c = 1` it is the one-variable form
`DratOneSpareSimulatesER` (`dratSpareSimulatesER_one_iff`); the `c` new variables occur nowhere
in the embedded formula and may be used by every line (`not_occurs_embed_new`,
`occurs_full_new`); a DRAT⁻ refutation is a refutation with `c` new variables of the same length
(`lift_spare`).
-/

namespace Redundancy

namespace ConstantSpare

open Finset Systems SpareElimination

variable {n : ℕ}

/-! ### Occurrence sets and embeddings -/

/-- Enlarging the occurrence set. -/
theorem dRefutesFrom_occ_mono {R : Rule} {O O' : CNF n} (hO : ∀ x, Occurs O x → Occurs O' x) :
    ∀ (E : List (DStep n)) (Γ : CNF n), DRefutesFrom R O Γ E → DRefutesFrom R O' Γ E
  | [], _, h => h
  | .add _ :: E, _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, fun l hl => hO _ (h2 l hl), h3, dRefutesFrom_occ_mono hO E _ h4⟩
  | .del _ :: E, _, ⟨h1, h2⟩ => ⟨h1, dRefutesFrom_occ_mono hO E _ h2⟩

/-- With every variable occurring in `F`, a refutation from `full n` is a DRAT⁻ refutation. -/
theorem dRefutes_of_full {F : CNF n} (hocc : ∀ x, Occurs F x) {E : List (DStep n)}
    (h : DRefutesFrom .RAT (full n) F E) : DRefutes .RAT F E :=
  dRefutesFrom_occ_mono (fun x _ => hocc x) E F h

/-- A DRAT⁻ refutation is a refutation from `full n`. -/
theorem full_of_dRefutes {F : CNF n} {E : List (DStep n)} (h : DRefutes .RAT F E) :
    DRefutesFrom .RAT (full n) F E :=
  dRefutesFrom_occ_mono (fun x _ => Hosting.occurs_full n x) E F h

theorem embed_refl (h : n ≤ n) (F : CNF n) : embed h F = F := by
  unfold embed
  conv_rhs => rw [← Finset.image_id (s := F)]
  refine Finset.image_congr fun C _ => ?_
  conv_rhs => rw [← Finset.image_id (s := C)]
  refine Finset.image_congr fun l _ => ?_
  rfl

/-- Every line may use each of the `n + c` variables, the `c` new ones included. -/
theorem occurs_full_new (c : ℕ) (x : Fin (n + c)) : Occurs (full (n + c)) x :=
  Hosting.occurs_full _ x

/-- The `c` new variables occur nowhere in the embedded formula. -/
theorem not_occurs_embed_new (c : ℕ) (F : CNF n) (x : Fin (n + c)) (hx : n ≤ x.val) :
    ¬ Occurs (embed (Nat.le_add_right n c) F) x := by
  rintro ⟨C, hC, b, hb⟩
  obtain ⟨C₀, -, rfl⟩ := mem_image.mp hC
  obtain ⟨l₀, -, hl⟩ := mem_image.mp hb
  have h1 := congrArg (fun l : Lit (n + c) => l.1.val) hl
  simp only [Fin.val_castLE] at h1
  have := l₀.1.isLt
  omega

/-- **A DRAT⁻ refutation is a refutation with `c` new variables**, of the same length. -/
theorem lift_spare (c : ℕ) {F : CNF n} {D : List (DStep n)} (h : DRefutes .RAT F D) :
    DRefutesFrom .RAT (full (n + c)) (embed (Nat.le_add_right n c) F)
      (D.map (mapS (Fin.castLE (Nat.le_add_right n c)))) := by
  have h1 := dRefutation_map (Fin.castLE_injective (Nat.le_add_right n c))
    ((dRefutes_iff .RAT F D).mp h)
  rw [← embed_eq_mapF] at h1
  exact dRefutesFrom_occ_mono (fun x _ => Hosting.occurs_full _ x) _ _
    ((dRefutesFrom_iff .RAT _ _ _).mpr h1)

/-! ### One new variable (Davis–Putnam) -/

/-- **One new variable is removable at polynomial cost**: the Davis–Putnam simulation
(`eliminate_spare_run`) turns `s` steps over `m + 1` variables into at most
`s · elimCost (|G| + s)` steps over `m` variables. -/
theorem oneName_dp (m : ℕ) (G : CNF m) (hG : ∀ C ∈ G, ¬ Taut C) (D : List (DStep (m + 1)))
    (hD : DRefutesFrom .RAT (full (m + 1)) (embed (Nat.le_succ m) G) D) :
    ∃ D' : List (DStep m), DRefutesFrom .RAT (full m) G D' ∧
      D'.length ≤ D.length * elimCost (G.card + D.length) := by
  classical
  have hD2 := (dRefutesFrom_iff .RAT _ D _).mp hD
  obtain ⟨Γ', hrun, he⟩ := (dRefutationOf_iff D _).mp hD2
  set p : Fin (m + 1) := Fin.last m with hp
  have hf : Function.Injective (Fin.castLE (Nat.le_succ m)) := Fin.castLE_injective _
  have hfree : ∀ C ∈ embed (Nat.le_succ m) G, ∀ l ∈ C, l.1 ≠ p := by
    intro C hC l hl e
    obtain ⟨C₀, -, rfl⟩ := mem_image.mp hC
    obtain ⟨l₀, -, rfl⟩ := mem_image.mp hl
    have := congrArg Fin.val e
    simp [hp] at this
    omega
  obtain ⟨E', hE', hl⟩ := eliminate_spare_run p (Hosting.embed_not_taut _ hG)
    (fun C _ l _ => Hosting.occurs_full _ l.1) hrun
  rw [DP_eq_self hfree, embed_eq_mapF] at hE'
  obtain ⟨E, Γ'', e, hE, hEl⟩ := run_unmap hf (V := Occurs (full m)) (fun y hy => by
      refine ⟨⟨y.val, ?_⟩, Fin.ext rfl, Hosting.occurs_full _ _⟩
      have h1 := hy.2
      have h2 := y.isLt
      have h3 : y.val ≠ m := fun h => h1 (Fin.ext (by simp [hp, h]))
      omega) E' G (DP p Γ') hE'
  have he' : (∅ : Clause m) ∈ Γ'' := by
    have := empty_mem_DP (p := p) he
    rw [e] at this
    exact empty_mem_mapF.mp this
  refine ⟨E, (dRefutesFrom_iff .RAT _ E _).mpr ((dRefutationOf_iff E _).mpr ⟨Γ'', hE, he'⟩), ?_⟩
  rw [hEl]
  refine hl.trans (Nat.mul_le_mul_left _ (elimCost_mono ?_))
  have : (embed (Nat.le_succ m) G).card ≤ G.card := card_image_le
  omega

theorem elimCost_le (M : ℕ) : elimCost M ≤ 20 * (M + 1) ^ 3 := by
  unfold elimCost dpCard
  nlinarith [Nat.zero_le M]

/-! ### The bound, and `c` new variables -/

/-- The cost of removing one new variable, as a function of `|F| + s`. -/
def spareStep (x : ℕ) : ℕ := 21 * (x + 1) ^ 4

/-- The cost of removing `c` new variables: the `c`-th iterate of `spareStep`, a polynomial of
degree `4^c`. -/
def spareBound (c : ℕ) : ℕ → ℕ := spareStep^[c]

theorem spareStep_mono : Monotone spareStep := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem spareBound_mono (c : ℕ) : Monotone (spareBound c) := spareStep_mono.iterate c

theorem polyBound_spareStep : PolyBound spareStep := ⟨21, 4, fun _ => le_rfl⟩

theorem polyBound_spareBound (c : ℕ) : PolyBound (spareBound c) := by
  induction c with
  | zero => exact InPlaceER.polyBound_id
  | succ c ih =>
    have h := InPlaceER.polyBound_comp ih polyBound_spareStep
    have e : spareBound (c + 1) = fun x => spareBound c (spareStep x) :=
      funext fun x => Function.iterate_succ_apply spareStep c x
    rw [e]
    exact h

/-- One new variable removed, in the form that composes: `f + s' ≤ spareStep (f + s)` for every
`f ≥ |G|`. -/
theorem oneName_step (m : ℕ) (G : CNF m) (hG : ∀ C ∈ G, ¬ Taut C) (D : List (DStep (m + 1)))
    (hD : DRefutesFrom .RAT (full (m + 1)) (embed (Nat.le_succ m) G) D) (f : ℕ)
    (hf : G.card ≤ f) :
    ∃ D' : List (DStep m), DRefutesFrom .RAT (full m) G D' ∧
      f + D'.length ≤ spareStep (f + D.length) := by
  obtain ⟨D', hD', hl⟩ := oneName_dp m G hG D hD
  refine ⟨D', hD', ?_⟩
  set y := f + D.length + 1 with hy
  have h1 : D'.length ≤ y * (20 * y ^ 3) :=
    hl.trans (Nat.mul_le_mul (by omega)
      ((elimCost_mono (show G.card + D.length ≤ f + D.length by omega)).trans (elimCost_le _)))
  have h2 : f ≤ y ^ 4 := (Nat.le_self_pow (by norm_num) y).trans' (by omega)
  have e : y * (20 * y ^ 3) = 20 * y ^ 4 := by ring
  show f + D'.length ≤ 21 * (f + D.length + 1) ^ 4
  rw [← hy]
  omega

/-- **Removing `c` new variables**: a DRAT refutation of `F` read over `n + c` variables (all
usable) with `s` steps gives a DRAT refutation of `F` over its `n` variables (all usable) with
`s'` steps, `|F| + s' ≤ spareBound c (|F| + s)`. -/
theorem eliminate_spares (F : CNF n) (hF : ∀ C ∈ F, ¬ Taut C) :
    ∀ (c : ℕ) (D : List (DStep (n + c))),
      DRefutesFrom .RAT (full (n + c)) (embed (Nat.le_add_right n c) F) D →
      ∃ D' : List (DStep n), DRefutesFrom .RAT (full n) F D' ∧
        F.card + D'.length ≤ spareBound c (F.card + D.length) := by
  intro c
  induction c with
  | zero =>
    intro D hD
    refine ⟨D, ?_, le_rfl⟩
    rwa [embed_refl] at hD
  | succ c ih =>
    intro D hD
    have hG := Hosting.embed_not_taut (Nat.le_add_right n c) hF
    have hD' : DRefutesFrom .RAT (full (n + c + 1))
        (embed (Nat.le_succ (n + c)) (embed (Nat.le_add_right n c) F)) D := by
      rw [Hosting.embed_embed]
      exact hD
    obtain ⟨D1, hD1, hl1⟩ := oneName_step (n + c) _ hG D hD' F.card card_image_le
    obtain ⟨D', hD', hl'⟩ := ih D1 hD1
    refine ⟨D', hD', hl'.trans ?_⟩
    have := spareBound_mono c hl1
    unfold spareBound at this ⊢
    rwa [Function.iterate_succ_apply]

/-! ### Corollary 8(iii) -/

/-- The simulation, read with `c` new variables. -/
theorem dratSpare_of_dratSimulatesER {q : ℕ → ℕ} (hq : DratSimulatesER q) (c : ℕ) :
    DratSpareSimulatesER c q := by
  intro n N h F hF hocc E hE
  obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
  exact ⟨_, lift_spare c hD, by rw [List.length_map]; exact hl⟩

/-- `c` new variables removed: a simulation with bound `q ≤ C (x + 1)^k` gives one with bound
`spareBound c (x + C (x + 1)^k)`. -/
theorem dratSimulatesER_of_dratSpare {c C k : ℕ} {q : ℕ → ℕ} (hC : ∀ x, q x ≤ C * (x + 1) ^ k)
    (hq : DratSpareSimulatesER c q) :
    DratSimulatesER fun x => spareBound c (x + C * (x + 1) ^ k) := by
  intro n N h F hF hocc E hE
  obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
  obtain ⟨D', hD', hl'⟩ := eliminate_spares F hF c D hD
  refine ⟨D', dRefutes_of_full hocc hD', ?_⟩
  have h1 : F.card + D.length ≤ N + F.card + erSize E + C * (N + F.card + erSize E + 1) ^ k := by
    have := hl.trans (hC _)
    omega
  have := spareBound_mono c h1
  show D'.length ≤ spareBound c (N + F.card + erSize E + C * (N + F.card + erSize E + 1) ^ k)
  omega

/-- **Corollary 8(iii).** For every constant `c`, DRAT⁻ polynomially simulates extended resolution
iff DRAT with `c` new variables does. -/
theorem dratSimulatesER_iff_spare (c : ℕ) :
    (∃ q, Poly q ∧ DratSimulatesER q) ↔ ∃ q, Poly q ∧ DratSpareSimulatesER c q := by
  constructor
  · rintro ⟨q, hp, hq⟩
    exact ⟨q, hp, dratSpare_of_dratSimulatesER hq c⟩
  · rintro ⟨q, ⟨C, k, hC⟩, hq⟩
    refine ⟨_, ?_, dratSimulatesER_of_dratSpare hC hq⟩
    obtain ⟨C', k', h'⟩ := InPlaceER.polyBound_comp (polyBound_spareBound c)
      (InPlaceER.polyBound_add InPlaceER.polyBound_id (f := id) (g := fun x => C * (x + 1) ^ k)
        ⟨C, k, fun _ => le_rfl⟩)
    exact ⟨C', k', h'⟩

/-! ### Sanity checks on `DratSpareSimulatesER` -/

/-- For `c = 0`, `DratSpareSimulatesER` is `DratSimulatesER`. -/
theorem dratSpareSimulatesER_zero_iff (q : ℕ → ℕ) :
    DratSpareSimulatesER 0 q ↔ DratSimulatesER q := by
  constructor
  · intro hq n N h F hF hocc E hE
    obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
    rw [embed_refl] at hD
    exact ⟨D, dRefutes_of_full hocc hD, hl⟩
  · intro hq n N h F hF hocc E hE
    obtain ⟨D, hD, hl⟩ := hq n N h F hF hocc E hE
    refine ⟨D, ?_, hl⟩
    rw [embed_refl]
    exact full_of_dRefutes hD

/-- **DRAT with one new variable polynomially simulates ER** (bound `q`), as first stated: the
DRAT refutation is over `n + 1` variables, the last one occurring nowhere in `F`. -/
def DratOneSpareSimulatesER (q : ℕ → ℕ) : Prop := ∀ (n N : ℕ) (h : n ≤ N) (F : CNF n),
  (∀ C ∈ F, ¬ Taut C) → (∀ x, Occurs F x) → ∀ E, ERRefutes (embed h F) E →
    ∃ D : List (DStep (n + 1)), DRefutesFrom .RAT (full (n + 1)) (embed (Nat.le_succ n) F) D ∧
      D.length ≤ q (N + F.card + erSize E)

/-- For `c = 1`, `DratSpareSimulatesER` is `DratOneSpareSimulatesER`. -/
theorem dratSpareSimulatesER_one_iff (q : ℕ → ℕ) :
    DratSpareSimulatesER 1 q ↔ DratOneSpareSimulatesER q := Iff.rfl

end ConstantSpare

/-- `ConstantSpare.dratSimulatesER_iff_spare`. -/
theorem Bridge.dratSimulatesER_iff_spare : DratSimulatesERIffSpare :=
  ConstantSpare.dratSimulatesER_iff_spare

end Redundancy
