import Redundancy.Bridge.Main
import Redundancy.InPlace.BoundedDefinitionsLowerBound
import Redundancy.OtherSystems.LowDegreeProxies

/-!
# Bounded definitions, resolution over polynomials, proxies

Corollary 12 (in-place extended resolution whose definitions are simple), and two supporting
statements that are not in the paper (resolution over polynomials of degree `r`, extended resolution
with low-degree proxies), translated from the library to the statements of `Statement.lean`.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

variable {n : ℕ}

/-- **A labelled in-place run on clauses is a labelled run on faces**, step for step (as
`RedB.erNames_bridge`). -/
theorem delERL_of_inPlaceERL {α : Type} {ι : Fin n → α}
    {κ : (Bool → Bool → Bool) → α → α → α} {ok : α → Prop} {X : Finset (Fin n)} {F Γ : CNF n}
    {lab : Fin n → α} {k : ℕ} (hF : ∀ C ∈ F, ¬ Taut C) (h : InPlaceERLabelled ι κ ok X F Γ lab k) :
    (∀ C ∈ Γ, ¬ Taut C) ∧
      ∃ e, BoundedDefinitions.DelERL ι κ ok (Clausal.pats F) (Clausal.pats Γ) lab k e := by
  induction h with
  | start => exact ⟨hF, 0, .start⟩
  | @res Γ lab k C _ hs ih =>
    obtain ⟨hΓ, e, h'⟩ := ih
    refine ⟨fun D hD => ?_, e, ?_⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hs.1
      · exact hΓ D hD
    · rw [show Clausal.pats (insert C Γ) = _ from Clausal.Parity.pats_insert hs.1]
      exact .sieve h' (Clausal.Parity.resStep_sieve hΓ hs)
  | @del Γ lab k C _ hC ih =>
    obtain ⟨hΓ, e, h'⟩ := ih
    refine ⟨fun D hD => hΓ D (Finset.mem_of_mem_erase hD), e, ?_⟩
    rw [show Clausal.pats (Γ.erase C) = _ from Clausal.Parity.pats_erase (hΓ C hC)]
    exact .del _ h'
  | @define Γ lab k z a b g _ _ ha hb hzΓ hok ih =>
    obtain ⟨hΓ, e, h'⟩ := ih
    refine ⟨fun D hD => ?_, e + 1, ?_⟩
    · rcases Finset.mem_union.mp hD with hD | hD
      · exact hΓ D hD
      · rw [show defClauses z a b g = _ from Clausal.Parity.defClauses_eq z a b g] at hD
        exact Clausal.Parity.image_clauseOf_taut _ D hD
    · have hu : Clausal.pats (Γ ∪ defClauses z a b g) = Clausal.pats Γ ∪ defBlankets z a b g := by
        have e2 : defClauses z a b g = (defBlankets z a b g).image Clausal.clauseOf :=
          Clausal.Parity.defClauses_eq z a b g
        exact (Clausal.Parity.pats_union Γ (defClauses z a b g)).trans
          (by rw [e2, Clausal.Parity.pats_image_clauseOf])
      rw [hu]
      exact .define z a b g h' ha hb
        (fun Q hQ hzQ => hzΓ (Clausal.Parity.mem_vars.mp (Clausal.Parity.mem_vars_of_support hQ
            hzQ))) hok

/-- **Audit: soundness of the labels.** -/
theorem Bridge.inPlaceERLabelled_sound : InPlaceERLabelledSound := by
  intro n α ι κ ok X F Γ lab k h
  induction h with
  | start => exact .start
  | res _ hs ih => exact .res ih hs
  | del C _ hC ih => exact .del C ih hC
  | define z a b g _ hz ha hb hzΓ _ ih => exact .define z a b g ih hz ha hb hzΓ

/-- **Audit: every in-place ER run carries the labels** (with `ok` always true). -/
theorem Bridge.inPlaceERLabelled_complete : InPlaceERLabelledComplete := by
  intro n X F Γ k h
  induction h with
  | start => exact ⟨_, .start⟩
  | res _ hs ih =>
    obtain ⟨φ, h'⟩ := ih
    exact ⟨φ, .res h' hs⟩
  | del C _ hC ih =>
    obtain ⟨φ, h'⟩ := ih
    exact ⟨φ, .del C h' hC⟩
  | define z a b g _ hz ha hb hzΓ ih =>
    obtain ⟨φ, h'⟩ := ih
    exact ⟨_, .define z a b g h' hz ha hb hzΓ trivial⟩

theorem isAffineGate_gateLin {g : Bool → Bool → Bool} (h : IsAffineGate g) :
    ERDegree.gateLin g = true := by
  unfold ERDegree.gateLin
  rw [h]
  simp

/-- **Audit: in-place Gaussian elimination is in the degree-1 class.** -/
theorem Bridge.affineInPlace_degreeOne : AffineInPlaceDegreeOne := by
  intro n X F Γ k h
  suffices H : ∃ φ, (∀ x, F2DegreeLE 1 fun v => if φ x v then 1 else 0) ∧
      InPlaceERLabelled (fun x v => v x) (fun g f₁ f₂ v => g (f₁ v) (f₂ v))
        (fun f => F2DegreeLE 1 fun v => if f v then 1 else 0) X F Γ φ k by
    obtain ⟨φ, -, h'⟩ := H
    exact ⟨φ, h'⟩
  induction h with
  | start => exact ⟨_, fun x => BoundedDefinitions.degLE_var x, .start⟩
  | res _ hs ih =>
    obtain ⟨φ, hφ, h'⟩ := ih
    exact ⟨φ, hφ, .res h' hs⟩
  | del C _ hC ih =>
    obtain ⟨φ, hφ, h'⟩ := ih
    exact ⟨φ, hφ, .del C h' hC⟩
  | @define Γ k z a b g _ hz ha hb hzΓ hg ih =>
    obtain ⟨φ, hφ, h'⟩ := ih
    have hnew : F2DegreeLE 1 fun v => if g (φ a v) (φ b v) then 1 else 0 :=
      BoundedDefinitions.degLE_gate_of_lin (isAffineGate_gateLin hg) (hφ a) (hφ b)
    refine ⟨_, fun x => ?_, .define z a b g h' hz ha hb hzΓ hnew⟩
    by_cases hx : x = z
    · rw [hx, Function.update_self]; exact hnew
    · rw [Function.update_of_ne hx]; exact hφ x

/-- **Audit: `D` is linear.** -/
theorem Bridge.boundedERDegree_linear : BoundedERDegreeLinear := fun _ N hP =>
    Cnf.Sparse.pcDegree_linear hP N

/-- **The lower bound for a set of faces with the three good events.** -/
theorem lowerBoundInPlaceBounded_of {P N : ℕ} {G : Finset (Pattern (N * 3))}
    (hl : Cnf.Sparse.ERLocalGoodF P N G) (hd : Cnf.Sparse.ERDegGoodF P N G)
    (hh : Cnf.Sparse.ERDepthGoodF P N G) : LowerBoundInPlaceBoundedDefinitions P N (Systems.cnfOf
        G) := by
  intro t s X Γ k hs h8 hΓ hrun
  have hle := Nat.le_add_right (N * 3) t
  have hemb : embed hle (Systems.cnfOf G) =
      Systems.cnfOf (G.image (Pattern.lift (cubeEmb hle))) := Systems.embed_cnfOf hle G
  have hFt : ∀ C ∈ embed hle (Systems.cnfOf G), ¬ Taut C := by
    rw [hemb]; exact Systems.not_tautology_cnfOf _
  have hbase : Clausal.pats (embed hle (Systems.cnfOf G)) =
      G.image (Pattern.lift (cubeEmb hle)) := by
    rw [hemb]; exact Systems.pats_cnfOf _
  have hemp : Pattern.empty (N * 3 + t) ∈ Clausal.pats Γ := by
    rw [Clausal.mem_pats, Clausal.clauseOf_empty]
    exact hΓ
  have hcard : (Systems.cnfOf G).card = G.card :=
    Finset.card_image_of_injective _ Clausal.clauseOf_injective
  rw [hcard]
  rcases hrun with ⟨c, hc⟩ | ⟨φ, hφ⟩ | ⟨h, rfl, δ, hδ⟩
  · obtain ⟨-, e, hr⟩ := delERL_of_inPlaceERL hFt hc
    rw [hbase] at hr
    exact BoundedDefinitions.DelERL.local_lowerBound hl hs h8 hr hemp
  · obtain ⟨-, e, hr⟩ := delERL_of_inPlaceERL hFt hφ
    rw [hbase] at hr
    exact BoundedDefinitions.DelERL.deg_lowerBound hd hs h8 hr hemp
  · obtain ⟨-, e, hr⟩ := delERL_of_inPlaceERL hFt hδ
    rw [hbase] at hr
    exact BoundedDefinitions.DelERL.depth_lowerBound hh h8 hr hemp

open Classical in
/-- From `randomRegular3Cnf_boundedER_lowerBound` and `lowerBoundInPlaceBounded_of`, moved to
clauses by `cnfOf` (`simpleRegularSet = (fSimpleSet).image cnfOf`). -/
theorem Bridge.randomRegular3Cnf_inPlaceBoundedLowerBound :
    RandomRegular3CnfInPlaceBoundedLowerBound := by
  intro P hP ε hε
  filter_upwards [Redundancy.Regular.randomRegular3Cnf_boundedER_lowerBound hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hmem : ∀ G ∈ Redundancy.Regular.fSimpleSet P N,
      SimpleRegular P N (Systems.cnfOf G) := fun G hG =>
    Systems.mem_simpleRegularSet.mp (Finset.mem_image_of_mem _ hG)
  obtain ⟨⟨G₀, hG₀⟩, hN2⟩ := hN
  refine ⟨⟨_, hmem G₀ hG₀⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  exact_mod_cast Finset.card_le_card_of_injOn Systems.cnfOf
    (fun G hG => by
      obtain ⟨hG1, hu, hl, hd, hh⟩ := mem_filter.mp hG
      exact mem_filter.mpr ⟨mem_univ _, hmem G hG1,
        fun v => Systems.unsat_cnfOf_of_not_satF hu v, lowerBoundInPlaceBounded_of hl hd hh⟩)
    (fun _ _ _ _ h => Systems.cnfOf_injective h)

section PangRuler

variable {n : ℕ}

/-- `Res(PC_r)` here is 's `SDeriv`, rule for rule. -/
theorem resPCrDerivation_sDeriv {r : ℕ} {F : CNF n} :
    ∀ {L : List (ResPCLine n)}, ResPCDerivation r F L → ResPC.SDeriv r F L
  | _, .nil => .nil
  | _, .cons hd hs h => .cons hd hs (resPCrDerivation_sDeriv h)

/-- **The `Res(PC_r)` lower bound for a set of faces with the good event of ** -/
theorem lowerBoundResPC_of {P N : ℕ} {G : Finset (Pattern (N * 3))}
    (hG : ∀ (r e : ℕ) (L : List (DegreeSize.PLine (N * 3))), 1 ≤ r → e ≤ 3 * r →
      8 * r ≤ Cnf.Sparse.pcDegree P N → DegreeSize.PRefutation r e G L →
      Real.exp (((Cnf.Sparse.pcDegree P N / (4 * r) : ℕ) : ℝ) /
        (2 * ((8 * (28 * (108 * P) ^ (4 * P + 1)) : ℕ) : ℝ) ^ r)) ≤ L.length) :
    LowerBoundResPC P N (Systems.cnfOf G) := by
  intro r L hr h8 hL
  obtain ⟨Lp, hLp, hlen⟩ :=
    ResPC.SRefutes.pRefutation hr ⟨resPCrDerivation_sDeriv hL.1, hL.2⟩
  have h1 := hG r r Lp hr (by omega) h8 hLp
  have h2 : (Lp.length : ℝ) ≤ 2 * (L.length : ℝ) := by exact_mod_cast hlen
  exact h1.trans h2

open Classical in
/-- **`Res(PC_r)` on the regular model.** From `ResPC.uniform_simpleRegular_pcr_size`. -/
theorem Bridge.randomRegular3Cnf_resPCLowerBound : RandomRegular3CnfResPCLowerBound := by
  intro P hP ε hε
  filter_upwards [ResPC.uniform_simpleRegular_pcr_size hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hmem : ∀ G ∈ Redundancy.Regular.fSimpleSet P N,
      SimpleRegular P N (Systems.cnfOf G) := fun G hG =>
    Systems.mem_simpleRegularSet.mp (Finset.mem_image_of_mem _ hG)
  obtain ⟨⟨G₀, hG₀⟩, hN2⟩ := hN
  refine ⟨⟨_, hmem G₀ hG₀⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  exact_mod_cast Finset.card_le_card_of_injOn Systems.cnfOf
    (fun G hG => by
      obtain ⟨hG1, hu, hfl⟩ := mem_filter.mp hG
      exact mem_filter.mpr ⟨mem_univ _, hmem G hG1,
        fun v => Systems.unsat_cnfOf_of_not_satF hu v,
          lowerBoundResPC_of fun r e L h1 h2 h3 h4 => by exact_mod_cast hfl r e L h1 h2 h3 h4⟩)
    (fun _ _ _ _ h => Systems.cnfOf_injective h)

/-- The indicator of a falsified clause is the library's `clFalse`. -/
theorem clauseIndicator_eq_clFalse (C : Clause n) : clauseIndicator C = LowDegreeProxy.clFalse C :=
    by
  funext v
  unfold clauseIndicator LowDegreeProxy.clFalse Satisfies
  by_cases h : ∀ l ∈ C, v l.1 ≠ l.2
  · rw [if_pos h, if_neg]
    rintro ⟨l, hl, e⟩
    exact h l hl e
  · rw [if_neg h, if_pos]
    by_contra h'
    exact h fun l hl e => h' ⟨l, hl, e⟩

/-- `LowIdeal` is the library's `clIdeal`. -/
theorem lowIdeal_eq (F : CNF n) (c : ℕ) : LowIdeal F c = LowDegreeProxy.clIdeal F c := by
  unfold LowIdeal LowDegreeProxy.clIdeal
  simp only [clauseIndicator_eq_clFalse]
  rfl

/-- **The proxy lower bound for a set of faces with the good event of ** -/
theorem lowerBoundERProxy_of {P N : ℕ} {G : Finset (Pattern (N * 3))} (hG :
    LowDegreeProxy.ProxyGoodF P N G) :
    LowerBoundERProxy P N (Systems.cnfOf G) := by
  intro t d c E hd h8 hc hE hprox
  obtain ⟨Ψ, hin, hdeg, hdefs⟩ := hprox
  have hcard : (Systems.cnfOf G).card = G.card :=
    Finset.card_image_of_injective _ Clausal.clauseOf_injective
  rw [hcard]
  refine hG t d c E Ψ hd h8 hc hE ⟨hin, hdeg, ?_⟩
  intro z a b hm
  have := hdefs z a b hm
  rw [lowIdeal_eq, LowDegreeProxy.clIdeal_cnfOf] at this
  exact this

open Classical in
/-- From `LowDegreeProxy.uniform_simpleRegular_proxy_lowerBound`. -/
theorem Bridge.randomRegular3Cnf_erProxyLowerBound : RandomRegular3CnfERProxyLowerBound := by
  intro P hP ε hε
  filter_upwards [LowDegreeProxy.uniform_simpleRegular_proxy_lowerBound hP hε] with N hN
  have hset : (univ.filter fun F : CNF (N * 3) => SimpleRegular P N F) =
      Systems.simpleRegularSet P N := by
    ext F
    rw [mem_filter, Systems.mem_simpleRegularSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hmem : ∀ G ∈ Redundancy.Regular.fSimpleSet P N,
      SimpleRegular P N (Systems.cnfOf G) := fun G hG =>
    Systems.mem_simpleRegularSet.mp (Finset.mem_image_of_mem _ hG)
  obtain ⟨⟨G₀, hG₀⟩, hN2⟩ := hN
  refine ⟨⟨_, hmem G₀ hG₀⟩, ?_⟩
  rw [hset, Systems.card_simpleRegularSet]
  refine hN2.trans ?_
  exact_mod_cast Finset.card_le_card_of_injOn Systems.cnfOf
    (fun G hG => by
      obtain ⟨hG1, hu, hfl⟩ := mem_filter.mp hG
      exact mem_filter.mpr ⟨mem_univ _, hmem G hG1,
        fun v => Systems.unsat_cnfOf_of_not_satF hu v, lowerBoundERProxy_of hfl⟩)
    (fun _ _ _ _ h => Systems.cnfOf_injective h)

/-- **Audit: the degree class is inside the proxy class.** -/
theorem Bridge.exactIsProxy : ExactIsProxy := by
  intro n N d c h F E hE
  obtain ⟨Ψ, h1, h2, h3⟩ := hE
  exact ⟨Ψ, h1, h2, fun z a b hm => by rw [h3 z a b hm]; exact Submodule.zero_mem _⟩

/-- **The proxy class is strictly larger** (`LowDegreeProxy.chain_proxy`,
`LowDegreeProxy.chain_not_deg`). -/
theorem Bridge.proxyStrict : ProxyStrict := by
  intro m
  refine ⟨m + 3 + (m + 3), Nat.le_add_right _ _, Systems.cnfOf {LowDegreeProxy.chainQ m},
    LowDegreeProxy.chain m (m + 1), LowDegreeProxy.yi m (m + 1), ?_, ?_, ?_, ?_⟩
  · simp [Systems.cnfOf]
  · have hP := LowDegreeProxy.chain_proxy m
    refine ⟨LowDegreeProxy.chainΨ m, hP.input, hP.deg, fun z a b hm => ?_⟩
    have := hP.defs z a b hm
    rw [lowIdeal_eq, LowDegreeProxy.clIdeal_cnfOf]
    exact this
  · exact ⟨LowDegreeProxy.chainΦ m, LowDegreeProxy.chainΦ_input m,
      fun z a b hm => LowDegreeProxy.chainΦ_exact m z a b hm⟩
  · intro Ψ hin hex
    exact LowDegreeProxy.chain_not_deg m Ψ hin (fun z a b hm => hex z a b hm)

end PangRuler

end Redundancy
