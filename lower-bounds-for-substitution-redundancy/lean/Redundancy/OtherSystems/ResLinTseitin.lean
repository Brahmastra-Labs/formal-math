import Redundancy.OtherSystems.ParityER
import Redundancy.OtherSystems.ResLin
import Redundancy.Systems.SubstitutionRedundancy

/-!
# Res(⊕) refutes Tseitin formulas

Odd Tseitin formulas have linear-size Res(⊕) refutations. Serves Proposition 11(a).
-/

namespace Redundancy

open SolverCertificates

section ResXorTseitin

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The system of a parity system's blankets, as patterns (the axioms of Res(⊕) and of the
sieve are the same blankets). -/
noncomputable def ParityBoard.xorBoard (T : ParityBoard n ι) : Finset (Pattern n) :=
  (T.blockerList.map Blocker.toPattern).toFinset

/-- The parity equation of the constraint `u`: its three variables sum to `charge u`, the
forbidden parity. Its solutions are exactly the corners the constraint's blankets cover. -/
def ParityBoard.xorEq (T : ParityBoard n ι) (u : ι) : XorEq n :=
  ⟨Pi.single (T.i u) 1 + Pi.single (T.j u) 1 + Pi.single (T.k u) 1, bitVal (T.charge u)⟩

omit [Fintype ι] in
theorem ParityBoard.xorEq_holds_iff (T : ParityBoard n ι) (u : ι) (v : Vertex n) :
    (T.xorEq u).Holds v ↔ ((v (T.i u) ^^ v (T.j u)) ^^ v (T.k u)) = T.charge u := by
  unfold XorEq.Holds ParityBoard.xorEq
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_single_mul_bitVal]
  generalize v (T.i u) = a
  generalize v (T.j u) = b
  generalize v (T.k u) = c
  generalize T.charge u = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The blanket of `u` with `x_{i u} = a`, `x_{j u} = b` (and `x_{k u}` of the forbidden
parity). -/
def ParityBoard.blanket (T : ParityBoard n ι) (u : ι) (a b : Bool) : Blocker n :=
  ⟨T.i u, T.j u, T.k u, T.hij u, T.hik u, T.hjk u, a, b, (a ^^ b) ^^ T.charge u⟩

theorem ParityBoard.blanket_mem_xorBoard (T : ParityBoard n ι) (u : ι) (a b : Bool) :
    (T.blanket u a b).toPattern ∈ T.xorBoard := by
  refine List.mem_toFinset.mpr (List.mem_map_of_mem ((T.mem_blockerList _).mpr ⟨u, ?_⟩))
  refine Blocker.mem_parityClass.mpr ⟨rfl, rfl, rfl, ?_⟩
  simp only [ParityBoard.blanket]
  cases a <;> cases b <;> cases T.charge u <;> rfl

omit [Fintype ι] in
theorem ParityBoard.blanket_covers (T : ParityBoard n ι) (u : ι) (a b : Bool) (v : Vertex n)
    (ha : v (T.i u) = a) (hb : v (T.j u) = b) (hx : (T.xorEq u).Holds v) :
    (T.blanket u a b).toPattern.toXorLine.Sol v := by
  rw [Pattern.sol_toXorLine, Blocker.toPattern_covers_iff]
  rw [ParityBoard.xorEq_holds_iff, ha, hb] at hx
  refine ⟨ha, hb, ?_⟩
  show v (T.k u) = ((a ^^ b) ^^ T.charge u)
  rw [← hx]
  cases a <;> cases b <;> cases v (T.k u) <;> rfl

/-- **One constraint's equation from its four blankets**: split on `x_{i u}`, then on
`x_{j u}`. -/
noncomputable def ParityBoard.vertexTree (T : ParityBoard n ι) (u : ι) :
    XorTree T.xorBoard [T.xorEq u] :=
  XorTree.merge (XorEq.unit (T.i u) false)
    (XorTree.merge (A := XorEq.unit (T.i u) false :: [T.xorEq u]) (XorEq.unit (T.j u) false)
      (.ax (T.blanket_mem_xorBoard u false false))
      (.ax (T.blanket_mem_xorBoard u false true))
      (fun v hv he => by
        simp only [XorLine.sol_cons, XorEq.unit_holds_iff, XorLine.sol_nil] at hv he
        exact T.blanket_covers u _ _ v hv.1 he hv.2.1)
      (fun v hv he => by
        simp only [XorLine.sol_cons, XorEq.unit_holds_iff, XorLine.sol_nil,
          Bool.not_eq_false] at hv he
        exact T.blanket_covers u _ _ v hv.1 he hv.2.1))
    (XorTree.merge (A := XorEq.unit (T.i u) true :: [T.xorEq u]) (XorEq.unit (T.j u) false)
      (.ax (T.blanket_mem_xorBoard u true false))
      (.ax (T.blanket_mem_xorBoard u true true))
      (fun v hv he => by
        simp only [XorLine.sol_cons, XorEq.unit_holds_iff, XorLine.sol_nil] at hv he
        exact T.blanket_covers u _ _ v hv.1 he hv.2.1)
      (fun v hv he => by
        simp only [XorLine.sol_cons, XorEq.unit_holds_iff, XorLine.sol_nil,
          Bool.not_eq_false] at hv he
        exact T.blanket_covers u _ _ v hv.1 he hv.2.1))
    (fun v hv he => by
      simp only [XorLine.sol_cons, XorEq.unit_holds_iff, XorLine.sol_nil] at hv he ⊢
      exact ⟨he, hv.1, trivial⟩)
    (fun v hv he => by
      simp only [XorLine.sol_cons, XorEq.unit_holds_iff, XorLine.sol_nil,
        Bool.not_eq_false] at hv he ⊢
      exact ⟨he, hv.1, trivial⟩)

theorem ParityBoard.size_vertexTree (T : ParityBoard n ι) (u : ι) :
    (T.vertexTree u).size = 13 := by
  simp [ParityBoard.vertexTree, XorTree.size]

theorem ParityBoard.leaves_vertexTree (T : ParityBoard n ι) (u : ι) :
    (T.vertexTree u).leaves = 4 := by
  simp [ParityBoard.vertexTree, XorTree.leaves]

/-- The running total of Gaussian elimination over the constraints of `l`: the sum of their
left sides, with right side `1 + ∑ (charge u + 1)`. The empty total is the trivial line
`0 = 1` (no solutions). -/
def ParityBoard.accEq (T : ParityBoard n ι) : List ι → XorEq n
  | [] => ⟨0, 1⟩
  | u :: l => ⟨(T.xorEq u).coef + (T.accEq l).coef, (T.accEq l).rhs + (T.xorEq u).rhs + 1⟩

omit [Fintype ι] in
theorem ParityBoard.accEq_coef (T : ParityBoard n ι) (l : List ι) :
    (T.accEq l).coef = (l.map fun u => (T.xorEq u).coef).sum := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [ParityBoard.accEq, ih]

omit [Fintype ι] in
theorem ParityBoard.accEq_rhs (T : ParityBoard n ι) (l : List ι) :
    (T.accEq l).rhs = 1 + (l.map fun u => (T.xorEq u).rhs + 1).sum := by
  induction l with
  | nil => simp [ParityBoard.accEq]
  | cons u l ih => simp only [ParityBoard.accEq, ih, List.map_cons, List.sum_cons]; ring

theorem holds_add_of_not (e f : XorEq n) (v : Vertex n)
    (h : (⟨e.coef + f.coef, f.rhs + e.rhs + 1⟩ : XorEq n).Holds v) (he : ¬ e.Holds v) :
    f.Holds v := by
  unfold XorEq.Holds at *
  dsimp only at h
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] at h
  generalize ∑ i, e.coef i * bitVal (v i) = s at h he
  generalize ∑ i, f.coef i * bitVal (v i) = t at h ⊢
  generalize e.rhs = r at h he
  generalize f.rhs = q at h ⊢
  revert s t r q
  decide

/-- **Gaussian elimination as a tree-like Res(⊕) derivation**: one derived merge per
constraint. `P₀` is any blanket of the system, used once to start from the trivial line. -/
noncomputable def ParityBoard.accTree (T : ParityBoard n ι) {P₀ : Pattern n}
    (hP₀ : P₀ ∈ T.xorBoard) : (l : List ι) → XorTree T.xorBoard [T.accEq l]
  | [] => .weaken (.ax hP₀) fun v hv => by
      simp only [XorLine.sol_cons, XorLine.sol_nil, and_true] at hv
      exfalso
      unfold XorEq.Holds ParityBoard.accEq at hv
      simp at hv
  | u :: l => XorTree.merge (T.xorEq u) (T.vertexTree u) (T.accTree hP₀ l)
      (fun v _ he => by simpa using he)
      (fun v hv he => by
        simp only [XorLine.sol_cons, XorLine.sol_nil, and_true] at hv ⊢
        exact holds_add_of_not _ _ v hv he)

theorem ParityBoard.size_accTree (T : ParityBoard n ι) {P₀ : Pattern n}
    (hP₀ : P₀ ∈ T.xorBoard) (l : List ι) : (T.accTree hP₀ l).size = 16 * l.length + 2 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [ParityBoard.accTree, XorTree.size_merge, ih, T.size_vertexTree, List.length_cons]
    ring

theorem ParityBoard.leaves_accTree (T : ParityBoard n ι) {P₀ : Pattern n}
    (hP₀ : P₀ ∈ T.xorBoard) (l : List ι) : (T.accTree hP₀ l).leaves = 4 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [ParityBoard.accTree, XorTree.leaves_merge, ih, T.leaves_vertexTree,
      List.length_cons]
    ring

/-- If every variable is read an even number of times, the left sides of all constraint
equations add up to `0`. -/
theorem ParityBoard.sum_xorEq_coef_of_even (T : ParityBoard n ι)
    (hev : ∀ x, Even (T.readers x).card) : ∑ u, (T.xorEq u).coef = 0 := by
  have h := T.sum_triples (fun x => (Pi.single x (1 : ZMod 2) : Fin n → ZMod 2))
  simp only [ParityBoard.xorEq]
  rw [h]
  refine Finset.sum_eq_zero fun x _ => ?_
  obtain ⟨k, hk⟩ := hev x
  rw [hk, add_nsmul]
  funext y
  simp only [Pi.add_apply, Pi.zero_apply]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

/-- The right sides: `∑ (charge u + 1)` counts the odd-charge vertices mod 2. -/
theorem ParityBoard.sum_xorEq_rhs (T : ParityBoard n ι) :
    ∑ u, ((T.xorEq u).rhs + 1) = (T.oddVertices.card : ZMod 2) := by
  rw [ParityBoard.oddVertices, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [ParityBoard.xorEq]
  cases T.charge u <;> decide

/-- **Even reads, odd charge: a linear-size tree-like Res(⊕) refutation.** If every variable is
read by an even number of the `|V|` constraints and an odd number of them ask for an odd sum,
there is a tree-like Res(⊕) refutation with exactly `16 |V| + 3` lines and `4 |V| + 1` leaves
(every line has at most three equations). -/
theorem ParityBoard.exists_xorTree_of_even (T : ParityBoard n ι)
    (hev : ∀ x, Even (T.readers x).card) (hodd : Odd T.oddVertices.card) :
    ∃ t : XorTree T.xorBoard [], t.size = 16 * Fintype.card ι + 3 ∧
      t.leaves = 4 * Fintype.card ι + 1 := by
  obtain ⟨u₀, -⟩ := Finset.card_pos.mp hodd.pos
  have hP₀ := T.blanket_mem_xorBoard u₀ false false
  have hall : ∀ v, (T.accEq (Finset.univ : Finset ι).toList).Holds v := by
    intro v
    have hc : (T.accEq (Finset.univ : Finset ι).toList).coef = 0 := by
      rw [T.accEq_coef, Finset.sum_map_toList, T.sum_xorEq_coef_of_even hev]
    have hr : (T.accEq (Finset.univ : Finset ι).toList).rhs = 0 := by
      rw [T.accEq_rhs, Finset.sum_map_toList, T.sum_xorEq_rhs,
        (ZMod.natCast_eq_one_iff_odd).mpr hodd]
      decide
    unfold XorEq.Holds
    rw [hc, hr]
    simp
  refine ⟨.weaken (T.accTree hP₀ (Finset.univ : Finset ι).toList) fun v _ => by
    simpa using hall v, ?_, ?_⟩
  · simp only [XorTree.size, T.size_accTree, Finset.length_toList, Finset.card_univ]
  · simp only [XorTree.leaves, T.leaves_accTree, Finset.length_toList, Finset.card_univ]

/-- A derivation from a smaller system is a derivation from a larger one. -/
def XorTree.mono {F F' : Finset (Pattern n)} (hF : F ⊆ F') :
    {A : XorLine n} → XorTree F A → XorTree F' A
  | _, .ax h => .ax (hF h)
  | _, .weaken t h => .weaken (t.mono hF) h
  | _, .resolve e t₀ t₁ h₀ h₁ h₂ h₃ => .resolve e (t₀.mono hF) (t₁.mono hF) h₀ h₁ h₂ h₃

theorem XorTree.size_mono {F F' : Finset (Pattern n)} (hF : F ⊆ F') {A : XorLine n}
    (t : XorTree F A) : (t.mono hF).size = t.size := by
  induction t with
  | ax _ => rfl
  | weaken t _ ih => simp [XorTree.mono, XorTree.size, ih]
  | resolve _ t₀ t₁ _ _ _ _ ih₀ ih₁ => simp [XorTree.mono, XorTree.size, ih₀, ih₁]

/-- The system of a subsystem is part of the system. -/
theorem ParityBoard.xorBoard_sub_subset (T : ParityBoard n ι) (p : ι → Prop) [DecidablePred p] :
    (T.sub p).xorBoard ⊆ T.xorBoard := by
  intro P hP
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP)
  refine List.mem_toFinset.mpr (List.mem_map_of_mem ((T.mem_blockerList B).mpr ?_))
  obtain ⟨u, hu⟩ := ((T.sub p).mem_blockerList B).mp hB
  exact ⟨u.1, hu⟩

/-- `xorBoard` is `NearAutomorphism.board`. -/
theorem ParityBoard.xorBoard_eq_board (T : ParityBoard n ι) : T.xorBoard = NearAutomorphism.board
    T :=
  rfl

/-- **Every unsatisfiable parity system has a linear-size tree-like Res(⊕) refutation.** Gaussian
elimination on the contradictory subsystem : at most `16 m + 3` lines for `m` constraints. Compare
ER refutation, which needs `(m + 1)(n + 1)` defined variables. -/
theorem ParityBoard.exists_xorTree_of_fullCover [DecidableEq ι] (T : ParityBoard n ι)
    (h : FullCoverBlockers T.blockers) :
    ∃ t : XorTree T.xorBoard [], t.size ≤ 16 * Fintype.card ι + 3 := by
  obtain ⟨y, hev, hodd⟩ := T.exists_contradictory_subsystem h
  obtain ⟨t, ht, -⟩ := (T.sub fun u => y u = 1).exists_xorTree_of_even hev hodd
  refine ⟨t.mono (T.xorBoard_sub_subset _), ?_⟩
  rw [XorTree.size_mono, ht]
  have := Fintype.card_subtype_le (fun u => y u = 1)
  omega

end ResXorTseitin

end Redundancy
