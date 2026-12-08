import Redundancy.Bridge.Cnf
import Redundancy.Bridge.XorLowerBounds
import Redundancy.Bridge.RestrictionGadget
import Redundancy.InPlace.PoolLowerBoundFixed
import Redundancy.Spare.OneSpareLowerBound

/-!
# Lower bound predicates on clauses

Clause-level forms of the lower bounds used in `Statement.lean`: without deletion, with deletion
keeping the input, and with spare variables (`2^(b+1) ≤ (4a)^(2^t)`). Each is derived from the
corresponding statement for sets of faces. Serves Theorems 1, 2, 3 and 9.
-/

namespace Redundancy.Systems

open Clausal Redundancy.NearAutomorphism Redundancy.XorRigidity Redundancy.XorExpansion
open Redundancy.RandomXor Redundancy.DeletionLemmas Redundancy.Cnf Redundancy.Counting
open Redundancy.KeepInput Redundancy.SpareVariable
open Finset Filter

variable {n : ℕ}

/-- **The lower bound with `t` new variables and subsumed input**, for a CNF `F` over `n` variables.
`F'` only says which variables the clauses of the refutation may use; it is arbitrary. -/
def RegLowerBoundCNF (F : CNF n) (b : ℕ) : Prop :=
  ∀ (t : ℕ) (R : Rule) (F' : CNF (n + t)) (E : List (DStep (n + t))),
    DRefutationOf (Step R) F' (embed (Nat.le_add_right n t) F) E →
    SubsumesInput (embed (Nat.le_add_right n t) F) (embed (Nat.le_add_right n t) F) E →
      2 ^ (b + 1) ≤ (4 * addCount E) ^ 2 ^ t

theorem regLowerBoundCNF_of_keepLowerBound {G : Finset (Pattern n)} {b : ℕ}
    (h : KeepLowerBound G b) :
    RegLowerBoundCNF (cnfOf G) b := by
  intro t R F' E hE hk
  rw [embed_cnfOf] at hE hk
  have hstart : DelKeep (fun _ _ => True) (withRegisters G t)
      (pats (cnfOf (withRegisters G t)) ∪ withRegisters G t) [] := by
    rw [pats_cnfOf, Finset.union_self]
    exact .start
  obtain ⟨G', L', h1, h2, h3⟩ := delKeep_of_subsumesInput (S := fun _ _ => True)
    (fun Γ A hA => (inference_wcls (R := R) hA).imp fun _ hσ => ⟨trivial, hσ.2⟩) E _ []
    hstart (fun P hP => ⟨P, by rwa [pats_cnfOf], subset_rfl⟩) hE hk
  have h4 := registers_lowerBound_mem h t h1 h2
  simp only [List.length_nil, zero_add] at h3
  exact h4.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h3) _)

/-! ### Resolution with deletion is inside BC⁻ -/

/-- A resolution run with deletion gives a list of sieve lines without deletion that contains
its last family. -/
theorem sieveChecked_of_delER {W : ℕ} {base G : Finset (Pattern n)} {k e : ℕ}
    (h : DeletionLowerBound.DelER W base G k e) : e = 0 →
      ∃ L : List (Pattern n), FamilySieveChecked base L ∧ G ⊆ base ∪ L.toFinset ∧
        L.length ≤ k := by
  induction h with
  | start => exact fun _ => ⟨[], .nil, by simp, le_rfl⟩
  | @sieve G k e A _ hs _ ih =>
    intro he
    obtain ⟨L, hL, hsub, hlen⟩ := ih he
    refine ⟨A :: L, .cons hL (DeletionLowerBound.sieve_mono hsub hs), ?_, by simp; omega⟩
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · simp
    · have := hsub hP
      simp only [mem_union, List.mem_toFinset, List.toFinset_cons, mem_insert] at this ⊢
      tauto
  | del P _ ih =>
    intro he
    obtain ⟨L, hL, hsub, hlen⟩ := ih he
    exact ⟨L, hL, (erase_subset _ _).trans hsub, by omega⟩
  | define z a b g _ _ _ _ _ => exact fun he => absurd he (Nat.succ_ne_zero _)

/-- **A BC⁻ lower bound is a resolution lower bound.** If every variable occurs in `cnfOf G` and
every BC⁻
refutation has `2^b ≤ 2 · lines`, every refutation by resolution with weakening and deletion
has at least `2^(b−1)` steps. -/
theorem resLowerBound_of_bcLowerBound {G : Finset (Pattern n)} {b : ℕ} (hocc : ∀ x, Occurs
    (cnfOf G) x)
    (h : ∀ L : List (Clause n), Refutation .BC (cnfOf G) L → 2 ^ b ≤ 2 * L.length) :
    PoolBound.ResLowerBound G (2 ^ (b - 1)) := by
  intro H j hH he
  obtain ⟨L, hL, hsub, hlen⟩ := sieveChecked_of_delER hH rfl
  have href : RedundancyRefutes G L := hsub he
  have h1 := refutation_of_lineChecked .BC hocc (lineChecked_of_sieveChecked (ucls .BC) hL) href
  have h2 := h _ h1.1
  rw [h1.2] at h2
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp only [pow_zero] at h2 ⊢
    omega
  · have e : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ]
      ring
    omega

/-! ### With probability tending to one -/

/-- A 3-XOR sample with the spare variable lower bound at exponent `b`, for every unsatisfiable
right-hand
side. -/
def XorSampleReg (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
    (∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
      RegLowerBoundCNF (layeredXor ω rhs e).cnf b

theorem xorSampleReg_of_keep {M : ℕ} {ω : Sample (tkA * M)} (h : SRKeepLowerBoundSample M ω) :
    XorSampleReg (tkA * M) (tkA * M * 3 / prBs lpK) ω := by
  intro rhs m e hunsat
  obtain ⟨-, -, hfl⟩ := h.2 (fun u => !rhs u) m e
  rw [layeredXor_eq] at hunsat ⊢
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
  have hkf : KeepLowerBound (board (reindex (keptBoard ω fun u => !rhs u) e))
      (tkA * M * 3 / prBs lpK) := fun G L hL href => hfl D hD G L hL href
  rw [← cnfOf_board]
  exact regLowerBoundCNF_of_keepLowerBound hkf

open Classical in
/-- **All the lower bounds of `xor_floors_whp_collected`, and the spare variable lower bound, on
random layered
3-XOR.** -/
theorem xor_all_whp_collected {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : XorSample (tkA * M) =>
        XorSampleLowerBounds (tkA * M) (tkA * M * 3 / prBs lpK) ω ∧
          XorSampleReg (tkA * M) (tkA * M * 3 / prBs lpK) ω).card : ℝ) := by
  filter_upwards [srKeep_lowerBound_whp hε] with M hM
  refine hM.trans ?_
  exact_mod_cast card_le_card fun ω hω =>
    mem_filter.mpr ⟨mem_univ _, And.intro (xorSampleLowerBounds_of_keep (mem_filter.mp hω).2)
      (xorSampleReg_of_keep (mem_filter.mp hω).2)⟩

/-- A 3-XOR sample whose clause set, for every unsatisfiable right-hand side, is the clause set of
a family with the lower bound for refutations that keep the input (`KeepLowerBound`) at exponent
`b`. -/
def XorSampleKeep (N b : ℕ) (ω : XorSample N) : Prop :=
  ∀ (rhs : XorKept ω → Bool) (m : ℕ) (e : Fin m ≃ XorKept ω),
    (∀ v : Fin (N * 3) → Bool, ∃ u, ¬ (layeredXor ω rhs e).Holds v u) →
      ∃ G : Finset (Pattern (N * 3)), cnfOf G = (layeredXor ω rhs e).cnf ∧ KeepLowerBound G b

theorem xorSampleKeep_of_keep {M : ℕ} {ω : Sample (tkA * M)} (h : SRKeepLowerBoundSample M ω) :
    XorSampleKeep (tkA * M) (tkA * M * 3 / prBs lpK) ω := by
  intro rhs m e hunsat
  obtain ⟨-, -, hfl⟩ := h.2 (fun u => !rhs u) m e
  rw [layeredXor_eq] at hunsat ⊢
  obtain ⟨D, hD⟩ := oddDependency_of_unsat hunsat
  exact ⟨_, cnfOf_board _, fun G L hL href => hfl D hD G L hL href⟩

open Classical in
/-- With probability tending to one, a random 3-XOR sample has `XorSampleKeep` at the exponent
of `xor_all_whp_collected`. -/
theorem xor_keep_whp_collected {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
    (1 - ε) * (((tkA * M) * 3).factorial : ℝ) ^ 6 ≤
      ((univ.filter fun ω : XorSample (tkA * M) =>
        XorSampleKeep (tkA * M) (tkA * M * 3 / prBs lpK) ω).card : ℝ) := by
  filter_upwards [srKeep_lowerBound_whp hε] with M hM
  refine hM.trans ?_
  exact_mod_cast card_le_card fun ω hω =>
    mem_filter.mpr ⟨mem_univ _, xorSampleKeep_of_keep (mem_filter.mp hω).2⟩

end Redundancy.Systems

/-! ### Tseitin on expanders, indexed by `Fin` -/

namespace Redundancy

namespace PoolBound

open Finset HelperDepth DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER

theorem card_filter_equiv {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ≃ ι) (Q : ι → Prop)
    [DecidablePred Q] : (univ.filter fun u => Q (e u)).card = (univ.filter Q).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]

end PoolBound

end Redundancy
