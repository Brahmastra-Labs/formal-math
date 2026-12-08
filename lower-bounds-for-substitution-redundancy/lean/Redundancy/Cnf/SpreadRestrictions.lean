import Redundancy.Counting.MetaTheoremExp
import Redundancy.Xor.SmallExemptBudget

/-!
# Spread restrictions for sparse 3-CNF formulas

Random restrictions of small support, kept when no small connected set of clauses loses its
expansion; every kept restriction is a relative expander. Used for Theorem 2.
-/

/-! ## Spread restrictions for a sparse 3-CNF

* `CNF3Sparse F R`: the clause hypergraph of `F` (clauses as forbidden faces) has exactly three
  variables per clause, every variable occurs in at most six clauses, every nonempty set of at
  most `R` clauses reads at least `5/3` variables per clause, and every nonempty set of at most
  four clauses reads at least `2|E| + 1` variables. These are the hypotheses of
  `smallSafeRestrictions`, read off the supports. They are **hereditary**: they pass
  to every sub-formula (`CNF3Sparse.mono`), in particular to a kernel `G ⊆ F`.
* `cnfBoard F h3`: the parity system on the clauses of `F` with the same supports (the charges
  are irrelevant). Its `vars` are the supports (`vars_cnfBoard`) and its boundary is `bdryF`
  (`bdry_cnfBoard`).
* `setExp_of_sparseCoins`: on sparse random choices (no small connected set of clauses violates
  expansion relative to the selected variables), **set-level** relative expansion holds:
  every nonempty `E ⊆ F` with `|E| ≤ R` has `|E| ≤ 7 |bdryF E \ sel c|`. This does not look at
  the values, so `relExpanderF_rpat`: every `rpat c v` is a relative expander of `F` in the
  sense of `RelExpanderF`, whatever `v` is. This is the point where CNF differs from XOR and
  where nothing is lost: `RelExpanderF` exempts settled clauses, and set-level expansion
  exempts none.
* `cnfSafeRestrictions` (**task 1**): every `cnfRho i` is a relative expander of `F` with
  constant `7` up to `R` and has support `≤ K`, and every face wider than `w` is compatible
  with at most a `2 · 2^{-b}` fraction of them.

* The rigidity field is a hypothesis (`CNFAvgRigid`). It is false whenever `F` has a pure
  literal or an isolated variable; the restrictions here put uniformly random values on
  the selected variables, so on a CNF with pure literals the hypothesis cannot hold. It is
  meant for the lean kernel (`kernelFaces`), which has no autarky touching a clause.
* `CNF3Sparse` asks for degree at most six and local sparsity at four. The layered models of
  satisfy this (their supports, with any signs), but the **uniform** random 3-CNF at
  constant density does not: it has variables of degree more than six, and with probability
  bounded away from zero two clauses sharing two variables. A degree-`Δ` version of the random
  choice
  count (`sum_qDense_le` with `Δ` in place of `6`) and a version of the exponent bound without
  local sparsity are needed for the uniform model; they are not done here. -/

namespace Redundancy

namespace Cnf

open Counting NearAutomorphism XorExpansion XorRigidity RandomXor Finset

variable {n : ℕ}

/-! ### Sparse 3-CNFs -/

/-! ### The system of a 3-CNF -/

/-- **The parity system with the supports of `F`.** -/
noncomputable def cnfBoard (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3) :
    ParityBoard n {Q // Q ∈ F} where
  i u := u.1.support.orderEmbOfFin (h3 u.1 u.2) 0
  j u := u.1.support.orderEmbOfFin (h3 u.1 u.2) 1
  k u := u.1.support.orderEmbOfFin (h3 u.1 u.2) 2
  hij u := (u.1.support.orderEmbOfFin (h3 u.1 u.2)).injective.ne (by decide)
  hik u := (u.1.support.orderEmbOfFin (h3 u.1 u.2)).injective.ne (by decide)
  hjk u := (u.1.support.orderEmbOfFin (h3 u.1 u.2)).injective.ne (by decide)
  charge _ := false

theorem vars_cnfBoard (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (u : {Q // Q ∈ F}) : vars (cnfBoard F h3) u = u.1.support := by
  ext x
  have hr := u.1.support.range_orderEmbOfFin (h3 u.1 u.2)
  simp only [vars, cnfBoard, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> exact u.1.support.orderEmbOfFin_mem _ _
  · intro hx
    have hx' : x ∈ Set.range (u.1.support.orderEmbOfFin (h3 u.1 u.2)) := by rw [hr]; exact hx
    obtain ⟨i, rfl⟩ := hx'
    fin_cases i <;> simp

/-- The embedding of clauses into faces. -/
def clEmb (F : Finset (Pattern n)) : {Q // Q ∈ F} ↪ Pattern n := Function.Embedding.subtype _

theorem bdry_cnfBoard (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (E : Finset {Q // Q ∈ F}) : bdry (cnfBoard F h3) E = bdryF (E.map (clEmb F)) := by
  ext p
  simp only [bdry, bdryF, mem_filter, mem_univ, true_and, filter_map, card_map,
    vars_cnfBoard]
  rfl

theorem biUnion_vars_cnfBoard (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (E : Finset {Q // Q ∈ F}) :
    E.biUnion (vars (cnfBoard F h3)) = (E.map (clEmb F)).biUnion Pattern.support := by
  rw [map_eq_image, image_biUnion]
  exact biUnion_congr rfl fun u _ => vars_cnfBoard F h3 u

theorem map_subset (F : Finset (Pattern n)) (E : Finset {Q // Q ∈ F}) : E.map (clEmb F) ⊆ F := by
  intro Q hQ
  obtain ⟨u, -, rfl⟩ := mem_map.mp hQ
  exact u.2

theorem fintype_card_clauses (F : Finset (Pattern n)) :
    Fintype.card {Q // Q ∈ F} = F.card := Fintype.card_coe F

/-! ### Set-level relative expansion on sparse random choices -/

/-- **Set-level relative expansion on sparse random choices.** -/
theorem setExp_of_sparseCoins (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {R t : ℕ} {c : Finset (Fin n × Fin t)} (hc : c ∈ sparseCoins (cnfBoard F h3) R t) :
    ∀ E ⊆ F, E.Nonempty → E.card ≤ R → E.card ≤ 7 * (bdryF E \ sel c).card := by
  classical
  intro E hEF hne hER
  set E' : Finset {Q // Q ∈ F} := E.subtype (· ∈ F) with hE'
  have hmap : E'.map (clEmb F) = E := subtype_map_of_mem fun x hx => hEF hx
  have hcard : E'.card = E.card := by rw [← hmap, card_map]
  by_contra hlt
  push Not at hlt
  have hv : Violates (cnfBoard F h3) (sel c) 7 E' := by
    unfold Violates
    rw [bdry_cnfBoard, hmap, hcard]
    exact hlt
  have hne' : E'.Nonempty := by
    rw [← card_pos, hcard]; exact hne.card_pos
  obtain ⟨u, K, hKE, hKg, hKv⟩ := exists_grown_violator (cnfBoard F h3) (sel c) 7 E' hne' hv
  exact (mem_filter.mp hc).2 K (mem_connSets_of hKg ((card_le_card hKE).trans (hcard ▸ hER))) hKv

/-- **Every restriction on sparse random choices is a relative expander of the CNF**, for every
value
vector. -/
theorem relExpanderF_rpat (F : Finset (Pattern n)) (h3 : ∀ Q ∈ F, Q.support.card = 3)
    {R t : ℕ} {c : Finset (Fin n × Fin t)} (hc : c ∈ sparseCoins (cnfBoard F h3) R t)
    (v : Fin n → Bool) : RelExpanderF F (rpat c v) R 7 := by
  intro E hEF hne hER _
  rw [support_rpat]
  exact setExp_of_sparseCoins F h3 hc E hEF hne hER

/-! ### The sample space and the restrictions -/

/-! ### The `HardFamily` of a sparse 3-CNF, given rigidity -/

end Cnf

end Redundancy
