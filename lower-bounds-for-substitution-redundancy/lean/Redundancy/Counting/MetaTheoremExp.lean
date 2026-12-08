import Redundancy.Counting.MetaTheorem

/-!
# Expansion families for an arbitrary CNF

Relative boundary expansion of the clause hypergraph gives a consistency family adapted to a
restriction, and with it the first fields of a hard family. Used for Theorems 1 and 2.
-/

/-! ## The expansion family of a CNF

This is `relFamily` (`Redundancy/Xor/Propagation/SPRReduction.lean`) with parity constraints
replaced by
the clauses of any CNF `F` (as forbidden faces).

* `SatF E s`: some corner extending the settings `s` lies under no clause of `E`.
* `bdryF E`: the variables that occur in exactly one clause of `E`.
* `SettledF ρ Q`: no corner of `ρ` lies under `Q` (the restriction satisfies the clause).
* `RelExpanderF F ρ R c`: every nonempty set `E ⊆ F` of at most `R` clauses, none settled by
  `ρ`, has `|E| ≤ c · |bdryF E \ supp ρ|`.
* `HardFamily.ofExpansion`: an `HardFamily` from relatively expanding spread restrictions,
  an oracle, its extension lemma and the rigidity field for the expansion families. These are
  the fields a new family (for example random 3-CNF) still has to supply. -/

namespace Redundancy

namespace Counting

open NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-- The clauses `E` and the settings `s` hold together at some corner. -/
def SatF (E : Finset (Pattern n)) (s : Finset (Fin n × Bool)) : Prop :=
  ∃ v : Vertex n, (∀ ib ∈ s, v ib.1 = ib.2) ∧ ∀ Q ∈ E, ¬ Q.Covers v

/-- The variables occurring in exactly one clause of `E`. -/
def bdryF (E : Finset (Pattern n)) : Finset (Fin n) :=
  univ.filter fun p => (E.filter fun Q => p ∈ Q.support).card = 1

/-- No corner of `ρ` lies under `Q`. -/
def SettledF (ρ Q : Pattern n) : Prop := ∀ v, ρ.Covers v → ¬ Q.Covers v

/-- **Relative boundary expansion of a CNF.** -/
def RelExpanderF (F : Finset (Pattern n)) (ρ : Pattern n) (R c : ℕ) : Prop :=
  ∀ E ⊆ F, E.Nonempty → E.card ≤ R → (∀ Q ∈ E, ¬ SettledF ρ Q) →
    E.card ≤ c * (bdryF E \ ρ.support).card

end Counting

end Redundancy
