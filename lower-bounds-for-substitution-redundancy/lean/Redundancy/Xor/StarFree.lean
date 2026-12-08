import Redundancy.Xor.StarFreeBasic

/-!
# The equations avoiding a set of variables

`F ∖ star(Y)` is unsatisfiable exactly when every assignment violates an equation that
avoids `Y`.
-/

namespace Redundancy

namespace StarFree

open Finset

variable {n : ℕ}

theorem mem_starFree {F : CNF n} {Y : Finset (Fin n)} {C : Clause n} :
    C ∈ starFree F Y ↔ C ∈ F ∧ Disjoint (clauseVars C) Y := by
  unfold starFree; exact mem_filter

theorem clauseVars_eqClause {m : ℕ} (X : Xor3 n m) (t : Fin m × Bool × Bool × Bool) :
    clauseVars (eqClause X t) = X.eqVars t.1 := by
  simp [clauseVars, eqClause, Xor3.eqVars, image_insert]

theorem satisfies_eqClause_iff {m : ℕ} (X : Xor3 n m) (v : Fin n → Bool)
    (t : Fin m × Bool × Bool × Bool) :
    Satisfies v (eqClause X t) ↔
      ¬ (v (X.i t.1) = t.2.1 ∧ v (X.j t.1) = t.2.2.1 ∧ v (X.k t.1) = t.2.2.2) := by
  obtain ⟨u, a, b, c⟩ := t
  simp only [Satisfies, eqClause, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  cases v (X.i u) <;> cases v (X.j u) <;> cases v (X.k u) <;> cases a <;> cases b <;> cases c <;>
    simp

/-- A clause of an equation that holds under `v` is satisfied by `v`. -/
theorem satisfies_of_holds {m : ℕ} (X : Xor3 n m) {v : Fin n → Bool}
    {t : Fin m × Bool × Bool × Bool} (ht : ((t.2.1 ^^ t.2.2.1) ^^ t.2.2.2) ≠ X.rhs t.1)
    (hv : X.Holds v t.1) : Satisfies v (eqClause X t) := by
  rw [satisfies_eqClause_iff]
  rintro ⟨h1, h2, h3⟩
  apply ht
  rw [← h1, ← h2, ← h3]
  exact hv

/-- A violated equation has a clause falsified by `v`. -/
theorem falsified_of_not_holds {m : ℕ} (X : Xor3 n m) {v : Fin n → Bool} {u : Fin m}
    (hv : ¬ X.Holds v u) :
    eqClause X (u, v (X.i u), v (X.j u), v (X.k u)) ∈ X.cnf ∧
      ¬ Satisfies v (eqClause X (u, v (X.i u), v (X.j u), v (X.k u))) := by
  refine ⟨(mem_cnf X _).mpr ⟨(u, v (X.i u), v (X.j u), v (X.k u)), hv, rfl⟩, ?_⟩
  rw [satisfies_eqClause_iff]
  simp

/-- **`v` satisfies `F ∖ star(Y)` iff every equation violated by `v` meets `Y`.** -/
theorem starFree_sat_iff {m : ℕ} (X : Xor3 n m) (Y : Finset (Fin n)) (v : Fin n → Bool) :
    (∀ C ∈ starFree X.cnf Y, Satisfies v C) ↔
      ∀ u, ¬ X.Holds v u → ¬ Disjoint (X.eqVars u) Y := by
  constructor
  · intro h u hu hdis
    obtain ⟨hC, hns⟩ := falsified_of_not_holds X hu
    exact hns (h _ (mem_starFree.mpr ⟨hC, by rw [clauseVars_eqClause]; exact hdis⟩))
  · intro h C hC
    obtain ⟨hCF, hdis⟩ := mem_starFree.mp hC
    obtain ⟨t, ht, rfl⟩ := (mem_cnf X C).mp hCF
    rw [clauseVars_eqClause] at hdis
    by_contra hns
    have hv : ¬ X.Holds v t.1 := fun hv => hns (satisfies_of_holds X ht hv)
    exact h _ hv hdis

/-- **`F ∖ star(Y)` is unsatisfiable iff every assignment violates an equation avoiding `Y`.** -/
theorem starFree_unsat_iff {m : ℕ} (X : Xor3 n m) (Y : Finset (Fin n)) :
    Unsat (starFree X.cnf Y) ↔ ∀ v, ∃ u, ¬ X.Holds v u ∧ Disjoint (X.eqVars u) Y := by
  constructor
  · intro h v
    by_contra hv
    obtain ⟨C, hC, hns⟩ := h v
    exact hns ((starFree_sat_iff X Y v).mpr (fun u hu hdis => hv ⟨u, hu, hdis⟩) C hC)
  · intro h v
    obtain ⟨u, hu, hdis⟩ := h v
    by_contra hall
    exact (starFree_sat_iff X Y v).mp
      (fun C hC => by by_contra hns; exact hall ⟨C, hC, hns⟩) u hu hdis

end StarFree

end Redundancy
