import Redundancy.Systems.SubstitutionRedundancy

/-!
# Closed sets of variables

Closed sets of variables (every constraint reading one of them reads only them) and the middle core.
Used for Theorem 1.
-/

/-! ## Closed sets break the middle core

A set `S` of variables is *closed* if every constraint that reads a variable of
`S` reads only variables of `S`. Suppose a corner `z` satisfies every constraint inside `S`. Then:

So if two solutions of `S` differ at some variable `x` and `t < |S| < n - t`, the line `{x = z' x}`
and the witness `z|S` refute `PRMinusMiddleCore` at `ρ = ∅` (`not_middleCore_of_closed`).

These are generic lemmas, meant to be reused (for example by work on kernels of the systems).
They contain no counting: the expected union bound over cuts is not needed, because on the
systems cut expansion fails outright. -/

namespace Redundancy

namespace XorRigidity

open NearAutomorphism Finset

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The corner `z` restricted to the variables `S`, as a pattern. -/
def onPat (z : Vertex n) (S : Finset (Fin n)) : Pattern n where
  fixed := S.image fun p => (p, z p)
  consistent := by
    rintro i ⟨ht, hf⟩
    obtain ⟨p, -, hp⟩ := mem_image.mp ht
    obtain ⟨q, -, hq⟩ := mem_image.mp hf
    simp only [Prod.mk.injEq] at hp hq
    obtain ⟨rfl, hp1⟩ := hp
    obtain ⟨rfl, hq1⟩ := hq
    rw [hp1] at hq1
    exact Bool.noConfusion hq1

theorem mem_onPat {z : Vertex n} {S : Finset (Fin n)} {ib : Fin n × Bool} :
    ib ∈ (onPat z S).fixed ↔ ib.1 ∈ S ∧ z ib.1 = ib.2 := by
  obtain ⟨i, b⟩ := ib
  simp only [onPat, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨i, hp, rfl, rfl⟩

theorem width_onPat (z : Vertex n) (S : Finset (Fin n)) : (onPat z S).width = S.card := by
  unfold Pattern.width onPat
  exact card_image_of_injective _ fun p q h => (Prod.mk.inj h).1

theorem support_onPat (z : Vertex n) (S : Finset (Fin n)) : (onPat z S).support = S := by
  ext i
  rw [Pattern.mem_support_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact (mem_onPat.mp hb).1
  · intro hi
    exact ⟨z i, mem_onPat.mpr ⟨hi, rfl⟩⟩

end XorRigidity

end Redundancy
