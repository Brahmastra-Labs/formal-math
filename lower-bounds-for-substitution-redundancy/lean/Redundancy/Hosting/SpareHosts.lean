import Redundancy.Hosting.Rehosting

/-!
# The two spare variables as hosts

Hosted runs whose hosts may also be the two variables `n`, `n + 1`, which do not occur in the
formula (`spare_hosted`). Serves the supporting statements on hosted
extended resolution (not in the paper).
-/

namespace Redundancy

namespace Hosting

open Redundancy Finset

variable {n N : ℕ}

theorem embed_embed {M : ℕ} (h₁ : n ≤ M) (h₂ : M ≤ N) (F : CNF n) :
    embed h₂ (embed h₁ F) = embed (h₁.trans h₂) F := by
  unfold embed
  rw [image_image]
  refine image_congr fun C _ => ?_
  simp only [Function.comp, image_image]
  rfl

theorem occurs_full (m : ℕ) (x : Fin m) : Occurs (full m) x :=
  ⟨{(x, true)}, mem_image.mpr ⟨x, mem_univ _, rfl⟩, true, mem_singleton_self _⟩

theorem embed_not_taut {M : ℕ} (h : n ≤ M) {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) :
    ∀ C ∈ embed h F, ¬ Taut C := by
  intro C hC ht
  obtain ⟨C₀, hC₀, rfl⟩ := mem_image.mp hC
  obtain ⟨x, h1, h2⟩ := ht
  obtain ⟨l, hl, he⟩ := mem_image.mp h1
  obtain ⟨l', hl', he'⟩ := mem_image.mp h2
  have e1 : l.1 = l'.1 := Fin.castLE_injective h
    ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm)
  refine hF C₀ hC₀ ⟨l.1, ?_, ?_⟩
  · have : l.2 = true := congrArg Prod.snd he
    rwa [show l = (l.1, true) from Prod.ext rfl this] at hl
  · have : l'.2 = false := congrArg Prod.snd he'
    rw [e1]; rwa [show l' = (l'.1, false) from Prod.ext rfl this] at hl'

/-- **Spare hosts.** A hosted ER refutation with rehosting of `F` (on `n` variables), whose
hosts are among the `n + 2` names `0, …, n + 1`, with `s` events, gives a DRAT derivation over
the `n + 2` names (every added clause may use all of them) from `F` to `⊥` with at most
`2s · evCost (|F| + 3s)` steps. -/
theorem spare_hosted {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (le : n + 2 ≤ N) {Γ : CNF N}
    {L : Finset (Fin N)} {host : Fin N → Fin (n + 2)} {s : ℕ}
    (h : RRun le (embed ((Nat.le_add_right n 2).trans le) F) Γ L host s)
    (he : (∅ : Clause N) ∈ Γ) :
    ∃ E, DRefutesFrom .RAT (full (n + 2)) (embed (Nat.le_add_right n 2) F) E ∧
      E.length ≤ 2 * s * Host.evCost (F.card + 3 * s) := by
  set F₂ := embed (Nat.le_add_right n 2) F
  set H₀ : Host (n + 2) N := ⟨le, host⟩
  rw [← embed_embed (Nat.le_add_right n 2) le] at h
  obtain ⟨_, _, k, hk, hr⟩ := Host.rrun_sim (occurs_full (n + 2)) H₀
    (H₀.good_embed (embed_not_taut _ hF)) h
  rw [H₀.simDB_embed] at hr
  have hmem : (∅ : Clause (n + 2)) ∈ (⟨le, host⟩ : Host (n + 2) N).SimDB Γ L := by
    unfold Host.SimDB
    refine mem_union_left _ (mem_image.mpr ⟨∅, mem_filter.mpr ⟨he, fun ⟨z, _, hz⟩ => ?_⟩, ?_⟩)
    · simp [clauseVars] at hz
    · simp [Host.sc]
  obtain ⟨E, hE, hlen⟩ := hr.dRefutesFrom [] hmem
  refine ⟨E, hE, ?_⟩
  rw [hlen, List.length_nil, Nat.add_zero]
  refine hk.trans (Nat.mul_le_mul_left _ (Host.evCost_mono ?_))
  exact Nat.add_le_add_right (card_image_le.trans card_image_le) _

end Hosting

end Redundancy
