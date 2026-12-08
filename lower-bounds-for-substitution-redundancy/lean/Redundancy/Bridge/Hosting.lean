import Redundancy.Bridge.Main
import Redundancy.Hosting.Room
import Redundancy.Hosting.SpareHosts

/-!
# Hosted extended resolution (supporting, not in the paper)

The hosting simulation and the statements around it (evacuating and restoring a variable,
hosting with
fixed hosts and with rehosting, hosts on the spare variables, the criterion of room),
translated from the library to the statements of `Statement.lean`.
-/

namespace Redundancy

open Finset

variable {n : ℕ}

section CompressHosting

variable {n : ℕ}

theorem resolventsOn_eq_resPN (P N : CNF n) (x : Fin n) :
    resolventsOn P N x = Hosting.resPN P N x := by
  ext C; simp only [resolventsOn, Hosting.resPN, mem_filter]

/-- Davis–Putnam elimination of `PaperDefinitions.lean` is the library's `Hosting.dp`. -/
theorem davisPutnam_eq_dp (Γ : CNF n) (x : Fin n) : davisPutnam x Γ = Hosting.dp Γ x := by
  classical
  have h1 : ∀ C, C ∈ resolvents (x, true) Γ ↔ C ∈ Hosting.resolvents Γ x := by
    intro C
    simp only [resolvents, resolvent, Hosting.resolvents, Hosting.resPN, Hosting.posCl,
      Hosting.negCl, mem_filter, mem_image, mem_product, Prod.exists, Lit.neg, Bool.not_true]
  have h2 : ∀ C, C ∈ resolvents (x, false) Γ → C ∈ resolvents (x, true) Γ := by
    intro C
    simp only [resolvents, resolvent, mem_filter, mem_image, mem_product, Prod.exists, Lit.neg,
      Bool.not_true, Bool.not_false]
    rintro ⟨⟨A, B, ⟨hA, hB⟩, rfl⟩, hT⟩
    exact ⟨⟨B, A, ⟨hB, hA⟩, union_comm _ _⟩, hT⟩
  have h3 : ∀ C, (∀ l ∈ C, l.1 ≠ x) ↔ x ∉ clauseVars C := by
    intro C
    simp only [clauseVars, mem_image, not_exists, not_and]
  ext C
  simp only [davisPutnam, Hosting.dp, mem_union, mem_filter, h3, ← h1]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (h2 C h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- `Hosting.reach_evacuate`, `Hosting.reach_restore`, `Hosting.not_mem_vars_dp`. -/
theorem Bridge.evacuateRestore : EvacuateRestore := by
  intro n F hocc
  refine ⟨fun Γ x hT => ⟨?_, fun E hE => ?_⟩, fun Δ P N x hP hN hΔ hR E hE => ?_⟩
  · rw [davisPutnam_eq_dp]; exact Hosting.not_mem_vars_dp hT
  · rw [davisPutnam_eq_dp] at hE
    obtain ⟨E', h1, h2⟩ := (Hosting.reach_evacuate hocc Γ x hT).dRefutesFrom E hE
    refine ⟨E', h1, ?_⟩
    rw [h2, resolventsOn_eq_resPN]
    change _ = _ + ((Hosting.resolvents Γ x).card + (Hosting.xcl Γ x).card)
    omega
  · rw [resolventsOn_eq_resPN] at hR
    obtain ⟨E', h1, h2⟩ := (Hosting.reach_restore hocc Δ P N x hP hN hΔ hR).dRefutesFrom E hE
    exact ⟨E', h1, by omega⟩

theorem hrun_of_hostedRun {N : ℕ} {h : n ≤ N} {host : Fin N → Fin n} {Γ₀ Γ : CNF N}
    {L : Finset (Fin N)} {s : ℕ} (hr : HostedRun h host Γ₀ Γ L s) :
    Hosting.Host.HRun ⟨h, host⟩ Γ₀ Γ L s := by
  induction hr with
  | start => exact .start
  | line _ h0 h1 hp hq ht hA ih => exact .line ih h0 h1 hp hq ht hA
  | ext z a c _ hz hzL hzΓ ha hc hac hh oa oc hind ih =>
    exact .ext z a c ih hz hzL hzΓ ha hc hac hh oa oc hind
  | retire z _ hz ih => exact .retire z ih hz
  | del C _ hC hA ih => exact .del C ih hC hA

/-- `Hosting.Host.hosted_dratMinus`. -/
theorem Bridge.hostingSimulation : HostingSimulation := by
  intro n N h host F hF hocc Γ L s hr he
  obtain ⟨E, hE, hlen⟩ := Hosting.Host.hosted_dratMinus (H := ⟨h, host⟩) hF hocc
    (hrun_of_hostedRun hr) he
  refine ⟨E, hE, hlen.trans (le_of_eq ?_)⟩
  unfold Hosting.Host.evCost; ring

/-- **Corollary.** `hostingSimulation` with `s(M² + 3M + 3) ≤ 21(|F| + s + 1)³`. -/
theorem Bridge.hostedERInDRAT : HostedERInDRAT := by
  refine ⟨fun x => 21 * (x + 1) ^ 3, ⟨21, 3, fun x => le_rfl⟩, ?_⟩
  intro n N h host F hF hocc Γ L s hr he
  obtain ⟨E, hE, hlen⟩ := hostingSimulation n N h host F hF hocc Γ L s hr he
  refine ⟨E, hE, hlen.trans ?_⟩
  set f := F.card
  have h1 : (f + 3 * s) ^ 2 + 3 * (f + 3 * s) + 3 ≤ 21 * (f + s + 1) ^ 2 := by nlinarith
  calc s * ((f + 3 * s) ^ 2 + 3 * (f + 3 * s) + 3) ≤ (f + s + 1) * (21 * (f + s + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) h1
    _ = 21 * (f + s + 1) ^ 3 := by ring

/-- `Hosting.Host.hosts_independent`. -/
theorem Bridge.hostingLimit : HostingLimit := by
  intro n N h host F hF hocc Γ L s hr
  exact Hosting.Host.hosts_independent (H := ⟨h, host⟩) hF hocc (hrun_of_hostedRun hr)

end CompressHosting

open Finset

section CompressRehosting

variable {n : ℕ}

/-- `Hosted` is `Hosting.RRun`, constructor for constructor. -/
theorem rrun_of_hosted {B N : ℕ} {h : B ≤ N} {Γ₀ Γ : CNF N} {L : Finset (Fin N)}
    {host : Fin N → Fin B} {s : ℕ} (hr : Hosted h Γ₀ Γ L host s) :
    Hosting.RRun h Γ₀ Γ L host s := by
  induction hr with
  | start host => exact .start host
  | line _ h0 h1 hp hq ht hA ih => exact .line ih h0 h1 hp hq ht hA
  | ext z a c x _ hz hzL hzΓ ha hc hac hx oa oc ih =>
    exact .ext z a c x ih hz hzL hzΓ ha hc hac hx oa oc
  | rehost z y _ hz hy ih => exact .rehost z y ih hz hy
  | retire z _ hz ih => exact .retire z ih hz
  | del C _ hC hA ih => exact .del C ih hC hA

/-- **Hosting theorem (clean form).** `Hosting.Host.rehosted_dratMinus`. -/
theorem Bridge.hostedInDRAT : HostedInDRAT := by
  intro n N h F hF hocc Γ L host s hr he
  obtain ⟨E, hE, hlen⟩ := Hosting.Host.rehosted_dratMinus hF hocc h (rrun_of_hosted hr) he
  refine ⟨E, hE, hlen.trans (le_of_eq ?_)⟩
  unfold Hosting.Host.evCost; ring

/-- **Cubic form.** `2s(M² + 3M + 3) ≤ 42(|F| + s + 1)³`. -/
theorem Bridge.hostedInDRATCubic : HostedInDRATCubic := by
  intro n N h F hF hocc Γ L host s hr he
  obtain ⟨E, hE, hlen⟩ := hostedInDRAT n N h F hF hocc Γ L host s hr he
  refine ⟨E, hE, hlen.trans ?_⟩
  set f := F.card
  have h1 : (f + 3 * s) ^ 2 + 3 * (f + 3 * s) + 3 ≤ 21 * (f + s + 1) ^ 2 := by nlinarith
  calc 2 * s * ((f + 3 * s) ^ 2 + 3 * (f + 3 * s) + 3) ≤
        (2 * (f + s + 1)) * (21 * (f + s + 1) ^ 2) := Nat.mul_le_mul (by omega) h1
    _ = 42 * (f + s + 1) ^ 3 := by ring

/-- **Spare hosts.** `Hosting.spare_hosted`, then the two spare names are eliminated by
`SpareElimination.elim_or_skip` (as in `Weak.dratMinus_of_inPlaceER_two`) and the refutation is
pulled back
to `F` by `SpareElimination.dRefutation_unmap`. -/
theorem Bridge.spareHostedInDRAT : SpareHostedInDRAT := by
  intro n N h F hF hocc Γ L host s hr he
  obtain ⟨E, hE, hlen⟩ := Hosting.spare_hosted hF h (rrun_of_hosted hr) he
  set F₂ : CNF (n + 2) := embed (Nat.le_add_right n 2) F with hF₂def
  have hbt := (dRefutesFrom_iff .RAT (full (n + 2)) E F₂).mp hE
  obtain ⟨Γ', hrun, he'⟩ := (SpareElimination.dRefutationOf_iff _ _).mp hbt
  have hf : Function.Injective (Fin.castLE (Nat.le_add_right n 2)) := Fin.castLE_injective _
  have hT : SpareElimination.TautFree F₂ := Hosting.embed_not_taut _ hF
  set s₀ : Fin (n + 2) := ⟨n, by omega⟩
  set t₀ : Fin (n + 2) := ⟨n + 1, by omega⟩
  have hW : SpareElimination.VarsIn (Occurs (full (n + 2))) F₂ := fun _ _ l _ =>
      Hosting.occurs_full _ l.1
  obtain ⟨E₁, Γ₁, hE₁, he₁, hl₁⟩ := SpareElimination.elim_or_skip s₀ hT hW hrun he'
  have hW₁ : SpareElimination.VarsIn (fun x => Occurs (full (n + 2)) x ∧ (x ≠ s₀ ∨ Occurs F₂ s₀))
      F₂ := by
    intro C hC l hl
    refine ⟨hW C hC l hl, ?_⟩
    by_cases e : l.1 = s₀
    · exact Or.inr (e ▸ ⟨C, hC, l.2, hl⟩)
    · exact Or.inl e
  obtain ⟨E₂, Γ₂, hE₂, he₂, hl₂⟩ := SpareElimination.elim_or_skip t₀ hT hW₁ hE₁ he₁
  have hD : Systems.DRefutation .RAT F₂ E₂ :=
    (SpareElimination.dRefutationOf_iff E₂ F₂).mpr ⟨Γ₂, SpareElimination.run_mono (fun _ _ _ h =>
        h) (by
      rintro x ⟨⟨_, h1⟩, h2⟩
      by_cases hx : x.val < n
      · have e : x = Fin.castLE (Nat.le_add_right n 2) ⟨x.val, hx⟩ := Fin.ext rfl
        rw [e]
        exact (SpareElimination.occurs_mapF hf).mpr (hocc _)
      · by_cases hxs : x = s₀
        · exact hxs ▸ h1.resolve_left fun h => h hxs
        · have hxt : x = t₀ := Fin.ext (by
            have := x.isLt
            have : x.val ≠ n := fun e => hxs (Fin.ext e)
            simp only [t₀]; omega)
          exact hxt ▸ h2.resolve_left fun h => h hxt) hE₂, he₂⟩
  have hD' : Systems.DRefutation .RAT (SpareElimination.mapF (Fin.castLE (Nat.le_add_right n 2)) F)
      E₂ := hD
  obtain ⟨E₃, hE₃, hl₃⟩ := SpareElimination.dRefutation_unmap hf hD'
  refine ⟨E₃, dRefutes_of_bt hE₃, ?_⟩
  rw [hl₃]
  have hc : F₂.card ≤ F.card := card_image_le
  have hlenE : E.length ≤ 2 * s * ((F.card + 3 * s) ^ 2 + 3 * (F.card + 3 * s) + 3) := by
    refine hlen.trans (le_of_eq ?_)
    unfold Hosting.Host.evCost; ring
  exact hl₂.trans (SpareElimination.elimBound_mono hc (hl₁.trans (SpareElimination.elimBound_mono
      hc hlenE)))

/-- `RoomyER` is `Hosting.PRun`, constructor for constructor. -/
theorem prun_of_roomyER {N : ℕ} {h : n ≤ N} {Γ₀ Γ : CNF N} {L : Finset (Fin N)} {s : ℕ}
    (hr : RoomyER h Γ₀ Γ L s) : Hosting.PRun h Γ₀ Γ L s := by
  induction hr with
  | start => exact .start
  | line _ h0 h1 hp hq ht hR ih => exact .line ih h0 h1 hp hq ht hR
  | ext z a c _ hz hzL hzΓ ha hc hac oa oc hR ih =>
    exact .ext z a c ih hz hzL hzΓ ha hc hac oa oc hR
  | retire z _ hz ih => exact .retire z ih hz
  | del C _ hC hR ih => exact .del C ih hC hR

/-- **Criterion.** `Hosting.Host.criterion_dratMinus` (greedy rehosting, `prun_rrun`). -/
theorem Bridge.roomyERInDRAT : RoomyERInDRAT := by
  intro n N h F hF hocc Γ L s hr he
  obtain ⟨E, hE, hlen⟩ := Hosting.Host.criterion_dratMinus hF hocc h (prun_of_roomyER hr) he
  refine ⟨E, hE, hlen.trans (le_of_eq ?_)⟩
  unfold Hosting.Host.evCost; ring

/-- **Bounded occurrences.** `Hosting.Host.room_of_bounded`. -/
theorem Bridge.roomOfBoundedOccurrence : RoomOfBoundedOccurrence :=
  fun _ _ h _ _ _ _ _ _ hΔ hw hU hm hlt => Hosting.Host.room_of_bounded h hΔ hw hU hm hlt

end CompressRehosting

open Finset

variable {n : ℕ}

end Redundancy
