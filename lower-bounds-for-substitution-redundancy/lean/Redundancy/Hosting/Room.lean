import Redundancy.Hosting.Rehosting

/-!
# Room for hosts

If before every event of an extended resolution refutation enough input variables share no clause
with the extension variables in use, hosts can be found greedily (`prun_rrun`,
`criterion_dratMinus`); bounded occurrences give room (`room_of_bounded`). Serves the supporting
statements `RoomyERInDRAT` and `RoomOfBoundedOccurrence` (not in the paper).
-/

namespace Redundancy

namespace Hosting

open Redundancy Finset

variable {n N : ℕ}

namespace Host

/-- The base `y` occurs in no clause of `Γ` together with an extension name. -/
def Avail (le : n ≤ N) (Γ : CNF N) (y : Fin n) : Prop :=
  ∀ C ∈ Γ, Fin.castLE le y ∈ clauseVars C → ∀ v ∈ clauseVars C, v.val < n

instance (le : n ≤ N) (Γ : CNF N) : DecidablePred (Avail le Γ) := fun y => by
  unfold Avail; infer_instance

/-- The bases sharing a clause of `Γ` with `x`. -/
def nbr (le : n ≤ N) (Γ : CNF N) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y => ∃ C ∈ Γ, Fin.castLE le x ∈ clauseVars C ∧ Fin.castLE le y ∈ clauseVars C

/-- **Room for `U`**: the available bases outside `U` outnumber `(d + 1)·|L|`, where `d` bounds
the neighbourhoods of available bases. -/
def Room (le : n ≤ N) (Γ : CNF N) (L : Finset (Fin N)) (U : Finset (Fin n)) : Prop :=
  ∃ d, (∀ x, Avail le Γ x → (nbr le Γ x).card ≤ d) ∧
    (d + 1) * L.card < (univ.filter (Avail le Γ) \ U).card

/-- The bases of a clause. -/
def bases (le : n ≤ N) (C : Clause N) : Finset (Fin n) :=
  univ.filter fun y => Fin.castLE le y ∈ clauseVars C

theorem card_bases_le (le : n ≤ N) (C : Clause N) : (bases le C).card ≤ (clauseVars C).card :=
  card_le_card_of_injOn (Fin.castLE le) (fun _ hy => (mem_filter.mp hy).2)
    (fun _ _ _ _ h => Fin.castLE_injective le h)

theorem avail_host (H : Host n N) {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z : Fin N}
    (hz : z ∈ L) : Avail H.le Γ (H.host z) := fun C hC hx v hv => by
  by_contra hn
  exact (hG.indep z hz C hC hx v hv).1 (hG.ext C hC v hv (by omega))

/-- **Room gives a clear base outside `U`.** -/
theorem clear_of_room (H : Host n N) {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L)
    {U : Finset (Fin n)} (hR : Room H.le Γ L U) : ∃ y, y ∉ U ∧ H.Clear Γ L y := by
  obtain ⟨d, hd, hlt⟩ := hR
  set B := L.biUnion fun z => insert (H.host z) (nbr H.le Γ (H.host z))
  have hB : B.card ≤ L.card * (d + 1) := card_biUnion_le_card_mul _ _ _ fun z hz =>
    (card_insert_le _ _).trans (Nat.succ_le_succ (hd _ (avail_host H hG hz)))
  obtain ⟨y, hy, hyB⟩ := exists_mem_notMem_of_card_lt_card
    (s := B) (t := univ.filter (Avail H.le Γ) \ U) (by rw [mul_comm] at hB; omega)
  obtain ⟨hyA, hyU⟩ := mem_sdiff.mp hy
  have hyA' : Avail H.le Γ y := (mem_filter.mp hyA).2
  refine ⟨y, hyU, fun z hz e => hyB (mem_biUnion.mpr ⟨z, hz, e ▸ mem_insert_self _ _⟩),
    fun C hC hyC v hv => ⟨fun hvL => ?_, fun z hz e => hyB (mem_biUnion.mpr ⟨z, hz,
      mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, C, hC, by rw [e] at hv; exact hv,
        hyC⟩)⟩)⟩⟩
  have := hyA' C hC hyC v hv
  have := hG.big v hvL
  omega

/-- **Eviction.** With room for `U`, at most `|U|` rehostings move every live host out of `U`. -/
theorem evict (H₀ : Host n N) {Γ₀ : CNF N} (h0 : H₀.Good Γ₀ ∅) {Γ : CNF N} {L : Finset (Fin N)}
    {U : Finset (Fin n)} (hR : Room H₀.le Γ L U) :
    ∀ (m : ℕ) {host : Fin N → Fin n} {s : ℕ}, RRun H₀.le Γ₀ Γ L host s →
      (L.filter fun z => host z ∈ U).card = m →
      ∃ host' j, RRun H₀.le Γ₀ Γ L host' (s + j) ∧ j ≤ m ∧ ∀ z ∈ L, host' z ∉ U := by
  intro m
  induction m with
  | zero =>
    intro host s h hm
    refine ⟨host, 0, h, le_rfl, fun z hz hU => ?_⟩
    have : z ∈ L.filter fun z => host z ∈ U := mem_filter.mpr ⟨hz, hU⟩
    rw [card_eq_zero.mp hm] at this
    simp at this
  | succ m ih =>
    intro host s h hm
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (L.filter fun z => host z ∈ U).card by omega)
    obtain ⟨hzL, _⟩ := mem_filter.mp hz
    have hG := rrun_good H₀ h0 h
    obtain ⟨y, hyU, hy⟩ := clear_of_room ⟨H₀.le, host⟩ hG hR
    have h' := RRun.rehost z y h hzL hy
    have hf : (L.filter fun w => Function.update host z y w ∈ U) =
        (L.filter fun w => host w ∈ U).erase z := by
      ext w
      simp only [mem_filter, mem_erase]
      by_cases hwz : w = z
      · subst hwz; simp [hyU]
      · simp [hwz]
    have hm' : (L.filter fun w => Function.update host z y w ∈ U).card = m := by
      rw [hf, card_erase_of_mem hz]; omega
    obtain ⟨host', j, h'', hj, hU⟩ := ih h' hm'
    exact ⟨host', j + 1, by rw [show s + (j + 1) = s + 1 + j by omega]; exact h'', by omega, hU⟩

theorem card_live_in_le (H : Host n N) {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L)
    (U : Finset (Fin n)) : (L.filter fun z => H.host z ∈ U).card ≤ n :=
  (card_le_card_of_injOn H.host (fun z hz => (mem_filter.mp hz).2)
    (fun z hz z' hz' e => hG.inj z (mem_filter.mp hz).1 z' (mem_filter.mp hz').1 e)).trans
    (by simpa using card_le_univ U)

end Host

open Hosting.Host in
/-- **A plain ER run with room.** Textbook ER with deletions and retirements and no hosts; before
each line, extension or deletion there is room for the bases the event mentions (the line, the
two arguments, the deleted clause). The arguments of an extension are bases or live names. -/
inductive PRun (le : n ≤ N) (Γ₀ : CNF N) : CNF N → Finset (Fin N) → ℕ → Prop
  | start : PRun le Γ₀ Γ₀ ∅ 0
  | line {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} {B₀ B₁ : Clause N} {p : Lit N} :
      PRun le Γ₀ Γ L s → B₀ ∈ Γ → B₁ ∈ Γ → p ∈ B₀ → p.neg ∈ B₁ →
      ¬ Taut (B₀.erase p ∪ B₁.erase p.neg) → Room le Γ L (bases le (B₀.erase p ∪ B₁.erase p.neg)) →
      PRun le Γ₀ (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L (s + 1)
  | ext {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) (a c : Lit N) :
      PRun le Γ₀ Γ L s → n ≤ z.val → z ∉ L → (∀ C ∈ Γ, z ∉ clauseVars C) →
      a.1 ≠ z → c.1 ≠ z → a ≠ c.neg → (a.1.val < n ∨ a.1 ∈ L) → (c.1.val < n ∨ c.1 ∈ L) →
      Room le Γ L (univ.filter fun y => Fin.castLE le y = a.1 ∨ Fin.castLE le y = c.1) →
      PRun le Γ₀ (Γ ∪ extCl z a c) (insert z L) (s + 1)
  | retire {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) :
      PRun le Γ₀ Γ L s → z ∈ L → PRun le Γ₀ (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) (s + 1)
  | del {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (C : Clause N) :
      PRun le Γ₀ Γ L s → C ∈ Γ → Room le Γ L (bases le C) → PRun le Γ₀ (Γ.erase C) L (s + 1)

namespace Host

/-- **Greedy hosting.** A plain run with room is a hosted run with rehosting, with at most
`(n + 1)s` events. -/
theorem prun_rrun (H₀ : Host n N) {Γ₀ : CNF N} (h0 : H₀.Good Γ₀ ∅) {Γ : CNF N}
    {L : Finset (Fin N)} {s : ℕ} (h : PRun H₀.le Γ₀ Γ L s) :
    ∃ host s', RRun H₀.le Γ₀ Γ L host s' ∧ s' ≤ (n + 1) * s := by
  have evict' : ∀ {Γ : CNF N} {L : Finset (Fin N)} {U : Finset (Fin n)} {host : Fin N → Fin n}
      {s' : ℕ}, Room H₀.le Γ L U → RRun H₀.le Γ₀ Γ L host s' →
      ∃ host' j, RRun H₀.le Γ₀ Γ L host' (s' + j) ∧ j ≤ n ∧ ∀ z ∈ L, host' z ∉ U := by
    intro Γ L U host s' hR hr
    obtain ⟨host', j, h1, h2, h3⟩ := evict H₀ h0 hR _ hr rfl
    exact ⟨host', j, h1, h2.trans (card_live_in_le ⟨H₀.le, host⟩ (rrun_good H₀ h0 hr) U), h3⟩
  induction h with
  | start => exact ⟨H₀.host, 0, .start _, by omega⟩
  | @line Γ L s B₀ B₁ p _ h₀ h₁ hp hq ht hR ih =>
    obtain ⟨host, s', hr, hs'⟩ := ih
    obtain ⟨host', j, hr', hj, hU⟩ := evict' hR hr
    refine ⟨host', s' + j + 1, .line hr' h₀ h₁ hp hq ht fun z hz hx => hU z hz
      (mem_filter.mpr ⟨mem_univ _, hx⟩), ?_⟩
    rw [Nat.mul_succ]; omega
  | @ext Γ L s z a c _ hz hzL hzΓ ha hc hac oka okc hR ih =>
    obtain ⟨host, s', hr, hs'⟩ := ih
    obtain ⟨host', j, hr', hj, hU⟩ := evict' hR hr
    obtain ⟨x, hxU, hx⟩ := clear_of_room ⟨H₀.le, host'⟩ (rrun_good H₀ h0 hr') hR
    have cv : ∀ v : Fin N, (v.val < n ∨ v ∈ L) → (Fin.castLE H₀.le ⁻¹' {v} ⊆
        {y | y ∈ univ.filter fun y => Fin.castLE H₀.le y = a.1 ∨ Fin.castLE H₀.le y = c.1}) →
        ArgOk ⟨H₀.le, host'⟩ L x v := by
      rintro v (hv | hv) hsub
      · refine .inl ⟨hv, fun e => hxU (hsub (show Fin.castLE H₀.le x = v from e.symm)),
          fun w hw e => hU w hw (hsub (show Fin.castLE H₀.le (host' w) = v from e.symm))⟩
      · exact .inr hv
    refine ⟨Function.update host' z x, s' + j + 1, .ext z a c x hr' hz hzL hzΓ ha hc hac hx
      (cv _ oka fun y hy => mem_filter.mpr ⟨mem_univ _, .inl hy⟩)
      (cv _ okc fun y hy => mem_filter.mpr ⟨mem_univ _, .inr hy⟩), ?_⟩
    rw [Nat.mul_succ]; omega
  | @retire Γ L s z _ hz ih =>
    obtain ⟨host, s', hr, hs'⟩ := ih
    exact ⟨host, s' + 1, .retire z hr hz, by rw [Nat.mul_succ]; omega⟩
  | @del Γ L s C _ hC hR ih =>
    obtain ⟨host, s', hr, hs'⟩ := ih
    obtain ⟨host', j, hr', hj, hU⟩ := evict' hR hr
    refine ⟨host', s' + j + 1, .del C hr' hC fun z hz hx => hU z hz
      (mem_filter.mpr ⟨mem_univ _, hx⟩), ?_⟩
    rw [Nat.mul_succ]; omega

/-- With no bases there is never room, so a plain run never leaves its start. -/
theorem prun_zero {le : 0 ≤ N} {Γ₀ Γ : CNF N} {L : Finset (Fin N)} {s : ℕ}
    (h : PRun le Γ₀ Γ L s) : Γ = Γ₀ ∧ L = ∅ := by
  have noroom : ∀ {Γ : CNF N} {L : Finset (Fin N)} {U : Finset (Fin 0)}, ¬ Room le Γ L U :=
    fun ⟨_, _, h⟩ => by simp at h
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | line _ _ _ _ _ _ hR _ => exact absurd hR noroom
  | ext _ _ _ _ _ _ _ _ _ _ _ _ hR _ => exact absurd hR noroom
  | retire z _ hz ih => rw [ih.2] at hz; simp at hz
  | del _ _ _ hR _ => exact absurd hR noroom

/-- **Criterion theorem.** A plain ER refutation of `F` with room before every event, `s`
events, gives a DRAT⁻ refutation of `F` on its own `n` variables with at most
`2s'·evCost(|F| + 3s')` steps, `s' = (n + 1)s`. -/
theorem criterion_dratMinus {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    (le : n ≤ N) {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (h : PRun le (embed le F) Γ L s)
    (he : (∅ : Clause N) ∈ Γ) :
    ∃ E, DRefutes .RAT F E ∧
      E.length ≤ 2 * ((n + 1) * s) * evCost (F.card + 3 * ((n + 1) * s)) := by
  rcases n with _ | n
  · obtain ⟨rfl, -⟩ := prun_zero h
    refine ⟨[], ?_, Nat.zero_le _⟩
    obtain ⟨C, hC, hCe⟩ := mem_image.mp he
    rw [image_eq_empty] at hCe
    show (∅ : Clause 0) ∈ F
    exact hCe ▸ hC
  · set H₀ : Host (n + 1) N := ⟨le, fun _ => 0⟩
    obtain ⟨host, s', hr, hs'⟩ := prun_rrun H₀ (H₀.good_embed hF) h
    obtain ⟨E, hE, hlen⟩ := rehosted_dratMinus hF hocc le hr he
    refine ⟨E, hE, hlen.trans ?_⟩
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs') (evCost_mono (by omega))

/-- **Room from bounded occurrences.** If every base occurs in at most `Δ` clauses of `Γ`, every
clause of `Γ` has at most `w` variables, `|U| ≤ w`, `m` clauses of `Γ` contain an extension
name, and `(Δw + 1)·|L| + w(m + 1) < n`, then there is room for `U`. -/
theorem room_of_bounded (le : n ≤ N) {Γ : CNF N} {L : Finset (Fin N)} {U : Finset (Fin n)}
    {Δ w m : ℕ} (hΔ : ∀ x : Fin n, (Γ.filter fun C => Fin.castLE le x ∈ clauseVars C).card ≤ Δ)
    (hw : ∀ C ∈ Γ, (clauseVars C).card ≤ w) (hU : U.card ≤ w)
    (hm : (Γ.filter fun C => ∃ v ∈ clauseVars C, n ≤ v.val).card = m)
    (h : (Δ * w + 1) * L.card + w * (m + 1) < n) : Room le Γ L U := by
  refine ⟨Δ * w, fun x _ => ?_, ?_⟩
  · have hsub : nbr le Γ x ⊆ (Γ.filter fun C => Fin.castLE le x ∈ clauseVars C).biUnion
        (bases le) := fun y hy => by
      obtain ⟨_, C, hC, hx, hy⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hC, hx⟩, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ w fun C hC =>
      (card_bases_le le C).trans (hw C (mem_filter.mp hC).1)).trans ?_)
    exact Nat.mul_le_mul_right _ (hΔ x)
  · have hcomp : univ.filter (fun y => ¬ Avail le Γ y) ⊆
        (Γ.filter fun C => ∃ v ∈ clauseVars C, n ≤ v.val).biUnion (bases le) := fun y hy => by
      have hy' := (mem_filter.mp hy).2
      simp only [Avail, not_forall] at hy'
      obtain ⟨C, hC, hyC, v, hv, hn⟩ := hy'
      exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hC, v, hv, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, hyC⟩⟩
    have c1 : (univ.filter fun y => ¬ Avail le Γ y).card ≤ m * w := by
      rw [← hm]
      exact (card_le_card hcomp).trans (card_biUnion_le_card_mul _ _ w fun C hC =>
        (card_bases_le le C).trans (hw C (mem_filter.mp hC).1))
    have c2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := Avail le Γ)
    rw [card_univ, Fintype.card_fin] at c2
    have c3 : (univ.filter (Avail le Γ)).card ≤ (univ.filter (Avail le Γ) \ U).card + U.card := by
      have := card_le_card_sdiff_add_card (s := univ.filter (Avail le Γ)) (t := U)
      omega
    have c4 : m * w = w * m := mul_comm _ _
    nlinarith

end Host

end Hosting

end Redundancy
