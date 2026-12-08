import Redundancy.Hosting.EvacuateRestore

/-!
# Hosted extended resolution with fixed hosts

A hosted run gives each extension variable in use an evacuated input variable as its host; the
simulation in DRAT⁻ on the input variables (`hrun_sim`, `hosted_dratMinus`) and the independence of
the hosts in use (`hosts_independent`). Serves the supporting statements on hosted
extended resolution (not in the paper).
-/

namespace Redundancy

namespace Hosting

open Redundancy Finset

variable {n N : ℕ}

/-- Hosting data: `n ≤ N` and a host for every name (used only for extension names). -/
structure Host (n N : ℕ) where
  le : n ≤ N
  host : Fin N → Fin n

namespace Host

variable (H : Host n N)

/-- The base name `y` among the `N` names. -/
def bv (y : Fin n) : Fin N := Fin.castLE H.le y

/-- The renaming σ: a base name to itself, an extension name to its host. -/
def sv (v : Fin N) : Fin n := if hv : v.val < n then ⟨v.val, hv⟩ else H.host v

def sl (l : Lit N) : Lit n := (H.sv l.1, l.2)

def sc (C : Clause N) : Clause n := C.image H.sl

/-- `C` mentions the host of a live extension variable (as a base name). -/
def IsOut (L : Finset (Fin N)) (C : Clause N) : Prop := ∃ z ∈ L, H.bv (H.host z) ∈ clauseVars C

instance (L : Finset (Fin N)) : DecidablePred (H.IsOut L) := fun C => by
  unfold IsOut; infer_instance

/-- The clauses mentioning the host of `z`, as a base name. -/
def hostCl (Γ : CNF N) (z : Fin N) : CNF N := Γ.filter fun C => H.bv (H.host z) ∈ clauseVars C

/-- Their images. -/
def Xz (Γ : CNF N) (z : Fin N) : CNF n := (H.hostCl Γ z).image H.sc

/-- The resolvents on the host of `z`. -/
def Rz (Γ : CNF N) (z : Fin N) : CNF n := Hosting.resolvents (H.Xz Γ z) (H.host z)

/-- **The simulated database**: the images of the clauses that avoid every live host, and the
resolvents on every live host. -/
def SimDB (Γ : CNF N) (L : Finset (Fin N)) : CNF n :=
  (Γ.filter fun C => ¬ H.IsOut L C).image H.sc ∪ L.biUnion (H.Rz Γ)

/-- The invariant of a hosted run. -/
structure Good (Γ : CNF N) (L : Finset (Fin N)) : Prop where
  inj : ∀ z ∈ L, ∀ z' ∈ L, H.host z = H.host z' → z = z'
  ext : ∀ C ∈ Γ, ∀ v ∈ clauseVars C, n ≤ v.val → v ∈ L
  indep : ∀ z ∈ L, ∀ C ∈ Γ, H.bv (H.host z) ∈ clauseVars C → ∀ v ∈ clauseVars C,
    v ∉ L ∧ ∀ z' ∈ L, z' ≠ z → v ≠ H.bv (H.host z')
  taut : ∀ C ∈ Γ, ¬ Taut C
  big : ∀ z ∈ L, n ≤ z.val

@[simp] theorem bv_val (y : Fin n) : (H.bv y).val = y.val := rfl

theorem sv_bv (y : Fin n) : H.sv (H.bv y) = y := by
  unfold sv; simp [bv]

theorem sv_ext {v : Fin N} (hv : n ≤ v.val) : H.sv v = H.host v := by
  unfold sv; rw [dif_neg (by omega)]

theorem sv_base {v : Fin N} (hv : v.val < n) : H.bv (H.sv v) = v := by
  unfold sv; rw [dif_pos hv]; rfl

theorem sv_inj_base {v w : Fin N} (hv : v.val < n) (hw : w.val < n) (h : H.sv v = H.sv w) :
    v = w := by
  rw [← H.sv_base hv, ← H.sv_base hw, h]

theorem bv_ne_ext {y : Fin n} {v : Fin N} (hv : n ≤ v.val) : H.bv y ≠ v := by
  intro h; have := congrArg Fin.val h; simp at this; omega

@[simp] theorem sl_neg (l : Lit N) : H.sl l.neg = (H.sl l).neg := rfl

theorem mem_sc {C : Clause N} {u : Lit n} : u ∈ H.sc C ↔ ∃ l ∈ C, H.sl l = u := mem_image

theorem vars_sc {C : Clause N} {u : Fin n} :
    u ∈ clauseVars (H.sc C) ↔ ∃ v ∈ clauseVars C, H.sv v = u := by
  rw [mem_clauseVars]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨l, hl, he⟩ := H.mem_sc.mp hb
    exact ⟨l.1, fst_mem_clauseVars hl, congrArg Prod.fst he⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, hb⟩ := mem_clauseVars.mp hv
    exact ⟨b, H.mem_sc.mpr ⟨(v, b), hb, rfl⟩⟩

/-- `v` is a base name hosting no live variable, or a live extension name. -/
def Fine (L : Finset (Fin N)) (v : Fin N) : Prop :=
  (v.val < n ∧ ∀ z ∈ L, v ≠ H.bv (H.host z)) ∨ v ∈ L

theorem sv_inj {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {v w : Fin N}
    (hv : H.Fine L v) (hw : H.Fine L w) (h : H.sv v = H.sv w) : v = w := by
  rcases hv with ⟨hv, hv'⟩ | hv <;> rcases hw with ⟨hw, hw'⟩ | hw
  · exact H.sv_inj_base hv hw h
  · rw [H.sv_ext (hG.big w hw)] at h
    exact absurd (by rw [← h, H.sv_base hv]) (hv' w hw)
  · rw [H.sv_ext (hG.big v hv)] at h
    exact absurd (by rw [h, H.sv_base hw]) (hw' v hv)
  · rw [H.sv_ext (hG.big v hv), H.sv_ext (hG.big w hw)] at h
    exact hG.inj v hv w hw h

theorem taut_iff {C : Clause n} : Taut C ↔ ∃ l ∈ C, l.neg ∈ C := by
  constructor
  · rintro ⟨x, h1, h2⟩; exact ⟨(x, true), h1, h2⟩
  · rintro ⟨⟨x, b⟩, h1, h2⟩
    cases b
    · exact ⟨x, h2, h1⟩
    · exact ⟨x, h1, h2⟩

/-- σ keeps a clause non-tautological when it is injective on its variables. -/
theorem sc_not_taut {C : Clause N} (hinj : ∀ v ∈ clauseVars C, ∀ w ∈ clauseVars C,
    H.sv v = H.sv w → v = w) (hC : ¬ Taut C) : ¬ Taut (H.sc C) := by
  rw [taut_iff]
  rintro ⟨u, hu, hu'⟩
  obtain ⟨l, hl, rfl⟩ := H.mem_sc.mp hu
  obtain ⟨l', hl', he⟩ := H.mem_sc.mp hu'
  have h1 : l'.1 = l.1 := hinj _ (fst_mem_clauseVars hl') _ (fst_mem_clauseVars hl)
    (congrArg Prod.fst he)
  have h2 : l'.2 = !l.2 := congrArg Prod.snd he
  exact hC (taut_iff.mpr ⟨l, hl, by rw [show l.neg = l' from Prod.ext h1.symm h2.symm]; exact hl'⟩)

theorem sc_erase {C : Clause N} {p : Lit N} (hinj : ∀ l ∈ C, H.sl l = H.sl p → l = p) :
    H.sc (C.erase p) = (H.sc C).erase (H.sl p) := by
  ext u
  rw [mem_erase, H.mem_sc, H.mem_sc]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hne, hl⟩ := mem_erase.mp hl
    exact ⟨fun h => hne (hinj l hl h), l, hl, rfl⟩
  · rintro ⟨hne, l, hl, rfl⟩
    exact ⟨l, mem_erase.mpr ⟨fun h => hne (by rw [h]), hl⟩, rfl⟩

theorem sc_union (A B : Clause N) : H.sc (A ∪ B) = H.sc A ∪ H.sc B := image_union _ _

theorem fine_of_notOut {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {C : Clause N}
    (hC : C ∈ Γ) (ho : ¬ H.IsOut L C) {v : Fin N} (hv : v ∈ clauseVars C) : H.Fine L v := by
  by_cases hn : v.val < n
  · exact .inl ⟨hn, fun z hz he => ho ⟨z, hz, he ▸ hv⟩⟩
  · exact .inr (hG.ext C hC v hv (by omega))

theorem base_of_hostCl {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z : Fin N}
    (hz : z ∈ L) {C : Clause N} (hC : C ∈ H.hostCl Γ z) {v : Fin N} (hv : v ∈ clauseVars C) :
    v.val < n := by
  obtain ⟨hC, hx⟩ := mem_filter.mp hC
  by_contra hn
  exact (hG.indep z hz C hC hx v hv).1 (hG.ext C hC v hv (by omega))

theorem notOut_taut {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {C : Clause N}
    (hC : C ∈ Γ) (ho : ¬ H.IsOut L C) : ¬ Taut (H.sc C) :=
  H.sc_not_taut (fun _ hv _ hw h => H.sv_inj hG (H.fine_of_notOut hG hC ho hv)
    (H.fine_of_notOut hG hC ho hw) h) (hG.taut C hC)

theorem hostCl_taut {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z : Fin N}
    (hz : z ∈ L) {C : Clause N} (hC : C ∈ H.hostCl Γ z) : ¬ Taut (H.sc C) :=
  H.sc_not_taut (fun _ hv _ hw h => H.sv_inj_base (H.base_of_hostCl hG hz hC hv)
    (H.base_of_hostCl hG hz hC hw) h) (hG.taut C (mem_filter.mp hC).1)

theorem hostCl_sl_inj {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z : Fin N}
    (hz : z ∈ L) {C : Clause N} (hC : C ∈ H.hostCl Γ z) {l p : Lit N} (hl : l ∈ C)
    (hp : p ∈ C) (h : H.sl l = H.sl p) : l = p :=
  Prod.ext (H.sv_inj_base (H.base_of_hostCl hG hz hC (fst_mem_clauseVars hl))
    (H.base_of_hostCl hG hz hC (fst_mem_clauseVars hp)) (congrArg Prod.fst h))
    (show (H.sl l).2 = (H.sl p).2 from congrArg Prod.snd h)

/-- Every clause of `X_z` contains the host of `z`. -/
theorem host_mem_Xz {Γ : CNF N} {z : Fin N} {D : Clause n} (hD : D ∈ H.Xz Γ z) :
    H.host z ∈ clauseVars D := by
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
  exact H.vars_sc.mpr ⟨_, (mem_filter.mp hC).2, H.sv_bv _⟩

theorem Xz_taut {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z : Fin N} (hz : z ∈ L) :
    ∀ D ∈ H.Xz Γ z, ¬ Taut D := fun _ hD => by
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
  exact H.hostCl_taut hG hz hC

theorem card_Xz_le (Γ : CNF N) (z : Fin N) : (H.Xz Γ z).card ≤ Γ.card :=
  card_image_le.trans (card_filter_le _ _)

theorem vars_resPN {P N' : CNF n} {x u : Fin n} {D : Clause n} (hD : D ∈ resPN P N' x)
    (hu : u ∈ clauseVars D) : ∃ C ∈ P ∪ N', u ∈ clauseVars C := by
  obtain ⟨_, A, hA, B, hB, rfl⟩ := mem_resPN.mp hD
  rcases vars_union hu with h | h
  · exact ⟨A, mem_union_left _ hA, vars_erase h⟩
  · exact ⟨B, mem_union_right _ hB, vars_erase h⟩

theorem vars_Rz {Γ : CNF N} {z : Fin N} {D : Clause n} (hD : D ∈ H.Rz Γ z) {u : Fin n}
    (hu : u ∈ clauseVars D) : ∃ C ∈ H.hostCl Γ z, ∃ v ∈ clauseVars C, H.sv v = u := by
  obtain ⟨C', hC', hu'⟩ := vars_resPN hD hu
  have : C' ∈ H.Xz Γ z := by
    rcases mem_union.mp hC' with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  obtain ⟨C, hC, rfl⟩ := mem_image.mp this
  obtain ⟨v, hv, rfl⟩ := H.vars_sc.mp hu'
  exact ⟨C, hC, v, hv, rfl⟩

theorem Rz_not_host {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z : Fin N}
    (hz : z ∈ L) {D : Clause n} (hD : D ∈ H.Rz Γ z) : H.host z ∉ clauseVars D :=
  not_mem_vars_resolvents (fun C hC _ => H.Xz_taut hG hz C hC) hD

/-- The simulated database has no tautology. -/
theorem simDB_taut {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) :
    ∀ D ∈ H.SimDB Γ L, ¬ Taut D := fun D hD => by
  rcases mem_union.mp hD with h | h
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
    exact H.notOut_taut hG (mem_filter.mp hC).1 (mem_filter.mp hC).2
  · obtain ⟨z, _, hz⟩ := mem_biUnion.mp h
    exact (mem_resPN.mp hz).1

/-- The clauses of the extension `z ↔ a ∧ c`, in the order of `ERRefutes`. -/
def extCl (z : Fin N) (a c : Lit N) : CNF N :=
  {{(z, false), a}, {(z, false), c}, {(z, true), a.neg, c.neg}}

/-- The DRAT⁻ cost of one event on a virtual database of `m` clauses. -/
def evCost (m : ℕ) : ℕ := m * m + 3 * m + 3

/-- An admissible argument of the extension of `z`: a base name other than the host of `z` and
the hosts of live variables, or a live extension name. -/
def OkArg (L : Finset (Fin N)) (z v : Fin N) : Prop :=
  (v.val < n ∧ v ≠ H.bv (H.host z) ∧ ∀ z' ∈ L, v ≠ H.bv (H.host z')) ∨ v ∈ L

/-- **A hosted ER run** from `Γ₀`, with `s` events, reaching the virtual database `Γ` with live
extension names `L`. Lines are textbook resolvents; extensions are textbook (`z` new) plus the
hosting conditions; a retirement drops every clause of a live `z`. -/
inductive HRun (H : Host n N) (Γ₀ : CNF N) : CNF N → Finset (Fin N) → ℕ → Prop where
  | start : HRun H Γ₀ Γ₀ ∅ 0
  | line {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} {B₀ B₁ : Clause N} {p : Lit N} :
      HRun H Γ₀ Γ L s → B₀ ∈ Γ → B₁ ∈ Γ → p ∈ B₀ → p.neg ∈ B₁ →
      ¬ Taut (B₀.erase p ∪ B₁.erase p.neg) →
      (∀ z ∈ L, H.bv (H.host z) ∉ clauseVars (B₀.erase p ∪ B₁.erase p.neg)) →
      HRun H Γ₀ (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L (s + 1)
  | ext {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) (a c : Lit N) :
      HRun H Γ₀ Γ L s → n ≤ z.val → z ∉ L → (∀ C ∈ Γ, z ∉ clauseVars C) →
      a.1 ≠ z → c.1 ≠ z → a ≠ c.neg → (∀ z' ∈ L, H.host z' ≠ H.host z) →
      H.OkArg L z a.1 → H.OkArg L z c.1 →
      (∀ C ∈ Γ, H.bv (H.host z) ∈ clauseVars C → ∀ v ∈ clauseVars C,
        v ∉ L ∧ ∀ z' ∈ L, v ≠ H.bv (H.host z')) →
      HRun H Γ₀ (Γ ∪ extCl z a c) (insert z L) (s + 1)
  | retire {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (z : Fin N) :
      HRun H Γ₀ Γ L s → z ∈ L → HRun H Γ₀ (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) (s + 1)
  | del {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (C : Clause N) :
      HRun H Γ₀ Γ L s → C ∈ Γ → (∀ z ∈ L, H.bv (H.host z) ∉ clauseVars C) →
      HRun H Γ₀ (Γ.erase C) L (s + 1)

theorem fine_of_vars {L : Finset (Fin N)} {C : Clause N} (ho : ¬ H.IsOut L C) {v : Fin N}
    (hv : v ∈ clauseVars C) (hext : n ≤ v.val → v ∈ L) : H.Fine L v := by
  by_cases hn : v.val < n
  · exact .inl ⟨hn, fun z hz he => ho ⟨z, hz, he ▸ hv⟩⟩
  · exact .inr (hext (by omega))

theorem vars_res {B₀ B₁ : Clause N} {p : Lit N} {v : Fin N}
    (h : v ∈ clauseVars (B₀.erase p ∪ B₁.erase p.neg)) :
    v ∈ clauseVars B₀ ∨ v ∈ clauseVars B₁ := by
  rcases vars_union h with h | h
  · exact .inl (vars_erase h)
  · exact .inr (vars_erase h)

/-- A clause of `Γ` mentioning the host of `w` as a base name is in `hostCl`. -/
theorem mem_hostCl {Γ : CNF N} {w : Fin N} {C : Clause N} :
    C ∈ H.hostCl Γ w ↔ C ∈ Γ ∧ H.bv (H.host w) ∈ clauseVars C := mem_filter

theorem hostCl_insert {Γ : CNF N} {w : Fin N} {A : Clause N}
    (hA : H.bv (H.host w) ∉ clauseVars A) : H.hostCl (insert A Γ) w = H.hostCl Γ w := by
  unfold hostCl; rw [filter_insert, if_neg hA]

/-- **Line step.** Cost `≤ 1`. -/
theorem sim_line {F : CNF n} (hocc : ∀ x, Occurs F x) {Γ : CNF N} {L : Finset (Fin N)}
    (hG : H.Good Γ L) {B₀ B₁ : Clause N} {p : Lit N} (h₀ : B₀ ∈ Γ) (h₁ : B₁ ∈ Γ)
    (hp : p ∈ B₀) (hq : p.neg ∈ B₁) (ht : ¬ Taut (B₀.erase p ∪ B₁.erase p.neg))
    (hA : ∀ z ∈ L, H.bv (H.host z) ∉ clauseVars (B₀.erase p ∪ B₁.erase p.neg)) :
    (∃ k ≤ 1, Reach F (H.SimDB Γ L) (H.SimDB (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L) k) ∧
      H.Good (insert (B₀.erase p ∪ B₁.erase p.neg) Γ) L := by
  set A := B₀.erase p ∪ B₁.erase p.neg with hAdef
  have hAo : ¬ H.IsOut L A := fun ⟨z, hz, h⟩ => hA z hz h
  have hAext : ∀ v ∈ clauseVars A, n ≤ v.val → v ∈ L := fun v hv hn => by
    rcases vars_res hv with h | h
    · exact hG.ext B₀ h₀ v h hn
    · exact hG.ext B₁ h₁ v h hn
  have hAt : ¬ Taut (H.sc A) := H.sc_not_taut (fun v hv w hw h => H.sv_inj hG
    (H.fine_of_vars hAo hv (hAext v hv)) (H.fine_of_vars hAo hw (hAext w hw)) h) ht
  have hdb : H.SimDB (insert A Γ) L = insert (H.sc A) (H.SimDB Γ L) := by
    unfold SimDB
    rw [filter_insert, if_pos hAo, image_insert, insert_union]
    congr 2
    refine biUnion_congr rfl fun w hw => ?_
    unfold Rz Xz
    rw [H.hostCl_insert (hA w hw)]
  have hgood : H.Good (insert A Γ) L := by
    refine ⟨hG.inj, fun C hC v hv hn => ?_, fun z hz C hC hx v hv => ?_,
      fun C hC => ?_, hG.big⟩
    · rcases mem_insert.mp hC with rfl | hC
      · exact hAext v hv hn
      · exact hG.ext C hC v hv hn
    · rcases mem_insert.mp hC with rfl | hC
      · exact absurd hx (hA z hz)
      · exact hG.indep z hz C hC hx v hv
    · rcases mem_insert.mp hC with rfl | hC
      · exact ht
      · exact hG.taut C hC
  refine ⟨?_, hgood⟩
  rw [hdb]
  by_cases hpo : ∃ w ∈ L, p.1 = H.bv (H.host w)
  · obtain ⟨w, hw, hpw⟩ := hpo
    have hB₀ : B₀ ∈ H.hostCl Γ w := H.mem_hostCl.mpr ⟨h₀, hpw ▸ fst_mem_clauseVars hp⟩
    have hB₁ : B₁ ∈ H.hostCl Γ w := H.mem_hostCl.mpr ⟨h₁, by
      have := fst_mem_clauseVars hq; rwa [neg_fst, hpw] at this⟩
    have hscA : H.sc A = (H.sc B₀).erase (H.sl p) ∪ (H.sc B₁).erase (H.sl p.neg) := by
      rw [hAdef, sc_union, H.sc_erase fun l hl h => H.hostCl_sl_inj hG hw hB₀ hl hp h,
        H.sc_erase fun l hl h => H.hostCl_sl_inj hG hw hB₁ hl hq h]
    have hslp : H.sl p = (H.host w, p.2) := by
      unfold sl; rw [hpw, sv_bv]
    have hX₀ : H.sc B₀ ∈ H.Xz Γ w := mem_image_of_mem _ hB₀
    have hX₁ : H.sc B₁ ∈ H.Xz Γ w := mem_image_of_mem _ hB₁
    have hmem : H.sc A ∈ H.Rz Γ w := by
      unfold Rz Hosting.resolvents
      rw [mem_resPN]
      refine ⟨hAt, ?_⟩
      obtain ⟨pv, pb⟩ := p
      cases pb
      · refine ⟨H.sc B₁, mem_filter.mpr ⟨hX₁, ?_⟩, H.sc B₀, mem_filter.mpr ⟨hX₀, ?_⟩, ?_⟩
        · rw [← show H.sl (Lit.neg ((pv, false) : Lit N)) = (H.host w, true) by
            rw [sl_neg, hslp]; rfl]
          exact H.mem_sc.mpr ⟨_, hq, rfl⟩
        · rw [← hslp]; exact H.mem_sc.mpr ⟨_, hp, rfl⟩
        · rw [hscA, union_comm, sl_neg, hslp]; rfl
      · refine ⟨H.sc B₀, mem_filter.mpr ⟨hX₀, ?_⟩, H.sc B₁, mem_filter.mpr ⟨hX₁, ?_⟩, ?_⟩
        · rw [← hslp]; exact H.mem_sc.mpr ⟨_, hp, rfl⟩
        · rw [← show H.sl (Lit.neg ((pv, true) : Lit N)) = (H.host w, false) by
            rw [sl_neg, hslp]; rfl]
          exact H.mem_sc.mpr ⟨_, hq, rfl⟩
        · rw [hscA, sl_neg, hslp]; rfl
    refine ⟨0, Nat.zero_le _, Reach.refl.cast ?_ rfl⟩
    refine (insert_eq_of_mem ?_).symm
    unfold SimDB
    exact mem_union_right _ (mem_biUnion.mpr ⟨w, hw, hmem⟩)
  · simp only [not_exists, not_and] at hpo
    have notout : ∀ B ∈ Γ, ∀ q : Lit N, q ∈ B → q.1 = p.1 → B.erase q ⊆ A → ¬ H.IsOut L B := by
      rintro B _ q _ hqp hs ⟨w, hw, hx⟩
      obtain ⟨b, hb⟩ := mem_clauseVars.mp hx
      refine hA w hw (mem_clauseVars.mpr ⟨b, hs (mem_erase.mpr ⟨fun he => ?_, hb⟩)⟩)
      exact hpo w hw (by rw [← hqp, ← he])
    have m₀ : H.sc B₀ ∈ H.SimDB Γ L := mem_union_left _ (mem_image_of_mem H.sc
      (mem_filter.mpr ⟨h₀, notout B₀ h₀ p hp rfl subset_union_left⟩))
    have m₁ : H.sc B₁ ∈ H.SimDB Γ L := mem_union_left _ (mem_image_of_mem H.sc
      (mem_filter.mpr ⟨h₁, notout B₁ h₁ p.neg hq rfl subset_union_right⟩))
    have sub : ∀ B : Clause N, ∀ q : Lit N, B.erase q ⊆ A → (H.sc B).erase (H.sl q) ⊆ H.sc A := by
      intro B q hs u hu
      obtain ⟨hne, hu⟩ := mem_erase.mp hu
      obtain ⟨l, hl, rfl⟩ := H.mem_sc.mp hu
      exact H.mem_sc.mpr ⟨l, hs (mem_erase.mpr ⟨fun h => hne (by rw [h]), hl⟩), rfl⟩
    refine ⟨1, le_rfl, ?_⟩
    have := Reach.add (F := F) (Reach.refl (Γ := H.SimDB Γ L)) hAt (fun l _ => hocc l.1)
      (.inl (rup_of_res (p := H.sl p) m₀ m₁ (H.mem_sc.mpr ⟨p, hp, rfl⟩)
        (by rw [← sl_neg]; exact H.mem_sc.mpr ⟨p.neg, hq, rfl⟩)
        (sub B₀ p subset_union_left) (by rw [← sl_neg]; exact sub B₁ p.neg subset_union_right)))
    simpa using this

theorem not_taut_pair {l m : Lit n} (h : l.neg ≠ m) : ¬ Taut ({l, m} : Clause n) := fun ht => by
  rcases taut_insert ht with h' | h'
  · exact h (mem_singleton.mp h')
  · exact not_taut_singleton m h'

theorem not_taut_triple {l m k : Lit n} (h₁ : l.neg ≠ m) (h₂ : l.neg ≠ k) (h₃ : m.neg ≠ k) :
    ¬ Taut ({l, m, k} : Clause n) := fun ht => by
  rcases taut_insert ht with h' | h'
  · rcases mem_insert.mp h' with h' | h'
    · exact h₁ h'
    · exact h₂ (mem_singleton.mp h')
  · exact not_taut_pair h₃ h'

theorem sv_ok {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {z v : Fin N}
    (hhost : ∀ z' ∈ L, H.host z' ≠ H.host z) (h : H.OkArg L z v) :
    H.Fine L v ∧ H.sv v ≠ H.host z ∧ ∀ w ∈ insert z L, v ≠ H.bv (H.host w) := by
  rcases h with ⟨hv, hx, hL⟩ | hv
  · refine ⟨.inl ⟨hv, hL⟩, fun he => hx ?_, fun w hw => ?_⟩
    · rw [← he, H.sv_base hv]
    · rcases mem_insert.mp hw with rfl | hw
      · exact hx
      · exact hL w hw
  · refine ⟨.inr hv, ?_, fun w _ => (H.bv_ne_ext (hG.big v hv)).symm⟩
    rw [H.sv_ext (hG.big v hv)]; exact hhost v hv

theorem isOut_insert {L : Finset (Fin N)} {z : Fin N} {C : Clause N} :
    H.IsOut (insert z L) C ↔ H.bv (H.host z) ∈ clauseVars C ∨ H.IsOut L C := by
  unfold IsOut; simp [mem_insert]

theorem sl_z {z : Fin N} (hz : n ≤ z.val) (b : Bool) : H.sl (z, b) = (H.host z, b) := by
  unfold sl; rw [H.sv_ext hz]

/-- **Extension step.** Evacuate the host, then add the three images (blocked/RAT).
Cost `|R_x| + |X_x| + 3 ≤ evCost |Γ|`. -/
theorem sim_ext {F : CNF n} (hocc : ∀ x, Occurs F x) {Γ : CNF N} {L : Finset (Fin N)}
    (hG : H.Good Γ L) (z : Fin N) (a c : Lit N) (hz : n ≤ z.val) (hzL : z ∉ L)
    (hzΓ : ∀ C ∈ Γ, z ∉ clauseVars C) (ha : a.1 ≠ z) (hc : c.1 ≠ z) (hac : a ≠ c.neg)
    (hhost : ∀ z' ∈ L, H.host z' ≠ H.host z) (oka : H.OkArg L z a.1) (okc : H.OkArg L z c.1)
    (hind : ∀ C ∈ Γ, H.bv (H.host z) ∈ clauseVars C → ∀ v ∈ clauseVars C,
      v ∉ L ∧ ∀ z' ∈ L, v ≠ H.bv (H.host z')) :
    (∃ k ≤ evCost Γ.card, Reach F (H.SimDB Γ L) (H.SimDB (Γ ∪ extCl z a c) (insert z L)) k) ∧
      H.Good (Γ ∪ extCl z a c) (insert z L) := by
  set x := H.host z with hxdef
  obtain ⟨fa, sa, oa⟩ := H.sv_ok hG hhost oka
  obtain ⟨fc, sc', oc⟩ := H.sv_ok hG hhost okc
  -- the extension clauses
  have hvars : ∀ E ∈ extCl z a c, ∀ v ∈ clauseVars E, v = z ∨ v = a.1 ∨ v = c.1 := by
    intro E hE v hv
    obtain ⟨b, hb⟩ := mem_clauseVars.mp hv
    unfold extCl at hE
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hb
    · rcases hb with h | h
      · exact .inl (congrArg Prod.fst h)
      · exact .inr (.inl (congrArg Prod.fst h))
    · rcases hb with h | h
      · exact .inl (congrArg Prod.fst h)
      · exact .inr (.inr (congrArg Prod.fst h))
    · rcases hb with h | h | h
      · exact .inl (congrArg Prod.fst h)
      · exact .inr (.inl (congrArg Prod.fst h))
      · exact .inr (.inr (congrArg Prod.fst h))
  have hnohost : ∀ E ∈ extCl z a c, ∀ w ∈ insert z L, H.bv (H.host w) ∉ clauseVars E := by
    intro E hE w hw hv
    rcases hvars E hE _ hv with h | h | h
    · exact H.bv_ne_ext hz h
    · exact oa w hw h.symm
    · exact oc w hw h.symm
  have hnotout : ∀ E ∈ extCl z a c, ¬ H.IsOut (insert z L) E :=
    fun E hE ⟨w, hw, h⟩ => hnohost E hE w hw h
  have hhostCl : ∀ w ∈ insert z L, H.hostCl (Γ ∪ extCl z a c) w = H.hostCl Γ w := by
    intro w hw
    unfold hostCl; rw [filter_union]
    convert union_empty _
    exact filter_eq_empty_iff.mpr fun E hE => hnohost E hE w hw
  -- facts about the current simulated database
  have hd : ∀ C ∈ Γ, ¬ H.IsOut L C → (x ∈ clauseVars (H.sc C) ↔ H.bv x ∈ clauseVars C) := by
    intro C hC ho
    rw [H.vars_sc]
    constructor
    · rintro ⟨v, hv, he⟩
      rcases H.fine_of_notOut hG hC ho hv with ⟨hb, _⟩ | hv'
      · rwa [← he, H.sv_base hb]
      · rw [H.sv_ext (hG.big v hv')] at he; exact absurd he (hhost v hv')
    · intro h; exact ⟨_, h, H.sv_bv x⟩
  have he : ∀ w ∈ L, ∀ D ∈ H.Rz Γ w, x ∉ clauseVars D := by
    intro w hw D hD hx
    obtain ⟨C, hC, v, hv, hsv⟩ := H.vars_Rz hD hx
    have hb := H.base_of_hostCl hG hw hC hv
    have : v = H.bv x := by rw [← hsv, H.sv_base hb]
    obtain ⟨hCΓ, hCw⟩ := H.mem_hostCl.mp hC
    exact (hind C hCΓ (this ▸ hv) _ hCw).2 w hw rfl
  have hfo : ∀ C ∈ H.hostCl Γ z, ¬ H.IsOut L C := by
    rintro C hC ⟨w, hw, h⟩
    obtain ⟨hCΓ, hCx⟩ := H.mem_hostCl.mp hC
    exact (hind C hCΓ hCx _ h).2 w hw rfl
  have hxcl : xcl (H.SimDB Γ L) x = H.Xz Γ z := by
    ext D
    rw [mem_xcl]
    unfold SimDB Xz
    constructor
    · rintro ⟨hD, hx⟩
      rcases mem_union.mp hD with hD | hD
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
        obtain ⟨hCΓ, ho⟩ := mem_filter.mp hC
        exact mem_image_of_mem _ (H.mem_hostCl.mpr ⟨hCΓ, (hd C hCΓ ho).mp hx⟩)
      · obtain ⟨w, hw, hD⟩ := mem_biUnion.mp hD
        exact absurd hx (he w hw D hD)
    · intro hD
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
      obtain ⟨hCΓ, hCx⟩ := H.mem_hostCl.mp hC
      exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hCΓ, hfo C hC⟩)),
        (hd C hCΓ (hfo C hC)).mpr hCx⟩
  have hres : Hosting.resolvents (H.SimDB Γ L) x = H.Rz Γ z := by
    rw [← resolvents_xcl, hxcl]; rfl
  have hT := H.simDB_taut hG
  have hT' : ∀ C ∈ H.SimDB Γ L, x ∈ clauseVars C → ¬ Taut C := fun C hC _ => hT C hC
  have hev := reach_evacuate (F := F) hocc (H.SimDB Γ L) x hT'
  have hfree := not_mem_vars_dp hT'
  -- the three images
  set e₁ : Clause n := {(x, false), H.sl a}
  set e₂ : Clause n := {(x, false), H.sl c}
  set e₃ : Clause n := {(x, true), (H.sl a).neg, (H.sl c).neg}
  have hxa : (H.sl a).1 ≠ x := sa
  have hxc : (H.sl c).1 ≠ x := sc'
  have hslac : H.sl a ≠ (H.sl c).neg := fun h => hac (Prod.ext
    (H.sv_inj hG fa fc (congrArg Prod.fst h)) (show (H.sl a).2 = ((H.sl c).neg).2 from congrArg
        Prod.snd h))
  have t₁ : ¬ Taut e₁ := not_taut_pair fun h => hxa (by rw [← h]; rfl)
  have t₂ : ¬ Taut e₂ := not_taut_pair fun h => hxc (by rw [← h]; rfl)
  have t₃ : ¬ Taut e₃ := not_taut_triple (fun h => hxa (by rw [← neg_fst, ← h]; rfl))
    (fun h => hxc (by rw [← neg_fst, ← h]; rfl)) (fun h => hslac (by rw [← h, neg_neg]))
  have nx : ∀ D ∈ dp (H.SimDB Γ L) x, ∀ b, (x, b) ∉ D :=
    fun D hD b hb => hfree D hD (fst_mem_clauseVars hb)
  have r₁ := Reach.add (F := F) hev t₁ (fun l _ => hocc l.1)
    (.inr ⟨(x, false), mem_insert_self _ _, fun D hD hn => absurd hn (nx D hD true)⟩)
  have r₂ := Reach.add (F := F) r₁ t₂ (fun l _ => hocc l.1)
    (.inr ⟨(x, false), mem_insert_self _ _, fun D hD hn => by
      exfalso
      rcases mem_insert.mp hD with rfl | hD
      · change (x, true) ∈ e₁ at hn
        simp only [e₁, mem_insert, mem_singleton] at hn
        rcases hn with h | h
        · simp at h
        · exact hxa (by rw [← h])
      · exact nx D hD true hn⟩)
  have r₃ := Reach.add (F := F) r₂ t₃ (fun l _ => hocc l.1)
    (.inr ⟨(x, true), mem_insert_self _ _, fun D hD hn => by
      change (x, false) ∈ D at hn
      have key : ∀ m : Lit n, m.1 ≠ x → D = {(x, false), m} → m.neg ∈ e₃ →
          Taut (e₃.erase (x, true) ∪ D.erase (Lit.neg ((x, true) : Lit n))) := by
        rintro m hm rfl hme
        refine taut_iff'.mpr ⟨m, mem_union_right _ (mem_erase.mpr ⟨fun h => hm (by rw [h]; rfl),
          mem_insert_of_mem (mem_singleton_self _)⟩), mem_union_left _ (mem_erase.mpr
          ⟨fun h => hm (by rw [← neg_fst, h]), hme⟩)⟩
      rcases mem_insert.mp hD with rfl | hD
      · exact .inl (key _ hxc rfl (by simp [e₃]))
      · rcases mem_insert.mp hD with rfl | hD
        · exact .inl (key _ hxa rfl (by simp [e₃]))
        · exact absurd hn (nx D hD false)⟩)
  -- the target
  have himg : (extCl z a c).image H.sc = {e₁, e₂, e₃} := by
    unfold extCl sc
    simp only [image_insert, image_singleton, sl_neg, H.sl_z hz]
    rfl
  have htarget : H.SimDB (Γ ∪ extCl z a c) (insert z L) =
      insert e₃ (insert e₂ (insert e₁ (dp (H.SimDB Γ L) x))) := by
    have h1 : (Γ ∪ extCl z a c).filter (fun C => ¬ H.IsOut (insert z L) C) =
        Γ.filter (fun C => ¬ H.IsOut (insert z L) C) ∪ extCl z a c := by
      rw [filter_union, filter_true_of_mem hnotout]
    have h2 : (insert z L).biUnion (H.Rz (Γ ∪ extCl z a c)) =
        H.Rz Γ z ∪ L.biUnion (H.Rz Γ) := by
      rw [biUnion_insert]
      congr 1
      · unfold Rz Xz; rw [hhostCl z (mem_insert_self _ _)]
      · refine biUnion_congr rfl fun w hw => ?_
        unfold Rz Xz; rw [hhostCl w (mem_insert_of_mem hw)]
    have h3 : (Γ.filter fun C => ¬ H.IsOut (insert z L) C).image H.sc =
        ((Γ.filter fun C => ¬ H.IsOut L C).image H.sc).filter fun D => x ∉ clauseVars D := by
      ext D
      simp only [mem_image, mem_filter, H.isOut_insert, not_or]
      constructor
      · rintro ⟨C, ⟨hC, hx, ho⟩, rfl⟩
        exact ⟨⟨C, ⟨hC, ho⟩, rfl⟩, fun h => hx ((hd C hC ho).mp h)⟩
      · rintro ⟨⟨C, ⟨hC, ho⟩, rfl⟩, hx⟩
        exact ⟨C, ⟨hC, fun h => hx ((hd C hC ho).mpr h), ho⟩, rfl⟩
    have h4 : (L.biUnion (H.Rz Γ)).filter (fun D => x ∉ clauseVars D) = L.biUnion (H.Rz Γ) :=
      filter_true_of_mem fun D hD => by
        obtain ⟨w, hw, hD⟩ := mem_biUnion.mp hD
        exact he w hw D hD
    have hdp : dp (H.SimDB Γ L) x = (Γ.filter fun C => ¬ H.IsOut (insert z L) C).image H.sc ∪
        L.biUnion (H.Rz Γ) ∪ H.Rz Γ z := by
      unfold dp
      rw [hres, h3, ← h4]
      unfold SimDB
      rw [filter_union]
    rw [hdp]
    unfold SimDB
    rw [h1, image_union, himg, h2]
    ext D
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  refine ⟨⟨_, ?_, r₃.cast htarget.symm rfl⟩, ?_⟩
  · have hc1 : (Hosting.resolvents (H.SimDB Γ L) x).card ≤ Γ.card * Γ.card := by
      rw [← resolvents_xcl, hxcl]
      refine (card_resolvents_le _ _).trans (Nat.mul_le_mul ?_ ?_) <;>
        exact (card_filter_le _ _).trans (H.card_Xz_le Γ z)
    have hc2 : (xcl (H.SimDB Γ L) x).card ≤ Γ.card := by rw [hxcl]; exact H.card_Xz_le Γ z
    unfold evCost; omega
  · refine ⟨fun w hw w' hw' h => ?_, fun C hC v hv hn => ?_, fun w hw C hC hx v hv => ?_,
      fun C hC => ?_, fun w hw => ?_⟩
    · rcases mem_insert.mp hw with h1 | h1 <;> rcases mem_insert.mp hw' with h2 | h2
      · rw [h1, h2]
      · rw [h1] at h; exact absurd h.symm (hhost w' h2)
      · rw [h2] at h; exact absurd h (hhost w h1)
      · exact hG.inj w h1 w' h2 h
    · rcases mem_union.mp hC with hC | hC
      · exact mem_insert_of_mem (hG.ext C hC v hv hn)
      · rcases hvars C hC v hv with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · rcases oka with ⟨h, _⟩ | h
          · omega
          · exact mem_insert_of_mem h
        · rcases okc with ⟨h, _⟩ | h
          · omega
          · exact mem_insert_of_mem h
    · rcases mem_union.mp hC with hC | hC
      swap
      · exact absurd hx (hnohost C hC w hw)
      have hvz : v ≠ z := fun h => hzΓ C hC (h ▸ hv)
      rcases mem_insert.mp hw with hwz | hw
      · rw [hwz] at hx
        obtain ⟨h1, h2⟩ := hind C hC hx v hv
        refine ⟨fun h => (mem_insert.mp h).elim hvz h1, fun z' hz' hne => ?_⟩
        rcases mem_insert.mp hz' with hz'z | hz'
        · exact absurd (hz'z.trans hwz.symm) hne
        · exact h2 z' hz'
      · obtain ⟨h1, h2⟩ := hG.indep w hw C hC hx v hv
        refine ⟨fun h => (mem_insert.mp h).elim hvz h1, fun z' hz' hne => ?_⟩
        rcases mem_insert.mp hz' with hz'z | hz'
        · rw [hz'z]
          intro hvx
          exact (hind C hC (hvx ▸ hv) _ hx).2 w hw rfl
        · exact h2 z' hz' hne
    · rcases mem_union.mp hC with hC | hC
      · exact hG.taut C hC
      · unfold extCl at hC
        simp only [mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact not_taut_pair fun h => ha (by rw [← h]; rfl)
        · exact not_taut_pair fun h => hc (by rw [← h]; rfl)
        · exact not_taut_triple (fun h => ha (by rw [← neg_fst, ← h]; rfl))
            (fun h => hc (by rw [← neg_fst, ← h]; rfl))
            (fun h => hac (by rw [← h, neg_neg]))
    · rcases mem_insert.mp hw with rfl | hw
      · exact hz
      · exact hG.big w hw

/-- **Retirement.** Delete the clauses of the host (the images of the clauses of `z`), restore
the original clauses of the host (blocked/RAT, `reach_restore`), delete the resolvents no longer
needed. Cost `≤ |Γ| + 2|Γ| + |Γ|² ≤ evCost |Γ|`. -/
theorem sim_retire {F : CNF n} (hocc : ∀ x, Occurs F x) {Γ : CNF N} {L : Finset (Fin N)}
    (hG : H.Good Γ L) (z : Fin N) (hz : z ∈ L) :
    (∃ k ≤ evCost Γ.card, Reach F (H.SimDB Γ L)
      (H.SimDB (Γ.filter fun C => z ∉ clauseVars C) (L.erase z)) k) ∧
      H.Good (Γ.filter fun C => z ∉ clauseVars C) (L.erase z) := by
  set x := H.host z with hxdef
  set Γ' := Γ.filter fun C => z ∉ clauseVars C
  have r1 : ∀ C ∈ Γ, ¬ H.IsOut L C → (x ∈ clauseVars (H.sc C) ↔ z ∈ clauseVars C) := by
    intro C hC ho
    rw [H.vars_sc]
    constructor
    · rintro ⟨v, hv, he⟩
      rcases H.fine_of_notOut hG hC ho hv with ⟨hb, hL⟩ | hv'
      · exact absurd (show v = H.bv (H.host z) by rw [← H.sv_base hb, he]) (hL z hz)
      · rw [H.sv_ext (hG.big v hv')] at he
        rwa [← hG.inj v hv' z hz he]
    · intro h; exact ⟨z, h, H.sv_ext (hG.big z hz)⟩
  have r2 : ∀ w ∈ L, ∀ D ∈ H.Rz Γ w, x ∉ clauseVars D := by
    intro w hw D hD hx
    by_cases hwz : w = z
    · subst hwz; exact H.Rz_not_host hG hw hD hx
    · obtain ⟨C, hC, v, hv, hsv⟩ := H.vars_Rz hD hx
      have hb := H.base_of_hostCl hG hw hC hv
      obtain ⟨hCΓ, hCw⟩ := H.mem_hostCl.mp hC
      exact (hG.indep w hw C hCΓ hCw v hv).2 z hz (fun h => hwz h.symm)
        (by rw [← H.sv_base hb, hsv])
  have r4 : ∀ w ∈ L, H.hostCl Γ' w = H.hostCl Γ w := by
    intro w hw
    unfold hostCl
    simp only [Γ', filter_filter]
    exact filter_congr fun C hC => ⟨fun h => h.2, fun h =>
      ⟨fun hzC => (hG.indep w hw C hC h z hzC).1 hz, h⟩⟩
  have hSx : (H.SimDB Γ L).filter (fun D => x ∉ clauseVars D) =
      (Γ.filter fun C => ¬ H.IsOut L C ∧ z ∉ clauseVars C).image H.sc ∪ L.biUnion (H.Rz Γ) := by
    unfold SimDB
    rw [filter_union]
    congr 1
    · ext D
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨C, ⟨hC, ho⟩, rfl⟩, hx⟩
        exact ⟨C, ⟨hC, ho, fun h => hx ((r1 C hC ho).mpr h)⟩, rfl⟩
      · rintro ⟨C, ⟨hC, ho, hzC⟩, rfl⟩
        exact ⟨⟨C, ⟨hC, ho⟩, rfl⟩, fun h => hzC ((r1 C hC ho).mp h)⟩
    · exact filter_true_of_mem fun D hD => by
        obtain ⟨w, hw, hD⟩ := mem_biUnion.mp hD
        exact r2 w hw D hD
  have hXT : ∀ C ∈ H.Xz Γ z, x ∈ clauseVars C → ¬ Taut C := fun C hC _ => H.Xz_taut hG hz C hC
  set Δ := H.SimDB Γ L \ xcl (H.SimDB Γ L) x
  have hΔ : Δ = (H.SimDB Γ L).filter (fun D => x ∉ clauseVars D) := by
    ext D; simp only [Δ, mem_sdiff, mem_xcl, mem_filter]; tauto
  have h1 := Reach.delSet (F := F) (H.SimDB Γ L) (xcl (H.SimDB Γ L) x) (filter_subset _ _)
  have hRz : H.Rz Γ z ⊆ Δ := fun D hD => by
    rw [hΔ, mem_filter]
    exact ⟨by unfold SimDB; exact mem_union_right _ (mem_biUnion.mpr ⟨z, hz, hD⟩),
      H.Rz_not_host hG hz hD⟩
  have h2 := reach_restore (F := F) hocc Δ (posCl (H.Xz Γ z) x) (negCl (H.Xz Γ z) x) x
    (posCl_spec hXT) (negCl_spec hXT)
    (fun C hC => by rw [hΔ] at hC; exact (mem_filter.mp hC).2) hRz
  set T := H.SimDB Γ' (L.erase z)
  have hPN : posCl (H.Xz Γ z) x ∪ negCl (H.Xz Γ z) x = H.Xz Γ z := by
    ext D
    simp only [mem_union, posCl, negCl, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      obtain ⟨b, hb⟩ := mem_clauseVars.mp (H.host_mem_Xz h)
      cases b
      · exact .inr ⟨h, hb⟩
      · exact .inl ⟨h, hb⟩
  have hsplit : L.biUnion (H.Rz Γ) = H.Rz Γ z ∪ (L.erase z).biUnion (H.Rz Γ) := by
    conv_lhs => rw [← insert_erase hz]
    rw [biUnion_insert]
  have hT : T = (Γ.filter fun C => ¬ H.IsOut L C ∧ z ∉ clauseVars C).image H.sc ∪ H.Xz Γ z ∪
      (L.erase z).biUnion (H.Rz Γ) := by
    simp only [T, SimDB]
    congr 1
    · unfold Xz
      rw [← image_union]
      congr 1
      ext C
      simp only [Γ', mem_filter, mem_union, H.mem_hostCl]
      constructor
      · rintro ⟨⟨hC, hzC⟩, ho⟩
        by_cases hx : H.bv x ∈ clauseVars C
        · exact .inr ⟨hC, hx⟩
        · refine .inl ⟨hC, fun ⟨w, hw, hw'⟩ => ?_, hzC⟩
          by_cases hwz : w = z
          · exact hx (hwz ▸ hw' : H.bv (H.host z) ∈ clauseVars C)
          · exact ho ⟨w, mem_erase.mpr ⟨hwz, hw⟩, hw'⟩
      · rintro (⟨hC, ho, hzC⟩ | ⟨hC, hx⟩)
        · exact ⟨⟨hC, hzC⟩, fun ⟨w, hw, hw'⟩ => ho ⟨w, mem_of_mem_erase hw, hw'⟩⟩
        · refine ⟨⟨hC, fun hzC => (hG.indep z hz C hC hx z hzC).1 hz⟩,
            fun ⟨w, hw, hw'⟩ => ?_⟩
          obtain ⟨hwz, hw⟩ := mem_erase.mp hw
          exact (hG.indep z hz C hC hx _ hw').2 w hw hwz rfl
    · refine biUnion_congr rfl fun w hw => ?_
      unfold Rz Xz
      rw [r4 w (mem_of_mem_erase hw)]
  have hmid : Δ ∪ posCl (H.Xz Γ z) x ∪ negCl (H.Xz Γ z) x = T ∪ H.Rz Γ z := by
    rw [union_assoc, hPN, hΔ, hSx, hT, hsplit]
    ext D; simp only [mem_union]; tauto
  have h3 := Reach.delSet (F := F) (Δ ∪ posCl (H.Xz Γ z) x ∪ negCl (H.Xz Γ z) x)
    (H.Rz Γ z \ T) (fun D hD => by
      rw [hmid]; exact mem_union_right _ (mem_sdiff.mp hD).1)
  have hend : (Δ ∪ posCl (H.Xz Γ z) x ∪ negCl (H.Xz Γ z) x) \ (H.Rz Γ z \ T) = T := by
    rw [hmid]; ext D; simp only [mem_sdiff, mem_union]; tauto
  refine ⟨⟨_, ?_, ((h1.trans h2).trans h3).cast hend rfl⟩, ?_⟩
  · have c1 : (xcl (H.SimDB Γ L) x).card ≤ Γ.card := by
      refine (card_le_card (show xcl (H.SimDB Γ L) x ⊆
        (Γ.filter fun C => ¬ H.IsOut L C).image H.sc from ?_)).trans
        (card_image_le.trans (card_filter_le _ _))
      intro D hD
      obtain ⟨hD, hx⟩ := mem_xcl.mp hD
      unfold SimDB at hD
      rcases mem_union.mp hD with hD | hD
      · exact hD
      · obtain ⟨w, hw, hD⟩ := mem_biUnion.mp hD
        exact absurd hx (r2 w hw D hD)
    have c2 : (posCl (H.Xz Γ z) x).card ≤ Γ.card :=
      (card_filter_le _ _).trans (H.card_Xz_le Γ z)
    have c3 : (negCl (H.Xz Γ z) x).card ≤ Γ.card :=
      (card_filter_le _ _).trans (H.card_Xz_le Γ z)
    have c4 : (H.Rz Γ z \ T).card ≤ Γ.card * Γ.card := by
      refine (card_le_card sdiff_subset).trans ((card_resolvents_le _ _).trans (Nat.mul_le_mul ?_
          ?_)) <;>
        exact (card_filter_le _ _).trans (H.card_Xz_le Γ z)
    unfold evCost; omega
  · refine ⟨fun w hw w' hw' h => hG.inj w (mem_of_mem_erase hw) w' (mem_of_mem_erase hw') h,
      fun C hC v hv hn => ?_, fun w hw C hC hx v hv => ?_, fun C hC => hG.taut C
      (mem_filter.mp hC).1, fun w hw => hG.big w (mem_of_mem_erase hw)⟩
    · obtain ⟨hC, hzC⟩ := mem_filter.mp hC
      exact mem_erase.mpr ⟨fun h => hzC (h ▸ hv), hG.ext C hC v hv hn⟩
    · obtain ⟨h1, h2⟩ := hG.indep w (mem_of_mem_erase hw) C (mem_filter.mp hC).1 hx v hv
      exact ⟨fun h => h1 (mem_of_mem_erase h), fun z' hz' hne => h2 z' (mem_of_mem_erase hz') hne⟩

/-- `σ` is injective on the clauses of `Γ` that avoid the live hosts. -/
theorem sc_injOn {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) {C C' : Clause N}
    (hC : C ∈ Γ) (ho : ¬ H.IsOut L C) (hC' : C' ∈ Γ) (ho' : ¬ H.IsOut L C')
    (h : H.sc C = H.sc C') : C = C' := by
  have key : ∀ {A B : Clause N}, A ∈ Γ → ¬ H.IsOut L A → B ∈ Γ → ¬ H.IsOut L B →
      H.sc A = H.sc B → A ⊆ B := by
    intro A B hA hoA hB hoB he l hl
    obtain ⟨l', hl', he'⟩ := H.mem_sc.mp (he ▸ H.mem_sc.mpr ⟨l, hl, rfl⟩ : H.sl l ∈ H.sc B)
    have : l' = l := Prod.ext (H.sv_inj hG (H.fine_of_notOut hG hB hoB (fst_mem_clauseVars hl'))
      (H.fine_of_notOut hG hA hoA (fst_mem_clauseVars hl)) (congrArg Prod.fst he'))
      (show (H.sl l').2 = (H.sl l).2 from congrArg Prod.snd he')
    exact this ▸ hl'
  exact Subset.antisymm (key hC ho hC' ho' h) (key hC' ho' hC ho h.symm)

/-- **Deletion** of a clause avoiding the live hosts. Cost `≤ 1`. -/
theorem sim_del {F : CNF n} {Γ : CNF N} {L : Finset (Fin N)} (hG : H.Good Γ L) (C : Clause N)
    (hC : C ∈ Γ) (hA : ∀ z ∈ L, H.bv (H.host z) ∉ clauseVars C) :
    (∃ k ≤ 1, Reach F (H.SimDB Γ L) (H.SimDB (Γ.erase C) L) k) ∧ H.Good (Γ.erase C) L := by
  have ho : ¬ H.IsOut L C := fun ⟨z, hz, h⟩ => hA z hz h
  have hR : L.biUnion (H.Rz (Γ.erase C)) = L.biUnion (H.Rz Γ) := by
    refine biUnion_congr rfl fun w hw => ?_
    have e : (Γ.erase C).filter (fun D => H.bv (H.host w) ∈ clauseVars D) =
        Γ.filter (fun D => H.bv (H.host w) ∈ clauseVars D) := by
      ext D; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨fun e => hA w hw (e ▸ h'), h⟩, h'⟩
    unfold Rz Xz hostCl
    rw [e]
  have hfirst : ((Γ.erase C).filter fun D => ¬ H.IsOut L D).image H.sc =
      ((Γ.filter fun D => ¬ H.IsOut L D).image H.sc).erase (H.sc C) := by
    ext D
    simp only [mem_image, mem_filter, mem_erase]
    constructor
    · rintro ⟨C', ⟨⟨hne, hC'⟩, ho'⟩, rfl⟩
      exact ⟨fun h => hne (H.sc_injOn hG hC' ho' hC ho h), C', ⟨hC', ho'⟩, rfl⟩
    · rintro ⟨hne, C', ⟨hC', ho'⟩, rfl⟩
      exact ⟨C', ⟨⟨fun h => hne (by rw [h]), hC'⟩, ho'⟩, rfl⟩
  have hgood : H.Good (Γ.erase C) L :=
    ⟨hG.inj, fun D hD => hG.ext D (mem_of_mem_erase hD),
      fun z hz D hD => hG.indep z hz D (mem_of_mem_erase hD),
      fun D hD => hG.taut D (mem_of_mem_erase hD), hG.big⟩
  refine ⟨?_, hgood⟩
  have hmem : H.sc C ∈ H.SimDB Γ L :=
    mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hC, ho⟩))
  unfold SimDB at hmem ⊢
  rw [hR, hfirst]
  by_cases hin : H.sc C ∈ L.biUnion (H.Rz Γ)
  · refine ⟨0, Nat.zero_le _, Reach.refl.cast ?_ rfl⟩
    ext D; simp only [mem_union, mem_erase]
    constructor
    · rintro (h | h)
      · by_cases hD : D = H.sc C
        · exact .inr (hD ▸ hin)
        · exact .inl ⟨hD, h⟩
      · exact .inr h
    · rintro (⟨_, h⟩ | h)
      · exact .inl h
      · exact .inr h
  · refine ⟨1, le_rfl, (Reach.del Reach.refl hmem).cast ?_ rfl⟩
    ext D; simp only [mem_union, mem_erase]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact .inl ⟨hne, h⟩
      · exact .inr h
    · rintro (⟨hne, h⟩ | h)
      · exact ⟨hne, .inl h⟩
      · exact ⟨fun hD => hin (hD ▸ h), .inr h⟩

theorem evCost_mono {a b : ℕ} (h : a ≤ b) : evCost a ≤ evCost b := by
  unfold evCost
  have := Nat.mul_le_mul h h
  omega

/-- **The hosting simulation.** Along a hosted run of `s` events from `Γ₀` (with the invariant
at the start), the simulated database is reached from `SimDB Γ₀ ∅` by a DRAT⁻ segment of at
most `s · evCost (|Γ₀| + 3s)` steps. -/
theorem hrun_sim {F : CNF n} (hocc : ∀ x, Occurs F x) {Γ₀ : CNF N} (h0 : H.Good Γ₀ ∅)
    {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (h : HRun H Γ₀ Γ L s) :
    H.Good Γ L ∧ Γ.card ≤ Γ₀.card + 3 * s ∧
      ∃ k ≤ s * evCost (Γ₀.card + 3 * s), Reach F (H.SimDB Γ₀ ∅) (H.SimDB Γ L) k := by
  induction h with
  | start => exact ⟨h0, by omega, 0, Nat.zero_le _, Reach.refl⟩
  | @line Γ L s B₀ B₁ p _ h₀ h₁ hp hq ht hA ih =>
    obtain ⟨hG, hc, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := H.sim_line hocc hG h₀ h₁ hp hq ht hA
    refine ⟨hG', (card_insert_le _ _).trans (by omega), k + j, ?_, hr.trans hr'⟩
    have m := evCost_mono (show Γ₀.card + 3 * s ≤ Γ₀.card + 3 * (s + 1) by omega)
    have : 1 ≤ evCost (Γ₀.card + 3 * (s + 1)) := by unfold evCost; omega
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left s m)) (hj.trans this)
  | @ext Γ L s z a c _ hz hzL hzΓ ha hc hac hhost oka okc hind ih =>
    obtain ⟨hG, hcard, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := H.sim_ext hocc hG z a c hz hzL hzΓ ha hc hac hhost oka okc hind
    have hc3 : (extCl z a c).card ≤ 3 := by
      unfold extCl
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (by rw [card_singleton])))
    refine ⟨hG', (card_union_le _ _).trans (by omega), k + j, ?_, hr.trans hr'⟩
    have m := evCost_mono (show Γ₀.card + 3 * s ≤ Γ₀.card + 3 * (s + 1) by omega)
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left s m))
      (hj.trans (evCost_mono (by omega)))
  | @retire Γ L s z _ hz ih =>
    obtain ⟨hG, hcard, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := H.sim_retire hocc hG z hz
    refine ⟨hG', (card_filter_le _ _).trans (by omega), k + j, ?_, hr.trans hr'⟩
    have m := evCost_mono (show Γ₀.card + 3 * s ≤ Γ₀.card + 3 * (s + 1) by omega)
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left s m))
      (hj.trans (evCost_mono (by omega)))
  | @del Γ L s C _ hC hA ih =>
    obtain ⟨hG, hcard, k, hk, hr⟩ := ih
    obtain ⟨⟨j, hj, hr'⟩, hG'⟩ := H.sim_del (F := F) hG C hC hA
    refine ⟨hG', (card_erase_le).trans (by omega), k + j, ?_, hr.trans hr'⟩
    have m := evCost_mono (show Γ₀.card + 3 * s ≤ Γ₀.card + 3 * (s + 1) by omega)
    have : 1 ≤ evCost (Γ₀.card + 3 * (s + 1)) := by unfold evCost; omega
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left s m)) (hj.trans this)

theorem sc_embed (C : Clause n) :
    H.sc (C.image fun l => (Fin.castLE H.le l.1, l.2)) = C := by
  unfold sc
  rw [image_image]
  convert image_id (s := C)
  funext l
  simp only [Function.comp, sl, id]
  exact Prod.ext (H.sv_bv l.1) rfl

theorem simDB_embed (F : CNF n) : H.SimDB (embed H.le F) ∅ = F := by
  unfold SimDB embed
  rw [biUnion_empty, union_empty, filter_true_of_mem (fun C _ ⟨z, hz, _⟩ => by simp at hz),
    image_image]
  convert image_id (s := F)
  funext C
  exact H.sc_embed C

theorem good_embed {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) : H.Good (embed H.le F) ∅ := by
  refine ⟨by simp, fun C hC v hv hn => ?_, by simp, fun C hC ht => ?_, by simp⟩
  · exfalso
    obtain ⟨C₀, _, rfl⟩ := mem_image.mp hC
    obtain ⟨b, hb⟩ := mem_clauseVars.mp hv
    obtain ⟨l, _, hl⟩ := mem_image.mp hb
    have := congrArg (fun q : Lit N => q.1.val) hl
    simp at this
    have := l.1.isLt
    omega
  · obtain ⟨C₀, hC₀, rfl⟩ := mem_image.mp hC
    obtain ⟨x, h1, h2⟩ := ht
    obtain ⟨l, hl, he⟩ := mem_image.mp h1
    obtain ⟨l', hl', he'⟩ := mem_image.mp h2
    have e1 : l.1 = l'.1 := Fin.castLE_injective H.le
      ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm)
    refine hF C₀ hC₀ ⟨l.1, ?_, ?_⟩
    · have : l.2 = true := congrArg Prod.snd he
      rwa [show l = (l.1, true) from Prod.ext rfl this] at hl
    · have : l'.2 = false := congrArg Prod.snd he'
      rw [e1]; rwa [show l' = (l'.1, false) from Prod.ext rfl this] at hl'

/-- **Hosting theorem.** A hosted ER refutation of `F` (every clause of `F` non-tautological,
every variable occurring) with `s` events gives a DRAT⁻ refutation of `F`, on its own `n`
variables, with at most `s · ((|F| + 3s)² + 3(|F| + 3s) + 3)` steps. -/
theorem hosted_dratMinus {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (h : HRun H (embed H.le F) Γ L s)
    (he : (∅ : Clause N) ∈ Γ) :
    ∃ E, DRefutes .RAT F E ∧ E.length ≤ s * evCost (F.card + 3 * s) := by
  obtain ⟨_, _, k, hk, hr⟩ := H.hrun_sim hocc (H.good_embed hF) h
  rw [H.simDB_embed] at hr
  have hmem : (∅ : Clause n) ∈ H.SimDB Γ L := by
    unfold SimDB
    refine mem_union_left _ (mem_image.mpr ⟨∅, mem_filter.mpr ⟨he, fun ⟨z, _, hz⟩ => ?_⟩, ?_⟩)
    · simp [clauseVars] at hz
    · simp [sc]
  obtain ⟨E, hE, hlen⟩ := hr.dRefutes hmem
  refine ⟨E, hE, hlen ▸ hk.trans (Nat.mul_le_mul_left s (evCost_mono ?_))⟩
  have : (embed H.le F).card ≤ F.card := card_image_le
  omega

/-- **Live hosts are pairwise independent and at most `n`.** In a hosted run, no clause of the
virtual database contains the hosts of two distinct live extension variables, and the number of
live extension variables is at most `n`. -/
theorem hosts_independent {F : CNF n} (hF : ∀ C ∈ F, ¬ Taut C) (hocc : ∀ x, Occurs F x)
    {Γ : CNF N} {L : Finset (Fin N)} {s : ℕ} (h : HRun H (embed H.le F) Γ L s) :
    (∀ z ∈ L, ∀ z' ∈ L, z ≠ z' → ∀ C ∈ Γ,
      ¬ (H.bv (H.host z) ∈ clauseVars C ∧ H.bv (H.host z') ∈ clauseVars C)) ∧ L.card ≤ n := by
  obtain ⟨hG, _, _⟩ := H.hrun_sim hocc (H.good_embed hF) h
  refine ⟨fun z hz z' hz' hne C hC ⟨h1, h2⟩ => (hG.indep z hz C hC h1 _ h2).2 z' hz'
    (Ne.symm hne) rfl, ?_⟩
  rw [← card_image_of_injOn (f := H.host) fun z hz z' hz' h => hG.inj z hz z' hz' h]
  exact (card_le_univ _).trans (by simp)

end Host

end Hosting

end Redundancy
