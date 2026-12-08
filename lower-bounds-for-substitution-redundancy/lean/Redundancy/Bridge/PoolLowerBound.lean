import Redundancy.InPlace.PoolLowerBoundFixed

/-!
# The pool of in-place extended resolution

A formula that needs many resolution steps needs logarithmically many names in the pool of in-place
extended resolution (supporting statement `PoolLowerBound`, not in the paper), with the inequality
worked out from the library's statement for runs on faces.
-/

namespace Redundancy

namespace PoolBound

open Finset HelperDepth DeletionLemmas DeletionLowerBound DRATWidth Cnf DRATvsER InPlaceER

variable {N : ℕ}

/-- **The exponent inequality.** Resolution lower bound `2^s`, an in-place refutation with
`|base| + k ≤ 2^a` that defines only names of `X`: then `s ≤ a · 2^{|X|} + a + |X| + 1`. -/
theorem ERLive.names_exponent_lowerBound {X : Finset (Fin N)} {base G : Finset (Pattern N)}
    {k s a : ℕ} (hS : ResLowerBound base (2 ^ s)) (h : ERLive X base G k)
    (he : Pattern.empty N ∈ G) (ha : base.card + k ≤ 2 ^ a) (ha1 : 1 ≤ a) :
    s ≤ a * 2 ^ X.card + a + X.card + 1 := by
  have h0 := ERLive.lowerBound_of_resLowerBound hS h he
  obtain ⟨q, hq⟩ : ∃ q, q = X.card := ⟨_, rfl⟩
  rw [← hq] at h0 ⊢
  have hc : base.card ≤ 2 ^ a := le_trans (Nat.le_add_right _ _) ha
  have hk : k ≤ 2 ^ a := le_trans (Nat.le_add_left _ _) ha
  have h1 : (base.card + k) ^ 2 ^ q ≤ 2 ^ (a * 2 ^ q) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ha _
  have h2 : base.card ^ 2 ^ q ≤ 2 ^ (a * 2 ^ q) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hc _
  have h3 : 2 ^ a + 2 ^ (q + 1) ≤ 2 ^ (a + q + 1) := by
    have e : 2 ^ (a + q + 1) = 2 ^ a * 2 ^ (q + 1) := by rw [add_assoc, pow_add]
    have x2 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    have y2 : 2 ^ 1 ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e]
    nlinarith
  have h4 : 2 ^ s ≤ 2 ^ (a * 2 ^ q + a + q + 1) := by
    calc 2 ^ s ≤ (base.card + k) ^ 2 ^ q * k + base.card ^ 2 ^ q * 2 ^ (q + 1) := h0
      _ ≤ 2 ^ (a * 2 ^ q) * 2 ^ a + 2 ^ (a * 2 ^ q) * 2 ^ (q + 1) :=
        Nat.add_le_add (Nat.mul_le_mul h1 hk) (Nat.mul_le_mul_right _ h2)
      _ = 2 ^ (a * 2 ^ q) * (2 ^ a + 2 ^ (q + 1)) := by ring
      _ ≤ 2 ^ (a * 2 ^ q) * 2 ^ (a + q + 1) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (a * 2 ^ q + a + q + 1) := by
        rw [← pow_add]
        congr 1
        ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

/-- **Logarithmically many distinct names.** Resolution lower bound `2^s`, an in-place refutation
with
`|base| + k ≤ 2^a`: the number of distinct names it defines is at least
`⌊log₂ ⌊s / (a + 1)⌋⌋`. -/
theorem ERLive.log_names_lowerBound {X : Finset (Fin N)} {base G : Finset (Pattern N)}
    {k s a : ℕ} (hS : ResLowerBound base (2 ^ s)) (h : ERLive X base G k)
    (he : Pattern.empty N ∈ G) (ha : base.card + k ≤ 2 ^ a) (ha1 : 1 ≤ a) :
    Nat.log 2 (s / (a + 1)) ≤ X.card := by
  have h1 := ERLive.names_exponent_lowerBound hS h he ha ha1
  have hq : X.card < 2 ^ X.card := Nat.lt_two_pow_self
  have h5 : s < (2 ^ X.card + 1) * (a + 1) := by nlinarith
  have h6 : s / (a + 1) ≤ 2 ^ X.card :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos a)).mpr h5)
  calc Nat.log 2 (s / (a + 1)) ≤ Nat.log 2 (2 ^ X.card) := Nat.log_mono_right h6
    _ = X.card := Nat.log_pow (by norm_num) _

end PoolBound

end Redundancy
