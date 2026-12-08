import Redundancy.Deletion.FreedVariableLowerBound

/-!
# A pinned core next to released clusters

Rigidity after deleting a core of clauses fixed by a pin and then far-apart released clusters
(`rigidAt_pin_then_release`). Used for Theorem 4(a).
-/

namespace Redundancy

namespace Cnf

namespace Critical

open Counting NearAutomorphism XorExpansion XorRigidity Finset

variable {n : ℕ}

/-- Far-apartness survives removal of clauses: every residual neighbourhood is a subset of the
original neighbourhood.  This is the transport step needed before applying the released-cluster
flip lemma after a pinned close core has been removed. -/
theorem ClustersFar.mono_erase {F F' : Finset (Pattern n)} (hF' : F' ⊆ F)
    {X : Finset (Fin n)} {Es : Finset (Pattern n)} (hfar : ClustersFar F X Es) :
    ClustersFar F' X Es where
  xx := by
    intro x hx x' hx' hne u hu u' hu' z hz hz'
    exact hfar.xx x hx x' hx' hne u (nbhd_mono hF' x hu) u' (nbhd_mono hF' x' hu') z
      (nbhd_mono hF' u hz) (nbhd_mono hF' u' hz')
  ee := by
    intro E hE E' hE' hne u hu u' hu' z hz hz'
    exact hfar.ee E hE E' hE' hne u hu u' hu' z (nbhd_mono hF' u hz)
      (nbhd_mono hF' u' hz')
  xe := by
    intro x hx E hE u hu u' hu' z hz hz'
    exact hfar.xe x hx E hE u (nbhd_mono hF' x hu) u' hu' z
      (nbhd_mono hF' u hz) (nbhd_mono hF' u' hz')

/-- **Pinned-core plus far-cluster rigidity.**

The close core `Er₀` is handled by the explicit double-hit pin `τ`; the remaining deleted
clauses `Er₁` need only be covered by far-apart released-variable/single-clause clusters in the
original formula (hence also after deleting `Er₀`).  Consequently the cycle counterexample
cannot apply to `Er₁`, while no separation is required inside `Er₀`.

The conclusion is exactly the local component required by a future hybrid late-erasure/release
lower bound.  Its remaining global work is to provide `τ` uniformly for the chosen close core and to
re-establish the family/spread budget after the pin; neither is hidden here. -/
theorem rigidAt_pin_then_release
    {F : Finset (Pattern n)} {d J nu k T t : ℕ}
    (h3 : ∀ Q ∈ F, Q.support.card = 3)
    (hpair : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → (Q.support ∩ Q'.support).card ≤ 1)
    (hd : 5 ≤ d)
    (hexp : ∀ C ⊆ F, C.card ≤ J →
      (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card)
    (hnu : ∀ x, (Cnf.nbhd F x).card ≤ nu)
    (H : ConsistencyFamily F k) (hcr : MCritRespecting F H 2)
    {Er₀ : Finset (Pattern n)} {tau : Pattern n} (htau : H.mem tau)
    (htauT : tau.width ≤ T) (hdbl : ∀ Q ∈ Er₀, DblHit tau Q)
    (hTk : T + nu ≤ k)
    {X : Finset (Fin n)} {Es Er₁ : Finset (Pattern n)}
    (hfar : ClustersFar F X Es)
    (hEr₁ : ∀ Q ∈ Er₁, Q ∈ F \ Er₀ ∧ ((∃ x ∈ X, x ∈ Q.support) ∨ Q ∈ Es))
    {A : Pattern n} (hA :
      (pinCap H Er₀ tau htau (T + nu) (htauT.trans (Nat.le_add_right _ _))).mem A)
    {sigma : LitSubst n} (hX : ∀ x ∈ X, x ∉ nrMovedSet sigma)
    (hsigma : (nrMovedSet sigma).card ≤ t) (hJ : 2 * t ≤ J)
    (hroom : A.width + t * (nu + 1) ≤ k - (T + nu)) :
    RigidAt ((F \ Er₀) \ Er₁)
      (weaken (pinCap H Er₀ tau htau (T + nu) (htauT.trans (Nat.le_add_right _ _)))
        (sdiff_subset (t := Er₁))) A sigma := by
  let Hp : ConsistencyFamily (F \ Er₀) (k - (T + nu)) :=
    pinCap H Er₀ tau htau (T + nu) (htauT.trans (Nat.le_add_right _ _))
  have h3p : ∀ Q ∈ F \ Er₀, Q.support.card = 3 := fun Q hQ => h3 Q (mem_sdiff.mp hQ).1
  have hpairp : ∀ Q ∈ F \ Er₀, ∀ Q' ∈ F \ Er₀, Q ≠ Q' →
      (Q.support ∩ Q'.support).card ≤ 1 := fun Q hQ Q' hQ' hne =>
    hpair Q (mem_sdiff.mp hQ).1 Q' (mem_sdiff.mp hQ').1 hne
  have hexpp : ∀ C ⊆ F \ Er₀, C.card ≤ J →
      (2 * d - 1) * C.card ≤ d * (C.biUnion Pattern.support).card :=
    fun C hsub hcard => hexp C (fun Q hQ => sdiff_subset (hsub hQ)) hcard
  have hnup : ∀ x, (Cnf.nbhd (F \ Er₀) x).card ≤ nu := fun x =>
    (card_le_card (nbhd_mono sdiff_subset x)).trans (hnu x)
  have hcrp : MCritRespecting (F \ Er₀) Hp 2 := by
    dsimp [Hp]
    exact mCritRespecting_pinCap H hcr hnu Er₀ htau htauT hdbl hTk
  have hfarp : ClustersFar (F \ Er₀) X Es :=
    ClustersFar.mono_erase sdiff_subset hfar
  exact rigidAt_release h3p hpairp hd hexpp hnup Hp hcrp hfarp hEr₁ hA hX hsigma hJ hroom

end Critical

end Cnf

end Redundancy
