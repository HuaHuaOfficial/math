import ReciprocalSums.GaloisActions.CrossGInvoice
import ReciprocalSums.GaloisActions.CrossGOddCost
import ReciprocalSums.LocalOperators.Ports
import ReciprocalSums.SimultaneousPrimes.CrossRadicals

/-! The entire shifted row is discharged on the same branch at each
fixed odd place. The payment is independent of precision and of the
finite dyadic translation group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open G5.CTSk (act actHom)
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace)
open ReciprocalSums.WeilPairing.FixedOdd (Branch)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups
open scoped Classical Pointwise
namespace Odd
variable {p:ℕ} [hp:Fact p.Prime] {α β:ℚ_[p]}

theorem inertia_rows (ho:p≠2) (hα:α≠0) (hm:β≠0) (hl:α≠β) :
    ∃k:ℕ,∀ (b:GI) (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
      (i:AA→+*PadicAlgCl p), Branch p b Q i →
    ∀ {I:Type} [AddCommGroup I] [Finite I] {h:ℕ} (s:(Γ ℚ_[p])→I), Nat.card I=2^h →
      (∀g f,s (g*f)=s g+s f) →
      (∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→s g=0) →
    ∀ (e:ℕ) (D:I→Geom α β),
      (∀g:(Γ ℚ_[p]),∀j:I,act (stable α β) g ((2:ℕ)^e • D (j+s g))=(2:ℕ)^e • D j) →
    ∃x:I→Geom α β,(∀j,(2:ℕ)^e • x j=0) ∧
      ∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→∀j:I,
        act (stable α β) g (x (j+s g))-x j=(2:ℕ)^k • (act (stable α β) g (D (j+s g))-D j):=by
  obtain ⟨k,hk⟩:=inertia_cost ho hα hm hl
  refine ⟨k,?_⟩
  intro b Q hQ hP i hi I aI fi h s he hs hI e D hD
  let w:(Γ ℚ_[p])→*Multiplicative I:=
    { toFun := fun g=>Multiplicative.ofAdd (s g)
      map_one' := by
        change s 1=0
        have hx:=hs 1 1
        rw [one_mul] at hx
        exact add_left_cancel (hx.symm.trans (add_zero _).symm)
      map_mul' := fun g f=>congrArg Multiplicative.ofAdd (hs g f) }
  have hw:Nat.card (Multiplicative I)=2^h:=
    (Nat.card_congr (@Multiplicative.ofAdd I).symm).trans he
  have hι:∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→w g=1:=fun g hg=>
    congrArg Multiplicative.ofAdd (hI g hg)
  have hc (j:I) : ∃T:Geom α β,(2:ℕ)^e • T=0 ∧ ∀g:(Γ ℚ_[p]),InQ Q (atVertex p b g)→
      act (stable α β) g T-T=(2:ℕ)^k • (act (stable α β) g (D j)-D j):=by
    apply hk b Q i hi w hw hι e
    intro g hg
    change s g=0 at hg
    simpa only [hg,add_zero] using hD g j
  choose x hx hx' using hc
  refine ⟨x,hx,?_⟩
  intro g hg j
  rw [hI g hg,add_zero]
  exact hx' j g hg

end Odd
namespace Braid
variable {χ:Quad ℚ} {α β:ℚ} {e q:ℕ} [Fact q.Prime] {d:GI}
    {I:Type} [AddCommGroup I]

def vessel (q:ℕ) [Fact q.Prime] (d:GI) (D:I→Geom α β) (j:I):Geom (α:ℚ_[q]) (β:ℚ_[q]):=
  Triad.place α β (vertex q) d (D j)

lemma vessel_actual {D:I→Geom α β} {b:GI→I}
    (hs:∀g,atVertex q d g∈cutGroup χ)
    (hy:Thread (cutGroup χ) b e (shiftedPair α β b D)):
    ∀g:Γ ℚ_[q],∀j:I,act (stable (α:ℚ_[q]) (β:ℚ_[q])) g ((2:ℕ)^e •
      vessel q d D (j+(b ∘ atVertex q d) g))=(2:ℕ)^e • vessel q d D j:=by
  intro g j
  have ht:=(hy.at_place (vertex q) d).apt g (hs g) j
  change (2:ℕ)^e • Triad.place α β (vertex q) d
    (act (stable α β) (twistedRes (vertex q) d g) (D (j+b (atVertex q d g)))-D j)=0 at ht
  rw [map_sub] at ht
  erw [Triad.place_act (α:=α) (β:=β) (vertex q) d g,smul_sub,sub_eq_zero] at ht
  change actHom (stable (α:ℚ_[q]) (β:ℚ_[q])) g _=_
  rw [map_nsmul]
  exact ht

theorem vessel_price (sm:RadicalFrame α β) (hq:2<q):
    ∃u:ℕ,∀(d:GI) (J:Ideal ZI) [J.IsPrime] [CharP (ZI ⧸ J) q]
      (j:AA→+*PadicAlgCl q),Branch q d J j→
    ∀{I:Type} [AddCommGroup I] [Finite I] {h:ℕ} {b:GI→I},
      Nat.card I=2^h→Motion (cutGroup χ) b→
      (∀g,atVertex q d g∈cutGroup χ)→
      (∀g,InQ J (atVertex q d g)→b (atVertex q d g)=0)→
    ∀{e:ℕ} {D:I→Geom α β}, Thread (cutGroup χ) b e (shiftedPair α β b D)→
      paid (subPlace (cutGroup χ) q d) (b ∘ atVertex q d) e
        (restrictAt (vertex q) d ((2:ℕ)^u • shiftedPair α β b D))
        {g | InQ J (atVertex q d g)}:=by
  obtain ⟨u,hu⟩:=Odd.inertia_rows (p:=q) (by omega)
    (Rat.cast_ne_zero.mpr (sm.pos.trans sm.lt).ne' : (α:ℚ_[q])≠0)
    (Rat.cast_ne_zero.mpr sm.pos.ne' : (β:ℚ_[q])≠0)
    ((placeMap (vertex q)).injective.ne sm.lt.ne')
  refine ⟨u,?_⟩
  intro d J hJ hchar j H I aI fi h b hi hb hs hz e D hy
  have ht:=hb.rotor_at hs
  obtain ⟨x,hx,hx'⟩:=hu d J j H (b ∘ atVertex q d) hi ht.add hz e
    (vessel q d D) (vessel_actual hs hy)
  refine ⟨x,hx,?_⟩
  intro g _ hg
  funext l
  rw [restrict_times]
  change (2:ℕ)^u • Triad.place α β (vertex q) d
    (act (stable α β) (twistedRes (vertex q) d g) (D (l+b (atVertex q d g)))-D l)=_
  rw [map_sub]
  erw [Triad.place_act (α:=α) (β:=β) (vertex q) d g]
  exact (hx' g hg l).symm


end Braid
end ReciprocalSums.CrossPrime.Triad
end
