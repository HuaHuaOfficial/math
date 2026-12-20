import ReciprocalSums.DescentConditions.CrossDShear
import ReciprocalSums.ModularForms.CrossHEuler
import ReciprocalSums.WeilPairing.QuarterAt
import ReciprocalSums.SimultaneousPrimes.CrossRadicals

/-! A common readout on a finite family, with a price independent of
the family, precision and branch. The local hypotheses are isolated
so that this lifting lemma uses no specific model at the odd prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.CrossPrime.Triad.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Selmer (Γ Ω ι)
open ReciprocalSums.EllipticCurves.Tower OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.OnePlace Filter MulAction
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch skewImage skewImage_mem multiplicative_factor additive_factor pre_apply good_factor)
open scoped Classical Topology Pointwise
open ReciprocalSums.DescentCohomology.OddBound (Law)
open ReciprocalSums.WeilPairing.FixedOdd (Wave Hand Seen together bundle bundle_singular bundle_law bundle_loc
    together_loc bundle_diff see_joint)
variable {p e:ℕ} [hp:Fact p.Prime] {α β:ℚ}

def Readable (α β:ℚ) (p:ℕ) [Fact p.Prime] : Prop :=
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f t:Γ ℚ_[p]} {y:PadicAlgCl p}
      {e:ℕ} {B:Type} [CommRing B]
      {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)},
      Branch p b Q i → Chosen p b Q f → InQ Q (atVertex p b t) →
      y^2=(p:PadicAlgCl p) → t y= -y →
      ∀ w:B, (∀v x,R f v x=vectors _ _ e f (v (w*x))) →
        (∀v x,R t v x=vectors _ _ e t (v x)) →
        Nonempty (Reader R f t c (Pulse.localEuler α β p w))

variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
local notation "O" => ℤ_[2]

variable {B:Type} [CommRing B]
variable {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)}

variable {J:Type} [Finite J] {z:J→Γ ℚ_[p]→(B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)}

theorem tag_bundle [Finite (B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)] {c:ℕ} {d:B}
    (L:Reader R f t c d) (h:Seen b Q (together J R) (bundle z) f t)
    (hz:∀j,Law R (z j)) :
    ∃u:J→B→+ZMod (2^e),(∀j x,u j (d*x)=0) ∧
      ∀j k,u j=u k → ∃v:B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e,
        ∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→R g v-v=(2:ℕ)^c • (z j g-z k g):=by
  refine ⟨fun j=>L.read.comp (z j t),fun j=>L.vanish _ (bundle_singular h j),?_⟩
  intro j k hjk
  refine bundle_diff h hz j k c (L.price _ ?_ ?_)
  · rw [map_sub,nsmul_sub,sub_sub_sub_comm]
    exact (skewImage R t).sub_mem (bundle_singular h j) (bundle_singular h k)
  intro x
  rw [AddMonoidHom.sub_apply,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun hjk x

theorem uniform_read (hread:Readable α β p) (h₂:2<p) :
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f:Γ ℚ_[p]}
      {e a:ℕ} {B:Type} [CommRing B] [Finite (B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)]
      {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)}
      {J:Type} [Finite J] {z:J→Γ ℚ_[p]→(B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)},
      Branch p b Q i → Chosen p b Q f → (∀j,Law R (z j)) → (∀j,Loc (z j)) →
      (∀v,Loc (fun g=>R g v)) → (∀g v,R (g^(2^a:ℕ)) v=v) →
      ∀w:B,(∀v x,R f v x=vectors _ _ e f (v (w*x))) →
        (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→∀v x,R g v x=vectors _ _ e g (v x)) →
        ∃u:J→B→+ZMod (2^e),(∀j x,u j (Pulse.localEuler α β p w*x)=0) ∧
          ∀j k,u j=u k → ∃v:B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
            R g v-v=(2:ℕ)^c • (z j g-z k g):=by
  obtain ⟨c,hc⟩:=hread
  refine ⟨c,?_⟩
  intro b Q hQ hchar i f e a B rB fin R J fJ z H hf hz hlz hR ha w hF hi
  have he (v:J→B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e) : (2:ℕ)^e • v=0:=by
    funext j
    change (2:ℕ)^e • v j=0
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply]
    exact Subtype.ext (v j x).property
  have hA (g:Γ ℚ_[p]) (v:J→B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e) :
      together J R (g^(2^a:ℕ)) v=v:=funext (fun j=>ha g (v j))
  obtain ⟨t,y,h,hy,hy'⟩:=see_joint h₂.ne' b Q H.stable f hf (bundle_law hz)
    (bundle_loc hlz) (together_loc hR) he hA
  obtain ⟨L⟩:=hc H hf h.ramified hy hy' w hF (hi t h.ramified)
  exact tag_bundle L h hz


theorem clock_read_at (s:RadicalFrame α β) (hread:Readable α β p) (h₂:2<p) :
    ∃c:ℕ,∀ {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hchar:CharP (ZI ⧸ Q) p]
      {i:AA→+*PadicAlgCl p} {f:Γ ℚ_[p]}, Branch p b Q i → Chosen p b Q f →
        ∀ {V:Type} [CommRing V] [Algebra ℤ_[2] V] {J:Type} [Fintype J],
        Module.Basis J ℤ_[2] V →
        ∀ {I:Type} [AddCommGroup I] {e:ℕ} {a:I→V} {r:Γ ℚ_[p]→I}
          (ha:Wave e a) (hr:Hand r),
          (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→ r g=0) →
          ∀ {J':Type} [Finite J'] (z:J'→Γ ℚ_[p]→Tangent V (α:ℚ_[p]) (β:ℚ_[p]) e),
            (∀j,Law (rotary (α:ℚ_[p]) (β:ℚ_[p]) ha hr) (z j)) → (∀j,Loc (z j)) →
            ∃u:J'→V→+ZMod (2^e),(∀j x,u j (Pulse.localEuler α β p (a (r f))*x)=0) ∧
              ∀j k,u j=u k → ∃v:Tangent V (α:ℚ_[p]) (β:ℚ_[p]) e,∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→
                rotary (α:ℚ_[p]) (β:ℚ_[p]) ha hr g v-v=(2:ℕ)^c • (z j g-z k g):=by
  obtain ⟨c,hc⟩:=uniform_read hread h₂
  refine ⟨c,?_⟩
  intro b Q hQ hchar i f H hf V rV aV J fin bas I aI e a r ha hr hI J' fJ z hz hloc
  have hα:(α:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr (s.pos.trans s.lt).ne'
  have hm:(β:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr s.pos.ne'
  have hl:(α:ℚ_[p])≠(β:ℚ_[p]):=(Rat.castHom ℚ_[p]).injective.ne s.lt.ne'
  letI:=finite_tangent bas hα hm hl e
  obtain ⟨d,hd⟩:=rotary_power hα hm hl ha hr
  refine hc (a:=d) H (f:=f) hf hz hloc (rotary_near hα hm hl ha hr) hd
    (a (r f)) (fun v x=>rotary_at ha hr f v x) ?_
  intro g hg v x
  rw [rotary_at,hI g hg,ha.origin,one_mul]


end ReciprocalSums.CrossPrime.Triad.FixedOdd
end
