import DotsCrossGODAway
import DotsCrossDWeaver
/-! Each old geometric generator is zero at the incoming auxiliary inertia.
No previous switched place is claimed unramified. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsLift.CrossPrime.Triad.Braid.OddDeck
open AstraSelmer (Γ Ω Quad Cuts)
open DotsCT.Braid (Motion roll Reflects)
open DotsCurve DotsCurve.Tower DotsCurve.Center DotsWeil
open DotsCurve.Tower.Binary.Port DotsCT.Tame AstraRay
open DotsCT.Pass DotsCT.Movement DotsCT.Radial DotsCT.LocalTwo
open DotsCurve.Horizontal Finset
open AstraResidual AstraTame G5.AstraPrimary G5.AstraFrob G5.AstraOnePlace Filter
open Triad.Geometry DotsCT.Repair DotsCurve.Tower.Binary.Compass DotsCurve.Tower.Binary.Duo
open DotsCurve.Center.Receiver.CM.AxisPair DotsWeil.Descent MulAction
open DotsCurve.TateImage DotsCurve.Derivative G5.AstraTate
open scoped Classical Topology Pointwise DotsCurve.Center.System
variable {χ:Quad ℚ} {α β:ℚ} {e K:ℕ} {S:Finset ℕ} {q:ℕ} [Fact q.Prime]
    {I:Type} [AddCommGroup I] {b:GI→I} {U:Axes (Geom α β)} {τ:GI}
    {P Q:I→Geom α β} {Z:GI→I→Geom α β}


local notation "O" => ℤ_[2]
variable [Fintype I] {V:Type} [CommRing V] [Algebra O V]
    {a:I→V} {X Y:GI→V→+Geom α β} {C:ℕ}

omit [Algebra O V] in
theorem Represents.quiet (sm:RadicalFrame α β) (d:Base α β U χ τ)
    (hb:Motion (cutGroup χ) b) (hz:TwistedDescent χ b e P Q Z)
    (ho:¬q∣2) (hq:¬q∣bad α β) (hf:Fixed χ q P)
    (hx:Represents χ b e C Z X) (g:GI) (hg:g∈cutGroup χ)
    (hi:AtInertia q g) (hs:b g=0)
    (hfix:∀w:Geom α β,(2:ℕ)^e • w=0→G5.CTSk.act (stable α β) g w=w) :
    ∀v:V,X g v=0:=by
  have hzero:=unramified sm d hb hz ho hq hf g hg hi hs
  intro v
  obtain ⟨f,w,hw,h⟩:=hx v
  rw [h g hg hs,hzero,hfix w hw]
  simp

omit [Algebra O V] in
theorem Represents.at_new {N:ℕ}
    (sm:RadicalFrame α β) (d:Base α β U χ τ)
    (hχ:Cuts (-(N:ℚ)) χ) (ho:¬q∣2) (hu:¬q∣N) (hq:¬q∣bad α β)
    (hb:Motion (cutGroup χ) b) (hz:TwistedDescent χ (-b) e P Q Z)
    (hf:Fixed χ q P) (hx:Represents χ (-b) e C Z X)
    (hc:∀g,AtInertia q g→b g=0)
    (ht:∀g,AtInertia q g→∀w:Geom α β,(2:ℕ)^e • w=0→G5.CTSk.act (stable α β) g w=w)
    (F:Ideal ZI) [F.IsPrime] [CharP (ZI ⧸ F) q] :
    ∀g,InQ F g→∀v:V,X g v=0:=by
  intro g hg
  have hi:AtInertia q g:=⟨F,inferInstance,inferInstance,hg⟩
  exact hx.quiet sm d (Weave.negative hb) hz ho hq hf g
    (DotsWeil.FixedOdd.cut_inertia hχ ho hu hi) hi
    (by rw [Pi.neg_apply,hc g hi,neg_zero]) (ht g hi)

#print axioms Represents.quiet
#print axioms Represents.at_new
end DotsLift.CrossPrime.Triad.Braid.OddDeck
end