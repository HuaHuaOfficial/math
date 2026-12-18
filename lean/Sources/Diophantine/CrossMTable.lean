import DotsCrossMEntry
import DotsCrossKPay
import ReceiverSplitLimit
import DotsCTBoarding

/-! A single exact table over the specified split cubic; every hit carries its full Kummer tower. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open G5.AstraTate G5.AstraShear DotsCurve.TateImage DotsCurve.Center Filter Finset
open scoped Classical Topology

open DotsCurve.Center.Receiver.CM
open DotsCurve.Center.Receiver.CM.Return.Landing (Model)
open G5.AstraFrob (AA)
open G5.AstraOnePlace (Digit)
open DotsCT.Ink (I)
open scoped nonZeroDivisors DotsCurve.Center.System
local notation "O" => ℤ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N r n h:ℕ} [Fact r.Prime] {f:Form p N} {e:A→+*O}
    {α β:ℚ} {χ:Quad ℚ}
namespace Hilbert
open DotsCurve.Center.Receiver.CM.AxisPair.Hilbert (slice)
def descending (o:Oriented A f) (π:A→+*ZMod N) (P:Split A r)
    (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (H:AddSubgroup A) : Geom α β :=
  ∑ t:{x:ZMod r // x≠0}, read ιc M α β (point π o (slice P H (some t.val)))

end Hilbert

namespace Angle
open DotsCurve.Center.Receiver.CM.AxisPair.Angle (lg Based Step fibres address Locked both coord₂)
abbrev groupRow (o:Oriented A f) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (M:Model) (R:Reps A N r) (P:Split A r)
    (l:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→I h) (z:ClassGroup A→O)
    (α β:ℚ) (D:Fibre e o n) : I n×I h→Geom α β :=
  DotsCurve.Center.Receiver.CM.AxisPair.Integral.pile (coord₂ l a z) (raised ιc M α β 1 o π R P D)

structure Table (o:Oriented A f) (π π₀:A→+*ZMod N) (ιc:AA→+*ℂ)
    (e:A→+*ℤ_[2]) (R:Reps A N r) (P:Split A r)
    (ha:α≠0) (hm:β≠0) (hl:α≠β) (M:Model) (w:ℤ) (z:ClassGroup A→ℤ_[2])
    (b:cutGroup χ→*G5.AstraOnePlace.Dyadic)
    (L:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→ZMod (2^h)) (ρ:cutGroup χ→*Digit h) : Prop where
  localConst : IsLocallyConstant ρ
  ontoLog : Function.Surjective (lg L)
  based : Based P R L a
  exactMark : ∀g,Step (fibres o π R P ιc) (address L a) g (ρ g).toAdd
  centerMark : ∀g,Step (fibres o π₀ R P ιc) (address L a) g (ρ g).toAdd
  coord : ∀(n:ℕ) (D:Fibre e o n) g,Locked o π R P ιc D L a z g (b g).toAdd (ρ g).toAdd
  center : Integral.Entry ha hm hl ρ (address L a) (pay ιc M α β w o π₀ R P)
    (w • newTrace π₀ o R P (read ιc M α β))
  high : ∀(n:ℕ) (D:Fibre e o n),
    Integral.Entry ha hm hl (both n b ρ) (coord₂ L a z)
      (raised ιc M α β w o π R P D)
      (w • ∑i:_root_.DotsCurve.Center.Receiver.CM.Disk A n, Hilbert.descending o π P ιc M α β (D.orbit (R.rep i.1).val i.2))

end Angle

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Hilbert.descending
#print axioms DotsLift.CrossPrime.Triad.Angle.groupRow
#print axioms DotsLift.CrossPrime.Triad.Angle.Table.center
#print axioms DotsLift.CrossPrime.Triad.Angle.Table.high
