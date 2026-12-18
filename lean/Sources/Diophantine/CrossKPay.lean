import ReceiverSplitClass
import DotsCrossHRead

/-! Honest finite and thick coordinates of the same labelled family. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DotsLift.CrossPrime.Triad.Angle
open DotsCurve.Center.Receiver.CM (Form Oriented point Reps Split Fibre)
open DotsCurve.Center.Receiver.CM.AxisPair.Angle (Pair layer deep)
open DotsCurve.Center.Receiver.CM.Return.Landing (Model)
open G5.AstraFrob (AA)
open scoped Classical
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
   {p N n q r:ℕ} [Fact r.Prime] {f:Form p N} {e:A→+*ℤ_[2]}

def pay (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (w:ℤ) (o:Oriented A f)
    (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r) (i:Pair A r) : Geom α β :=
  w • read ιc M α β (point π o (layer R P i))

def raised (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (w:ℤ) (o:Oriented A f)
    (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r) (D:Fibre e o n)
    (i:DotsCurve.Center.Receiver.CM.Disk A n×(ZMod r)ˣ) : Geom α β :=
  w • read ιc M α β (point π o (deep D R P i))

#print axioms pay
#print axioms raised
end DotsLift.CrossPrime.Triad.Angle
end
