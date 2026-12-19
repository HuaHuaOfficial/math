import ReciprocalSums.Descent.SplitPrimes.Class
import ReciprocalSums.ModularForms.CrossHRead

/-! Honest finite and thick coordinates of the same labelled family. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ReciprocalSums.CrossPrime.Triad.Angle
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Form Oriented point Reps Split Fibre)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle (Pair layer deep)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.Frobenius (AA)
open scoped Classical
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
   {p N n q r:ℕ} [Fact r.Prime] {f:Form p N} {e:A→+*ℤ_[2]}

def pay (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (w:ℤ) (o:Oriented A f)
    (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r) (i:Pair A r) : Geom α β :=
  w • read ιc M α β (point π o (layer R P i))

def raised (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (w:ℤ) (o:Oriented A f)
    (π:A→+*ZMod N) (R:Reps A N q) (P:Split A r) (D:Fibre e o n)
    (i:ReciprocalSums.EllipticCurves.Center.Receiver.CM.Disk A n×(ZMod r)ˣ) : Geom α β :=
  w • read ιc M α β (point π o (deep D R P i))

end ReciprocalSums.CrossPrime.Triad.Angle
end
