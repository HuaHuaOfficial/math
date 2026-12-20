import ReciprocalSums.LevelStructures.CrossKPay
import ReciprocalSums.CMForms.CMPulseMaster

/-! Bare sums with values in the actual split cubic. Their Fourier transforms
use the original coefficient, sheet and character conventions. -/
noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.CrossPrime.Triad.Pulse
open ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.Frobenius (AA)
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {f:Form p N} {e:A→+*ℤ_[2]} {α β:ℚ}

def bare0 (o:Oriented A f) (π':A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h)))
    (a:ClassGroup A→ZMod (2^h)) (G:Geom α β→+K₂) (η:Test h) : K₂:=
  transform (AxisPair.Angle.address L a) (G ∘ Angle.pay ιc J α β 1 o π' R P) η

def bare (o:Oriented A f) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h)))
    (a:ClassGroup A→ZMod (2^h)) (z:ClassGroup A→ℤ_[2]) (G:Geom α β→+K₂)
    (D:Fibre e o n) (θ:Test n) (η:Test h) : K₂:=
  transform (AxisPair.Angle.coord₂ L a z) (G ∘ Angle.raised ιc J α β 1 o π R P D) (duplex θ η)

end ReciprocalSums.CrossPrime.Triad.Pulse
end
