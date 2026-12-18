import DotsCrossGBraid
import DotsLoomSteady


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace DotsLift.CrossPrime.Triad.Braid
open DotsCT.Braid (Motion Reflects cross_gauge damping damping_ne pay_slot)
open AstraSelmer DotsCurve DotsCurve.Tower DotsCurve.Center DotsWeil
open DotsCurve.Tower.Binary DotsCurve.Tower.Binary.Port
open DotsCurve.Tower.Binary.Duo (Dial Wave Hand Exact)
open DotsCT.Bank
open DotsCT.Pass DotsCT.Movement DotsCT.Radial DotsCT.LocalTwo DotsCurve.Horizontal
open AstraResidual AstraTame G5.AstraPrimary G5.AstraFrob Filter AstraRay G5.AstraOnePlace
open scoped Classical Topology DotsCT.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m₀ m₁:ℚ} {I J V:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing V] [Algebra O V] {e n:ℕ} {b:Γ ℚ→I} {s:G₂→I}


def PricedAt (n e:ℕ) (z:V) (loc:G₂→cutGroup χ) (L:cutGroup χ→V)
    (row:cutGroup χ→V→+Geom m₀ m₁) : Prop :=
  ∀d:ℕ, d ≤ e → ∀ c:V, ∀w:V→+Geom m₀ m₁, (∀t,(2:ℕ)^d • w t=0) →
    (∀σ:G₂,∀t:V,(2:ℕ)^(e-d) • row (loc σ) (c*t) =
      G5.CTSk.act (stable m₀ m₁) (loc σ).val (w (L (loc σ)*t)) - w t) →
    (2:V)^d ∣ damping n • (c*z)

end DotsLift.CrossPrime.Triad.Braid
end

#print axioms DotsLift.CrossPrime.Triad.Braid.PricedAt
