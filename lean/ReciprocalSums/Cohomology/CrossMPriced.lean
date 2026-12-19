import ReciprocalSums.GaloisActions.CrossGBraid
import ReciprocalSums.PrincipalSeries.Steady


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects cross_gauge damping damping_ne pay_slot)
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand Exact)
open ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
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

end ReciprocalSums.CrossPrime.Triad.Braid
end
