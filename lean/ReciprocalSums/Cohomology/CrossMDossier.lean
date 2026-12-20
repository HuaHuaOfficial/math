import ReciprocalSums.Cohomology.CrossMMirror
import ReciprocalSums.PrincipalSeries.Fall


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects cross_gauge damping damping_ne pay_slot)
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand)
open ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m₀ m₁:ℚ} {I J V:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing V] [Algebra O V]

def Dossier (χ:Quad ℚ) (M:Dial J V) (a:I→V) (b:Γ ℚ→I) (e:ℕ)
    (b₀ b₂:Γ ℚ) (B:I→Geom (m₀:k₂) (m₁:k₂)) (g:cutGroup χ→V→+Geom m₀ m₁) : Prop :=
  ∃P D:I→Geom m₀ m₁,(∀j,(2:ℕ)^e • D j=P j) ∧
    (∀x∈cutGroup χ,∀j,G5.CTSk.act (stable m₀ m₁) x (P j)=P (j+b x)) ∧ B=branchAt m₀ m₁ b₀ ∘ P ∧
    ∀x:cutGroup χ,∀t:V,g x t=∑j,(PadicInt.toZModPow e (M.coeff (t*a j))).val •
      shiftedPair m₀ m₁ (-b) (orient m₀ m₁ b₂ b₀ D) x.val j

end ReciprocalSums.CrossPrime.Triad.Braid
end
