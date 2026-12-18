import DotsCrossMMirror
import DotsLoomFall


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace DotsLift.CrossPrime.Triad.Braid
open DotsCT.Braid (Motion Reflects cross_gauge damping damping_ne pay_slot)
open AstraSelmer DotsCurve DotsCurve.Tower DotsCurve.Center DotsWeil
open DotsCurve.Tower.Binary DotsCurve.Tower.Binary.Port
open DotsCurve.Tower.Binary.Duo (Dial Wave Hand)
open DotsCT.Bank
open DotsCT.Pass DotsCT.Movement DotsCT.Radial DotsCT.LocalTwo DotsCurve.Horizontal
open AstraResidual AstraTame G5.AstraPrimary G5.AstraFrob Filter AstraRay G5.AstraOnePlace
open scoped Classical Topology DotsCT.Bank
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

end DotsLift.CrossPrime.Triad.Braid
end

#print axioms DotsLift.CrossPrime.Triad.Braid.Dossier
