import DotsCrossKOrbit
import DotsCTSplitLocal
import ReceiverQuadraticHole

/-! Two actual dyadic branches of the selected three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open DotsCurve.Center Filter Finset
open scoped Classical Topology
open DotsCurve.Tower.Binary (dyad)
local notation "F" => ℚ_[2]
def branchAt (α β : ℚ) (a : Γ ℚ) : Geom α β →+ Geom (α:F) (β:F) :=
  ((diagram α β).r dyad).comp ((diagram α β).ρ a)

theorem branch_place (α β : ℚ) (a : Γ ℚ) :
    branchAt α β a = place α β dyad a⁻¹ := by
  unfold place
  rw [inv_inv]
  rfl

theorem branch_injective (α β : ℚ) (a : Γ ℚ) :
    Function.Injective (branchAt α β a) := by
  rw [branch_place]
  exact place_injective _ _ _ _

theorem place_branch (α β : ℚ) (a : Γ ℚ) :
    place α β dyad a = branchAt α β a⁻¹ := rfl

theorem branch_action (α β : ℚ) (a : Γ ℚ) (g:Γ F) (P:Geom α β) :
    branchAt α β a (G5.CTSk.act (stable α β)
      (a⁻¹ * AstraSelmer.resGal (Rat.castHom F) g * a) P)
      = G5.CTSk.act (stable (α:F) (β:F)) g (branchAt α β a P) := by
  rw [branch_place]
  have h := place_act (α:=α) (β:=β) dyad a⁻¹ g P
  change place α β dyad a⁻¹ (G5.CTSk.act (stable α β)
      (a⁻¹ * AstraSelmer.resGal (Rat.castHom F) g * (a⁻¹)⁻¹) P)
      = G5.CTSk.act (stable (α:F) (β:F)) g (place α β dyad a⁻¹ P) at h
  rw [inv_inv] at h
  exact h

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.branch_place
#print axioms DotsLift.CrossPrime.Triad.branch_injective
#print axioms DotsLift.CrossPrime.Triad.place_branch
#print axioms DotsLift.CrossPrime.Triad.branch_action
