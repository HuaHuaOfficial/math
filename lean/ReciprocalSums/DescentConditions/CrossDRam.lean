import ReciprocalSums.DescentConditions.CrossDRamGap
import ReciprocalSums.DescentConditions.CrossDRamStep

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
variable {j n:ℕ}

theorem node_ram_thin {d:ℚ} {ζ:A₂} (s:Depth (d:C₂) j)
    (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) {P:Geom (d:ℚ_[2])}
    (hf:∀g∈inertia,g ζ=ζ → act (d:ℚ_[2]) g P=P)
    (ha:∀g∈inertia,g ζ= -ζ → act (d:ℚ_[2]) g P= -P) :
    thin d ((2:ℕ)^(n+2) • P) := by
  unfold thin
  rw [map_nsmul]
  cases P with
  | zero =>
    rw [show (Affine.Point.zero:Geom (d:ℚ_[2]))=0 by rfl,map_zero,smul_zero]
    exact Tube.zero_in (by norm_num)
  | some x y p =>
    have e:evaluate2 (ι ℚ_[2] (d:ℚ_[2]))=(d:C₂):=by simp [ReciprocalSums.Selmer.ι]
    have p':=(nonsingular_map evaluate2 e x y).mpr p
    have h₁ (g) (hg:g∈inertia) (hz:g ζ=ζ) : g x=x ∧ g y=y := by
      simpa only [act_some,Affine.Point.some.injEq] using hf g hg hz
    have h₂ (g) (hg:g∈inertia) (hz:g ζ= -ζ) : g x=x ∧ g y= -y := by
      simpa only [act_some,Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] using ha g hg hz
    exact node_ram_ball s p' (node_ram_gap hζ s p' h₁ h₂)

end ReciprocalSums.CrossDyad.Node
