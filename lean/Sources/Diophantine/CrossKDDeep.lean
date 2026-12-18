import DotsCrossDFrame
import DotsCTHarbour

/-! Transport on the proved dyadic square, not over the rational field.
The same key scales both the local reading and its normalized logarithm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace DotsLift.CrossPrime.Triad.Pulse
open AstraSelmer (Γ)
open DotsCT.Ink (Tape)
open scoped Classical
open DotsCT.LocalTwo
open DotsCurve.Center.Receiver
local notation "K₂" => ℂ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "k₂" => ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "O" => ℤ_[2]

def DeepReads (α β:ℚ) (n:ℕ) (f:G₂) (v':ℕ→Unram.L) (Z:Points (α:K₂) (β:K₂)→+K₂)
    (γ:DotsCT.Ink.I (n+1)→G₂) (ζ:A₂) (c₀:Oˣ) (h:ℕ→ℕ) (U₀:Ultrafilter ℕ)
    (t:G₂→*Multiplicative (DotsCT.Ink.I (n+1))) (p:∀i,G₂→*Multiplicative (DotsCT.Ink.I (h i)))
    (Y:∀i,DotsCT.Ink.I (n+1)×DotsCT.Ink.I (h i)→Geom (α:k₂) (β:k₂)) (P:DotsCT.Ink.I (n+1)→Tape) (u:Oˣ) : Prop :=
  ∃ (d:Disk.Key α) (L:DotsCurve.Points ((β/α:ℚ):K₂)→+K₂),
    Unram.NormalLog (m:=β/α) L ∧
    (∀ R, CM.Tate.incl (Disk.root α)*Z (Disk.overC d β R)=L R) ∧
    CM.AxisPair.Pulse.DeepReads (β/α) n f v' L γ ζ c₀ h U₀ t p
      (fun i j=>(Disk.overA d β).symm (Y i j)) P u

#print axioms DeepReads
end DotsLift.CrossPrime.Triad.Pulse
end
