import RedGale31
import DotsCrossGGood
import DotsCrossKHecke

/-! Euler factors computed on the actual curve, with both labels retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup cutField)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open AstraSelmer (Quad Γ Cuts)
open G5.AstraFrob (AA AbsoluteFrob GI)
open G5.AstraTate (Axes)
open DotsCurve.Derivative
open scoped Classical nonZeroDivisors DotsCurve.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet G5.AstraOnePlace
open AstraQuadraticOrder NumberField
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open DotsCT.Ink DotsCurve.Horizontal
open AstraRay (Signed)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (Dialed)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open G5.AstraFrob (ZI)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

open CM.AxisPair.Pulse (oldTooth associated_table)
open CM.AxisPair.Hinge (straight)
open scoped Pointwise
open AstraRay (height)
variable {χ:Quad ℚ} {S:Finset ℕ} {α β:ℚ} {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {r₀:ℕ→ℕ} {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {euler:ℕ→ℤ} {U₀:Ultrafilter ℕ}

def goodEuler (α β:ℚ) (p:ℕ) [Fact p.Prime] {B:Type} [CommRing B] (w:B):B:=
  (p:B)-(Series.pointTrace (E α β) p:B)*w+w^2

def badEuler (α β:ℚ) (p:ℕ) [Fact p.Prime] {B:Type} [CommRing B] (w:B):B:=
  if Series.pointTrace (E α β) p=0 then 1 else (p:B)-(Series.pointTrace (E α β) p:B)*w

def localEuler (α β:ℚ) (p:ℕ) [Fact p.Prime] {B:Type} [CommRing B] (w:B):B:=
  if p∣Geometry.bad α β then badEuler α β p w else goodEuler α β p w

def tameLedger (α β:ℚ) (S:Finset ℕ) [∀l:S,Fact l.val.Prime]
    (θ:cutGroup χ→*G5.AstraOnePlace.Dyadic)
    {H:ℕ→ℕ} (η:∀i,cutGroup χ→*Digit (H i)) (U₀:Ultrafilter ℕ)
    (h₂:(2:O)∈maximalIdeal O) (n:ℕ) (f:ℕ→cutGroup χ) : Fiber O n :=
  ∏l:S,DotsCT.Ink.live h₂ n (localEuler α β l.val (toothLimit (oldTooth θ η U₀ n (f l.val))))

def Charged (α β:ℚ) (S:Finset ℕ) (θ:cutGroup χ→*G5.AstraOnePlace.Dyadic)
    {H:ℕ→ℕ} (η:∀i,cutGroup χ→*Digit (H i)) (U₀:Ultrafilter ℕ)
    (f g:ℕ→cutGroup χ) (n:ℕ) (P W:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape) : Prop :=
  ∀[∀l:S,Fact l.val.Prime],∀h₂:(2:O)∈maximalIdeal O,
    Associated (tameLedger α β S θ η U₀ h₂ n f * DotsCT.Ink.live h₂ n (DotsCT.Ink.stamp W))
      (DotsCT.Ink.live h₂ n (DotsCT.Ink.stamp P)) ∧
    Associated (tameLedger α β S θ η U₀ h₂ n g * DotsCT.Ink.live h₂ n (DotsCT.Ink.stamp (flippedRow W)))
      (DotsCT.Ink.live h₂ n (DotsCT.Ink.stamp (flippedRow P)))

def CorrectAt (α β:ℚ) (S:Finset ℕ) (b:ℕ→ℤ) : Prop :=
  ∀q∈S,∀[Fact q.Prime],q∣Geometry.bad α β ∧ b q=Series.pointTrace (E α β) q

theorem ledger_assoc [∀l:S,Fact l.val.Prime] (hc:CorrectAt α β S euler)
    (h₂:(2:O)∈maximalIdeal O) (n:ℕ) (f:ℕ→cutGroup χ) :
    Associated (tameLedger α β S θ η U₀ h₂ n f)
      (DotsCT.Ink.live h₂ n (cascade S.toList (straight euler) (toothLimit ∘ oldTooth θ η U₀ n ∘ f))) := by
  rw [tameLedger,cascade,Finset.prod_map_toList,map_prod]
  conv_rhs => rw [← Finset.prod_coe_sort]
  apply associated_table
  intro l
  obtain ⟨hd,hb⟩:=hc l.val l.property
  rw [localEuler,if_pos hd,badEuler]
  by_cases hz:Series.pointTrace (E α β) l.val=0
  · rw [if_pos hz,map_one]
    apply Associated.symm
    rw [associated_one_iff_isUnit]
    have he:IsUnit (DotsCT.Ink.live h₂ n 2):=by
      rw [DotsCT.Ink.live,RingHom.comp_apply,map_ofNat]
      exact IsLocalization.Away.algebraMap_isUnit _
    have hr:=den_unit (DotsCT.Ink.live h₂ n) he (d:=(l.val:O)) (Nat.cast_ne_zero.mpr
      (show l.val.Prime from Fact.out).ne_zero)
    simpa only [Function.comp_apply,Numerator.eval,straight,hb,hz,Int.cast_natCast,
      Int.cast_zero,zero_mul,sub_zero,add_zero,map_natCast] using hr
  rw [if_neg hz]
  simp only [Function.comp_apply,Numerator.eval,straight,hb,Int.cast_natCast,
    Int.cast_zero,zero_mul,add_zero]
  exact Associated.refl _

end Pulse
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Pulse.goodEuler
#print axioms DotsLift.CrossPrime.Triad.Pulse.badEuler
#print axioms DotsLift.CrossPrime.Triad.Pulse.localEuler
#print axioms DotsLift.CrossPrime.Triad.Pulse.tameLedger
#print axioms DotsLift.CrossPrime.Triad.Pulse.Charged
#print axioms DotsLift.CrossPrime.Triad.Pulse.CorrectAt
#print axioms DotsLift.CrossPrime.Triad.Pulse.ledger_assoc
end
