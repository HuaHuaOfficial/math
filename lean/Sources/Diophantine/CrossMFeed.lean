import DotsCrossMBranch
import DotsCrossMTable
import DotsCrossRadicals
import DotsCTHarbour

/-! The two finite rows come from the very same inertia character, marked prime, and table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open G5.AstraTate G5.AstraShear DotsCurve.TateImage DotsCurve.Center Filter Finset
open scoped Classical Topology

open DotsCurve.Center.Receiver.CM
open DotsCurve.Center.Receiver.CM.Return.Landing (Model)
open G5.AstraFrob (AA GI)
open G5.AstraOnePlace (Digit)
open DotsCT.Ink (I)
open NumberField AstraRay
open scoped nonZeroDivisors DotsCurve.Center.System
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
variable {N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {α β:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {χ:Quad ℚ}

namespace Pulse
def Fed (sm:RadicalFrame α β) (hs:DotsCT.LocalTwo.Splits χ) (b₀:GI)
    (r n:ℕ) [Fact r.Prime] (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n)
    (b:cutGroup χ→*G5.AstraOnePlace.Dyadic)
    (E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop)
    (ξ:cutGroup χ→*Digit (height r))
    (Y:DotsCT.Ink.I (height r)→Geom (α:k₂) (β:k₂)) (B:DotsCT.Ink.I (n+1)×DotsCT.Ink.I (height r)→Geom (α:k₂) (β:k₂)) : Prop :=
  ∃(x:((cutField χ).fixingSubgroup)) (φ:((cutField χ).fixingSubgroup)→*Digit (height r)),
    ExactTame ((cutField χ).fixingSubgroup) r x ∧ Signed r x φ ∧ E φ ∧
    (∀ (t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ξ t') ∧
  ∃(P:Split (𝓞 W) r) (R':Reps (𝓞 W) N r) (L:(ZMod r)ˣ→*Digit (height r))
    (a:ClassGroup (𝓞 W)→DotsCT.Ink.I (height r)),
    R'.rep=X.R.rep ∧
    Angle.Table X.o X.πN π₀ ιc X.S.e R' P (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ξ ∧
    (∀v:Digit (height r),∃y:cutGroup χ,b y=1 ∧ ξ y=v) ∧
    Y=branchAt α β b₀ ∘ DotsCurve.Center.Receiver.CM.AxisPair.Integral.pile (DotsCurve.Center.Receiver.CM.AxisPair.Angle.address L a) (Angle.pay ιc J α β 1 X.o π₀ R' P) ∧
    B=branchAt α β b₀ ∘ Angle.groupRow X.o X.πN ιc J R' P L a z α β (D (n+1))

end Pulse

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Pulse.Fed
