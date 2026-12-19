import ReciprocalSums.Cohomology.CrossMBranch
import ReciprocalSums.Cohomology.CrossMTable
import ReciprocalSums.SimultaneousPrimes.CrossRadicals
import ReciprocalSums.DescentCohomology.CTHarbour

/-! The two finite rows come from the very same inertia character, marked prime, and table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Ω Γ ι Quad)
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology

open ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.Frobenius (AA GI)
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.DescentCohomology.Ink (I)
open NumberField ReciprocalSums.RayClassGroups
open scoped nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
variable {N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {α β:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {χ:Quad ℚ}

namespace Pulse
def Fed (sm:RadicalFrame α β) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI)
    (r n:ℕ) [Fact r.Prime] (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n)
    (b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop)
    (ξ:cutGroup χ→*Digit (height r))
    (Y:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂)) (B:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂)) : Prop :=
  ∃(x:((cutField χ).fixingSubgroup)) (φ:((cutField χ).fixingSubgroup)→*Digit (height r)),
    ExactTame ((cutField χ).fixingSubgroup) r x ∧ Signed r x φ ∧ E φ ∧
    (∀ (t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ξ t') ∧
  ∃(P:Split (𝓞 W) r) (R':Reps (𝓞 W) N r) (L:(ZMod r)ˣ→*Digit (height r))
    (a:ClassGroup (𝓞 W)→ReciprocalSums.DescentCohomology.Ink.I (height r)),
    R'.rep=X.R.rep ∧
    Angle.Table X.o X.πN π₀ ιc X.S.e R' P (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ξ ∧
    (∀v:Digit (height r),∃y:cutGroup χ,b y=1 ∧ ξ y=v) ∧
    Y=branchAt α β b₀ ∘ ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Integral.pile (ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle.address L a) (Angle.pay ιc J α β 1 X.o π₀ R' P) ∧
    B=branchAt α β b₀ ∘ Angle.groupRow X.o X.πN ιc J R' P L a z α β (D (n+1))

end Pulse

end ReciprocalSums.CrossPrime.Triad
