import ReciprocalSums.DescentConditions.CrossDTake
import ReciprocalSums.ModularForms.CrossHRecord
import ReciprocalSums.DescentCohomology.CTFleet

set_option maxHeartbeats 3000000
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.CrossDyad.Node
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

variable {N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {α β δ:ℚ} {χ:Quad ℚ} {sm:RadicalFrame α β}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {r:ℕ→ℕ} {γ:ℕ→cutGroup χ} {d:ℕ}
    {X:WithEis W p N q} {J:Model} {ιc:AA→+*ℂ}

def Crew (sm:RadicalFrame α β) (δ:ℚ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r:ℕ) [Fact r.Prime]
    (d:ℕ) (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (G:Geom α β→+K₂) (z:ClassGroup (𝓞 W)→O) (u:Oˣ)
    (D:∀n,Fibre X.S.e X.o n) (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (α:K₂) (β:K₂)→+K₂)
    (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (n w:ℕ) (Extra:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop)
    (ψ:cutGroup χ→*Digit (height r)) (Y:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂))
    (c:ReciprocalSums.DescentCohomology.Ink.I (height r)→O) (F:Sheet O) : Prop :=
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  ∃(x:((cutField χ).fixingSubgroup)) (φ:((cutField χ).fixingSubgroup)→*Digit (height r)),
    ExactTame ((cutField χ).fixingSubgroup) r x ∧ Signed r x φ ∧ Extra φ ∧
    (∀ (t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ψ t') ∧
  ∃(P:Split (𝓞 W) r) (R':Reps (𝓞 W) N r) (L:(ZMod r)ˣ→*Digit (height r))
    (a:ClassGroup (𝓞 W)→ReciprocalSums.DescentCohomology.Ink.I (height r)),
    R'.rep=X.R.rep ∧
    Angle.Table X.o X.πN π₀ ιc X.S.e R' P (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ ∧
    (∀v:Digit (height r),∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
    Angle.At (sm.pos.trans sm.lt).ne' sm.pos.ne' X.o π₀ ιc R' P sm.lt.ne' J 1 w L a ψ 0 ∧
    centralProduct (bare0 X.o π₀ ιc J R' P L a G) 0 = 0 ∧
    Y=branchAt α β b₀ ∘ CM.AxisPair.Integral.pile (CM.AxisPair.Angle.address L a) (Angle.pay ιc J α β 1 X.o π₀ R' P) ∧
    Taken α β δ hs b₀ g₀ v Z (n+1) w d X π₀ ιc J R' P L a ψ u z G D c F

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
