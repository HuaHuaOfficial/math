import ReciprocalSums.LevelStructures.CrossKLedger
import ReciprocalSums.Cohomology.CrossMFeed
import ReciprocalSums.PrincipalSeries.Release

/-! The very first archived sheet, from the same branch and class labels of the three-root model. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (GI AA ZI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass Form Oriented DyadicAt point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (liftJ)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (Pool Transit Primitive ladder Contains Initial Tracks Well code code_add code_empty)
open ReciprocalSums.EllipticCurves.Derivative (Distribution)

open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal choose_universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Fibre Reps Split)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle (deep)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Integral (pile)
open ReciprocalSums.EllipticCurves.Derivative (indices)
open ReciprocalSums.EllipticCurves.TateImage (squareAt reflect_val)
open ReciprocalSums.Frobenius (AtInertia)
open ReciprocalSums.DescentCohomology.Braid (Motion)
open scoped Classical nonZeroDivisors Topology
open ReciprocalSums.DescentCohomology.Braid (roll signed_to_cut)
open ReciprocalSums.EllipticCurves.Center (cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (WithEis)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (Fans)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest (coordJ std)
open ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.QuadraticOrders NumberField
namespace Panel
open scoped ReciprocalSums.EllipticCurves.Center.System
variable {N r q q₀ n a B₀:ℕ} [NeZero N] [Fact r.Prime] [Fact q₀.Prime] [Fact q.Prime]
  {α β:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
  {X:WithEis W r N q₀} {M:Model} {π₀:(𝓞 W)→+*ZMod N}
  {χ:Quad ℚ} {ιc:AA→+*ℂ} {z:ClassGroup (𝓞 W)→ℤ_[2]} {S:Finset ℕ}
  {D:∀n,Fibre X.S.e X.o n} {b₀ b₂ τ:Γ ℚ} {U:Axes (Geom α β)}
  {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ} {d:ℤ}
  {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height q)}
  {E:(((cutField χ).fixingSubgroup)→*Digit (ReciprocalSums.RayClassGroups.height q))→Prop}
  {Y:ZMod (2^ReciprocalSums.RayClassGroups.height q)→Geom (α:ℚ_[2]) (β:ℚ_[2])}
  {B:Address n (ReciprocalSums.RayClassGroups.height q)→Geom (α:ℚ_[2]) (β:ℚ_[2])}
  {sm:RadicalFrame α β} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
  {P Q:Address n (ReciprocalSums.RayClassGroups.height q)→Geom α β}
  {Good:(Address n (ReciprocalSums.RayClassGroups.height q)→Geom α β)→Prop}

theorem fed_stage (hfed:Pulse.Fed sm hs b₀ q n X M ιc π₀ z D
      ((ReciprocalSums.OnePlace.scale u.val).comp θ) E ψ Y B)
    (ht:RealBase α β U χ τ) (hθ:Visible (cutGroup χ) S θ)
    (hh:n+1≤ReciprocalSums.RayClassGroups.height q) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hU:Uniform X.o ιc M α β d (n+1) B₀)
    (he:χ b₀≠χ b₂) (ha:2≤a) (hq:2<q) (hqn:¬q∣N)
    (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hD:∀j,(2:ℕ)^a • Q j=P j) (hB:B=branchAt α β b₀ ∘ P)
    (hgood:∀T:Address n (ReciprocalSums.RayClassGroups.height q)→Geom α β,(∀w:cutGroup χ,AtInertia 2 w.val→
      w.val (coordJ ιc X.o (std (2^(n+3)) (𝓞 W)))=
        coordJ ιc X.o (std (2^(n+3)) (𝓞 W))→
      ∀i,move α β w (T i)=T i)→Good T) :
    Stage U τ r a q (roll θ q ψ u n) Good
      (fun i:Empty=>(Empty.elim i:ReciprocalSums.EllipticCurves.Derivative.Place χ))
      (fun g j=>(4:ℕ) • d • shiftedPair α β (-roll θ q ψ u n) (orient α β b₂ b₀ Q) g j) := by
  obtain ⟨j,φ,hj,hφ,_,hsame,P',R,l,f,_,T,_,_,hrow⟩:=hfed
  obtain ⟨t,_,hψ⟩:=signed_to_cut hj hφ hsame
  have hf:Fans X.πN:=by
    obtain ⟨v,hv⟩:=X.marked hu
    intro z hz
    obtain ⟨h,P,hP,_⟩:=hv z hz
    exact ⟨h,P,hP⟩
  obtain ⟨K,hK,hF,Δ,B',y,hB',p⟩:=panel_exists X.o X.S ho hχ ht.outside ht.order
    U X.even hf (D (n+1)) R P' hq hU
  have hi:=table_input p ht hθ hψ hh ho hχ hU hB' he (T.coord (n+1) (D (n+1)))
  refine (table_start hi (a:=a) (Q:=Q) ?_).stage hi sm ha hq hqn X.even X.odd hu hgood
  intro j
  rw [hD]
  have hj:=congrFun (hB.symm.trans hrow) j
  exact branch_injective α β b₀ hj

end Panel

end ReciprocalSums.CrossPrime.Triad
end
