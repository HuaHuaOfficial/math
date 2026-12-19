import ReciprocalSums.ModularForms.CrossHCycle
import ReciprocalSums.DescentConditions.CrossDCrew
import ReciprocalSums.ModularForms.CrossHClass
import ReciprocalSums.Cohomology.CrossMBranch
import ReciprocalSums.DescentCohomology.CTMast

/-! Keep one and the same geometric label, translated within the cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.RayClassGroups (Signed height)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (same_local)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {N p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O}
    {ψ:cutGroup χ→*Digit h}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {b₀ a₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:ReciprocalSums.DescentCohomology.Ink.I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {Extra:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂)}
    {c₁:ReciprocalSums.DescentCohomology.Ink.I (height r)→O} {sm:RadicalFrame α β}
    {hN:1<N} {b':ℕ→ℤ} {D₀:ComplexFrame α β} {shift₀:ℂ}

theorem translated_bill (hz:χ b₀=χ a₀)
    {V:ReciprocalSums.DescentCohomology.Ink.I h→Geom α β}
    (hV:∀u:cutGroup χ,∀j,move α β u (V j)=V (j+(ψ u).toAdd))
    (hb:Pulse.Billed (α:=α) (β:=β) g₀ (v h) h (branchMap hs b₀ ψ) Z
      (Triad.branchAt α β b₀ ∘ V) (fun j=>(c j:k₂))) :
    ∃Y:ReciprocalSums.DescentCohomology.Ink.I h→Geom α β,(∀u:cutGroup χ,∀j,move α β u (Y j)=Y (j+(ψ u).toAdd)) ∧
      Pulse.Billed (α:=α) (β:=β) g₀ (v h) h (branchMap hs a₀ ψ) Z
        (Triad.branchAt α β a₀ ∘ Y) (fun j=>(c j:k₂)) ∧ (∑j,Y j)=∑j,V j:=by
  let y:cutGroup χ:=⟨a₀⁻¹*b₀,by change χ (a₀⁻¹*b₀)=1;rw [map_mul,map_inv,hz,inv_mul_cancel]⟩
  let Y:ReciprocalSums.DescentCohomology.Ink.I h→Geom α β:=fun j=>V (j+(ψ y).toAdd)
  have hy:Triad.branchAt α β b₀ ∘ V=Triad.branchAt α β a₀ ∘ Y:=by
    funext j
    change Triad.branchAt α β b₀ (V j)=Triad.branchAt α β a₀ (V (j+(ψ y).toAdd))
    rw [←hV]
    change _=(diagram α β).r ReciprocalSums.EllipticCurves.Tower.Binary.dyad
      (G5.CTSk.act (stable α β) a₀ (G5.CTSk.act (stable α β) (a₀⁻¹*b₀) (V j)))
    rw [←G5.CTSk.act_mul,mul_inv_cancel_left]
    rfl
  rw [same_local hs hz ψ,hy] at hb
  refine ⟨Y,?_,hb,Equiv.sum_comp (Equiv.addRight (ψ y).toAdd) V⟩
  intro u j
  unfold Y
  rw [hV,add_right_comm]

theorem Crew.centre_data
    (ha:χ b₀=χ a₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hπ:Reverse X.o X.πN π₀) (hp:D₀.Param J hN b' shift₀)
    (hclean:ClearAt J N p) (hb:Allow N b') (hr:r.Coprime N)
    (hc:Crew sm δ θ r d X J ιc π₀ G z u D b₀ g₀ v Z hs n w Extra ξ Y c₁ F) :
    ∃(φ:((cutField χ).fixingSubgroup)→*Digit (height r)) (V:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom α β),
      (∃s,Signed r s φ) ∧ Extra φ ∧
      (∀(t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ξ t') ∧
      (∀t:cutGroup χ,∀j,move α β t (V j)=V (j+(ξ t).toAdd)) ∧
      Pulse.Billed (α:=α) (β:=β) g₀ (v (height r)) (height r) (branchMap hs a₀ ξ) Z
        (Triad.branchAt α β a₀ ∘ V) (fun j=>(c₁ j:k₂)) ∧
      (∑j,V j)=(Series.pointTrace (E α β) r-2) • oldTrace π₀ X.o X.R (Triad.read ιc J α β):=by
  obtain ⟨s,φ,_,hφ,hE,hξ,P,R,L,a,hR,T,_,_,_,_,hF⟩:=hc
  let V:=pile (address L a) (Angle.pay ιc J α β 1 X.o π₀ R P)
  have hV:∀t:cutGroup χ,∀j,move α β t (V j)=V (j+(ξ t).toAdd):=
    pile_equivariant (diagram α β) ξ (address L a)
      (Angle.pay ιc J α β 1 X.o π₀ R P) T.bare_translated
  obtain ⟨V',hV',hb',he⟩:=translated_bill (ψ:=ξ) (v:=v) (c:=c₁) ha hV hF.1.bill
  refine ⟨φ,V',⟨s,hφ⟩,hE,hξ,hV',hb',he.trans ?_⟩
  unfold V
  rw [pile_sum,Angle.base_sum,one_smul,
    Hilbert.old_eigen X.o (hπ.marker X.S) ho hχ (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne'
      hp hclean ιc hb hr]
  unfold oldTrace CM.base
  rw [hR]

end Pulse
end ReciprocalSums.CrossPrime.Triad
