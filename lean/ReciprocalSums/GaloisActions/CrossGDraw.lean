import ReciprocalSums.GaloisActions.CrossGDocket
import ReciprocalSums.ModularForms.CrossHInvoice
import ReciprocalSums.LocalEstimates.Tracks

/-! The arbitrary chart and its auxiliary comparison use one and
the same moving-prime sequence, before any limit is taken. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Ω Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (AgainstAll)
open CM.AxisPair.Hinge (OpenAt scaledOdd)
open CM.AxisPair.Pulse (Dialed reverse_place choose_aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Dual
open ReciprocalSums.DescentCohomology.Stage (OldUnits)
open ReciprocalSums.DescentCohomology.Wires (Tag allowance)
open PowerSeries.WithPiTopology
open ReciprocalSums.CrossPrime.Triad.Residual (StrictControl)
open ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.CrossPrime.Triad.Scarcity (Size)
open ReciprocalSums.CrossPrime.Triad.Centre (Readers Detailed)
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open scoped Matrix PowerSeries.WithPiTopology
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
variable {N p q d:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {sm:RadicalFrame α β}
    {S:Finset ℕ} {hN:1<N} {Λ:ComplexFrame α β} {shift₀:ℂ}

def Drawn (sm:RadicalFrame α β) (δ:ℚ) (χ:Quad ℚ) (d:ℕ) (X:WithEis W p N q)
    (J M₂:Model) (ιc:AA→+*ℂ) (S:Finset ℕ) : Prop :=
  let A:=cutField χ
  ∃(V₁:Axes (Geom α β)) (i:AA ≃ₐ[A] Ω A) (ρ:Γ A→*A.fixingSubgroup)
    (T:A.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic),
    ReciprocalSums.RayClassGroups.Intertwines i ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    Visible A.fixingSubgroup S T ∧ Visible (cutGroup χ) S θ ∧
    (∀(t:A.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→T t=θ t') ∧
  ∃(U₀:Ultrafilter ℕ) (r₀:ℕ→ℕ) (_:∀j,Fact (r₀ j).Prime)
    (γ:ℕ→cutGroup χ) (τ:A.fixingSubgroup),
    (U₀:Filter ℕ)≤atTop ∧ Tendsto r₀ U₀ atTop ∧
    (∀a:ℕ,∀ᶠ j in U₀,r₀ j≡1 [MOD (2^a)]) ∧ Tendsto (fun j=>ReciprocalSums.RayClassGroups.height (r₀ j)) U₀ atTop ∧
    Tendsto (fun j=>cutSize (r₀ j)) U₀ atTop ∧
    Tendsto (fun j=>(γ j).val) U₀ (𝓝 τ.val) ∧
    Tendsto (fun j=>action V₁ (γ j).val) U₀ (𝓝 (action V₁ τ.val)) ∧
    (action V₁ τ.val).det=1 ∧ (action V₁ τ.val).trace≠2 ∧
    shave 3 (T τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ j in U₀,Odd (r₀ j) ∧ AbsoluteFrob (r₀ j) (γ j).val ∧
      shave 3 (θ (γ j))=Multiplicative.ofAdd 4) ∧
  ∃(π₀:(𝓞 W)→+*ZMod N) (σ:ℂ→+*K₂) (G:Geom α β→+K₂)
    (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Reverse X.o X.πN π₀ ∧ (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧ Ray.Mounted θ d X J ιc z G u D ∧
  ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (F₁ F₂:A→+*k₂) (a₀ b₀:GI)
    (Z:Points (α:K₂) (β:K₂)→+K₂),
    F₁≠F₂ ∧ Aligned i F₁ a₀ ∧ χ b₀=χ a₀ ∧ emb b₀=σ.comp ιc ∧ NormalLog (α:=α) (β:=β) Z ∧
  ∃(E₀:∀j,(A.fixingSubgroup→*Digit (ReciprocalSums.RayClassGroups.height (r₀ j)))→Prop)
    (φ:∀j,A.fixingSubgroup→*Digit (ReciprocalSums.RayClassGroups.height (r₀ j)))
    (η:∀j,cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height (r₀ j)))
    (Y₀:∀j,ReciprocalSums.DescentCohomology.Ink.I (ReciprocalSums.RayClassGroups.height (r₀ j))→Geom (α:k₂) (β:k₂)) (C₀:Oˣ) (F:Sheet O) (c:ℕ),
    (∀ᶠ j in U₀,(∃a:A.fixingSubgroup,ExactTame A.fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      Largest (r₀ j) (φ j) ∧ Function.Surjective (fun g=>(T g,φ j g)) ∧
      Towers A c α β (r₀ j) S ρ T (φ j) ∧ StrictControl α β ρ (r₀ j) S ((φ j).comp ρ) ∧
      (∀(t:A.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→φ j t=η j t')) ∧
    edgeOrder (edge F)=↑(d+16:ℕ) ∧ Dialed χ b₀ θ u C₀ ∧
    OldUnits χ S r₀ ∧
    ∃ (l:ℕ) (_:l≤c) (M:ℕ→Mat l) (B:Mat l) (R:ℕ→Set (Mat l))
      (w:∀j,Readers α β ρ S T (r₀ j) (φ j) F₂ l),
      (∀ᶠ j in U₀,Detailed (K:=A) w M j) ∧
      (∀ᶠ j in U₀,AtMatrix A α β (r₀ j) S ρ T (φ j) F₂ l (M j) (R j) ∧
        Valid (R j) (M j) ∧ Size α β S ρ T (r₀ j) (φ j) F₂=(2^cutSize (r₀ j))^(l*(cutSize (r₀ j)+1))) ∧
      Tendsto M U₀ (𝓝 B) ∧ ReciprocalSums.DescentCohomology.Nine.residual B.det=PowerSeries.X^l ∧
      PowerSeries.map (IsLocalRing.residue O) (PowerSeries.constantCoeff B.det)≠0 ∧
      FullRows U₀ R=Set.range (fun Q:Mat l=>Q*B) ∧
      ↑(d+16:ℕ)≤edgeOrder (edge B.det) ∧ PowerSeries.order (up (PowerSeries.constantCoeff B.det)) <
      PowerSeries.order (up (PowerSeries.constantCoeff F)) ∧
      (∃ e:ℕ,∀n≥e,∃P:ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape,
        Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
        Associated (sampleAt (two_mem two_adic_irreducible) n F)
          (sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp P) *
           sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P)))) ∧
      ∃ (_:∀q:S,Fact q.val.Prime),
        FreshInvoice sm hs b₀ X J M₂ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z C₀ S ρ T φ F₂ F l
variable {M₁ M₂:Model} {D₀:ComplexFrame α β} {c₂:ℂ} {euler:ℕ→ℤ}
    {hd:1<d} {a':ℕ}

theorem Docket.draw {bnd:ℕ} (h:Docket sm δ χ bnd X J ιc (tame d))
    (pk:Packet α β) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hNd:N=d^2) (hallow:Allow d euler) (h2:2∣d)
    (hp:D₀.Param M₁ hd (trim euler [2]) c₂) (hc:OpenAt M₁ d p)
    (hm':D₀.Param M₂ hN (trim euler [2]) c₂) (hc':ClearAt M₂ N p)
    (hu':D₀.Param J hN 0 (scaledOdd d c₂)) (hu'':ClearAt J N p)
    (hcost:CorrectAt α β (tame d) euler) (hunit:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    : Drawn sm δ χ bnd X J M₂ ιc (tame d) := by
  obtain ⟨V₁,i,ρ,T,θ,hI,hρ,hbρ,hT,hθ,hboth,U₀,r₀,hr₀,γ,τ,hU,hr,ha,hw,hcU,hγ,hJ,hdet,htr,
    hsh,hh,π',σ,G,z,u,D,hrev,hσ,hG,hM,hs,F₁,F₂,a₀,b₀,Z,hneq,hal,ha₀,hem,hZ,
    E₀,φ,η,Y₀,C₀,F,c,hTame,hwe,hD,hOld,
    l,hl,M,B,R,w,hdet',hA,hM',hres,hnB,hfull,hedge,hshort,⟨e,hreal⟩⟩:=h
  letI : ∀j, Fact (r₀ j).Prime := hr₀
  letI hpS : ∀t:tame d,Fact t.val.Prime :=
    fun t=>⟨(divisors_spec (n:=d) t.val t.property).1⟩
  have ha' : AgainstAll (r₀:=r₀) η φ U₀ := by
    refine hTame.mono ?_
    rintro j ⟨⟨v,_,hv⟩,_,_,_,_,ht⟩
    exact ⟨⟨v,hv⟩,ht⟩
  refine ⟨V₁,i,ρ,T,θ,hI,hρ,hbρ,hT,hθ,hboth,U₀,r₀,hr₀,γ,τ,hU,hr,ha,hw,hcU,hγ,hJ,hdet,htr,
    hsh,hh,π',σ,G,z,u,D,hrev,hσ,hG,hM,hs,F₁,F₂,a₀,b₀,Z,hneq,hal,ha₀,hem,hZ,
    E₀,φ,η,Y₀,C₀,F,c,hTame,hwe,hD,hOld,
    l,hl,M,B,R,w,hdet',hA,hM',hres,hnB,hfull,hedge,hshort,⟨e,hreal⟩,hpS,?_⟩
  exact fresh_invoice pk ho hχ hNd hallow h2 hp hc hm' hc' hu' hu'' hcost hunit hθ ha' hr hw
    (hh.mono fun _ hi=>hi.1) hD hZ hcU hA hM' hnB hreal hedge hwe hshort.ne

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
