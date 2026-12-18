import DotsCrossGDraw
import DotsCrossMCrowd
import DotsLoomChordLite

/-! Keep all original entries of the paid row; in particular the
axes, residue points, level and real marked period are not reselected. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup cutField)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open AstraSelmer (Quad Γ Ω Cuts)
open G5.AstraFrob (AA AbsoluteFrob GI)
open G5.AstraTate (Axes)
open DotsCurve.Derivative
open scoped Classical nonZeroDivisors DotsCurve.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet G5.AstraOnePlace
open AstraQuadraticOrder NumberField
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open DotsCT.Ink DotsCurve.Horizontal
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Hinge (OpenAt scaledOdd)
open CM.AxisPair.Pulse (Dialed reverse_place choose_aligned)
open DotsCurve.Tower.Binary.Port (Aligned)
open DotsCT.Limit DotsCT.Repair DotsCT.Dual
open DotsCT.Stage (OldUnits)
open DotsCT.Wires (Tag allowance)
open PowerSeries.WithPiTopology
open DotsLift.CrossPrime.Triad.Residual (StrictControl)
open DotsLift.CrossPrime.Triad.Stage
open DotsLift.CrossPrime.Triad.Scarcity (Size)
open DotsLift.CrossPrime.Triad.Centre (Readers Detailed)
open AstraRay AstraResidual G5.AstraPrimary DotsCurve.Tower IsLocalRing AstraTame
open scoped Matrix PowerSeries.WithPiTopology
open DotsCT.Pass DotsCT.Movement DotsCT.Wire DotsCT.Braid
open DotsCurve.Center.Receiver.CM.AxisPair.Solving
open DotsCurve.Tower.Binary.Port (Anchor)
open DotsCT.Pass.Lens DotsCT.Tame DotsCT.First
open DotsCurve.Tower.Binary.Duo DotsCurve.Tower.Binary.Duo.Physical
open DotsLift.CrossPrime.Triad.Radial (BoundedOverflow)
open CM.AxisPair.Pulse (Labelled)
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

def Occupied (sm:RadicalFrame α β) (δ:ℚ) (χ:Quad ℚ) (d:ℕ) (X:WithEis W p N q)
    (J M₂:Model) (ιc:AA→+*ℂ) (S:Finset ℕ) : Prop :=
  let A:=cutField χ
  ∃(V₁:Axes (Geom α β)) (i:AA ≃ₐ[A] Ω A) (ρ:Γ A→*A.fixingSubgroup)
    (T:A.fixingSubgroup→*G5.AstraOnePlace.Dyadic)
    (θ:cutGroup χ→*G5.AstraOnePlace.Dyadic),
    AstraRay.Intertwines i ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    Visible A.fixingSubgroup S T ∧ Visible (cutGroup χ) S θ ∧
    (∀(t:A.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→T t=θ t') ∧
  ∃(U₀:Ultrafilter ℕ) (r₀:ℕ→ℕ) (_:∀j,Fact (r₀ j).Prime)
    (γ:ℕ→cutGroup χ) (τ:A.fixingSubgroup),
    (U₀:Filter ℕ)≤atTop ∧ Tendsto r₀ U₀ atTop ∧
    (∀a:ℕ,∀ᶠ j in U₀,r₀ j≡1 [MOD (2^a)]) ∧ Tendsto (fun j=>AstraRay.height (r₀ j)) U₀ atTop ∧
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
  ∃(hs:DotsCT.LocalTwo.Splits χ) (F₁ F₂:A→+*k₂) (a₀ b₀:GI)
    (Z:Points (α:K₂) (β:K₂)→+K₂),
    F₁≠F₂ ∧ Aligned i F₁ a₀ ∧ χ b₀=χ a₀ ∧ emb b₀=σ.comp ιc ∧ NormalLog (α:=α) (β:=β) Z ∧
  ∃(E₀:∀j,(A.fixingSubgroup→*Digit (AstraRay.height (r₀ j)))→Prop)
    (φ:∀j,A.fixingSubgroup→*Digit (AstraRay.height (r₀ j)))
    (η:∀j,cutGroup χ→*Digit (AstraRay.height (r₀ j)))
    (Y₀:∀j,DotsCT.Ink.I (AstraRay.height (r₀ j))→Geom (α:k₂) (β:k₂)) (C₀:Oˣ) (F:Sheet O) (c:ℕ),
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
      Tendsto M U₀ (𝓝 B) ∧ DotsCT.Nine.residual B.det=PowerSeries.X^l ∧
      PowerSeries.map (IsLocalRing.residue O) (PowerSeries.constantCoeff B.det)≠0 ∧
      FullRows U₀ R=Set.range (fun Q:Mat l=>Q*B) ∧
      ↑(d+16:ℕ)≤edgeOrder (edge B.det) ∧ PowerSeries.order (up (PowerSeries.constantCoeff B.det)) <
      PowerSeries.order (up (PowerSeries.constantCoeff F)) ∧
      (∃ e:ℕ,∀n≥e,∃P:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape,
        Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
        Associated (sampleAt (two_mem two_adic_irreducible) n F)
          (sampleAt (two_mem two_adic_irreducible) n (DotsCT.Ink.stamp P) *
           sampleAt (two_mem two_adic_irreducible) n (DotsCT.Ink.stamp (flippedRow P)))) ∧
      ∃ (_:∀q:S,Fact q.val.Prime),
        ∃ (Ax:DotsCurve.Tower.Binary.Port.Anchor χ ρ), 
    let h₂:=two_mem two_adic_irreducible
    ∃f₁ g₁:ℕ→cutGroup χ,Labelled χ S f₁ g₁ ∧
    ∀ᶠ n:ℕ in atTop,∃ (P:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape) (Y':∀i,DotsCT.Ink.I (AstraRay.height (r₀ i))→Geom (α:k₂) (β:k₂)) (H₀:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape),
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (DotsCT.Ink.stamp P) *
        sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow P))) ∧
      Sail sm hs b₀ X M₂ ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n C₀ H₀ ∧
      Charged α β S θ η U₀ f₁ g₁ n P H₀ ∧
      BoundedOverflow l α β S ρ T r₀ φ F₂ U₀ n
        (tameLedger α β S θ η U₀ h₂ n f₁ * sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H₀)))
        (tameLedger α β S θ η U₀ h₂ n g₁ * sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H₀))) ∧
      3≤n ∧ sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H₀))≠0 ∧
    ∃π:ArithmeticFiber n,Prime π ∧ (Ideal.span {π}).height=1 ∧ Nonempty (Lens π) ∧
      ∀L₀:Lens π,L₀.test.natDegree ≤ l ∧
      ∀ᶠ k:ℕ in atTop,∃hk:0<k,
      ∃(ζ:A₂) (ξ₀:DotsCT.Ink.I (n+1)→Tate.U (n+1)) (γ:DotsCT.Ink.I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
      IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ ξ₀ γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
      ∀D₀:ℕ,∃C:ℕ,D₀≤C ∧ 1≤C ∧ ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Braid.Crowd Ax (dial L₀ hk) (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' i F₁ F₂ (Triad.Artin.project (Geometry.qθ ρ T (r₀ j))) (Triad.Artin.project ((φ j).comp ρ))
        (AstraResidual.outside ρ (r₀ j) S) (L₀.unbeam u k (AstraRay.height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (DotsCT.Radial.realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (v' (AstraRay.height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(L₀.test.natDegree*multiplicity π
          (sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H₀)))))+c)) ∧
      ∀P' D':DotsCT.Pass.Lens.Address n (AstraRay.height (r₀ j))→Geom α β,
      (∀i,(2:ℕ)^(e+1) • D' i=P' i) →
      (∀g∈cutGroup χ,∀i,G5.CTSk.act (stable α β) g (P' i)=P' (i+roll θ (r₀ j) (η j) u n g)) →
      Braid.OddRows Ax C (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' a₀ b₀ D' i F₂ (Triad.Artin.project (Geometry.qθ ρ T (r₀ j))) (Triad.Artin.project ((φ j).comp ρ))
        (AstraResidual.outside ρ (r₀ j) S) (L₀.unbeam u k (AstraRay.height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (e+1) (2^(e*(2^n*(L₀.test.natDegree*(2*multiplicity π
          (sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H₀))))))+c))

variable {M₂:Model}

theorem Drawn.occupy (h:Drawn sm δ χ d X J M₂ ιc S) (pk:Packet α β)
    (hp:p.Prime) (hmod:p%16=7) (hp':7<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) :
    Occupied sm δ χ d X J M₂ ιc S := by
  obtain ⟨V₁,i,ρ,T,θ,hI,hρ,hbρ,hT,hθ,hboth,U₀,r₀,hr₀,γ,τ,hU,hr,ha,hw,hcU,hγ,hJ,hdet,htr,
    hsh,hh,π',σ,G,z,u,D,hrev,hσ,hG,hM,hs,F₁,F₂,a₀,b₀,Z,hneq,hal,ha₀,hem,hZ,
    E₀,φ,η,Y₀,C₀,F,c,hTame,hwe,hD,hOld,
    l,hl,M,B,R,w,hdet',hA,hM',hres,hnB,hfull,hedge,hshort,⟨e,hreal⟩,hpS,hfr⟩:=h
  letI : ∀j, Fact (r₀ j).Prime := hr₀
  letI : ∀t:S,Fact t.val.Prime := hpS
  obtain ⟨Ax⟩ := DotsCurve.Tower.Binary.Port.anchor hI hρ
  refine ⟨V₁,i,ρ,T,θ,hI,hρ,hbρ,hT,hθ,hboth,U₀,r₀,hr₀,γ,τ,hU,hr,ha,hw,hcU,hγ,hJ,hdet,htr,
    hsh,hh,π',σ,G,z,u,D,hrev,hσ,hG,hM,hs,F₁,F₂,a₀,b₀,Z,hneq,hal,ha₀,hem,hZ,
    E₀,φ,η,Y₀,C₀,F,c,hTame,hwe,hD,hOld,
    l,hl,M,B,R,w,hdet',hA,hM',hres,hnB,hfull,hedge,hshort,⟨e,hreal⟩,hpS,Ax,
      hfr.crowded Ax pk hp hmod hp' hχ (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' hI hρ hbρ.2
    hal hneq ha₀ hB hS hθ hT hboth hr hw hh
    (hTame.mono (fun _ hj=>⟨hj.1,hj.2.2.2.2.2⟩)) hD hZ⟩

#print axioms Drawn.occupy
end Pulse
end DotsLift.CrossPrime.Triad
end
