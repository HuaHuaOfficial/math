import DotsCrossPMount
import DotsCrossMHarbour
import DotsCTDeluge

/-! The actual common inertia multiplier and the six-axis response
come from the same sequence of signed geometric rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open AstraRay (Signed height)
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
variable {N p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O}
    {ψ:cutGroup χ→*Digit h}
    {u:Oˣ} {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {b₀ a₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:DotsCT.Ink.I h→O} {hs:DotsCT.LocalTwo.Splits χ}
    {Extra:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:DotsCT.Ink.I (height r)→Geom (α:k₂) (β:k₂)}
    {c₁:DotsCT.Ink.I (height r)→O} {sm:RadicalFrame α β}
    {hN:1<N} {b':ℕ→ℤ} {D₀:ComplexFrame α β} {shift₀:ℂ}

local notation "A₂" => PadicAlgCl 2
variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,DotsCT.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,DotsCT.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}

theorem dialed_harbour (pk:Packet α β) {s₀:ℕ}
    (hc:∀ᶠ i in U₀,Crew sm δ θ (r₀ i) d X J ιc π₀ G z u D b₀ g₀ v Z hs s₀ (w₀ i)
      (E₀ i) (η i) (Y₀ i) (c₀ i) (W₀ i))
    (hw:Tendsto w₀ U₀ atTop) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i)) (hW:Tendsto W₀ U₀ (𝓝 F))
    {σ:ℂ→+*K₂} (hσ:∀x,σ (X.o.i x)=incl (X.S.e x)) (hem:Unram.emb b₀=σ.comp ιc)
    (hM:Ray.Mounted θ d X J ιc z G u D)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hd:δ≠0) (hG:Ray.Calibrated (σ.comp ιc) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    ∃C₀:Oˣ,Dialed χ b₀ θ u C₀ ∧ ∀n≥s₀,∃P:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (DotsCT.Ink.stamp P) * sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow P))) := by
  obtain ⟨k,hk,hp,ρ,he⟩:=CM.AxisPair.PrincipalTest.residue_two σ ιc
  have ha:∀j:ZI,ρ j=0 ↔ ‖Unram.emb b₀ (algebraMap ZI AA j)‖<1:=by rw [hem];exact he
  let b:=(G5.AstraOnePlace.scale u.val).comp θ
  obtain ⟨C₀,hb,_⟩:=full_local (b:=b) hs b₀ X.o X.S ho hχ ιc hσ hem ha X.even X.odd hu hM.1 hM.2.1
  refine ⟨C₀,⟨k,hk,hp,ρ,ha,hb⟩,fun n hn=>?_⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot A₂ (2^(n+1+2))
  obtain ⟨α₁,γ,hγ⟩:=High.exists_mark hζ
  obtain ⟨f,hf,hfix⟩:=fixed_frob hζ
  obtain ⟨v',hv⟩:=DotsCT.LocalTwo.Unram.Generator.tower hf
  rw [←hem] at hG
  obtain ⟨B,P,hB,hP,hA⟩:=mooring pk hc hn hw hh hr hW ha hb hζ hγ hf hfix hv hZ hd hG h₂
  exact ⟨P,⟨B,ζ,α₁,γ,f,v',hζ,hγ,hf,hfix,hv,hB,hP⟩,hA⟩

end Pulse
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Pulse.dialed_harbour
