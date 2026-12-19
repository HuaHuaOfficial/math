import ReciprocalSums.PrimeSelection.CrossPMount
import ReciprocalSums.Cohomology.CrossMHarbour
import ReciprocalSums.DescentCohomology.CTDeluge

/-! The actual common inertia multiplier and the six-axis response
come from the same sequence of signed geometric rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open CM.AxisPair.Pulse (Dialed)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open ReciprocalSums.Frobenius (ZI)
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

local notation "A₂" => PadicAlgCl 2
variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}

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
    ∃C₀:Oˣ,Dialed χ b₀ θ u C₀ ∧ ∀n≥s₀,∃P:ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P) * sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))) := by
  obtain ⟨k,hk,hp,ρ,he⟩:=CM.AxisPair.PrincipalTest.residue_two σ ιc
  have ha:∀j:ZI,ρ j=0 ↔ ‖Unram.emb b₀ (algebraMap ZI AA j)‖<1:=by rw [hem];exact he
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  obtain ⟨C₀,hb,_⟩:=full_local (b:=b) hs b₀ X.o X.S ho hχ ιc hσ hem ha X.even X.odd hu hM.1 hM.2.1
  refine ⟨C₀,⟨k,hk,hp,ρ,ha,hb⟩,fun n hn=>?_⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot A₂ (2^(n+1+2))
  obtain ⟨α₁,γ,hγ⟩:=High.exists_mark hζ
  obtain ⟨f,hf,hfix⟩:=fixed_frob hζ
  obtain ⟨v',hv⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.tower hf
  rw [←hem] at hG
  obtain ⟨B,P,hB,hP,hA⟩:=mooring pk hc hn hw hh hr hW ha hb hζ hγ hf hfix hv hZ hd hG h₂
  exact ⟨P,⟨B,ζ,α₁,γ,f,v',hζ,hγ,hf,hfix,hv,hB,hP⟩,hA⟩

end Pulse
end ReciprocalSums.CrossPrime.Triad
