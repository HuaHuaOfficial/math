import DotsCrossMGale
import DotsCrossHFresh
import RedCrowd31

/-! The same two labels give a fresh witness and both oriented ledgers. -/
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

open CM.AxisPair.Pulse (Labelled AgainstAll aligned_hits)
open CM.AxisPair.Hinge (OpenAt scaledOdd)
open DotsCT.Limit DotsCT.Repair DotsCT.Dual
open DotsLift.CrossPrime.Triad.Stage
open DotsLift.CrossPrime.Triad.Scarcity (Size)
open DotsLift.CrossPrime.Triad.Radial (BoundedOverflow)
open AstraRay AstraResidual G5.AstraPrimary DotsCurve.Tower IsLocalRing AstraTame
open scoped Matrix
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→DotsCT.Ink.I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:DotsCT.Ink.I h→O} {hs:DotsCT.LocalTwo.Splits χ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,DotsCT.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,DotsCT.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}
variable {sm:RadicalFrame α β} {hN:1<N}

variable {e l:ℕ} {S:Finset ℕ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*G5.AstraOnePlace.Dyadic}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {B:Mat l} {M:ℕ→Mat l} {R:ℕ→Set (Mat l)} {C₀:Oˣ}

def FreshInvoice (sm:RadicalFrame α β) (hs:DotsCT.LocalTwo.Splits χ) (b₀:GI)
    (X:WithEis W p N q) (J M₂:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n) (u:Oˣ)
    (θ:cutGroup χ→*G5.AstraOnePlace.Dyadic) (r₀:ℕ→ℕ) [∀i,Fact (r₀ i).Prime]
    (E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop)
    (η:∀i,cutGroup χ→*Digit (height (r₀ i))) (Y₀:∀i,DotsCT.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂))
    (U₀:Ultrafilter ℕ) (Z:Points (α:K₂) (β:K₂)→+K₂) (C₀:Oˣ)
    (S:Finset ℕ) [∀q:S,Fact q.val.Prime]
    (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (T:(cutField χ).fixingSubgroup→*G5.AstraOnePlace.Dyadic)
    (φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j)))
    (F₂:cutField χ→+*k₂) (F:Sheet O) (l:ℕ) : Prop :=
  let h₂:=two_mem two_adic_irreducible
  ∃f g:ℕ→cutGroup χ,Labelled χ S f g ∧
    ∀ᶠ n:ℕ in atTop,∃ (P:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape) (Y':∀i,DotsCT.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)) (H:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape),
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (DotsCT.Ink.stamp P) *
        sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow P))) ∧
      Sail sm hs b₀ X M₂ ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n C₀ H ∧
      Charged α β S θ η U₀ f g n P H ∧
      BoundedOverflow l α β S ρ T r₀ φ F₂ U₀ n
        (tameLedger α β S θ η U₀ h₂ n f * sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H)))
        (tameLedger α β S θ η U₀ h₂ n g * sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H)))

variable {F₂:cutField χ→+*k₂} {M₁ M₂:Model} {D₀:ComplexFrame α β} {c₂:ℂ} {euler:ℕ→ℤ}
    {hd:1<d} {a':ℕ}

theorem fresh_invoice (pk:Packet α β) [∀q:tame d,Fact q.val.Prime]
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hNd:N=d^2) (hallow:Allow d euler) (h2:2∣d)
    (hp:D₀.Param M₁ hd (trim euler [2]) c₂) (hc:OpenAt M₁ d p)
    (hm':D₀.Param M₂ hN (trim euler [2]) c₂) (hc':ClearAt M₂ N p)
    (hu':D₀.Param J hN 0 (scaledOdd d c₂)) (hu'':ClearAt J N p)
    (hcost:CorrectAt α β (tame d) euler) (hunit:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hθ:Visible (cutGroup χ) (tame d) θ)
    (ha:AgainstAll (r₀:=r₀) η φ U₀)
    (hpr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (ho':∀ᶠ i in U₀,Odd (r₀ i)) (hD:Dialed χ b₀ θ u C₀) (hZ:Triad.NormalLog (α:=α) (β:=β) Z)
    (hq:Tendsto (fun i=>cutSize (r₀ i)) U₀ atTop)
    (hb:∀ᶠ j in U₀,AtMatrix (cutField χ) α β (r₀ j) (tame d) ρ T (φ j) F₂ l (M j) (R j) ∧
        Valid (R j) (M j) ∧ Size α β (tame d) ρ T (r₀ j) (φ j) F₂=(2^cutSize (r₀ j))^(l*(cutSize (r₀ j)+1)))
    (hM:Tendsto M U₀ (𝓝 B))
    (hl:PowerSeries.map (residue O) (PowerSeries.constantCoeff B.det)≠0)
    (hr:∀n≥e,∃P:DotsCT.Ink.I (n+1)→DotsCT.Ink.Tape,
      Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
      Associated (sampleAt (two_mem two_adic_irreducible) n F)
        (sampleAt (two_mem two_adic_irreducible) n (DotsCT.Ink.stamp P) *
         sampleAt (two_mem two_adic_irreducible) n (DotsCT.Ink.stamp (flippedRow P))))
    (he:↑a'≤edgeOrder (edge B.det)) (hw:edgeOrder (edge F)=↑a')
    (hne:PowerSeries.order (up (PowerSeries.constantCoeff B.det)) ≠
      PowerSeries.order (up (PowerSeries.constantCoeff F))) :
    FreshInvoice sm hs b₀ X J M₂ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z C₀ (tame d) ρ T φ F₂ F l:=by
  have h₂:=two_mem two_adic_irreducible
  obtain ⟨f,g,hfg,hv,hf⟩:=(aligned_hits ho hχ hNd hθ ιc X hunit).labels hχ hθ rfl ha
  refine ⟨f,g,hfg,?_⟩
  filter_upwards [DotsCT.Ink.Settle.select h₂ hl he hw hne, eventually_ge_atTop e] with n hn hne'
  obtain ⟨P,hP,hA⟩:=hr n hne'
  obtain ⟨Y',H,hH,hpaid⟩:=hP.charge_at pk hD hpr hh ho hχ hNd hallow h2 hp hc hm' hc' hu' hu''
    f g hv hf hcost hθ.1 ho'
  obtain ⟨hw',he',π,hπ,hπ',hi⟩:=hn P H (tameLedger α β (tame d) θ η U₀ h₂ n f)
    (tameLedger α β (tame d) θ η U₀ h₂ n g) hA (hpaid h₂).1 (hpaid h₂).2
  let Z' := sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H))
  have hz : Associated (Z'^2) (Z'*Z') := by simpa only [sq] using Associated.refl (Z'*Z')
  exact ⟨P,Y',H,hP,hA,hH,hpaid,Radial.fresh_paid_supply hq hb hM h₂ hz hw' he' hπ hπ' hi⟩

end Pulse
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Pulse.FreshInvoice
#print axioms DotsLift.CrossPrime.Triad.Pulse.fresh_invoice
end
