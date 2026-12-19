import ReciprocalSums.Cohomology.CrossMHarbour
import ReciprocalSums.PrincipalSeries.Dials
import ReciprocalSums.Cohomology.CrossMFall

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.CrossPrime.Triad.Pulse
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse (Dialed)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.EllipticCurves.TateImage NumberField ReciprocalSums.RayClassGroups Filter
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink (I Tape)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement
open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.Inert ReciprocalSums.Shear ReciprocalSums.WeilPairing
open ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Tame
open scoped Classical nonZeroDivisors Topology ReciprocalSums.DescentCohomology.Bank
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
variable {N p q n : ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {α β : ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {sm:RadicalFrame α β}
    {z:ClassGroup (𝓞 W)→O} {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {b₀:GI} {Z:ReciprocalSums.CrossPrime.Triad.Points (α:K₂) (β:K₂)→+K₂}
    {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ} {ζ:A₂} {c₀:Oˣ}
    {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→ReciprocalSums.CrossPrime.Triad.Geom (α:k₂) (β:k₂)}
    {P₀:ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape} {π:ArithmeticFiber n}
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}
    {F₁ F₂:cutField χ→+*k₂} {a₀ b₂:GI}
variable {δ₀:ℕ→cutGroup χ}

theorem Sail.stage
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁)
    (ha:Aligned ι F₁ a₀) (hb:Aligned ι F₂ b₂) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hθ:Visible (cutGroup χ) S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hr:Tendsto r₀ U₀ atTop)
    (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ₀ j).val ∧
      shave 3 (θ (δ₀ j))=Multiplicative.ofAdd 4)
    (hψ:∀ᶠ i in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ i) a ∧ Signed (r₀ i) a (φ₁ i)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ i y=η i z)
    (hdial:Dialed χ b₀ θ u c₀)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (Q:Lens π) (H:ℕ) {N':ℕ} (hN:0<N') :
    ∀ᶠ i in U₀,
      let b:=roll θ (r₀ i) (η i) u n
      let s:=ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n
      Fact (r₀ i).Prime ∧ ¬r₀ i∣2 ∧ ¬r₀ i∣N' ∧
      (∃g t:cutGroup χ, AbsoluteFrob (r₀ i) g.val ∧ shave 3 (θ g)=Multiplicative.ofAdd 4 ∧
        AtInertia (r₀ i) t.val ∧ Signed (r₀ i) t (η i)) ∧
      Hand s ∧ b ∘ twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad a₀⁻¹ = s ∧
      ∀d:GI, d=a₀ ∨ d=b₂ →
        (∀g:G₂,twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad d⁻¹ g∈cutGroup χ) ∧
        ∃k:Address n (height (r₀ i)),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Axis
          (b ∘ twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad d⁻¹) k ζ ∧ k+k=0 ∧
          Q.unbeam u H (height (r₀ i)) k= -1 := by
  have ho:∀ᶠ i in U₀,Odd (r₀ i):=by
    filter_upwards [hr.eventually (eventually_gt_atTop 2)] with i hi
    exact (Fact.out:(r₀ i).Prime).odd_of_ne_two (ne_of_gt hi)
  filter_upwards [hr.eventually (eventually_gt_atTop 2),hr.eventually (eventually_gt_atTop N'),
    hψ,hf,h.physical_axis hθ.1 hh ho hdial hζ] with i h₂ hN' hψ' hf' haxis
  obtain ⟨⟨t,hex,hη⟩,heq⟩:=hψ'
  obtain ⟨v,hv,hsig⟩:=signed_to_cut hex hη heq
  have hanti:=roll_reflects hθ hsig u n
  have hg:=roll_gauge he ha hbb hs ht' heq u n
  have hg':=cross_gauge he ha hb hF hanti hg
  refine ⟨inferInstance,Nat.not_dvd_of_pos_of_lt (by decide) h₂,
    Nat.not_dvd_of_pos_of_lt hN hN',⟨δ₀ i,v,hf'.1,hf'.2,hv,hsig⟩,haxis.toHand,hg,?_⟩
  rintro d (rfl|rfl)
  · refine ⟨return_inside he ha,halfAddress n _,?_,half_twice n _,Q.unbeam_mid u H _⟩
    exact Eq.mpr (congrArg (fun y:G₂→Address n (height (r₀ i)) =>
      Axis y (halfAddress n (height (r₀ i))) ζ) hg) haxis
  · refine ⟨return_inside he hb,halfAddress n _,?_,half_twice n _,Q.unbeam_mid u H _⟩
    exact Eq.mpr (congrArg (fun y:G₂→Address n (height (r₀ i)) =>
      Axis y (halfAddress n (height (r₀ i))) ζ) hg') (haxis.minus (half_twice n _))

end ReciprocalSums.CrossPrime.Triad.Pulse
end
