import ReciprocalSums.ModularForms.CrossHSail
import ReciprocalSums.LevelStructures.CrossKDMeter
import ReciprocalSums.LevelStructures.CrossKAQuay

/-! The same measured family with its actual high and low labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
local notation "A₂" => PadicAlgCl 2
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (coords Measured)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical (dial way)
open ReciprocalSums.DescentCohomology.Braid (roll)
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→ReciprocalSums.DescentCohomology.Ink.I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:ReciprocalSums.DescentCohomology.Ink.I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α₁:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tate.U (n+1)} {γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G₂}

variable {sm:RadicalFrame α β}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂)} {C:ReciprocalSums.DescentCohomology.Ink.I (height r)→O}
variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}
theorem Sail.re_meter (pk:Packet α β)
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (hn:0<n) (ht:Continuous θ) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i))
    (hdial:Dialed χ b₀ θ u c₀)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hα:(α:k₂)≠0) (hm:(β:k₂)≠0) (hl:(α:k₂)≠(β:k₂))
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g)
    (rev:Bool) :
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  let t:=branchMap hs b₀ ((shave (n+1)).comp b)
  let p:=fun i=>branchMap hs b₀ (η i)
  ∃(B:∀i,ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)) (ζ:A₂)
    (α₁:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tate.U (n+1)) (γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
    IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α₁ γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
    (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) (B i)) ∧
    ∃C₀:ℕ,∀e:ℕ,∀ᶠ i in U₀,
      Triad.Duo.Physical.Marks L₀ hα hm hl (dial L₀ hj) (L₀.unbeam u j (height (r₀ i))) (B i ∘ way rev _)
        ((way rev _) ∘ coords t (p i)) e C₀ γ ζ f (v' (height (r₀ i))) Z
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical.entry rev P₀)))):=by
  intro b t p'
  obtain ⟨B,ζ,α₁,γ,f,v',hζ,mark,hf,hfix,hv,hfed,hd⟩:=h
  obtain ⟨k,hk,hp,ρ,he,hb⟩:=hdial
  have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp ht
  have he':Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ hCb he hb hζ
  have hp':∀ᶠ i in U₀,IsLocallyConstant (p' i) ∧ (∀σ∈inertia,p' i σ=1):=by
    filter_upwards [hfed,hr] with i hi hi'
    exact hi.clock hi'
  exact ⟨B,ζ,α₁,γ,f,v',hζ,mark,hf,hfix,hv,hfed,
    Triad.Duo.Physical.meter L₀ hj φ hφ hα hm hl rev sm he' mark hn hζ hf hfix hv hZ pk hh hp' hd⟩


theorem Sail.true_marks (pk:Packet α β)
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (hn:0<n) (ht:Continuous θ) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i))
    (hdial:Dialed χ b₀ θ u c₀)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g):
    ∃(ζ:A₂) (α₁:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tate.U (n+1)) (γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
    IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α₁ γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
    ∃C₀:ℕ,∀e:ℕ,∀ᶠ i in U₀,
    ∃P D':Address n (height (r₀ i))→Geom α β,
      (∀j,(2:ℕ)^e • D' j=P j) ∧
      (∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+roll θ (r₀ i) (η i) u n g)) ∧
      Triad.Duo.Physical.Marks L₀ (ReciprocalSums.EllipticCurves.place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hα) (ReciprocalSums.EllipticCurves.place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm) ((ReciprocalSums.EllipticCurves.placeMap ReciprocalSums.EllipticCurves.Tower.Binary.dyad).injective.ne hl) (dial L₀ hj)
        (L₀.unbeam u j (height (r₀ i))) (fun j=>branchAt α β b₀ (P (-j)))
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        e C₀ γ ζ f (v' (height (r₀ i))) Z
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))):=by
  obtain ⟨B,ζ,α₁,γ,f,v',hζ,hmark₀,hf,hfix,hv,hfed,C₀,hmarks⟩:=
    h.re_meter pk hn ht hh hr hdial hZ (ReciprocalSums.EllipticCurves.place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hα) (ReciprocalSums.EllipticCurves.place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm) ((ReciprocalSums.EllipticCurves.placeMap ReciprocalSums.EllipticCurves.Tower.Binary.dyad).injective.ne hl)
      L₀ hj φ hφ true
  refine ⟨ζ,α₁,γ,f,v',hζ,hmark₀,hf,hfix,hv,C₀,?_⟩
  intro e
  filter_upwards [hfed,hmarks e] with i hfed' hmark
  obtain ⟨_,_,_,_,_,_,P,D',hD,hP,hB⟩:=hfed'.actual e
  rw [hB] at hmark
  exact ⟨P,D',hD,hP,hmark⟩
end Pulse
end ReciprocalSums.CrossPrime.Triad

end
