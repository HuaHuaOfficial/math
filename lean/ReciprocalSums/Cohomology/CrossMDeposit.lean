import ReciprocalSums.Cohomology.CrossMHarbour
import ReciprocalSums.Cohomology.CrossMExactAt
import ReciprocalSums.LevelStructures.CrossKAQuay
import ReciprocalSums.LevelStructures.CrossKDMeter
import ReciprocalSums.PrincipalSeries.Steady

/-! A single choice of local chart gives the prices for all powers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts Ω)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.RayClassGroups (Signed)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (unbeam tape_unbeam branch_join)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open ReciprocalSums.Frobenius (ZI)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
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
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (ReciprocalSums.RayClassGroups.height r))→Prop}
    {ξ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)} {Y:ReciprocalSums.DescentCohomology.Ink.I (ReciprocalSums.RayClassGroups.height r)→Geom (α:k₂) (β:k₂)} {C:ReciprocalSums.DescentCohomology.Ink.I (ReciprocalSums.RayClassGroups.height r)→O}

open ReciprocalSums.EllipticCurves (placeMap place_ne_zero)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Measured)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical (dial)
open ReciprocalSums.DescentCohomology.Braid (roll roll_motion roll_reflects roll_gauge roll_actual return_inside signed_to_cut)
open ReciprocalSums.CrossPrime.Triad.Braid
open CM.AxisPair.Pulse (Dialed)
open ReciprocalSums.RayClassGroups (ExactTame)
open ReciprocalSums.Selmer (resGal)

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (ReciprocalSums.RayClassGroups.height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height (r₀ i))} {c₁:∀i,ReciprocalSums.DescentCohomology.Ink.I (ReciprocalSums.RayClassGroups.height (r₀ i))→O}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (ReciprocalSums.RayClassGroups.height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower

theorem Sail.true_price
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (ht:Continuous θ) (hh:Tendsto (fun i=>ReciprocalSums.RayClassGroups.height (r₀ i)) U₀ atTop)
    (hdial:Dialed χ b₀ θ u c₀)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g):
    ∀e:ℕ,∀ᶠ i in U₀,
    ∃P D':Address n (ReciprocalSums.RayClassGroups.height (r₀ i))→Geom α β,
      (∀j,(2:ℕ)^e • D' j=P j) ∧
      (∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+roll θ (r₀ i) (η i) u n g)) ∧
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e (L₀.unbeam u j (ReciprocalSums.RayClassGroups.height (r₀ i))) ∧
      Duo.Dial.Priced (dial L₀ hj) (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hα) (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
        ((placeMap ReciprocalSums.EllipticCurves.Tower.Binary.dyad).injective.ne hl)
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        (fun j=>branchAt α β b₀ (P (-j))) (L₀.unbeam u j (ReciprocalSums.RayClassGroups.height (r₀ i)))
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) (n+1) e:=by
  intro e
  let b := (ReciprocalSums.OnePlace.scale u.val).comp θ
  let t := branchMap hs b₀ ((shave (n+1)).comp b)
  obtain ⟨B,ζ,α₁,γ,f,v',hζ,mark,hf,hfix,hv,hfed,hd⟩:=h
  obtain ⟨k,hk,hp,ρ,he,hb⟩:=hdial
  have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp ht
  have he':Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ hCb he hb hζ
  have hpriced := Duo.Physical.price_sheet L₀ hj φ hφ
    (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hα) (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
    ((placeMap ReciprocalSums.EllipticCurves.Tower.Binary.dyad).injective.ne hl)
    true sm he' mark hζ hv hZ ss hd e
  filter_upwards [hfed,hpriced,hh.eventually (L₀.turns hj e)] with i hfed' hprice hperiod
  obtain ⟨_,_,_,_,_,_,P,D',hD,hP,hB⟩:=hfed'.actual e
  rw [hB] at hprice
  exact ⟨P,D',hD,hP,⟨L₀.unbeam_origin u j _,L₀.unbeam_law u hperiod⟩,hprice⟩


open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀i,(cutField χ).fixingSubgroup→*Digit (ReciprocalSums.RayClassGroups.height (r₀ i))}
    {F₁ F₂:cutField χ→+*k₂} {a₀ b₂:GI}

theorem Sail.deposit
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ₁) (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁)
    (ha:Aligned ι F₁ a₀) (hb:Aligned ι F₂ b₂) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hθ:Visible (cutGroup χ) S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hh:Tendsto (fun i=>ReciprocalSums.RayClassGroups.height (r₀ i)) U₀ atTop)
    (hψ:∀ᶠ i in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ i) a ∧ Signed (r₀ i) a (φ₁ i)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ i y=η i z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g) :
    ∃loc:G₂→cutGroup χ,(∀σ,A.pull (loc σ).val=resGal F₂ σ) ∧
    ∀e:ℕ,∀ᶠ i in U₀,
      let μ := fun x:cutGroup χ => ReciprocalSums.DescentCohomology.Radial.phase (L₀.raised j) (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ₁ T (r₀ i)))
        (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ i).comp ρ₁)) (A.pull x.val)
      ∃g:cutGroup χ→L₀.space j→+Geom α β,
        (∀t, Loc (fun x => g x t)) ∧ (∀x t,(2:ℕ)^e • g x t=0) ∧
        (∀x y t,g (x*y) t=g x t+G5.CTSk.act (stable α β) x.val (g y (μ x*t))) ∧
        PricedAt (n+1) e (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) loc μ g := by
  let loc:G₂→cutGroup χ := fun σ =>
    ⟨twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹ σ,return_inside he hb σ⟩
  refine ⟨loc,fun σ => hb.at_return A he σ,fun e => ?_⟩
  filter_upwards [h.true_price hθ.1 hh hdial hZ ss hα hm hl L₀ hj φ hφ e,
    hh.eventually (eventually_ge_atTop (n+1)),hψ] with i hprice hheight hψ'
  obtain ⟨P,D',hD,hP,hw,hd⟩:=hprice
  obtain ⟨⟨j₀,he',hη'⟩,hψ''⟩:=hψ'
  obtain ⟨v,_,hv⟩:=signed_to_cut he' hη' hψ''
  obtain ⟨Y,hY,ht,hg,R,hR,hlocal⟩:=same_table he ha hb hF hbb
    (roll_motion hθ.1 hv.1 u hheight) (roll_reflects hθ hv u n)
    (roll_gauge he ha hbb hs ht' hψ'' u n) hD hP
  have heq := fun x:cutGroup χ => roll_actual A ht' hψ'' u hheight L₀ j x.val x.property
  let a := L₀.unbeam u j (ReciprocalSums.RayClassGroups.height (r₀ i))
  let M := dial L₀ hj
  refine ⟨mirrorLedger M a hY 1,mirrorLedger_near M a hY 1,mirrorLedger_cap M a hY 1,?_,?_⟩
  · intro x y t
    dsimp only
    rw [←heq x]
    exact mirrorLedger_law M a hY hw 1 x y t
  · have hc := price_at M a hY b₂⁻¹ loc (fun _ => rfl) (fun σ => congrFun hg σ)
      R hlocal hw ht (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hα) (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
      ((placeMap ReciprocalSums.EllipticCurves.Tower.Binary.dyad).injective.ne hl) (hd hw ht R hR)
    exact (congrArg (fun l=>PricedAt (n+1) e _ loc l (mirrorLedger M a hY 1)) (funext heq)).mp hc


end Pulse
end ReciprocalSums.CrossPrime.Triad
