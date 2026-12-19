import ReciprocalSums.PrincipalSeries.Start
import ReciprocalSums.PrincipalSeries.Mint

/- The high lens is chosen before the thickness is known. The post-discount
low lens is selected from the SAME tail; no freestanding packet is postulated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2


open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
open ReciprocalSums.DescentCohomology.Shore ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.Inert ReciprocalSums.Shear ReciprocalSums.WeilPairing
open ReciprocalSums.DescentCohomology.Bank
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "DX" => ℕ × ℕ
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n}  {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower

open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}
    {F₁ F₂:cutField χ→+*k₂} {a₀ b₂:GI}
variable {δ₀:ℕ→cutGroup χ}
theorem Sail.solder_exact
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (A:Anchor χ ρ₁) (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁)
    (ha:Aligned ι F₁ a₀) (hb:Aligned ι F₂ b₂) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hθ:Visible (cutGroup χ) S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hψ:∀ᶠ i in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ i) a ∧ Signed (r₀ i) a (φ₁ i)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ i y=η i z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z) (hm:m≠0) (hl:m≠1)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g) :
    ∃(B:∀i,Address n (height (r₀ i))→Geom (m:k₂)) (loc:G₂→cutGroup χ),
    (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D ((ReciprocalSums.OnePlace.scale u.val).comp θ)
          (E₀ i) (η i) (Y₀ i) (B i)) ∧
    (∀σ,A.pull (loc σ).val=resGal F₂ σ) ∧
    (∀e:ℕ,∀ᶠ i in U₀,
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e (L₀.unbeam u j (height (r₀ i))) ∧
      (dial L₀ hj).Priced (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
        (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        (fun j=>B i (-j)) (L₀.unbeam u j (height (r₀ i)))
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) (n+1) e) ∧
    ∀e:ℕ,∀ᶠ i in U₀,
      let μ := fun x:cutGroup χ => ReciprocalSums.DescentCohomology.Radial.phase (L₀.raised j) (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ₁ T (r₀ i)))
        (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ i).comp ρ₁)) (A.pull x.val)
      ∃g:cutGroup χ→L₀.space j→+Geom m,
        (∀t, Loc (fun x => g x t)) ∧ (∀x t,(2:ℕ)^e • g x t=0) ∧
        (∀x y t,g (x*y) t=g x t+act m x.val (g y (μ x*t))) ∧
        PricedAt (n+1) e (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) loc μ g ∧
        Dossier χ (dial L₀ hj) (L₀.unbeam u j (height (r₀ i)))
          (roll θ (r₀ i) (η i) u n) e b₀ b₂ (B i) g := by
  let loc:G₂→cutGroup χ := fun σ =>
    ⟨twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹ σ,return_inside he hb σ⟩
  let b := (ReciprocalSums.OnePlace.scale u.val).comp θ
  let t := branchMap hs b₀ ((shave (n+1)).comp b)
  obtain ⟨B,ζ,α,γ,f,v',hζ,mark,hf,hfix,hv,hfed,hd⟩:=h
  have hpriced : ∀e:ℕ,∀ᶠ i in U₀,
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e (L₀.unbeam u j (height (r₀ i))) ∧
      (dial L₀ hj).Priced (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
        (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        (fun j=>B i (-j)) (L₀.unbeam u j (height (r₀ i)))
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) (n+1) e := by
    intro e
    obtain ⟨k,hk,hp,ρ,he,hb⟩:=hdial
    have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp hθ.1
    have he':ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ hCb he hb hζ
    have hmatch := ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical.price_sheet L₀ hj φ hφ
      (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
      (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
      true sm he' mark hζ hv hZ hd e
    filter_upwards [hmatch,hh.eventually (L₀.turns hj e)] with i hp hperiod
    exact ⟨⟨L₀.unbeam_origin u j _,L₀.unbeam_law u hperiod⟩,hp⟩
  refine ⟨B,loc,hfed,fun σ => hb.at_return A he σ,hpriced,fun e=>?_⟩
  filter_upwards [hfed,hpriced e,hh.eventually (eventually_ge_atTop (n+1)),hψ]
    with i hí hprice hheight hψ'
  obtain ⟨_,_,_,_,_,_,P,D',hD,hP,hB⟩:=hí.actual e
  obtain ⟨hw,hpay⟩:=hprice
  rw [hB] at hpay
  obtain ⟨⟨j₀,he',hη'⟩,hψ''⟩:=hψ'
  obtain ⟨v,_,hv⟩:=signed_to_cut he' hη' hψ''
  have hmv:=roll_motion hθ.1 hv.1 u hheight
  have hanti:=roll_reflects hθ hv u n
  have hg:=cross_gauge he ha hb hF hanti (roll_gauge he ha hbb hs ht' hψ'' u n)
  have hY:=cross_orient hmv hanti (fun h => ha.sign hb hF (hbb.symm.trans h) : χ b₀ ≠ χ b₂) hD hP
  let s:= -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n
  have ht:=hmv.as_hand he hb hg
  have h' (g:G₂) : (-roll θ (r₀ i) (η i) u n)
      (twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹ g) + s g = 0 := by
    change -(roll θ (r₀ i) (η i) u n ∘ twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹) g + s g = 0
    rw [hg,neg_add_cancel]
  have hlocal := pair_place (m:=m) b₂ b₀ D' h'
  have hnear := hY.at_place ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹
  rw [hlocal] at hnear
  let R:Board (m:k₂) s e:=⟨_,fun g j => hnear.apt g (return_inside he hb g) j⟩
  have hR (l) : (2:ℕ)^e • R.val l=branchAt m b₀ (P (-l)) := by
    change (2:ℕ)^e • branchAt m b₀ (D' (-l))=_
    rw [←map_nsmul,hD]
  have heq := fun x:cutGroup χ => roll_actual A ht' hψ'' u hheight L₀ j x.val x.property
  let a := L₀.unbeam u j (height (r₀ i))
  let M := dial L₀ hj
  refine ⟨mirrorLedger M a hY 1,mirrorLedger_near M a hY 1,mirrorLedger_cap M a hY 1,?_,?_,?_⟩
  · intro x y t
    dsimp only
    rw [←heq x]
    exact mirrorLedger_law M a hY hw 1 x y t
  · have hc := price_at M a hY b₂⁻¹ loc (fun _ => rfl) (fun σ => congrFun hg σ)
      R (fun g j=>congrFun (congrFun hlocal g) j) hw ht (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
      (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl) (hpay hw ht R hR)
    exact (congrArg (fun l=>PricedAt (n+1) e _ loc l (mirrorLedger M a hY 1)) (funext heq)).mp hc
  · refine ⟨P,D',hD,hP,hB,fun x t=>?_⟩
    rw [mirrorLedger_apply]
    simp only [one_mul]; rfl

theorem Sail.ignite
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (A:Anchor χ ρ₁) (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁)
    (ha:Aligned ι F₁ a₀) (hb:Aligned ι F₂ b₂) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hθ:Visible (cutGroup χ) S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hψ:∀ᶠ i in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ i) a ∧ Signed (r₀ i) a (φ₁ i)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ i y=η i z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z) (hm:m≠0) (hl:m≠1)
    (hN:p.Prime) (hmod:p%16=7) (hN':7<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hc:Continuous ρ₁) (hρ:Function.Surjective ρ₁)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (ReciprocalSums.DescentCohomology.Geometry.bad m) ⊆ S)
    (hn:3≤n) (hT:Visible (cutField χ).fixingSubgroup S T)
    (hr:Tendsto r₀ U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ₀ j).val ∧
      shave 3 (θ (δ₀ j))=Multiplicative.ofAdd 4)
    (U:ReciprocalSums.TateModule.Axes (Geom m)) (Q:Lens π) (hp:Prime π)
    {C₁:Type} [CommRing C₁] [IsLocalRing C₁]
    (κ:ArithmeticFiber n →+* ResidueField C₁) (hκ:κ π=0)
    (hZ':algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))≠0)
    (ν:ℕ) (hν:ν=multiplicity π (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))))
    (hpaid:∀ᶠ k:ℕ in atTop,∃hk:0<k,
      ∃(ζ:A₂) (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
      IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
      ∀D₀:ℕ,∃C:ℕ,D₀≤C ∧ 1≤C ∧ ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial Q hk) hm hl ι F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ₁ T (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁))
        (outside ρ₁ (r₀ j) S) (Q.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (v' (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(Q.test.natDegree*ν))+c)) ∧
      ∀P D:Address n (height (r₀ j))→Geom m,
        (∀t,(2:ℕ)^(e+1) • D t=P t) →
        (∀g∈cutGroup χ,∀t,act m g (P t)=P (t+roll θ (r₀ j) (η j) u n g)) →
        OddRows A C hm hl a₀ b₀ D ι F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ₁ T (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁))
          (outside ρ₁ (r₀ j) S) (Q.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
          (e+1) (2^(e*(2^n*(Q.test.natDegree*(2*ν)))+c))) :
    let s:=fun j=>ReciprocalSums.DescentCohomology.Artin.project (qθ ρ₁ T (r₀ j))
    let v:=fun j=>ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁)
    let b:=fun j=>roll θ (r₀ j) (η j) u n
    let g₀:=fun j=>realGauge hs b₀ θ (r₀ j) (η j) u n
    let U₁:=twin r₀ U₀
    let d₀:=2^n*Q.test.natDegree
    ∃(H:ℕ) (hH:0<H) (h₀:DX→cutGroup χ)
      (Y:DX→cutGroup χ→Q.space H→+Geom m)
      (B:∀j,Address n (height (r₀ j))→Geom (m:k₂)),
      let M:=dial Q hH
      let a:=fun j=>Q.unbeam u H (height (r₀ j))
      let L:=fun (i:ℕ) (x:cutGroup χ)=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised H) (s i) (v i) (A.pull x.val)
      let t:=AdjoinRoot.mk (Q.raised H) Q.test
      let w:=orientAt U U₁ (h₀*h₀) (register U U₁ (fun j=>j.1+1) Y)
      let μ:=symbol A M.b U₁ (s ∘ Prod.snd) (v ∘ Prod.snd)
      (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D ((ReciprocalSums.OnePlace.scale u.val).comp θ)
          (E₀ i) (η i) (Y₀ i) (B i)) ∧
      h₀*h₀∈strictSet A U₁ F₂ ∧ μ (h₀*h₀)= -1 ∧
      Tracks U₁ (fun j=>j.1+1) (L ∘ Prod.snd) Y ∧
      (∀ᶠ j in (U₁:Filter DX),
        Dossier χ M (a j.2) (b j.2) (j.1+1) b₀ b₂ (B j.2) (Y j)) ∧
      (∀ᶠ i in U₀,¬2∣r₀ i ∧ (∃y:cutGroup χ,Signed (r₀ i) y (η i)) ∧
         ∀g∈cutGroup χ,a i (b i g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised H) (s i) (v i) (A.pull g)) ∧
      ∃(k:ℕ) (hk:0<k) (hle:k≤H) (hw:w∈envelope U U₁ μ {h₀*h₀})
        (Y₀:Submodule O (World χ DX (Q.space H)→V O)),
        (∃(ζ:A₂) (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
          IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v') ∧
        Starts U A (dial Q hk) hm hl ι F₁ F₂ s v S r₀ U₀
          (fun j=>Q.unbeam u k (height (r₀ j))) b g₀ (ν*d₀+(H-k)*d₀) (Q.fall hle) hw Y₀ ∧
        Band U U₁ μ {h₀*h₀} t k d₀ w Y₀ ∧ 2*(H*d₀)<Module.finrank O Y₀+k*d₀ := by
  intro s v b gauge U₁ d₀
  obtain ⟨m₀,hm₀⟩:=eventually_atTop.1 hpaid
  let H:=m₀+ν+1
  have hH:0<H:=by unfold H;omega
  have hbig:ν<H:=by unfold H;omega
  let M:=dial Q hH
  let a:=fun j=>Q.unbeam u H (height (r₀ j))
  let L:=fun (i:ℕ) (x:cutGroup χ)=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised H) (s i) (v i) (A.pull x.val)
  obtain ⟨φ,_,hφ,hker,_⟩:=Q.bounded hH
  let G:=ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀))
  have hcost:=Q.discount_width hp φ hφ hker G hZ'
  change H*d₀ ≤ multiplicity π (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) G)*d₀+imageRank (φ G) ∧ ∀r:ℕ,r≤H→
      (AdjoinRoot.mk (Q.raised H) Q.test)^r * φ G=0→ (H-r)*d₀ ≤ multiplicity π (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) G)*d₀ at hcost
  change ν=multiplicity π (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) G) at hν
  rw [← hν] at hcost
  change H*d₀≤ν*d₀+imageRank (φ G) ∧ ∀r:ℕ,r≤H→
      (AdjoinRoot.mk (Q.raised H) Q.test)^r * φ G=0→ (H-r)*d₀≤ν*d₀ at hcost
  obtain ⟨B,loc,hfed,hloc,hhigh,hY⟩:=
    h.solder_exact A he ha hb hF hbb hθ ht' hh hψ hdial hZ hm hl Q hH φ hφ
  obtain ⟨Y,tr,hd⟩:=tracks_of_dossier U₀ r₀ L
    (P:=fun e j g=>PricedAt (n+1) e (φ G) loc (L j) g ∧
      Dossier χ M (a j) (b j) e b₀ b₂ (B j) g) hY
  have hclock:∀ᶠ i in U₀, ¬2∣r₀ i ∧ (∃y:cutGroup χ,Signed (r₀ i) y (η i)) ∧
      ∀g∈cutGroup χ,a i (b i g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised H) (s i) (v i) (A.pull g):=by
    filter_upwards [hψ,hh.eventually (eventually_ge_atTop (n+1)),
      hr.eventually (eventually_gt_atTop 2)] with i hψ' ht hri
    obtain ⟨⟨a₁,h₁,h₂⟩,h₃⟩:=hψ'
    obtain ⟨y,_,hy⟩:=signed_to_cut h₁ h₂ h₃
    exact ⟨fun hz=>(ne_of_lt hri) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
      (Fact.out:(r₀ i).Prime)).mp hz),⟨y,hy⟩,roll_actual A ht' h₃ u ht Q H⟩
  have hβ:∀ᶠ i in U₀,Motion (cutGroup χ) (b i) ∧ Reflects χ (b i) ∧
      ∀x:cutGroup χ,L i x=a i (b i x.val):=by
    filter_upwards [hclock,hh.eventually (eventually_ge_atTop (n+1))] with i hi ht
    obtain ⟨_,⟨y,hy⟩,hi⟩:=hi
    exact ⟨roll_motion hθ.1 hy.1 u ht,roll_reflects hθ hy u n,fun x=>(hi _ x.property).symm⟩
  obtain ⟨h₀,hι,hμ⟩:=half_witness (L:=s ∘ Prod.snd) (W:=v ∘ Prod.snd)
    (q:=r₀ ∘ (Prod.snd:DX→ℕ)) (η:=fun j:DX=>η j.2)
    A he F₂ (by omega:1≤n) hθ u ((twin_last r₀ U₀).eventually hclock) M.b
  have ht:Tendsto (fun j:DX=>j.1+1) (U₁:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hr)
  have hdeg:0<d₀:=Nat.mul_pos (by positivity) Q.pos
  have hpr:=hd.mono fun _ hi=>hi.1
  have hds:=hd.mono fun _ hi=>hi.2
  refine ⟨H,hH,h₀,Y,B,hfed,hι,hμ,tr,hds,hclock,?_⟩
  let : Algebra O (ResidueField C₁):=(coeffTo κ).toAlgebra
  obtain ⟨q₀,hq₀,_⟩:=Q.same_character hp hH κ hκ
  have hpr':=true_cost (U:=U) (A:=A) (s:=s ∘ Prod.snd) (v:=v ∘ Prod.snd)
    Q hp (coeffTo_injective κ) hq₀ tr ht M.b loc hloc hpr hm hl h₀ hμ hbig hdeg hcost.2
  obtain ⟨hw,hnz,k,hk,hkH,hk₀,hkill,hkw,hdim⟩:=hpr'
  have hmin:m₀≤k:=by unfold H at hk₀;omega
  obtain ⟨hk',ζ,α,γ,f,v',hζ,mark,hf₀,hfix,hx,hgate⟩:=hm₀ k hmin
  obtain ⟨C,hC,h1,hpaid'⟩:=hgate (table_floor χ sm hS)
  have hodd:∀ᶠ i in U₀,Odd (r₀ i):=hclock.mono fun i hi=>
    (Fact.out:(r₀ i).Prime).odd_of_ne_two (by intro h; exact hi.1 (by rw [h]))
  have haxis:=h.physical_axis hθ.1 hh hodd hdial hζ
  let μ:=symbol A M.b U₁ (s ∘ Prod.snd) (v ∘ Prod.snd)
  let δ:O:=(TateImage.limit U₁ (ReciprocalSums.EllipticCurves.TateImage.overCut U χ) (h₀*h₀)+1).det
  have hδ:δ≠0:=by
    intro hdet
    obtain ⟨w,hw',he'⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at he'
    exact hw' (square_kernel U hm hl h₀ w (eq_neg_of_add_eq_zero_left he'))
  have hsyn:=synced (r:=r₀) a b hβ (fun e=>(hhigh e).mono fun _ h=>h.1)
  have hrch:=tr.reaches (U:=U) (lam0:=μ) hr
    (fun _=>near_anchor M.b U₁ _) hsyn M (Q.fall hkH) (Q.fall_surj hkH)
    _ (Q.fall_ker hkH) (h₀*h₀) hμ hkill a (fun j=>Q.unbeam u k (height (r₀ j))) b B
    (fun j=>Q.fall_unbeam hkH u _) hbb (ha.sign hb hF) hβ hds C
  have hcharge:(H-k)*d₀≤ν*d₀:=Nat.mul_le_mul_right _ (by omega)
  have hafter:=refunded A Q ha hF hbb sm hS hB hC h1 hn hk hH hkH he hρ hN hχ hθ hm hl u
    hT ht' hr hh hf hψ hζ mark hx hZ haxis B (φ G) δ hδ hcost.1 hcharge hhigh hrch hpaid'
  obtain ⟨Y',hstart,hband,hlarge⟩:=begin_at (U:=U) (s:=s) (v:=v) (a:=fun i=>Q.unbeam u k (height (r₀ i)))
    (b:=b) (θ₀:=gauge) (ν:=ν) (r:=r₀) (u:=U₀)
    A (dial Q hk) hN hmod hN' hχ he hc hS (fun i=>(Fact.out:(r₀ i).Prime)) hr hk hkH
    M tr loc hloc hpr h₀ hι hμ hcost.1 hafter hw hnz hkill hdim
  exact ⟨k,hk,hkH,hw,Y',⟨ζ,α,γ,f,v',hζ,mark,hf₀,hfix,hx⟩,hstart,hband,hlarge⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
