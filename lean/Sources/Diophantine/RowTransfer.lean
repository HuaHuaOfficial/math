import DotsLoomRelease

/-! Both signs use the actual reversed row. Only its true branch enters
hchart; the false branch is also chosen to charge the reversed rank. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing AstraSelmer G5.AstraFrob DotsCurve.Derivative
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors DotsCurve.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries G5.AstraOnePlace
open G5.AstraTate (J_matrix)
open QSeries.Quay QSeries.Jet DotsCurve.Good DotsCurve.TateImage
open AstraQuadraticOrder Facing NumberField

open DotsCT.LocalTwo DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open DotsCT.Ink DotsCurve.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open AstraRay PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:DotsCT.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open DotsCurve.Tower.Binary.Duo DotsCurve.Tower.Binary.Duo.Physical DotsCT.Pass
open DotsCT.Movement DotsCT.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open DotsCT.Braid DotsCT.Pass.Lens DotsCurve.Tower
open DotsCurve.Tower.Binary.Port (align Aligned Anchor)
open DotsCT.Limit DotsCT.Repair DotsCT.Radial DotsCT.Geometry
open AstraResidual G5.AstraPrimary DotsCurve.Tower IsLocalRing AstraTame
open DotsCT.Tame DotsCT.First
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*G5.AstraOnePlace.Dyadic}
    {φ₁:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {F₁ F₂:cutField χ→+*k₂} {a₀:GI} {fr:ℕ→cutGroup χ}
    {f₁ g₁:ℕ→cutGroup χ} {J₁:Model} {l:ℕ} {H₀:I (n+1)→DotsCT.Ink.Tape}


theorem Sail.spill_paid [∀j:S,Fact j.val.Prime]
    (h:Sail sm hs b₀ X J₁ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ H₀)
    (A:Anchor χ ρ₁)
    (hp:p.Prime) (hmod:p%16=7) (hp':7<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hn:3≤n)
    (he:AstraRay.Intertwines ι ρ₁) (hc:Continuous ρ₁) (hρ:Function.Surjective ρ₁)
    (ha:Aligned ι F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hB:divisors (DotsCT.Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hθ:Visible (cutGroup χ) S θ) (hT:Visible (cutField χ).fixingSubgroup S T)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hfrob:∀ᶠ j in U₀,Odd (r₀ j) ∧ AbsoluteFrob (r₀ j) (fr j).val ∧
      shave 3 (θ (fr j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ₁ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ j y=η j z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z)
    (hlb:Labelled χ S f₁ g₁)
    (hfull:BoundedOverflow l m S ρ₁ T r₀ φ₁ F₂ U₀ n
      (tameLedger m S θ η U₀ (two_mem two_adic_irreducible) n f₁ *
        sampleAt (two_mem two_adic_irreducible) n (DotsCT.Ink.stamp (flippedRow H₀)))
      (tameLedger m S θ η U₀ (two_mem two_adic_irreducible) n g₁ *
        sampleAt (two_mem two_adic_irreducible) n (DotsCT.Ink.stamp (flippedRow H₀)))):
    let h₂:=two_mem two_adic_irreducible
    ∃π:ArithmeticFiber n,Prime π ∧ (Ideal.span {π}).height=1 ∧ Nonempty (Lens π) ∧
      ∀L₀:Lens π,L₀.test.natDegree ≤ l ∧
      ∀ᶠ k:ℕ in atTop,∃hk:0<k,
      ∃(ζ:A₂) (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
      IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
      ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial L₀ hk) hm hl ι F₁ F₂ (DotsCT.Artin.project (DotsCT.Geometry.qθ ρ₁ T (r₀ j))) (DotsCT.Artin.project ((φ₁ j).comp ρ₁))
        (AstraResidual.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (v' (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(L₀.test.natDegree*multiplicity π
          (sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H₀)))))+c)):=by
  let h₂:=two_mem two_adic_irreducible
  let Y:Bool→ArithmeticFiber n:=fun t=>
    tameLedger m S θ η U₀ h₂ n (if t then g₁ else f₁) *
    sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow H₀))
  let U:Bool→PowerSeries (Store n):=fun _=>DotsCT.Movement.wheel n (DotsCT.Ink.stamp (flippedRow H₀))
  have hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,tameLedger m S θ η U₀ h₂ n (if t then g₁ else f₁)
      *algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)∣Y t:=by
    intro ht t
    exact dvd_refl (Y t)
  obtain ⟨hy,hz,π,hπ,h₁,hL,hQ⟩:=hfull
  have hY:∀t,Y t≠0:=by intro t;cases t;exact hy;exact hz
  refine ⟨π,hπ,h₁,hL,fun L₀=>?_⟩
  obtain ⟨_,hdeg,_,_,hSupply⟩:=hQ L₀
  refine ⟨hdeg,?_⟩
  filter_upwards [hSupply,eventually_gt_atTop 0] with k hS' hk
  obtain ⟨ψ,_,hψ,h0,_⟩:=L₀.bounded hk
  obtain ⟨ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,C₀,hmark⟩:=
    h.true_marks (by omega) hθ.1 hh (hfrob.mono fun _ ht=>ht.1) hdial hZ hm hl L₀ hk ψ hψ
  refine ⟨hk,ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,?_⟩
  exact DotsCT.Braid.passage A (dial L₀ hk) hp hmod hp' hχ hm hl hn hk he hc hρ ha hF hbb hs sm
    hB hS hθ hT ht' hr hh (hfrob.mono fun _ ht=>ht.2) hj u hπ ψ hψ h0 hlb Y U hY hd hS' hmark

#print axioms Sail.spill_paid
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end