import ReciprocalSums.ModularForms.CrossHTrueMarks
import ReciprocalSums.Cohomology.CrossMRelease
import ReciprocalSums.ModularForms.CrossHInvoice

/-! Take both bounds with the same prime, level, chart and actual Frobenius labels. -/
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
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.Primary ReciprocalSums.TameSymbols
open ReciprocalSums.RayClassGroups (ExactTame)
open ReciprocalSums.Selmer (Ω)
open ReciprocalSums.CrossPrime.Triad.Radial (BoundedOverflow)
open ReciprocalSums.CrossPrime.Triad.Braid (Crowd OddRows)
open ReciprocalSums.DescentCohomology.Radial (realGauge)
open CM.AxisPair.Pulse (Labelled)
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {F₁ F₂:cutField χ→+*k₂} {a₀:GI} {fr:ℕ→cutGroup χ}
    {f₁ g₁:ℕ→cutGroup χ} {J₁:Model} {l:ℕ} {H₀:ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape}
theorem Sail.spill_joint [∀j:S,Fact j.val.Prime]
    (h:Sail sm hs b₀ X J₁ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ H₀)
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ₁) (pk:Packet α β)
    (hp:p.Prime) (hmod:p%16=7) (hp':7<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hn:3≤n)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁) (hc:Continuous ρ₁) (hρ:Function.Surjective ρ₁)
    (ha:Aligned ι F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hB:ReciprocalSums.ResidualRepresentations.divisors (Triad.Geometry.bad α β) ⊆ S)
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
    (hdial:Dialed χ b₀ θ u c₀) (hZ:Triad.NormalLog (α:=α) (β:=β) Z)
    (hlb:Labelled χ S f₁ g₁)
    (hfull:BoundedOverflow l α β S ρ₁ T r₀ φ₁ F₂ U₀ n
      (tameLedger α β S θ η U₀ (two_mem two_adic_irreducible) n f₁ *
        sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))
      (tameLedger α β S θ η U₀ (two_mem two_adic_irreducible) n g₁ *
        sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))):
    let h₂:=two_mem two_adic_irreducible
    ∃π:ArithmeticFiber n,Prime π ∧ (Ideal.span {π}).height=1 ∧ Nonempty (Lens π) ∧
      ∀L₀:Lens π,L₀.test.natDegree ≤ l ∧
      ∀ᶠ k:ℕ in atTop,∃hk:0<k,
      ∃(ζ:A₂) (α₁:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tate.U (n+1)) (γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
      IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α₁ γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
      ∀D₀:ℕ,∃C:ℕ,D₀≤C ∧ 1≤C ∧ ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial L₀ hk) hα hm hl ι F₁ F₂ (Triad.Artin.project (Triad.Geometry.qθ ρ₁ T (r₀ j))) (Triad.Artin.project ((φ₁ j).comp ρ₁))
        (ReciprocalSums.ResidualRepresentations.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (v' (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(L₀.test.natDegree*multiplicity π
          (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀)))))+c)) ∧
      ∀P' D':ReciprocalSums.DescentCohomology.Pass.Lens.Address n (height (r₀ j))→Geom α β,
      (∀i,(2:ℕ)^(e+1) • D' i=P' i) →
      (∀g∈cutGroup χ,∀i,G5.CTSk.act (stable α β) g (P' i)=P' (i+roll θ (r₀ j) (η j) u n g)) →
      OddRows A C hα hm hl a₀ b₀ D' ι F₂ (Triad.Artin.project (Triad.Geometry.qθ ρ₁ T (r₀ j))) (Triad.Artin.project ((φ₁ j).comp ρ₁))
        (ReciprocalSums.ResidualRepresentations.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (e+1) (2^(e*(2^n*(L₀.test.natDegree*(2*multiplicity π
          (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))))))+c)):=by
  let h₂:=two_mem two_adic_irreducible
  let Y:Bool→ArithmeticFiber n:=fun t=>
    tameLedger α β S θ η U₀ h₂ n (if t then g₁ else f₁) *
    sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))
  let U:Bool→PowerSeries (Store n):=fun _=>ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow H₀))
  have hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,tameLedger α β S θ η U₀ h₂ n (if t then g₁ else f₁)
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
  obtain ⟨ζ,α₁,γ,f,v',hζ,hmark₀,hf,hfix,hv,C₀,hmark⟩:=
    h.true_marks pk (by omega) hθ.1 hh (hfrob.mono fun _ ht=>ht.1) hdial hZ hα hm hl L₀ hk ψ hψ
  refine ⟨hk,ζ,α₁,γ,f,v',hζ,hmark₀,hf,hfix,hv,?_⟩
  have hleft:=Triad.Braid.passage A (dial L₀ hk) hp hmod hp' hχ hα hm hl hn hk he hc hρ ha hF hbb hs sm
    hB hS hθ hT ht' hr hh (hfrob.mono fun _ ht=>ht.2) hj u hπ ψ hψ h0 hlb Y U hY hd hS' hmark
  intro D₀
  obtain ⟨C,hCD,hC1,hright⟩:=Triad.Braid.odd_passage A hp hmod hp' hχ hα hm hl hn hk he hc hρ hbb sm
    hB hS hθ hT ht' hr hh (hfrob.mono fun _ ht=>ht.2) hj u hπ ψ hψ h0 hlb Y U hY hd hS'
    (fun e=>(hmark e).mono fun j h'=>by
      obtain ⟨P,D,hD,hP,hM⟩:=h'
      obtain ⟨hwave,_⟩:=hM
      exact hwave) D₀
  refine ⟨C,hCD,hC1,?_⟩
  intro c
  filter_upwards [hleft c,hright c] with e h₁ h₂'
  filter_upwards [h₁,h₂'] with j hC hO
  refine ⟨hC,?_⟩
  intro R D hD hR
  rw [two_mul]
  exact hO R D hD hR
end Pulse
end ReciprocalSums.CrossPrime.Triad

end
