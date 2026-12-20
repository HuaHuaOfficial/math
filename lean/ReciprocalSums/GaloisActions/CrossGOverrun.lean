import ReciprocalSums.GaloisActions.CrossGSuccessor
import ReciprocalSums.Cohomology.CrossMRowFibre

/-! The detector is invoked once.  Its maximality clause is spent on the
very same successor as the level transition; since the kernel is retained
the read height exceeds the *new* width times the physical degree. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Shore.Compare
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open ReciprocalSums.DescentCohomology.Shore (allPlaces plusOne squareList LineRecord)
open scoped Classical Topology
local notation "O" => ℤ_[2]

variable {α β:ℚ} {χ:Quad ℚ} {I:Type} {J:I→Type} [∀i,Fintype (J i)] {a:I→ℕ} {U:Axes (Geom α β)}
    {u:Ultrafilter I} {X Y:∀i,J i→Geom α β}
    {R:Type} [CommRing R] [Algebra O R]
    {L:I→cutGroup χ→R} {lam0:(I→cutGroup χ)→R}
    {g j h:I→cutGroup χ} {z z':I→cutGroup χ→R→+Geom α β}

open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower.Binary.Duo
local notation "A₂" => PadicAlgCl 2

open ReciprocalSums.OnePlace Triad.Weave Module
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.DescentCohomology.Bank
open Triad.OddBound ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open scoped ReciprocalSums.DescentCohomology.Bank

section Next
variable {n k r d p:ℕ} {π:ArithmeticFiber n} (Q:Lens π)
    {κ:Type} [Field κ] [Algebra O κ] {q₀:Q.space k →ₐ[O] κ}
    {l:(I→cutGroup χ)→Q.space k}
    {ι H:Type} [Fintype ι] [Fintype H] [∀i,AddCommGroup (J i)]
    {A:∀i,J i→Q.space k} {b:∀i,Γ ℚ→J i} {Z:∀i,Γ ℚ→J i→Geom α β}
    {v:H→I→Derivative.Place χ}
    {X₀:I→cutGroup χ→Q.space k→+Geom α β} {χ₀:I→cutGroup χ}
    {τ:Γ ℚ} {q:I→ℕ} {ζ:A₂} {Y₀ strict:Submodule O (LineRecord χ I (Q.space k))}
    (D:Dial ι (Q.space k))


theorem overrun (hp:Prime π) (hi:Function.Injective (algebraMap O κ)) (hQ:ReciprocalSums.DescentCohomology.Shore.SoleFibre q₀)
    (hd:0<2^n*Q.test.natDegree)
    (U:Axes (Geom α β)) (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Tendsto a (u:Filter I) atTop)
    (hA:∀ᶠ i in (u:Filter I),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (a i) (A i))
    (hlam:∀y:I→cutGroup χ,Near u (fun i=>clockAt A b i (y i)) (l y))
    (hh:l (h*h)= -1) (h₁:l 1=1)
    (hch:Challenge U u l {h*h} (AdjoinRoot.mk (Q.raised k) Q.test) k
       (2^n*Q.test.natDegree) τ p
       (lawfulRows U D u a A b q ζ l (h*h) (AdjoinRoot.mk (Q.raised k) Q.test)
         d strict (Live U τ p u a q b ζ))) :
    ∃(H:Type) (_:Fintype H) (v:H→I→Derivative.Place χ) (x:I→Derivative.Place χ)
       (Z Z':∀i,Γ ℚ→J i→Geom α β) (X₀ X₁:I→cutGroup χ→Q.space k→+Geom α β)
       (r s:ℕ) (Y₀:Submodule O (LineRecord χ I (Q.space k))),
      let g:=atSquare χ (fun i=>(x i).frob)
      let j:=fun i=>(x i).inertia⁻¹
      let D₀:=2^n*Q.test.natDegree
      let t:=AdjoinRoot.mk (Q.raised k) Q.test
      let w:=orientAt U u (h*h) (register U u a X₀)
      let w':=orientAt U u (h*h) (register U u a X₁)
      let V:=plusOne v x
      d ≤ r ∧ r ≤ s ∧ s ≤ k ∧ 0 < s ∧
      Live U τ p u a q b ζ H v Z ∧ Live U τ p u a q b ζ (Option H) V Z' ∧
      (∀ᶠ i in (u:Filter I),Triad.Panel.Link U (a i) (x i) (Z i) (Z' i)) ∧
      CMRow U D u a A b q ζ l (h*h) t r (allPlaces v) Z X₀ ∧
      ∃hc':CMRow U D u a A b q ζ l (h*h) t s (allPlaces V) Z' X₁,
        Band U u l {h*h} t r D₀ w Y₀ ∧
        Y₀ ≤ strict ⊔ cmSpace U D u a A b q ζ l (h*h) t r (allPlaces v) ∧
        (∀f∈Y₀,∀g'∈squareList v,∀c:Q.space k,f (g',c)=0) ∧
        (∀g'∈squareList V,∀c,w' (g',c)=0) ∧
        r*D₀ ≤ finrank O (LinearMap.range ((ReciprocalSums.DescentCohomology.Shore.readAt j).comp (translates hc'.inside))) ∧
        s*D₀<finrank O (Y₀.map (ReciprocalSums.DescentCohomology.Shore.readAt g)):=by
  obtain ⟨r,w,Y₀,hk,hband,had,_,hProbe⟩:=hch
  obtain ⟨hr,H,hH,v,Z,X₀,hper,hc,rfl,hzero,hy⟩:=had
  obtain ⟨B,hB⟩:=extend Q D hp hi hQ hd U hα hm hl ha hA hlam hh h₁ hr hper hc hzero hy hband
  obtain ⟨ℓ,γ,ha₀,_,hdet,_,hmax⟩:=hProbe a ha B
  obtain ⟨σ,Z',X₁,s,hs,hsk,hrs,hnew,_,he,hc',hband',hlaw,_,hz,_,hcore,hread,hmap,_⟩:=
    hB ℓ γ ha₀ hdet
  have hwin:=hmax s _ _ hsk hband' hlaw (fun i=>(σ i)⁻¹) hcore hmap
  exact ⟨H,hH,v,fun i=>⟨ℓ i,σ i,γ i⟩,Z,Z',X₀,X₁,r,s,Y₀,
    hr,hrs,hsk,hs,hper,hnew,he,hc,hc',hband,hy,hzero,hz,hread,hwin⟩

variable {s:ℕ} {ι':Type} [Fintype ι'] {old:I→Finset ℕ}
    {Z':∀i,Γ ℚ→J i→Geom α β} {X₁:I→cutGroup χ→Q.space k→+Geom α β}

variable {τ₀ a₀ b₂:GI} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {u₀:Oˣ}

theorem refute (N:Dial ι' (Q.space s)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (U:Axes (Geom α β)) (τ:Γ ℚ) (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ)
    (d₁:Triad.Base α β U χ τ₀) (hθ:Visible (cutGroup χ) S θ)
    (hgood:∀l:ℕ,∀[Fact l.Prime],l≠2→l∉S→¬l∣Triad.Geometry.bad α β)
    (ht:∀x,twistedRes dyad b₂⁻¹ x∈cutGroup χ) (hne:χ a₀⁻¹≠χ b₂⁻¹)
    (ha:Tendsto a (u:Filter I) atTop)
    (hlam:∀y:I→cutGroup χ,Near u (fun i=>clockAt A b i (y i)) (l y))
    (hL:∀ᶠ i in (u:Filter I), Loc (clockAt (χ:=χ) A b i) ∧
      ∀x y:cutGroup χ,(2:Q.space k)^a i ∣
        clockAt A b i (x*y)-clockAt A b i x*clockAt A b i y)
    (hh:l (h*h)= -1) (hr:r ≤ s) (hs:s ≤ k) (hD:0<Q.test.natDegree)
    (Y₀:Submodule O (LineRecord χ I (Q.space k))) (g j:I→cutGroup χ)
    (hc':CMRow U D u a A b q ζ l (h*h) (AdjoinRoot.mk (Q.raised k) Q.test)
       s old Z' X₁)
    (hH:Band U u l {h*h} (AdjoinRoot.mk (Q.raised k) Q.test) r (2^n*Q.test.natDegree)
      (orientAt U u (h*h) (register U u a X₀)) Y₀)
    (hread:r*(2^n*Q.test.natDegree) ≤ finrank O
      (LinearMap.range ((ReciprocalSums.DescentCohomology.Shore.readAt j).comp (translates hc'.inside))))
    (hwin:s*(2^n*Q.test.natDegree)<finrank O (Y₀.map (ReciprocalSums.DescentCohomology.Shore.readAt g)))
    (hfamily:∀v:Q.space s,∃C D' P C₂:ℕ, 0<C ∧ 0<D' ∧ 0<P ∧ ∀e:ℕ,
      ∃(T:I→Set (cutGroup χ→Q.space s→+Geom α β)) (D₀:Finset (I→cutGroup χ)),
      Y₀ ≤ Triad.Shore.Meets U u (Q.fall hs) e (fun i=>AddSubmonoid.closure (T i)) ∧
      (∀f∈Y₀,∀x∈D₀,∀t,f (x,t)=0) ∧
      (∀x∈D₀,∀t:Q.space k,orientAt U u (h*h) (register U u a X₁) (x,t)=0) ∧
      (∀ᶠi in (u:Filter I),∀z'∈T i,∀x v,(2:ℕ)^e • z' x v=0) ∧
      (∀L₀:ℕ,∀ᶠi in (u:Filter I),FibreBill Q D N hα hm hl U χ τ p hs S θ u₀ ζ
        a₀ b₂ (T i) D₀ i (g i) (j i) (a i) e C D' P C₂ L₀ v
          (clockAt A b i) (X₁ i))) : False:=by
  apply (not_le_of_gt hwin)
  exact from_bills Q D N hα hm hl d₁ hp hχ hθ hgood ht hne hc'.tracks ha hlam hL
    hs (h*h) hh hc'.killed hr hD Y₀ (fun _ hf=>(hH.inside hf).1)
    (fun _ hf=>hH.killed hf) g j ((ReciprocalSums.DescentCohomology.Shore.readAt j).comp (translates hc'.inside))
    (fun _ _=>rfl) hread hfamily
end Next
end ReciprocalSums.CrossPrime.Triad.Shore.Compare
end
