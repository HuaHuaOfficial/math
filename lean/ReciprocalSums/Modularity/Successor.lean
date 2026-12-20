import ReciprocalSums.Modularity.ProgressD
import ReciprocalSums.Modularity.QuietB
import ReciprocalSums.LocalEstimates.Allowance
import ReciprocalSums.PrincipalSeries.Lineage

/-! One genuine extension of an arbitrary maximal band.  The retained
kernel, the original positive rank and every previous split place are
tracked on the same representation, not chosen again after probing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.DescentCohomology.Shore.Compare
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]

variable {m:ℚ} {χ:Quad ℚ} {I:Type} {J:I→Type} [∀i,Fintype (J i)] {a:I→ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {X Y:∀i,J i→Geom m}
    {R:Type} [CommRing R] [Algebra O R]
    {L:I→cutGroup χ→R} {lam0:(I→cutGroup χ)→R}
    {g j h:I→cutGroup χ} {z z':I→cutGroup χ→R→+Geom m}

open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower.Binary.Duo
local notation "A₂" => PadicAlgCl 2

section General
variable {ι H:Type} [Fintype ι] [Fintype H] [∀i,AddCommGroup (J i)]
    {τ:Γ ℚ} {p:ℕ} {q:I→ℕ} {ζ:A₂}
    {A:∀i,J i→R} {b:∀i,Γ ℚ→J i} {Z:∀i,Γ ℚ→J i→Geom m}
    {v:H→I→Derivative.Place χ} {r:ℕ} {t:R} (D:Dial ι R)

abbrev Live (U:Axes (Geom m)) (τ:Γ ℚ) (p:ℕ) (u:Ultrafilter I)
    (a q:I→ℕ) (b:∀i,Γ ℚ→J i) (ζ:A₂) : HistoryRule χ m J :=
  Panel.Permit (χ:=χ) U τ p u a q b (fun _ P=>StableSheet χ P ζ)

theorem entered_cm (hc:CMRow U D u a A b q ζ lam0 h t r (allPlaces v) Z z) :
    Entered D u a A b Z z:=by
  filter_upwards [hc.actual] with i hi
  obtain ⟨_,_,hz,e,_⟩:=hi
  exact ⟨hz.thread,e⟩

theorem realize (A:∀i,J i→R)
    (hp:Live U τ p u a q b ζ H v Z) :
    ∃z:I→cutGroup χ→R→+Geom m,∀ᶠ i in (u:Filter I),
      ∃(P Q:J i→Geom m) (hz:TwistedDescent χ (-(b i)) (a i) P Q (Z i)),
        z i=mirrorLedger D (A i) hz.thread 1 ∧ StableSheet χ P ζ ∧
        ∀l:ℕ,∀[Fact l.Prime],l≠2→l≠q i→l∉allPlaces v i→OddDeck.Fixed χ l P:=by
  let S (i:I) (r:cutGroup χ→R→+Geom m) :=
    ∃(P Q:J i→Geom m) (hz:TwistedDescent χ (-(b i)) (a i) P Q (Z i)),
      r=mirrorLedger D (A i) hz.thread 1 ∧ StableSheet χ P ζ ∧
      ∀l:ℕ,∀[Fact l.Prime],l≠2→l≠q i→l∉allPlaces v i→OddDeck.Fixed χ l P
  have hs:∀ᶠ i in (u:Filter I),∃r,S i r:=by
    filter_upwards [Panel.Permit.actual hp] with i hi
    obtain ⟨P,Q,hz,hs,hf⟩:=hi
    exact ⟨_,P,Q,hz,rfl,hs,hf⟩
  let z (i:I) := if hi:∃r,S i r then Classical.choose hi else 0
  refine ⟨z,?_⟩
  filter_upwards [hs] with i hi
  change S i (z i)
  rw [show z i=Classical.choose hi from dif_pos hi]
  exact Classical.choose_spec hi

theorem old_squares (hm:m≠0) (hl:m≠1)
    (ha:Tendsto a (u:Filter I) atTop)
    (hA:∀ᶠ i in (u:Filter I),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (a i) (A i))
    (hlam:∀y:I→cutGroup χ,Near u (fun i=>clockAt A b i (y i)) (lam0 y))
    (hh:lam0 (h*h)= -1) (hp:Live U τ p u a q b ζ H v Z)
    (hc:CMRow U D u a A b q ζ lam0 (h*h) t r (allPlaces v) Z z) :
    ∀g∈squareList v,∀c:R,orientAt U u (h*h) (register U u a z) (g,c)=0:=by
  intro g hg c
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg
  let f:=atSquare χ (fun i=>(v j i).frob)
  have h₀:∀ᶠ i in (u:Filter I), b i (f i).val=0:=
    (Panel.Permit.clock hp).mono fun _ hi=>(hi j).1
  have hI:∀ᶠ i in (u:Filter I),∀y:Geom m,(2:ℕ)^(a i) • y=0→move m (f i) y=y:=
    (Panel.Permit.fixed hp).mono fun _ hi=>hi j
  apply (measured_zero U hm hl ha hc.tracks hlam hh (clock_one D.b hA hlam h₀) hI c).mpr
  apply residue_zero U ha
  filter_upwards [hc.actual,Panel.Permit.squares hp] with i hi he
  obtain ⟨_,_,hz,e,_⟩:=hi
  rw [e,Braid.mirrorLedger_apply]
  exact Finset.sum_eq_zero fun k _=>by
    have hZ:Z i (f i).val k=0:=he j k
    rw [hZ,smul_zero]
end General

section Next
variable {n k r d p:ℕ} {π:ArithmeticFiber n} (Q:Lens π)
    {κ:Type} [Field κ] [Algebra O κ] {q₀:Q.space k →ₐ[O] κ}
    {l:(I→cutGroup χ)→Q.space k}
    {ι H:Type} [Fintype ι] [Fintype H] [∀i,AddCommGroup (J i)]
    {A:∀i,J i→Q.space k} {b:∀i,Γ ℚ→J i} {Z:∀i,Γ ℚ→J i→Geom m}
    {v:H→I→Derivative.Place χ}
    {X₀:I→cutGroup χ→Q.space k→+Geom m}
    {τ:Γ ℚ} {q:I→ℕ} {ζ:A₂} {Y₀ strict:Submodule O (LineRecord χ I (Q.space k))}
    (D:Dial ι (Q.space k))

/-- The new witness has the actual local model, an unswapped old history
and a usable bound for the multiplicity of the new vertical reading. -/
theorem extend (hp:Prime π) (hi:Function.Injective (algebraMap O κ)) (hQ:SoleFibre q₀)
    (hd:0<2^n*Q.test.natDegree)
    (U:Axes (Geom m)) (hm:m≠0) (hl:m≠1) (ha:Tendsto a (u:Filter I) atTop)
    (hA:∀ᶠ i in (u:Filter I),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (a i) (A i))
    (hlam:∀y:I→cutGroup χ,Near u (fun i=>clockAt A b i (y i)) (l y))
    (hh:l (h*h)= -1) (h₁:l 1=1) (hr:d ≤ r)
    (hper:Live U τ p u a q b ζ H v Z)
    (hc:CMRow U D u a A b q ζ l (h*h) (AdjoinRoot.mk (Q.raised k) Q.test)
       r (allPlaces v) Z X₀)
    (hzero:∀f∈Y₀,∀g∈squareList v,∀c:Q.space k,f (g,c)=0)
    (hy:Y₀ ≤ strict ⊔ cmSpace U D u a A b q ζ l (h*h)
      (AdjoinRoot.mk (Q.raised k) Q.test) r (allPlaces v))
    (hH:Band U u l {h*h} (AdjoinRoot.mk (Q.raised k) Q.test) r (2^n*Q.test.natDegree)
      (orientAt U u (h*h) (register U u a X₀)) Y₀) :
    ∃B:I→ℕ,∀(ℓ:I→ℕ) (γ:I→Γ ℚ), (∀i,Auxiliary U χ τ p (a i) (B i) (ℓ i) (γ i)) →
      (∀c:Q.space k,readAt (atSquare χ γ) (translates (hH.inside hH.line) c)=0→
        translates (hH.inside hH.line) c=0) →
      ∃(σ:I→cutGroup χ) (Z':∀i,Γ ℚ→J i→Geom m) (X₁:I→cutGroup χ→Q.space k→+Geom m)
        (s:ℕ),
      let x:I→Derivative.Place χ:=fun i=>⟨ℓ i,σ i,γ i⟩
      let g:=atSquare χ γ
      let j:=fun i=>(σ i)⁻¹
      let D₀:=2^n*Q.test.natDegree
      let t:=AdjoinRoot.mk (Q.raised k) Q.test
      let w:=orientAt U u (h*h) (register U u a X₀)
      let w':=orientAt U u (h*h) (register U u a X₁)
      let V:=plusOne v x
      0 < s ∧ s ≤ k ∧ r ≤ s ∧ Live U τ p u a q b ζ (Option H) V Z' ∧
      (∀i,AtInertia (ℓ i) (j i).val) ∧ (∀ᶠ i in (u:Filter I),Panel.Link U (a i) (x i) (Z i) (Z' i)) ∧
      ∃hc':CMRow U D u a A b q ζ l (h*h) t s (allPlaces V) Z' X₁,
        let Y':=replacement Y₀ g hc'.inside
        Band U u l {h*h} t s D₀ w' Y' ∧
        lawfulRows U D u a A b q ζ l (h*h) t d strict (Live U τ p u a q b ζ) s w' Y' ∧
        (∀c,w' (j,c)=0 ↔ w (g,c)=0) ∧
        (∀g'∈squareList V,∀c,w' (g',c)=0) ∧
        (∀f∈Y₀,∀c:Q.space k,f (j,c)=0) ∧
        Y₀ ⊓ LinearMap.ker (readAt g) ≤ Y' ⊓ LinearMap.ker (readAt j) ∧
        r*D₀ ≤ Module.finrank O (LinearMap.range ((readAt j).comp (translates hc'.inside))) ∧
        r*D₀ ≤ Module.finrank O (Y'.map (readAt j)) ∧
        (∀c,translates hc'.inside c=0 ↔ t^s∣c):=by
  let t:=AdjoinRoot.mk (Q.raised k) Q.test
  let :=hH.finite
  obtain ⟨B₀,hB₀⟩:=Panel.Permit.probe hper
  obtain ⟨B₁,hB₁⟩:=uniform_quiet D.b Y₀ hH.inside hH.stagedAt h₁ ha
  let B:=fun i=>max (B₀ i) (B₁ i)
  refine ⟨B,?_⟩
  intro ℓ γ haux hProbe
  have ha₀:∀i,Auxiliary U χ τ p (a i) (B₀ i) (ℓ i) (γ i):=
    fun i=>⟨(haux i).prime,lt_of_le_of_lt (le_max_left _ _) (haux i).fresh,
      (haux i).past,(haux i).odd,(haux i).frob,(haux i).sign,(haux i).inert,(haux i).minus,
      (haux i).close,(haux i).trace,(haux i).square⟩
  obtain ⟨σ,Z',hp',hin,hedge⟩:=hB₀ ℓ γ ha₀
  let x:I→Derivative.Place χ:=fun i=>⟨ℓ i,σ i,γ i⟩
  let g:=atSquare χ γ
  let j:=fun i=>(σ i)⁻¹
  let V:=plusOne v x
  have hnew:Live U τ p u a q b ζ (Option H) V Z':=hp'
  have hJ:=hB₁ ℓ j (fun i=>lt_of_le_of_lt (le_max_right _ _) (haux i).fresh) hin
  have hgc:∀ᶠ i in (u:Filter I),b i (g i).val=0:=
    (Panel.Permit.clock hnew).mono fun _ h' => (h' none).1
  have hjc:∀ᶠ i in (u:Filter I),b i (j i).val=0:=
    (Panel.Permit.clock hnew).mono fun _ h' => (h' none).2
  have hIg:∀ᶠ i in (u:Filter I),∀y:Geom m,(2:ℕ)^(a i) • y=0→move m (g i) y=y:=
    (Panel.Permit.fixed hnew).mono fun _ h' => h' none
  have hlk:∀ᶠ i in (u:Filter I),(g i).val=(x i).frob^2 ∧ j i=(x i).inertia⁻¹ ∧
      Panel.Link U (a i) (x i) (Z i) (Z' i):=hedge.mono fun _ he=>⟨rfl,rfl,he⟩
  obtain ⟨X₁,hact⟩:=realize D A hnew
  have henter:Entered D u a A b Z' X₁:=by
    filter_upwards [hact] with i h'
    obtain ⟨_,_,hs,e,_⟩:=h'
    exact ⟨hs.thread,e⟩
  obtain ⟨he,_,ht,s,hs,hk,hrs,hband,hcore,hlow,hmap,hker⟩:=
    link_switch Q D hp hi hQ hd U hm hl ha (entered_cm D hc) henter hA hlam hh hgc hjc hIg hlk hJ hH hProbe
  have hc':CMRow U D u a A b q ζ l (h*h) t s (allPlaces V) Z' X₁:=
    ⟨entered_tracks D henter hA,ht,hband.killed hband.line,hact⟩
  have hz:=old_squares D hm hl ha hA hlam hh hnew hc'
  exact ⟨σ,Z',X₁,s,hs,hk,hrs,hnew,hin,hedge,hc',hband,
    lawful_step hr hrs hzero hy x hnew hc' hz,he,hz,hJ,hcore,hlow,hmap,hker⟩

end Next
end ReciprocalSums.DescentCohomology.Shore.Compare
end
