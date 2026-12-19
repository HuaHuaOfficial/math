import ReciprocalSums.DescentConditions.CrossDFleet
import ReciprocalSums.GaloisActions.CrossGFrames
import ReciprocalSums.ModularForms.CrossHDeluge
import ReciprocalSums.Cohomology.CrossMPassage
import ReciprocalSums.PrimeSelection.CrossPNontorsion

/-! The action, dyadic observations and determinant all refer to the
same three-root curve.  Its actual old centre is of finite order. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Ω Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Hinge (OpenAt scaledOdd)
open CM.AxisPair.Pulse (Dialed reverse_place choose_aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Dual
open ReciprocalSums.DescentCohomology.Stage (OldUnits)
open ReciprocalSums.DescentCohomology.Wires (Tag allowance)
open PowerSeries.WithPiTopology
open ReciprocalSums.CrossPrime.Triad.Residual (StrictControl)
open ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.CrossPrime.Triad.Scarcity (Size)
open ReciprocalSums.CrossPrime.Triad.Centre (Readers Detailed)
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open scoped Matrix PowerSeries.WithPiTopology
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
variable {N p q d:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {sm:RadicalFrame α β}
    {S:Finset ℕ} {hN:1<N} {Λ:ComplexFrame α β} {shift₀:ℂ}

def Docket (sm:RadicalFrame α β) (δ:ℚ) (χ:Quad ℚ) (d:ℕ) (X:WithEis W p N q)
    (J:Model) (ιc:AA→+*ℂ) (S:Finset ℕ) : Prop :=
  let A:=cutField χ
  ∃(V₁:Axes (Geom α β)) (i:AA ≃ₐ[A] Ω A) (ρ:Γ A→*A.fixingSubgroup)
    (T:A.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic),
    ReciprocalSums.RayClassGroups.Intertwines i ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    Visible A.fixingSubgroup S T ∧ Visible (cutGroup χ) S θ ∧
    (∀(t:A.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→T t=θ t') ∧
  ∃(U₀:Ultrafilter ℕ) (r₀:ℕ→ℕ) (_:∀j,Fact (r₀ j).Prime)
    (γ:ℕ→cutGroup χ) (τ:A.fixingSubgroup),
    (U₀:Filter ℕ)≤atTop ∧ Tendsto r₀ U₀ atTop ∧
    (∀a:ℕ,∀ᶠ j in U₀,r₀ j≡1 [MOD (2^a)]) ∧ Tendsto (fun j=>ReciprocalSums.RayClassGroups.height (r₀ j)) U₀ atTop ∧
    Tendsto (fun j=>cutSize (r₀ j)) U₀ atTop ∧
    Tendsto (fun j=>(γ j).val) U₀ (𝓝 τ.val) ∧
    Tendsto (fun j=>action V₁ (γ j).val) U₀ (𝓝 (action V₁ τ.val)) ∧
    (action V₁ τ.val).det=1 ∧ (action V₁ τ.val).trace≠2 ∧
    shave 3 (T τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ j in U₀,Odd (r₀ j) ∧ AbsoluteFrob (r₀ j) (γ j).val ∧
      shave 3 (θ (γ j))=Multiplicative.ofAdd 4) ∧
  ∃(π₀:(𝓞 W)→+*ZMod N) (σ:ℂ→+*K₂) (G:Geom α β→+K₂)
    (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Reverse X.o X.πN π₀ ∧ (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧ Ray.Mounted θ d X J ιc z G u D ∧
  ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (F₁ F₂:A→+*k₂) (a₀ b₀:GI)
    (Z:Points (α:K₂) (β:K₂)→+K₂),
    F₁≠F₂ ∧ Aligned i F₁ a₀ ∧ χ b₀=χ a₀ ∧ emb b₀=σ.comp ιc ∧ NormalLog (α:=α) (β:=β) Z ∧
  ∃(E₀:∀j,(A.fixingSubgroup→*Digit (ReciprocalSums.RayClassGroups.height (r₀ j)))→Prop)
    (φ:∀j,A.fixingSubgroup→*Digit (ReciprocalSums.RayClassGroups.height (r₀ j)))
    (η:∀j,cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height (r₀ j)))
    (Y₀:∀j,ReciprocalSums.DescentCohomology.Ink.I (ReciprocalSums.RayClassGroups.height (r₀ j))→Geom (α:k₂) (β:k₂)) (C₀:Oˣ) (F:Sheet O) (c:ℕ),
    (∀ᶠ j in U₀,(∃a:A.fixingSubgroup,ExactTame A.fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      Largest (r₀ j) (φ j) ∧ Function.Surjective (fun g=>(T g,φ j g)) ∧
      Towers A c α β (r₀ j) S ρ T (φ j) ∧ StrictControl α β ρ (r₀ j) S ((φ j).comp ρ) ∧
      (∀(t:A.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→φ j t=η j t')) ∧
    edgeOrder (edge F)=↑(d+16:ℕ) ∧ Dialed χ b₀ θ u C₀ ∧
    OldUnits χ S r₀ ∧
    ∃ (l:ℕ) (_:l≤c) (M:ℕ→Mat l) (B:Mat l) (R:ℕ→Set (Mat l))
      (w:∀j,Readers α β ρ S T (r₀ j) (φ j) F₂ l),
      (∀ᶠ j in U₀,Detailed (K:=A) w M j) ∧
      (∀ᶠ j in U₀,AtMatrix A α β (r₀ j) S ρ T (φ j) F₂ l (M j) (R j) ∧
        Valid (R j) (M j) ∧ Size α β S ρ T (r₀ j) (φ j) F₂=(2^cutSize (r₀ j))^(l*(cutSize (r₀ j)+1))) ∧
      Tendsto M U₀ (𝓝 B) ∧ ReciprocalSums.DescentCohomology.Nine.residual B.det=PowerSeries.X^l ∧
      PowerSeries.map (IsLocalRing.residue O) (PowerSeries.constantCoeff B.det)≠0 ∧
      FullRows U₀ R=Set.range (fun Q:Mat l=>Q*B) ∧
      ↑(d+16:ℕ)≤edgeOrder (edge B.det) ∧ PowerSeries.order (up (PowerSeries.constantCoeff B.det)) <
      PowerSeries.order (up (PowerSeries.constantCoeff F)) ∧
      (∃ e:ℕ,∀n≥e,∃P:ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape,
        Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n C₀ P ∧
        Associated (sampleAt (two_mem two_adic_irreducible) n F)
          (sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp P) *
           sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P))))

theorem docket
    {A:ℕ} (sm:RadicalFrame α β) (V₁:Axes (Geom α β)) (M₀:Packet α β)
    (_hJam:M₀.jammed) (hN:1<N) (supN:Series.Supports (E α β) N)
    (hd:δ≠0) (hp:Λ.Param J hN 0 shift₀)
    (hP:CutData α β A p χ) (hχ:Cuts (-(p:ℚ)) χ)
    (h7:7<p) (hclean:ClearAt J N p)
    (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hC:Stage.Balanced sm V₁ hχ (tame N)
      (fun ψ l v j=>Ray.Metered χ α β δ ψ l v j X J ιc Λ shift₀ ∧
        Port sm V₁ δ ψ l v j X J ιc)) :
    ∃d,Docket sm δ χ d X J ιc (tame N) := by
  let _:=cut_number_field hχ
  let _:=quadratic_order (cut_degree hχ)
  have hB : divisors (Geometry.bad α β) ⊆ tame N := by
    change tame (Series.level α β) ⊆ tame N
    exact (M₀.tame_eq (by omega) supN).le
  have hS : ∀t∈tame N,t.Prime ∧ ¬t∣2:=divisors_spec (n:=N)
  have hmod:=hP.clean.residue
  have ho:p%8=7:=by omega
  obtain ⟨τ₀,hτ₀⟩:=hP.outside
  obtain ⟨⟨F₀⟩,T,θ,i,ρ,r,τ,v,γ,hT,hθ,hmatch,he,hc,hbij,hδ',hdeg,hpr,hn,hv',hv,hg,hJ,ht,htr,h4,
    hcs,L₀,hnum,hfin,hcut,⟨⟨_,hPort⟩,hOld⟩,tail⟩:=hC.charter_units hmod h7 hS
  let _:=hnum
  let _:=hfin
  obtain ⟨hr,π₀,hπ,σ,G,hσ,hG,z,u,D,hM,b₀,g₀,v₀,Z,hem,hg₀,hv₀,hZ,hs,hQ,H⟩:=
    hPort.fleet M₀ hd hdeg
  let _:=hr
  obtain ⟨F₁,hf⟩:=reverse_place hτ₀ F₀
  obtain ⟨F,F',a₀,hne,hF,ha⟩:=choose_aligned i hf b₀
  obtain ⟨hz,haux⟩:=tail F'
  let c:=18*Nat.card (Tag (cutField χ) (allowance p (tame N)))
  let E₀:=fun j=>Papers α β (tame N) ρ T c (r j)
  obtain ⟨e,w,hw,hww⟩:=H.exists
  obtain ⟨η,Y₀,c₀,A₀,hCrew,hlimit⟩:=hww E₀ haux
  let V:=Ultrafilter.of (atTop:Filter ℕ)
  have hV:(V:Filter ℕ)≤atTop:=Ultrafilter.of_le atTop
  obtain ⟨W₀,f,hW,hf',hwe,_,_,hord⟩:=hlimit V hV
  have hCrew':=hCrew.filter_mono hV
  have hpr':=hpr.mono_left hV
  have hdeg':=hdeg.mono_left hV
  have hcs':=hcs.mono_left hV
  have hAllow:Allow N 0:=by intro t _ _;simp
  obtain ⟨φ,V₀,hret⟩:=Crew.together ha ho hχ hπ hp hclean hAllow hpr' (Q:=oldTrace π₀ X.o X.R (Triad.read ιc J α β)) rfl hCrew'
  have hR:∀ᶠ j in V,(∃s,Signed (r j) s (φ j)) ∧
      StrictControl α β ρ (r j) (tame N) ((φ j).comp ρ) ∧
      Towers (cutField χ) c α β (r j) (tame N) ρ T (φ j):=by
    filter_upwards [hret] with j hj
    have h:Papers α β (tame N) ρ T c (r j) (φ j):=hj.2.1
    exact ⟨hj.1,h.2.2.2.2,h.2.2.2.1⟩
  obtain ⟨l,hl,M,B,R,l₀,hdet,hA,hM',hres,hnB,hfull,hedge⟩:=
    Starboard.passage (two_mem two_adic_irreducible) sm V₁ he hc hT hz hcut (Fact.out:p.Prime)
      hmod h7 hχ hδ' hS hB hpr' hcs' (hv.filter_mono hV) hR
  have hfr:∀ᶠ j in V,Odd (r j) ∧ AbsoluteFrob (r j) (γ j).val ∧
      shave 3 (θ (γ j))=Multiplicative.ofAdd 4:=by
    filter_upwards [hv.filter_mono hV,hpr'.eventually (eventually_gt_atTop 2)] with j hj hj'
    exact ⟨hj.1.odd_of_ne_two hj'.ne',by rw [hv'];exact hj.2.1,
      by rw [←hmatch (v j) (γ j) (hv' j).symm];exact hj.2.2⟩
  have hn':∀a:ℕ,∀ᶠ j in V,r j≡1 [MOD (2^a)]:=fun a=>(hn a).filter_mono hV
  have hJ':=hJ.mono_left hV
  have hshort:PowerSeries.order (up (PowerSeries.constantCoeff B.det)) <
      PowerSeries.order (up (PowerSeries.constantCoeff W₀)):=by
    apply lt_of_not_ge
    intro hle
    exact Centre.native_nontorsion sm V₁ M₀ hP hs he hc hne hF hS hB hg₀ hv₀ hZ
      hdeg' hcs' hpr' hn' (hfr.mono fun _ hj=>hj.2.1) hJ' ht htr hM' hdet hret hf'
      (hord.symm.le.trans hle) hQ
  obtain ⟨C₀,hdial,hreal⟩:=dialed_harbour M₀ hCrew' (hw.mono_left hV) hdeg' (hfr.mono fun _ hj=>hj.1)
    hW hσ hem hM ho hχ hu hZ hd hG (two_mem two_adic_irreducible)
  refine ⟨Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L₀ (ReciprocalSums.DescentCohomology.Stage.product (tame N))),
    V₁,i,ρ,T,θ,he,hc,hbij,hT,hθ,hmatch,V,r,hr,γ,τ,hV,hpr',hn',hdeg',hcs',
    hg.mono_left hV,hJ',ht,htr,h4,hfr,π₀,σ,G,z,u,D,hπ,hσ,hG,hM,hs,F,F',a₀,b₀,Z,
    hne,hF,ha,hem,hZ,E₀,φ,η,Y₀,C₀,W₀,c,?_,hwe,hdial,hOld,
    l,hl,M,B,R,l₀,hdet,hA,hM',hres,hnB,hfull,hedge,hshort,⟨_,hreal⟩⟩
  · filter_upwards [hret] with j hj
    have h:Papers α β (tame N) ρ T c (r j) (φ j):=hj.2.1
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,hj.2.2.1⟩

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
