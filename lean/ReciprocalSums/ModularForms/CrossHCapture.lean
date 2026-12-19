import ReciprocalSums.ModularForms.CrossHHeight

/-! Actual limiting relations and their Fitting ideal, with the binary
Euler inequality supplied by the cut-field theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Repair
open ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.CrossPrime.Triad.Scarcity
open ReciprocalSums.CrossPrime.Triad.Geometry (qθ bad inert)
open ReciprocalSums.CrossPrime.Triad.Stage (Towers AtMatrix cutSize room)
open ReciprocalSums.CrossPrime.Triad.Residual (StrictControl)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Block
open ReciprocalSums.DescentCohomology.Scarcity (FullMinors)
open ReciprocalSums.DescentCohomology.Repair (FullRows ScalarAt actual_scalar placed)
open ReciprocalSums.ResidualRepresentations (outside divisors)
open ReciprocalSums.RayClassGroups (Signed height Intertwines)
open ReciprocalSums.Selmer (Γ Ω Cuts Quad)
open ReciprocalSums.TameSymbols (PS)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.OnePlace (Digit Visible shave_cont)
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup)
open Filter PowerSeries Matrix IsLocalRing
open scoped ReciprocalSums.CrossPrime.Triad.Wires
open scoped Classical Topology PowerSeries.WithPiTopology
section Fix
variable {K:IntermediateField ℚ AA} [NumberField K] {d r M:ℕ} {α β:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup} {e₀:AA ≃ₐ[K] Ω K}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}
    {B W:Mat d} {R:Set (Mat d)}

theorem stage_left (h:AtMatrix K α β r S ρ θ ψ F d B R)
    (hw:W∈R) (Q:Mat d) : Q*W∈R := by
  obtain ⟨_,_,_,l,_,_,_,_,_,_,_,hr,_⟩:=h
  rw [hr] at hw ⊢
  exact fun i=>IntegralRow.combine W hw (Q i)

variable {ι₀:Type} {V:Ultrafilter ι₀} {p:ι₀→ℕ}

theorem full_rows (s:RadicalFrame α β) (he:ReciprocalSums.RayClassGroups.Intertwines e₀ ρ) (hc:Continuous ρ)
    (hB:divisors (bad α β) ⊆ S) (hθ:Visible K.fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    {B₀:ι₀→Mat d} {T:ι₀→Set (Mat d)}
    (hr:∀ᶠ i in V,OnRows α β ρ S θ (p i) F (B₀ i) (T i))
    (h0:∀ᶠ i in V,ScalarAt ρ S (p i) F) (hL:Tendsto B₀ V (𝓝 B))
    (hr':∀ᶠi in V,B₀ i∈T i) :
    Ideal.span (FullMinors V T)=Ideal.span {B.det} ∧
    FullRows V T=Set.range (fun Q:Mat d=>Q*B) := by
  obtain ⟨h,h'⟩:=integral_fitting s he hc hB hθ hp hr h0 hL hr'
  refine ⟨h,Set.ext fun W=>⟨?_,?_⟩⟩
  · rintro ⟨Z,hZ,hW⟩
    obtain ⟨Q,heq⟩:=h' Z W hW hZ
    exact ⟨Q,heq.symm⟩
  · rintro ⟨Q,rfl⟩
    refine ⟨fun i=>Q*B₀ i,?_,tendsto_const_nhds.mul hL⟩
    filter_upwards [hr,hr'] with i hi hi'
    obtain ⟨_,_,_,_,hA⟩:=hi
    exact stage_left hA hi' Q

def Realized (α β:ℚ) (ρ:Γ K→*K.fixingSubgroup) (S:Finset ℕ)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (p:ι₀→ℕ) (φ:∀i:ι₀,K.fixingSubgroup→*Digit (height (p i))) (M:ℕ)
    (V:Ultrafilter ι₀) : Prop :=
  ∃ d ≤ M, ∃ (A:ι₀→Mat d) (L:Mat d) (R:ι₀→Set (Mat d)),
    (∀ᶠ i in V,AtMatrix K α β (p i) S ρ θ (φ i) F d (A i) (R i) ∧ Valid (R i) (A i) ∧
      Size α β S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1))) ∧
    Tendsto A V (𝓝 L) ∧ (∀a b n,∀ᶠ i in V,Fold a b n (A i) L) ∧
    Tendsto (fun i=>(A i).det) V (𝓝 L.det) ∧ ReciprocalSums.DescentCohomology.Nine.residual L.det=X^d ∧
    PowerSeries.map (residue ℤ_[2]) (constantCoeff L.det)≠0 ∧
    Ideal.span (ReciprocalSums.DescentCohomology.Limit.limits V R)=Ideal.span {(X:PS)^d} ∧
    Ideal.span (FullMinors V R)=Ideal.span {L.det} ∧
    FullRows V R=Set.range (fun Q:Mat d=>Q*L)

theorem realize_fixed (s:RadicalFrame α β) (he:ReciprocalSums.RayClassGroups.Intertwines e₀ ρ) (hc:Continuous ρ)
    (hB:divisors (bad α β) ⊆ S) (hθ:Visible K.fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (φ:∀i:ι₀,K.fixingSubgroup→*Digit (height (p i)))
    (hr:∀ᶠ i in V,(∃z:K.fixingSubgroup,Signed (p i) z (φ i)) ∧
      StrictControl α β ρ (p i) S ((φ i).comp ρ) ∧
      Towers K M α β (p i) S ρ θ (φ i))
    (h0:∀ᶠ i in V,ScalarAt ρ S (p i) F) :
    Realized α β ρ S θ F p φ M V := by
  let P (j:ℕ) (i:ι₀) (B:Mat j) (T:Set (Mat j)) :=
    AtMatrix K α β (p i) S ρ θ (φ i) F j B T ∧ Valid T B ∧
      Size α β S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(j*(cutSize (p i)+1))
  have hm : ∀ᶠ i in V,∃j≤M,∃(B:Mat j) (T:Set (Mat j)),
      P j i B T ∧ Valid T B ∧ ReciprocalSums.DescentCohomology.Nine.residual B.det=X^j:=by
    filter_upwards [hp.eventually (eventually_gt_atTop 0),hr,h0] with i hi hfi hs
    obtain ⟨⟨z,hz⟩,ht,hf⟩:=hfi
    obtain ⟨j,hj,D,R,hD,hR,hd⟩:=hf.matrix hi F
    exact ⟨j,hj,D,R,⟨hD,hR,size_at s he hc hB hθ hz ht hi hD hs⟩,hR,hd⟩
  obtain ⟨j,hj,D,L,R,hP,hL,hfold,hd,hres,hc',hlim⟩:=ReciprocalSums.DescentCohomology.Limit.realize_all V P hm
  refine ⟨j,hj,D,L,R,hP,hL,hfold,hd,hres,hc',hlim,?_⟩
  refine full_rows s he hc hB hθ hp ?_ h0 hL ?_
  · filter_upwards [hr,hP] with i hi hi'
    exact ⟨hi.1.choose,φ i,hi.1.choose_spec,hi.2.1,hi'.1⟩
  · exact hP.mono fun i hi=>hi.2.1.1

end Fix

variable {χ:Quad ℚ} {q r M:ℕ} {α β:ℚ} {S:Finset ℕ}
  {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
  {e₀:AA ≃ₐ[cutField χ] Ω (cutField χ)}

theorem true_limit {ι:Type} {V:Ultrafilter ι} {p:ι→ℕ}
    (hq:q.Prime) (hm:q%16=7) (hq7:7<q) (hχ:Cuts (-(q:ℚ)) χ)
    (s:RadicalFrame α β) (he:ReciprocalSums.RayClassGroups.Intertwines e₀ ρ) (hc:Continuous ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hB:divisors (bad α β) ⊆ S)
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hn:∀ᶠ i in V,p i≠0)
    (φ:∀i:ι,(cutField χ).fixingSubgroup→*Digit (height (p i)))
    (F:cutField χ→+*ℚ_[2])
    (hr: letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ
         ∀ᶠ i in V,(∃z:(cutField χ).fixingSubgroup,Signed (p i) z (φ i)) ∧
           StrictControl α β ρ (p i) S ((φ i).comp ρ) ∧
           Towers (cutField χ) M α β (p i) S ρ θ (φ i)) :
    (letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ; Realized α β ρ S θ F p φ M V) := by
  letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ
  exact realize_fixed s he hc hB hθ hp φ hr
    (hn.mono fun _ hi=>actual_scalar hq hm hq7 hχ he hc hS hi F)

end ReciprocalSums.CrossPrime.Triad.Repair
end
