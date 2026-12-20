import ReciprocalSums.ModularForms.CrossHCompare

/-! Full limiting minors versus a genuine two-axis loss. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Scarcity
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Dual
open Matrix
open scoped Classical Matrix
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.CrossPrime.Triad.Geometry (qθ)
open ReciprocalSums.CrossPrime.Triad.Relative (Leaf)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.RayClassGroups (height)
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.Frobenius (AA)
open Filter
open scoped Topology PowerSeries.WithPiTopology
open ReciprocalSums.DescentCohomology.Nine
open ReciprocalSums.DescentCohomology.Scarcity (finite_gap lower_credit FullMinors)
variable {d:ℕ} {B W:Mat d}
variable {K:IntermediateField ℚ AA} {α β:ℚ} {S:Finset ℕ}
  {ρ:Γ K→*K.fixingSubgroup}
  {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
  {r:ℕ} {F:K→+*ℚ_[2]}

def Large (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (r d c:ℕ) (B:Mat d) (R:Set (Mat d)) : Prop :=
  ∃ψ:K.fixingSubgroup→*Digit (height r), AtMatrix K α β r S ρ θ ψ F d B R ∧
    (2^cutSize r)^(d*(cutSize r+1)) ≤ Size α β S ρ θ r ψ F * 2^(cutSize r*cutSize r/c)

theorem from_stage {R:Set (Mat d)} {n:ℕ}
    (h:Large α β S ρ θ F r d (4*(n+1)) B R)
    (ha:2*n<cutSize r) (hw:W∈R) : ∃Q:Mat d,Fold n n n W (Q*B):=by
  obtain ⟨ψ,hstage,hc⟩:=h
  obtain ⟨_,_,e,l,g,k,_,hr,hB,_,_,hR,_⟩:=hstage
  rw [hR] at hw
  rw [hB]
  obtain ⟨Q,hq⟩:=local_comparison _ _ _ l hr W hw
  refine ⟨Q,?_⟩
  intro i j t u ht hu
  apply hq i j t u n ha (by omega) (by omega)
  rw [Fintype.card_fin]
  apply lower_credit (c:=4*(n+1)) _ (by omega) (by omega)
  exact hc

variable {ι:Type} {V:Ultrafilter ι} {p:ι→ℕ}
    {B₀ W₀:ι→Mat d} {R:ι→Set (Mat d)}

theorem divide_or_loss (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hB:Tendsto B₀ V (𝓝 B)) (hW:Tendsto W₀ V (𝓝 W)) (h:∀ᶠ i in V,W₀ i∈R i) :
    (∃Q:Mat d,W=Q*B) ∨
    ∃c:ℕ,0<c ∧ ∀ᶠ i in V,∀ψ:K.fixingSubgroup→*Digit (height (p i)),
      AtMatrix K α β (p i) S ρ θ ψ F d (B₀ i) (R i) →
        Size α β S ρ θ (p i) ψ F * 2^(cutSize (p i)*cutSize (p i)/c) <
          (2^cutSize (p i))^(d*(cutSize (p i)+1)) := by
  by_cases hh:∃Q:Mat d,W=Q*B
  · exact .inl hh
  obtain ⟨n,hn⟩:=finite_gap hh
  have chooseQ (i:ι) : ∃Q:Mat d,Large α β S ρ θ F (p i) d (4*(n+1)) (B₀ i) (R i) →
      2*n<cutSize (p i) → W₀ i∈R i → Fold n n n (W₀ i) (Q*B₀ i) := by
    by_cases he:∃Q:Mat d,Fold n n n (W₀ i) (Q*B₀ i)
    · exact ⟨he.choose,fun _ _ _=>he.choose_spec⟩
    exact ⟨0,fun hl ha hw=>False.elim (he (from_stage hl ha hw))⟩
  choose q hq using chooseQ
  obtain ⟨Q,hQ⟩:=ReciprocalSums.DescentCohomology.Limit.compact V q
  refine Or.inr ⟨4*(n+1),by omega,?_⟩
  filter_upwards [h,hp.eventually (eventually_gt_atTop (2*n)),
    freeze hW n n n,freeze (hQ.mul hB) n n n] with i hi ha hw hb
  intro ψ hψ
  by_contra! hc
  have hr:=hq i ⟨ψ,hψ,hc⟩ ha hi
  apply hn Q
  intro j k u v hu hv
  exact ((hw j k u v hu hv).symm.trans (hr j k u v hu hv)).trans (hb j k u v hu hv)

theorem fitting_or_loss (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hB:Tendsto B₀ V (𝓝 B)) (hr:∀ᶠ i in V,B₀ i∈R i) :
    Ideal.span (FullMinors V R)=Ideal.span {B.det} ∨
    ∃c:ℕ,0<c ∧ ∀ᶠ i in V,∀ψ:K.fixingSubgroup→*Digit (height (p i)),
      AtMatrix K α β (p i) S ρ θ ψ F d (B₀ i) (R i) →
        Size α β S ρ θ (p i) ψ F * 2^(cutSize (p i)*cutSize (p i)/c) <
          (2^cutSize (p i))^(d*(cutSize (p i)+1)) := by
  apply or_iff_not_imp_right.mpr
  intro hn
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro y ⟨Z,L,hZ,hL,rfl⟩
    obtain ⟨Q,hQ⟩:=(divide_or_loss α β S ρ θ F hp hB hL hZ).resolve_right hn
    rw [hQ,Matrix.det_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  apply Ideal.span_mono
  exact Set.singleton_subset_iff.mpr ⟨B₀,B,hr,hB,rfl⟩

end ReciprocalSums.CrossPrime.Triad.Scarcity

end
