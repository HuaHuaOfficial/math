import ReciprocalSums.Cohomology.CrossMUpright
import ReciprocalSums.PrimeSelection.CrossPReaders
import ReciprocalSums.ModularForms.CrossHCapture

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Starboard
set_option maxHeartbeats 3400000
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.ResidualRepresentations (divisors)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.CrossPrime.Triad.Geometry ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.CrossPrime.Triad.Residual (StrictControl)
open ReciprocalSums.CrossPrime.Triad.Scarcity (Size)
open ReciprocalSums.DescentCohomology.Stage (prod_good product)
open ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Nine
open ReciprocalSums.DescentCohomology.First (Separated OddPlaces)
open ReciprocalSums.CrossPrime.Triad.Centre (Readers Detailed)
open ReciprocalSums.EllipticCurves.Horizontal (edgeOrder edge)
open PowerSeries Filter NumberField ReciprocalSums.TameSymbols
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ:Quad ℚ} {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {α β:ℚ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {S:Finset ℕ} {F:cutField χ→+*ℚ_[2]}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {p q d k N:ℕ} {r:ℕ→ℕ}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r j))}
    {V:Ultrafilter ℕ} {v:ℕ→(cutField χ).fixingSubgroup}
    {L:IntermediateField ℚ AA} [NumberField L]

def Passage (α β:ℚ) (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup) (S:Finset ℕ)
    (θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:cutField χ→+*ℚ_[2])
    (r:ℕ→ℕ) (φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r j)))
    (V:Ultrafilter ℕ) (N b:ℕ) : Prop :=
  ∃d≤N,∃(M:ℕ→Mat d) (B:Mat d) (R:ℕ→Set (Mat d))
      (l:∀j,Readers α β ρ S θ (r j) (φ j) F d),
      (∀ᶠ j in V,Detailed (K:=cutField χ) l M j) ∧
      (∀ᶠ j in V,AtMatrix (cutField χ) α β (r j) S ρ θ (φ j) F d (M j) (R j) ∧
        Valid (R j) (M j) ∧ Size α β S ρ θ (r j) (φ j) F=(2^cutSize (r j))^(d*(cutSize (r j)+1))) ∧
      Tendsto M V (𝓝 B) ∧ ReciprocalSums.DescentCohomology.Nine.residual B.det=X^d ∧
      PowerSeries.map (IsLocalRing.residue ℤ_[2]) (constantCoeff B.det)≠0 ∧
      ReciprocalSums.DescentCohomology.Repair.FullRows V R=Set.range (fun Q:Mat d=>Q*B) ∧
      ↑(b+16:ℕ)≤edgeOrder (edge B.det)

theorem passage [Fintype (OddPlaces L (product S))]
    (h₂:(2:ℤ_[2])∈IsLocalRing.maximalIdeal ℤ_[2])
    (sm:RadicalFrame α β) (_V₁:Axes (Geom α β)) (he:Intertwines i ρ) (hc:Continuous ρ)
    (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (hz:Separated ρ F) (hl:ReciprocalSums.DescentCohomology.First.Cut ρ (ReciprocalSums.DescentCohomology.Tame.bit ρ θ) L)
    (hq:q.Prime) (hm:q%16=7) (hq7:7<q) (hχ:Cuts (-(q:ℚ)) χ)
    (hδ': letI := cut_number_field hχ
          ∃δ ω:𝓞 (cutField χ),δ^2= -(q:𝓞 (cutField χ)) ∧ 2*ω=1+δ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hB:divisors (bad α β) ⊆ S)
    (hr:Tendsto r V atTop) (ha:Tendsto (fun j=>cutSize (r j)) V atTop)
    (hv:∀ᶠ j in V,(r j).Prime ∧ AbsoluteFrob (r j) (v j).val ∧ shave 3 (θ (v j))=Multiplicative.ofAdd 4)
    (hR:letI := cut_number_field hχ
        ∀ᶠ j in V,(∃z:(cutField χ).fixingSubgroup,Signed (r j) z (φ j)) ∧
          StrictControl α β ρ (r j) S ((φ j).comp ρ) ∧
          Towers (cutField χ) N α β (r j) S ρ θ (φ j)) :
    Passage α β ρ S θ F r φ V N (Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L (product S))) := by
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K:=cutField χ
  obtain ⟨δ,ω,hδ,hw⟩:=hδ'
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by
    rw [show K.fixingSubgroup=cutGroup χ from cut_fixing χ]
    exact cut_open χ
  have hK : K.fixingSubgroup.index=2 := by
    rw [←IntermediateField.finrank_eq_fixingSubgroup_index]
    exact cut_degree hχ
  have hdz : (algebraMap (𝓞 K) ZI δ)^2= -(q:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have heq : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ) :=
    (cut_fixing χ).trans (cut_base hχ hdz).symm
  letI : K.fixingSubgroup.Normal := by
    rw [show K.fixingSubgroup=cutGroup χ from cut_fixing χ]
    unfold cutGroup
    infer_instance
  have hprod := (prod_good hS).1
  have h:=Repair.true_limit hq hm hq7 hχ sm he hc hS hB hθ ha
    (hv.mono fun _ hi=>hi.1.ne_zero) φ F hR
  obtain ⟨d,hd,M,B,R,hA,hM,_,_,hx,hb,_,_,hf⟩:=h
  obtain ⟨l,hrd⟩:=Centre.readers (hA.mono fun _ hi=>⟨hi.1,hi.2.2⟩)
  refine ⟨d,hd,M,B,R,l,hrd,hA,hM,hx,hb,hf,ReciprocalSums.DescentCohomology.Station.carry_low h₂ hM ?_⟩
  rw [show Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L (product S))=2*Nat.card (OddPlaces L (product S)) by
    change Fintype.card (Bool × OddPlaces L (product S))=_
    rw [Fintype.card_prod,Fintype.card_bool,Nat.card_eq_fintype_card]]
  filter_upwards [hA,hv,hR,ha.eventually (eventually_ge_atTop 7),
    hr.eventually (eventually_gt_atTop q),hr.eventually (eventually_gt_atTop (product S)),
    hr.eventually (eventually_gt_atTop 2)] with j hj hfr hRj h7 hjq hjs hj2
  obtain ⟨z,hz'⟩:=hRj.1
  have ht:=ReciprocalSums.DescentCohomology.Repair.actual_scalar hq hm hq7 hχ he hc hS hfr.1.ne_zero F
  exact upright sm he hc hθ hK ho hz hl hq hm hδ hw heq hS hfr.1
    (Nat.not_dvd_of_pos_of_lt (by decide) hj2) (Nat.not_dvd_of_pos_of_lt hq.pos hjq)
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hprod) hjs)
    (v j) hfr.2.1 (ReciprocalSums.DescentCohomology.Tip.fourth hfr.2.2) hz' ht h7 hj.1
end ReciprocalSums.CrossPrime.Triad.Starboard
