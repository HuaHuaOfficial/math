import ReciprocalSums.PrimeSelection.CrossPDraw
import ReciprocalSums.GaloisActions.CrossGStage
import ReciprocalSums.DescentCohomology.CTTone

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Centre
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center Geometry Stage Artin Relative
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (dial)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Nine
open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Classical Topology PowerSeries.WithPiTopology

variable {K:IntermediateField ℚ AA} {α β:ℚ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic} {S:Finset ℕ}
    {p:ℕ→ℕ} {φ:∀i,K.fixingSubgroup→*Digit (height (p i))}
    {F:K→+*ℚ_[2]} {V:Ultrafilter ℕ} {d:ℕ} {M:ℕ→Mat d}
    {R:ℕ→Set (Mat d)}


abbrev Size (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2]) : ℕ :=
  let a:=cutSize r
  Nat.card (Leaf (α:K) (β:K) (qθ ρ θ r) (ψ.comp ρ) (outside ρ r S) F a a (16*a))

abbrev Readers (α β:ℚ) (ρ:Γ K→*K.fixingSubgroup) (S:Finset ℕ)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (r:ℕ)
    (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2]) (d:ℕ) :=
  Fin d→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:K) (β:K) (dial (qθ ρ θ r))
    (dial (ψ.comp ρ)) (outside ρ r S) F (cutSize r) (cutSize r) (16*cutSize r))

theorem readers
    (hA:∀ᶠ i in V,AtMatrix K α β (p i) S ρ θ (φ i) F d (M i) (R i) ∧
      Size α β S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1))) :
    ∃l:∀i,Readers α β ρ S θ (p i) (φ i) F d,∀ᶠ i in V,Detailed (K:=K) l M i:=by
  let Good (i:ℕ) := AtMatrix K α β (p i) S ρ θ (φ i) F d (M i) (R i) ∧
      Size α β S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1))
  have H:∀i,∃l:Readers α β ρ S θ (p i) (φ i) F d,Good i→
      Complete (K:=K) l ∧
      ∃(A:Matrix (Fin d) (Fin d) (ZMod 2)) (g k:Fin d→Fin d×Fin (cutSize (p i)+1)→ℕ),
      Resolves (K:=K) A g k l ∧ M i=sheet A g k:=by
    intro i
    by_cases h:Good i
    · obtain ⟨_,_,e,l,g,k,_,hr,hM,_⟩:=h.1
      refine ⟨l,fun _=>⟨⟨hr.1,?_⟩,_,g,k,hr,hM⟩⟩
      rw [Fintype.card_fin]
      exact h.2
    exact ⟨0,fun h'=>False.elim (h h')⟩
  choose l hl using H
  exact ⟨l,hA.mono (fun i hi=>hl i hi)⟩


end ReciprocalSums.CrossPrime.Triad.Centre
end
