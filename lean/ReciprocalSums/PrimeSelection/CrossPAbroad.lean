import ReciprocalSums.PrimeSelection.CrossPHere
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (ι Γ Ω Quad closureMap resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open Bank (here here_exact here_act)
open Artin (act)
open scoped Classical
variable {α β:ℚ} {χ:Quad ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}

def abroad (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ) :
    Geom (α:cutField χ) (β:cutField χ)→+Geom α β:=
  (AddEquiv.ofBijective (here i α β) (here_exact i α β)).symm.toAddMonoidHom

theorem here_abroad (P:Geom (α:cutField χ) (β:cutField χ)) :
    here i α β (abroad i α β P)=P:=
  (AddEquiv.ofBijective (here i α β) (here_exact i α β)).apply_symm_apply P

theorem abroad_here (P:Geom α β) : abroad i α β (here i α β P)=P:=
  (AddEquiv.ofBijective (here i α β) (here_exact i α β)).symm_apply_apply P

theorem abroad_injective (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ) :
    Function.Injective (abroad i α β):=
  (AddEquiv.ofBijective (here i α β) (here_exact i α β)).symm.injective

theorem abroad_act (he:Intertwines i ρ) (σ:Γ (cutField χ))
    (P:Geom (α:cutField χ) (β:cutField χ)) :
    abroad i α β (act (α:cutField χ) (β:cutField χ) σ P)=
      act α β (ρ σ).val (abroad i α β P):=by
  apply (here_exact i α β).1
  rw [here_abroad,here_act he,here_abroad]

end ReciprocalSums.CrossPrime.Triad
end
