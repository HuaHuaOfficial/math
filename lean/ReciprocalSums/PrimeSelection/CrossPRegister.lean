import ReciprocalSums.PrimeSelection.CrossPPortage
import ReciprocalSums.PrimeSelection.CrossPHere
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad Cuts resGal)
open Artin (act act_zero act_one act_mul)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open Filter ReciprocalSums.DescentCohomology.Tame
open NumberField ReciprocalSums.DescentCohomology.Repair ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Bank (real_zero toll reached)
open scoped Pointwise Classical Topology ReciprocalSums.EllipticCurves.Center.System
variable {α β:ℚ} {χ:Quad ℚ} {e r c p ℓ:ℕ} {S:Finset ℕ}

variable {y:GI→Geom α β}
theorem Portage.register [Fact ℓ.Prime] [Fact r.Prime]
    (sm:RadicalFrame α β) (hχ:Cuts (-(ℓ:ℚ)) χ) (h:Portage α β χ S r e y)
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (hρ:Function.Surjective ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (hc:Ceiling α β χ S r c)
    (h₂:∀a:GI, ∃P:Geom (α:ℚ_[2]) (β:ℚ_[2]),∀σ:Γ ℚ_[2],
      branchAt α β a (y (a⁻¹*resGal (Rat.castHom ℚ_[2]) σ*a))=act (α:ℚ_[2]) (β:ℚ_[2]) σ P-P) :
    toll c • y ∈ (diagram α β).hcycles χ := by
  refine ⟨fun σ hs=>?_,fun σ τ hs ht=>?_,?_,?_,?_⟩
  · rw [Pi.smul_apply,h.zero _ hs,smul_zero]
  · simp only [Pi.smul_apply,h.sum _ hs _ ht,smul_add]
    exact congrArg (fun w=>w+toll c • y σ) (map_nsmul (G5.CTSk.actHom (stable α β) σ) (toll c) (y τ)).symm
  · exact (h.seen 1).mono (fun σ hs=>by rw [Pi.smul_apply,hs,h.one,smul_zero])
  · refine AddCommGroup.mem_primaryComponent.mpr ⟨e,?_⟩
    funext σ
    change (2:ℕ)^e • ((toll c) • y σ)=0
    rw [smul_comm,h.cap,smul_zero]
  intro v a
  cases v with
  | none =>
    refine ⟨0,fun σ hs=>?_⟩
    have he:σ=1:=real_zero hχ σ hs
    subst σ
    rw [map_one,map_zero,sub_zero,mul_one,inv_mul_cancel,Pi.smul_apply,h.one,
      smul_zero]
    exact ((congrArg ((diagram α β).r none) (map_zero ((diagram α β).ρ a))).trans
      (map_zero ((diagram α β).r none))).symm
  | some q =>
    obtain ⟨p,hp⟩:=q
    let _ : Fact p.Prime:=⟨hp⟩
    by_cases ho:p=2
    · subst p
      obtain ⟨P,hP⟩:=h₂ a
      have hp' (σ:Γ ℚ_[2]):G5.CTSk.actHom (stable (α:ℚ_[2]) (β:ℚ_[2])) σ (toll c • P)-toll c • P=
          branchAt α β a (toll c • y (a⁻¹*resGal (Rat.castHom ℚ_[2]) σ*a)):=by
        rw [map_nsmul,map_nsmul,hP,smul_sub] <;> rfl
      exact ⟨toll c • P,fun σ _=>hp' σ⟩
    exact h.odd_branch sm hρ hS hB hc ho a

end ReciprocalSums.CrossPrime.Triad.Bank
end
