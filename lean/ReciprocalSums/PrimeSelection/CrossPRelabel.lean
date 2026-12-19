import ReciprocalSums.PrimeSelection.CrossPRegister
import ReciprocalSums.SimultaneousPrimes.CrossRCompanion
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

local notation "k" => ℚ_[2]
variable {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k}
theorem relabel (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ)
    {x:Γ (cutField χ)→Geom (α:cutField χ) (β:cutField χ)}
    (hx:∀σ τ,x (σ*τ)=act (α:cutField χ) (β:cutField χ) σ (x τ)+x σ)
    (hl:Loc x) (hk:∀σ,(2:ℕ)^e • x σ=0)
    (ho:∀σ∈outside ρ r S,x σ=0) :
    ∃y:GI→Geom α β,Portage α β χ S r e y ∧ ∀σ,here i α β (y (ρ σ).val)=x σ := by
  let w:Γ (cutField χ) ≃ₜ (cutField χ).fixingSubgroup:=
    (Equiv.ofBijective ρ he.bijective).toHomeomorphOfContinuousClosed hc
      (fun _ hs=>(hs.isCompact.image hc).isClosed)
  let E:=Equiv.ofBijective (here i α β) (here_exact i α β)
  let y:GI→Geom α β:=fun g=>if h:g∈(cutField χ).fixingSubgroup then
    E.symm (x (w.symm ⟨g,h⟩)) else 0
  have read (σ:Γ (cutField χ)) : here i α β (y (ρ σ).val)=x σ:=by
    dsimp only [y]
    rw [dite_eq_left (ρ σ).property]
    change E (E.symm (x (w.symm (w σ))))=x σ
    rw [E.apply_symm_apply,w.symm_apply_apply]
  have hz (g:GI) (h:χ g≠1):y g=0:=by
    have h':g∉(cutField χ).fixingSubgroup:=by rw [cut_fixing];exact h
    exact dite_eq_right h'
  have inj:=(here_exact i α β).1
  refine ⟨y,⟨hz,?_,?_,?_,?_⟩,read⟩
  · intro g hg f hf
    obtain ⟨σ,rfl⟩:=reached he hg
    obtain ⟨τ,rfl⟩:=reached he hf
    apply inj
    rw [←Subgroup.coe_mul,←map_mul,read,hx,map_add,here_act he,read,read]
  · intro g
    by_cases h:g∈cutGroup χ
    · obtain ⟨σ,rfl⟩:=reached he h
      have hp:IsOpen ((cutField χ).fixingSubgroup:Set GI):=by rw [cut_fixing];exact cut_open _
      have hop:IsOpenMap (fun σ:Γ (cutField χ)=>(ρ σ).val):=
        hp.isOpenMap_subtype_val.comp w.isOpenMap
      refine Filter.Eventually.filter_mono (isOpenMap_iff_nhds_le.mp hop σ) ?_
      rw [Filter.eventually_map]
      exact (hl σ).mono fun τ hτ=>inj (by rw [read,read,hτ])
    have ho':IsOpen (cutGroup χ:Set GI)ᶜ:=((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isOpen_compl
    exact (ho'.eventually_mem h).mono fun a ha=>(hz a ha).trans (hz _ h).symm
  · intro g
    by_cases h:g∈cutGroup χ
    · obtain ⟨σ,rfl⟩:=reached he h
      apply inj
      rw [map_nsmul,read,hk,map_zero]
    rw [hz _ h,smul_zero]
  · intro g hg hu hv
    obtain ⟨σ,rfl⟩:=reached he hg
    apply inj
    rw [read,ho σ ⟨hu,hv⟩,map_zero]

theorem last_labels [Fact ℓ.Prime] [Fact r.Prime] {W:ℕ}
    (sm:RadicalFrame α β) (pk:Packet α β) (hd:CutData α β W ℓ χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F')
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (ht:Ceiling α β χ S r c)
    {I:Type} (x:I→Γ (cutField χ)→Geom (α:cutField χ) (β:cutField χ))
    (hx:∀j σ τ,x j (σ*τ)=act (α:cutField χ) (β:cutField χ) σ (x j τ)+x j σ)
    (hl:∀j,Loc (x j)) (hk:∀j σ,(2:ℕ)^e • x j σ=0)
    (ho:∀j,∀σ∈outside ρ r S,x j σ=0)
    (h₁:∀j,∃P:ReciprocalSums.Selmer.Geom ((β/α:ℚ):k),∀σ:Γ k,place pk F (x j (resGal F σ))=ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ P-P)
    (h₂:∀j,∃P:ReciprocalSums.Selmer.Geom ((β/α:ℚ):k),∀σ:Γ k,place pk F' (x j (resGal F' σ))=ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ P-P) :
    ∃φ:I→Fin (2^e),∀j l,φ j=φ l→∃Q:Geom (α:cutField χ) (β:cutField χ),
      (2:ℕ)^e • Q=0 ∧ ∀σ,act (α:cutField χ) (β:cutField χ) σ Q-Q=
        (2:ℕ)^(4+c^2) • (x j σ-x l σ):=by
  choose y hy hu using fun j=>relabel he hc (hx j) (hl j) (hk j) (ho j)
  have reg (j:I):toll c • y j∈(diagram α β).hcycles χ:=
    (hy j).register sm hd.cuts he.bijective.surjective hS hB ht
      (both_places pk he hf (hu j) (hy j).sum (h₁ j) (h₂ j))
  let X:I→(diagram α β).hcycles χ:=fun j=>⟨toll c • y j,reg j⟩
  have bound (j:I):(2:ℕ)^e • X j=0:=by
    apply Subtype.ext
    change (2:ℕ)^e • (toll c • y j)=0
    rw [smul_comm,show (2:ℕ)^e • y j=0 by funext σ;exact (hy j).cap σ,smul_zero]
  obtain ⟨φ,hφ⟩:=hd.marks X bound
  refine ⟨φ,fun j l hj=>?_⟩
  obtain ⟨Q,hq,hhQ⟩:=hφ j l hj
  have hQ:(diagram α β).hdiff χ ((2:ℕ) • Q)=(16:ℕ) • ((X j).val-(X l).val):=by
    rw [map_nsmul,hhQ,←mul_smul] <;> rfl
  have hkQ:(2:ℕ)^e • ((2:ℕ) • Q)=0:=by rw [smul_comm,hq,smul_zero]
  refine ⟨here i α β ((2:ℕ) • Q),by rw [←map_nsmul,hkQ,map_zero],fun σ=>?_⟩
  have hin:χ (ρ σ).val=1:=by
    change (ρ σ).val∈cutGroup χ
    rw [←cut_fixing]
    exact (ρ σ).property
  have hh:=congrFun hQ (ρ σ).val
  change (if χ (ρ σ).val=1 then act α β (ρ σ).val ((2:ℕ) • Q)-(2:ℕ) • Q else 0)=
    (16:ℕ) • ((toll c) • y j (ρ σ).val-(toll c) • y l (ρ σ).val) at hh
  rw [ite_eq_left hin] at hh
  change act α β (ρ σ).val ((2:ℕ) • Q)-(2:ℕ) • Q=
    (16:ℕ) • ((toll c) • y j (ρ σ).val-(toll c) • y l (ρ σ).val) at hh
  rw [←here_act he,←map_sub,hh,map_nsmul,map_sub,map_nsmul,map_nsmul,hu,hu,
      ←smul_sub,pow_add,mul_smul]
  rfl


end ReciprocalSums.CrossPrime.Triad.Bank
end
