import ReciprocalSums.PrimeSelection.CrossPMirror
import ReciprocalSums.PrimeSelection.CrossPSwing
import ReciprocalSums.DescentCohomology.CTProng
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube
open ReciprocalSums.Selmer (Γ Ω Quad resGal Cuts)
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (align)
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index dial inverse_address local_axis axis_at Valued clock axis_tame axis_near
  inverse_near opposite_dual opposite_at direct_dual meter_cost base_scale)
open Artin (act)
open ReciprocalSums.CrossDyad.Node (Core)
open Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {h r e n b j c d:ℕ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {b₀:GI} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {l:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+k} {Z:Points (α:C) (β:C)→+C}
    {D:Row (α:cutField χ) (β:cutField χ)}


theorem second_table (sm:RadicalFrame α β) (pk:Packet α β) (hd:0<d) (hχ:Cuts (-(d:ℚ)) χ)
    (he:Intertwines i ρ) (hρ:Continuous ρ) (hf:F≠F')
    (hs:Signed r s ψ) (hr:Odd r) (hB:divisors (Geometry.bad α β)⊆S)
    (hg:cyclo 2 g) (hZ:Triad.NormalLog (α:=α) (β:=β) Z)
    (hh:e+(n+1+b+1)≤h)
    (hD:Settled pk ρ r S (dial (inverse_address ρ ψ)) F F' h (n+1+b+1) e D)
    (hv:Valued (β/α) l ((dial (inverse_address ρ ψ)) ∘ resGal F) (n+1) b e j (locate pk F D))
    (ht:∃P:Geom (α:cutField χ) (β:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,D σ (n+1+b)=act (α:cutField χ) (β:cutField χ) σ P-P) :
    ∃Y:Row (α:cutField χ) (β:cutField χ),Settled pk ρ r S (dial (ψ.comp ρ)) F F' h (n+1+b) e Y ∧
      Valued (β/α) l ((dial (ψ.comp ρ)) ∘ resGal F') (n+1) b e (j+4) (locate pk F' Y):=by
  have hn:-(d:ℚ)<0:=neg_neg_of_pos (by exact_mod_cast hd)
  obtain ⟨Y,hY,hO,h₂,h₁,hW⟩:=mirror pk hn hχ he hρ hf hs hD.hold.ready hD.hold.clean
  obtain ⟨P,hP,hp⟩:=hW ht
  have hc:(dial (ψ.comp ρ)) ∘ resGal F'=(dial (inverse_address ρ ψ)) ∘ resGal F:=opposite_at he hs hf
  have hc':(dial (ψ.comp ρ)) ∘ resGal F=(dial (inverse_address ρ ψ)) ∘ resGal F':=opposite_at he hs hf.symm
  have hw:locate pk F Y-locate pk F' D∈ReciprocalSums.DescentCohomology.Bank.Walls ((β/α:ℚ):k) ((dial (ψ.comp ρ)) ∘ resGal F) (n+1+b+1) e:=h₁
  have hS:Settled pk ρ r S (dial (ψ.comp ρ)) F F' h (n+1+b+1) e Y:=by
    refine ⟨⟨hY,hO⟩,?_,?_⟩
    · have hv':=Core.wall (β/α) ((dial (ψ.comp ρ)) ∘ resGal F) hh hw
      rw [hc'] at hv' ⊢
      have hleft:=(Core _ _ _ _ _).add_mem hv' hD.right
      rwa [sub_add_cancel] at hleft
    rw [hc,h₂]
    exact hD.left
  have hz:Valued (β/α) l ((dial (ψ.comp ρ)) ∘ resGal F') (n+1) b e j (locate pk F' Y):=by
    rw [hc,h₂]
    exact hv
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨a',ha'⟩:=align i F'
  exact Settled.swing (T:=dial (ψ.comp ρ)) (U:=dial (inverse_address ρ ψ))
    (t:=local_axis ρ ψ F) (u:=local_axis ρ ψ F') pk hg
    rfl (axis_near hρ hs F).1 (axis_tame he ha hs hr)
    rfl (axis_near hρ hs F').1 (axis_tame he ha' hs hr)
    hZ hh (quiet_signed sm he hB hs _) (opposite_dual hρ hs hh) hS hz hP
    (fun σ=>(hp σ).symm)


end ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
end
