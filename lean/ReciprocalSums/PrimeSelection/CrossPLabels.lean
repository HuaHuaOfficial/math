import ReciprocalSums.PrimeSelection.CrossPSecond
import ReciprocalSums.PrimeSelection.CrossPRate
import ReciprocalSums.LevelStructures.CrossKBMeter
import ReciprocalSums.DescentConditions.CrossDBalance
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


open ReciprocalSums.CrossDyad (Matches)
theorem first_labels [Fact r.Prime] (sm:RadicalFrame α β) (pk:Packet α β) (hd:0<d)
    (hχ:Cuts (-(d:ℚ)) χ) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Continuous ρ) (hf:F≠F')
    (hs:Signed r s ψ) (hr:Odd r) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hg:cyclo 2 g) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hl:Matches l)
    (hc:Ceiling α β χ S r c) (hh:e+(n+1+b)≤h)
    (hD:Settled pk ρ r S (dial (inverse_address ρ ψ)) F F' h (n+1+b) e D)
    (hv:Valued (β/α) l ((dial (inverse_address ρ ψ)) ∘ resGal F) n b e j (locate pk F D))
    {I:Type} (X:I→Row (α:cutField χ) (β:cutField χ))
    (hX:∀i,Pledge (outside ρ r S) (dial (ψ.comp ρ)) (n+1+b) e (X i))
    (hF:∀i,locate pk F' (X i)∈ReciprocalSums.DescentCohomology.Bank.Walls ((β/α:ℚ):k) ((dial (ψ.comp ρ)) ∘ resGal F') (n+1+b) e) :
    ∃φ:I→Fin (2^(e*b)),∀u v,φ u=φ v→
      Settled pk ρ r S (dial (ψ.comp ρ)) F F' h (n+1+b) e
        ((2:ℕ)^(meter_cost n b c j) • (X u-X v)):=by
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨Y,hY,hm,Q,P,hQ,hp,hq⟩:=hv
  have hval:(1/2:ℝ)^(j+4*b)≤‖l ((16:ℕ)^b • P)‖:=by
    rw [show (16:ℕ)^b=2^(4*b) by rw [pow_mul];rfl,map_nsmul,nsmul_eq_mul,norm_mul,
      Nat.cast_pow,Nat.cast_ofNat,norm_pow,FiveTermTwo.norm_two,pow_add,mul_comm ((1/2:ℝ)^j)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hroot:(2:ℕ)^e • ((16:ℕ)^b • Q)=ReciprocalSums.Selmer.base ((β/α:ℚ):k) ((16:ℕ)^b • P):=by
    rw [smul_comm _ _ Q,hQ,base_scale]
  have hpoint (σ:Γ k) :
      ((16:ℕ)^b • (locate pk F D-Y)) σ n=ReciprocalSums.Selmer.act ((β/α:ℚ):k) σ ((16:ℕ)^b • Q)-(16:ℕ)^b • Q:=by
    change (16:ℕ)^b • ((locate pk F D-Y) σ n)=ReciprocalSums.Selmer.actHom ((β/α:ℚ):k) σ _-_
    rw [hq,map_nsmul,smul_sub]
    rfl
  have co:Covers χ S r c α β (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne.symm:=by
    apply of_prices (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne.symm
    intro q _ ho hq
    exact hc q (Or.symm (Finset.mem_insert.mp hq)) ho
  have hoop (σ:Γ k):(local_axis ρ ψ F σ).toAdd+((local_axis ρ ψ F)⁻¹ σ).toAdd=0:=
    add_neg_cancel _
  obtain ⟨φ,hφ⟩:=meter (T:=dial (ψ.comp ρ)) (U:=dial (inverse_address ρ ψ))
    (t:=local_axis ρ ψ F) (u:=(local_axis ρ ψ F)⁻¹)
    he hρ hd hχ hS sm pk co hf (direct_dual hρ hs hh) hD.hold.ready hD.hold.clean
    rfl rfl hg (axis_near hρ hs F).1 (axis_near hρ hs F).2 hoop
    (axis_tame he ha hs hr) hZ hh hD.left hY hm hl hval hroot hpoint
    X (fun u=>(hX u).ready) (fun u=>(hX u).clean) hF
  refine ⟨φ,fun u v huv=>⟨((hX u).sub (hX v)).scale _,?_,?_⟩⟩
  · rw [map_nsmul]
    exact hφ u v huv
  rw [map_nsmul,map_sub]
  exact AddSubgroup.nsmul_mem _ (Core.wall (β/α) _ hh
    (AddSubgroup.sub_mem _ (hF u) (hF v))) _


end ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
end
