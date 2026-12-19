import ReciprocalSums.LevelStructures.CrossKBSquash
import ReciprocalSums.PrimeSelection.CrossPHome
import ReciprocalSums.Descent.LocalOdd
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

open ReciprocalSums.WeilPairing.Descent (Split Cycle Core dyadic_core)
open ReciprocalSums.WeilPairing (Symbols UnitsAdd push times_nat twistedMap)
open ReciprocalSums.WeilPairing.Clock (Fit Dual headStep turn turn_zero turn_step turn_period turn_add loc_sum)
open Artin (act act_zero act_add act_one)

open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned anchor align dual_home transfer_test)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass (onto)
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {n e d r c ℓ:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F' : cutField χ→+*k} {S:Finset ℕ}
    {x y:Row (α:cutField χ) (β:cutField χ)} {s t:Γ (cutField χ)→ℕ}
    {hα:α≠0} {hm:β≠0} {hl:α≠β}
local notation "r₀" => ((β/α:ℚ):k)

def homeAt (α β:ℚ) (F:cutField χ→+*k) (x:Row (α:cutField χ) (β:cutField χ)) :
    Row (α:k) (β:k) := fun σ j=>convertAt α β F (x (resGal F σ) j)

theorem pass_eq {a:Γ ℚ} (ha:Aligned i F a) (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    (he:Intertwines i ρ) (x:Row (α:cutField χ) (β:cutField χ)) :
    pass dyad a⁻¹ (returnRow i α β A x)=homeAt α β F x := place_row ha A he x

theorem ready_at (he:Intertwines i ρ) (hρ:Continuous ρ) (F:cutField χ→+*k)
    (hx:Ready ⊤ t n e x) :
    Ready ⊤ (t ∘ resGal F) n e (homeAt α β F x):=by
  obtain ⟨A⟩:=anchor he hρ
  obtain ⟨a,ha⟩:=align i F
  have h:= (ready_home A he hx).at_place dyad a⁻¹
  have hh:∀σ,twistedRes dyad a⁻¹ σ∈cutGroup χ:=by
    intro σ
    change a⁻¹*resGal (Rat.castHom k) σ*(a⁻¹)⁻¹∈_
    rw [inv_inv];exact ha.inside he σ
  rw [onto hh,ha.place_clock A he,pass_eq ha A he] at h
  exact h

theorem at_center (pk:Packet α β) (he:Intertwines i ρ) (hρ:Continuous ρ) (F:cutField χ→+*k)
    (hx:Ready ⊤ t n e x) :
    ReciprocalSums.WeilPairing.Clock.Ready ⊤ (t ∘ resGal F) n e (locate pk F x):=
  squash_ready pk (ready_at he hρ F hx)

theorem against [Fact r.Prime] (pk:Packet α β) (h₀:r₀≠0) (h₁:r₀≠1)
    (he:Intertwines i ρ) (hρ:Continuous ρ)
    (hd:0<d) (hχ:Cuts (-(d:ℚ)) χ) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (co:Covers χ S r c α β hα hm hl) (hℓ:n*c^2≤ℓ) (hf:F≠F')
    (hs:Dual ⊤ t s n e) (hx:Ready ⊤ t n e x) (hy:Ready ⊤ s n e y)
    (hz:∀g∈outside ρ r S,x g=0 ∧ y g=0)
    (hw:locate pk F' x∈ReciprocalSums.DescentCohomology.Bank.Walls r₀ (t ∘ resGal F') n e) :
    ReciprocalSums.DescentCohomology.Bank.FiniteRow.Against h₀ h₁ (s ∘ resGal F)
      n e (locate pk F y) (((2:ℕ)^ℓ) • locate pk F x):=by
  obtain ⟨A⟩:=anchor he hρ
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨b,hb⟩:=align i F'
  have hm' : -(d:ℚ)<0:=neg_lt_zero.mpr (by exact_mod_cast hd)
  have hb':∀σ,twistedRes dyad b⁻¹ σ∈cutGroup χ:=by
    intro σ
    change b⁻¹*resGal (Rat.castHom k) σ*(b⁻¹)⁻¹∈_
    rw [inv_inv];exact hb.inside he σ
  have hn:χ a⁻¹≠χ b⁻¹:=by simpa only [map_inv,ne_eq,inv_inj] using ha.sign hb hf
  have hu:Unpriced χ S r (returnRow i α β A x) (returnRow i α β A y):=by
    intro p hp ho hq hr g hg hi
    exact ⟨vanish A hχ he hS hx (fun u v=>(hz u v).1) p ho hq hr g hg hi,
      vanish A hχ he hS hy (fun u v=>(hz u v).2) p ho hq hr g hg hi⟩

  have hw':pass dyad b⁻¹ (returnRow i α β A x)∈
      Walls (placeMap dyad α) (placeMap dyad β) ((t ∘ A.pull) ∘ twistedRes dyad b⁻¹) n e:=by
    rw [pass_eq hb A he,hb.place_clock A he]
    exact unsquash_wall pk (C:=homeAt α β F' x) hw
  have H:=co.against hm' hχ hb' hn (dual_home A hs) (ready_home A he hx)
    (ready_home A he hy) hu hw' hℓ
  rw [pass_eq ha A he,pass_eq ha A he,ha.place_clock A he] at H
  have J:=squash_against pk h₀ h₁ (ready_at he hρ F hx) ((ready_at he hρ F hy).scale _) H
  rw [map_nsmul] at J
  exact transfer_test _ _ (at_center pk he hρ F hx) (at_center pk he hρ F hy) J


end ReciprocalSums.CrossPrime.Triad.Bank
end
