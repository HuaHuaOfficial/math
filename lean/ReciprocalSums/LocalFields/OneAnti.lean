import ReciprocalSums.LocalFields.OneDyadic
import ReciprocalSums.RayClassGroups.Transfer
import ReciprocalSums.TateModule.TateOdd

/-! The conjugation difference of a normalized character gives
a surjective anti-invariant two-adic character. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical Topology
variable {G B : Type*} [Group G] [CommGroup B] {H : Subgroup G} [H.Normal]
    {c : G} {χ : H →* B}

def anti (c : G) (χ : H →* B) : H →* B := χ / χ.comp (adj H c)

theorem anti_apply (s : H) : anti c χ s = χ s / χ (adj H c s) := rfl

theorem anti_inv (hc₂ : c^2=1) (s : H) :
    anti c χ (adj H c s) = (anti c χ s)⁻¹ := by
  rw [anti_apply,adj_inv s hc₂,anti_apply,inv_div]

theorem anti_outer (hc : c ∉ H) (hc₂ : c^2=1)
    (h₂ : ∀ g : G, g∉H → c*g∈H) {u : G} (hu : u ∉ H) (s : H) :
    anti c χ (adj H u s) = (anti c χ s)⁻¹ := by
  have he (x : H) : χ (adj H c x)=χ (adj H u x) := by
    apply mul_left_cancel (a:=χ x)
    exact (transfer_in hc hc₂ h₂ χ x.property).symm.trans
      (transfer_any hc hc₂ h₂ χ x.property hu)
  have hc' : χ (adj H c (adj H u s)) = χ s := by
    let y : H := ⟨c*u,h₂ u hu⟩
    have hh : adj H c (adj H u s)=y*s*y⁻¹ := by
      apply Subtype.ext
      change c*(u*s.val*u⁻¹)*c⁻¹=(c*u)*s.val*(c*u)⁻¹
      group
    rw [hh,map_mul,map_mul,map_inv,mul_comm (χ y),mul_assoc,mul_inv_cancel,mul_one]
  rw [anti_apply,anti_apply,hc',he s,inv_div]

theorem anti_unit {ψ : H →* Dyadic} {g : H}
    (h : ψ (g * adj H c g)=Multiplicative.ofAdd 1) :
    IsUnit (anti c ψ g).toAdd := by
  rw [map_mul] at h
  have he : (ψ g).toAdd + (ψ (adj H c g)).toAdd=1 :=
    congrArg Multiplicative.toAdd h
  apply unit_digit
  change digits 1 ((ψ g).toAdd-(ψ (adj H c g)).toAdd)=1
  rw [show (ψ g).toAdd-(ψ (adj H c g)).toAdd =
    1-2*(ψ (adj H c g)).toAdd by linear_combination he]
  rw [map_sub,map_one,map_mul,map_ofNat,show (2 : ZMod (2^1))=0 by decide,zero_mul,sub_zero]

variable [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [IsTopologicalGroup B]

theorem anti_continuous (c : G) (hc : Continuous χ) :
    Continuous (anti c χ) := by
  have ha : Continuous (adj H c) := by
    apply Continuous.subtype_mk
    fun_prop
  exact hc.div' (hc.comp ha)

end ReciprocalSums.OnePlace
