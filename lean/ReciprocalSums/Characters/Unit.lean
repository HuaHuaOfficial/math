import ReciprocalSums.Diophantine.ResidualEuler
import ReciprocalSums.Diophantine.HorizontalUnit
import ReciprocalSums.Characters.Test

/-! Comparison at u=0 from the undepleted unit and
the scalar residual factors. Neither the residual order nor
the unit quotient it forces is assumed. The actual origin of
the factorizations, and the undepleted unit, remain inputs. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Horizontal
open PowerSeries IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O]

theorem residue_two (h₂ : (2:O) ∈ maximalIdeal O) : CharP (ResidueField O) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  have h := (residue_eq_zero_iff (2:O)).mpr h₂
  simpa only [Nat.cast_ofNat,map_ofNat] using h

def ResidualEdges (L B : Sheet O) : Prop :=
  ∃ (d a b v w : PowerSeries O) (α β : PowerSeries (ResidueField O))
    (ρ : ℤ_[2] →+* ResidueField O) (S : Finset ℕ) (z : ℕ → ℤ_[2]),
    d ≠ 0 ∧ IsUnit v ∧ IsUnit w ∧ edge L = d*v*a ∧ edge B = d*w*b ∧
    IsUnit α ∧ IsUnit β ∧ (∀ q ∈ S, Odd q) ∧ (∀ q ∈ S, z q ≠ 0) ∧
    PowerSeries.map (residue O) a = α * arithmetic ρ S z ∧
    PowerSeries.map (residue O) b = β * measures ρ S z

theorem ResidualEdges.compare {L B : Sheet O} (h : ResidualEdges L B)
    (h₂ : (2:O) ∈ maximalIdeal O) : EdgeComparison L B := by
  let _ := residue_two h₂
  obtain ⟨d,a,b,v,w,α,β,ρ,S,z,hd,hv,hw,hL,hB,ha,hb,hq,hz,hA,hM⟩ := h
  apply edge_of_factors hd hv hw hL hB
  · rw [edgeOrder,hA,order_mul,order_zero_of_isUnit ha,zero_add,arithmetic_order ρ hz]
    exact ENat.natCast_ne_top _
  rw [edgeOrder,edgeOrder,hM,hA,same_product ρ hq,order_mul,order_mul,
    order_zero_of_isUnit ha,order_zero_of_isUnit hb]

end ReciprocalSums.EllipticCurves.Horizontal
namespace ReciprocalSums.EllipticCurves.Horizontal
open PowerSeries IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] [IsAdicComplete (maximalIdeal O) O]

theorem character_unit (h₂ : (2:O) ∈ maximalIdeal O) {L B : Sheet O}
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0)
    (hB : HorizontalDivisibility h₂ L B) (hr : ResidualEdges L B) :
    ∃ q : Sheet O, IsUnit q ∧ B = L*q :=
  integral_unit h₂ hL (high_of_characters h₂ hB) (hr.compare h₂)

end ReciprocalSums.EllipticCurves.Horizontal
