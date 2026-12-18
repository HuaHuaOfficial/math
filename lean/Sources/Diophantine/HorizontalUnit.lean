import DotsHighTests

/-! CP146. The reverse inequality needed at the center.  Strict
divisibility on horizontal fibers gives an integral quotient.  Even
a one-sided residual order bound on the de-depleted edge forces that
quotient to be a unit. The common factor can be a nonunit divisible by 2. -/
noncomputable section
namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries

variable {O : Type*} [CommRing O] [IsLocalRing O]

def edge : Sheet O →+* PowerSeries O := PowerSeries.map constantCoeff

def edgeOrder (f : PowerSeries O) := order (PowerSeries.map (residue O) f)

omit [IsLocalRing O] in
theorem edge_unit {q : Sheet O} : IsUnit (edge q) ↔ IsUnit q := by
  unfold edge
  rw [isUnit_iff_constantCoeff,constant_map,
    isUnit_iff_constantCoeff (φ:=q),isUnit_iff_constantCoeff]

theorem edge_order_mul (a b : PowerSeries O) :
    edgeOrder (a*b) = edgeOrder a + edgeOrder b := by
  unfold edgeOrder
  rw [map_mul,order_mul]

theorem unit_of_order {q : PowerSeries O} (h : edgeOrder q = 0) : IsUnit q := by
  rw [isUnit_iff_constantCoeff]
  by_contra hq
  have hc : residue O (constantCoeff q) = 0 := (residue_eq_zero_iff _).mpr hq
  exact (order_ne_zero_iff_constCoeff_eq_zero.mpr ((constant_map _ _).trans hc)) h

theorem order_of_unit {q : PowerSeries O} (h : IsUnit q) : edgeOrder q = 0 :=
  order_zero_of_isUnit (h.map _)

def EdgeComparison (L B : Sheet O) : Prop :=
  ∃ d a b : PowerSeries O, d ≠ 0 ∧ edge L = d*a ∧ edge B = d*b ∧
    edgeOrder a ≠ ⊤ ∧ edgeOrder b ≤ edgeOrder a

theorem edge_of_factors {L B : Sheet O} {d a b v w : PowerSeries O} (hd : d ≠ 0)
    (hv : IsUnit v) (hw : IsUnit w) (hl : edge L = d*v*a) (hb : edge B = d*w*b)
    (ha : edgeOrder a ≠ ⊤) (h : edgeOrder b ≤ edgeOrder a) : EdgeComparison L B := by
  refine ⟨d,v*a,w*b,hd,hl.trans (mul_assoc _ _ _),hb.trans (mul_assoc _ _ _),?_ ,?_⟩
  · rwa [edge_order_mul,order_of_unit hv,zero_add]
  rwa [edge_order_mul,edge_order_mul,order_of_unit hv,order_of_unit hw,zero_add,zero_add]

theorem unit_quotient [IsDomain O] {L B q : Sheet O} (hc : EdgeComparison L B)
    (hq : B = L*q) : IsUnit q := by
  obtain ⟨d,a,b,hd,hl,hb,ha,h⟩ := hc
  have he : b = a * edge q := mul_left_cancel₀ hd (by rw [←hb,hq,map_mul,hl,mul_assoc])
  rw [he,edge_order_mul] at h
  apply edge_unit.mp
  apply unit_of_order
  exact le_bot_iff.mp ((ENat.add_le_add_iff_left ha).mp
    (show edgeOrder a + edgeOrder (edge q) ≤ edgeOrder a + 0 by rwa [add_zero]))

end DotsCurve.Horizontal

namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]

theorem integral_unit (h₂ : (2:O) ∈ maximalIdeal O) {L B : Sheet O}
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0)
    (hB : HighTests L B) (hc : EdgeComparison L B) :
    ∃ q : Sheet O, IsUnit q ∧ B = L*q := by
  obtain ⟨q,hq⟩ := integral_division h₂ hL hB
  exact ⟨q,unit_quotient hc hq,hq⟩

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.edge_of_factors
#print axioms DotsCurve.Horizontal.unit_quotient
#print axioms DotsCurve.Horizontal.integral_unit
