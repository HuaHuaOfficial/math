import DotsSwitchCoordinate

/-! CP169. Consecutive switches can use independently adapted bases.
A coherent pair of basis changes preserves the fiber dimension and
transports the integral comparison. -/
noncomputable section
namespace DotsCurve.Switch.Datum
open Matrix IsLocalRing

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
  {d e : Datum I R} {P Q : Matrix I I R}

structure Change (d e : Datum I R) (P Q : Matrix I I R) : Prop where
  left : IsUnit P.det
  right : IsUnit Q.det
  matrix : e.M = P * d.M * Q
  cycle : Q *ᵥ e.y = d.y
  adjoint : e.g ᵥ* P = d.g

theorem identical (d : Datum I R) : Change d d 1 1 :=
  ⟨by simp,by simp,by simp,by simp,by simp⟩

theorem Change.integral (h : Change d e P Q) (he : e.Integral) : d.Integral := by
  obtain ⟨t,ht⟩ := he
  refine ⟨t*P.det*Q.det,fun u ℓ => ?_⟩
  have h₁ : e.numerator (P *ᵥ u) (ℓ ᵥ* Q) = d.numerator u ℓ := by
    rw [numerator,numerator,dotProduct_mulVec,h.adjoint,←dotProduct_mulVec,h.cycle]
  have h₂ : e.denominator (P *ᵥ u) (ℓ ᵥ* Q) = P.det * d.denominator u ℓ * Q.det := by
    rw [denominator,denominator,h.matrix,←det_mul,←det_mul,Matrix.mul_add,Matrix.add_mul,
      mul_vecMulVec,vecMulVec_mul]
  rw [←h₁,ht,h₂]
  ring

theorem Change.excess [IsLocalRing R] (h : Change d e P Q) : e.excess = d.excess := by
  let f := residue R
  have hp : IsUnit (P.map f).det := by
    simpa only [RingHom.map_det,RingHom.mapMatrix_apply] using h.left.map f
  have hq : IsUnit (Q.map f).det := by
    simpa only [RingHom.map_det,RingHom.mapMatrix_apply] using h.right.map f
  have he : (e.M.map f).rank = (d.M.map f).rank := by
    rw [h.matrix,Matrix.map_mul,Matrix.map_mul,rank_mul_eq_left_of_isUnit_det _ _ hq,
      rank_mul_eq_right_of_isUnit_det _ _ hp]
  have add (x : Datum I R) : (x.M.map f).rank + x.excess = Fintype.card I := by
    rw [←Module.finrank_pi (ResidueField R) (ι:=I)]
    exact (Center.fiber x.M f).finrank_range_add_finrank_ker
  exact Nat.add_left_cancel (show (d.M.map f).rank + e.excess = (d.M.map f).rank + d.excess by
    rw [←he,add,he,add])

end DotsCurve.Switch.Datum
#print axioms DotsCurve.Switch.Datum.Change.integral
#print axioms DotsCurve.Switch.Datum.Change.excess