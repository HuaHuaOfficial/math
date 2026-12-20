import ReciprocalSums.SelmerCompanions.JModel
import ReciprocalSums.Arithmetic.Roots

/-! Rational coordinate identities for the quotient E → J and the map back.
    Only the horizontal coordinates are needed, including at branch points. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Transfer
open ReciprocalSums.EllipticCurves WeierstrassCurve
open ReciprocalSums.SelmerCompanions (J)
variable {k : Type*} [Field k] [CharZero k] {m x y u v : k}

theorem old_square (h : (E m).Nonsingular x y)
    (hu : x*u=(x-1)*(x-m)) : y^2=x^2*u := by
  rw [ReciprocalSums.EllipticCurves.equation.mp h.1,mul_assoc,← hu]
  ring

theorem new_square (h : (J m (-1)).Nonsingular u v) :
    v^2=u*((u+1+m)^2-4*m) := by
  rw [ReciprocalSums.SelmerCompanions.equation.mp h.1]
  ring

theorem link_horizontal (h : (E m).Nonsingular x y)
    (j : (J m (-1)).Nonsingular u v)
    (hu : x*u=(x-1)*(x-m)) (hx : x≠0) (hn : u≠0) :
    (x^2-m)^2/(2*y)^2 = v^2/(2*u)^2 := by
  have hl : x*(u+1+m)=x^2+m := by linear_combination hu
  have hk : (x^2-m)^2=x^2*((u+1+m)^2-4*m) := by
    rw [mul_sub,← mul_pow,hl]
    ring
  rw [hk,mul_pow,old_square h hu,new_square j]
  field_simp

theorem link_double (j : (J m (-1)).Nonsingular u v)
    (hu : u≠0) (hv : v≠0) :
    v^2/(2*u)^2 * ((u^2-(-1:k)^2*(1-m)^2)^2 / (2*v)^2) =
      (v^2/(2*u)^2-1)*(v^2/(2*u)^2-m) := by
  calc
    _ = (u^2-(1-m)^2)^2/(16*u^2) := by
      rw [neg_sq,one_pow,one_mul]
      field_simp
      <;> ring
    _ = _ := by
      rw [new_square j]
      field_simp
      <;> ring

variable [DecidableEq k]

theorem old_duplicate (h : (E m).Nonsingular x y) (he : y ≠ (E m).negY x y) :
    (E m).addX x x ((E m).slope x x y y) = (x^2-m)^2/(2*y)^2 := by
  rw [Affine.addX_self_of_Y_ne h.1 he,Affine.den_duplication_eq h.1]
  simp only [E,b₄,b₆,b₈]
  ring

end ReciprocalSums.Transfer
