import ReciprocalSums.SelmerCompanions.JSplit
import ReciprocalSums.Arithmetic.Roots

/-! The quotient by (0,0) on the selected Legendre model.
    Formulas include the point at infinity and the exceptional root. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves WeierstrassCurve
open ReciprocalSums.SelmerCompanions (J)
variable {k : Type*} [Field k] {m x y u v D : k}

def X (m x : k) := (x-1)*(x-m)/x
def Y (m x y : k) := y*(x^2-m)/x^2

theorem X_eq (m : k) (hx : x≠0) : X m x=x-(1+m)+m/x := by
  unfold X
  field_simp
  ring

theorem X_mul (m : k) (hx : x≠0) : x*X m x=(x-1)*(x-m) := by
  unfold X
  field_simp

theorem old_Y (h : (E m).Nonsingular x y) (hx : x≠0) :
    y^2=x^2*X m x := by
  rw [equation.mp h.1,mul_assoc,← X_mul m hx]
  ring

theorem new_Y (h : (E m).Nonsingular x y) (hx : x≠0) :
    Y m x y ^2=X m x*((X m x+1+m)^2-4*m) := by
  have hl : x*(X m x+1+m)=x^2+m := by linear_combination X_mul m hx
  have hk : (x^2-m)^2=x^2*((X m x+1+m)^2-4*m) := by
    rw [mul_sub,← mul_pow,hl]
    ring
  rw [Y,div_pow,mul_pow,old_Y h hx,hk]
  field_simp
  <;> ring

variable [CharZero k] (hm : m≠0) (hl : m≠1) (hd : D= -1)

include hm hl hd in
theorem mapped (h : (E m).Nonsingular x y) (hx : x≠0) :
    (J m D).Nonsingular (X m x) (Y m x y) := by
  subst D
  rw [ReciprocalSums.SelmerCompanions.smooth hm hl (by norm_num),new_Y h hx]
  ring

variable [DecidableEq k]

def phi : Points m → ReciprocalSums.SelmerCompanions.Points m D
  | .zero => .zero
  | .some x y h =>
    if hx : x=0 then 0 else .some (X m x) (Y m x y) (mapped hm hl hd h hx)

@[simp] theorem at_zero : phi hm hl hd 0=0 := rfl
@[simp] theorem at_root (h : (E m).Nonsingular 0 y) :
    phi hm hl hd (.some 0 y h)=0 := by simp [phi]

theorem at_some (h : (E m).Nonsingular x y) (hx : x≠0) :
    phi hm hl hd (.some x y h)=.some (X m x) (Y m x y) (mapped hm hl hd h hx) := by
  simp only [phi,dif_neg hx]

theorem kernel (P : Points m) (hp : phi hm hl hd P=0) : P+P=0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x=0
    · have hy : y=0 := by
        have he := equation.mp h.1
        rw [hx,zero_mul,zero_mul] at he
        exact sq_eq_zero_iff.mp he
      exact Affine.Point.add_self_of_Y_eq (by rw [neg_y,hy,neg_zero])
    rw [at_some hm hl hd h hx] at hp
    exact (Affine.Point.some_ne_zero _ hp).elim

end ReciprocalSums.IsogenyArithmetic
