import ReciprocalSums.Arithmetic.Quadratic
import ReciprocalSums.Arithmetic.Torsion
import ReciprocalSums.Arithmetic.Roots

/-!
# Translation signs on the two Kummer roots
-/
noncomputable section
namespace ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves WeierstrassCurve
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] {m : k}
    (hm : m≠0) (hl : m≠1)

theorem translate_zero (R : Points m) (hn : R+R ≠ 0) :
    roots (R+T₀ hm hl) = ((roots R).1,-(roots R).2) := by
  cases R with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y≠0 := fun e => hn (Affine.Point.add_self_of_Y_eq (by rw [neg_y,e,neg_zero]))
    have he := equation.mp h.1
    have hx : x≠0 := fun e => pow_ne_zero 2 hy (by rw [he,e]; ring)
    have hX : (E m).addX x 0 ((E m).slope x 0 y 0) = m/x := by
      rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addX,E,zero_mul,sub_zero,add_zero]
      field_simp
      linear_combination he
    have hY : (E m).addY x 0 y ((E m).slope x 0 y 0) = -m*y/x^2 := by
      rw [Affine.addY,neg_y,Affine.negAddY,hX,Affine.slope_of_X_ne hx]
      field_simp
      ring
    rw [T₀,Affine.Point.add_of_X_ne hx,roots_some,roots_some,hX,hY]
    refine Prod.ext (radial_same hm hx hy) ?_
    change radial (1-m) (m/x-1) (-m*y/x^2) = -radial (1-m) (x-1) y
    have h1 : 1-m-(-1:k)^2≠0 := by simpa using (neg_ne_zero.mpr hm)
    have h2 : x-1-(-1:k)≠0 := by simpa using hx
    have ht := radial_flip h1 h2 hy
    rw [show x-1-(-1:k)=x by ring,show 1-m-(-1:k)^2= -m by ring,
      show ((-1:k)*(x-1)-(1-m))/x = m/x-1 by field_simp; ring] at ht
    exact ht

theorem translate_one (R : Points m) (hn : R+R ≠ 0) :
    roots (R+T₁ hm hl) = (-(roots R).1,(roots R).2) := by
  cases R with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y≠0 := fun e => hn (Affine.Point.add_self_of_Y_eq (by rw [neg_y,e,neg_zero]))
    have he := equation.mp h.1
    have hx : x≠1 := fun e => pow_ne_zero 2 hy (by rw [he,e]; ring)
    have hx' := sub_ne_zero.mpr hx
    have hX : (E m).addX x 1 ((E m).slope x 1 y 0) = (x-m)/(x-1) := by
      rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addX,E,zero_mul,sub_zero,add_zero]
      field_simp
      linear_combination he
    have hY : (E m).addY x 1 y ((E m).slope x 1 y 0) = -(1-m)*y/(x-1)^2 := by
      rw [Affine.addY,neg_y,Affine.negAddY,hX,Affine.slope_of_X_ne hx]
      field_simp
      ring
    rw [T₁,Affine.Point.add_of_X_ne hx,roots_some,roots_some,hX,hY]
    apply Prod.ext
    · change radial m ((x-m)/(x-1)) (-(1-m)*y/(x-1)^2) = -radial m x y
      have h1 : m-(1:k)^2≠0 := by simpa using (sub_ne_zero.mpr hl)
      have ht := radial_flip h1 hx' hy
      rw [one_mul,show m-(1:k)^2= -(1-m) by ring] at ht
      exact ht
    · change radial (1-m) ((x-m)/(x-1)-1) (-(1-m)*y/(x-1)^2) = radial (1-m) (x-1) y
      rw [show (x-m)/(x-1)-1=(1-m)/(x-1) by field_simp;ring]
      exact radial_same (sub_ne_zero.mpr hl.symm) hx' hy

theorem translate_torsion (R : Points m) (hn : R+R ≠ 0) (u v : ℤˣ) :
    roots (R+torsion hm hl u v) =
      (sign k u * (roots R).1,sign k v * (roots R).2) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · simp
  · simp [translate_zero hm hl R hn]
  · simp [translate_one hm hl R hn]
  · have ht : R+T₁ hm hl+(R+T₁ hm hl) ≠ 0 := by
      rw [add_add_add_comm,t1_double,add_zero]
      exact hn
    rw [tornn,←t10,←add_assoc,translate_zero hm hl _ ht,translate_one hm hl _ hn]
    simp

end ReciprocalSums.Selmer
