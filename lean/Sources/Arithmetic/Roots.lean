import DotsCurve

/-!
# Rational functions extracting the two Kummer square roots

At a zero of the duplication numerator the branch value is taken directly
from the half point. This avoids cancelling a vanishing quantity.
-/
noncomputable section
namespace AstraSelmer
open DotsCurve WeierstrassCurve
variable {k : Type*} [Field k] [DecidableEq k] [CharZero k] {m x y d e : k}

def radial (d x y : k) := if y=0 then 1 else if x^2=d then x else (x^2-d)/(2*y)

def roots : Points m → k × k
  | .zero => (1,1)
  | .some x y _ => (radial m x y, radial (1-m) (x-1) y)

omit [CharZero k] in
@[simp] theorem roots_zero : roots (0 : Points m) = (1,1) := rfl
omit [CharZero k] in
@[simp] theorem roots_some (h : (E m).Nonsingular x y) :
    roots (.some x y h) = (radial m x y, radial (1-m) (x-1) y) := rfl

theorem radial_sq (hy : y≠0) :
    radial d x y ^ 2 = adjusted d ((x^2-d)^2/(2*y)^2) := by
  by_cases h : x^2=d
  · simp [radial,hy,h,adjusted]
  have hn : (x^2-d)^2/(2*y)^2 ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h))
      (pow_ne_zero _ (mul_ne_zero (by norm_num) hy))
  simp only [radial,hy,h,ite_false,adjusted,hn,div_pow]

theorem roots_sq (R : Points m) :
    (roots R).1 ^ 2 = (pair (R+R)).1 ∧ (roots R).2 ^ 2 = (pair (R+R)).2 := by
  cases R with
  | zero =>
    change (1:k)^2=1 ∧ (1:k)^2=1
    simp
  | some x y h =>
    by_cases hy : y=0
    · have he : y = (E m).negY x y := by rw [hy,neg_y,neg_zero]
      rw [Affine.Point.add_self_of_Y_eq he,pair_zero,roots_some]
      simp [radial,hy]
    have he : y ≠ (E m).negY x y := by
      rw [neg_y]
      exact fun hzero => hy (by linear_combination hzero/2)
    have hx : (E m).addX x x ((E m).slope x x y y) = (x^2-m)^2/(2*y)^2 := by
      rw [Affine.addX_self_of_Y_ne h.1 he,Affine.den_duplication_eq h.1]
      simp only [E,b₄,b₆,b₈]
      ring
    have hx1 : (E m).addX x x ((E m).slope x x y y)-1 =
        ((x-1)^2-(1-m))^2/(2*y)^2 := by
      rw [hx]
      field_simp
      linear_combination -4*(equation.mp h.1)
    rw [Affine.Point.add_self_of_Y_ne he,pair_some,roots_some]
    constructor
    · change radial m x y ^ 2 = adjusted m _
      rw [hx,radial_sq hy]
    · change radial (1-m) (x-1) y ^ 2 = adjusted (1-m) _
      rw [hx1,radial_sq hy]

theorem roots_ne (hm : m≠0) (hl : m≠1) (R : Points m) :
    (roots R).1 ≠ 0 ∧ (roots R).2 ≠ 0 := by
  obtain ⟨h1,h2⟩ := roots_sq R
  obtain ⟨n1,n2⟩ := pair_ne hm hl (R+R)
  exact ⟨fun h => n1 (by rw [←h1,h];ring),fun h => n2 (by rw [←h2,h];ring)⟩

theorem radial_same (hd : d≠0) (hx : x≠0) (hy : y≠0) :
    radial d (d/x) (-d*y/x^2) = radial d x y := by
  have hy' := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) hy) (pow_ne_zero 2 hx)
  by_cases he : x^2=d
  · rw [show d/x=x by rw [div_eq_iff hx]; linear_combination -he]
    rw [radial,ite_eq_right hy',ite_eq_left he,radial,ite_eq_right hy,ite_eq_left he]
  have he' : (d/x)^2 ≠ d := by
    intro h
    rw [div_pow,div_eq_iff (pow_ne_zero _ hx)] at h
    apply he
    apply mul_left_cancel₀ hd
    linear_combination -h
  simp only [radial,hy,hy',he,he',ite_false]
  field_simp
  ring

theorem radial_flip (hd : d-e^2≠0) (hx : x-e≠0) (hy : y≠0) :
    radial d ((e*x-d)/(x-e)) ((d-e^2)*y/(x-e)^2) = -radial d x y := by
  have hy' := div_ne_zero (mul_ne_zero hd hy) (pow_ne_zero 2 hx)
  by_cases he : x^2=d
  · have hp : (e*x-d)/(x-e) = -x := by
      rw [div_eq_iff hx]
      linear_combination he
    rw [hp]
    simp [radial,hy,hy',he]
  have he' : ((e*x-d)/(x-e))^2 ≠ d := by
    intro h
    rw [div_pow,div_eq_iff (pow_ne_zero _ hx)] at h
    apply he
    apply mul_left_cancel₀ hd
    linear_combination -h
  simp only [radial,hy,hy',he,he',ite_false]
  field_simp
  ring

end AstraSelmer
#print axioms AstraSelmer.roots_sq
#print axioms AstraSelmer.radial_same
#print axioms AstraSelmer.radial_flip
