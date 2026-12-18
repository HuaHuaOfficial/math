import DotsIsogenyMap

/-! CP131. Secant-line transport under the explicit quotient. The image
slope is r(λ−m/b), with b the original intercept. -/
namespace DotsCurve.Isog
variable {k : Type} [Field k] {m r x u z l b y : k}

def slope (m r l b : k) := r*(l-m/b)
def constant (m r l b : k) := r^3*(b+l*(1+m)+m*l^2/b)

theorem transport_line (hx : x≠0) (hb : b≠0) (hy : y=l*x+b)
    (he : y^2=x*(x-1)*(x-m)) :
    V m r x y = slope m r l b * U m r x + constant m r l b := by
  rw [hy] at he ⊢
  rw [V,U,slope,constant]
  field_simp
  linear_combination -r^3*m*he

theorem separated (hr : r≠0) (hx : x≠0) (hu : u≠0) (hd : x ≠ u) (ht : x*u ≠ m) :
    U m r x ≠ U m r u := by
  apply sub_ne_zero.mp
  rw [show U m r x-U m r u=r^2*(x-u)*(x*u-m)/(x*u) by unfold U; field_simp;ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr) (sub_ne_zero.mpr hd))
    (sub_ne_zero.mpr ht)) (mul_ne_zero hx hu)

theorem transport_sum (r : k) (hx : x≠0) (hu : u≠0) (hz : z≠0) (hb : b≠0)
    (hs : x+u+z=1+m+l^2) (hc : x*u+x*z+u*z=m-2*l*b) (hp : x*u*z=b^2) :
    U m r x+U m r u+U m r z = (slope m r l b)^2 - 2*r^2*(1+m) := by
  have hinv : m/x + m/u + m/z = m*(m-2*l*b)/(b^2) := by
    rw [←hc,←hp]
    field_simp
    ring
  unfold U
  calc
    _ = r^2*(x+u+z-3*(1+m)+(m/x+m/u+m/z)) := by ring
    _ = _ := by rw [hs,hinv,slope]; field_simp; ring

theorem intercept_ne (hx : x≠0) (hu : u≠0) (ht : x*u≠m)
    (hc : x*u+x*z+u*z=m-2*l*b) (hp : x*u*z=b^2) : b≠0 := by
  rintro rfl
  have hz : z=0 := (mul_eq_zero.mp (hp.trans (by simp))).resolve_left (mul_ne_zero hx hu)
  exact ht (by simpa [hz] using hc)

end DotsCurve.Isog
#print axioms DotsCurve.Isog.transport_line
#print axioms DotsCurve.Isog.transport_sum
