import AstraIsoFormula

/-! The image of a nonvertical secant is a line on the target
    with slope L−m/c, where c is the original intercept. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraIso
open DotsCurve WeierstrassCurve
variable {k : Type*} [Field k] {m x y u v z L c : k}

theorem distinct (hx : x≠0) (hu : u≠0) (hne : x≠u) (hm : x*u≠m) :
    X m x ≠ X m u := by
  rw [X_eq m hx,X_eq m hu]
  intro he
  field_simp at he
  apply mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hm)
  linear_combination he

theorem int_nonzero (h : (E m).Nonsingular x y) (j : (E m).Nonsingular u v)
    (hx : x≠0) (hu : u≠0) (hne : X m x ≠ X m u)
    (hc : y=L*x+c) (hd : v=L*u+c) : c≠0 := by
  intro e
  rw [e,add_zero] at hc hd
  have h₁ : L^2=X m x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [← old_Y h hx,hc,mul_pow,mul_comm]
  have h₂ : L^2=X m u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    rw [← old_Y j hu,hd,mul_pow,mul_comm]
  exact hne (h₁.symm.trans h₂)

theorem vieta (h : (E m).Nonsingular x y) (j : (E m).Nonsingular u v) (hne : x≠u)
    (hc : y=L*x+c) (hd : v=L*u+c) (hz : z=L^2+(1+m)-x-u) :
    (x+u)*z+x*u=m-2*L*c ∧ x*u*z=c^2 := by
  have hx := equation.mp h.1
  have hu := equation.mp j.1
  rw [hc] at hx
  rw [hd] at hu
  subst z
  have hr : (x+u)*(L^2+(1+m)-x-u)+x*u=m-2*L*c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hx-hu
  exact ⟨hr,by linear_combination x*hr-hx⟩

def slope (m L c : k) := L-m/c
def offset (m L c : k) := c+(1+m)*L+m*L^2/c

theorem line (h : (E m).Nonsingular x y) (hx : x≠0) (hc : c≠0) (he : y=L*x+c) :
    Y m x y = slope m L c * X m x + offset m L c := by
  have hn := equation.mp h.1
  rw [he] at hn
  rw [he,X_eq m hx,slope,offset,Y]
  field_simp
  linear_combination -m*hn

theorem horizontal (hx : x≠0) (hu : u≠0) (hz : z≠0) (hc : c≠0)
    (hs : z=L^2+(1+m)-x-u) (hs' : (x+u)*z+x*u=m-2*L*c) (hp : x*u*z=c^2) :
    X m z=(slope m L c)^2-2*(1+m)-X m x-X m u := by
  have hslope : (slope m L c)^2 = L^2+(m/x+m/u+m/z) := by
    calc
      _ = L^2+m*(m-2*L*c)/c^2 := by unfold slope;field_simp;ring
      _ = _ := by rw [← hs',← hp];field_simp;ring
  rw [X_eq m hz,X_eq m hx,X_eq m hu,hslope]
  linear_combination hs

end G5.AstraIso
#print axioms G5.AstraIso.line
#print axioms G5.AstraIso.vieta
#print axioms G5.AstraIso.horizontal

