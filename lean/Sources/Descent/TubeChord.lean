import DotsCurve

/-! RR20a. The non-minimal Legendre chart at 2.
Put d=1-m, u=x-1, v=y-u.  Infinity has coordinates (s,w)=(0,0).
The chord is first computed on the actual group, including tangents,
then transported by s=-u/v, w=-1/v. No group law is postulated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DotsCurve.Center.Receiver.Tube
open WeierstrassCurve
variable {K : Type*} [Field K]

def Model (d u v : K) : Prop :=
  v^2 + 2*u*v = u^3 + d*(u^2+u)

def Chart (u v s w : K) : Prop := v*w = -1 ∧ s = u*w

def DiskEq (d s w : K) : Prop :=
  w = s^3 + 2*s*w + d*(s^2*w+s*w^2)

def tangentD (d s w z : K) : K := 1-2*s-d*(s^2+s*(w+z))
def tangentN (d s t z : K) : K := s^2+s*t+t^2+2*z+d*((s+t)*z+z^2)

def lead (d l : K) : K := 1+d*(l+l^2)
def next (d l b : K) : K := 2*l+d*(b+2*l*b)

def residual (d g h u z : K) : K :=
  u^2+u*z+z^2+(d-2*g-g^2)*(u+z)+d-2*h-2*g*h

theorem translate {m x y : K} (hp : (E m).Nonsingular x y) :
    Model (1-m) (x-1) (y-(x-1)) := by
  unfold Model
  linear_combination equation.mp hp.1

variable {d u v u' v' s t w z g h : K}

theorem Chart.vne (C : Chart u v s w) : v ≠ 0 :=
  fun hh => (neg_ne_zero.mpr one_ne_zero) (by rw [← C.1,hh,zero_mul])

theorem Chart.wne (C : Chart u v s w) : w ≠ 0 :=
  fun hh => (neg_ne_zero.mpr one_ne_zero) (by rw [← C.1,hh,mul_zero])

theorem Chart.sv (C : Chart u v s w) : s*v = -u := by
  rw [C.2,mul_assoc,mul_comm w,C.1,mul_neg_one]

theorem Chart.unique (C : Chart u v s w) (D : Chart u v t z) : s=t ∧ w=z := by
  have h := mul_left_cancel₀ C.vne (C.1.trans D.1.symm)
  exact ⟨by rw [C.2,D.2,h],h⟩

theorem Chart.beam (C : Chart u v s w) (hp : Model d u v) : DiskEq d s w := by
  rw [DiskEq,C.2]
  unfold Model at hp
  linear_combination w^3 * hp - (v*w^2-w+2*u*w^2) * C.1

theorem delta_eq (P : DiskEq d s w) (Q : DiskEq d t z) :
    tangentD d s w z * (w-z) = tangentN d s t z * (s-t) := by
  unfold tangentD tangentN
  unfold DiskEq at P Q
  linear_combination P-Q

theorem old_pair (h₁ : Model d u v) (h₂ : Model d u' v')
    (line₁ : v=g*u+h) (line₂ : v'=g*u'+h)
    (ht : u = u' → 2*(u+v)*g = 3*u^2+d*(2*u+1)-2*v) :
    residual d g h u u' = 0 := by
  unfold residual
  by_cases hu : u=u'
  · subst u'
    linear_combination -(ht rfl) + (2*g+2) * line₁
  apply mul_left_cancel₀ (sub_ne_zero.mpr hu)
  rw [mul_zero]
  rw [line₁] at h₁
  rw [line₂] at h₂
  unfold Model at h₁ h₂
  linear_combination h₂ - h₁

theorem transformed (P : Chart u v s w) (Q : Chart u' v' t z)
    (h₁ : Model d u v) (h₂ : Model d u' v')
    (line₁ : v=g*u+h) (line₂ : v'=g*u'+h)
    (ht : u = u' → 2*(u+v)*g = 3*u^2+d*(2*u+1)-2*v)
    (hD : tangentD d s w z ≠ 0) :
    h ≠ 0 ∧ -g/h = tangentN d s t z / tangentD d s w z := by
  have e₁ : g*s+h*w = -1 := by rw [P.2,←mul_assoc,←add_mul,←line₁,P.1]
  have e₂ : g*t+h*z = -1 := by rw [Q.2,←mul_assoc,←add_mul,←line₂,Q.1]
  have hd := delta_eq (P.beam h₁) (Q.beam h₂)
  by_cases hc : s=t
  · have hw : w=z := by
      rw [hc,sub_self,mul_zero] at hd
      rw [hc] at hD
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hD)
    have hu : u=u' := mul_right_cancel₀ P.wne (by rw [←P.2,hw,←Q.2,hc])
    subst z t
    have he : -tangentD d s w w = 2*(u+v)*h*w^2 := by
      rw [tangentD,P.2]
      unfold Model at h₁
      linear_combination -3*w^2*h₁ + u*w^2*(ht hu) + 2*(u+v)*w^2*line₁ + (v*w-1+2*u*w)*P.1
    have hne : h ≠ 0 := fun hz => hD (neg_eq_zero.mp (by rw [he,hz,mul_zero,zero_mul]))
    refine ⟨hne,(div_eq_div_iff hne hD).mpr ?_⟩
    have f : tangentN d s s w = 2*(u+v)*g*w^2 := by
      rw [tangentN,P.2]
      linear_combination -w^2*(ht hu) + 2*w*P.1
    rw [f,neg_mul,←mul_neg,he]
    ring
  have hs := sub_ne_zero.mpr hc
  have hn : h ≠ 0 := by
    intro he
    rw [he,zero_mul,add_zero] at e₁ e₂
    have hgs : g*s ≠ 0 := by rw [e₁]; exact neg_ne_zero.mpr one_ne_zero
    exact hc (mul_left_cancel₀ (left_ne_zero_of_mul hgs) (e₁.trans e₂.symm))
  refine ⟨hn,(div_eq_div_iff hn hD).mpr ?_⟩
  apply mul_left_cancel₀ hs
  linear_combination h*hd - tangentD d s w z*e₁ + tangentD d s w z*e₂

theorem third {a b c : K}
    (h₁ : Model d a (g*a+h)) (hab : residual d g h a b=0)
    (hc : c = 2*g+g^2-d-a-b) :
    (g*a+h)*(g*b+h)*(g*c+h) = h^3 + d*g^2*h - d*g*h^2 ∧
    a*(g*b+h)*(g*c+h)+b*(g*a+h)*(g*c+h)+c*(g*a+h)*(g*b+h) =
      -2*g*h^2-d*h^2+2*d*g*h := by
  subst c
  unfold residual at hab
  unfold Model at h₁
  have hpr : a*b*(2*g+g^2-d-a-b)=h^2 := by
    linear_combination -h₁ - a*hab
  constructor
  · linear_combination g^3*hpr - g^2*h*hab
  linear_combination 3*g^2*hpr - 2*g*h*hab

theorem quotient (P : Chart u v s w) (Q : Chart u' v' t z)
    (h₁ : Model d u v) (line₁ : v=g*u+h) (line₂ : v'=g*u'+h)
    (hp : residual d g h u u'=0) (hn : h ≠ 0)
    {l b : K} (hl : l = -g/h) (hb : b = -1/h)
    (hl' : lead d l ≠ 0)
    {c : K} (hc : c = 2*g+g^2-d-u-u') :
    let r := -(s+t+next d l b / lead d l)
    Chart c (g*c+h) r (l*r+b) := by
  intro r
  have A : (g*u+h)*(g*u'+h)*(g*c+h) = h^3 * lead d l := by
    rw [(third (show Model d u (g*u+h) by rw [←line₁];exact h₁) hp hc).1,lead,hl]
    field_simp
    ring
  have B : u*(g*u'+h)*(g*c+h)+u'*(g*u+h)*(g*c+h)+c*(g*u+h)*(g*u'+h) =
      h^3*next d l b := by
    rw [(third (show Model d u (g*u+h) by rw [←line₁];exact h₁) hp hc).2,next,hl,hb]
    field_simp
    ring
  have hv : (g*u+h)*(g*u'+h) ≠ 0 :=
    left_ne_zero_of_mul (show (g*u+h)*(g*u'+h)*(g*c+h) ≠ 0 by
      rw [A]; exact mul_ne_zero (pow_ne_zero _ hn) hl')
  have hs : s*(g*u+h)= -u := by rw [←line₁,P.sv]
  have ht : t*(g*u'+h)= -u' := by rw [←line₂,Q.sv]
  have hq : r * (g*c+h) = -c := by
    apply mul_left_cancel₀ hv
    have hf : (g*u+h)*(g*u'+h)*(g*c+h)*(next d l b / lead d l) =
        h^3 * next d l b := by rw [A,mul_assoc,mul_div_cancel₀ _ hl']
    dsimp only [r]
    linear_combination -(g*u'+h)*(g*c+h)*hs - (g*u+h)*(g*c+h)*ht + B - hf
  have hW : (g*c+h)*(l*r+b) = -1 := by
    rw [hl,hb]
    field_simp
    linear_combination -g*hq
  refine ⟨hW,?_⟩
  have hne := left_ne_zero_of_mul (show (g*c+h)*(l*r+b) ≠ 0 by
    rw [hW]; exact neg_ne_zero.mpr one_ne_zero)
  apply mul_right_cancel₀ hne
  rw [hq,mul_assoc,mul_comm (l*r+b),hW,mul_neg_one]

variable [DecidableEq K] {m x y x' y' : K}

theorem slope (P : (E m).Nonsingular x y) (Q : (E m).Nonsingular x' y')
    (h : ¬ (x=x' ∧ y=(E m).negY x' y')) :
    let g := (E m).slope x x' y y'-1
    let h₀ := (y-(x-1))-g*(x-1)
    (y'-(x'-1)) = g*(x'-1)+h₀ ∧
    (x-1=x'-1 → 2*((x-1)+(y-(x-1)))*g =
      3*(x-1)^2+(1-m)*(2*(x-1)+1)-2*(y-(x-1))) := by
  intro g h₀
  by_cases he : x=x'
  · subst x'
    have hh : y≠(E m).negY x y' := fun h' => h ⟨rfl,h'⟩
    have hy : y=y' := by
      have ha := equation.mp P.1
      have hb := equation.mp Q.1
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hb.symm)).resolve_right
        (by simpa only [neg_y] using hh)
    subst y'
    constructor
    · dsimp only [h₀];ring
    intro _
    dsimp only [g]
    rw [Affine.slope_of_Y_ne rfl hh,neg_y]
    rw [neg_y] at hh
    rw [show 2*((x-1)+(y-(x-1)))=y- -y by ring,mul_sub _ _ (1:K),
        mul_div_cancel₀ _ (sub_ne_zero.mpr hh)]
    simp only [E]
    ring
  refine ⟨?_, fun he' => (he (by linear_combination he')).elim⟩
  dsimp only [h₀,g]
  rw [Affine.slope_of_X_ne he]
  field_simp [sub_ne_zero.mpr he]
  <;> ring

/-- The chart of the third intersection on the very affine chord
used by Mathlib for the sum (the final reflection is separate). -/
theorem intersection (P : (E m).Nonsingular x y) (Q : (E m).Nonsingular x' y')
    (h : ¬ (x=x' ∧ y=(E m).negY x' y'))
    (C : Chart (x-1) (y-(x-1)) s w) (C' : Chart (x'-1) (y'-(x'-1)) t z)
    (hD : tangentD (1-m) s w z ≠ 0)
    {l b : K} (hl : l=tangentN (1-m) s t z / tangentD (1-m) s w z)
    (hb : b=w-l*s) (hl' : lead (1-m) l ≠ 0) :
    let r := -(s+t+next (1-m) l b / lead (1-m) l)
    let slope₀ := (E m).slope x x' y y'
    let X := (E m).addX x x' slope₀
    let Y := (E m).negAddY x x' y slope₀
    Chart (X-1) (Y-(X-1)) r (l*r+b) := by
  intro r slope₀ X Y
  let g := slope₀ - 1
  let h₀ := (y-(x-1))-g*(x-1)
  have h₁ : y-(x-1) = g*(x-1)+h₀ := by dsimp only [h₀];ring
  have h₂ := (slope P Q h).1
  have ht := (slope P Q h).2
  have hc := transformed C C' (translate P) (translate Q) h₁ h₂ ht hD
  have hv : l= -g/h₀ := hl.trans hc.2.symm
  have hb' : b= -1/h₀ := by
    have hn : h₀ ≠ 0 := hc.1
    rw [hb,hv]
    apply (eq_div_iff hn).mpr
    rw [sub_mul,mul_right_comm _ s,div_mul_cancel₀ _ hn,C.2]
    linear_combination C.1-w*h₁
  have hey : Y-(X-1)=g*(X-1)+h₀ := by
    dsimp only [Y,X,Affine.negAddY,h₀,g];ring
  rw [hey]
  refine quotient C C' (translate P) h₁ h₂
    (old_pair (translate P) (translate Q) h₁ h₂ ht) hc.1 hv hb' hl' ?_
  simp only [X,Affine.addX,E,g]
  ring

#print axioms Chart.beam
#print axioms transformed
#print axioms third
#print axioms quotient
#print axioms slope
#print axioms intersection
end DotsCurve.Center.Receiver.Tube