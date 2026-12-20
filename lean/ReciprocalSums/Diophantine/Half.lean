import ReciprocalSums.Diophantine.Curve

/-! Halving on the split Legendre curve, including points of order two.
    No field extension is used. -/
namespace ReciprocalSums.EllipticCurves
open WeierstrassCurve ReciprocalSums.Diophantine.Cover
variable {k : Type*} [Field k] [DecidableEq k] {m x y r s t : k}

private theorem three_squares (h : (E m).Nonsingular x y)
    (ha : IsSquare (adjusted m x)) (hb : IsSquare (adjusted (1-m) (x-1))) :
    IsSquare x ∧ IsSquare (x-1) ∧ IsSquare (x-m) := by
  have h₁ : IsSquare x := by
    by_cases he : x=0
    · rw [he];exact IsSquare.zero
    rwa [adjusted,ite_eq_right he] at ha
  have h₂ : IsSquare (x-1) := by
    by_cases he : x-1=0
    · rw [he];exact IsSquare.zero
    rwa [adjusted,ite_eq_right he] at hb
  refine ⟨h₁,h₂,?_⟩
  by_cases hx : x=0
  · rw [adjusted,ite_eq_left hx] at ha
    rw [hx,zero_sub]
    rw [hx,zero_sub] at h₂
    simpa using h₂.mul ha
  by_cases hxx : x-1=0
  · rw [adjusted,ite_eq_left hxx] at hb
    rwa [sub_eq_zero.mp hxx]
  have he := equation.mp h.1
  have hz := (IsSquare.mul_self y).div (h₁.mul h₂)
  rwa [← pow_two,he,mul_div_cancel_left₀ _ (mul_ne_zero hx hxx)] at hz

private theorem three_roots (h : (E m).Nonsingular x y)
    (ha : IsSquare (adjusted m x)) (hb : IsSquare (adjusted (1-m) (x-1))) :
    ∃ r s t : k, r^2=x ∧ s^2=x-1 ∧ t^2=x-m ∧ r*s*t= -y := by
  obtain ⟨hr,hs,ht⟩ := three_squares h ha hb
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hr
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp ht
  have he : (r*s*t)^2=y^2 := by
    rw [mul_pow,mul_pow,← hr,← hs,← ht,equation.mp h.1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · exact ⟨-r,s,t,by rw [neg_sq,← hr],hs.symm,ht.symm,by rw [neg_mul,neg_mul,he]⟩
  exact ⟨r,s,t,hr.symm,hs.symm,ht.symm,he⟩

variable [CharZero k]

theorem half_formula (hm : m≠0) (hl : m≠1)
    (h : (E m).Nonsingular x y)
    (hr : r^2=x) (hs : s^2=x-1) (ht : t^2=x-m) (he : r*s*t= -y) :
    ∃ P : Points m, P+P = .some x y h := by
  have h₁ : r+s≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hr
    exact one_ne_zero (by linear_combination hs - hr : (1:k)=0)
  have h₂ : r+t≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hr
    exact hm (by linear_combination ht - hr)
  have h₃ : s+t≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hs
    exact hl (by linear_combination ht - hs)
  let X := x+r*s+s*t+r*t
  let Y := -((r+s)*(r+t)*(s+t))
  let l := -(r+s+t)
  have hx : X=(r+s)*(r+t) := by unfold X;linear_combination -hr
  have hx1 : X-1=(r+s)*(s+t) := by unfold X;linear_combination -hs
  have hxm : X-m=(r+t)*(s+t) := by unfold X;linear_combination -ht
  have hY : Y≠0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
  have hP : (E m).Nonsingular X Y := by
    rw [smooth hm hl,hx1,hxm,hx]
    unfold Y
    ring
  have hn : Y≠(E m).negY X Y := by
    rw [neg_y]
    exact fun e => hY (by linear_combination e/2)
  have hl' : (E m).slope X X Y Y=l := by
    rw [Affine.slope_of_Y_ne rfl hn,div_eq_iff (sub_ne_zero.mpr hn),neg_y]
    change 3*X^2+2*(-(1+m))*X+m-0*Y=l*(Y- -Y)
    rw [show 3*X^2+2*(-(1+m))*X+m-0*Y=
        X*(X-1)+X*(X-m)+(X-1)*(X-m) by ring,hx1,hxm,hx]
    unfold l Y
    ring
  have hX : (E m).addX X X l=x := by
    change l^2+0*l-(-(1+m))-X-X=x
    unfold l X
    linear_combination hr+hs+ht
  have hY' : (E m).addY X X Y l=y := by
    rw [Affine.addY,neg_y,Affine.negAddY,hX]
    unfold l X Y
    linear_combination -he
  refine ⟨.some X Y hP,?_⟩
  rw [Affine.Point.add_self_of_Y_ne hn,Affine.Point.some.injEq,hl']
  exact ⟨hX,hY'⟩

theorem half_of_pair (hm : m≠0) (hl : m≠1) (P : Points m)
    (ha : IsSquare (pair P).1) (hb : IsSquare (pair P).2) : ∃ Q : Points m, Q+Q=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    obtain ⟨r,s,t,hr,hs,ht,he⟩ := three_roots h ha hb
    exact half_formula hm hl h hr hs ht he

end ReciprocalSums.EllipticCurves
