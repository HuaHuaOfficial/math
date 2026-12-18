import DotsCrossKCurve

/-! Jacobi's parameter on y²=x(x−l)(x−m). No normalization by a residual square. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Jacobi
open WeierstrassCurve
open scoped Classical

section
variable {R:Type} [CommRing R] [IsDomain R] {l m u v w a b c:R}
def quartic (l m u:R) := (1-l*u^2)*(1-m*u^2)

structure Join (l m u a v b w c:R) : Prop where
  denom : 1-l*m*u^2*v^2≠0
  fst : (1-l*m*u^2*v^2)*w = u*b+v*a
  snd : (1-l*m*u^2*v^2)*(c-l*m*u*v*w^2) =
    a*b-(l+m)*u*v+l*m*u*v*(u^2+v^2)

omit [IsDomain R] in
theorem Join.left (h:Join l m 0 1 v b w c) : w=v ∧ c=b := by
  exact ⟨by simpa using h.fst,by simpa using h.snd⟩

omit [IsDomain R] in
theorem Join.right (h:Join l m u a 0 1 w c) : w=u ∧ c=a := by
  exact ⟨by simpa using h.fst,by simpa using h.snd⟩

theorem Join.difference (h:Join l m u a v b w c) (ha:a^2=quartic l m u) (hb:b^2=quartic l m v) :
    w*(v*a-u*b)=v^2-u^2 := by
  apply mul_left_cancel₀ h.denom
  unfold quartic at ha hb
  linear_combination (v*a-u*b)*h.fst + v^2*ha - u^2*hb

theorem Join.conic (h:Join l m u a v b w c) (ha:a^2=quartic l m u) (hb:b^2=quartic l m v) :
    (1-l*m*u^2*v^2)*w^2 - 2*v*a*w - u^2 + v^2 = 0 := by
  linear_combination w*h.fst - h.difference ha hb

theorem Join.y_eq (h:Join l m u a v b w c) (hb:b^2=quartic l m v) :
    u*v*c = w^2-u^2-v*a*w := by
  apply mul_left_cancel₀ h.denom
  unfold quartic at hb
  linear_combination u*v*h.snd - u^2*hb - ((1-l*m*u^2*v^2)*w+u*b)*h.fst

theorem Join.valid (h:Join l m u a v b w c) (ha:a^2=quartic l m u) (hb:b^2=quartic l m v)
    (h₁:u=0→a=1) (h₂:v=0→b=1) : c^2=quartic l m w := by
  by_cases hu:u=0
  · subst u
    obtain rfl:=h₁ rfl
    obtain ⟨rfl,rfl⟩:=h.left
    exact hb
  by_cases hv:v=0
  · subst v
    obtain rfl:=h₂ rfl
    obtain ⟨rfl,rfl⟩:=h.right
    exact ha
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hu hv))
  have hx:=h.conic ha hb
  have hy:=h.y_eq hb
  unfold quartic at ha ⊢
  linear_combination (u*v*c+(w^2-u^2-v*a*w))*hy + (w^2-u^2)*hx + v^2*w^2*ha

end

section
variable {k:Type} [Field k] {l m u v w a b c:k}
variable (hd:(E l m).Δ≠0)

include hd in
lemma admissible (ha:a^2=quartic l m u) (hu:u≠0) :
    (E l m).Nonsingular (1/u^2) (a/u^3) := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
  rw [equation]
  unfold quartic at ha
  field_simp
  linear_combination ha

def point (hd:(E l m).Δ≠0) (u a:k) (ha:a^2=quartic l m u) : Points l m :=
  if h:u=0 then 0 else .some _ _ (admissible hd ha h)

theorem point_zero (ha:a^2=quartic l m u) : point hd u a ha=0 ↔ u=0 := by
  by_cases hu:u=0
  · simp [point,hu]
  rw [point,dite_eq_right hu]
  exact iff_of_false (Affine.Point.some_ne_zero _) hu

theorem point_neg (ha:a^2=quartic l m u) (hn:a^2=quartic l m (-u)) :
    point hd (-u) a hn = -point hd u a ha := by
  by_cases hu:u=0
  · simp [point,hu]
  rw [point,dite_eq_right (neg_ne_zero.mpr hu),point,dite_eq_right hu,
    Affine.Point.neg_some,Affine.Point.some.injEq,neg_y]
  exact ⟨by rw [neg_sq],by rw [show (-u)^3= -(u^3) by ring,div_neg]⟩

private lemma xeq (u v:k) : 1/u^2=1/v^2 ↔ u^2=v^2 := by
  simp

private lemma yeq (hu:u≠0) (hv:v≠0) (hx:u^2=v^2) :
    a/u^3=(E l m).negY (1/v^2) (b/v^3) ↔ u*b+v*a=0 := by
  rw [neg_y,←neg_div,div_eq_div_iff (pow_ne_zero 3 hu) (pow_ne_zero 3 hv)]
  rw [show v^3=v^2*v by ring,show u^3=u^2*u by ring,←hx,←sub_eq_zero]
  rw [show a*(u^2*v)- -b*(u^2*u) = u^2*(u*b+v*a) by ring]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero 2 hu))

private lemma slope (h:Join l m u a v b w c) (ha:a^2=quartic l m u)
    (hb:b^2=quartic l m v) (hu:u≠0) (hv:v≠0) (hw:w≠0)
    (hn:¬(1/u^2=1/v^2 ∧ a/u^3=(E l m).negY (1/v^2) (b/v^3))) :
    (E l m).slope (1/u^2) (1/v^2) (a/u^3) (b/v^3) = a/u+u/(v*w) := by
  have hj:=h.difference ha hb
  by_cases hx:1/u^2=1/v^2
  · have hs:=(xeq u v).mp hx
    have hvu:v*a=u*b:=by
      apply mul_left_cancel₀ hw
      linear_combination hj - hs
    have hm:1-l*m*u^4=(2*a*u^2)/(v*w):=by
      apply (eq_div_iff (mul_ne_zero hv hw)).mpr
      have h₀ : (1-l*m*u^2*v^2)*w=2*v*a:=by linear_combination h.fst - hvu
      linear_combination v*h₀ + (-l*m*u^2*v*w-2*a)*hs
    have hyy:a/u^3≠(E l m).negY (1/u^2) (a/u^3):=by
      rw [neg_y]
      intro h'
      have h2:a+a=0:=by
        apply (div_eq_zero_iff.mp (show (a+a)/u^3=0 by rw [add_div];exact add_eq_zero_iff_eq_neg.mpr h')).resolve_right
        exact pow_ne_zero _ hu
      apply mul_ne_zero h.denom hw
      linear_combination h.fst + v*h2 - hvu
    rw [Affine.slope_of_Y_ne hx (fun hh=>hn ⟨hx,hh⟩)]
    apply (div_eq_iff (sub_ne_zero.mpr hyy)).mpr
    rw [neg_y]
    change 3*(1/u^2)^2 + 2*(-(l+m))*(1/u^2)+l*m-0*(a/u^3) =
      (a/u+u/(v*w))*(a/u^3- -(a/u^3))
    have eq : (3-2*(l+m)*u^2+l*m*u^4) = 2*a^2+2*a*u^2/(v*w) := by
      unfold quartic at ha
      linear_combination hm - 2*ha
    calc
      _ = (3-2*(l+m)*u^2+l*m*u^4)/u^4 := by field_simp;ring
      _ = _ := by rw [eq];field_simp;ring
  rw [Affine.slope_of_X_ne hx]
  apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
  have ht:a/u+u/(v*w)=b/v+v/(u*w):=by
    field_simp
    linear_combination hj
  rw [mul_sub]
  calc
    _ = (a/u+u/(v*w))*(1/u^2) - (b/v+v/(u*w))*(1/v^2) := by field_simp;ring
    _ = _ := by rw [ht]

theorem point_join (h:Join l m u a v b w c) (ha:a^2=quartic l m u)
    (hb:b^2=quartic l m v) (hc:c^2=quartic l m w)
    (h₁:u=0→a=1) (h₂:v=0→b=1) :
    point hd u a ha + point hd v b hb = point hd w c hc := by
  by_cases hu:u=0
  · subst u
    obtain rfl:=h₁ rfl
    obtain ⟨rfl,rfl⟩:=h.left
    rw [(point_zero hd ha).mpr rfl,zero_add]
  by_cases hv:v=0
  · subst v
    obtain rfl:=h₂ rfl
    obtain ⟨rfl,rfl⟩:=h.right
    rw [(point_zero hd hb).mpr rfl,add_zero]
  rw [point,dite_eq_right hu,point,dite_eq_right hv]
  by_cases hw:w=0
  · rw [(point_zero hd hc).mpr hw]
    have hxy:u^2=v^2:=(sub_eq_zero.mp
      (show v^2-u^2=0 by rw [←h.difference ha hb,hw,zero_mul])).symm
    exact Affine.Point.add_of_Y_eq ((xeq u v).mpr hxy)
      ((yeq hu hv hxy).mpr (by rw [←h.fst,hw,mul_zero]))
  have hn:¬(1/u^2=1/v^2 ∧ a/u^3=(E l m).negY (1/v^2) (b/v^3)):=by
    rintro ⟨ht,he⟩
    exact mul_ne_zero h.denom hw (h.fst.trans ((yeq hu hv ((xeq u v).mp ht)).mp he))
  rw [Affine.Point.add_some hn,point,dite_eq_right hw,Affine.Point.some.injEq]
  rw [slope h ha hb hu hv hw hn]
  have hx:(E l m).addX (1/u^2) (1/v^2) (a/u+u/(v*w)) = 1/w^2 := by
    change (a/u+u/(v*w))^2+0*(a/u+u/(v*w))- (-(l+m))-1/u^2-1/v^2=1/w^2
    have hz:=h.conic ha hb
    unfold quartic at ha
    field_simp
    linear_combination v^2*w^2*ha - u^2*hz
  refine ⟨hx,?_⟩
  rw [Affine.addY,neg_y,Affine.negAddY,hx]
  have hy:=h.y_eq hb
  calc
    _ = (w^2-u^2-v*a*w)/(u*v)/w^3 := by field_simp;ring
    _ = _ := by rw [←hy,mul_div_cancel_left₀ _ (mul_ne_zero hu hv)]

end

#print axioms Join.valid
#print axioms point_zero
#print axioms point_neg
#print axioms point_join
end DotsLift.CrossPrime.Triad.Jacobi
end
