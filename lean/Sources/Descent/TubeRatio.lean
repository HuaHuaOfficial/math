import ReceiverTubeLog

/-! RR20e. Relative comparison at 2.  It is not enough to know that two
quantities differ by an element of 2O when a non-unit common scale will
later be removed. Work directly with the actual pair (P, [2]P). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsCurve.Center.Receiver.Tube
open CM.Tate IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {m x y d u s w l X V a b S : K₂}

def ratio : Points m → K₂
  | .zero => 0
  | .some x y _ => -x/y

def num (d a : K₂) := -(1+d*a)*(1-d*a^2)
def denom (d a b : K₂) :=
  (3+2*(1+d)*a+d*a^2+2*b)*(1-d*a^2)-4*(1+a)*(1+d*a)

/-- The two normalized factors are both 1 modulo 2, including ramified
extensions, not merely 1 modulo the maximal ideal. -/
theorem units (hd : ‖d‖ ≤ 1/4) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖num d a-1‖≤1/2 ∧ ‖denom d a b-1‖≤1/2 := by
  have hf : ‖(1:K₂)‖≤1 := (norm_one).le
  have he : ‖d‖ ≤ 1/2 := hd.trans (by norm_num)
  have he' : ‖d‖ ≤ 1 := he.trans (by norm_num)
  have hx := mul_unit he ha
  have hz := mul_unit hx ha
  rw [mul_assoc,←sq] at hz
  have h₁ := add_norm_le hf (mul_unit he' ha)
  have h₂ := sub_norm_le hf (hz.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  constructor
  · rw [show num d a-1= -(2+d*a)+(1+d*a)*(d*a^2) by unfold num;ring]
    exact add_norm_le (by rw [norm_neg]; exact add_norm_le two_norm.le hx)
      (unit_mul h₁ hz)
  rw [show denom d a b-1 =
    (2+2*(1+d)*a+d*a^2+2*b)*(1-d*a^2)-d*a^2-2*(2*(1+a)*(1+d*a)) by
      unfold denom;ring]
  have hg := mul_unit (add_norm_le
    (add_norm_le (add_norm_le two_norm.le
      (mul_unit (small2 (add_norm_le hf he')) ha)) hz) (small2 hb)) h₂
  exact sub_norm_le (sub_norm_le hg hz)
    (small2 (mul_unit (mul_unit (two_norm.le.trans (by norm_num)) (add_norm_le hf ha)) h₁))

theorem chart_bounds (hd : ‖d‖ ≤ 1/4) (hs : ‖s‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hp : Chart u (y-u) s w) (hc : y^2=(u+1)*u*(u+d)) :
    u≠0 ∧ ‖u⁻¹‖≤1 ∧ ‖y/u^2‖≤1 := by
  have H := hp.beam (d:=d) (by unfold Model; linear_combination hc)
  have hA := (den hd hs hw (show ‖(0:K₂)‖≤1 by simp)).1
  have he : tangentD d s w 0=u*s^2 := by
    apply mul_right_cancel₀ hp.wne
    unfold DiskEq at H
    unfold tangentD
    linear_combination H + s^2 * hp.2
  rw [he] at hA
  have hu : u≠0 := left_ne_zero_of_mul (unit_nonzero hA)
  have ha : ‖u⁻¹‖ ≤ 1 := by
    rw [show u⁻¹=s^2/(u*s^2) by
      apply (eq_div_iff (unit_nonzero hA)).mpr
      rw [←mul_assoc,inv_mul_cancel₀ hu,one_mul],norm_div,hA,div_one]
    simpa using sq_bound hs
  refine ⟨hu,ha,?_⟩
  have hi : (y/u^2)^2=(1+u⁻¹)*u⁻¹*(1+d*u⁻¹) := by
    rw [div_pow,hc]
    field_simp [hu]
    <;> ring
  have hf : ‖(1:K₂)‖≤1 := (norm_one).le
  have hz := mul_unit (mul_unit (add_norm_le hf ha) ha)
    (add_norm_le hf (mul_unit (hd.trans (by norm_num)) ha))
  rw [←hi,norm_pow] at hz
  nlinarith

def kappaT (d u : K₂) : K₂ := 3*u^2+2*(1+d)*u+d

theorem tangent_identity (hu : u≠0) (hy : y≠0) (hc : y^2=(u+1)*u*(u+d))
    (ht : 2*y*l=kappaT d u) (hX : X=l^2-(1+d)-2*u)
    (hV : V=l*(u-X)-y-X) (hv : V ≠ 0) (hS : S*V= -X) :
    S/2 * denom d u⁻¹ (y/u^2) = (-(u+1)/y)*num d u⁻¹ := by
  let e := u^2-d
  let D := (kappaT d u+2*y)*e-4*u*y^2
  have h₁ : 4*y^2*X=e^2 := by
    rw [hX]
    dsimp only [e]
    unfold kappaT at ht
    linear_combination (2*y*l+(3*u^2+2*(1+d)*u+d))*ht - 4*(1+d+2*u)*hc
  have h₂ : 2*y*V=u*e-(kappaT d u+2*y)*X := by
    rw [hV]
    dsimp only [e]
    unfold kappaT at ht ⊢
    linear_combination (u-X)*ht-2*hc
  have h₃ : 8*y^3*V= -D*e := by
    dsimp only [D]
    linear_combination 4*y^2*h₂-(kappaT d u+2*y)*h₁
  have h₄ : -X*D=y*e*(2*V) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:K₂)≠0) (pow_ne_zero 2 hy))
    linear_combination -D*h₁-e*h₃
  have h₅ : S/2*D=y*e := by
    apply mul_right_cancel₀ (show 2*V≠0 from mul_ne_zero two_ne_zero hv)
    rw [←h₄,show S/2*D*(2*V)=S*V*D by ring,hS]
  have h₆ : denom d u⁻¹ (y/u^2) * u^4=D := by
    dsimp only [D,denom,kappaT,e]
    field_simp [hu]
    <;> linear_combination 4*u*hc
  have h₇ : num d u⁻¹ *u^4= -(u+d)*u*e := by
    dsimp only [num,e]
    field_simp [hu]
    <;> ring
  apply mul_right_cancel₀ (pow_ne_zero 4 hu)
  rw [mul_assoc,mul_assoc (-(u+1)/y),h₆,h₇,h₅,div_mul_eq_mul_div]
  apply (eq_div_iff hy).mpr
  linear_combination e*hc

theorem relative_units (h : S*a=b*s) (ha : ‖a-1‖ ≤ 1/2) (hs : ‖s-1‖ ≤ 1/2) :
    ‖S‖=‖b‖ ∧ ‖S-b‖ ≤ ‖b‖/2 := by
  have h₁ := unit_half ha
  constructor
  · simpa only [norm_mul,h₁,unit_half hs,mul_one] using congrArg norm h
  have he := sub_norm_le hs ha
  rw [sub_sub_sub_cancel_right] at he
  have hf : (S-b)*a=b*(s-a) := by rw [sub_mul,h,mul_sub]
  have hg := mul_limit (le_refl ‖b‖) he
  rwa [←hf,norm_mul,h₁,mul_one,←div_eq_mul_one_div] at hg

theorem relative_step (hm : ‖1-m‖ ≤ 1/4) (P : Points m) (hp : ball 1 P) :
    ‖spot (P+P)/2‖ = ‖ratio P‖ ∧
      ‖spot (P+P)/2-ratio P‖ ≤ ‖ratio P‖/2 := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : Points m)=0 from rfl,add_zero]
    change ‖(0:K₂)/2‖=‖(0:K₂)‖ ∧ ‖(0:K₂)/2-0‖≤‖(0:K₂)‖/2
    norm_num
  | some x y P =>
    by_cases hn : x=x ∧ y=(E m).negY x y
    · rw [Affine.Point.add_of_Y_eq hn.1 hn.2]
      have hy : y=0 := by
        have he := hn.2
        rw [neg_y] at he
        linear_combination he/2
      simp only [ratio,hy,div_zero,show spot (0:Points m)=0 from rfl]
      norm_num
    have h₂ := shrink hm le_rfl hp
    rw [Affine.Point.add_some hn] at h₂ ⊢
    obtain ⟨w,hc,hw⟩ := chart_of hp.1
    obtain ⟨_,hv,_⟩ := chart_of h₂.1
    have hc' : y^2=(x-1+1)*(x-1)*((x-1)+(1-m)) := by
      linear_combination equation.mp P.1
    obtain ⟨hu,ha,hb⟩ := chart_bounds hm hp.2 hw hc hc'
    have hy : y ≠ 0 := by
      intro he
      exact hn ⟨rfl,by rw [neg_y,he,neg_zero]⟩
    let l := (E m).slope x x y y
    let X := (E m).addX x x l-1
    let V := (E m).addY x x y l-X
    have ht : 2*y*l=kappaT (1-m) (x-1) := by
      dsimp only [kappaT,l]
      linear_combination (slope P P hn).2 rfl
    have hX : X=l^2-(1+(1-m))-2*(x-1) := by
      simp only [X,Affine.addX,E];ring
    have hV : V=l*((x-1)-X)-y-X := by
      dsimp only [V,X]
      rw [Affine.addY,neg_y]
      unfold Affine.negAddY
      ring
    have h := tangent_identity hu hy hc' ht hX hV hv.vne hv.sv
    rw [sub_add_cancel] at h
    exact relative_units h (units hm ha hb).2 (units hm ha hb).1

theorem relative (hm : ‖1-m‖ ≤ 1/4) :
    ∃ L : Points m →+ K₂, ∀ P, ball 1 P →
      ‖ratio P‖≤1 ∧ ‖L P-ratio P‖ ≤ ‖ratio P‖/2 := by
  obtain ⟨L,hL⟩ := extend hm
  refine ⟨L,fun P hp => ?_⟩
  obtain ⟨hA,hB⟩ := relative_step hm P hp
  have h := shrink hm le_rfl hp
  have hC := (hL _ ⟨h.1,h.2.trans (by norm_num)⟩).2
  have h₀ := h.2
  rw [norm_div,two_norm] at hA
  have hD : ‖spot (P+P)‖=‖ratio P‖/2 := by linarith
  have hu : ‖ratio P‖≤1 := by linarith
  refine ⟨hu,?_⟩
  have he : ‖L P-spot (P+P)/2‖≤‖ratio P‖/2 := by
    rw [show L P-spot (P+P)/2=(L (P+P)-spot (P+P))/2 by rw [map_add];ring,
      norm_div,two_norm]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1/2)).mpr
    rw [hD] at hC
    nlinarith [rr (norm_nonneg _) hu]
  have hg := add_norm_le he hB
  rwa [sub_add_sub_cancel] at hg

theorem tube_of_norm (hm : ‖1-m‖ ≤ 1/4) (P : (E m).Nonsingular x y)
    (hy : y≠0) (ht : ‖ratio (.some x y P : Points m)‖≤1) :
    ball 1 (.some x y P : Points m) := by
  let u := x-1
  let v := y-u
  let d := 1-m
  have ha : y^2=x*u*(u+d) := by
    dsimp only [u,d]
    linear_combination equation.mp P.1
  have hm' : ‖d‖<1 := hm.trans_lt (by norm_num)
  have h₀ := norm_pos_iff.mpr hy
  rw [ratio,norm_div,norm_neg,div_le_iff₀ h₀,one_mul] at ht
  have h₁ : 1≤‖u‖ := by
    by_contra! h
    have hx : ‖x‖=1 := by
      have h' := one_plus h
      dsimp only [u] at h'
      rwa [add_comm,sub_add_cancel] at h'
    have he := congrArg norm ha
    rw [norm_pow,norm_mul,norm_mul,hx,one_mul] at he
    have hb := (norm_add_le_max u d).trans_lt (max_lt h hm')
    have hu := (mul_le_of_le_one_right (norm_nonneg u) hb.le).trans_lt h
    rw [hx] at ht
    linarith [sq_nonneg (‖y‖-1)]
  have h₂ : ‖u‖≤‖v‖ := by
    by_contra! h
    have hA := translate P
    change Model d u v at hA
    have hB : u^3 = v^2+2*u*v-d*(u^2+u) := by
      unfold Model at hA
      linear_combination -hA
    have hsq : ‖u‖≤‖u‖^2 := by nlinarith
    have hcu : ‖u‖^2≤‖u‖^3 := by
      rw [show ‖u‖^3 = ‖u‖^2*‖u‖ by ring]
      exact le_mul_of_one_le_right (sq_nonneg _) h₁
    have hv : ‖v^2‖<‖u‖^2 := by
      rw [norm_pow];nlinarith [norm_nonneg v]
    have hu : ‖2*u*v‖<‖u‖^2 := by
      rw [norm_mul,norm_mul,two_norm]
      nlinarith [mul_lt_mul_of_pos_left h (show 0<‖u‖ by linarith),
        mul_nonneg (norm_nonneg u) (norm_nonneg v)]
    have hd : ‖d*(u^2+u)‖<‖u‖^2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left
        (add_norm_le (norm_pow u 2).le hsq) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left (by linarith) hm')
    have hc : ‖u^3‖<‖u‖^2 := by
      rw [hB,sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · exact (norm_add_le_max _ _).trans_lt (max_lt hv hu)
      rwa [norm_neg]
    rw [norm_pow] at hc
    exact hc.not_ge hcu
  have h₃ := h₁.trans h₂
  have hv : 0<‖v‖ := lt_of_lt_of_le zero_lt_one h₃
  refine ⟨⟨norm_pos_iff.mp hv,?_⟩,?_⟩
  · rw [norm_div,norm_neg,norm_one,div_le_iff₀ hv,one_mul];exact h₃
  rw [spot,norm_div,norm_neg,div_le_iff₀ hv,one_mul]
  exact h₂

/-- No tube hypothesis at evaluation. At the order-two points
the value zero means the homogeneous odd line read in the group. -/
theorem integral_relative (hm : ‖1-m‖ ≤ 1/4) :
    ∃ L : Points m →+ K₂, ∀ P, ‖ratio P‖≤1 →
      ‖L P-ratio P‖ ≤ ‖ratio P‖/2 := by
  obtain ⟨L,hL⟩ := relative hm
  refine ⟨L,fun P hp => ?_⟩
  cases P with
  | zero => exact (hL _ (zero_in zero_le_one)).2
  | some x y P =>
    by_cases hy : y=0
    · have h₂ := Affine.Point.add_of_Y_eq (h₁:=P) (h₂:=P) rfl
        (show y=(E m).negY x y by rw [neg_y,hy,neg_zero])
      have hz := congrArg L h₂
      rw [map_add,map_zero,←two_mul] at hz
      have hh := (mul_eq_zero.mp hz).resolve_left two_ne_zero
      rw [hh,ratio,hy,div_zero]
      norm_num
    exact (hL _ (tube_of_norm hm P hy hp)).2

#print axioms units
#print axioms chart_bounds
#print axioms tangent_identity
#print axioms relative_step
#print axioms relative
#print axioms integral_relative
end DotsCurve.Center.Receiver.Tube