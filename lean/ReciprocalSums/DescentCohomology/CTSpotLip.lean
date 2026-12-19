import ReciprocalSums.DescentCohomology.CTFrobModel

/-!
# The half-tube addition error is small in the increment, not just in the radius

For the actual chord of parameters s,t let l be its slope and b=w−ls=z−lt.
Then l(1−2s)−s²·lead = tangentN−s²+dls(b+z).  Every term of this
residual contains t or z; this avoids dividing by the difference s−t,
including tangencies. We retain the factor 1/2 also at the inverse pair.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open CM.Tate (two_norm add_norm_le sub_norm_le)
open Tube WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
variable {d s t w z l b m:C}

theorem chord_increment (hd:‖d‖≤1/4) (hs:‖s‖≤1) (ht:‖t‖≤1)
    (hw:‖w‖≤1) (hz:‖z‖≤1) (hx:DiskEq d s w) (hy:DiskEq d t z)
    (hl:l=tangentN d s t z / tangentD d s w z) (hb:b=w-l*s) :
    ‖reflect (thirdS d s t l b)-(s+t)‖≤‖t‖/2 := by
  have hd₁:‖d‖≤1:=hd.trans (by norm_num)
  have h₂ : ‖(2:C)‖≤1 := two_norm.le.trans (by norm_num)
  have hw₁:=w_bound hd hx hs hw le_rfl
  have hz₁:=w_bound hd hy ht hz le_rfl
  have hz₂:‖z‖≤‖t‖:=(w_bound hd hy le_rfl hz ht).trans (rr (norm_nonneg _) ht)
  have hl₁ : ‖l‖≤1 := by simpa only [hl,one_pow] using slope_bound hd le_rfl hs ht hw₁ hz₁
  have hD:=unit_nonzero (den hd hs hw hz).1
  have hDN := (eq_div_iff hD).mp hl
  have hbs : b=z-l*t := by
    apply mul_right_cancel₀ hD
    rw [hb]
    linear_combination delta_eq hx hy - (s-t)*hDN
  have hb₁:‖b‖≤‖t‖:=by rw [hbs];exact sub_norm_le hz₂ (unit_mul hl₁ le_rfl)
  let p:=lead d l
  let R:=l*(1-2*s)-s^2*p
  have hR:‖R‖≤‖t‖ := by
    have he:R=s*t+t^2+2*z+d*((s+t)*z+z^2)+d*l*s*(b+z):=by
      unfold R p lead
      rw [hb]
      unfold tangentN tangentD at hDN
      linear_combination hDN
    rw [he]
    apply add_norm_le _ (unit_mul (mul_unit (mul_unit hd₁ hl₁) hs) (add_norm_le hb₁ hz₂))
    apply add_norm_le _ (unit_mul hd₁ (add_norm_le (unit_mul (add_norm_le hs ht) hz₂)
      (by rw [sq]; exact mul_unit hz₂ hz)))
    exact add_norm_le (add_norm_le (unit_mul hs le_rfl) (by rw [sq];exact unit_mul ht le_rfl))
      (unit_mul h₂ hz₂)
  have hp:‖p‖=1 := (lead_unit hd hl₁).1
  let W:=corr d l b
  have hW : ‖W‖≤1 := by
    have h:=corr_bound hd (by norm_num : (0:ℝ)≤1) le_rfl
      (hl₁.trans (by norm_num)) ((hb₁.trans ht).trans (by norm_num))
    exact h.trans (by norm_num)
  have h₀ : ‖W*(1-2*s)-2*s^2‖≤‖t‖/2 := by
    have he:(W*(1-2*s)-2*s^2)*p=2*R+d*(b*(1+2*l)*(1-2*s)):=by
      have h : W*p=Tube.next d l b := div_mul_cancel₀ _ (unit_nonzero hp)
      unfold R
      unfold Tube.next at h
      linear_combination (1-2*s)*h
    rw [←mul_one ‖W*(1-2*s)-2*s^2‖,←hp,←norm_mul,he]
    apply add_norm_le (small2 hR)
    have ha:=mul_unit (mul_unit hb₁ (add_norm_le (show ‖(1:C)‖≤1 from norm_one.le) (mul_unit h₂ hl₁))) (unit_lin hs).le
    exact (mul_limit (hd.trans (by norm_num : (1:ℝ)/4≤1/2)) ha).trans (by linarith)
  let v:=thirdS d s t l b
  have hv:‖v‖≤1 := by
    unfold v thirdS
    rw [norm_neg]
    exact add_norm_le (add_norm_le hs ht) hW
  have hv':‖1-2*v‖=1:=unit_lin hv
  have he:(reflect v-(s+t))*(1-2*v)=
      W*(1-2*s)-2*s^2-2*(t*(W+2*s+t)) := by
    rw [sub_mul,reflect,div_mul_cancel₀ _ (unit_nonzero hv')]
    unfold v thirdS W
    ring
  change ‖reflect v-(s+t)‖≤_
  rw [←mul_one ‖reflect v-(s+t)‖,←hv',←norm_mul,he]
  exact sub_norm_le h₀ (small2 (mul_unit le_rfl (add_norm_le
    (add_norm_le hW (mul_unit h₂ hs)) ht)))

theorem spot_increment (hm:‖1-m‖≤1/4) {P Q:Points m}
    (hp:ball 1 P) (hq:ball 1 Q) :
    ‖spot (P+Q)-(spot P+spot Q)‖ ≤ ‖spot Q‖/2 := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero:Points m)=0 from rfl,zero_add]
    change ‖spot Q-(0+spot Q)‖≤_
    rw [zero_add,sub_self,norm_zero]
    positivity
  | some x y P =>
    cases Q with
    | zero =>
      rw [show (Affine.Point.zero:Points m)=0 from rfl,add_zero,
          show spot (0:Points m)=0 from rfl,add_zero,sub_self,norm_zero]
      norm_num
    | some a b Q =>
      obtain ⟨w,hc,hw⟩:=chart_of hp.1
      obtain ⟨z,hc',hz⟩:=chart_of hq.1
      by_cases hn : x=a ∧ y=(E m).negY a b
      · rw [Affine.Point.add_of_Y_eq hn.1 hn.2]
        have H:=reflection hc' hq.2
        rw [show -(b-(a-1))-2*(a-1)=y-(x-1) by rw [hn.2,neg_y,hn.1];ring] at H
        have h₀:Chart (a-1) (y-(x-1)) (spot (.some x y P : Points m)) w:=by
          rw [←hn.1];exact hc
        rw [show spot (0:Points m)=0 from rfl,zero_sub,norm_neg,(h₀.unique H).1]
        exact (reflect_err le_rfl hq.2).trans (div_le_div_of_nonneg_right
          (rr (norm_nonneg _) hq.2) (by norm_num))
      rw [(law_affine hm P Q hn le_rfl hc hc' hp.2 hq.2 hw hz).2.2]
      exact chord_increment hm hp.2 hq.2 hw hz
        (hc.beam (translate P)) (hc'.beam (translate Q)) rfl rfl

end ReciprocalSums.DescentCohomology.LocalTwo.Unram
end
