import ReceiverTubeChord
import ReceiverTateFinite

/-! RR20b. Uniform 2-integral estimates on the actual tube.
The nonlinear term of the differential readout survives at 2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 975000
namespace DotsCurve.Center.Receiver.Tube
open CM.Tate IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {x y d s w t z l b : K₂} {r : ℝ}

theorem unit_half (h : ‖x-1‖ ≤ 1/2) : ‖x‖=1 := by
  have hv := one_plus (show ‖x-1‖ < 1 by linarith)
  rwa [add_comm (1:K₂),sub_add_cancel] at hv

theorem unit_nonzero (h : ‖x‖=1) : x ≠ 0 :=
  fun e => by rw [e,norm_zero] at h;exact zero_ne_one h

theorem mul_limit {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem mul_unit {a : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ ≤ a := by simpa only [mul_one] using mul_limit hx hy

theorem unit_mul {a : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ a) :
    ‖x*y‖ ≤ a := by simpa only [one_mul] using mul_limit hx hy

theorem small2 {a : ℝ} (hx : ‖x‖ ≤ a) : ‖2*x‖ ≤ a/2 := by
  rw [norm_mul,two_norm];linarith

theorem sq_bound (hx : ‖x‖ ≤ r) : ‖x^2‖ ≤ r^2 := by
  rw [sq,sq]; exact mul_limit hx hx

theorem rr (hr : 0 ≤ r) (hr' : r ≤ 1) : r^2 ≤ r := pow_le_of_le_one hr hr' (by decide)

theorem unit_lin (h : ‖s‖ ≤ 1) : ‖1-2*s‖=1 := by
  apply unit_half
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  exact small2 h

theorem den (hd : ‖d‖ ≤ 1/4) (hs : ‖s‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖tangentD d s w z‖ = 1 ∧ ‖tangentD d s w z - 1‖ ≤ 1/2 := by
  refine (fun t => ⟨unit_half t,t⟩) ?_
  rw [show tangentD d s w z-1= -(2*s+d*(s^2+s*(w+z))) by unfold tangentD;ring,norm_neg]
  exact add_norm_le (small2 hs) (mul_unit (hd.trans (by norm_num))
    (add_norm_le (by simpa using sq_bound hs) (mul_unit hs (add_norm_le hw hz))))

theorem w_bound (hd : ‖d‖ ≤ 1/4) (h : DiskEq d s w) (hs : ‖s‖ ≤ r)
    (hw : ‖w‖ ≤ 1) (hr : r ≤ 1) : ‖w‖ ≤ r^2 := by
  have ht := (den hd (hs.trans hr) hw (show ‖(0:K₂)‖≤1 by simp)).1
  have hu : tangentD d s w 0*w = s^2*s := by
    unfold tangentD; unfold DiskEq at h
    linear_combination h
  have hz := mul_unit (sq_bound hs) (hs.trans hr)
  rw [←hu,norm_mul,ht,one_mul] at hz
  exact hz

theorem slope_bound (hd : ‖d‖ ≤ 1/4) (hr : r ≤ 1)
    (hs : ‖s‖ ≤ r) (ht : ‖t‖ ≤ r) (hw : ‖w‖ ≤ r^2) (hz : ‖z‖ ≤ r^2) :
    ‖tangentN d s t z / tangentD d s w z‖ ≤ r^2 := by
  have hr₂ := (rr ((norm_nonneg _).trans hs) hr).trans hr
  have hu := hz.trans hr₂
  rw [norm_div,(den hd (hs.trans hr) (hw.trans hr₂) hu).1,div_one,tangentN]
  refine add_norm_le (add_norm_le (add_norm_le (add_norm_le (sq_bound hs) ?_)
    (sq_bound ht)) ?_) ?_
  · simpa only [sq] using mul_limit hs ht
  · exact unit_mul (two_norm.le.trans (by norm_num)) hz
  exact unit_mul (hd.trans (by norm_num))
    (add_norm_le (unit_mul (add_norm_le (hs.trans hr) (ht.trans hr)) hz)
      (by rw [sq];exact mul_unit hz hu))

theorem lead_unit (hd : ‖d‖ ≤ 1/4) (hl : ‖l‖ ≤ 1) :
    ‖lead d l‖=1 ∧ ‖lead d l-1‖ ≤ 1/2 := by
  refine (fun t => ⟨unit_half t,t⟩) ?_
  rw [lead,add_sub_cancel_left]
  exact mul_unit (hd.trans (by norm_num)) (add_norm_le hl (by simpa using sq_bound hl))

def corr (d l b : K₂) := next d l b / lead d l

theorem corr_bound (hd : ‖d‖ ≤ 1/4) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hl : ‖l‖ ≤ r^2) (hb : ‖b‖ ≤ r^2) : ‖corr d l b‖ ≤ r^2/2 := by
  have hl' := hl.trans ((rr hr hr').trans hr')
  rw [corr,norm_div,(lead_unit hd hl').1,div_one,next]
  refine add_norm_le (small2 hl) ?_
  have hz := mul_limit (hd.trans (by norm_num : (1:ℝ)/4 ≤ 1/2))
    (add_norm_le hb (unit_mul (mul_unit (two_norm.le.trans (by norm_num)) hl') hb))
  linarith

def reflect (x : K₂) : K₂ := -x/(1-2*x)

theorem reflection {u v : K₂} (P : Chart u v s w) (hs : ‖s‖≤1) :
    Chart u (-v-2*u) (reflect s) (-w/(1-2*s)) := by
  have h := unit_nonzero (unit_lin hs)
  constructor
  · rw [← mul_div_assoc]
    apply (div_eq_iff h).mpr
    rw [P.2]
    linear_combination P.1
  rw [reflect,P.2,←mul_div_assoc,mul_neg]

theorem norm_refl (hs : ‖s‖≤1) : ‖reflect s‖=‖s‖ := by
  rw [reflect,norm_div,unit_lin hs,div_one,norm_neg]

theorem reflect_err (hs : ‖s‖≤r) (hr : r≤1) : ‖reflect s+s‖≤r^2/2 := by
  have h := unit_nonzero (unit_lin (hs.trans hr))
  rw [show reflect s+s= -(2*s^2)/(1-2*s) by
        apply (eq_div_iff h).mpr
        rw [add_mul,reflect,div_mul_cancel₀ _ h]; ring,
    norm_div,unit_lin (hs.trans hr),div_one,norm_neg]
  exact small2 (sq_bound hs)

def thirdS (d s t l b : K₂) := -(s+t+corr d l b)

theorem sum_bound (hd : ‖d‖ ≤ 1/4) (hr : r ≤ 1) (hs : ‖s‖ ≤ r) (ht : ‖t‖ ≤ r)
    (hl : ‖l‖ ≤ r^2) (hb : ‖b‖ ≤ r^2) :
    let u := thirdS d s t l b
    ‖u‖≤r ∧ ‖l*u+b‖≤1 ∧ ‖reflect u-(s+t)‖≤r^2/2 := by
  intro u
  have h0 := (norm_nonneg _).trans hs
  have hrr := rr h0 hr
  have hc := corr_bound hd h0 hr hl hb
  have hu : ‖u‖ ≤ r := by
    rw [show u= -(s+t+corr d l b) from rfl,norm_neg]
    exact add_norm_le (add_norm_le hs ht) (hc.trans (by linarith))
  refine ⟨hu,(add_norm_le (mul_unit hl (hu.trans hr)) hb).trans (hrr.trans hr),?_⟩
  rw [show reflect u-(s+t) = reflect u+u+corr d l b by dsimp only [u,thirdS]; ring]
  exact add_norm_le (reflect_err hu hr) hc

#print axioms w_bound
#print axioms slope_bound
#print axioms corr_bound
#print axioms reflection
#print axioms sum_bound
end DotsCurve.Center.Receiver.Tube