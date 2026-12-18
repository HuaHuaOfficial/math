import DotsCrossKGerm

/-! Invariant readout at the cusp on the original three-root model.
Keeping the reciprocal coordinate regular avoids any choice of square root
over the coefficient field. -/
set_option autoImplicit false
set_option maxHeartbeats 1320000
noncomputable section
namespace DotsLift.CrossPrime.Triad.ComplexFrame
open Filter Topology PeriodPair
variable {α β δ:ℚ} (D:ComplexFrame α β) (f:Disk) {t:ℂ}
def ground (δ : ℚ) (t : ℂ) :=
  t^2 / Xreg D f δ t

def reading (δ : ℚ) (t : ℂ) :=
  -t * Xreg D f δ t / ((δ:ℂ) * Yreg D f δ t)

theorem reading_chart (hu : variableAt D f δ t ∉ D.L.lattice) :
    reading D f δ t = -D.x (variableAt D f δ t) /
      ((δ:ℂ) * D.y (variableAt D f δ t)) := by
  have ht : t ≠ 0 := by
    intro h
    exact hu (by rw [h,variable_zero]; exact zero_mem _)
  rw [reading,lens_x D (f:=f) hu,lens_y D (f:=f) hu]
  generalize D.x (variableAt D f δ t) = x
  generalize D.y (variableAt D f δ t) = y
  rw [show -t*(t^2*x)=t^3*(-x) by ring,
    show (δ:ℂ)*(t^3*y)=t^3*((δ:ℂ)*y) by ring,mul_div_mul_left _ _ (pow_ne_zero _ ht)]

theorem ground_zero (δ : ℚ) :
    ground D f δ 0=0 := by simp [ground]

theorem reading_zero (δ : ℚ) :
    reading D f δ 0=0 := by simp [reading]

theorem ground_analytic (hd : δ ≠ 0) :
    AnalyticAt ℂ (ground D f δ) 0 := by
  have h : AnalyticAt ℂ (fun t : ℂ => t^2) 0 := analyticAt_id.pow 2
  have hX : Xreg D f δ 0 ≠ 0 := by
    rw [X_zero D f];exact div_ne_zero one_ne_zero (pow_ne_zero _ (by exact_mod_cast hd))
  exact h.div (X_analytic D f hd) hX

theorem reading_analytic (hd : δ ≠ 0) :
    AnalyticAt ℂ (reading D f δ) 0 := by
  have hd' : (δ:ℂ) ≠ 0 := by exact_mod_cast hd
  refine (analyticAt_id.neg.mul (X_analytic D f hd)).div
    ((analyticAt_const (v:=(δ:ℂ))).mul (Y_analytic D f hd)) ?_
  exact mul_ne_zero hd' (by rw [Y_zero D f]; exact div_ne_zero (by norm_num) (pow_ne_zero _ hd'))

private theorem tangent {A B:ℂ} {X Y : ℂ → ℂ}
    (hx : AnalyticAt ℂ X t) (hy : AnalyticAt ℂ Y t)
    (h : ∀ᶠ u in 𝓝 t, Y u^2=X u*(X u-A*u^2)*(X u-B*u^2)) :
    2*Y t*deriv Y t = deriv X t * (3*X t^2-2*(A+B)*t^2*X t+A*B*t^4) -
      2*t*X t*((A+B)*X t-2*A*B*t^2) := by
  have he : (fun u => Y u^2) =ᶠ[𝓝 t] (fun u => X u*(X u-A*u^2)*(X u-B*u^2)) := h
  have dx := hx.differentiableAt.hasDerivAt
  have dy := hy.differentiableAt.hasDerivAt
  have dt := (hasDerivAt_id' t).fun_pow 2
  have hh := ((dy.fun_pow 2).congr_of_eventuallyEq he.symm).unique
    ((dx.mul (dx.sub (dt.const_mul A))).mul (dx.sub (dt.const_mul B)))
  simp only [Pi.mul_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hh
  linear_combination hh

private theorem differential {X Y X' Y' z w R S c : ℂ}
    (hy : Y ≠ 0) (hx : X ≠ 0) (hc : c ≠ 0)
    (h : Y^2=X*(X-R*z^2)*(X-S*z^2))
    (hp : z * X' - 2*X=2*c*w*Y)
    (hh : 2*Y*Y'=X'*(3*X^2-2*(R+S)*z^2*X+R*S*z^4)-2*z*X*((R+S)*X-2*R*S*z^2)) :
    ((-1*X + -z*X')*(c*Y) - -z*X*(c*Y'))/(c*Y)^2 =
      w * (1 + c^2 * ((-z*X/(c*Y))^2) * ((R+S)-2*R*S*(z^2/X))) := by
  let A := 3*X^2-2*(R+S)*z^2*X+R*S*z^4
  have he : z*Y'-3*Y=c*w*A := by
    apply mul_left_cancel₀ (show 2*Y≠0 from mul_ne_zero two_ne_zero hy)
    unfold A
    linear_combination z*hh - 6*h + (3*X^2-2*(R+S)*z^2*X+R*S*z^4)*hp
  have hk : w * (1 + c^2 * ((-z*X/(c*Y))^2) * ((R+S)-2*R*S*(z^2/X))) * (c*Y)^2 =
      w*c^2*(Y^2 + z^2*X*((R+S)*X-2*R*S*z^2)) := by
    field_simp
  rw [div_eq_iff (pow_ne_zero _ (mul_ne_zero hc hy)),hk]
  unfold A at he
  linear_combination -c*Y*hp + c*X*he - 3*w*c^2*h

theorem invariant (hd : δ ≠ 0) :
    let H := ground D f δ
    let U := reading D f δ
    ∀ᶠ t in 𝓝 (0:ℂ),
      H t=(δ:ℂ)^2*U t^2*(1-(α:ℂ)*H t)*(1-(β:ℂ)*H t) ∧
      deriv U t=deriv f.f t *
        (1+(δ:ℂ)^2*U t^2*(((α:ℂ)+(β:ℂ))-2*(α:ℂ)*β*H t)) := by
  have hd' : (δ:ℂ) ≠ 0 := by exact_mod_cast hd
  have hx := X_analytic D f hd
  have hy := Y_analytic D f hd
  have hx₀ : Xreg D f δ 0 ≠ 0 := by
    rw [X_zero D f];exact div_ne_zero one_ne_zero (pow_ne_zero _ hd')
  have hy₀ : Yreg D f δ 0 ≠ 0 := by
    rw [Y_zero D f];exact div_ne_zero (by norm_num) (pow_ne_zero _ hd')
  dsimp only
  filter_upwards [hx.eventually_analyticAt,hy.eventually_analyticAt,
    hx.continuousAt.eventually_ne hx₀,hy.continuousAt.eventually_ne hy₀,
    (cusp_system D f hd).eventually_nhds] with t x y hX hY hs
  obtain ⟨h,hp⟩ := hs.self_of_nhds
  constructor
  · unfold ground reading
    generalize Xreg D f δ t = X at hX h ⊢
    generalize Yreg D f δ t = Y at hY h ⊢
    field_simp
    linear_combination t^2*h
  · have he := tangent x y (A:=(α:ℂ)) (B:=(β:ℂ)) (hs.mono fun _ h => h.1)
    have hf := (((hasDerivAt_id' t).neg.mul x.differentiableAt.hasDerivAt).div
      (y.differentiableAt.hasDerivAt.const_mul (δ:ℂ)) (mul_ne_zero hd' hY))
    exact hf.deriv.trans (differential hY hX hd' h hp he)

theorem reading_odd (ho:∀z,f.f (-z)= -f.f z) (hd : δ ≠ 0) :
    (fun t => reading D f δ (-t)) =ᶠ[𝓝 (0:ℂ)] (fun t => -reading D f δ t) := by
  have hp := punctured D f hd
  rw [eventually_nhdsWithin_iff] at hp
  filter_upwards [hp] with t ht
  by_cases ht' : t=0
  · subst t; simp [reading_zero]
  have he : variableAt D f δ (-t) = -variableAt D f δ t := by
    rw [variableAt,variableAt,ho,mul_neg]
  have hh : variableAt D f δ (-t) ∉ D.L.lattice := by
    rw [he,Submodule.neg_mem_iff]; exact ht ht'
  rw [reading_chart D f hh,reading_chart D f (ht ht'),he,ComplexFrame.x,ComplexFrame.x,
    ComplexFrame.y,ComplexFrame.y,
    D.L.weierstrassP_neg,D.L.derivWeierstrassP_neg]
  simp only [neg_div,mul_neg,div_neg,neg_neg]

theorem even_zero (ho:∀z,f.f (-z)= -f.f z) (hd : δ ≠ 0) {n : ℕ} (he : Even n) :
    iteratedDeriv n (reading D f δ) 0 = 0 := by
  have h := (reading_odd D f ho hd).iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg,iteratedDeriv_fun_neg,neg_zero,he.neg_one_pow,one_smul] at h
  exact (mul_eq_zero.mp (show 2*iteratedDeriv n (reading D f δ) 0=0 by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left two_ne_zero


#print axioms reading_chart
#print axioms ground_analytic
#print axioms reading_analytic
#print axioms invariant
#print axioms even_zero
end DotsLift.CrossPrime.Triad.ComplexFrame
end
