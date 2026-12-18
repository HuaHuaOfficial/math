import DotsCMJets

/-! CP323. The infinity germs are those of one marked period map. The
integral-period condition below is a conditional statement: it is not
asserted for an arbitrary Euler family. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section

namespace DotsCurve.Center.Receiver.CM.Return.Landing
open PeriodPair Velu QSeries UpperHalfPlane Filter Topology
open scoped Classical

variable {m δ : ℚ} {N : ℕ} {b : ℕ → ℤ} {L : PeriodPair} {a d : ℂ}
    (D : DotsCM.Analytic.Mark L a d)

theorem qt_zero : Tendsto (fun z : ℍ => qt z) atImInfty (𝓝[≠] (0:ℂ)) := by
  simpa only [qt,Function.comp_def,Function.Periodic.qParam,Complex.ofReal_one,div_one] using
    (Function.Periodic.qParam_tendsto (by norm_num : (0:ℝ)<1)).comp
    UpperHalfPlane.tendsto_coe_atImInfty

theorem x_at_infty (hm : WP.lam L a d = (m:ℂ)) (hb : Allow N b) (hd : δ ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n A 0=(r:ℂ)) ∧
      ∀ᶠ z : ℍ in atImInfty,
        (qt ↑z)^2 * WP.x L a d (arg m N b ((δ:ℂ)/D.r) z) = A (qt ↑z) := by
  refine ⟨Xreg D m N b δ,X_analytic D m hb hd,
    fun n => (cusp_jets D hm hb hd n).1,?_⟩
  filter_upwards [qt_zero.eventually (punctured D m hb hd)] with z hz
  exact (lens_x D hz).symm

theorem y_at_infty (hm : WP.lam L a d = (m:ℂ)) (hb : Allow N b) (hd : δ ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ n : ℕ, ∃ r : ℚ, iteratedDeriv n A 0=(r:ℂ)) ∧
      ∀ᶠ z : ℍ in atImInfty,
        (qt ↑z)^3 * D.y (arg m N b ((δ:ℂ)/D.r) z) = A (qt ↑z) := by
  refine ⟨Yreg D m N b δ,Y_analytic D m hb hd,
    fun n => (cusp_jets D hm hb hd n).2,?_⟩
  filter_upwards [qt_zero.eventually (punctured D m hb hd)] with z hz
  exact (lens_y D hz).symm

theorem period_coordinates {z w : ℂ} (hp : z - w ∈ L.lattice) :
    WP.x L a d z = WP.x L a d w ∧ D.y z = D.y w := by
  have hx := L.weierstrassP_add_coe w ⟨z - w,hp⟩
  have hy := L.derivWeierstrassP_add_coe w ⟨z - w,hp⟩
  change L.weierstrassP (w+(z-w)) = _ at hx
  change L.derivWeierstrassP (w+(z-w)) = _ at hy
  rw [show w+(z-w)=z by ring] at hx hy
  simp [WP.x,DotsCM.Analytic.Mark.y,hx,hy]

theorem param_at_infty {M : Model}
    (hm : WP.lam L a d=(m:ℂ)) (hN : 1<N) (hb : Allow N b) (hd : δ ≠ 0)
    (he : ∀ᶠ z : ℍ in atImInfty, chart M N ↑z 2 ≠ 0 ∧
       chart M N ↑z 0 = chart M N ↑z 2 * WP.x L a d (arg m N b ((δ:ℂ)/D.r) z) ∧
       chart M N ↑z 1 = chart M N ↑z 2 * D.y (arg m N b ((δ:ℂ)/D.r) z)) :
    Param M m hN b (periodMap D hm) ((δ:ℂ)/D.r) ∧
      (∀ᶠ z : ℍ in atImInfty, chart M N ↑z 2 ≠ 0 ∧
        periodMap D hm (arg m N b ((δ:ℂ)/D.r) z) ≠ 0) := by
  have he' : ∀ᶠ z : ℍ in atImInfty, arg m N b ((δ:ℂ)/D.r) z ∉ L.lattice :=
    qt_zero.eventually (punctured D m hb hd)
  refine ⟨?_,(he.and he').mono (fun z hz => ⟨hz.1.1,
    mt (period_kernel D hm _).mp hz.2⟩)⟩
  obtain ⟨A,hA⟩ := (atImInfty_mem _).mp (he.and he')
  obtain ⟨z,hz⟩ : ∃ z : ℍ, A < z.im := by
    have h : ∀ᶠ z : ℍ in atImInfty, A < z.im :=
      (tendsto_comap.eventually (eventually_gt_atTop A))
    exact h.exists
  apply param_of_germ D hm hN hb (z₀:=(z:ℂ)) z.im_pos (hA z hz.le).2
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
    (Complex.continuous_im.continuousAt (x:=(z:ℂ))).eventually (Ioi_mem_nhds hz)] with w hw ha
  exact (hA ⟨w,hw⟩ (le_of_lt (show A < w.im from ha))).1.2

end DotsCurve.Center.Receiver.CM.Return.Landing
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.x_at_infty
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.y_at_infty
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.period_coordinates
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.param_at_infty
end

/-! CP324. The actual invariant local readout on the smooth Legendre branch.
After deleting the 2-Euler factor, normalized U is odd. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open Filter Topology PeriodPair

variable {L : PeriodPair} {α β : ℂ} (D : DotsCM.Analytic.Mark L α β)
    {m δ : ℚ} {N : ℕ} {b : ℕ → ℤ} {t : ℂ}

def ground (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) (t : ℂ) :=
  t^2 / Xreg D m N b δ t

def reading (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) (t : ℂ) :=
  -t * Xreg D m N b δ t / ((δ:ℂ) * Yreg D m N b δ t)

theorem reading_chart (hu : variableAt D m N b δ t ∉ L.lattice) :
    reading D m N b δ t = -WP.x L α β (variableAt D m N b δ t) /
      ((δ:ℂ) * D.y (variableAt D m N b δ t)) := by
  have ht : t ≠ 0 := by
    intro h
    exact hu (by rw [h,variable_zero]; exact zero_mem _)
  rw [reading,lens_x D hu,lens_y D hu]
  generalize WP.x L α β (variableAt D m N b δ t) = x
  generalize D.y (variableAt D m N b δ t) = y
  rw [show -t*(t^2*x)=t^3*(-x) by ring,
    show (δ:ℂ)*(t^3*y)=t^3*((δ:ℂ)*y) by ring,mul_div_mul_left _ _ (pow_ne_zero _ ht)]

theorem ground_zero (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) :
    ground D m N b δ 0=0 := by simp [ground]

theorem reading_zero (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) :
    reading D m N b δ 0=0 := by simp [reading]

theorem ground_analytic (m : ℚ) (hb : Allow N b) (hd : δ ≠ 0) :
    AnalyticAt ℂ (ground D m N b δ) 0 := by
  have h : AnalyticAt ℂ (fun t : ℂ => t^2) 0 := analyticAt_id.pow 2
  have hX : Xreg D m N b δ 0 ≠ 0 := by
    rw [X_zero D m hb];exact div_ne_zero one_ne_zero (pow_ne_zero _ (by exact_mod_cast hd))
  exact h.div (X_analytic D m hb hd) hX

theorem reading_analytic (m : ℚ) (hb : Allow N b) (hd : δ ≠ 0) :
    AnalyticAt ℂ (reading D m N b δ) 0 := by
  have hd' : (δ:ℂ) ≠ 0 := by exact_mod_cast hd
  refine (analyticAt_id.neg.mul (X_analytic D m hb hd)).div
    ((analyticAt_const (v:=(δ:ℂ))).mul (Y_analytic D m hb hd)) ?_
  exact mul_ne_zero hd' (by rw [Y_zero D m hb]; exact div_ne_zero (by norm_num) (pow_ne_zero _ hd'))

private theorem tangent {X Y : ℂ → ℂ}
    (hx : AnalyticAt ℂ X t) (hy : AnalyticAt ℂ Y t)
    (h : ∀ᶠ u in 𝓝 t, Y u^2=X u*(X u-u^2)*(X u-(m:ℂ)*u^2)) :
    2*Y t*deriv Y t = deriv X t * (3*X t^2-2*(1+(m:ℂ))*t^2*X t+(m:ℂ)*t^4) -
      2*t*X t*((1+(m:ℂ))*X t-2*(m:ℂ)*t^2) := by
  have he : (fun u => Y u^2) =ᶠ[𝓝 t] (fun u => X u*(X u-u^2)*(X u-(m:ℂ)*u^2)) := h
  have dx := hx.differentiableAt.hasDerivAt
  have dy := hy.differentiableAt.hasDerivAt
  have dt := (hasDerivAt_id' t).fun_pow 2
  have hh := ((dy.fun_pow 2).congr_of_eventuallyEq he.symm).unique
    ((dx.mul (dx.sub dt)).mul (dx.sub (dt.const_mul (m:ℂ))))
  simp only [Pi.mul_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hh
  linear_combination hh

private theorem differential {X Y X' Y' z w M c : ℂ}
    (hy : Y ≠ 0) (hx : X ≠ 0) (hc : c ≠ 0)
    (h : Y^2=X*(X-z^2)*(X-M*z^2))
    (hp : z * X' - 2*X=2*c*w*Y)
    (hh : 2*Y*Y'=X'*(3*X^2-2*(1+M)*z^2*X+M*z^4)-2*z*X*((1+M)*X-2*M*z^2)) :
    ((-1*X + -z*X')*(c*Y) - -z*X*(c*Y'))/(c*Y)^2 =
      w * (1 + c^2 * ((-z*X/(c*Y))^2) * ((1+M)-2*M*(z^2/X))) := by
  let A := 3*X^2-2*(1+M)*z^2*X+M*z^4
  have he : z*Y'-3*Y=c*w*A := by
    apply mul_left_cancel₀ (show 2*Y≠0 from mul_ne_zero two_ne_zero hy)
    unfold A
    linear_combination z*hh - 6*h + (3*X^2-2*(1+M)*z^2*X+M*z^4)*hp
  have hk : w * (1 + c^2 * ((-z*X/(c*Y))^2) * ((1+M)-2*M*(z^2/X))) * (c*Y)^2 =
      w*c^2*(Y^2 + z^2*X*((1+M)*X-2*M*z^2)) := by
    field_simp
  rw [div_eq_iff (pow_ne_zero _ (mul_ne_zero hc hy)),hk]
  unfold A at he
  linear_combination -c*Y*hp + c*X*he - 3*w*c^2*h

theorem invariant (hm : WP.lam L α β=(m:ℂ)) (hb : Allow N b) (hd : δ ≠ 0) :
    let H := ground D m N b δ
    let U := reading D m N b δ
    ∀ᶠ t in 𝓝 (0:ℂ),
      H t=(δ:ℂ)^2*U t^2*(1-H t)*(1-(m:ℂ)*H t) ∧
      deriv U t=deriv (eichlerDisk m N b) t *
        (1+(δ:ℂ)^2*U t^2*((1+(m:ℂ))-2*(m:ℂ)*H t)) := by
  have hd' : (δ:ℂ) ≠ 0 := by exact_mod_cast hd
  have hx := X_analytic D m hb hd
  have hy := Y_analytic D m hb hd
  have hx₀ : Xreg D m N b δ 0 ≠ 0 := by
    rw [X_zero D m hb];exact div_ne_zero one_ne_zero (pow_ne_zero _ hd')
  have hy₀ : Yreg D m N b δ 0 ≠ 0 := by
    rw [Y_zero D m hb];exact div_ne_zero (by norm_num) (pow_ne_zero _ hd')
  dsimp only
  filter_upwards [hx.eventually_analyticAt,hy.eventually_analyticAt,
    hx.continuousAt.eventually_ne hx₀,hy.continuousAt.eventually_ne hy₀,
    (cusp_system D hm hb hd).eventually_nhds] with t x y hX hY hs
  obtain ⟨h,hp⟩ := hs.self_of_nhds
  constructor
  · unfold ground reading
    generalize Xreg D m N b δ t = X at hX h ⊢
    generalize Yreg D m N b δ t = Y at hY h ⊢
    field_simp
    linear_combination t^2*h
  · have he := tangent x y (m:=m) (hs.mono fun _ h => h.1)
    have hf := (((hasDerivAt_id' t).neg.mul x.differentiableAt.hasDerivAt).div
      (y.differentiableAt.hasDerivAt.const_mul (δ:ℂ)) (mul_ne_zero hd' hY))
    exact hf.deriv.trans (differential hY hX hd' h hp he)

theorem allow_zero (N : ℕ) : Allow N 0 := by
  intro p _ _
  simp

theorem odd_eichler (m : ℚ) (h2 : 2 ∣ N) (t : ℂ) :
    eichlerDisk m N 0 (-t)= -eichlerDisk m N 0 t := by
  unfold eichlerDisk
  rw [←tsum_neg]
  refine tsum_congr fun n => ?_
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨i,rfl⟩ := even_iff_two_dvd.mp h
    simp [coeff,a_bad h2]
  · rw [h.neg_pow,mul_neg]

theorem reading_odd (m : ℚ) (h2 : 2 ∣ N) (hd : δ ≠ 0) :
    (fun t => reading D m N 0 δ (-t)) =ᶠ[𝓝 (0:ℂ)] (fun t => -reading D m N 0 δ t) := by
  have hp := punctured D m (allow_zero N) hd
  rw [eventually_nhdsWithin_iff] at hp
  filter_upwards [hp] with t ht
  by_cases ht' : t=0
  · subst t; simp [reading_zero]
  have he : variableAt D m N 0 δ (-t) = -variableAt D m N 0 δ t := by
    rw [variableAt,variableAt,odd_eichler m h2,mul_neg]
  have hh : variableAt D m N 0 δ (-t) ∉ L.lattice := by
    rw [he,Submodule.neg_mem_iff]; exact ht ht'
  rw [reading_chart D hh,reading_chart D (ht ht'),he,WP.x,WP.x,
    DotsCM.Analytic.Mark.y,DotsCM.Analytic.Mark.y,
    L.weierstrassP_neg,L.derivWeierstrassP_neg]
  simp only [neg_div,mul_neg,div_neg,neg_neg]

theorem even_zero (m : ℚ) (h2 : 2 ∣ N) (hd : δ ≠ 0) {n : ℕ} (he : Even n) :
    iteratedDeriv n (reading D m N 0 δ) 0 = 0 := by
  have h := (reading_odd D m h2 hd).iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg,iteratedDeriv_fun_neg,neg_zero,he.neg_one_pow,one_smul] at h
  exact (mul_eq_zero.mp (show 2*iteratedDeriv n (reading D m N 0 δ) 0=0 by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left two_ne_zero

end DotsCurve.Center.Receiver.CM.QSeries
#print axioms DotsCurve.Center.Receiver.CM.QSeries.reading_chart
#print axioms DotsCurve.Center.Receiver.CM.QSeries.ground_analytic
#print axioms DotsCurve.Center.Receiver.CM.QSeries.reading_analytic
#print axioms DotsCurve.Center.Receiver.CM.QSeries.invariant
#print axioms DotsCurve.Center.Receiver.CM.QSeries.odd_eichler
#print axioms DotsCurve.Center.Receiver.CM.QSeries.even_zero
end