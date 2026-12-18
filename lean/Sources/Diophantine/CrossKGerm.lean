import DotsCrossKPeriod
import DotsCMGerm

/-! The normalized disk is allowed to be any true analytic primitive.
A rational differential scalar, not the geometric square root of α,
controls both leading coefficients and the full cubic system. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace DotsLift.CrossPrime.Triad
open Filter Topology PeriodPair DotsCurve.Center.Receiver
open scoped Classical

structure Disk where
  f : ℂ → ℂ
  zero : f 0=0
  lead : HasDerivAt f 1 0
  analytic : ∀ {t : ℂ}, ‖t‖<1 → AnalyticAt ℂ f t

theorem Disk.off (L : PeriodPair) (f : Disk) {c : ℂ} (hc : c≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), c*f.f t ∉ L.lattice := by
  have hd := (f.lead).const_mul c
  have he := (analyticAt_const (v:=c)).mul (f.analytic (t:=0) (by simp))
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), c*f.f t ≠0 := by
    refine he.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hh
    have hz := hd.congr_of_eventuallyEq
      (show (fun _ : ℂ => (0:ℂ)) =ᶠ[𝓝 (0:ℂ)] _ from Filter.EventuallyEq.symm hh)
    exact hc (by simpa using hz.unique (hasDerivAt_const _ _))
  have hv := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have ht := hd.continuousAt
  change Tendsto _ _ (𝓝 (c*f.f 0)) at ht
  rw [f.zero,mul_zero] at ht
  filter_upwards [hn, (ht.mono_left nhdsWithin_le_nhds).eventually (eventually_mem_set.mpr hv)]
    with t hne hmem
  exact fun hm => hmem ⟨hm,hne⟩


namespace ComplexFrame
variable {α β : ℚ} (D : ComplexFrame α β) (f : Disk) {δ : ℚ} {t : ℂ}

def variableAt (δ : ℚ) (t : ℂ) :=
  ((δ:ℂ)/D.r)*f.f t

def hub (δ : ℚ) (t : ℂ) :=
  (δ:ℂ) * dslope (f.f) 0 t

def Xreg (δ : ℚ) (t : ℂ) :=
  let u := variableAt D f δ t
  (1 + u^2 * (D.L.weierstrassPExcept 0 u-℘[D.L] D.a))/(hub f δ t)^2

def Yreg (δ : ℚ) (t : ℂ) :=
  let u := variableAt D f δ t
  (-1 + u^3 * D.L.derivWeierstrassPExcept 0 u / 2)/(hub f δ t)^3

theorem variable_zero (δ : ℚ) :
    variableAt D f δ 0=0 := by rw [variableAt,f.zero,mul_zero]

theorem hub_zero (δ : ℚ) :
    hub f δ 0=(δ:ℂ) := by rw [hub,dslope_same,(f.lead).deriv,mul_one]

theorem hub_id (δ : ℚ) (t : ℂ) :
    variableAt D f δ t * D.r = t * hub f δ t := by
  have ht : t*dslope (f.f) 0 t=f.f t := by
    simpa only [sub_zero,f.zero,smul_eq_mul] using sub_smul_dslope (f.f) 0 t
  rw [variableAt,hub,←ht]
  have hd := D.rne
  field_simp

theorem X_zero (δ : ℚ) :
    Xreg D f δ 0 = 1/(δ:ℂ)^2 := by
  simp [Xreg,variable_zero,hub_zero f]

theorem Y_zero (δ : ℚ) :
    Yreg D f δ 0 = -1/(δ:ℂ)^3 := by
  simp [Yreg,variable_zero,hub_zero f]

theorem X_analytic (hd : δ≠0) :
    AnalyticAt ℂ (Xreg D f δ) 0 := by
  have h := f.analytic (t:=0) (by simp)
  have hU : AnalyticAt ℂ (variableAt D f δ) 0 := analyticAt_const.mul h
  have hV : AnalyticAt ℂ (hub f δ) 0 := analyticAt_const.mul (h.dslope 0)
  have hP : AnalyticAt ℂ (D.L.weierstrassPExcept 0) (variableAt D f δ 0) :=
    by rw [variable_zero];exact D.L.analyticAt_weierstrassPExcept 0
  exact (analyticAt_const.add ((hU.pow 2).mul ((hP.comp hU).sub analyticAt_const))).div
    (hV.pow 2) (pow_ne_zero 2 (by rw [hub_zero f];exact_mod_cast hd))

theorem Y_analytic (hd : δ≠0) :
    AnalyticAt ℂ (Yreg D f δ) 0 := by
  have h := f.analytic (t:=0) (by simp)
  have hU : AnalyticAt ℂ (variableAt D f δ) 0 := analyticAt_const.mul h
  have hV : AnalyticAt ℂ (hub f δ) 0 := analyticAt_const.mul (h.dslope 0)
  have hP : AnalyticAt ℂ (D.L.derivWeierstrassPExcept 0) (variableAt D f δ 0) :=
    by rw [variable_zero];exact D.L.analyticAt_derivWeierstrassPExcept 0
  exact (analyticAt_const.add (((hU.pow 3).mul (hP.comp hU)).div
    (analyticAt_const (v:=(2:ℂ))) (by norm_num))).div
    (hV.pow 3) (pow_ne_zero 3 (by rw [hub_zero f];exact_mod_cast hd))

variable {f}

theorem lens_x (hu : variableAt D f δ t∉D.L.lattice) :
    Xreg D f δ t=t^2*D.x (variableAt D f δ t) := by
  set u := variableAt D f δ t
  have hu0 : u≠0 := fun he => hu (by rw [he]; exact zero_mem _)
  have hr := D.rne
  have h := hub_id D f δ t
  change u * D.r = t * hub f δ t at h
  have hh := mul_ne_zero hu0 hr
  rw [h] at hh
  have hv := right_ne_zero_of_mul hh
  have hp : ℘[D.L] u=D.L.weierstrassPExcept 0 u + 1/u^2 := by
    simpa using (D.L.weierstrassPExcept_add 0 u).symm
  change (1+u^2*(D.L.weierstrassPExcept 0 u-℘[D.L] D.a))/(hub f δ t)^2=_
  generalize hub f δ t = v at h hv ⊢
  rw [x,hp,show t=u*D.r/v from (eq_div_iff hv).mpr h.symm]
  field_simp
  ring

theorem lens_y (hu : variableAt D f δ t∉D.L.lattice) :
    Yreg D f δ t=t^3*D.y (variableAt D f δ t) := by
  set u := variableAt D f δ t
  have hu0 : u≠0 := fun he => hu (by rw [he]; exact zero_mem _)
  have hr := D.rne
  have h := hub_id D f δ t
  change u * D.r = t * hub f δ t at h
  have hh := mul_ne_zero hu0 hr
  rw [h] at hh
  have hv := right_ne_zero_of_mul hh
  have hp : ℘'[D.L] u=D.L.derivWeierstrassPExcept 0 u-2/u^3 := by
    simpa using (D.L.derivWeierstrassPExcept_sub 0 u).symm
  change (-1+u^3*D.L.derivWeierstrassPExcept 0 u/2)/(hub f δ t)^3=_
  generalize hub f δ t = v at h hv ⊢
  rw [y,hp,show t=u*D.r/v from
    (eq_div_iff hv).mpr h.symm]
  field_simp
  ring

theorem lens_diff (ht : ‖t‖<1)
    (hu : variableAt D f δ t∉D.L.lattice) :
    t * deriv (Xreg D f δ) t - 2 * Xreg D f δ t =
      2*(δ:ℂ) * deriv (f.f) t * Yreg D f δ t := by
  have hF := (f.analytic ht).differentiableAt.hasDerivAt
  have hU : HasDerivAt (variableAt D f δ)
      ((δ:ℂ)/D.r * deriv (f.f) t) t := hF.const_mul _
  have hx := ((WP.diff₁ D.L hu).comp t hU).sub_const (℘[D.L] D.a)
  have hg := ((hasDerivAt_id' t).fun_pow 2).mul (hx.div_const (D.r^2))
  have hEq : Xreg D f δ =ᶠ[𝓝 t] (fun s : ℂ =>
      s^2*D.x (variableAt D f δ s)) := by
    filter_upwards [hU.continuousAt.preimage_mem_nhds
      (D.L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with s hs
    exact lens_x D hs
  rw [(hg.congr_of_eventuallyEq hEq).deriv,lens_x D hu,lens_y D hu]
  dsimp only [x,y,Function.comp_apply,id_eq]
  have hr := D.rne
  norm_num
  field_simp
  ring

theorem lens_cubic 
    (hu : variableAt D f δ t∉D.L.lattice) :
    (Yreg D f δ t)^2 = Xreg D f δ t *
      (Xreg D f δ t - (α:ℂ)*t^2) * (Xreg D f δ t - (β:ℂ)*t^2) := by
  have h := equation.mp (D.regular hu).1
  rw [lens_x D hu,lens_y D hu,mul_pow,h]
  ring

variable (f)

theorem punctured (hd : δ≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), variableAt D f δ t∉D.L.lattice :=
  Disk.off D.L f (div_ne_zero (by exact_mod_cast hd) D.rne)

theorem cusp_system  (hd : δ≠0) :
    ∀ᶠ t in 𝓝 (0:ℂ),
      (Yreg D f δ t)^2 = Xreg D f δ t *
        (Xreg D f δ t - (α:ℂ)*t^2) * (Xreg D f δ t - (β:ℂ)*t^2) ∧
      t * deriv (Xreg D f δ) t - 2 * Xreg D f δ t =
        2*(δ:ℂ) * deriv (f.f) t * Yreg D f δ t := by
  have hp := punctured D f hd
  rw [eventually_nhdsWithin_iff] at hp
  filter_upwards [hp,Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with t h ht
  rw [Metric.mem_ball,dist_zero_right] at ht
  by_cases hn : t=0
  · subst t
    have hu : (δ:ℂ)≠0 := by exact_mod_cast hd
    rw [Y_zero D f,X_zero D f,(f.lead).deriv]
    constructor <;> field_simp <;> ring
  · exact ⟨lens_cubic D (h hn),lens_diff D ht (h hn)⟩


end ComplexFrame
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.X_analytic
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.Y_analytic
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.lens_x
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.lens_y
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.cusp_system
