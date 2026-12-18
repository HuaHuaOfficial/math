import AstraCramerPower
import AstraCubePhysical
import AstraPrimeIntersections
import DotsPrimeExceptional
import DotsPrimeLocal
import DotsPrimeUniform
import KIntegral
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 1000000

-- AstraLogDisc
section








/-! A normalized analytic logarithm on a zero-free disk, with a Cauchy bound
on its derivative that depends only on the upper modulus ratio. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

variable {f : ℂ → ℂ} {B : ℝ}

theorem normalized_log (hf : DifferentiableOn ℂ f (ball 0 1))
    (hn : ∀ z ∈ ball (0:ℂ) 1, f z≠0) :
    ∃ g : ℂ → ℂ, g 0=0 ∧ (∀ z ∈ ball (0:ℂ) 1, HasDerivAt g (logDeriv f z) z) ∧
      ∀ z ∈ ball (0:ℂ) 1, f z = f 0 * Complex.exp (g z) := by
  have hl : DifferentiableOn ℂ (logDeriv f) (ball 0 1) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g,hg0,hg⟩ := hl.isExactOn_ball.with_val_at 0 0
  refine ⟨g,hg0,hg,?_⟩
  let u := fun z => f z * Complex.exp (-g z)
  have hu (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : HasDerivAt u 0 z := by
    have h₁ := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h₂ : HasDerivAt (fun w => -g w) (-(logDeriv f z)) z := (hg z hz).neg
    have h₃ := h₁.mul h₂.cexp
    have he : deriv f z * Complex.exp (-g z) +
        f z * (Complex.exp (-g z) * -(logDeriv f z)) = 0 := by
      rw [logDeriv_apply]
      have := hn z hz
      field_simp
      ring
    exact he ▸ h₃
  have hud : DifferentiableOn ℂ u (ball 0 1) :=
    fun z hz => (hu z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) 1).isPreconnected hud
    (fun w hw => (hu w hw).deriv) hz (mem_ball_self zero_lt_one)
  change f z * Complex.exp (-g z) = f 0 * Complex.exp (-g 0) at he
  rw [hg0,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,←div_eq_mul_inv] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

theorem deriv_bound {g : ℂ → ℂ} (hB : 0<B)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0=0) (hm : ∀ z ∈ ball (0:ℂ) 1, (g z).re ≤ B)
    {s : ℂ} (hs : ‖s‖ ≤ 3/4) : ‖deriv g s‖ ≤ 112*B := by
  have sub : closedBall s (1/8) ⊆ ball (0:ℂ) 1 := by
    apply closedBall_subset_ball'
    rw [dist_zero_right]
    linarith
  have hd : DiffContOnCl ℂ g (ball s (1/8)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball s (by norm_num : (1/8:ℝ)≠0)]
    exact hg.mono sub
  have hnorm (z : ℂ) (hz : z ∈ sphere s (1/8)) : ‖g z‖ ≤ 14*B := by
    have hr : ‖z‖ ≤ 7/8 := by
      have hh := mem_sphere.mp hz
      rw [dist_eq_norm] at hh
      linarith [norm_sub_norm_le z s]
    apply (borelCaratheodory_zero hB hg (fun _ h => hm _ h) zero_lt_one
      (sub (sphere_subset_closedBall hz)) hg0).trans
    apply (div_le_iff₀ (by linarith : 0<1-‖z‖)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hr hB.le]
  exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd hnorm).trans
    (by linarith)

theorem zero_free_bound (hB : 0<B)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hn : ∀ z ∈ ball (0:ℂ) 1, f z≠0)
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ Real.exp B * ‖f 0‖)
    {s : ℂ} (hs : ‖s‖ ≤ 3/4) : ‖logDeriv f s‖ ≤ 112*B := by
  obtain ⟨g,hg0,hg,he⟩ := normalized_log hf hn
  have hd : DifferentiableOn ℂ g (ball 0 1) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hr (z : ℂ) (hz : z∈ball (0:ℂ) 1) : (g z).re ≤ B := by
    have h := hm z hz
    rw [he z hz,norm_mul,Complex.norm_exp,mul_comm (Real.exp B)] at h
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h
      (norm_pos_iff.mpr (hn 0 (mem_ball_self zero_lt_one))))
  have hs' : s ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; linarith
  rw [←(hg s hs').deriv]
  exact deriv_bound hB hd hg0 hr hs

end G5.AstraLogDisc




end

end

-- AstraZeroGeometry
section


/-! Geometry of the local disks and the elementary de la Vallée Poussin
kernel inequalities at the line Re(s)=1+η. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex

def line (x t : ℝ) : ℂ := ⟨1+x,t⟩

def kernel (v u : ℝ) : ℝ := v/(v^2+u^2)

variable {η δ t : ℝ}

theorem line_re (x t : ℝ) : (line x t).re=1+x := rfl

theorem line_im (x t : ℝ) : (line x t).im=t := rfl

theorem kernel_value (x y t u : ℝ) :
    (1/(line x t-line y u)).re = kernel (x-y) (t-u) := by
  rw [one_div,Complex.inv_re,Complex.normSq_apply,sub_re,sub_im,
    line_re,line_re,line_im,line_im,kernel,add_sub_add_left_eq_sub]
  ring

theorem kernel_zero {x : ℝ} (hx : 0<x) : kernel x 0=1/x := by
  rw [kernel]
  field_simp
  ring

theorem line_dist (x y t u : ℝ) :
    ‖line x t-line y u‖^2 = (x-y)^2+(t-u)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,line_re,line_re,line_im,line_im]
  ring

theorem inside (hη : 0<η) (hs : η≤1/128) (t : ℝ) :
    ‖line η t-line (1/16) t‖≤3*(1/8)/4 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [line_dist]
  nlinarith [mul_nonneg hη.le (show 0≤1/8-η by linarith)]

theorem root_inside (hs : η≤1/128) (hδ : 0≤δ) (hb : δ≤η/8)
    {u : ℝ} (hu : |t-u|≤2*η) : ‖line (-δ) u-line (1/16) t‖ < 1/8 := by
  have h₁ : (-δ-1/16)^2 ≤ (3/32:ℝ)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by norm_num : (0:ℝ)<3/32)]
    apply abs_le.mpr
    constructor <;> linarith
  have h₂ : (u-t)^2≤(1/32:ℝ)^2 := by
    apply sq_le_sq.mpr
    rw [abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<1/32)]
    linarith
  have hd := line_dist (-δ) (1/16) u t
  nlinarith [norm_nonneg (line (-δ) u-line (1/16) t)]

theorem central_gain (hη : 0<η) (hδ : 0≤δ) (hb : δ≤η/8) :
    8/9 ≤ η*kernel (η+δ) 0 := by
  have hx : 0 < η+δ := by linarith
  rw [kernel_zero hx,←mul_div_assoc,mul_one]
  apply (le_div_iff₀ hx).mpr
  linarith

theorem twin_gain (hη : 0<η) (hδ : 0≤δ) (hb : δ≤η/8) (ht : |t|≤η) :
    1/6 ≤ η*kernel (η+δ) (2*t) := by
  have hx : 0 < η+δ := by linarith
  have hh : t^2 ≤ η^2 := sq_le_sq.mpr (by rw [abs_of_pos hη]; exact ht)
  have he := pow_le_pow_left₀ hx.le (show η+δ≤9*η/8 by linarith) 2
  rw [kernel,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg hη.le hδ]

theorem pole_cap (hη : 0<η) (u : ℝ) : η*kernel η u ≤ 1 := by
  rw [kernel,←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg u]

theorem pole_far (hη : 0<η) (ht : η≤|t|) : η*kernel η (2*t) ≤ 1/5 := by
  have hh : η^2≤t^2 := sq_le_sq.mpr (by rw [abs_of_pos hη]; exact ht)
  rw [kernel,←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem pole_large (hη : 0<η) (ht : 4*η≤|t|) : η*kernel η t ≤ 1/17 := by
  have hh : (4*η)^2≤t^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by positivity : 0<4*η)]
    exact ht)
  rw [kernel,←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

end G5.AstraLogDisc








end

end

-- AstraZeroPeel
section




/-! Removing one zero from the inner unit disk without increasing
the supremum on the disk of radius 4. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

variable {f : ℂ → ℂ} {a z : ℂ} {M : ℝ}

def peel (f : ℂ → ℂ) (a z : ℂ) : ℂ := 2 * dslope f a z

theorem peeled_analytic (hf : AnalyticOnNhd ℂ f (closedBall 0 4)) (a : ℂ) :
    AnalyticOnNhd ℂ (peel f a) (closedBall 0 4) := by
  intro z hz
  exact analyticAt_const.mul ((hf z hz).dslope a)

theorem peel_eq (ha : f a=0) (z : ℂ) : (z-a)*peel f a z=2*f z := by
  have hs : (z-a)*dslope f a z=f z := by
    simpa only [smul_eq_mul,ha,sub_zero] using sub_smul_dslope f a z
  rw [peel,mul_left_comm,hs]

theorem peel_grow (ha : f a=0) (hr : ‖a‖<1) :
    2*‖f 0‖ ≤ ‖peel f a 0‖ := by
  have h := congrArg norm (peel_eq ha 0)
  rw [norm_mul,norm_mul,zero_sub,norm_neg,norm_ofNat] at h
  rw [←h]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.le

theorem peel_sphere (ha : f a=0) (hr : ‖a‖<1)
    (hm : ∀ z ∈ sphere (0:ℂ) 4, ‖f z‖ ≤ M) :
    ∀ z ∈ sphere (0:ℂ) 4, ‖peel f a z‖ ≤ M := by
  intro z hz
  have h := congrArg norm (peel_eq ha z)
  rw [norm_mul,norm_mul,norm_ofNat] at h
  have hz' := mem_sphere.mp hz
  rw [dist_zero_right] at hz'
  have he : 2≤‖z-a‖ := by linarith [norm_sub_norm_le z a]
  have hh := mul_le_mul_of_nonneg_right he (norm_nonneg (peel f a z))
  rw [h] at hh
  linarith [hm z hz]

theorem bound_inside (hf : AnalyticOnNhd ℂ f (closedBall 0 4))
    (hm : ∀ z ∈ sphere (0:ℂ) 4, ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖≤4) : ‖f z‖ ≤ M := by
  apply norm_le_of_forall_mem_frontier_norm_le (show Bornology.IsBounded (ball (0:ℂ) 4) from isBounded_ball)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (4:ℝ)≠0)]
    exact hf.differentiableOn
  · rw [frontier_ball _ (by norm_num : (4:ℝ)≠0)]
    exact hm
  rw [closure_ball _ (by norm_num : (4:ℝ)≠0),mem_closedBall,dist_zero_right]
  exact hz

theorem peel_zero (ha : f a=0) (z : ℂ) :
    f z=0 ↔ z=a ∨ peel f a z=0 := by
  have h := congrArg (fun x : ℂ => x=0) (peel_eq ha z)
  simpa only [mul_eq_zero,sub_eq_zero,show (2:ℂ)≠0 by norm_num,false_or] using
    (Iff.of_eq h).symm

theorem peel_logDeriv (hf : AnalyticOnNhd ℂ f (closedBall 0 4))
    (ha : f a=0) (hz : ‖z‖≤4) (hn : f z≠0) :
    logDeriv f z = 1/(z-a) + logDeriv (peel f a) z := by
  have h := mt (peel_zero ha z).mpr hn
  have hp : peel f a z ≠ 0 := fun e => h (.inr e)
  have ha' : z-a ≠ 0 := sub_ne_zero.mpr (fun e => h (.inl e))
  have he : (fun w => 2 * f w) = (fun w => w-a) * peel f a := by
    funext w
    exact (peel_eq ha w).symm
  have hd : HasDerivAt (fun w => w-a) 1 z := (hasDerivAt_id' z).sub_const a
  have hu : DifferentiableAt ℂ (peel f a) z :=
    (peeled_analytic hf a z (by rw [mem_closedBall,dist_zero_right]; exact hz)).differentiableAt
  rw [←logDeriv_const_mul (f:=f) z 2 (by norm_num),he,
    logDeriv_mul z ha' hp hd.differentiableAt hu,
    logDeriv_apply (fun w => w-a),hd.deriv]

end G5.AstraLogDisc






end

end

-- AstraZeroStrip
section


/-!
Exact local zero factorization. Each step doubles the modulus at the
center, so the boundary estimate itself bounds the number of factors.
The product identity records multiplicities, including repeated roots.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

variable {f g : ℂ → ℂ} {M : ℝ} {Z : List ℂ}

def poles (Z : List ℂ) (z : ℂ) : ℂ := (Z.map fun a => 1/(z-a)).sum

structure Stripped (f g : ℂ → ℂ) (M : ℝ) (Z : List ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (closedBall 0 4)
  boundary : ∀ z ∈ sphere (0:ℂ) 4, ‖g z‖ ≤ M
  growth : 2^Z.length * ‖f 0‖ ≤ ‖g 0‖
  no_zero : ∀ z ∈ ball (0:ℂ) 1, g z ≠ 0
  roots : ∀ a, a ∈ Z ↔ ‖a‖<1 ∧ f a=0
  factors : ∀ z : ℂ, 2^Z.length * f z = (Z.map fun a => z-a).prod * g z
  logarithmic : ∀ z : ℂ, ‖z‖≤4 → f z≠0 →
    logDeriv f z = poles Z z + logDeriv g z

theorem Stripped.cons {a : ℂ} (h : Stripped (peel f a) g M Z)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 4)) (ha : f a=0) (hr : ‖a‖<1) :
    Stripped f g M (a::Z) := by
  refine ⟨h.analytic,h.boundary,?_,h.no_zero,?_,?_,?_⟩
  · rw [List.length_cons,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (peel_grow ha hr) (by positivity)).trans h.growth
  · intro b
    rw [List.mem_cons,h.roots,peel_zero ha]
    by_cases e : b=a
    · simp [e,hr]
    simp [e]
  · intro z
    rw [List.length_cons,pow_succ,mul_assoc,←peel_eq ha,List.map_cons,List.prod_cons]
    change 2^Z.length * ((z-a)*peel f a z) = ((z-a)*_)*g z
    rw [mul_left_comm,h.factors,mul_assoc]
  intro z hz hn
  have hn' : peel f a z≠0 := fun e => hn ((peel_zero ha z).mpr (.inr e))
  rw [peel_logDeriv hf ha hz hn,h.logarithmic z hz hn']
  simp only [poles,List.map_cons,List.sum_cons,add_assoc]

theorem strip_aux (n : ℕ) (hf : AnalyticOnNhd ℂ f (closedBall 0 4))
    (hm : ∀ z ∈ sphere (0:ℂ) 4, ‖f z‖ ≤ M)
    (hn : M < 2^n * ‖f 0‖) : ∃ (Z : List ℂ) (g : ℂ → ℂ), Stripped f g M Z := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact False.elim (hn.not_ge (bound_inside hf hm (z:=0) (by norm_num)))
  | succ n ih =>
    by_cases hz : ∃ a : ℂ, ‖a‖<1 ∧ f a=0
    · obtain ⟨a,hr,ha⟩ := hz
      rw [pow_succ,mul_assoc] at hn
      obtain ⟨Z,g,h⟩ := ih (peeled_analytic hf a) (peel_sphere ha hr hm)
        (hn.trans_le (mul_le_mul_of_nonneg_left (peel_grow ha hr) (by positivity)))
      exact ⟨a::Z,g,h.cons hf ha hr⟩
    refine ⟨[],f,hf,hm,by simp,?_,?_,by simp,by simp [poles]⟩
    · intro z h e
      exact hz ⟨z,by simpa only [mem_ball,dist_zero_right] using h,e⟩
    intro z
    exact iff_of_false (List.not_mem_nil) (fun e => hz ⟨z,e⟩)

theorem strip (hf : AnalyticOnNhd ℂ f (closedBall 0 4))
    (h0 : f 0≠0) (hm : ∀ z ∈ sphere (0:ℂ) 4, ‖f z‖ ≤ M) :
    ∃ (Z : List ℂ) (g : ℂ → ℂ), Stripped f g M Z := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / ‖f 0‖) (show (1:ℝ)<2 by norm_num)
  exact strip_aux n hf hm ((div_lt_iff₀ (norm_pos_iff.mpr h0)).mp hn)

end G5.AstraLogDisc




end

end

-- AstraTitchmarsh
section


/-! A local logarithmic derivative estimate with explicit constants.
Only the center and the outer circle enter the modulus bound. No
nonvanishing assumption is needed on either circumference. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

variable {f g : ℂ → ℂ} {B : ℝ} {Z : List ℂ}

theorem Stripped.count (h : Stripped f g (Real.exp B * ‖f 0‖) Z) (h0 : f 0≠0) :
    (Z.length:ℝ) ≤ B / Real.log 2 := by
  have hm := bound_inside h.analytic h.boundary (z:=0) (by norm_num)
  have ht : (2:ℝ)^Z.length ≤ Real.exp B :=
    le_of_mul_le_mul_right (h.growth.trans hm) (norm_pos_iff.mpr h0)
  have hh := Real.log_le_log (by positivity) ht
  rw [Real.log_pow,Real.log_exp] at hh
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hh

theorem Stripped.derivative (h : Stripped f g (Real.exp B * ‖f 0‖) Z) (hB : 0<B)
    {z : ℂ} (hz : ‖z‖≤3/4) (hn : f z≠0) :
    ‖logDeriv f z - poles Z z‖ ≤ 112*B := by
  rw [h.logarithmic z (by linarith) hn,add_sub_cancel_left]
  have hsub : ball (0:ℂ) 1 ⊆ closedBall 0 4 := by
    intro w hw
    rw [mem_ball] at hw
    rw [mem_closedBall]
    linarith
  have hcenter : ‖f 0‖≤‖g 0‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans h.growth
  apply zero_free_bound hB (h.analytic.differentiableOn.mono hsub) h.no_zero _ hz
  intro w hw
  have hh := hsub hw
  rw [mem_closedBall,dist_zero_right] at hh
  exact (bound_inside h.analytic h.boundary hh).trans
    (mul_le_mul_of_nonneg_left hcenter (Real.exp_pos B).le)

theorem logDeriv_disk (hB : 0<B) (hf : AnalyticOnNhd ℂ f (closedBall 0 4))
    (h0 : f 0≠0) (hm : ∀ z ∈ sphere (0:ℂ) 4, ‖f z‖ ≤ Real.exp B * ‖f 0‖) :
    ∃ Z : List ℂ, (Z.length:ℝ) ≤ B / Real.log 2 ∧
      (∀ a : ℂ, a ∈ Z ↔ ‖a‖ < 1 ∧ f a=0) ∧
      (∃ g : ℂ → ℂ, Stripped f g (Real.exp B * ‖f 0‖) Z) ∧
      ∀ z : ℂ, ‖z‖≤3/4 → f z≠0 →
        ‖logDeriv f z - poles Z z‖ ≤ 112*B := by
  obtain ⟨Z,g,h⟩ := strip hf h0 hm
  exact ⟨Z,h.count h0,h.roots,⟨g,h⟩,fun _ hz hn => h.derivative hB hz hn⟩

end G5.AstraLogDisc





end

end

-- AstraLogRescale
section


/-! Transport the logarithmic derivative estimate to a disk of arbitrary
center and scale, retaining the same finite list for the whole inner disk. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

variable {f : ℂ → ℂ} {B r : ℝ} {c : ℂ}

def spread (c : ℂ) (r : ℝ) (z : ℂ) : ℂ := c + r*z

theorem spread_norm (c : ℂ) (hr : 0<r) (z : ℂ) :
    ‖spread c r z-c‖ = r*‖z‖ := by
  rw [spread,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem spread_onto (c : ℂ) (hr : 0<r) (s : ℂ) : ∃ z, spread c r z=s := by
  refine ⟨(s-c)/(r:ℂ),?_⟩
  have hn : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold spread
  field_simp
  ring

theorem spread_poles (c : ℂ) (hr : 0<r) (Z : List ℂ) (z : ℂ) :
    (r:ℂ) * poles (Z.map (spread c r)) (spread c r z) = poles Z z := by
  have hn : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  induction Z with
  | nil => simp [poles]
  | cons a Z ih =>
    have hs : spread c r z - spread c r a = (r:ℂ)*(z-a) := by
      rw [spread,spread,add_sub_add_left_eq_sub,mul_sub]
    simp only [poles,List.map_cons,List.sum_cons] at ih ⊢
    rw [mul_add,ih,hs,one_div,one_div,mul_inv,mul_inv_cancel_left₀ hn]

theorem spread_derivative (c : ℂ) (r : ℝ) (z : ℂ)
    (hf : DifferentiableAt ℂ f (spread c r z)) :
    logDeriv (f ∘ spread c r) z = (r:ℂ) * logDeriv f (spread c r z) := by
  have hd : HasDerivAt (spread c r) (r:ℂ) z := by
    have h := ((hasDerivAt_id' z).const_mul (r:ℂ)).const_add c
    rw [mul_one] at h
    exact h
  rw [logDeriv_apply,logDeriv_apply,(hf.hasDerivAt.comp z hd).deriv,Function.comp_apply]
  ring

theorem transport_bound {Z : List ℂ} (c : ℂ) (hr : 0<r) (z : ℂ)
    (hf : DifferentiableAt ℂ f (spread c r z))
    (hz : ‖logDeriv (f ∘ spread c r) z - poles Z z‖ ≤ 112*B) :
    ‖logDeriv f (spread c r z) - poles (Z.map (spread c r)) (spread c r z)‖ ≤
      112*B/r := by
  rw [spread_derivative c r z hf,← spread_poles c hr Z z,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hz
  exact (le_div_iff₀' hr).mpr hz

end G5.AstraLogDisc




end

end

-- AstraLogBall
section


/-!
Titchmarsh's local logarithmic derivative lemma on an arbitrary disk.
The pole list is shared by all evaluation points and counts repetitions.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

variable {f : ℂ → ℂ} {B r : ℝ} {c : ℂ}

theorem logDeriv_ball (hr : 0<r) (hB : 0<B)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4*r))) (h0 : f c≠0)
    (hm : ∀ z ∈ sphere c (4*r), ‖f z‖ ≤ Real.exp B * ‖f c‖) :
    ∃ Z : List ℂ, (Z.length:ℝ) ≤ B/Real.log 2 ∧
      (∀ a, a ∈ Z ↔ ‖a-c‖<r ∧ f a=0) ∧
      ∀ z, ‖z-c‖≤3*r/4 → f z≠0 →
        ‖logDeriv f z - poles Z z‖ ≤ 112*B/r := by
  have hmap (z : ℂ) (hz : ‖z‖≤4) : spread c r z∈closedBall c (4*r) := by
    rw [mem_closedBall,dist_eq_norm,spread_norm c hr,mul_comm 4]
    exact mul_le_mul_of_nonneg_left hz hr.le
  have hs : AnalyticOnNhd ℂ (f ∘ spread c r) (closedBall 0 4) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hd : AnalyticAt ℂ (spread c r) z :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (hf _ (hmap z hz)).comp hd
  have he : (f ∘ spread c r) 0=f c := by simp [spread]
  have hb : ∀ z ∈ sphere (0:ℂ) 4,
      ‖(f ∘ spread c r) z‖ ≤ Real.exp B * ‖(f ∘ spread c r) 0‖ := by
    intro z hz
    rw [he,Function.comp_apply]
    apply hm
    rw [mem_sphere,dist_zero_right] at hz
    rw [mem_sphere,dist_eq_norm,spread_norm c hr,hz,mul_comm]
  obtain ⟨W,hW,hz,_,hl⟩ := logDeriv_disk hB hs (he.trans_ne h0) hb
  refine ⟨W.map (spread c r),by simpa using hW,?_,?_⟩
  · intro a
    rw [List.mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨h,n⟩ := (hz u).mp hu
      rw [spread_norm c hr]
      exact ⟨by nlinarith,n⟩
    rintro ⟨h,n⟩
    obtain ⟨u,rfl⟩ := spread_onto c hr a
    rw [spread_norm c hr] at h
    exact ⟨u,(hz u).mpr ⟨by nlinarith,n⟩,rfl⟩
  intro z h hn
  obtain ⟨u,rfl⟩ := spread_onto c hr z
  rw [spread_norm c hr] at h
  have hu : ‖u‖≤3/4 := by nlinarith
  exact transport_bound c hr u ((hf _ (hmap u (by linarith))).differentiableAt)
    (hl u hu hn)

end G5.AstraLogDisc



end

end

-- AstraZeroPoles
section


/-! Contributions of genuine zeros to the real part of the logarithmic derivative. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

variable {z a b : ℂ} {Z : List ℂ}

theorem poles_cons (a : ℂ) (Z : List ℂ) (z : ℂ) :
    poles (a::Z) z=1/(z-a)+poles Z z := by simp [poles]

theorem positive_pole (h : a.re≤z.re) : 0 ≤ (1/(z-a)).re := by
  rw [one_div,Complex.inv_re,Complex.sub_re]
  exact div_nonneg (sub_nonneg.mpr h) (Complex.normSq_nonneg _)

theorem poles_pos (hz : ∀ a ∈ Z, a.re≤z.re) : 0 ≤ (poles Z z).re := by
  induction Z with
  | nil => simp [poles]
  | cons a Z ih =>
    rw [poles_cons,add_re]
    exact add_nonneg (positive_pole (hz a List.mem_cons_self))
      (ih fun b hb => hz b (List.mem_cons_of_mem _ hb))

theorem one_pole (hz : ∀ a ∈ Z, a.re≤z.re) (ha : a ∈ Z) :
    (1/(z-a)).re ≤ (poles Z z).re := by
  induction Z with
  | nil => simp at ha
  | cons w Z ih =>
    have ht (b : ℂ) (hb : b ∈ Z) := hz b (List.mem_cons_of_mem _ hb)
    rw [poles_cons,add_re]
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_add_of_nonneg_right (poles_pos ht)
    exact (ih ht h).trans (le_add_of_nonneg_left (positive_pole (hz w List.mem_cons_self)))

theorem two_poles (hz : ∀ a ∈ Z, a.re≤z.re)
    (ha : a ∈ Z) (hb : b ∈ Z) (hne : a≠b) :
    (1/(z-a)).re + (1/(z-b)).re ≤ (poles Z z).re := by
  induction Z with
  | nil => simp at ha
  | cons w Z ih =>
    have ht (u : ℂ) (hu : u ∈ Z) := hz u (List.mem_cons_of_mem _ hu)
    rw [poles_cons,add_re]
    rcases List.mem_cons.mp ha with hea|hat
    · subst w
      exact add_le_add (le_refl _) (one_pole ht ((List.mem_cons.mp hb).resolve_left hne.symm))
    rcases List.mem_cons.mp hb with heb|hbt
    · subst w
      rw [add_comm]
      exact add_le_add (le_refl _) (one_pole ht hat)
    exact (ih ht hat hbt).trans (le_add_of_nonneg_left (positive_pole (hz w List.mem_cons_self)))

theorem norm_poles {δ : ℝ} (hδ : 0<δ) (hz : ∀ a ∈ Z, δ ≤ ‖z-a‖) :
    ‖poles Z z‖ ≤ (Z.length:ℝ)/δ := by
  induction Z with
  | nil => simp [poles]
  | cons a Z ih =>
    have ht (u : ℂ) (hu : u ∈ Z) := hz u (List.mem_cons_of_mem _ hu)
    rw [poles_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_div,add_comm ((Z.length:ℝ)/δ)]
    apply (norm_add_le _ _).trans
    rw [norm_div,norm_one]
    exact add_le_add (one_div_le_one_div_of_le hδ (hz a List.mem_cons_self)) (ih ht)

end G5.AstraLogDisc





end

end

-- AstraLogBounds
section


/-! Real-part lower bounds at points to the right of all zeros,
and a norm bound when the evaluation point avoids the zeros. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex Metric Set

structure Controlled (f : ℂ → ℂ) (c : ℂ) (r B : ℝ) : Prop where
  radius : 0<r
  positive : 0<B
  analytic : AnalyticOnNhd ℂ f (closedBall c (4*r))
  center : f c≠0
  boundary : ∀ z ∈ sphere c (4*r), ‖f z‖ ≤ Real.exp B * ‖f c‖
  right : ∀ z : ℂ, 1<z.re → f z≠0

namespace Controlled
variable {f : ℂ → ℂ} {B r : ℝ} {c z a b : ℂ}

theorem lower_aux (h : Controlled f c r B) (hz : ‖z-c‖≤3*r/4) (hx : 1<z.re) :
    ∃ Z : List ℂ, (∀ a, a ∈ Z ↔ ‖a-c‖<r ∧ f a=0) ∧
      (∀ a ∈ Z, a.re≤z.re) ∧ (poles Z z).re ≤ (logDeriv f z).re + 112*B/r := by
  obtain ⟨Z,_,hZ,hb⟩ := logDeriv_ball h.radius h.positive h.analytic h.center h.boundary
  refine ⟨Z,hZ,?_,?_⟩
  · intro a ha
    exact le_of_not_gt fun he => h.right a (hx.trans he) ((hZ a).mp ha).2
  have ht := hb z hz (h.right z hx)
  rw [norm_sub_rev] at ht
  have hh := (Complex.re_le_norm _).trans ht
  rw [sub_re] at hh
  linarith

theorem lower (h : Controlled f c r B) (hz : ‖z-c‖≤3*r/4) (hx : 1<z.re) :
    0 ≤ (logDeriv f z).re + 112*B/r := by
  obtain ⟨Z,_,hp,he⟩ := h.lower_aux hz hx
  exact (poles_pos hp).trans he

theorem lower_one (h : Controlled f c r B) (hz : ‖z-c‖≤3*r/4) (hx : 1<z.re)
    (ha : ‖a-c‖<r) (hfa : f a=0) :
    (1/(z-a)).re ≤ (logDeriv f z).re + 112*B/r := by
  obtain ⟨Z,hZ,hp,he⟩ := h.lower_aux hz hx
  exact (one_pole hp ((hZ a).mpr ⟨ha,hfa⟩)).trans he

theorem lower_two (h : Controlled f c r B) (hz : ‖z-c‖≤3*r/4) (hx : 1<z.re)
    (ha : ‖a-c‖<r) (hfa : f a=0) (hb : ‖b-c‖<r) (hfb : f b=0) (hne : a≠b) :
    (1/(z-a)).re + (1/(z-b)).re ≤ (logDeriv f z).re + 112*B/r := by
  obtain ⟨Z,hZ,hp,he⟩ := h.lower_aux hz hx
  exact (two_poles hp ((hZ a).mpr ⟨ha,hfa⟩) ((hZ b).mpr ⟨hb,hfb⟩) hne).trans he

theorem upper (h : Controlled f c r B) (hz : ‖z-c‖≤3*r/4)
    {δ : ℝ} (hδ : 0<δ) (hd : ∀ a : ℂ, ‖a-c‖<r → f a=0 → δ≤‖z-a‖) :
    ‖logDeriv f z‖ ≤ 112*B/r + (B/Real.log 2)/δ := by
  have hn : f z≠0 := by
    intro he
    have ht := hd z (by linarith [h.radius]) he
    simp only [sub_self,norm_zero] at ht
    exact hδ.not_ge ht
  obtain ⟨Z,hc,hZ,hb⟩ := logDeriv_ball h.radius h.positive h.analytic h.center h.boundary
  have hp : ‖poles Z z‖ ≤ (Z.length:ℝ)/δ := norm_poles hδ (by
    intro a ha
    obtain ⟨hu,hv⟩ := (hZ a).mp ha
    exact hd a hu hv)
  exact (norm_le_norm_sub_add (logDeriv f z) (poles Z z)).trans
    (add_le_add (hb z hz hn) (hp.trans (div_le_div_of_nonneg_right hc hδ.le)))

end Controlled
end G5.AstraLogDisc





end

end

-- AstraZeroSlope
section



/-! Scaled real logarithmic derivatives near 1. A zero with
1−Re ρ ≤ η/8 contributes at least 8/9. For a nonreal conjugate pair
close to the axis, the other zero contributes at least 1/6 more. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLogDisc
open Complex

def slopeAt (f : ℂ → ℂ) (η t : ℝ) : ℝ := η * (logDeriv f (line η t)).re

abbrev window (f : ℂ → ℂ) (B t : ℝ) : Prop :=
  Controlled f (line (1/16) t) (1/8) B

variable {f : ℂ → ℂ} {η B δ t : ℝ}

theorem slope_lower (h : window f B t) (hη : 0<η) (hs : η≤1/128)
    (hb : 896*η*B ≤ 1/64) : -(1/64) ≤ slopeAt f η t := by
  have hh := h.lower (inside hη hs t) (by rw [line_re]; linarith)
  unfold slopeAt
  linarith [mul_le_mul_of_nonneg_left hh hη.le]

theorem slope_root (h : window f B t) (hη : 0<η) (hs : η≤1/128)
    (hb : 896*η*B ≤ 1/64) (hδ : 0≤δ) (hd : δ≤η/8) (hz : f (line (-δ) t)=0) :
    8/9-1/64 ≤ slopeAt f η t := by
  have hz' : ‖line (-δ) t - line (1/16) t‖ < 1/8 :=
    root_inside hs hδ hd (by rw [sub_self,abs_zero]; linarith)
  have hh := h.lower_one (inside hη hs t) (by rw [line_re]; linarith) hz' hz
  rw [kernel_value,sub_neg_eq_add,sub_self] at hh
  unfold slopeAt
  linarith [mul_le_mul_of_nonneg_left hh hη.le,central_gain hη hδ hd]

theorem slope_pair (h : window f B t) (hη : 0<η) (hs : η≤1/128)
    (hb : 896*η*B ≤ 1/64) (hδ : 0≤δ) (hd : δ≤η/8) (ht : |t|≤η) (ht0 : t≠0)
    (hz : f (line (-δ) t)=0) (hw : f (line (-δ) (-t))=0) :
    8/9+1/6-1/64 ≤ slopeAt f η t := by
  have hz' : ‖line (-δ) t - line (1/16) t‖ < 1/8 :=
    root_inside hs hδ hd (by rw [sub_self,abs_zero]; linarith)
  have hw' : ‖line (-δ) (-t) - line (1/16) t‖ < 1/8 :=
    root_inside hs hδ hd (by
      rw [sub_neg_eq_add,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith)
  have hne : line (-δ) t ≠ line (-δ) (-t) := by
    intro he
    have h' : t= -t := congrArg Complex.im he
    exact ht0 (by linarith)
  have hh := h.lower_two (inside hη hs t) (by rw [line_re]; linarith) hz' hz hw' hw hne
  rw [kernel_value,kernel_value,sub_neg_eq_add,sub_self,sub_neg_eq_add,←two_mul] at hh
  unfold slopeAt
  linarith [mul_le_mul_of_nonneg_left hh hη.le,central_gain hη hδ hd,twin_gain hη hδ hd ht]

end G5.AstraLogDisc




end

end

-- DotsSiegelSign
section





noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators ComplexOrder Topology
namespace DotsSiegel

/-- Coefficients in the variable t = 2-s. -/
def c (D : ℂ → ℂ) (n : ℕ) : ℂ := ((-1)^n * iteratedDeriv n D 2) / (n.factorial:ℂ)

theorem one_series {a : ℕ → ℂ} (ha : 0 ≤ a) (h1 : a 1=1)
    (hc : LSeries.abscissaOfAbsConv a < ((2:ℝ):EReal)) : 1 ≤ LSeries a (2:ℂ) := by
  have hs := LSeriesSummable_of_abscissaOfAbsConv_lt_re (f:=a) (s:=((2:ℝ):ℂ))
    (by simpa using hc)
  have h : LSeries.term a (2:ℝ) 1 ≤ LSeries a (2:ℝ) :=
    Summable.le_tsum hs 1 (fun i _ => LSeries.term_nonneg (ha i) _)
  simpa [LSeries.term,h1] using h

theorem c_pole (A : ℂ) (n : ℕ) : c (fun z => A * (z-1)⁻¹) n = A := by
  rw [c,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const n (Inv.inv : ℂ → ℂ) 1,
    iteratedDeriv_eq_iterate,iter_deriv_inv']
  dsimp only
  rw [show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  rw [div_eq_iff hn]
  calc
    _ = ((-1:ℂ)^n * (-1)^n) * (A * n.factorial) := by ring
    _ = _ := by rw [←mul_pow]; simp

theorem c_sub (D : ℂ → ℂ) (A : ℂ) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (he : D =ᶠ[𝓝 (2:ℂ)] fun z => F z - A * (z-1)⁻¹) (n : ℕ) :
    c D n = c F n - A := by
  have hp : AnalyticAt ℂ (fun z : ℂ => A * (z-1)⁻¹) 2 :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (by norm_num))
  have t := c_pole A n
  unfold c at t ⊢
  rw [he.iteratedDeriv_eq]
  rw [iteratedDeriv_fun_sub (n:=n) hF.contDiffAt hp.contDiffAt,
    mul_sub,sub_div,t]

theorem sign {G : ℂ → ℂ} {a : ℕ → ℂ} (ha : 0 ≤ a) (h1 : a 1=1)
    (hc : LSeries.abscissaOfAbsConv a < ((2:ℝ):EReal))
    (he : ∀ z : ℂ, 1 < z.re → G z = (z-1)*LSeries a z) (n : ℕ) :
    (if n=0 then 1 else 0) - (c (dslope G 1) n).re ≤ ‖G 1‖ := by
  have heq : dslope G 1 =ᶠ[𝓝 (2:ℂ)] fun z => LSeries a z - G 1 * (z-1)⁻¹ := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1:ℝ)<(2:ℂ).re by norm_num))] with s hs
    have h : 1 < s.re := hs
    have h' : s-1 ≠ 0 := sub_ne_zero.mpr (fun e => by subst s; simp at h)
    have hv := sub_smul_dslope G 1 s
    rw [smul_eq_mul,he s h] at hv
    apply mul_left_cancel₀ h'
    rw [hv,mul_sub,←mul_assoc,mul_comm (s-1) (G 1),mul_assoc, mul_inv_cancel₀ h', mul_one]
  have hF : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a _ (by simpa using hc)
  rw [c_sub _ _ hF heq,Complex.sub_re]
  have hh : (if n=0 then 1 else 0) ≤ (c (LSeries a) n).re := by
    split_ifs with hn
    · have ht := (Complex.le_def.mp (one_series ha h1 hc)).1
      simpa [c,hn] using ht
    · have ht := LSeries.iteratedDeriv_alternating ha hc n
      have hp : 0 ≤ (n.factorial:ℂ) := by exact_mod_cast Nat.zero_le _
      have hc' : 0 ≤ c (LSeries a) n := by
        apply div_nonneg _ hp
        simpa using ht
      exact (Complex.le_def.mp hc').1
  linarith [Complex.re_le_norm (G 1)]

end DotsSiegel


end

end

-- DotsSiegelInterp
section



noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsSiegel

theorem c_norm {D : ℂ → ℂ} {R M : ℝ} (hD : Differentiable ℂ D) (hR : 0 < R)
    (hm : ∀ z ∈ sphere (2:ℂ) R, ‖D z‖ ≤ M) (n : ℕ) :
    ‖c D n‖ * R^n ≤ M := by
  have a := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hD.diffContOnCl hm
  rw [c,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_natCast]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm M]
  exact (le_div_iff₀ (by positivity)).mp a

theorem c_sum {D : ℂ → ℂ} (hD : Differentiable ℂ D) (x : ℝ) :
    HasSum (fun n : ℕ => (c D n).re * (2-x)^n) (D x).re := by
  have hh : HasSum (fun n : ℕ => c D n * ((2-x:ℝ) : ℂ)^n) (D x) := by
    refine (hasSum_taylorSeries_of_entire hD 2 (x:ℂ)).congr_fun fun n => ?_
    rw [c,smul_eq_mul,smul_eq_mul,ofReal_sub,ofReal_ofNat,
      show (x:ℂ)-2=(-1)*(2-(x:ℂ)) by ring,mul_pow]
    ring
  simpa only [← ofReal_pow, mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using hasSum_re hh

/-- No cutoff in Taylor order: interpolate the coefficient lower bound
from arithmetic positivity with the upper bound from Cauchy's estimate. -/
theorem interp {D : ℂ → ℂ} {r x A M W : ℝ} (hD : Differentiable ℂ D)
    (hx : 0 ≤ 2-x) (hr : 2-x < r)
    (hm : ∀ z ∈ sphere (2:ℂ) (r^2), ‖D z‖ ≤ M)
    (ha : 0 ≤ A) (hw : A ≤ W) (he : A*M ≤ W^2)
    (hs : ∀ n, (if n=0 then 1 else 0) - (c D n).re ≤ A) :
    1 - (D x).re ≤ W*(1 - (2-x)/r)⁻¹ := by
  have hr' : 0 < r := hx.trans_lt hr
  have hw' := ha.trans hw
  have hc (n : ℕ) : ((if n=0 then 1 else 0) - (c D n).re) * r^n ≤ W := by
    by_cases h : n=0
    · simpa only [h,pow_zero,mul_one] using (hs n).trans hw
    simp only [h,↓reduceIte,zero_sub]
    have h1 : -(c D n).re ≤ A := by simpa only [h,↓reduceIte,zero_sub] using hs n
    have h2 : -(c D n).re * (r^2)^n ≤ M :=
      (mul_le_mul_of_nonneg_right (neg_le_abs _ |>.trans (abs_re_le_norm _))
        (by positivity)).trans (c_norm hD (sq_pos_of_pos hr') hm n)
    by_cases hy : 0 ≤ -(c D n).re
    · apply le_of_sq_le_sq _ hw'
      calc
        _ = -(c D n).re * (-(c D n).re * (r^2)^n) := by
          rw [mul_pow,pow_right_comm r 2 n]; ring
        _ ≤ A*M := mul_le_mul h1 h2 (by positivity) ha
        _ ≤ _ := he
    exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hy).le (by positivity)).trans hw'
  have h0 : HasSum (fun n : ℕ => if n = 0 then (1:ℝ) else 0) 1 := by
    simpa only [eq_comm] using hasSum_ite_eq (0:ℕ) (1:ℝ)
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hx hr'.le)
    ((div_lt_one hr').mpr hr)).mul_left W
  refine hasSum_le (fun n => ?_) (h0.sub (c_sum hD x)) hg
  have hu := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (div_nonneg hx hr'.le) n)
  rw [mul_assoc,←mul_pow,show r*((2-x)/r)=2-x by field_simp,sub_mul] at hu
  split_ifs at hu ⊢ with hn
  · simpa [hn] using hu
  · simpa using hu

end DotsSiegel


end

end

-- DotsSiegelGap
section


noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsSiegel

theorem zero_norm {G : ℂ → ℂ} {x : ℝ} (hx : x < 1) (hz : G x=0) :
    (1-x)*‖dslope G 1 x‖ = ‖G 1‖ := by
  have hh := congrArg norm (sub_smul_dslope G 1 (x:ℂ))
  rw [smul_eq_mul,norm_mul,←ofReal_one,←ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hx),neg_sub,hz,zero_sub,norm_neg] at hh
  exact hh

theorem derivative_border {G : ℂ → ℂ} {r M : ℝ} (hr : 1 < r)
    (hm : ∀ z ∈ closedBall (2:ℂ) (r^2), ‖G z‖ ≤ M) :
    ∀ z ∈ sphere (2:ℂ) (r^2), ‖dslope G 1 z‖ ≤ 2*M/(r^2-1) := by
  have ha : 0 < r^2-1 := by nlinarith
  have hb := hm 1 (mem_closedBall_iff_norm.mpr (by
    rw [show (1:ℂ)-2 = -1 by norm_num,norm_neg,norm_one]; linarith))
  intro z hz
  have hd : r^2-1 ≤ ‖z-1‖ := by
    have hu := norm_sub_le (z-1) (2-1)
    rw [sub_sub_sub_cancel_right, mem_sphere_iff_norm.mp hz, show (2:ℂ)-1=1 by norm_num,
      norm_one] at hu
    linarith
  rw [le_div_iff₀ ha,mul_comm]
  calc
    _ ≤ ‖z-1‖ * ‖dslope G 1 z‖ := by gcongr
    _ = ‖G z - G 1‖ := by rw [←norm_mul,←smul_eq_mul,sub_smul_dslope]
    _ ≤ ‖G z‖ + ‖G 1‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [hm z (sphere_subset_closedBall hz)]

def expense (r x : ℝ) := (1-x)⁻¹ + (1-(2-x)/r)⁻¹

theorem expense_pos {r x : ℝ} (hx : x < 1) (hr : 2-x < r) : 0 < expense r x := by
  have h₁ : 0 < 1-x := by linarith
  have h₂ : 0 < 1-(2-x)/r := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<r)).mpr hr)
  unfold expense
  positivity

/-- A pair of true zeros and arithmetic coefficient positivity force a quantitative
gap. No truncation in the derivative order and no asymptotic error terms. -/
theorem paired_gap {G : ℂ → ℂ} {r M x y : ℝ} (hG : Differentiable ℂ G) (hM : 0 ≤ M)
    (hx : x < 1) (hy : 0 < y) (hy' : y < 1) (hr : 2-x < r) (hs : 2-y < r)
    (hzx : G x=0) (hzy : G y=0)
    (hm : ∀ z ∈ sphere (2:ℂ) (r^2), ‖dslope G 1 z‖ ≤ M)
    (hc : ∀ n, (if n=0 then 1 else 0) - (c (dslope G 1) n).re ≤ ‖G 1‖) :
    1 ≤ (1-y) * (M*expense r x)^2 := by
  have hr0 : 1 < r := by linarith
  have hD : Differentiable ℂ (dslope G 1) :=
    fun z => ((hG.analyticAt z).dslope 1).differentiableAt
  have hdm : ‖dslope G 1 y‖ ≤ M := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD.diffContOnCl
      (fun z hz => hm z (frontier_ball_subset_sphere hz)) (subset_closure ?_)
    rw [mem_ball_iff_norm, ← ofReal_ofNat 2, ← ofReal_sub, norm_real,Real.norm_eq_abs,
      abs_of_neg (by linarith : y - 2 < 0)]
    nlinarith
  have hd : 0 ≤ 1-y := by linarith
  have hA : ‖G 1‖ ≤ (1-y)*M := by rw [←zero_norm hy' hzy]; gcongr
  let W := Real.sqrt (1-y) * M
  have hw : ‖G 1‖ ≤ W := by
    apply hA.trans
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith)) hM
  have he : ‖G 1‖ * M ≤ W^2 := by
    unfold W
    rw [mul_pow,Real.sq_sqrt hd,pow_two,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hM
  have hT := interp hD (by linarith : 0 ≤ 2-x) hr hm (norm_nonneg _) hw he hc
  have hf : (dslope G 1 x).re ≤ W*(1-x)⁻¹ := by
    apply (re_le_norm _).trans
    rw [←div_eq_mul_inv,le_div_iff₀ (by linarith),mul_comm,zero_norm hx hzx]
    exact hw
  have hu : 1 ≤ W*expense r x := by unfold expense; rw [mul_add]; linarith
  have hp := pow_le_pow_left₀ zero_le_one hu 2
  simpa only [W,one_pow,mul_assoc,mul_pow,Real.sq_sqrt hd] using hp

end DotsSiegel


end

end

-- DotsWindowRemove
section



noncomputable section
open Complex Metric Filter G5.AstraLogDisc
open scoped Classical Topology
namespace DotsWindow
variable {f : ℂ → ℂ} {c α z : ℂ} {B : ℝ}

theorem inside (hf : Differentiable ℂ f) (hw : Controlled f c (1/8) B)
    (hz : ‖z-c‖ ≤ 1/2) : ‖f z‖ ≤ Real.exp B * ‖f c‖ := by
  apply norm_le_of_forall_mem_frontier_norm_le
    (show Bornology.IsBounded (ball c (4*(1/8))) from isBounded_ball)
  · exact hf.diffContOnCl
  · rw [frontier_ball _ (by norm_num : 4*((1:ℝ)/8)≠0)]
    exact hw.boundary
  rw [closure_ball _ (by norm_num : 4*((1:ℝ)/8)≠0),mem_closedBall,dist_eq_norm]
  linarith

theorem remove_eq (hzero : f α=0) (z : ℂ) : (z-α)*dslope f α z=f z := by
  simpa only [smul_eq_mul,hzero,sub_zero] using sub_smul_dslope f α z

theorem remove_norm (hzero : f α=0) (z : ℂ) :
    ‖z-α‖ * ‖dslope f α z‖ = ‖f z‖ := by
  rw [←norm_mul,remove_eq hzero]

/-- One disk estimate valid for every location of the removed zero,
including coincidence with the new boundary. No separation required. -/
theorem uniform_deflation (hf : Differentiable ℂ f) (hw : Controlled f c (1/8) B)
    (hzero : f α = 0) (hz : ‖z-c‖ ≤ 3/8) :
    ‖dslope f α z‖ ≤ 16 * (Real.exp B * ‖f c‖) := by
  let M := Real.exp B * ‖f c‖
  have hm : 0 < M := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hw.center)
  have hb : ‖f z‖ ≤ M := inside hf hw (by linarith)
  by_contra! h
  have h₁ : ‖z-α‖ < 1/16 := by
    by_contra! hu
    have hs := mul_le_mul_of_nonneg_right hu (norm_nonneg (dslope f α z))
    rw [remove_norm hzero] at hs
    change 16*M < _ at h
    linarith
  have h₂ : Set.MapsTo f (ball α (1/16)) (closedBall (f α) M) := by
    intro w hwa
    rw [mem_closedBall,hzero,dist_zero_right]
    apply inside hf hw
    have h₃ := mem_ball_iff_norm.mp hwa
    have hs := dist_triangle w α c
    have ht := dist_triangle α z c
    simp only [dist_eq_norm] at hs ht
    rw [norm_sub_rev α z] at ht
    linarith
  have hu := norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn h₂
    (mem_ball_iff_norm.mpr h₁)
  change 16*M < _ at h
  linarith

theorem slower (hzero : f α=0)
    (hr : ∀ z : ℂ, 1<z.re → f z ≠ 0) : ∀ z : ℂ, 1<z.re → dslope f α z ≠ 0 := by
  intro z hz h
  exact hr z hz ((remove_eq hzero z).symm.trans (by rw [h,mul_zero]))

theorem deflated (hf : Differentiable ℂ f) (hw : Controlled f c (1/8) B)
    (hzero : f α=0) : Controlled (dslope f α) c (3/32) (B+6) := by
  have hc : dslope f α c ≠ 0 := by
    intro h
    exact hw.center ((remove_eq hzero c).symm.trans (by rw [h,mul_zero]))
  refine ⟨by norm_num,by linarith [hw.positive],
    fun z _ => (hf.analyticAt z).dslope α,hc,?_,slower hzero hw.right⟩
  intro z hz
  have hzc := mem_sphere.mp hz
  rw [dist_eq_norm] at hzc
  have hv := uniform_deflation hf hw hzero (z:=z) (by linarith)
  have hb := inside hf hw (z:=z) (by linarith)
  have ha : 0<‖c-α‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact hw.center hzero))
  have ht := dist_triangle c z α
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev c z] at ht
  have hu := mul_le_mul_of_nonneg_right ht (norm_nonneg (dslope f α z))
  rw [add_mul,remove_norm hzero,hzc] at hu
  apply le_of_mul_le_mul_left _ ha
  rw [Real.exp_add, mul_left_comm ‖c-α‖,remove_norm hzero,mul_right_comm]
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 6) (show 0≤Real.exp B * ‖f c‖ by positivity)
  linarith


end DotsWindow
end

end

-- DotsWindowControl
section



noncomputable section
open Complex Metric Filter G5.AstraLogDisc
open scoped Classical Topology
namespace DotsWindow
variable {f : ℂ → ℂ} {c α z : ℂ} {B : ℝ}

variable {t a A y : ℝ}

theorem reduced (hf : Differentiable ℂ f) (hw : Controlled f c (1/8) B) :
    Controlled f c (3/32) (B+6) := by
  refine ⟨by norm_num,by linarith [hw.positive],fun z _ => hf.analyticAt z,
    hw.center,?_,hw.right⟩
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  exact (inside hf hw (z:=z) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))

def radius (y a : ℝ) := a/y
def height (y : ℝ) := Real.exp y

def band (y a : ℝ) := {z : ℂ | 1-4*radius y a ≤ z.re ∧ |z.im| ≤ height y + 1}
def Far (f : ℂ → ℂ) (y a : ℝ) := ∀ z ∈ band y a, f z≠0
def Windows (f : ℂ → ℂ) (y A : ℝ) :=
    ∀ t : ℝ, |t| ≤ height y → window f (A*y) t
def Narrow (f : ℂ → ℂ) (y A : ℝ) :=
    ∀ t : ℝ, |t| ≤ height y → Controlled f (line (1/16) t) (3/32) (A*y+6)

def price (A a : ℝ) := (A+6)*(1200+2/a)+1

theorem narrow (hf : Differentiable ℂ f) (hw : Windows f y A) : Narrow f y A :=
  fun t ht => reduced hf (hw t ht)

theorem removed (hf : Differentiable ℂ f) (hw : Windows f y A) (hz : f α=0) :
    Narrow (dslope f α) y A := fun t ht => deflated hf (hw t ht) hz

theorem center_dist (h₁ : 1-radius y a ≤ z.re) (h₂ : z.re ≤ 1+radius y a)
    (he : radius y a ≤ 1/128) :
    ‖z-line (1/16) z.im‖ ≤ 3*(3/32)/4 := by
  have hu : z-line (1/16) z.im = ((z.re-(1+1/16):ℝ):ℂ) := by
    apply Complex.ext <;> simp [line]
  rw [hu,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

theorem in_band (h₁ : 1-radius y a ≤ z.re) (h₂ : |z.im| ≤ height y)
    (he : radius y a ≤ 1/128) {w : ℂ} (h : ‖z-w‖ < radius y a) :
    w ∈ band y a := by
  have hr := (abs_re_le_norm (z-w)).trans_lt h
  have hi := (abs_im_le_norm (z-w)).trans_lt h
  rw [sub_re] at hr
  rw [sub_im] at hi
  have hb := abs_add_le (w.im-z.im) z.im
  rw [sub_add_cancel,abs_sub_comm] at hb
  exact ⟨by linarith [(abs_lt.mp hr).2,norm_nonneg (z-w)],by linarith⟩

theorem budget (hy : 1≤y) (ha : 0<a) (hA : 0<A) :
    112*(A*y+6)/(3/32) + ((A*y+6)/Real.log 2)/radius y a ≤ price A a*y^2 := by
  have hy' : 0<y := by linarith
  have hL : 0<Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB : A*y+6 ≤ (A+6)*y := by linarith
  have hg : (A*y+6)/Real.log 2 ≤ 2*((A+6)*y) := by
    rw [div_le_iff₀ hL]
    nlinarith only [hB,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (show 0≤(A+6)*y by positivity)]
  have ht := div_le_div_of_nonneg_right hg (by unfold radius; positivity : 0≤radius y a)
  rw [show 2*((A+6)*y)/radius y a=(A+6)*(2/a)*y^2 by unfold radius; field_simp] at ht
  have hu : 112*(A*y+6)/(3/32) ≤ (A+6)*1200*y^2 := by
    have hv : (A+6)*y ≤ (A+6)*y^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith only [hB,hv,show 0≤(A+6)*y^2 by positivity]
  unfold price
  linarith only [hu,ht,sq_nonneg y]

theorem bounded (hy : 1≤y) (ha : 0<a) (hA : 0<A)
    (he : radius y a ≤ 1/128) (hw : Narrow f y A) (hz : Far f y a)
    (h₁ : 1-radius y a ≤ z.re) (h₂ : z.re ≤ 1+radius y a) (ht : |z.im| ≤ height y) :
    ‖logDeriv f z‖ ≤ price A a*y^2 := by
  have hy' : 0<y := by linarith
  apply le_trans _ (budget hy ha hA)
  apply (hw _ ht).upper (center_dist h₁ h₂ he) (by unfold radius; positivity)
  intro w _ h
  exact le_of_not_gt fun hd => hz w (in_band h₁ ht he hd) h


end DotsWindow
end

end

-- DotsKernelRectangle
section



/-! # Rectangular contour shifts for ordinary Perron integrals -/

/- Adapted in the user’s local checkout from AnalyticNumberTheory-Lean
   DirichletSeries/PerronRectangle.lean, Apache-2.0, bundled in LICENSE.
   Change: make the final rectangle lemma apply to a regularized analytic
   integrand F, without presupposing F is a Dirichlet series on the right. -/
noncomputable section

open MeasureTheory Set Complex

namespace DotsContour

def line (F : ℂ → ℂ) (x c T : ℝ) :=
    (1/(2*Real.pi:ℂ)) * ∫ t in (-T)..T,
      F ((c:ℂ)+(t:ℂ)*I) * (x:ℂ)^((c:ℂ)+(t:ℂ)*I)/((c:ℂ)+(t:ℂ)*I)

private lemma integral_inv_sqrt_sq_add_sq_le {σ₀ T : ℝ} (hσ : 0 < σ₀) (hT : 0 < T) :
    ∫ t in (-T)..T, (Real.sqrt (σ₀ ^ 2 + t ^ 2))⁻¹ ≤
      2 * Real.sqrt 2 * Real.log (1 + T / σ₀) := by
  have hc_sqrt : Continuous fun t : ℝ => (Real.sqrt (σ₀ ^ 2 + t ^ 2))⁻¹ := by
    refine Continuous.inv₀ (Continuous.sqrt (continuous_const.add (continuous_pow 2))) fun t => ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc_abs : Continuous fun t : ℝ => Real.sqrt 2 / (σ₀ + |t|) :=
    continuous_const.div (continuous_const.add continuous_abs) fun t =>
      (add_pos_of_pos_of_nonneg hσ (abs_nonneg t)).ne'
  have hmono : ∫ t in (-T)..T, (Real.sqrt (σ₀ ^ 2 + t ^ 2))⁻¹ ≤
      ∫ t in (-T)..T, Real.sqrt 2 / (σ₀ + |t|) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc_sqrt.intervalIntegrable _ _)
      (hc_abs.intervalIntegrable _ _) fun t _ => ?_
    have hsq_le : (σ₀ + |t|) ^ 2 ≤ 2 * (σ₀ ^ 2 + t ^ 2) := by
      have h1 : 2 * σ₀ * |t| ≤ σ₀ ^ 2 + |t| ^ 2 := by nlinarith [sq_nonneg (σ₀ - |t|)]
      rw [sq_abs] at h1
      nlinarith [sq_abs t]
    have hle : σ₀ + |t| ≤ Real.sqrt 2 * Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
      calc σ₀ + |t| = Real.sqrt ((σ₀ + |t|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (2 * (σ₀ ^ 2 + t ^ 2)) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt 2 * Real.sqrt (σ₀ ^ 2 + t ^ 2) := Real.sqrt_mul zero_le_two _
    have hden_pos : 0 < Real.sqrt (σ₀ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden2_pos : 0 < σ₀ + |t| := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hden_pos hden2_pos]
    linarith
  have heven : ∫ t in (-T)..T, Real.sqrt 2 / (σ₀ + |t|) =
      2 * ∫ t in (0 : ℝ)..T, Real.sqrt 2 / (σ₀ + t) := by
    have hi_left : IntervalIntegrable (fun t : ℝ => Real.sqrt 2 / (σ₀ + |t|)) volume (-T) 0 :=
      hc_abs.intervalIntegrable _ _
    have hi_right : IntervalIntegrable (fun t : ℝ => Real.sqrt 2 / (σ₀ + |t|)) volume 0 T :=
      hc_abs.intervalIntegrable _ _
    have hadd := (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
    have hleft : ∫ t in (-T)..0, Real.sqrt 2 / (σ₀ + |t|) =
        ∫ t in (0 : ℝ)..T, Real.sqrt 2 / (σ₀ + t) := by
      have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ => Real.sqrt 2 / (σ₀ + |t|))
        (a := 0) (b := T)
      simp only [neg_zero, abs_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [abs_of_nonneg ht.1]
    have hright : ∫ t in (0 : ℝ)..T, Real.sqrt 2 / (σ₀ + |t|) =
        ∫ t in (0 : ℝ)..T, Real.sqrt 2 / (σ₀ + t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [abs_of_nonneg ht.1]
    rw [hadd, hleft, hright]
    ring
  have heval : ∫ t in (0 : ℝ)..T, Real.sqrt 2 / (σ₀ + t) = Real.sqrt 2 * Real.log (1 + T / σ₀) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun u : ℝ => Real.sqrt 2 * Real.log (σ₀ + u)) (Real.sqrt 2 / (σ₀ + t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      have hpos : σ₀ + t ≠ 0 := (add_pos_of_pos_of_nonneg hσ ht.1).ne'
      have hsub : HasDerivAt (fun u : ℝ => σ₀ + u) 1 t := (hasDerivAt_id' t).const_add σ₀
      refine (((Real.hasDerivAt_log hpos).comp t hsub).const_mul (Real.sqrt 2)).congr_deriv ?_
      ring
    have hc_pos : ContinuousOn (fun t : ℝ => Real.sqrt 2 / (σ₀ + t)) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht =>
        (add_pos_of_pos_of_nonneg hσ ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_pos.intervalIntegrable]
    rw [add_zero, ← mul_sub, ← Real.log_div (by linarith) hσ.ne']
    congr 2
    field_simp [hσ.ne']
  exact hmono.trans_eq (by rw [heven, heval]; ring)

/-- Bound the three oriented sides of a shifted Perron rectangle by their boundary majorants. -/
theorem norm_shifted_perron_sides_le {G : ℂ → ℂ} {x σ₀ c T B_vert B_horiz : ℝ}
    (hx : 0 < x) (hσ : 0 < σ₀) (hσc : σ₀ ≤ c) (hT : 0 < T)
    (hB_vert : 0 ≤ B_vert) (_hB_horiz : 0 ≤ B_horiz)
    (hcont_vert : ContinuousOn (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T))
    (hcont_top : ContinuousOn (fun u : ℝ => G ((u : ℂ) + (T : ℂ) * I)) (Set.Icc σ₀ c))
    (hcont_bot : ContinuousOn (fun u : ℝ => G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) (Set.Icc σ₀ c))
    (hbound_vert : ∀ t ∈ Set.Icc (-T) T,
      ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert * x ^ σ₀ / Real.sqrt (σ₀ ^ 2 + t ^ 2))
    (hbound_top : ∀ u ∈ Set.Icc σ₀ c,
      ‖G ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz * x ^ c / T)
    (hbound_bot : ∀ u ∈ Set.Icc σ₀ c,
      ‖G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz * x ^ c / T) :
    ‖(1 / (2 * Real.pi * I)) *
        (I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) +
          (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) -
          (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)))‖ ≤
      (Real.sqrt 2 / Real.pi) * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c - σ₀) / (Real.pi * T)) * B_horiz * x ^ c := by
  have hint_vert : IntervalIntegrable (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by linarith)]
  have hint_top : IntervalIntegrable (fun u : ℝ => G ((u : ℂ) + (T : ℂ) * I)) volume σ₀ c := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hσc]
  have hint_bot : IntervalIntegrable (fun u : ℝ => G ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
      volume σ₀ c := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hσc]
  have hnorm_vert : ‖∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      2 * Real.sqrt 2 * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)) (by linarith : -T ≤ T)
    have hsqrt_cont : Continuous fun t : ℝ => B_vert * x ^ σ₀ * (Real.sqrt (σ₀ ^ 2 + t ^ 2))⁻¹ :=
      continuous_const.mul ((Continuous.sqrt (continuous_const.add (continuous_pow 2))).inv₀
        fun t => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg t))).ne')
    have h2 : ∫ t in (-T)..T, ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
        ∫ t in (-T)..T, B_vert * x ^ σ₀ * (Real.sqrt (σ₀ ^ 2 + t ^ 2))⁻¹ := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_vert.norm
        (hsqrt_cont.intervalIntegrable _ _) fun t ht => ?_
      simpa [div_eq_mul_inv] using hbound_vert t ht
    rw [intervalIntegral.integral_const_mul (μ := volume) (B_vert * x ^ σ₀) (fun t : ℝ => (Real.sqrt (σ₀ ^ 2 + t ^ 2))⁻¹)] at h2
    calc ‖∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)‖
        ≤ B_vert * x ^ σ₀ * ∫ t in (-T)..T, (Real.sqrt (σ₀ ^ 2 + t ^ 2))⁻¹ := h1.trans h2
      _ ≤ B_vert * x ^ σ₀ * (2 * Real.sqrt 2 * Real.log (1 + T / σ₀)) := by
          gcongr
          exact integral_inv_sqrt_sq_add_sq_le hσ hT
      _ = 2 * Real.sqrt 2 * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) := by ring
  have hnorm_top : ‖∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)‖ ≤ (c - σ₀) * (B_horiz * x ^ c / T) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hσc).trans ?_
    refine (intervalIntegral.integral_mono_on hσc hint_top.norm (by simp) hbound_top).trans_eq ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hnorm_bot : ‖∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      (c - σ₀) * (B_horiz * x ^ c / T) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hσc).trans ?_
    refine (intervalIntegral.integral_mono_on hσc hint_bot.norm (by simp) hbound_bot).trans_eq ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hnorm_coeff : ‖(1 / (2 * Real.pi * I) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    simp only [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    norm_num
  have htri : ‖I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) +
        (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) -
        (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤
      ‖∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)‖ +
        ‖∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)‖ +
        ‖∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
    have hI : ‖I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I))‖ =
        ‖∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have h1 := norm_sub_le
      (I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) + ∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I))
      (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
    have h2 := norm_add_le
      (I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)))
      (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I))
    linarith
  rw [norm_mul, hnorm_coeff]
  calc (2 * Real.pi)⁻¹ *
        ‖I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) +
          (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) -
          (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖
      ≤ (2 * Real.pi)⁻¹ *
          (2 * Real.sqrt 2 * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
            (c - σ₀) * (B_horiz * x ^ c / T) +
            (c - σ₀) * (B_horiz * x ^ c / T)) := by
        gcongr
        linarith
    _ = (Real.sqrt 2 / Real.pi) * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
          ((c - σ₀) / (Real.pi * T)) * B_horiz * x ^ c := by
        field_simp [Real.pi_pos.ne', hT.ne']
        ring

/-- Rectangular upper bound valid in particular for pole-completed F. -/
theorem line_bound {F : ℂ → ℂ}
    {x σ₀ c T B_vert B_horiz : ℝ} (hx : 1 ≤ x) (hσ : 0 < σ₀) (hσc : σ₀ ≤ c)
    (hT : 0 < T) (hB_vert : 0 ≤ B_vert) (hB_horiz : 0 ≤ B_horiz)
    (hF : DifferentiableOn ℂ F (Set.Icc σ₀ c ×ℂ Set.Icc (-T) T))
    (hvert : ∀ t ∈ Set.Icc (-T) T, ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert)
    (htop : ∀ u ∈ Set.Icc σ₀ c, ‖F ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz)
    (hbot : ∀ u ∈ Set.Icc σ₀ c, ‖F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz) :
    ‖line F x c T‖ ≤
      (Real.sqrt 2 / Real.pi) * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c - σ₀) / (Real.pi * T)) * B_horiz * x ^ c := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  let G : ℂ → ℂ := fun s => F s * (x : ℂ) ^ s / s
  have hdiff_G : DifferentiableOn ℂ G (Set.Icc σ₀ c ×ℂ Set.Icc (-T) T) := by
    refine (hF.mul (differentiableOn_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne')))).div
      differentiableOn_id ?_
    intro s hs hzero
    have hre := hs.1.1
    simp [hzero] at hre
    linarith
  let z : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * I
  let w : ℂ := (c : ℂ) + (T : ℂ) * I
  have hrect_eq : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) =
      Set.Icc σ₀ c ×ℂ Set.Icc (-T) T := by
    have hzre : z.re = σ₀ := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = c := by simp [w]
    have hwim : w.im = T := by simp [w]
    rw [hzre, hzim, hwre, hwim, Set.uIcc_of_le hσc, Set.uIcc_of_le (by linarith)]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w
    (by rwa [hrect_eq])
  simp only [show z.re = σ₀ by simp [z], show z.im = -T by simp [z],
    show w.re = c by simp [w], show w.im = T by simp [w], smul_eq_mul] at hcauchy
  have hright_eq :
      (1 / (2 * Real.pi * I)) * (I * ∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) =
        line F x c T := by
    dsimp only [G,line]
    field_simp [Complex.I_ne_zero]
  have hshifted_eq :
      line F x c T =
        (1 / (2 * Real.pi * I)) *
          (I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) +
            (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) -
            (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) := by
    have halg : I * (∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) =
        I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) +
          (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) -
          (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
      linear_combination hcauchy
    rw [← hright_eq, halg]
  have hcont_G : ContinuousOn G (Set.Icc σ₀ c ×ℂ Set.Icc (-T) T) := hdiff_G.continuousOn
  have hcont_vert : ContinuousOn (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
    refine hcont_G.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun t ht => ?_
    refine ⟨?_, ?_⟩
    · simp [hσc]
    · simpa using ht
  have hcont_top : ContinuousOn (fun u : ℝ => G ((u : ℂ) + (T : ℂ) * I)) (Set.Icc σ₀ c) := by
    refine hcont_G.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun u hu => ?_
    refine ⟨?_, ?_⟩
    · simpa using hu
    · simp [hT.le]
  have hcont_bot : ContinuousOn (fun u : ℝ => G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) (Set.Icc σ₀ c) := by
    refine hcont_G.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun u hu => ?_
    refine ⟨?_, ?_⟩
    · simpa using hu
    · simp [hT.le]
  have hbound_vert : ∀ t ∈ Set.Icc (-T) T,
      ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert * x ^ σ₀ / Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
    intro t ht
    have hnorm_s : ‖(σ₀ : ℂ) + (t : ℂ) * I‖ = Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [pow_two]
    have hnorm_x : ‖(x : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)‖ = x ^ σ₀ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp
    dsimp [G]
    rw [norm_div, norm_mul, hnorm_s, hnorm_x]
    gcongr
    exact hvert t ht
  have hbound_top : ∀ u ∈ Set.Icc σ₀ c,
      ‖G ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz * x ^ c / T := by
    intro u hu
    have hnorm_s : T ≤ ‖(u : ℂ) + (T : ℂ) * I‖ := by
      have him : ((u : ℂ) + (T : ℂ) * I).im = T := by simp
      calc T = |((u : ℂ) + (T : ℂ) * I).im| := by rw [him, abs_of_pos hT]
        _ ≤ ‖(u : ℂ) + (T : ℂ) * I‖ := Complex.abs_im_le_norm _
    have hnorm_x : ‖(x : ℂ) ^ ((u : ℂ) + (T : ℂ) * I)‖ ≤ x ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.rpow_le_rpow_of_exponent_le hx hu.2
    dsimp [G]
    rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul (htop u hu) hnorm_x (norm_nonneg _) hB_horiz) hT hnorm_s
  have hbound_bot : ∀ u ∈ Set.Icc σ₀ c,
      ‖G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz * x ^ c / T := by
    intro u hu
    have hnorm_s : T ≤ ‖(u : ℂ) + ((-T : ℝ) : ℂ) * I‖ := by
      have him : ((u : ℂ) + ((-T : ℝ) : ℂ) * I).im = -T := by simp
      calc T = |((u : ℂ) + ((-T : ℝ) : ℂ) * I).im| := by rw [him, abs_neg, abs_of_pos hT]
        _ ≤ ‖(u : ℂ) + ((-T : ℝ) : ℂ) * I‖ := Complex.abs_im_le_norm _
    have hnorm_x : ‖(x : ℂ) ^ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ x ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.rpow_le_rpow_of_exponent_le hx hu.2
    dsimp [G]
    rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul (hbot u hu) hnorm_x (norm_nonneg _) hB_horiz) hT hnorm_s
  rw [hshifted_eq]
  exact norm_shifted_perron_sides_le hx_pos hσ hσc hT hB_vert hB_horiz
    hcont_vert hcont_top hcont_bot hbound_vert hbound_top hbound_bot

end DotsContour

end

end

-- DotsKernelPole
section


noncomputable section
open Complex MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Classical
namespace DotsContour
variable {x c b T : ℝ}

def point (c t : ℝ) : ℂ := (c:ℂ)+(t:ℂ)*I
def atom (x c t : ℝ) : ℂ := (x:ℂ)^(point c t)/(point c t)
def pole (b : ℝ) (s : ℂ) : ℂ := 1/(s-(b:ℂ))

theorem point_ne (hc : 0<c) (t : ℝ) : point c t ≠ 0 := by
  intro h
  have hm := congrArg Complex.re h
  simp [point] at hm
  exact hc.ne' hm

theorem point_cont (c : ℝ) : Continuous (point c) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem atom_cont (hx : 0<x) (hc : 0<c) : Continuous (atom x c) := by
  have he : (fun t => (x:ℂ)^point c t) =
      fun t => Complex.exp (Complex.log (x:ℂ) * point c t) := by
    funext t
    exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') _
  unfold atom
  conv => arg 1; change (fun t => (fun u => (x:ℂ)^point c u) t / point c t); rw [he]
  exact (Complex.continuous_exp.comp (continuous_const.mul (point_cont c))).div
    (point_cont c) (point_ne hc)

theorem pole_split (hx : 0<x) (hc : 0<c) (hb : b<c) (t : ℝ) :
    (b:ℂ) * (pole b (point c t) * (x:ℂ)^(point c t) / point c t) =
    ((x^b:ℝ):ℂ) * atom x (c-b) t - atom x c t := by
  have he : point (c-b) t = point c t - b := by
    unfold point; rw [Complex.ofReal_sub]; ring
  have hm : point c t - b ≠ 0 := he ▸ point_ne (sub_pos.mpr hb) t
  have h₁ := point_ne hc t
  have hp : ((x^b:ℝ):ℂ) * ((x:ℂ)^point (c-b) t) = (x:ℂ)^(point c t) := by
    rw [Complex.ofReal_cpow hx.le,←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
      he,add_sub_cancel]
  rw [atom,atom,←mul_div_assoc ((x^b:ℝ):ℂ),hp,he,pole]
  field_simp
  ring

theorem pole_identity (hx : 0<x) (hc : 0<c) (hb : b<c) (T : ℝ) :
    (b:ℂ) * line (pole b) x c T =
      ((x^b:ℝ):ℂ) * perronKernel x (c-b) T - perronKernel x c T := by
  let A : ℂ := 1/(2*Real.pi : ℂ)
  have he : ∀ f : ℝ → ℂ, ∀ z : ℂ,
      z * (A * ∫ t in (-T)..T, f t) = A * ∫ t in (-T)..T, z * f t := by
    intro f z
    rw [intervalIntegral.integral_const_mul,mul_left_comm]
  change (b:ℂ) * (A * ∫ t in (-T)..T, pole b (point c t)*(x:ℂ)^(point c t)/point c t) =
      ((x^b:ℝ):ℂ) * (A * ∫ t in (-T)..T, atom x (c-b) t) - A * ∫ t in (-T)..T, atom x c t
  have hcont : Continuous (fun t => ((x^b:ℝ):ℂ) * atom x (c-b) t) :=
    continuous_const.mul (atom_cont hx (sub_pos.mpr hb))
  rw [he,he,←mul_sub,←intervalIntegral.integral_sub (μ:=volume)
    (hcont.intervalIntegrable (-T) T) ((atom_cont hx hc).intervalIntegrable (-T) T)]
  exact congrArg (A * ·) (intervalIntegral.integral_congr fun t _ => pole_split hx hc hb t)


end DotsContour
end

end

-- DotsKernelCorrection
section


noncomputable section
open Complex MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Classical
namespace DotsContour
variable {x c b T : ℝ}


def core (x b : ℝ) : ℂ := (((x^b-1)/b:ℝ):ℂ)

theorem correction (hx : 1<x) (hb : 1/2≤b) (hbc : b<c) (hT : 0<T) :
    ‖line (pole b) x c T - core x b‖ ≤ 4 * (x^c/(Real.pi*T*Real.log x)) := by
  have hx0 : 0<x := by linarith
  have hc : 0<c := by linarith
  have hb0 : 0<b := by linarith
  have h1 := norm_perronKernel_gt_one_sub_one_le hx (sub_pos.mpr hbc) hT
  have h2 := norm_perronKernel_gt_one_sub_one_le hx hc hT
  have hd := Real.log_pos hx
  have hs : (b:ℂ) * (line (pole b) x c T - core x b) =
      ((x^b:ℝ):ℂ)*(perronKernel x (c-b) T-1) - (perronKernel x c T-1) := by
    rw [mul_sub,pole_identity hx0 hc hbc,core,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_one,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb0.ne')]
    ring
  let A := x^c/(Real.pi*T*Real.log x)
  have ha : 0 ≤ A := by unfold A; positivity
  have hp : ‖((x^b:ℝ):ℂ)*(perronKernel x (c-b) T-1)‖ ≤ A := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx0.le b)]
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le b)).trans_eq ?_
    rw [←mul_div_assoc,←Real.rpow_add hx0,add_sub_cancel]
  have h3 := (norm_sub_le _ _).trans (add_le_add hp h2)
  rw [←hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0] at h3
  change b * _ ≤ A + A at h3
  apply le_of_mul_le_mul_left _ hb0
  change b * _ ≤ b * (4*A)
  nlinarith only [h3,mul_le_mul_of_nonneg_right hb ha]


end DotsContour
end

end

-- DotsAPPower
section




noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow

theorem finite_drift_step {b x : ℝ} (hx : 0 < x) (hb : 0 < b) (hm : b ≤ 1) :
    (x+1)^(b-1) ≤ ((x+1)^b-x^b)/b ∧ ((x+1)^b-x^b)/b ≤ x^(b-1) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y^b)
    (fun y => b*y^(b-1)) (show x < x+1 by linarith)
    (fun y hy => (Real.continuousAt_rpow_const y b (Or.inr hb.le)).continuousWithinAt)
    (fun y hy => Real.hasDerivAt_rpow_const (Or.inl (hx.trans hy.1).ne'))
  rw [show x+1-x = (1:ℝ) by ring,div_one] at he
  rw [←he,mul_div_cancel_left₀ _ hb.ne']
  exact ⟨Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le (sub_nonpos.mpr hm),
     Real.rpow_le_rpow_of_nonpos hx ht.1.le (sub_nonpos.mpr hm)⟩

def powerMain (b : ℝ) (N : ℕ) := (((N:ℝ)^b)-1)/b
def powerSum (b : ℝ) (N : ℕ) := ∑ i ∈ range N, (1+(i:ℝ))^(b-1)

theorem finite_drift {b : ℝ} (hb : 0 < b) (hm : b ≤ 1) {N : ℕ} (hn : 1 ≤ N) :
    (N:ℝ)^(b-1) ≤ powerSum b N - powerMain b N ∧ powerSum b N - powerMain b N ≤ 1 := by
  induction N,hn using Nat.le_induction with
  | base => simp [powerSum,powerMain]
  | @succ n hn ih =>
    have hs := finite_drift_step (by exact_mod_cast (show 0<n from hn) : (0:ℝ) < n) hb hm
    have he : powerSum b (n+1) - powerMain b (n+1) =
        (powerSum b n - powerMain b n) + ((n:ℝ)+1)^(b-1) -
           (((n:ℝ)+1)^b - (n:ℝ)^b)/b := by
      unfold powerSum powerMain
      rw [sum_range_succ,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]
      ring
    rw [he,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [ih.1,hs.2,hs.1],by linarith only [ih.2,hs.2,hs.1]⟩


end DotsRow
end

end

-- DotsKernelBoundary
section



noncomputable section
open Complex MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Classical
namespace DotsContour
variable {x c b T : ℝ}


theorem core_half {N : ℕ} (hn : 1 ≤ N) (hb : 1/2 ≤ b) (hm : b ≤ 1) :
    ‖core ((N:ℝ)+1/2) b - core N b‖ ≤ 1 := by
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hb' : 0<b := by linarith
  have hz : (N:ℝ)^b ≤ ((N:ℝ)+1/2)^b := Real.rpow_le_rpow hn'.le (by linarith) hb'.le
  have hh := (DotsRow.finite_drift_step hn' hb' hm).2
  have hh' := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn : (1:ℝ) ≤ N)
    (sub_nonpos.mpr hm)
  rw [core,core,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←sub_div,sub_sub_sub_cancel_right,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hz) hb'.le)]
  refine le_trans ?_ (hh.trans hh')
  gcongr
  all_goals linarith

theorem charge_half {N : ℕ} (hn : 1 ≤ N) (hb : 1/2 ≤ b) (hm : b ≤ 1)
    (hc : 1<c) (hT : 0<T) :
    let x := (N:ℝ)+1/2
    ‖line (pole b) x c T - core N b‖ ≤
      4*(x^c/(Real.pi*T*Real.log x))+1 := by
  intro x
  have hx : 1 < x := by
    have : (1:ℝ) ≤ N := by exact_mod_cast hn
    unfold x;linarith
  rw [←sub_add_sub_cancel _ (core x b) _]
  exact (norm_add_le _ _).trans (add_le_add (correction hx hb (hm.trans_lt hc) hT)
    (core_half hn hb hm))


end DotsContour
end

end

-- DotsKernelLine
section


noncomputable section
open Complex MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Classical
namespace DotsContour
variable {x c b T : ℝ}

open Set
variable {F : ℂ → ℂ} {σ : ℝ}

theorem line_atom (F : ℂ → ℂ) (x c T : ℝ) :
    line F x c T = (1/(2*Real.pi:ℂ)) * ∫ t in (-T)..T, F (point c t) * atom x c t := by
  rw [line]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => mul_div_assoc _ _ _

theorem line_integrable (hx : 0 < x) (hc : 0 < c) (hσ : σ ≤ c) (hT : 0 < T)
    (hF : ContinuousOn F (Icc σ c ×ℂ Icc (-T) T)) :
    IntervalIntegrable (fun t => F (point c t) * atom x c t) volume (-T) T := by
  have h : ContinuousOn (fun t => F (point c t)) (Icc (-T) T) := by
    refine hF.comp (point_cont c).continuousOn fun t ht => ?_
    refine ⟨?_,?_⟩
    · simp [point,hσ]
    · simpa [point] using ht
  exact (h.mul (atom_cont hx hc).continuousOn).intervalIntegrable_of_Icc (by linarith)

theorem pole_cont (hb : b<c) :
    Continuous (fun t => pole b (point c t)) := by
  have he : (fun t => pole b (point c t)) = fun t => (point (c-b) t)⁻¹ := by
    funext t
    rw [pole,one_div,←show point (c-b) t = point c t - b by unfold point; rw [ofReal_sub]; ring]
  rw [he]
  exact (point_cont _).inv₀ (point_ne (sub_pos.mpr hb))

theorem line_recover {a : ℕ → ℂ} {w : ℂ}
    (hx : 0 < x) (hc : 0 < c) (hb : b<c) (hσ : σ ≤ c) (hT : 0 < T)
    (hF : ContinuousOn F (Icc σ c ×ℂ Icc (-T) T))
    (hr : ∀ t : ℝ, F (point c t) = LSeries a (point c t) + w * pole b (point c t)) :
    dirichletContourIntegral a x c T = line F x c T - w * line (pole b) x c T := by
  have hf := line_integrable hx hc hσ hT hF
  have hp : Continuous fun t => w * (pole b (point c t) * atom x c t) :=
      continuous_const.mul ((pole_cont hb).mul (atom_cont hx hc))
  rw [line_atom,line_atom,mul_left_comm w,←mul_sub,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub hf (hp.intervalIntegrable (-T) T)]
  rw [←show line (LSeries a) x c T = dirichletContourIntegral a x c T by rfl,line_atom]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [hr]; ring


end DotsContour
end

end

-- DotsKernelCutoff
section


/- Adapted from AnalyticNumberTheory-Lean DirichletSeries/HalfIntegerPerron.lean
   and AnalyticTools/Summation/Abel.lean (Apache-2.0). Use the harmonic bound
   from Mathlib directly, without importing the full Abel source. -/


/-! # Sharp truncation of Perron's formula at half-integers -/

noncomputable section

open Finset Complex
open AnalyticNumberTheory.DirichletSeries

namespace DotsContour

private theorem sum_inv_le_one_add_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ ≤ 1 + Real.log x := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_floor_le_one_add_log x hx

private lemma sum_inv_abs_halfInteger_le (N : ℕ) (hN : 2 ≤ N) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ∑ n ∈ Finset.Icc 1 (2 * N + 1), |x - (n : ℝ)|⁻¹ ≤ 4 * (1 + Real.log ((N : ℝ) + 1)) := by
  intro x
  have hsplit : Finset.Icc 1 (2 * N + 1) =
      Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Finset.Icc 1 N, |x - (n : ℝ)|⁻¹ ≤ 2 * (1 + Real.log N) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, |x - (n : ℝ)|⁻¹ ≤
        ∑ n ∈ Finset.Icc 1 N, 2 * ((N + 1 - n : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have hpos : (0 : ℝ) < ((N + 1 - n : ℕ) : ℝ) / 2 := by
        have : 1 ≤ N + 1 - n := by omega
        positivity
      have hge : ((N + 1 - n : ℕ) : ℝ) / 2 ≤ |x - (n : ℝ)| := by
        have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn'.2
        have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
          have : n ≤ N + 1 := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [abs_of_pos (by dsimp [x]; linarith), hcast]
        dsimp [x]; linarith
      calc |x - (n : ℝ)|⁻¹ ≤ (((N + 1 - n : ℕ) : ℝ) / 2)⁻¹ :=
            inv_anti₀ hpos hge
        _ = 2 * ((N + 1 - n : ℕ) : ℝ)⁻¹ := by ring
    have hbij : ∑ n ∈ Finset.Icc 1 N, ((N + 1 - n : ℕ) : ℝ)⁻¹ =
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun n _ => N + 1 - n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨N + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rfl
    have hharm : ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log N := by
      simpa [Nat.floor_natCast] using sum_inv_le_one_add_log (x := (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N))
    rw [← Finset.mul_sum, hbij] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hharm zero_le_two)
  have hright : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), |x - (n : ℝ)|⁻¹ ≤
      2 * (1 + Real.log ((N : ℝ) + 1)) := by
    have h1 : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), |x - (n : ℝ)|⁻¹ ≤
        ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), 2 * ((n - N : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have hpos : (0 : ℝ) < ((n - N : ℕ) : ℝ) / 2 := by
        have : 1 ≤ n - N := by omega
        positivity
      have hge : ((n - N : ℕ) : ℝ) / 2 ≤ |x - (n : ℝ)| := by
        have hnR : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn'.1
        have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [abs_of_neg (by dsimp [x]; linarith), hcast]
        dsimp [x]; linarith
      calc |x - (n : ℝ)|⁻¹ ≤ (((n - N : ℕ) : ℝ) / 2)⁻¹ :=
            inv_anti₀ hpos hge
        _ = 2 * ((n - N : ℕ) : ℝ)⁻¹ := by ring
    have hbij : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), ((n - N : ℕ) : ℝ)⁻¹ =
        ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun n _ => n - N) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨N + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rfl
    have hharm : ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ)⁻¹ ≤ 1 + Real.log ((N : ℝ) + 1) := by
      have h1 := sum_inv_le_one_add_log (x := ((N + 1 : ℕ) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N + 1))
      rw [Nat.floor_natCast, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    rw [← Finset.mul_sum, hbij] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hharm zero_le_two)
  have hlog_le : Real.log N ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by linarith)
  linarith

/-- At a half-integer cutoff the near terms in Perron's truncation error cost
only one logarithm times the largest coefficient up to twice the cutoff. -/
theorem perron_halfInteger_error_le {a : ℕ → ℂ} {N : ℕ} (hN : 2 ≤ N)
    {c T A : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) (hT : 2 ≤ T)
    (ha : LSeriesSummable a (c : ℂ)) (hA : 0 ≤ A)
    (hcoeff : ∀ n ∈ Finset.Icc 1 (2 * N + 1), ‖a n‖ ≤ A) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖dirichletContourIntegral a x c T - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
      (x ^ c / (Real.pi * T * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ +
      (64 / Real.pi) * (x * A * Real.log (2 * x) / T) := by
  intro x
  have hx_pos : 0 < x := by positivity
  have hc_pos : 0 < c := by linarith
  have hT_pos : 0 < T := by linarith
  have hex := perron_truncated_explicit hx_pos hc_pos hT_pos ha
  have hfl2 : ⌊2 * x⌋₊ = 2 * N + 1 := by
    have h2x : 2 * x = ((2 * N + 1 : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
    rw [h2x, Nat.floor_natCast]
  have hx_nonint : ∀ n : ℕ, (n : ℝ) ≠ x := by
    intro n hn
    rcases le_or_gt n N with hle | hgt
    · have : (n : ℝ) ≤ N := by exact_mod_cast hle
      dsimp [x] at hn; linarith
    · have : (N + 1 : ℝ) ≤ n := by exact_mod_cast hgt
      dsimp [x] at hn; linarith
  have hhit0 : (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
      if (n : ℝ) = x then ‖a n‖ * (1 / 2 + c / (Real.pi * T)) else 0) = 0 :=
    Finset.sum_eq_zero fun n _ => ite_eq_right (hx_nonint n)
  have hnear_bd : (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
      if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
        ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|))
      else 0) ≤ (64 / Real.pi) * (x * A * Real.log (2 * x) / T) := by
    rw [hfl2]
    have hlog2x_ge1 : 1 ≤ Real.log (2 * x) := by
      have h5 : (5 : ℝ) ≤ 2 * x := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        dsimp [x]; linarith
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact Real.exp_one_lt_d9.le.trans (by linarith)
    have hterm_le : ∑ n ∈ Finset.Icc 1 (2 * N + 1),
        (if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
          ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|))
        else 0) ≤
        (A * (8 * x / (Real.pi * T))) *
          ∑ n ∈ Finset.Icc 1 (2 * N + 1), |x - (n : ℝ)|⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      split_ifs with hcond
      · have hnA := hcoeff n hn
        have h2c : (2 : ℝ) ^ c ≤ 4 := by
          calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc2
            _ = 4 := by norm_num
        have hmul_eq : 2 ^ c * (2 * x) / (Real.pi * T * |x - (n : ℝ)|) =
            (2 ^ c * (2 * x) / (Real.pi * T)) * |x - (n : ℝ)|⁻¹ := by ring
        rw [hmul_eq]
        have hpos_x : 0 ≤ 2 * x / (Real.pi * T) := by positivity
        have hpow_le : 2 ^ c * (2 * x) / (Real.pi * T) ≤ 8 * x / (Real.pi * T) := by
          calc 2 ^ c * (2 * x) / (Real.pi * T)
              ≤ 4 * (2 * x) / (Real.pi * T) := by gcongr
            _ = 8 * x / (Real.pi * T) := by ring
        calc ‖a n‖ * ((2 ^ c * (2 * x) / (Real.pi * T)) * |x - (n : ℝ)|⁻¹)
            ≤ A * ((8 * x / (Real.pi * T)) * |x - (n : ℝ)|⁻¹) := by gcongr
          _ = (A * (8 * x / (Real.pi * T))) * |x - (n : ℝ)|⁻¹ := by ring
      · positivity
    have hsum_inv := sum_inv_abs_halfInteger_le N hN
    have h_N1_le : (N : ℝ) + 1 ≤ 2 * x := by dsimp [x]; linarith
    have h4_le : 4 * (1 + Real.log ((N : ℝ) + 1)) ≤ 8 * Real.log (2 * x) := by
      have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * x) :=
        Real.log_le_log (by positivity) h_N1_le
      linarith [hlog2x_ge1]
    calc (∑ n ∈ Finset.Icc 1 (2 * N + 1),
          if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
            ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|))
          else 0)
        ≤ (A * (8 * x / (Real.pi * T))) *
            ∑ n ∈ Finset.Icc 1 (2 * N + 1), |x - (n : ℝ)|⁻¹ := hterm_le
      _ ≤ (A * (8 * x / (Real.pi * T))) * (8 * Real.log (2 * x)) := by
          dsimp only at hsum_inv
          exact mul_le_mul_of_nonneg_left (hsum_inv.trans h4_le) (by positivity)
      _ = (64 / Real.pi) * (x * A * Real.log (2 * x) / T) := by ring
  linarith [hex, hhit0, hnear_bd]

/-- The half-integer estimate for logarithmically bounded coefficients and a
quadratic bound on the absolute series near the line of convergence. -/
theorem perron_halfInteger_log_error_le {a : ℕ → ℂ} {N : ℕ} (hN : 2 ≤ N)
    {c T : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) (hT : 2 ≤ T)
    (ha : LSeriesSummable a (c : ℂ))
    (hseries : ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ 4 / (c - 1) ^ 2)
    (hcoeff : ∀ n ∈ Finset.Icc 1 (2 * N + 1), ‖a n‖ ≤ Real.log (2 * ((N : ℝ) + 1/2))) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖dirichletContourIntegral a x c T - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
      (4 / (Real.pi * Real.log 2)) * (x ^ c / (T * (c - 1) ^ 2)) +
      (64 / Real.pi) * (x * (Real.log (2*x)) ^ 2 / T) := by
  intro x
  have hx : 0 < x := by positivity
  have hlog : 0 ≤ Real.log (2*x) := Real.log_nonneg (by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have h := perron_halfInteger_error_le hN hc1 hc2 hT ha hlog hcoeff
  change ‖_ - _‖ ≤ (x ^ c / _) * _ + (64 / Real.pi) * (x * Real.log (2*x) * Real.log (2*x) / T) at h
  have hfar := mul_le_mul_of_nonneg_left hseries
    (show 0 ≤ x ^ c / (Real.pi * T * Real.log 2) by positivity)
  calc
    _ ≤ _ := h
    _ ≤ (x ^ c / (Real.pi * T * Real.log 2)) * (4 / (c - 1) ^ 2) +
        (64 / Real.pi) * (x * Real.log (2*x) * Real.log (2*x) / T) := add_le_add hfar le_rfl
    _ = _ := by
      field_simp [Real.pi_ne_zero, (Real.log_pos one_lt_two).ne', (by linarith : T ≠ 0),
        sub_ne_zero.mpr hc1.ne']

end DotsContour


end

end

-- DotsKernelTwist
section



/- Adapted and reduced from AnalyticNumberTheory-Lean (Apache-2.0)
   PrimeDistribution/ArithmeticProgressions.lean 1527 onward,
   PrimeDistribution/TwistedPerron.lean 21–42.
   Keep the two tail lemmas and prove the actual Mangoldt twist estimate
   with Mathlib's own summability theorem. -/

noncomputable section
open Complex MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Classical
namespace DotsContour
variable {x c b T : ℝ}

open Filter DirichletCharacter
open scoped Topology ArithmeticFunction.vonMangoldt

private lemma summable_rpow_tail_inv {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := by
  refine Summable.of_nonneg_of_le
    (fun n => by split_ifs <;> positivity) (fun n => ?_)
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + α))
  split_ifs with hn
  · positivity
  · rw [Real.rpow_neg (Nat.cast_nonneg n)]

private lemma tsum_rpow_tail_le {α : ℝ} (hα : 0 < α) :
    ∑' n : ℕ, (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) ≤ 1 / α := by
  let g : ℕ → ℝ := fun n => if n < 2 then 0 else (n : ℝ) ^ (-(1 + α))
  have hg_sum := summable_rpow_tail_inv hα
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), g n ≤ 1 / α := by
    intro N
    have hsum_shift : ∑ n ∈ Finset.range (N + 2), g n =
        ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-(1 + α)) := by
      induction N with
      | zero =>
          simp [g, Finset.sum_range_succ]
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hge : ¬(m + 2 < 2) := by omega
          simp [g]
    have hint_part : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ) ^ (-(1 + α)) ≤
          ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(1 + α)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          have h1m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          have hmm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m + 1 ≤ m + 2)
          have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 + α))) volume 1 (m + 1 : ℕ) :=
            intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 => by
              rw [Set.uIcc_of_le h1m] at h0; linarith [h0.1])
          have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 + α))) volume (m + 1 : ℕ) (m + 2 : ℕ) :=
            intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 => by
              rw [Set.uIcc_of_le hmm1] at h0
              have hm0 : (0 : ℝ) < m + 1 := by positivity
              linarith [h0.1])
          have hstep : ((m + 2 : ℕ) : ℝ) ^ (-(1 + α)) ≤
              ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), t ^ (-(1 + α)) := by
            have hmono : ∫ _t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ),
                  ((m + 2 : ℕ) : ℝ) ^ (-(1 + α)) ≤
                ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), t ^ (-(1 + α)) := by
              refine intervalIntegral.integral_mono_on hmm1 (by simp) hint2 fun t ht => ?_
              have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
              exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
            refine le_trans ?_ hmono
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul]
          rw [Finset.sum_range_succ]
          have hadj := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
          have h12 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
          rw [h12, hadj]
          linarith
    have hint_eval : ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), t ^ (-(1 + α)) ≤ 1 / α := by
      have h1N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
      have hr : -(1 + α) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hr, fun h0 => by rw [Set.uIcc_of_le h1N] at h0; linarith [h0.1]⟩)]
      have hexp : -(1 + α) + 1 = -α := by ring
      rw [hexp, Real.one_rpow]
      have hnn : 0 ≤ (((N + 1 : ℕ) : ℝ) ^ (-α)) := Real.rpow_nonneg (by positivity) _
      calc ((((N + 1 : ℕ) : ℝ) ^ (-α)) - 1) / (-α)
          = (1 - ((N + 1 : ℕ) : ℝ) ^ (-α)) / α := by field_simp [hα.ne']; ring
        _ ≤ 1 / α := by gcongr; linarith
    rw [hsum_shift]
    exact (hint_part N).trans hint_eval
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 2), g n) atTop (𝓝 (∑' n : ℕ, g n)) :=
    (hg_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
  exact le_of_tendsto htend (Eventually.of_forall hpart)

/-- Explicit bound `∑' n, ‖LSeries.term (χ * Λ) c n‖ ≤ 4 / (c - 1) ^ 2` for `1 < c`. -/
theorem tsum_norm_LSeries_term_twist_le {q : ℕ} (χ : DirichletCharacter ℂ q) {c : ℝ}
    (hc : 1 < c) :
    ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖ ≤ 4 / (c - 1) ^ 2 := by
  let α : ℝ := (c - 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hsum_norm : Summable fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖ :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hc).norm
  have hsum_dom : Summable fun n : ℕ =>
      (1 / α) * (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) :=
    (summable_rpow_tail_inv hα).mul_left (1 / α)
  calc ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖
      ≤ ∑' n : ℕ, (1 / α) * (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := by
        refine hsum_norm.tsum_le_tsum (fun n => ?_) hsum_dom
        by_cases hn2 : n < 2
        · have hΛ0 : Λ n = 0 := by
            rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
            · exact ArithmeticFunction.map_zero
            · exact ArithmeticFunction.vonMangoldt_apply_one
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [hn2]
          · rw [LSeries.term_of_ne_zero hn0, hΛ0]
            simp [hn2]
        · have hn_ge2 : 2 ≤ n := Nat.le_of_not_lt hn2
          have hn_pos : 0 < n := by omega
          have hnr_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
          rw [LSeries.term_of_ne_zero hn_pos.ne', norm_div, norm_mul, Complex.norm_real,
            Complex.norm_natCast_cpow_of_pos hn_pos]
          simp only [hn2, ↓reduceIte]
          simp only [Complex.ofReal_re]
          have hΛ_le : |Λ n| ≤ Real.log n := by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log
          have hlog_le : Real.log n ≤ (n : ℝ) ^ α / α := Real.log_le_rpow_div hnr_pos.le hα
          have h1 : ‖χ n‖ * |Λ n| ≤ (n : ℝ) ^ α / α := by
            calc ‖χ n‖ * |Λ n| ≤ 1 * ((n : ℝ) ^ α / α) :=
                  mul_le_mul (χ.norm_le_one (n : ZMod q)) (hΛ_le.trans hlog_le)
                    (abs_nonneg _) zero_le_one
              _ = (n : ℝ) ^ α / α := one_mul _
          calc ‖χ n‖ * |Λ n| / (n : ℝ) ^ c
              ≤ ((n : ℝ) ^ α / α) / (n : ℝ) ^ c := by gcongr
            _ = (1 / α) * ((n : ℝ) ^ α * (n : ℝ) ^ (-c)) := by
                rw [Real.rpow_neg hnr_pos.le]; ring
            _ = (1 / α) * (n : ℝ) ^ (-(1 + α)) := by
                rw [← Real.rpow_add hnr_pos]; congr 2; ring
    _ = (1 / α) * ∑' n : ℕ, (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := tsum_mul_left
    _ ≤ (1 / α) * (1 / α) := mul_le_mul_of_nonneg_left (tsum_rpow_tail_le hα) (by positivity)
    _ = 4 / (c - 1) ^ 2 := by
        dsimp [α]
        field_simp [(by linarith : c - 1 ≠ 0)]
        ring

/-- Analytic identification `LSeries (χ * Λ) s = -L'(s, χ) / L(s, χ)` for `1 < s.re`. -/
theorem LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ n * (Λ n : ℂ)) s = -deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s := by
  have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs] at h1
  exact h1


/-- At a half integer the truncated Perron integral for a character twist of the
von Mangoldt function has an error uniform in both the character and its modulus. -/
theorem perron_twist_halfInteger_error_le {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℕ} (hN : 2 ≤ N)
    {c T : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) (hT : 2 ≤ T) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖dirichletContourIntegral (fun n : ℕ => χ n * (Λ n : ℂ)) x c T - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (Λ n:ℂ))‖ ≤
      (4 / (Real.pi * Real.log 2)) * (x ^ c / (T * (c - 1) ^ 2)) +
        (64 / Real.pi) * (x * (Real.log (2 * x)) ^ 2 / T) := by
  apply perron_halfInteger_log_error_le hN hc1 hc2 hT (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hc1)
    (tsum_norm_LSeries_term_twist_le χ hc1)
  intro n hn
  let x : ℝ := (N : ℝ) + 1 / 2
  change ‖χ n * (Λ n : ℂ)‖ ≤ Real.log (2 * x)
  have hn_mem := Finset.mem_Icc.mp hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  apply (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one (n : ZMod q))).trans
  have hle_log : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_mem.1
  have hn_le2x : (n : ℝ) ≤ 2 * x := by
    have h2N : ((2 * N + 1 : ℕ) : ℝ) = 2 * x := by dsimp [x]; push_cast; ring
    rw [← h2N]; exact_mod_cast hn_mem.2
  exact hle_log.trans (Real.log_le_log hn_pos hn_le2x)




end DotsContour
end

end

-- DotsStepanovSparse
section









noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace DotsStepanov

variable {p A B d m K : ℕ} [Fact p.Prime]

abbrev Index (A B : ℕ) := Fin A × Fin B
abbrev Lane (p A B : ℕ) := Index A B → ZMod p
abbrev Pair (p A B : ℕ) := Lane p A B × Lane p A B

def exponent (p : ℕ) (i : Index A B) := i.1.val + p*i.2.val

def sparse (v : Lane p A B) : (ZMod p)[X] :=
  ∑ i : Index A B, monomial (exponent p i) (v i)

theorem digit_mod (hA : A ≤ p) (i : Index A B) :
    exponent p i % p = i.1.val := by
  rw [exponent,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i.1.isLt.trans_le hA)]

theorem digit_injective (hA : A ≤ p) : Function.Injective (exponent (A:=A) (B:=B) p) := by
  intro i j h
  have he : i.1.val = j.1.val := by rw [← digit_mod hA i,← digit_mod hA j,h]
  have ht : i.2.val = j.2.val := by
    unfold exponent at h
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_left_cancel h)
  exact Prod.ext (Fin.ext he) (Fin.ext ht)

theorem sparse_lane (hA : A ≤ p) (v : Lane p A B) (i : Index A B) :
    (sparse v).coeff (exponent p i) = v i := by
  rw [sparse,finsetSum_coeff,Finset.sum_eq_single_of_mem i (mem_univ i),coeff_monomial_same]
  intro j _ hne
  exact coeff_monomial_of_ne _ (fun h => hne (digit_injective hA h.symm))

theorem sparse_ne (hA : A ≤ p) {v : Lane p A B} (hv : v ≠ 0) : sparse v ≠ 0 := by
  intro h
  apply hv
  funext i
  rw [← sparse_lane hA v i,h]
  rfl

theorem sparse_mod (hA : A ≤ p) {v : Lane p A B} (hv : sparse v ≠ 0) :
    (sparse v).natTrailingDegree % p < A := by
  let n := (sparse v).natTrailingDegree
  have hn : (sparse v).coeff n ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hv
  by_contra! h
  apply hn
  rw [sparse,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  apply coeff_monomial_of_ne
  intro he
  have ha : n % p < A := by rw [he,digit_mod hA i]; exact i.1.isLt
  exact (not_le.mpr ha) h

theorem sparse_degree (v : Lane p A B) : (sparse v).natDegree ≤ A+p*(B-1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.add_le_add i.1.isLt.le (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt i.2.isLt))

theorem sparse_sub (u v : Lane p A B) : sparse (u-v) = sparse u - sparse v := by
  simp only [sparse,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]

theorem low_pow {f : (ZMod p)[X]} (hf : f ≠ 0) (hf1 : f.natTrailingDegree = 1) (n : ℕ) :
    (f^n).natTrailingDegree = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,natTrailingDegree_mul (pow_ne_zero _ hf) hf,ih,hf1]

def witness (f : (ZMod p)[X]) (m : ℕ) (u : Pair p A B) :=
  sparse u.1 + f^m * sparse u.2

theorem witness_degree (f : (ZMod p)[X]) (m : ℕ) (u : Pair p A B) :
    (witness f m u).natDegree ≤ A+p*(B-1)+m*f.natDegree := by
  apply natDegree_add_le_of_degree_le
  · exact (sparse_degree _).trans (Nat.le_add_right ..)
  · rw [add_comm]
    exact (natDegree_mul_le).trans (Nat.add_le_add natDegree_pow_le (sparse_degree _))

/-- The two coefficient blocks cannot cancel: their leading *low*-degree
digits lie in disjoint classes modulo the characteristic. No separability
condition on f away from the origin is needed. -/
theorem witness_ne {f : (ZMod p)[X]} (hf1 : f.natTrailingDegree = 1)
    (ha : A ≤ m) (hb : m+A ≤ p) {u : Pair p A B} (hu : u ≠ 0) :
    witness f m u ≠ 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hf1
  have hap : A ≤ p := by omega
  by_cases hv : u.2 = 0
  · have h1 : u.1 ≠ 0 := fun h => hu (Prod.ext h hv)
    have hz : sparse (0 : Lane p A B) = 0 := by simp [sparse]
    rw [witness,hv,hz,mul_zero,add_zero]
    exact sparse_ne hap h1
  have hv' := sparse_ne hap hv
  have hm := mul_ne_zero (pow_ne_zero m hf) hv'
  intro h
  have he : sparse u.1 = -(f^m*sparse u.2) := eq_neg_of_add_eq_zero_left h
  have hu' : sparse u.1 ≠ 0 := by rw [he]; exact neg_ne_zero.mpr hm
  have h1 := sparse_mod hap hu'
  have h2 := sparse_mod hap hv'
  rw [he,natTrailingDegree_neg,natTrailingDegree_mul (pow_ne_zero m hf) hv',low_pow hf hf1,
    Nat.add_mod, Nat.mod_eq_of_lt (show m < p by omega),
    Nat.mod_eq_of_lt (show m+(sparse u.2).natTrailingDegree%p < p by omega)] at h1
  omega



end DotsStepanov

end

end

-- DotsStepanovJets
section


noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace DotsStepanov

variable {p A B d m K : ℕ} [Fact p.Prime]
local notation "Poly" => Polynomial (ZMod p)

/-- Polynomial jet after removing f^m and clearing powers of f.
Uses no division by f, the characteristic, or a derivative. -/
def step (f : Poly) (m n : ℕ) (P : Poly) : Poly :=
  f * derivative P + C ((m:ZMod p)-n) * derivative f * P

def ladder (f : Poly) (m : ℕ) (P : Poly) : ℕ → Poly
  | 0 => P
  | n+1 => step f m n (ladder f m P n)

theorem ladder_add (f : Poly) (m : ℕ) (P R : Poly) (n : ℕ) :
    ladder f m (P+R) n = ladder f m P n + ladder f m R n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ladder,ih,step,map_add]; ring

theorem ladder_sub (f : Poly) (m : ℕ) (P R : Poly) (n : ℕ) :
    ladder f m (P-R) n = ladder f m P n - ladder f m R n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ladder,ih,step,map_sub]; ring

theorem ladder_sum {ι : Type*} (s : Finset ι) (f : Poly) (m : ℕ) (P : ι → Poly) (n : ℕ) :
    ladder f m (∑ i ∈ s, P i) n = ∑ i ∈ s, ladder f m (P i) n := by
  induction s using Finset.induction_on with
  | empty =>
    have hz := ladder_sub f m 0 0 n
    simpa only [sum_empty,sub_self] using hz
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,ladder_add,ih]

theorem multiply_derivative_pow (f : Poly) (n : ℕ) :
    f * derivative (f^n) = C (n:ZMod p)*derivative f*f^n := by
  cases n with
  | zero => simp
  | succ n => rw [derivative_pow,Nat.succ_sub_one,pow_succ];ring

theorem ladder_clear (f P : Poly) (n : ℕ) :
    ladder f 0 P n = f^n * (derivative^[n]) P := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [ladder,ih,step,derivative_mul,Function.iterate_succ_apply',pow_succ,
      mul_add,←mul_assoc f (derivative _),multiply_derivative_pow]
    simp only [Nat.cast_zero,zero_sub,map_neg]
    ring

theorem ladder_shift (f P : Poly) (m n : ℕ) :
    ladder f 0 (f^m * P) n = f^m * ladder f m P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ladder,ih,ladder,step,step,derivative_mul,mul_add,
        ←mul_assoc f (derivative _),multiply_derivative_pow]
    simp only [Nat.cast_zero,map_sub,map_zero]
    ring

theorem ladder_flat (f P h : Poly) (hh : derivative h = 0) (m n : ℕ) :
    ladder f m (h*P) n = h * ladder f m P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ladder,ih,ladder,step,step,derivative_mul,hh]
    ring

theorem ladder_degree (f P : Poly) (m n : ℕ) :
    (ladder f m P n).natDegree ≤ P.natDegree + n*f.natDegree := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [ladder,step,Nat.succ_mul]
    apply natDegree_add_le_of_degree_le
    · refine natDegree_mul_le.trans ?_
      have ht := natDegree_derivative_le (ladder f m P n)
      omega
    · refine natDegree_mul_le.trans ?_
      have ht : (C ((m:ZMod p)-n) * derivative f).natDegree ≤ f.natDegree := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_C,zero_add]
        exact (natDegree_derivative_le f).trans (Nat.sub_le _ _)
      omega

def row (f : Poly) (m n : ℕ) (v : Lane p A B) : Poly :=
  ∑ i : Index A B, C (v i) * X^i.2.val * ladder f m (X^i.1.val) n

theorem row_sub (f : Poly) (m n : ℕ) (u v : Lane p A B) :
    row f m n (u-v) = row f m n u - row f m n v := by
  simp only [row,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem flat_X (c : ZMod p) (j : ℕ) : derivative (C c * X^(p*j)) = 0 := by
  rw [derivative_mul,derivative_C,derivative_pow]
  simp [ZMod.natCast_self]

theorem row_eval (f : Poly) (m n : ℕ) (v : Lane p A B) (x : ZMod p) :
    eval x (ladder f m (sparse v) n) = eval x (row f m n v) := by
  rw [sparse,ladder_sum,row,eval_finsetSum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←C_mul_X_pow_eq_monomial,exponent,add_comm,pow_add,← mul_assoc,
    ladder_flat _ _ _ (flat_X _ _)]
  simp only [eval_mul,eval_C,eval_pow,eval_X,pow_mul,ZMod.pow_card]

theorem row_degree (f : Poly) (m n : ℕ) (v : Lane p A B) :
    (row f m n v).natDegree ≤ A+B+n*f.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have hh := ladder_degree f (X^i.1.val) m n
  rw [natDegree_X_pow] at hh
  have ht : (C (v i) * X^i.2.val).natDegree ≤ i.2.val := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,natDegree_X_pow]
  have h1 := i.1.isLt
  have h2 := i.2.isLt
  omega





end DotsStepanov

end

end

-- DotsStepanovCount
section


noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace DotsStepanov

variable {p A B d m K : ℕ} [Fact p.Prime]
local notation "Poly" => Polynomial (ZMod p)

def jetRow (f : Poly) (m n : ℕ) (c : ZMod p) (u : Pair p A B) :=
  row f 0 n u.1 + C c * row f m n u.2

def tests (f : Poly) (m K : ℕ) (c : ZMod p) (u : Pair p A B) :
    Fin K → Fin (A+B+K*f.natDegree+1) → ZMod p :=
  fun n i => (jetRow f m n.val c u).coeff i.val

theorem jet_degree (f : Poly) (m n : ℕ) (c : ZMod p) (u : Pair p A B) :
    (jetRow f m n c u).natDegree ≤ A + B + n * f.natDegree := by
  refine natDegree_add_le_of_degree_le (row_degree ..) (natDegree_mul_le.trans ?_)
  rw [natDegree_C,zero_add]
  exact row_degree ..

theorem jet_sub (f : Poly) (m n : ℕ) (c : ZMod p) (u v : Pair p A B) :
    jetRow f m n c (u-v) = jetRow f m n c u - jetRow f m n c v := by
  simp only [jetRow,Prod.fst_sub,Prod.snd_sub,row_sub]
  ring

theorem jet_eval (f : Poly) (m n : ℕ) (c : ZMod p) (u : Pair p A B) (x : ZMod p)
    (hx : (eval x f)^m=c) :
    (eval x f)^n * eval x (derivative^[n] (witness f m u)) = eval x (jetRow f m n c u) := by
  rw [←eval_pow,←eval_mul,←ladder_clear,witness,ladder_add,ladder_shift,jetRow,
      eval_add,eval_add,eval_mul,eval_mul,eval_pow,hx,row_eval,row_eval,eval_C]

theorem tests_vanish (f : Poly) (m K : ℕ) (c : ZMod p) (u v : Pair p A B)
    (h : tests f m K c u = tests f m K c v) {n : ℕ} (hn : n<K) :
    jetRow f m n c (u-v) = 0 := by
  have ht : (jetRow f m n c (u-v)).natDegree ≤ A+B+K*f.natDegree :=
    (jet_degree ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn.le) _)
  ext i
  by_cases hi : i < A+B+K*f.natDegree+1
  · rw [jet_sub,coeff_sub,coeff_zero,sub_eq_zero]
    exact congrFun (congrFun h ⟨n,hn⟩) ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_zero]

theorem auxiliary {f : Poly} (hm : f.natTrailingDegree = 1) (ha : A ≤ m) (hb : m + A ≤ p)
    (hrank : (A+B+K*f.natDegree+1)*K < A*B+A*B) (c : ZMod p) :
    ∃ P : Poly, P ≠ 0 ∧ P.natDegree ≤ A+p*(B-1)+m*f.natDegree ∧
      ∀ x : ZMod p, (eval x f)^m=c → eval x f ≠ 0 →
      ∀ n : ℕ, n < K → (derivative^[n] P).IsRoot x := by
  have hcard :
      Fintype.card (Fin K → Fin (A+B+K*f.natDegree+1) → ZMod p) <
      Fintype.card (Pair p A B) := by
    simp only [Pair,Lane,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      ← pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hrank
  obtain ⟨u,v,hne,ht⟩ := Fintype.exists_ne_map_eq_of_card_lt (tests (A:=A) (B:=B) f m K c) hcard
  refine ⟨witness f m (u-v),witness_ne hm ha hb (sub_ne_zero.mpr hne),witness_degree ..,?_⟩
  intro x hxc hx n hn
  have hz := jet_eval f m n c (u-v) x hxc
  rw [tests_vanish f m K c u v ht hn,eval_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero n hx)

theorem bound_points (P : Poly) (hp : P ≠ 0) (hK : K ≤ p) (S : Finset (ZMod p))
    (hh : ∀ x ∈ S, ∀ n : ℕ, n<K → (derivative^[n] P).IsRoot x) :
    S.card * K ≤ P.natDegree := by
  have hcount (x : ZMod p) (hx : x ∈ S) : K ≤ P.roots.count x := by
    rw [count_roots]
    cases K with
    | zero => exact Nat.zero_le _
    | succ n =>
      refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hp
        (fun m h => hh x hx m (by omega)) ?_
      intro a ha ha0
      apply mem_nonZeroDivisors_of_ne_zero
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  calc
    _ = ∑ _x ∈ S, K := by simp
    _ ≤ ∑ x ∈ S, P.roots.count x := Finset.sum_le_sum hcount
    _ ≤ ∑ x : ZMod p, P.roots.count x := Finset.sum_le_univ_sum_of_nonneg (by intros;omega)
    _ = P.roots.card := Multiset.sum_count_eq_card (by intros; exact mem_univ _)
    _ ≤ _ := card_roots' _

def fiber (f : Poly) (m : ℕ) (c : ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => (eval x f)^m = c)

/-- Exact Stepanov bound. The estimate is uniform in f and sign; the only
root assumption is multiplicity one at zero. -/
theorem count_value {f : Poly} (hm : f.natTrailingDegree = 1) (ha : A ≤ m)
    (hb : m + A ≤ p) (hK : K ≤ p)
    (hrank : (A+B+K*f.natDegree+1)*K < A*B+A*B)
    (hm0 : 0 < m) {c : ZMod p} (hc : c ≠ 0) :
    (fiber f m c).card * K ≤ A+p*(B-1)+m*f.natDegree := by
  obtain ⟨P,hp,hd,h⟩ := auxiliary hm ha hb hrank c
  refine (bound_points P hp hK (fiber f m c) ?_).trans hd
  intro x hx
  have he := (mem_filter.mp hx).2
  exact h x he (fun h0 => hc (by rw [←he,h0,zero_pow hm0.ne']))




end DotsStepanov

end

end

-- DotsStepanovValue
section




noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace DotsStepanov

variable {p A B d m K : ℕ} [Fact p.Prime]
local notation "Poly" => Polynomial (ZMod p)

/-- The actual complete signed quadratic character sum, not its zero-free proxy. -/
def quadSum (f : Poly) : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (eval x f)

theorem quad_cap (a : ZMod p) : |quadraticChar (ZMod p) a| ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  rcases quadraticChar_dichotomy h with hh|hh <;> simp [hh]

theorem quad_trivial (f : Poly) : |quadSum f| ≤ p := by
  unfold quadSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => quad_cap (eval x f)))

theorem signed_one {s : ℤ} (hs : s=1 ∨ s= -1) (h2 : p ≠ 2) (a : ZMod p) :
    s * quadraticChar (ZMod p) a + 1 ≤
    2 * (if a^(p/2)=(s:ZMod p) then (1:ℤ) else 0) + (if a=0 then (1:ℤ) else 0) := by
  by_cases hz : a = 0
  · rw [hz,quadraticChar_zero,ite_eq_left rfl]
    split <;> omega
  rw [ite_eq_right hz]
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact h2
  have hh := quadraticChar_eq_pow_of_char_ne_two' hc a
  rw [ZMod.card] at hh
  rcases hs with rfl|rfl <;> rcases quadraticChar_dichotomy hz with he | he <;>
    rw [←hh,he] <;> split <;> first | omega | contradiction | simp_all

theorem signed_count {s : ℤ} (hs : s=1 ∨ s= -1) (h2 : p ≠ 2) {f : Poly} (hf : f ≠ 0) :
    s * quadSum f + p ≤ 2*((fiber f (p/2) s).card:ℤ) + f.natDegree := by
  let R := univ.filter (fun x : ZMod p => eval x f = 0)
  have hr : R.card ≤ f.natDegree := by
    have hh := bound_points f hf (K:=1) (Fact.out : p.Prime).pos R (by
      intro x hx n hn
      have hn0 : n=0 := by omega
      subst n
      exact (mem_filter.mp hx).2)
    simpa using hh
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => signed_one hs h2 (eval x f))
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
      sum_add_distrib,←mul_sum] at ht
  simp only [Finset.sum_boole] at ht
  exact ht.trans (add_le_add le_rfl (Int.ofNat_le.mpr hr))

theorem abs_count {f : Poly} (hf : f.natTrailingDegree=1)
    (ha : A ≤ p/2) (hK : K ≤ p) (h2 : p ≠ 2)
    (hrank : (A+B+K*f.natDegree+1)*K < A*B+A*B) :
    (|quadSum f|+p)*K ≤
      2*((A:ℤ)+p*((B-1:ℕ):ℤ)+(p/2:ℕ)*f.natDegree)+f.natDegree*K := by
  obtain ⟨s,hs,habs⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ |quadSum f|=s*quadSum f := by
    rcases le_total 0 (quadSum f) with h|h
    · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h,neg_one_mul]⟩
  have hf0 : f ≠ 0 := by rintro rfl;simp at hf
  have hm : 0 < p/2 := by have := (Fact.out : p.Prime).two_le;omega
  have hs0 : (s:ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hp := count_value hf ha (by omega) hK hrank hm hs0
  rw [habs]
  refine (mul_le_mul_of_nonneg_right (signed_count hs h2 hf0) (Int.natCast_nonneg _)).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by decide)) le_rfl



end DotsStepanov

end

end

-- DotsStepanovBound
section


noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace DotsStepanov

variable {p A B d m K : ℕ} [Fact p.Prime]
local notation "Poly" => Polynomial (ZMod p)

/-- Degree count optimized arithmetically, with no numerical search. -/
theorem rank_bound (d : ℕ) (hB : 0 < B) :
    let A := 4*(d+1)*B^2
    (A+(B+1)+2*B*d+1)*(2*B) < A*(B+1) + A*(B+1) := by
  dsimp
  have h : B ≤ B^2 := by simpa only [sq] using (Nat.le_mul_self B)
  nlinarith only [hB,h,Nat.zero_le (d*B^2)]

theorem weighted {f : Poly} (hf : f.natTrailingDegree = 1)
    (hB : 8*(f.natDegree+1)*B^2 ≤ p) :
    |quadSum f| * (B:ℤ) ≤ ((f.natDegree:ℤ)+1)*p := by
  rcases Nat.eq_zero_or_pos B with hz|hp
  · rw [hz,Nat.cast_zero,mul_zero]
    positivity
  let A := 4*(f.natDegree+1)*B^2
  have ha : 2*A ≤ p := by unfold A; nlinarith only [hB]
  have hh : 8*B ≤ p := by
    have h1 : B ≤ B^2 := by simpa only [sq] using (Nat.le_mul_self B)
    nlinarith only [hB,h1,Nat.zero_le (f.natDegree * B^2)]
  have ht := abs_count (A:=A) (B:=B+1) (K:=2*B) hf (by omega) (by omega) (by omega)
      (rank_bound f.natDegree hp)
  rw [Nat.add_sub_cancel] at ht
  rw [Nat.cast_mul (α:=ℤ) 2 B,Nat.cast_ofNat] at ht
  have hm : 2*((p/2:ℕ):ℤ) ≤ (p:ℤ) := by exact_mod_cast (by omega : 2*(p/2) ≤ p)
  have ha' : 2*(A:ℤ) ≤ p := by exact_mod_cast ha
  have hh' : 2*(B:ℤ) ≤ p := by exact_mod_cast (by omega : 2*B ≤ p)
  nlinarith only [ht,ha',Int.natCast_nonneg p,
    mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg f.natDegree),
    mul_le_mul_of_nonneg_right hh' (Int.natCast_nonneg f.natDegree)]

/-- Elementary square-root cancellation for an arbitrary polynomial with
a simple zero at the origin. Other roots can have any multiplicity. -/
theorem square_root {f : Poly} (hf : f.natTrailingDegree = 1) :
    (quadSum f)^2 ≤ 8*((f.natDegree:ℤ)+1)*((f.natDegree:ℤ)+2)^2*p := by
  let d := f.natDegree
  let B := Nat.sqrt (p/(8*(d+1)))
  have hd : 0 < 8*(d+1) := by positivity
  have hlo : 8*(d+1)*B^2 ≤ p := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' _)
  have hhi : p < (B+1)^2*(8*(d+1)) :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hwi := weighted hf hlo
  have hw : |quadSum f| * ((B:ℤ)+1) ≤ ((d:ℤ)+2)*p := by
    dsimp only [d]
    linarith only [hwi,quad_trivial f]
  have hh : (p:ℤ) ≤ ((B:ℤ)+1)^2*(8*((d:ℤ)+1)) := by exact_mod_cast hhi.le
  refine le_of_mul_le_mul_right ?_ (show (0:ℤ)<((B:ℤ)+1)^2 by positivity)
  calc
    _ = (|quadSum f| * ((B:ℤ)+1))^2 := by rw [mul_pow,sq_abs]
    _ ≤ (((d:ℤ)+2)*p)^2 := pow_le_pow_left₀ (by positivity) hw 2
    _ = (((d:ℤ)+2)^2*p)*p := by ring
    _ ≤ (((d:ℤ)+2)^2*p)*(((B:ℤ)+1)^2*(8*((d:ℤ)+1))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by dsimp only [d];ring


end DotsStepanov

end

end

-- DotsStepanovCube
section




noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace DotsStepanov

variable {p A B d m K : ℕ} [Fact p.Prime]
local notation "Poly" => Polynomial (ZMod p)

variable {k : ℕ}

abbrev Shift (p k : ℕ) := Fin k → ZMod p
def others (k : ℕ) := (Finset.univ : Finset (Finset (Fin k))).erase ∅

/-- No two-nonempty-subset collisions need to be excluded: keeping just
the origin simple already suffices for the character bound. -/
def part (h : Shift p k) : Poly := ∏ S ∈ others k, (X+C (∑ i ∈ S,h i))
def poly (h : Shift p k) : Poly := X * part h

def rowSum (h : Shift p k) : ℤ :=
  ∑ x : ZMod p, ∏ S : Finset (Fin k), quadraticChar (ZMod p) (x+∑ i ∈ S, h i)

theorem row_sum (h : Shift p k) : rowSum h = quadSum (poly h) := by
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← Finset.mul_prod_erase _ _ (mem_univ (∅ : Finset (Fin k)))]
  simp only [poly,part,others,eval_mul,eval_prod,eval_add,eval_X,eval_C,map_mul,map_prod,
    sum_empty,add_zero]

theorem size (k : ℕ) : (others k).card + 1 = 2^k := by
  rw [others,Finset.card_erase_add_one (mem_univ _)]
  simp

theorem poly_degree (h : Shift p k) : (poly h).natDegree ≤ 2^k := by
  refine natDegree_mul_le.trans ?_
  unfold part
  refine (Nat.add_le_add (le_of_eq natDegree_X) (natDegree_prod_le ..)).trans ?_
  simp only [natDegree_X_add_C,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,add_comm 1,size,le_refl]

def singleBad (p : ℕ) [Fact p.Prime] (S : Finset (Fin k)) :=
  (Finset.univ : Finset (Shift p k)).filter (fun h => ∑ i ∈ S, h i = 0)

def bad (p k : ℕ) [Fact p.Prime] := (others k).biUnion (singleBad p)

theorem poly_simple {h : Shift p k} (hh : h ∉ bad p k) :
    (poly h).natTrailingDegree = 1 := by
  have hn : (part h).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,part,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro S hS
    simp only [eval_add,eval_X,eval_C,zero_add]
    exact fun he => hh (mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨mem_univ h,he⟩⟩)
  have hp : part h ≠ 0 := by intro h0; rw [h0,coeff_zero] at hn;contradiction
  rw [poly,natTrailingDegree_mul X_ne_zero hp,natTrailingDegree_X,
    natTrailingDegree_eq_zero.mpr (Or.inr hn),add_zero]

theorem single_bad_card (p : ℕ) [Fact p.Prime] {S : Finset (Fin k)} (hs : S.Nonempty) :
    (singleBad p S).card * p ≤ p^k := by
  obtain ⟨i,hi⟩ := hs
  let mark (c : ZMod p) : Shift p k := fun j => if i=j then c else 0
  have sum_mark (c : ZMod p) : ∑ j ∈ S, mark c j = c := by simp [mark,hi]
  let bump : (singleBad p S) × ZMod p → Shift p k := fun z => z.1.val + mark z.2
  have read (z : (singleBad p S) × ZMod p) : (∑ j ∈ S,bump z j) = z.2 := by
    simp only [bump,Pi.add_apply,sum_add_distrib,(mem_filter.mp z.1.property).2,
      sum_mark,zero_add]
  have hinj : Function.Injective bump := by
    intro z w he
    have hc : z.2=w.2 := by rw [←read z,←read w,he]
    apply Prod.ext _ hc
    apply Subtype.ext
    exact add_right_cancel (b:=mark w.2) (by simpa only [bump,hc] using he)
  simpa only [Shift,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_coe] using Fintype.card_le_of_injective bump hinj

theorem bad_card (p k : ℕ) [Fact p.Prime] :
    (bad p k).card * p ≤ 2^k * p^k := by
  calc
    _ ≤ (∑ S ∈ others k, (singleBad p S).card)*p := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ S ∈ others k, (singleBad p S).card*p := Finset.sum_mul _ _ _
    _ ≤ ∑ _S ∈ others k,p^k := by
      apply sum_le_sum
      intro S hs
      exact single_bad_card p (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (by have := size k;omega)




end DotsStepanov

end

end

-- DotsStepanovMoment
section


noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace DotsStepanov

variable {p A B d m K : ℕ} [Fact p.Prime]
local notation "Poly" => Polynomial (ZMod p)

def charge (k : ℕ) : ℤ := 8*((2:ℤ)^k+1)*((2:ℤ)^k+2)^2

def budget (k : ℕ) : ℤ := charge k + 2^k

theorem row_sq_bound {k : ℕ} (h : Shift p k) :
    |rowSum h|^2 ≤ charge k * p +
      (if h ∈ bad p k then (1:ℤ) else 0)* (p:ℤ)^2 := by
  rw [row_sum]
  by_cases hb : h ∈ bad p k
  · rw [ite_eq_left hb,one_mul]
    exact (pow_le_pow_left₀ (abs_nonneg _) (quad_trivial _) _).trans
      (le_add_of_nonneg_left (by unfold charge; positivity))
  rw [ite_eq_right hb,zero_mul,add_zero,sq_abs]
  have hd : ((poly h).natDegree:ℤ) ≤ 2^k := by exact_mod_cast poly_degree h
  refine (square_root (poly_simple hb)).trans ?_
  unfold charge
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left hd _) (by decide))
      (pow_le_pow_left₀ (by positivity) (by omega) _) (by positivity) (by positivity))
    (by positivity)

theorem moment2 (p k : ℕ) [Fact p.Prime] :
    ∑ h : Shift p k, |rowSum h|^2 ≤ budget k * (p:ℤ)^(k+1) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun (h : Shift p k) _ => row_sq_bound h)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_mul]
  have he : Fintype.card (Shift p k) = p^k := by
    simp [Shift,ZMod.card]
  have hz : (∑ h : Shift p k, if h ∈ bad p k then (1:ℤ) else 0) = (bad p k).card := by
    rw [sum_boole]
    simp
  rw [he,hz,Nat.cast_pow,budget]
  have hb : ((bad p k).card:ℤ)*p ≤ (2:ℤ)^k*p^k := by exact_mod_cast bad_card p k
  have hh := mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg p)
  rw [pow_succ (p:ℤ) k]
  linarith only [hh]

/-- Full high-order local result with no excluded shifts and absolute values
*before* the shift average. Dividing the two sides by p^(2k+2) proves
(E_h |E_x ∏_S χ(x+∑_{i∈S} h_i)|)^2 ≤ budget(k)/p. -/
theorem local_absolute (p k : ℕ) [Fact p.Prime] :
    (∑ h : Shift p k, |rowSum h|)^2 * p ≤ budget k * ((p:ℤ)^(k+1))^2 := by
  have hh := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun h : Shift p k => |rowSum h|)
  have he : Fintype.card (Shift p k) = p^k := by
    simp [Shift,ZMod.card]
  rw [card_univ,he,Nat.cast_pow] at hh
  refine (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
     (moment2 p k) (by positivity))) (Int.natCast_nonneg p)).trans ?_
  rw [pow_succ (p:ℤ) k]
  exact le_of_eq (by ring)

theorem local_cube (p k : ℕ) [Fact p.Prime] :
    (∑ h : Shift p k, ∑ x : ZMod p, ∏ S : Finset (Fin k),
      quadraticChar (ZMod p) (x+∑ i ∈ S,h i))^2 * p ≤ budget k * ((p:ℤ)^(k+1))^2 := by
  change (∑ h : Shift p k, rowSum h)^2 * p ≤ _
  rw [←sq_abs]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (Finset.abs_sum_le_sum_abs _ _) _) (Int.natCast_nonneg p)).trans (local_absolute p k)




end DotsStepanov

end

end

-- DotsStepanovFactors
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsStepanov
variable {a b q d p k : ℕ}

/-- Witness form of primitive conductor, compatible with viewing the
same real character in ℤ, ℝ or ℂ. -/
def Exact (χ : DirichletCharacter ℤ q) : Prop :=
  ∀ d : ℕ, d < q → ∀ hd : d ∣ q, ∃ x : ZMod q, IsUnit x ∧
   ZMod.castHom hd (ZMod d) x = 1 ∧ χ x ≠ 1

theorem signed_unit (χ : DirichletCharacter ℤ q) {x : ZMod q} (hx : IsUnit x) :
    χ x = 1 ∨ χ x = -1 := Int.isUnit_iff.mp (hx.map χ)

theorem signed_le (χ : DirichletCharacter ℤ q) (x : ZMod q) : |χ x| ≤ 1 := by
  by_cases hu : IsUnit x
  · rcases signed_unit χ hu with h|h <;> simp [h]
  · rw [χ.map_nonunit hu,abs_zero];decide

theorem exact_of_primitive [NeZero q] {χ : DirichletCharacter ℤ q}
    (hχ : χ.IsPrimitive) : Exact χ := by
  intro d hd hdq
  by_contra! hb
  have h : χ.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdq).mpr
    intro x hx
    rw [MonoidHom.mem_ker,Units.ext_iff, MulChar.coe_toUnitHom,Units.val_one]
    apply hb _ x.isUnit
    rw [MonoidHom.mem_ker,Units.ext_iff,Units.val_one] at hx
    exact hx
  have hh : χ.conductor ∣ d := χ.conductor_dvd_of_mem_conductorSet h
  change χ.conductor = q at hχ
  rw [hχ] at hh
  have hd0 := Nat.pos_of_dvd_of_pos hdq (NeZero.pos q)
  exact hd.not_ge (Nat.le_of_dvd hd0 hh)

def first (c : a.Coprime b) (χ : DirichletCharacter ℤ (a*b)) : DirichletCharacter ℤ a where
  toFun := fun x => χ ((ZMod.chineseRemainder c).symm (x,1))
  map_one' := by
    change χ ((ZMod.chineseRemainder c).symm 1) = 1
    rw [map_one,map_one]
  map_mul' x y := by
    change χ ((ZMod.chineseRemainder c).symm (x*y,1)) = _
    rw [show (x*y,(1:ZMod b)) = (x,1)*(y,1) by simp,map_mul,map_mul]
  map_nonunit' x hx := by
    apply χ.map_nonunit
    intro hu
    have ht := hu.map (ZMod.chineseRemainder c)
    rw [RingEquiv.apply_symm_apply] at ht
    exact hx (Prod.isUnit_iff.mp ht).1

def second (c : a.Coprime b) (χ : DirichletCharacter ℤ (a*b)) : DirichletCharacter ℤ b where
  toFun := fun y => χ ((ZMod.chineseRemainder c).symm (1,y))
  map_one' := by
    change χ ((ZMod.chineseRemainder c).symm 1) = 1
    rw [map_one,map_one]
  map_mul' x y := by
    change χ ((ZMod.chineseRemainder c).symm (1,x*y)) = _
    rw [show ((1:ZMod a),x*y) = (1,x)*(1,y) by simp,map_mul,map_mul]
  map_nonunit' y hy := by
    apply χ.map_nonunit
    intro hu
    have ht := hu.map (ZMod.chineseRemainder c)
    rw [RingEquiv.apply_symm_apply] at ht
    exact hy (Prod.isUnit_iff.mp ht).2

theorem split_mul (c : a.Coprime b) (χ : DirichletCharacter ℤ (a*b)) (x : ZMod (a*b)) :
    χ x = first c χ (ZMod.chineseRemainder c x).1 * second c χ (ZMod.chineseRemainder c x).2 := by
  let e := ZMod.chineseRemainder c
  change χ x = χ (e.symm ((e x).1,1)) * χ (e.symm (1,(e x).2))
  rw [←map_mul,←map_mul]
  congr 1
  simp

theorem fst_cast [NeZero a] [NeZero b] (c : a.Coprime b) (x : ZMod (a*b)) :
    (ZMod.chineseRemainder c x).1 =
      ZMod.castHom (dvd_mul_right a b) (ZMod a) x := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  rfl

theorem snd_cast [NeZero a] [NeZero b] (c : a.Coprime b) (x : ZMod (a*b)) :
    (ZMod.chineseRemainder c x).2 =
      ZMod.castHom (dvd_mul_left b a) (ZMod b) x := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  rfl

theorem first_nontrivial [NeZero a] [NeZero b] (ha : 1 < a)
    (c : a.Coprime b) {χ : DirichletCharacter ℤ (a*b)} (hχ : Exact χ) :
    ∃ x : ZMod a, IsUnit x ∧ first c χ x ≠ 1 := by
  have hb : b < a*b := by simpa using Nat.mul_lt_mul_of_pos_right ha (NeZero.pos b)
  obtain ⟨x,hu,hx,h⟩ := hχ b hb (dvd_mul_left b a)
  refine ⟨_,(Prod.isUnit_iff.mp (hu.map (ZMod.chineseRemainder c))).1,?_⟩
  rw [split_mul c,snd_cast,hx,map_one,mul_one] at h
  exact h

theorem second_exact [NeZero a] [NeZero b] (c : a.Coprime b)
    {χ : DirichletCharacter ℤ (a*b)} (hχ : Exact χ) : Exact (second c χ) := by
  intro d hd hd'
  have he := Nat.mul_lt_mul_of_pos_left hd (NeZero.pos a)
  obtain ⟨x,hu,hx,h⟩ := hχ (a*d) he (Nat.mul_dvd_mul_left a hd')
  have hx' : (ZMod.chineseRemainder c x).1 = 1 := by
    rw [fst_cast,←ZMod.natCast_zmod_val x,map_natCast]
    rw [←ZMod.natCast_zmod_val x,map_natCast] at hx
    simpa only [map_natCast,map_one] using congrArg (ZMod.castHom (dvd_mul_right a d) (ZMod a)) hx
  rw [split_mul c,hx',map_one,one_mul] at h
  refine ⟨_,(Prod.isUnit_iff.mp (hu.map (ZMod.chineseRemainder c))).2,?_,h⟩
  rw [snd_cast,←ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  rw [←ZMod.natCast_zmod_val x,map_natCast] at hx
  simpa only [map_natCast,map_one] using congrArg (ZMod.castHom (dvd_mul_left d a) (ZMod d)) hx

theorem power_generator [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : ∀ a : (ZMod p)ˣ, a ∈ Submonoid.powers g)
    {x : ZMod p} (hx : IsUnit x) : ∃ n : ℕ, g.val^n = x := by
  obtain ⟨n,hn⟩ := hg hx.unit
  change g^n = hx.unit at hn
  exact ⟨n,by rw [← Units.val_pow_eq_pow_val,hn,IsUnit.unit_spec]⟩

theorem minus_generator [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : ∀ a : (ZMod p)ˣ, a ∈ Submonoid.powers g) (χ : DirichletCharacter ℤ p)
    (hn : ∃ x : ZMod p, IsUnit x ∧ χ x ≠ 1) : χ g.val = -1 := by
  rcases signed_unit χ g.isUnit with h|h
  · obtain ⟨x,hx,hne⟩ := hn
    obtain ⟨n,rfl⟩ := power_generator g hg hx
    rw [map_pow,h,one_pow] at hne
    exact False.elim (hne rfl)
  exact h

theorem legendre [Fact p.Prime] (hp : p ≠ 2) (χ : DirichletCharacter ℤ p)
    (hn : ∃ x : ZMod p, IsUnit x ∧ χ x ≠ 1) : χ = quadraticChar (ZMod p) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod p)ˣ)
  have h2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];exact hp
  obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one' h2
  have hq : ∃ x : ZMod p, IsUnit x ∧ quadraticChar (ZMod p) x ≠ 1 :=
    ⟨x.val,x.isUnit,by rw [hx];decide⟩
  apply DFunLike.ext
  intro y
  by_cases hy : IsUnit y
  · obtain ⟨n,rfl⟩ := power_generator g hg hy
    rw [map_pow,map_pow,minus_generator g hg χ hn,minus_generator g hg _ hq]
  rw [χ.map_nonunit hy,MulChar.map_nonunit _ hy]






end DotsStepanov

end

end

-- DotsStepanovConductor
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsStepanov
variable {a b q d p k : ℕ}

/-- A proper drop in conductor cannot have all of its kernel made of
squares. The witness e is a square-zero half of d in Z/qZ. -/
theorem no_drop [NeZero q] {χ : DirichletCharacter ℤ q} (hχ : Exact χ)
    {d : ℕ} (hd : d < q) (hdiv : d ∣ q) (e : ZMod q)
    (h2 : 2*e = (d:ZMod q)) (hs : e^2 = 0) : False := by
  obtain ⟨x,hx,h1,hne⟩ := hχ d hd hdiv
  let z : ℕ := (x-1).val
  have hz : (z:ZMod q) = x-1 := ZMod.natCast_zmod_val _
  have hz0 : (z:ZMod d) = 0 := by
    rw [←map_natCast (ZMod.castHom hdiv (ZMod d)),hz,map_sub,h1,map_one,sub_self]
  obtain ⟨l,hl⟩ := (ZMod.natCast_eq_zero_iff z d).mp hz0
  rw [hl,Nat.cast_mul,←h2] at hz
  have hx2 : (1+e*l)^2 = x := by
    have he : (1+e*l)^2 = 1+2*e*l + e^2*l^2 := by ring
    rw [he,hs,zero_mul,add_zero,hz]
    ring
  rw [←hx2] at hx hne
  have hu := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hx
  rw [map_pow] at hne
  rcases signed_unit χ hu with eq|eq <;> rw [eq] at hne <;> norm_num at hne

theorem odd_simple [NeZero b] (hp : p.Prime) (hne : p ≠ 2)
    {χ : DirichletCharacter ℤ (p*b)} (hχ : Exact χ) : p.Coprime b := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two hne
  have h2 : 2*(u+1) = p+1 := by omega
  have hsq : p*b ∣ b^2 := by rw [sq]; exact Nat.mul_dvd_mul_right hd _
  have hb : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos b)
  refine no_drop hχ hb (dvd_mul_left b p) (((u+1)*b:ℕ):ZMod (p*b)) ?_ ?_
  · rw [←Nat.cast_ofNat (n:=2),←Nat.cast_mul,←mul_assoc,h2,add_mul,one_mul,Nat.cast_add,
      ZMod.natCast_self,zero_add]
  · rw [←Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [mul_pow];exact dvd_mul_of_dvd_right hsq _)

theorem not_sixteen [NeZero q] {χ : DirichletCharacter ℤ q} (hχ : Exact χ) :
    ¬16 ∣ q := by
  rintro ⟨u,rfl⟩
  have hu := NeZero.pos (16*u)
  refine no_drop hχ (show 8*u < 16*u by omega)
    (Nat.mul_dvd_mul_right (by decide : (8:ℕ) ∣ 16) u) ((4*u:ℕ):ZMod (16*u)) ?_ ?_
  · rw [←Nat.cast_ofNat (n:=2),←Nat.cast_mul,←mul_assoc]
    rfl
  · rw [←Nat.cast_pow]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    refine ⟨u,?_⟩
    ring

theorem odd_factor [NeZero q] {χ : DirichletCharacter ℤ q} (hχ : Exact χ) (hq : 8 < q) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ q := by
  by_contra! h
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (NeZero.ne q)
    (fun {_} hp hd => Classical.byContradiction (fun h2 => h _ hp h2 hd))
  have hl : 4 ≤ q.primeFactorsList.length := by
    by_contra! hb
    have hh : q ≤ 2^3 := he.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  apply not_sixteen hχ
  exact (show 2^4 ∣ 2^q.primeFactorsList.length from pow_dvd_pow 2 hl).trans (dvd_of_eq he.symm)




end DotsStepanov

end

end

-- DotsStepanovProduct
section


noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsStepanov
variable {a b q d p k : ℕ}

def block (χ : DirichletCharacter ℤ q) (h : Shift q k) (x : ZMod q) :=
  ∏ S : Finset (Fin k), χ (x+∑ i ∈ S,h i)

def rowChar [NeZero q] (χ : DirichletCharacter ℤ q) (h : Shift q k) :=
  ∑ x : ZMod q, block χ h x

def total [NeZero q] (χ : DirichletCharacter ℤ q) (k : ℕ) :=
  ∑ h : Shift q k, |rowChar χ h|

def shCRT (c : a.Coprime b) (k : ℕ) : Shift (a*b) k ≃ (Shift a k × Shift b k) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k)) (ZMod.chineseRemainder c).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => ZMod a) (fun _ => ZMod b))

theorem block_split (c : a.Coprime b) (χ : DirichletCharacter ℤ (a*b))
    (h : Shift (a*b) k) (x : ZMod (a*b)) :
    block χ h x = block (first c χ) (shCRT c k h).1 (ZMod.chineseRemainder c x).1 *
      block (second c χ) (shCRT c k h).2 (ZMod.chineseRemainder c x).2 := by
  unfold block
  rw [←prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro S _
  rw [split_mul c,map_add,map_sum,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum]
  rfl

theorem row_split [NeZero a] [NeZero b] (c : a.Coprime b)
    (χ : DirichletCharacter ℤ (a*b)) (h : Shift (a*b) k) :
    rowChar χ h = rowChar (first c χ) (shCRT c k h).1 * rowChar (second c χ) (shCRT c k h).2 := by
  let R := fun x : ZMod a × ZMod b =>
    block (first c χ) (shCRT c k h).1 x.1 * block (second c χ) (shCRT c k h).2 x.2
  refine (Fintype.sum_equiv (ZMod.chineseRemainder c).toEquiv _ R (block_split c χ h)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [R,←Finset.mul_sum,←Finset.sum_mul,rowChar]

theorem total_split [NeZero a] [NeZero b] (c : a.Coprime b)
    (χ : DirichletCharacter ℤ (a*b)) (k : ℕ) :
    total χ k = total (first c χ) k * total (second c χ) k := by
  let R := fun h : Shift a k × Shift b k =>
    |rowChar (first c χ) h.1| * |rowChar (second c χ) h.2|
  unfold total
  refine (Fintype.sum_equiv (shCRT c k) _ R ?_).trans ?_
  · intro h
    rw [row_split c,abs_mul]
  rw [Fintype.sum_prod_type]
  simp only [R,←Finset.mul_sum,←Finset.sum_mul]

theorem total_nonneg [NeZero q] (χ : DirichletCharacter ℤ q) (k : ℕ) :
    0 ≤ total χ k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem block_abs (χ : DirichletCharacter ℤ q) (h : Shift q k) (x : ZMod q) :
    |block χ h x| ≤ 1 := by
  rw [block,abs_prod]
  refine (Finset.prod_le_prod₀ (g:=fun _ => (1:ℤ)) (fun _ _ => abs_nonneg _) ?_).trans (by simp)
  exact fun _ _ => signed_le χ _

theorem row_trivial [NeZero q] (χ : DirichletCharacter ℤ q) (h : Shift q k) :
    |rowChar χ h| ≤ q := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => block_abs χ h x))

theorem total_trivial [NeZero q] (χ : DirichletCharacter ℤ q) (k : ℕ) :
    total χ k ≤ (q:ℤ)^(k+1) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun (h : Shift q k) _ => row_trivial χ h)).trans ?_
  simp [Shift,ZMod.card,pow_succ]




end DotsStepanov

end

end

-- DotsRowPeriod
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}

def mass {q : ℕ} (P : ZMod q → Prop) : ℝ := (Nat.card (Subtype P):ℝ)/(q:ℝ)

def tests (a : ℤ) (N : ℕ) (Q : ℤ → Prop) :=
  (range N).filter (fun i : ℕ => Q (a+i))

def count (a : ℤ) (N : ℕ) (Q : ℤ → Prop) :=
  ∑ n ∈ range N, if Q (a+n) then (1:ℝ) else 0

theorem count_eq (a : ℤ) (N : ℕ) (Q : ℤ → Prop) :
    count a N Q = ((tests a N Q).card : ℝ) := by
  unfold count tests
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem mass_nonneg (P : ZMod q → Prop) : 0 ≤ mass P := by unfold mass; positivity

theorem mass_le [NeZero q] (P : ZMod q → Prop) : mass P ≤ 1 := by
  unfold mass
  have h : Nat.card (Subtype P) ≤ q := by
    rw [Nat.card_eq_fintype_card]
    simpa only [ZMod.card] using Fintype.card_le_of_injective
      (Subtype.val : Subtype P → ZMod q) Subtype.val_injective
  have hq := NeZero.pos q
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem mass_sum [NeZero q] (P : ZMod q → Prop) :
    (∑ x : ZMod q, if P x then (1:ℝ) else 0) = (q:ℝ) * mass P := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [mass,mul_div_cancel₀ _ hq,←sum_filter,sum_const,nsmul_eq_mul,mul_one,
      Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem per_block [NeZero q] (a : ℤ) (P : ZMod q → Prop) :
    count a q (fun x => P x) = (q:ℝ) * mass P := by
  let e : Fin q ≃ ZMod q :=
    { toFun := fun i => (a:ZMod q)+i.val
      invFun := fun y => ⟨(y-a).val,ZMod.val_lt _⟩
      left_inv := by
        intro i
        apply Fin.ext
        dsimp
        rw [add_sub_cancel_left,ZMod.val_natCast_of_lt i.isLt]
      right_inv := by
        intro y
        dsimp
        rw [ZMod.natCast_zmod_val,add_sub_cancel] }
  rw [← mass_sum, ← Equiv.sum_comp e, count, ← Fin.sum_univ_eq_sum_range]
  simp only [Int.cast_add,Int.cast_natCast,e,Equiv.coe_fn_mk]

theorem count_add (a : ℤ) (M N : ℕ) (Q : ℤ → Prop) :
    count a (M+N) Q = count a M Q + count (a+M) N Q := by
  simp only [count,sum_range_add,Nat.cast_add,add_assoc]

theorem period [NeZero q] (a : ℤ) (N : ℕ) (P : ZMod q → Prop) :
    |count a N (fun x => P x) - (N:ℝ)*mass P| ≤ q := by
  induction N using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : q ≤ n
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      have hp := NeZero.pos q
      rw [count_add,per_block,Nat.cast_add,add_mul,add_sub_add_left_eq_sub]
      exact ih r (by omega) _
    · have hn : (n:ℝ) ≤ q := by exact_mod_cast (not_le.mp h).le
      have ht : ((tests a n (fun x => P x)).card:ℝ) ≤ n := by
        exact_mod_cast (show (tests a n (fun x => P x)).card ≤ n by
          unfold tests;exact (card_filter_le ..).trans_eq (card_range _))
      have hc := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mass_nonneg P)
      have hb := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) (mass_le P)
      rw [count_eq]
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (tests a n (fun x => P x)).card],
        by linarith⟩


end DotsRow
end

end

-- DotsRowCRT
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer

def paired (h : q.Coprime d) (G : ZMod q → Prop) (J : ZMod d → Prop) (x : ZMod (q*d)) :=
  G (ZMod.chineseRemainder h x).1 ∧ J (ZMod.chineseRemainder h x).2

theorem pair_mass (h : q.Coprime d) (G : ZMod q → Prop) (J : ZMod d → Prop) :
    mass (paired h G J) = mass G * mass J := by
  let e := ZMod.chineseRemainder h
  let f : Subtype (paired h G J) ≃ (Subtype G × Subtype J) :=
    { toFun := fun x => (⟨(e x.val).1,x.property.1⟩,⟨(e x.val).2,x.property.2⟩)
      invFun := fun y => ⟨e.symm (y.1.val,y.2.val),by
        change G (e _).1 ∧ J (e _).2
        rw [e.apply_symm_apply]
        exact ⟨y.1.property,y.2.property⟩⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := by
        intro y
        apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> rw [e.apply_symm_apply] }
  unfold mass
  rw [Nat.card_congr f,Nat.card_prod,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem paired_period [NeZero q] [NeZero d] (a : ℤ) (N : ℕ)
    (h : q.Coprime d) (G : ZMod q → Prop) (J : ZMod d → Prop) :
    |count a N (fun x => G x ∧ J x) - (N:ℝ) * (mass G * mass J)| ≤ (q:ℝ)*d := by
  have hd := period a N (paired h G J)
  rw [pair_mass,Nat.cast_mul] at hd
  have he : (fun x : ℤ => paired h G J (x:ZMod (q*d))) = (fun x : ℤ => G x ∧ J x) := by
    funext x
    unfold paired
    rw [map_intCast]
    rfl
  rwa [he] at hd

variable {ι : Type*} [Fintype ι]

def allCRT (p : ι → ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (G : ∀ i, ZMod (p i) → Prop) (x : ZMod (∏ i, p i)) :=
  ∀ i, G i (ZMod.prodEquivPi p hp x i)

theorem all_apply (p : ι → ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (G : ∀ i, ZMod (p i) → Prop) (x : ℤ) :
    allCRT p hp G x ↔ ∀ i, G i x := by
  unfold allCRT
  apply forall_congr'
  intro i
  rw [ZMod.prodEquivPi_apply,map_intCast]

theorem all_mass (p : ι → ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (G : ∀ i, ZMod (p i) → Prop) :
    mass (allCRT p hp G) = ∏ i, mass (G i) := by
  let e := ZMod.prodEquivPi p hp
  let f : Subtype (allCRT p hp G) ≃ (∀ i, Subtype (G i)) :=
    { toFun := fun x i => ⟨e x.val i,x.property i⟩
      invFun := fun y => ⟨e.symm (fun i => (y i).val),by
        intro i
        change G i (e _ i)
        rw [e.apply_symm_apply]
        exact (y i).property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => funext (fun i => Subtype.ext
        (congrFun (e.apply_symm_apply (fun j => (y j).val)) i)) }
  unfold mass
  rw [Nat.card_congr f,Nat.card_pi,prod_div_distrib,Nat.cast_prod,Nat.cast_prod]



end DotsRow
end

end

-- DotsRowSieve
section


noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}

def event (B : ∀ p : P, ZMod (p:ℕ) → Prop) (a : ℤ) (p : P) (x : ℕ) := B p (a+x : ℤ)

theorem joint_eq (G : ZMod q → Prop) (a : ℤ) (N : ℕ)
    (B : ∀ p : P, ZMod (p:ℕ) → Prop) (T : Finset P) :
    intersection (tests a N (fun x => G x)) (event B a) T =
      count a N (fun x => G x ∧ ∀ p ∈ T, B p x) := by
  unfold intersection tests count event
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro x hx
  by_cases hg : G (a+x : ℤ) <;> simp only [hg,ite_true,ite_false,true_and,false_and]
  split_ifs <;> rfl

theorem joint_raw [NeZero q] (G : ZMod q → Prop) (a : ℤ) (N : ℕ)
    (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, q.Coprime p) (T : Finset P) :
    |intersection (tests a N (fun x => G x)) (event B a) T -
      (N:ℝ) * (mass G * ∏ p ∈ T, mass (B p))| ≤ (q:ℝ) * (∏ p ∈ T,(p:ℕ) : ℕ) := by
  let p := fun t : T => (t.val:ℕ)
  let d := ∏ t, p t
  have hp (t) : (p t).Prime := hP _ t.val.property
  have hco : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun he => hij (Subtype.ext (Subtype.ext he)))
  have hd : 0 < d := prod_pos (fun t _ => (hp t).pos)
  let _ : NeZero d := ⟨hd.ne'⟩
  have hqd : q.Coprime d := Nat.Coprime.prod_right (fun t _ => hc _ t.val.property)
  let J := fun t : T => B t.val
  have hj : (fun x : ℤ => G x ∧ allCRT p hco J x) =
      (fun x : ℤ => G x ∧ ∀ t ∈ T, B t x) := by
    funext x
    apply propext
    rw [all_apply]
    exact and_congr_right' ⟨fun h t ht => h ⟨t,ht⟩,fun h t => h _ t.property⟩
  have he : d = ∏ t∈T,(t:ℕ) := subtype_prod T (fun t => (t:ℕ))
  have hm : ∏ t:T, mass (J t) = ∏ t∈T,mass (B t) := subtype_prod T (fun t => mass (B t))
  have hh := paired_period a N hqd G (allCRT p hco J)
  rw [hj,all_mass,hm,he,←joint_eq] at hh
  exact hh

theorem joint_error [NeZero q] (G : ZMod q → Prop) (a : ℤ) (N : ℕ)
    (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, q.Coprime p) (hQ : 0 < Q) (hp : ∀ p ∈ P, p ≤ Q)
    (T : Finset P) (hT : T.card ≤ L) :
    |intersection (tests a N (fun x => G x)) (event B a) T -
       ((tests a N (fun x => G x)).card:ℝ) * ∏ p ∈ T, mass (B p)| ≤
       (q:ℝ)*((Q:ℝ)^L+1) := by
  let m := ∏ p ∈ T, mass (B p)
  have hm : |m| ≤ 1 := by
    have hn : 0 ≤ m := prod_nonneg (fun p _ => mass_nonneg (B p))
    rw [abs_of_nonneg hn]
    refine prod_le_one₀ (fun p _ => mass_nonneg (B p)) ?_
    intro i _
    let _ : NeZero (i:ℕ) := ⟨(hP _ i.property).ne_zero⟩
    exact mass_le (B i)
  have hi := joint_raw G a N B hP hc T
  have ht : ((∏ p ∈ T,(p:ℕ) : ℕ):ℝ) ≤ (Q:ℝ)^L := by
    exact_mod_cast trunc_modulus hQ hp T hT
  have hh := period a N G
  rw [count_eq] at hh
  have hj := mul_le_mul hh hm (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one] at hj
  rw [mul_add,mul_one]
  rw [←mul_assoc (N:ℝ)] at hi
  exact (abs_sub_le _ ((N:ℝ)*mass G*m) _).trans
    (add_le_add (hi.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (by rw [abs_sub_comm,← sub_mul]; exact hj))



end DotsRow
end

end

-- DotsRowDetect
section


noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}

def free (B : ∀ p : P, ZMod (p:ℕ) → Prop) :=
  ∏ p : P, (1 - mass (B p))

def loss (q Q H m : ℕ) (B : ∀ p : P, ZMod (p:ℕ) → Prop) :=
  transferCost P.card m H (∑ p : P, mass (B p)) ((q:ℝ)*((Q:ℝ)^(2*m+1)+1)) + q

theorem free_nonneg (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime) : 0 ≤ free B := by
  refine prod_nonneg ?_
  intro p _
  let _ : NeZero (p:ℕ) := ⟨(hP _ p.property).ne_zero⟩
  exact sub_nonneg.mpr (mass_le (B p))

theorem free_le (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime) : free B ≤ 1 := by
  refine prod_le_one₀ ?_ (fun p _ => sub_le_self _ (mass_nonneg (B p)))
  intro p _
  let _ : NeZero (p:ℕ) := ⟨(hP _ p.property).ne_zero⟩
  exact sub_nonneg.mpr (mass_le (B p))

theorem detect [NeZero q] (G : ZMod q → Prop) (a : ℤ) (hN : N ≤ H)
    (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, q.Coprime p) (hQ : 0 < Q) (hp : ∀ p ∈ P, p ≤ Q) (m : ℕ) :
    |avoid (tests a N (fun x => G x)) (event B a) - ((N:ℝ)*mass G)*free B| ≤
      loss q Q H m B := by
  let Ω := tests a N (fun x => G x)
  have h1 (p : P) : mass (B p) ≤ 1 := by
    let _ : NeZero (p:ℕ) := ⟨(hP _ p.property).ne_zero⟩
    exact mass_le (B p)
  have ha := bonferroni_error Ω (event B a) (fun p => mass (B p)) m
    (fun p => mass_nonneg (B p)) h1
    (show 0 ≤ (q:ℝ)*((Q:ℝ)^(2*m+1)+1) by positivity)
    (fun T hT => joint_error G a N B hP hc hQ hp T hT)
  have hn : (Ω.card:ℝ) ≤ H := by
    exact_mod_cast (show Ω.card ≤ H by
      unfold Ω tests;exact (card_filter_le ..).trans ((card_range _).le.trans hN))
  rw [Fintype.card_coe] at ha
  refine (abs_sub_le _ ((Ω.card:ℝ)*free B) _).trans ?_
  unfold loss
  refine add_le_add (ha.trans ?_) ?_
  · unfold transferCost
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [←sub_mul,abs_mul,abs_of_nonneg (free_nonneg B hP)]
  have hb := period a N G
  rw [count_eq] at hb
  exact (mul_le_of_le_one_right (abs_nonneg _) (free_le B hP)).trans hb


end DotsRow
end

end

-- DotsRowSigned
section


noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}

def masked (f : ZMod q → ℤ) (B : ∀ p : P, ZMod (p:ℕ) → Prop) (x : ℤ) : ℝ :=
  if ∀ p, ¬ B p x then f x else 0

theorem subtract (x : ℤ) (hx : |x| ≤ 1) :
    (x:ℝ) = (if x = 1 then (1:ℝ) else 0) - (if x = -1 then 1 else 0) := by
  have h := abs_le.mp hx
  rcases (show x = 1 ∨ x = 0 ∨ x = -1 by omega) with e|e|e <;> norm_num [e]

theorem decompose (a : ℤ) (N : ℕ) (f : ZMod q → ℤ)
    (hf : ∀ x, |f x| ≤ 1) (B : ∀ p : P, ZMod (p:ℕ) → Prop) :
    (∑ i ∈ range N, masked f B (a+i)) =
      avoid (tests a N (fun x => f x = 1)) (event B a) -
      avoid (tests a N (fun x => f x = -1)) (event B a) := by
  unfold avoid tests event
  rw [sum_filter,sum_filter,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  unfold masked
  by_cases hb : ∀ p, ¬ B p (a+x : ℤ)
  · have hs := subtract _ (hf (a+x : ℤ))
    split_ifs at * <;> first | exact hs | norm_num
  · simp only [hb,ite_false,ite_self,sub_zero]

theorem signed_mass [NeZero q] (f : ZMod q → ℤ) (hf : ∀ x, |f x| ≤ 1) :
    mass (fun x => f x = 1) - mass (fun x => f x = -1) =
       ((∑ x, f x : ℤ):ℝ)/q := by
  have hq := NeZero.pos q
  rw [eq_div_iff (by positivity),mul_comm,mul_sub,←mass_sum,←mass_sum,
    ←sum_sub_distrib,Int.cast_sum]
  refine sum_congr rfl ?_
  intro x _
  have hs := (subtract _ (hf x)).symm
  split_ifs at * <;> exact hs

theorem row_raw [NeZero q] (a : ℤ) (hN : N ≤ H) (f : ZMod q → ℤ)
    (hf : ∀ x, |f x| ≤ 1) (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, q.Coprime p) (hQ : 0 < Q) (hp : ∀ p ∈ P, p ≤ Q) (m : ℕ) :
    |∑ i ∈ range N, masked f B (a+i)| ≤
      (H:ℝ) * (|((∑ x, f x : ℤ):ℝ)|/q) + 2 * loss q Q H m B := by
  have hl := detect (fun x => f x = 1) a hN B hP hc hQ hp m
  have hr := detect (fun x => f x = -1) a hN B hP hc hQ hp m
  have hn : (N:ℝ) ≤ H := by exact_mod_cast hN
  let X := (N:ℝ) * (((∑ x, f x : ℤ):ℝ)/q) * free B
  have hX : |X| ≤ (H:ℝ) * (|((∑ x, f x : ℤ):ℝ)|/q) := by
    unfold X
    rw [abs_mul,abs_of_nonneg (free_nonneg B hP),abs_mul,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    exact (mul_le_of_le_one_right (by positivity) (free_le B hP)).trans
      (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [decompose a N f hf B]
  apply abs_le.mpr
  unfold X at hX
  rw [← signed_mass f hf,mul_sub,sub_mul] at hX
  obtain ⟨h1,h2⟩ := abs_le.mp hl
  obtain ⟨h3,h4⟩ := abs_le.mp hr
  obtain ⟨h5,h6⟩ := abs_le.mp hX
  exact ⟨by linarith only [h1,h4,h5],by linarith only [h2,h3,h6]⟩


end DotsRow
end

end

-- DotsRowBound
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}
open AstraLocal (normalizer)
variable {T : ℕ} {u : ℝ}

theorem mass_exp (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime)
    (hb : ∀ p, Nat.card (Subtype (B p)) ≤ T)
    (hQ : 0 < Q) (hp : ∀ p ∈ P, p ≤ Q) :
    Real.exp (2*∑ p : P, mass (B p)) ≤ ((Q:ℝ)^T)^2 := by
  have hn (p) (h : p ∈ P) := normalizer_one (hP p h).two_le
  have hle : ∏ p ∈ P, normalizer p ≤ (Q:ℝ) := by
    rw [← telescoping Q hQ]
    exact prod_le_prod_of_subset_of_one_le₀
      (fun p h => mem_Icc.mpr ⟨(hP p h).two_le,hp p h⟩)
      (fun p h => zero_le_one.trans (hn p h))
      (fun p h _ => normalizer_one (mem_Icc.mp h).1)
  rw [two_mul,Real.exp_add,←sq]
  refine pow_le_pow_left₀ (Real.exp_pos _).le (le_trans ?_
    (pow_le_pow_left₀ (prod_nonneg (fun p h => zero_le_one.trans (hn p h))) hle T)) _
  rw [Real.exp_sum,←subtype_prod P normalizer,←prod_pow]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
  intro p _
  have h : 1 < (p.val:ℝ) := by exact_mod_cast (hP _ p.property).one_lt
  have he : Real.exp (1/(p.val:ℝ)) ≤ normalizer p := by
    rw [normalizer_eq (hP _ p.property).pos,←one_div (1-1/(p.val:ℝ))]
    exact Real.exp_bound_div_one_sub_of_interval (by positivity)
      ((div_lt_one (by linarith)).mpr h)
  unfold mass
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le he T)
  rw [←Real.exp_nat_mul,mul_one_div]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hb p) (by positivity))

theorem trunc_bound (hQ : 0 < Q) (hq : q ≤ Q)
    (hP : ∀ p ∈ P, p.Prime) (hp : ∀ p ∈ P, p ≤ Q) (L : ℕ) :
    truncCost P.card L * ((q:ℝ)*((Q:ℝ)^L+1)) + q ≤
      3*((Q:ℝ) * truncCost Q L * (((Q^L:ℕ):ℝ))^(0+1)) := by
  have hc : (P.card:ℝ) ≤ Q := by
    have hsub : P ⊆ Icc 1 Q := fun p h => mem_Icc.mpr ⟨(hP p h).pos,hp p h⟩
    exact_mod_cast (show P.card ≤ Q by simpa [Nat.card_Icc] using card_le_card hsub)
  have ha : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hb : (q:ℝ) ≤ Q := by exact_mod_cast hq
  have h1 : (1:ℝ) ≤ (Q:ℝ)^L := one_le_pow₀ ha
  have h2 : truncCost P.card L ≤ truncCost Q L := by unfold truncCost;gcongr
  have h3 : 1 ≤ truncCost Q L := one_le_mul_of_one_le_of_one_le
    (by simp) (one_le_pow₀ (by simp))
  have h4 : (Q:ℝ) ≤ Q * truncCost Q L * ((Q:ℝ)^L) := by
    exact (le_mul_of_one_le_right (by positivity) h3).trans (le_mul_of_one_le_right (by unfold truncCost;positivity) h1)
  have h5 : (q:ℝ)*((Q:ℝ)^L+1) ≤ (Q:ℝ)*(2*((Q:ℝ)^L)) :=
    mul_le_mul hb (by linarith only [h1]) (by positivity) (by positivity)
  rw [Nat.cast_pow,pow_one]
  have h6 := mul_le_mul h2 h5 (by positivity) (show 0 ≤ truncCost Q L by unfold truncCost;positivity)
  linarith only [h6,hb,h4]

theorem loss_scaled (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime)
    (hb : ∀ p, Nat.card (Subtype (B p)) ≤ T)
    (hQ : 0 < Q) (hq : q ≤ Q) (hp : ∀ p ∈ P, p ≤ Q)
    (hu : budget 0 1 ≤ u) (hu' : 3*(T:ℝ)+1 ≤ u) (hz : (Q:ℝ) ≤ Real.exp u)
    (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    loss q Q H (order u) B ≤ 4*(H:ℝ)/Real.exp u := by
  have h1 := trunc_bound hQ hq hP hp (depth u)
  have h2 := empirical_budget hu hz hH
  rw [pow_one (Q:ℝ)] at h2
  have h3 := tail_budget hu' hz
  have h4 := mass_exp B hP hb hQ hp
  have h5 := div_le_div_of_nonneg_right h4 (show 0 ≤ (2:ℝ)^depth u by positivity)
  have h6 : (1:ℝ) ≤ (Q:ℝ)^T := one_le_pow₀ (show (1:ℝ) ≤ Q by exact_mod_cast hQ)
  have h7 := h5.trans (le_mul_of_one_le_left (by positivity) h6)
  have h8 := (mul_le_mul_of_nonneg_right h7 (Real.exp_pos u).le).trans h3
  have h9 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α:=ℝ) H)
  have h10 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  unfold loss transferCost
  rw [le_div_iff₀ (Real.exp_pos _)]
  unfold depth at *
  linarith only [h10,h2,h9]


end DotsRow
end

end

-- DotsRowFiber
section


noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraMean.Lattice AstraMean.Cube DotsStepanov

theorem int_range (a b : ℤ) (f : ℤ → ℝ) :
    ∑ x ∈ Icc a b, f x = ∑ i ∈ range (b-a+1).toNat, f (a+i) := by
  refine sum_bij' (fun x _ => (x-a).toNat) (fun i _ => a+i) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_range]; rw [mem_Icc] at hx;omega
  · intro i hi
    rw [mem_Icc];rw [mem_range] at hi;omega
  · intro x hx
    rw [mem_Icc] at hx;omega
  · intro i hi
    omega
  · intro x hx
    rw [mem_Icc] at hx
    congr 1
    omega

theorem point_mass [NeZero q] (v : ZMod q) : mass (fun x => x=v) = 1/(q:ℝ) := by
  unfold mass
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have h : univ.filter (fun x : ZMod q => x=v) = {v} := by ext x;simp
  rw [h,card_singleton,Nat.cast_one]

def rowCoord (H : ℕ) (v : ZMod q) := (AstraMean.short (2*H)).filter (fun x : ℤ => (x:ZMod q) = v)

theorem rowCoord_count (H : ℕ) (v : ZMod q) :
    ((rowCoord H v).card:ℝ) =
      count (-((2*H:ℕ):ℤ)) (4*H+1) (fun x => (x:ZMod q) = v) := by
  have he : ((((2*H:ℕ):ℤ) - (-((2*H:ℕ):ℤ))+1):ℤ).toNat = 4*H+1 := by omega
  have hi := int_range (-((2*H:ℕ):ℤ)) ((2*H:ℕ):ℤ) (fun x =>
    if (x:ZMod q) = v then (1:ℝ) else 0)
  rw [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hi
  unfold rowCoord AstraMean.short count
  rw [hi]
  refine sum_congr rfl ?_
  intro i _
  split_ifs <;> rfl

theorem rowCoord_bound [NeZero q] (hq : q^2 ≤ H) (v : ZMod q) :
    ((rowCoord H v).card:ℝ) ≤ 6*H/q := by
  have hq0 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hq1 : (q:ℝ)^2 ≤ H := by exact_mod_cast hq
  rw [rowCoord_count]
  have ht := (abs_le.mp (period (-((2*H:ℕ):ℤ)) (4*H+1) (fun x : ZMod q => x=v))).2
  rw [point_mass,mul_one_div] at ht
  push_cast at ht
  have he : (0:ℝ) < (q:ℝ) := by linarith
  refine (sub_le_iff_le_add.mp ht).trans ?_
  rw [le_div_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne']
  nlinarith

def fiber (H : ℕ) (v : Shift q k) :=
  (directions k (2*H)).filter (fun h => (fun i => (h i : ZMod q)) = v)

theorem fiber_eq (H : ℕ) (v : Shift q k) :
    fiber H v = Fintype.piFinset (fun i => rowCoord H (v i)) := by
  ext h
  simp only [fiber,directions,rowCoord,mem_filter,Fintype.mem_piFinset,funext_iff]
  simp only [forall_and]

theorem fiber_bound [NeZero q] (hq : q^2 ≤ H) (v : Shift q k) :
    ((fiber H v).card:ℝ) ≤ (6*H/q:ℝ)^k := by
  rw [fiber_eq,Fintype.card_piFinset,Nat.cast_prod]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (rowCoord H (v i)).card)
      (fun i _ => rowCoord_bound hq (v i)))


theorem count_directions [NeZero q] (hq : q^2 ≤ H)
    (g : Shift q k → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∑ h ∈ directions k (2*H), g (fun i => (h i:ZMod q)) ≤
      (6*H/q:ℝ)^k * ∑ v : Shift q k, g v := by
  let π : (Fin k → ℤ) → Shift q k := fun h i => (h i:ZMod q)
  rw [← Finset.sum_fiberwise _ π,mul_sum]
  refine sum_le_sum ?_
  intro v _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fiber_bound hq v) (hg v))
  rw [←nsmul_eq_mul,←sum_const]
  exact le_of_eq (sum_congr rfl (fun h hh => congrArg g (mem_filter.mp hh).2))



end DotsRow
end

end

-- DotsAPPair
section




noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}
open AstraLocal (normalizer)
variable {T : ℕ} {u : ℝ}

theorem trunc_pair (hQ : 0 < Q) (hq : q ≤ Q^2)
    (hP : ∀ p ∈ P, p.Prime) (hp : ∀ p ∈ P, p ≤ Q) (L : ℕ) :
    truncCost P.card L * ((q:ℝ)*((Q:ℝ)^L+1)) + q ≤
      3*((Q:ℝ)^2 * truncCost Q L * (((Q^L:ℕ):ℝ))^(0+1)) := by
  have hc : (P.card:ℝ) ≤ Q := by
    have hsub : P ⊆ Icc 1 Q := fun p h => mem_Icc.mpr ⟨(hP p h).pos,hp p h⟩
    exact_mod_cast (show P.card ≤ Q by simpa [Nat.card_Icc] using card_le_card hsub)
  have ha : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hb : (q:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast hq
  have h1 : (1:ℝ) ≤ (Q:ℝ)^L := one_le_pow₀ ha
  have h2 : truncCost P.card L ≤ truncCost Q L := by unfold truncCost;gcongr
  have h3 : 1 ≤ truncCost Q L := one_le_mul_of_one_le_of_one_le
    (by simp) (one_le_pow₀ (by simp))
  have h4 : (Q:ℝ)^2 ≤ (Q:ℝ)^2 * truncCost Q L * ((Q:ℝ)^L) := by
    exact (le_mul_of_one_le_right (by positivity) h3).trans (le_mul_of_one_le_right (by unfold truncCost;positivity) h1)
  have h5 : (q:ℝ)*((Q:ℝ)^L+1) ≤ (Q:ℝ)^2*(2*((Q:ℝ)^L)) :=
    mul_le_mul hb (by linarith only [h1]) (by positivity) (by positivity)
  rw [Nat.cast_pow,pow_one]
  have h6 := mul_le_mul h2 h5 (by positivity) (show 0 ≤ truncCost Q L by unfold truncCost;positivity)
  linarith only [h6,hb,h4]

theorem loss_pair (B : ∀ p : P, ZMod (p:ℕ) → Prop) (hP : ∀ p ∈ P, p.Prime)
    (hb : ∀ p, Nat.card (Subtype (B p)) ≤ T)
    (hQ : 0 < Q) (hq : q ≤ Q^2) (hp : ∀ p ∈ P, p ≤ Q)
    (hu : budget 0 2 ≤ u) (hu' : 3*(T:ℝ)+1 ≤ u) (hz : (Q:ℝ) ≤ Real.exp u)
    (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    loss q Q H (order u) B ≤ 4*(H:ℝ)/Real.exp u := by
  have h1 := trunc_pair hQ hq hP hp (depth u)
  have h2 := empirical_budget hu hz hH
  have h3 := tail_budget hu' hz
  have h4 := mass_exp B hP hb hQ hp
  have h5 := div_le_div_of_nonneg_right h4 (show 0 ≤ (2:ℝ)^depth u by positivity)
  have h6 : (1:ℝ) ≤ (Q:ℝ)^T := one_le_pow₀ (show (1:ℝ) ≤ Q by exact_mod_cast hQ)
  have h7 := h5.trans (le_mul_of_one_le_left (by positivity) h6)
  have h8 := (mul_le_mul_of_nonneg_right h7 (Real.exp_pos u).le).trans h3
  have h9 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α:=ℝ) H)
  have h10 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  unfold loss transferCost
  rw [le_div_iff₀ (Real.exp_pos _)]
  unfold depth at *
  linarith only [h10,h2,h9]


def flags0 (P : Finset ℕ) (p : P) (x : ZMod p.val) : Prop := x = 0

theorem flags0_cost (hP : ∀ p ∈ P, p.Prime)
    (hQ : 0 < Q) (hq : q ≤ Q^2) (hp : ∀ p ∈ P, p ≤ Q)
    (hu : budget 0 2 ≤ u) (hz : (Q:ℝ) ≤ Real.exp u)
    (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    loss q Q H (order u) (flags0 P) ≤ 4*(H:ℝ)/Real.exp u := by
  refine loss_pair (T:=1) _ hP ?_ hQ hq hp hu ?_ hz hH
  · intro p
    let _ : NeZero (p:ℕ) := ⟨(hP _ p.property).ne_zero⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have h : univ.filter (flags0 P p) = {0} := by ext x;simp [flags0]
    rw [h,card_singleton]
  · unfold budget at hu
    norm_num at *
    linarith


end DotsRow
end

end

-- DotsRowMask
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}
open DotsStepanov AstraLocal
abbrev Dir (k : ℕ) := Fin k → ℤ

def reduce (q : ℕ) (h : Dir k) : Shift q k := fun i => (h i:ZMod q)

def alarm (h : Dir k) (p : ℕ) (x : ZMod p) : Prop :=
  ∃ S : Finset (Fin k), x + ∑ i ∈ S, (h i:ZMod p) = 0

def usable (P : Finset ℕ) (q : ℕ) := P.filter (fun p => q.Coprime p)

def flags (P : Finset ℕ) (q : ℕ) (h : Dir k) (p : usable P q) := alarm h p.val

def base (P : Finset ℕ) := ∏ p ∈ P, normalizer p

theorem alarm_card (h : Dir k) (p : ℕ) [NeZero p] :
    Nat.card (Subtype (alarm h p)) ≤ 2^k := by
  let f : Finset (Fin k) → ZMod p := fun S => -∑ i ∈ S, (h i : ZMod p)
  have hs : (univ.filter (alarm h p)) ⊆ univ.image f := by
    intro x hx
    obtain ⟨S,hS⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨S,mem_univ _,(eq_neg_iff_add_eq_zero.mpr hS).symm⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact (card_le_card hs).trans (card_image_le.trans_eq (by simp))

theorem vanish {p : ℕ} (hp : p.Prime) (ht : ¬q.Coprime p)
    (χ : DirichletCharacter ℤ q) {x : ℤ} (hx : (p:ℤ) ∣ x) : χ (x:ZMod q) = 0 := by
  have hd : p ∣ q := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd] at ht
    exact not_not.mp ht
  let _ : Fact p.Prime := ⟨hp⟩
  apply χ.map_nonunit
  intro hu
  have hs := hu.map (ZMod.castHom hd (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx] at hs
  exact not_isUnit_zero hs

theorem block_le (χ : DirichletCharacter ℤ q) (h : Shift q k) (x : ZMod q) :
    |block χ h x| ≤ 1 := by
  unfold block
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => signed_le _ _)

theorem block_eq (χ : DirichletCharacter ℤ q) (h : Dir k) (x : ℤ) :
    block χ (reduce q h) x =
      ∏ S : Finset (Fin k), χ ((x+∑ i∈S,h i:ℤ):ZMod q) := by
  simp only [block,reduce,Int.cast_add,Int.cast_sum]

theorem alarm_iff (h : Dir k) (p : ℕ) (x : ℤ) :
    alarm h p x ↔ ∃ S : Finset (Fin k), (p:ℤ) ∣ (x+∑ i∈S,h i) := by
  unfold alarm
  apply exists_congr
  intro S
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_sum]

theorem cramer_zero {p : ℕ} (hp : p ∈ P) {x : ℤ} (hx : (p:ℤ) ∣ x) : cramer P x = 0 :=
  prod_eq_zero hp (if_pos hx)

theorem mask_eq (χ : DirichletCharacter ℤ q) (h : Dir k) (x : ℤ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ S : Finset (Fin k), cramer P (x+∑ i∈S,h i)) *
      (block χ (reduce q h) x:ℝ) =
    base P ^ (2^k) * masked (block χ (reduce q h)) (flags P q h) x := by
  unfold masked
  by_cases hb : ∀ p : usable P q, ¬ flags P q h p x
  · rw [if_pos hb]
    by_cases hu : ∀ p ∈ P, ¬alarm h p x
    · have he (S : Finset (Fin k)) : cramer P (x+∑ i∈S,h i) = base P := by
        refine prod_congr rfl ?_
        intro p hp
        exact if_neg (fun hd => hu p hp ((alarm_iff h p x).mpr ⟨S,hd⟩))
      simp only [he,prod_const,card_univ,Fintype.card_finset,Fintype.card_fin]
    push Not at hu
    obtain ⟨p,hp,he⟩ := hu
    have ht : ¬q.Coprime p := fun hc => hb ⟨p,mem_filter.mpr ⟨hp,hc⟩⟩ he
    obtain ⟨S,hs⟩ := (alarm_iff h p x).mp he
    have hz : block χ (reduce q h) x = 0 := by
      rw [block_eq]
      exact prod_eq_zero (mem_univ S) (vanish (hP p hp) ht χ hs)
    rw [hz,Int.cast_zero,mul_zero,mul_zero]
  · rw [if_neg hb,mul_zero]
    obtain ⟨p,hp⟩ := not_forall.mp hb
    obtain ⟨S,hS⟩ := (alarm_iff h p.val x).mp (not_not.mp hp)
    rw [prod_eq_zero (mem_univ S) (cramer_zero (mem_filter.mp p.property).1 hS),zero_mul]



end DotsRow
end

end

-- DotsAPMass
section




noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

theorem free0 (hP : ∀ p ∈ P, p.Prime) : free (flags0 P) = (base P)⁻¹ := by
  unfold base free
  rw [←subtype_prod P normalizer,←prod_inv_distrib]
  refine prod_congr rfl fun p _ => ?_
  let _ : NeZero (p:ℕ) := ⟨(hP _ p.property).ne_zero⟩
  rw [normalizer_eq (hP _ p.property).pos,inv_inv]
  exact congrArg (fun x : ℝ => 1-x) (point_mass (q:=p.val) 0)

theorem euler0 (q : ℕ) [NeZero q] : base q.primeFactors = (q:ℝ)/q.totient := by
  have he : (q.totient:ℝ) = (q:ℝ) * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa using h
  have hh : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [he,div_mul_eq_div_div,div_self hh.ne',one_div,←prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [normalizer_eq (Nat.pos_of_mem_primeFactors hp),one_div]

theorem conditioned (hP : ∀ p ∈ P, p.Prime) [NeZero q] (hs : q.primeFactors ⊆ P) :
    base P * free (flags0 (usable P q)) = (q:ℝ)/q.totient := by
  have hu (p) (ht : p ∈ usable P q) := hP p (mem_filter.mp ht).1
  have hn : 0 < base (usable P q) :=
    prod_pos (fun p h => zero_lt_one.trans_le (normalizer_one (hu p h).two_le))
  have he : usable P q = P \ q.primeFactors := by
    ext p
    rw [usable,mem_filter,Finset.mem_sdiff]
    exact and_congr_right (fun hp => by
      rw [Nat.mem_primeFactors,Nat.coprime_comm,(hP p hp).coprime_iff_not_dvd]
      simp [hP p hp,NeZero.ne q])
  rw [free0 hu,←euler0 q,←div_eq_mul_inv,div_eq_iff hn.ne',mul_comm,he]
  exact (prod_sdiff hs).symm


end DotsRow
end

end

-- DotsRowAbel
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow

/-- Positive decreasing weights with unit cap cost no variation factor
when combined with a uniform estimate for every initial segment. -/
theorem abel {N : ℕ} (f g : ℕ → ℝ) {E : ℝ}
    (h : ∀ n ≤ N, |∑ i ∈ range n, f i| ≤ E)
    (hp : 0 ≤ g N) (ht : g 0 ≤ 1) (ha : Antitone g) :
    |∑ i ∈ range N, f i * g i| ≤ E := by
  have h0 := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  have aux (n : ℕ) (hn : n ≤ N) :
      |(∑ i ∈ range n, f i * g i) - (∑ i ∈ range n, f i) * g n| ≤ E*(g 0-g n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (∑ i ∈ range (n+1), f i * g i) - (∑ i ∈ range (n+1), f i) * g (n+1) =
          ((∑ i ∈ range n, f i * g i) - (∑ i ∈ range n, f i)*g n) +
            (∑ i ∈ range (n+1), f i)*(g n-g (n+1)) := by
        rw [sum_range_succ,sum_range_succ]
        ring
      rw [he]
      have hp' : 0 ≤ g n - g (n+1) := sub_nonneg.mpr (ha (Nat.le_succ _))
      refine (abs_add_le ..).trans ((add_le_add (ih (by omega)) ?_).trans
        (show E*(g 0-g n)+ E*(g n-g (n+1)) ≤ _ by right;ring))
      rw [abs_mul,abs_of_nonneg hp']
      exact mul_le_mul_of_nonneg_right (h _ hn) hp'
  have hb := abs_sub_le (∑ i ∈ range N, f i*g i) ((∑ i ∈ range N,f i)*g N) 0
  rw [sub_zero,sub_zero,abs_mul _ (g N),abs_of_nonneg hp] at hb
  refine hb.trans ((add_le_add (aux N le_rfl) (mul_le_mul_of_nonneg_right (h N le_rfl) hp)).trans ?_)
  linarith only [mul_le_of_le_one_right h0 ht]


end DotsRow
end

end

-- DotsAPSigned
section



noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

def regular (P : Finset ℕ) (f : ZMod q → ℤ) : Prop :=
  (∀ v, |f v| ≤ 1) ∧
  ∀ x : ℤ, ∀ p ∈ P, ¬q.Coprime p → (p:ℤ) ∣ x → f x = 0

def localMean [NeZero q] (P : Finset ℕ) (f : ZMod q → ℤ) :=
  base P * free (flags0 (usable P q)) * (((∑ v, f v : ℤ):ℝ)/q)

theorem unramified (f : ZMod q → ℤ) (hf : regular P f) (x : ℤ) :
    cramer P x * (f x:ℝ) = base P * masked f (flags0 (usable P q)) x := by
  unfold masked
  by_cases hb : ∀ p : usable P q, ¬ flags0 _ p x
  · rw [ite_eq_left hb]
    by_cases hg : ∀ p ∈ P, ¬(p:ℤ) ∣ x
    · have he : cramer P x = base P :=
        prod_congr rfl (fun p hp => ite_eq_right (hg p hp))
      rw [he]
    push Not at hg
    obtain ⟨p,hp,he⟩ := hg
    have ht : ¬q.Coprime p := fun hc => hb ⟨p,mem_filter.mpr ⟨hp,hc⟩⟩
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr he)
    rw [hf.2 x p hp ht he,Int.cast_zero,mul_zero,mul_zero]
  · rw [ite_eq_right hb,mul_zero]
    obtain ⟨p,hp⟩ := not_forall.mp hb
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd x p.val).mp (not_not.mp hp)
    rw [cramer_zero (mem_filter.mp p.property).1 hh,zero_mul]

theorem signedLocal [NeZero q] (a : ℤ) (hN : N ≤ H) (f : ZMod q → ℤ)
    (hf : regular P f) (hP : ∀ p ∈ P, p.Prime)
    (hQ : 0 < Q) (hq : q ≤ Q^2) (hp : ∀ p ∈ P, p ≤ Q)
    (hu : budget 0 2 ≤ u) (hz : (Q:ℝ) ≤ Real.exp u)
    (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    |∑ i ∈ range N, (cramer P (a+i) * (f (a+i : ℤ):ℝ) - localMean P f)| ≤
      base P * (8*(H:ℝ)/Real.exp u) := by
  have hb : 0 ≤ base P :=
    prod_nonneg (fun p h => zero_le_one.trans (normalizer_one (hP p h).two_le))
  have hP' (p) (ht : p ∈ usable P q) : p.Prime := hP p (mem_filter.mp ht).1
  have hc (p) (ht : p ∈ usable P q) : q.Coprime p := (mem_filter.mp ht).2
  have hp' (p) (ht : p ∈ usable P q) : p ≤ Q := hp p (mem_filter.mp ht).1
  let B := flags0 (usable P q)
  have hp1 := detect (fun x => f x = 1) a hN B hP' hc hQ hp' (order u)
  have hm1 := detect (fun x => f x = -1) a hN B hP' hc hQ hp' (order u)
  have hs := flags0_cost hP' hQ hq hp' hu hz hH
  have had : |(∑ i ∈ range N, masked f B (a+i)) -
       (N:ℝ)*free B * (((∑ v, f v : ℤ):ℝ)/q)| ≤ 8*(H:ℝ)/Real.exp u := by
    rw [decompose a N f hf.1 B,←signed_mass f hf.1]
    obtain ⟨h1,h2⟩ := abs_le.mp hp1
    obtain ⟨h3,h4⟩ := abs_le.mp hm1
    change loss q Q H (order u) B ≤ _ at hs
    rw [show 8*(H:ℝ)/Real.exp u = 2*(4*(H:ℝ)/Real.exp u) by ring,mul_sub]
    exact abs_le.mpr ⟨by linarith only [h1,h4,hs],by linarith only [h2,h3,hs]⟩
  simp_rw [unramified f hf,localMean]
  rw [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
  convert mul_le_mul_of_nonneg_left had hb using 1
  rw [←abs_of_nonneg hb,←abs_mul]
  congr 1
  simp only [abs_of_nonneg hb]
  unfold B
  ring


end DotsRow
end

end

-- DotsStepanovSaving
section



noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsStepanov
variable {a b q d p k : ℕ}

def reserve (k : ℕ) := (8+((budget k)^2).toNat).factorial

/-- The gcd is a multiplicative ledger for all small local factors, so that
no divisor-counting loss or unproved lower bound on the largest factor enters. -/
def Saving [NeZero q] (χ : DirichletCharacter ℤ q) (k : ℕ) : Prop :=
  total χ k ^ 4 * q ≤ ((reserve k).gcd q:ℤ) * ((q:ℤ)^(k+1))^4

theorem reserve_dvd [NeZero q] (h : q ≤ 8+((budget k)^2).toNat)
    (χ : DirichletCharacter ℤ q) : Saving χ k := by
  have hd : q ∣ reserve k := Nat.dvd_factorial (NeZero.pos q) h
  unfold Saving
  rw [Nat.gcd_eq_right hd,mul_comm (q:ℤ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (total_nonneg χ k) (total_trivial χ k) 4)
    (Int.natCast_nonneg _)

theorem reserve_prime (p k : ℕ) [Fact p.Prime] :
    Saving (quadraticChar (ZMod p)) k := by
  by_cases h : p ∣ reserve k
  · unfold Saving
    rw [Nat.gcd_eq_right h,mul_comm (p:ℤ)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (total_nonneg _ k) (total_trivial _ k) 4)
      (Int.natCast_nonneg _)
  have hp := (Fact.out : p.Prime).pos
  have hb : 8+((budget k)^2).toNat < p :=
    lt_of_not_ge (fun h1 => h (Nat.dvd_factorial hp h1))
  have hc : budget k ^ 2 ≤ (p:ℤ) := by omega
  have hg : (1:ℤ) ≤ (reserve k).gcd p :=
    Int.ofNat_le.mpr (Nat.gcd_pos_of_pos_right _ hp)
  have hs : total (quadraticChar (ZMod p)) k ^ 2 * p ≤ budget k * ((p:ℤ)^(k+1))^2 :=
    local_absolute p k
  have he := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at he
  unfold Saving
  refine le_of_mul_le_mul_right ?_ (show (0:ℤ)<p by positivity)
  calc
    _ = total (quadraticChar (ZMod p)) k ^ 4 * (p:ℤ)^2 := by ring
    _ ≤ budget k ^ 2 * ((p:ℤ)^(k+1))^4 := he
    _ ≤ (p:ℤ) * ((p:ℤ)^(k+1))^4 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right hg (show 0 ≤ (p:ℤ) * ((p:ℤ)^(k+1))^4 by positivity)
      linarith only [h']

theorem reserve_mul [NeZero a] [NeZero b] (c : a.Coprime b)
    {χ : DirichletCharacter ℤ (a*b)}
    (ha : Saving (first c χ) k) (hb : Saving (second c χ) k) : Saving χ k := by
  unfold Saving at *
  rw [total_split c,Nat.Coprime.gcd_mul _ c,Nat.cast_mul,Nat.cast_mul]
  rw [mul_pow,mul_pow (a:ℤ),mul_pow]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (((reserve k).gcd a):ℤ)]
  exact mul_le_mul ha hb (by positivity) (by positivity)

theorem saving (q k : ℕ) [NeZero q] (χ : DirichletCharacter ℤ q) (hχ : Exact χ) :
    Saving χ k := by
  have aux : ∀ m : ℕ, ∀ [NeZero m] (ψ : DirichletCharacter ℤ m), Exact ψ → Saving ψ k := by
    intro m
    refine Nat.strong_induction_on (motive := fun a => ∀ [NeZero a] (ψ : DirichletCharacter ℤ a), Exact ψ → Saving ψ k) m ?_
    intro q ih hz χ hχ
    by_cases odd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ q
    · obtain ⟨p,hp,hne,b,rfl⟩ := odd
      have hz' := NeZero.pos (p*b)
      let _ : Fact p.Prime := ⟨hp⟩
      let _ : NeZero b := ⟨by rintro rfl;simp at hz'⟩
      have hl : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos b)
      have hc := odd_simple hp hne hχ
      refine reserve_mul hc ?_ (ih b hl _ (second_exact hc hχ))
      rw [legendre hne _ (first_nontrivial hp.one_lt hc hχ)]
      exact reserve_prime p k
    · have he : q ≤ 8 := le_of_not_gt (odd ∘ odd_factor hχ)
      exact reserve_dvd (k:=k) (by omega) χ
  exact aux q χ hχ

/-- Uniform bound on the *absolute* complete-row mean of any primitive
real character. The factor depends on order only, not on any prime divisor. -/
theorem conductor_bound [NeZero q] {χ : DirichletCharacter ℤ q}
    (hχ : Exact χ) (k : ℕ) :
    total χ k ^ 4 * q ≤ (reserve k:ℤ) * ((q:ℤ)^(k+1))^4 := by
  refine (saving q k χ hχ).trans ?_
  have hg : (reserve k).gcd q ≤ reserve k := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.gcd_dvd_left ..)
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hg) (by positivity)



end DotsStepanov

end

end

-- DotsStepanovComplex
section




noncomputable section
open Finset Filter DotsStepanov
open scoped Classical BigOperators
namespace DotsPrimeProfile.RealZero
variable (z : RealZero)

attribute [local instance] RealZero.hq

def value (x : ZMod z.q) : ℤ := if z.chi x = 1 then 1 else if z.chi x = 0 then 0 else -1

theorem cast_value (x : ZMod z.q) : (value z x : ℂ) = z.chi x := by
  by_cases hx : IsUnit x
  · have hu : ‖z.chi x‖ = 1 := z.chi.unit_norm_eq_one hx.unit
    have hr : ((z.chi x).re:ℂ) = z.chi x := by
      apply Complex.ext <;> simp [z.real]
    rw [←hr,Complex.norm_real,Real.norm_eq_abs] at hu
    rcases eq_or_eq_neg_of_abs_eq hu with hh|hh
    · rw [hh,Complex.ofReal_one] at hr
      simp [value,←hr]
    · rw [hh,Complex.ofReal_neg,Complex.ofReal_one] at hr
      simp [value,←hr]
      exact Eq.symm
  simp [value,z.chi.map_nonunit hx]

def integralChar : DirichletCharacter ℤ z.q where
  toFun := value z
  map_one' := by
    apply Int.cast_injective (α:=ℂ)
    rw [cast_value,map_one,Int.cast_one]
  map_mul' x y := by
    apply Int.cast_injective (α:=ℂ)
    rw [cast_value,map_mul,Int.cast_mul,cast_value,cast_value]
  map_nonunit' x hx := by
    apply Int.cast_injective (α:=ℂ)
    rw [cast_value,z.chi.map_nonunit hx,Int.cast_zero]

theorem cast_integral (x : ZMod z.q) : (integralChar z x:ℂ) = z.chi x := cast_value _ _

theorem integral_real (x : ZMod z.q) : (integralChar z x:ℝ) = (z.chi x).re := by
  rw [← cast_integral]
  simp

theorem integral_exact : Exact (integralChar z) := by
  intro d hd hdq
  by_contra! hb
  have h : z.chi.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdq).mpr
    intro x hx
    rw [MonoidHom.mem_ker,Units.ext_iff, MulChar.coe_toUnitHom,Units.val_one]
    rw [← cast_integral, hb _ x.isUnit, Int.cast_one]
    rw [MonoidHom.mem_ker,Units.ext_iff,Units.val_one] at hx
    exact hx
  have hh : z.chi.conductor ∣ d := z.chi.conductor_dvd_of_mem_conductorSet h
  have hχ : z.chi.conductor = z.q := z.primitive
  rw [hχ] at hh
  have hd0 := Nat.pos_of_dvd_of_pos hdq (NeZero.pos z.q)
  exact hd.not_ge (Nat.le_of_dvd hd0 hh)

theorem real_conductor_power (k : ℕ) :
    ((total (integralChar z) k : ℝ)/(z.q:ℝ)^(k+1))^4 * z.q ≤ (reserve k:ℝ) := by
  have hq := NeZero.pos z.q
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast conductor_bound (integral_exact z) k

theorem real_conductor (k : ℕ) :
    (total (integralChar z) k : ℝ)/(z.q:ℝ)^(k+1) ≤
     (reserve k:ℝ) ^ (1/4:ℝ) * (z.q:ℝ) ^ (-(1/4:ℝ)) := by
  have hq : 0 < (z.q:ℝ) := by exact_mod_cast NeZero.pos z.q
  have hr : 0 ≤ (reserve k:ℝ) := by positivity
  have hn : 0 ≤ (total (integralChar z) k:ℝ) := by exact_mod_cast total_nonneg _ k
  rw [Real.rpow_neg hq.le, ←div_eq_mul_inv, ←Real.div_rpow hr hq.le]
  have hp := (le_div_iff₀ hq).mpr (real_conductor_power z k)
  have ht := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/4)
  rw [←Real.rpow_natCast_mul (by positivity)] at ht
  norm_num at ht
  exact ht



end DotsPrimeProfile.RealZero
end

end

-- DotsAPOrthogonal
section


noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open DirichletCharacter DotsPrimeProfile
variable {P : Finset ℕ}
variable {u : ℝ}

attribute [local instance] RealZero.hq

def AProw (z : RealZero) (a : ZMod d) (v : ZMod (z.q*d)) : ℤ :=
  if ZMod.castHom (d.dvd_mul_left z.q) (ZMod d) v = a then
     z.integralChar (ZMod.castHom (z.q.dvd_mul_right d) (ZMod z.q) v) else 0

theorem AProw_int (z : RealZero) (a : ZMod d) (n : ℤ) :
    AProw z a n = if (n:ZMod d) = a then z.integralChar n else 0 := by
  simp [AProw]

/-- A primitive character has zero mean on every reduced progression
unless its conductor divides the step. This includes non-coprime steps. -/
theorem primitive_kernel (z : RealZero) [NeZero d] (hn : ¬z.q ∣ d) :
    ∃ y : (ZMod (z.q*d))ˣ,
       ZMod.castHom (d.dvd_mul_left z.q) (ZMod d) (y : ZMod (z.q*d)) = 1 ∧
       z.integralChar (ZMod.castHom (z.q.dvd_mul_right d) (ZMod z.q) (y : ZMod (z.q*d))) ≠ 1 := by
  by_contra! h
  let X := changeLevel (z.q.dvd_mul_right d) z.chi
  have he : X.FactorsThrough d := by
    apply (factorsThrough_iff_ker_unitsMap (d.dvd_mul_left z.q)).mpr
    intro y hy
    rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one]
    rw [MonoidHom.mem_ker,Units.ext_iff,Units.val_one] at hy
    change ZMod.castHom (d.dvd_mul_left z.q) (ZMod d) (y : ZMod (z.q*d)) = 1 at hy
    unfold X
    rw [changeLevel_eq_cast_of_dvd,←z.cast_integral]
    exact Eq.trans (congrArg (fun v : ℤ => (v:ℂ)) (h y hy)) Int.cast_one
  apply hn
  have hr : X.conductor ∣ d := X.conductor_dvd_of_mem_conductorSet he
  unfold X at hr
  rw [conductor_changeLevel,show z.chi.conductor = z.q from z.primitive] at hr
  exact hr

theorem AProw_zero (z : RealZero) [NeZero d] (hn : ¬z.q ∣ d) (a : ZMod d) :
    ∑ v, AProw z a v = 0 := by
  obtain ⟨y,hd,hy⟩ := primitive_kernel z hn
  let c := z.integralChar (ZMod.castHom (z.q.dvd_mul_right d) (ZMod z.q) (y : ZMod (z.q*d)))
  have hc : c ≠ 1 := hy
  have he : c * ∑ v, AProw z a v = ∑ v, AProw z a v := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (y.mulLeft) (AProw z a))
    refine Finset.sum_congr rfl ?_
    intro v _
    change c * AProw z a v = AProw z a (y.val * v)
    simp only [AProw,map_mul,hd,one_mul]
    split <;> simp [c]
  exact (mul_left_eq_self₀.mp he).resolve_left hc


end DotsRow
end

end

-- DotsAPPoint
section



noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

def point (a : ZMod d) (c : ℤ) (v : ZMod d) := if v = a then c else 0

theorem point_regular (hP : ∀ p ∈ P, p.Prime) {a : ZMod d} (ha : IsUnit a)
    {c : ℤ} (hc : |c| ≤ 1) : regular P (point a c) := by
  refine ⟨fun v => ?_,fun x p hp hd hx => ?_⟩
  · unfold point
    split
    · exact hc
    · norm_num
  have hpd : p ∣ d := by
    rwa [Nat.coprime_comm,(hP p hp).coprime_iff_not_dvd,not_not] at hd
  have _ : Fact p.Prime := ⟨hP p hp⟩
  refine ite_eq_right (fun he => ?_)
  have hu := ha.map (ZMod.castHom hpd (ZMod p))
  rw [←he,map_intCast,(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx] at hu
  exact not_isUnit_zero hu

theorem point_mean [NeZero d] (hP : ∀ p ∈ P, p.Prime)
    (hs : d.primeFactors ⊆ P) (a : ZMod d) (c : ℤ) :
    localMean P (point a c) = (c:ℝ)/d.totient := by
  have h0 : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  unfold localMean
  rw [conditioned hP hs, show ∑ v, point a c v = c by simp [point]]
  field_simp

theorem AP_regular [NeZero d] {a : ZMod d} (ha : IsUnit a)
    (hP : ∀ p ∈ P, p.Prime) (z : DotsPrimeProfile.RealZero) :
    regular P (AProw z a) := by
  refine ⟨?_,?_⟩
  · intro v
    unfold AProw
    split
    · exact DotsStepanov.signed_le _ _
    · norm_num
  intro x p hp hq hx
  rw [AProw_int]
  by_cases hd : d.Coprime p
  · rw [Nat.coprime_mul_iff_left] at hq
    have hz := vanish (hP p hp) (fun hh => hq ⟨hh,hd⟩) z.integralChar hx
    simp [hz]
  have he := (point_regular hP ha (by decide : |(1:ℤ)| ≤ 1)).2 x p hp hd hx
  by_cases hxa : (x:ZMod d) = a
  · simp [point,hxa] at he
  simp [hxa]



end DotsRow
end

end

-- DotsRowWeight
section




noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}
open DotsStepanov
variable (β : ℝ)

def twist (P : Finset ℕ) (χ : DirichletCharacter ℤ q) (β : ℝ) (x : ℤ) :=
  cramer P x * (χ x:ℝ) * (x.toNat:ℝ)^(β-1)

def drift (h : Dir k) (a : ℤ) (β : ℝ) (n : ℕ) : ℝ :=
  ∏ S : Finset (Fin k), ((a+n+∑ i∈S,h i : ℤ).toNat:ℝ)^(β-1)

theorem drift_bound (h : Dir k) (a : ℤ) (hβ : β ≤ 1)
    (ha : ∀ S : Finset (Fin k), 1 ≤ a + ∑ i∈S,h i) :
    (∀ n, 0 ≤ drift h a β n) ∧ drift h a β 0 ≤ 1 ∧ Antitone (drift h a β) := by
  have h1 (n : ℕ) (S : Finset (Fin k)) : (1:ℝ) ≤ ((a+n+∑ i∈S,h i : ℤ).toNat:ℝ) := by
    exact_mod_cast (show (1:ℕ) ≤ (a+n+∑ i∈S,h i : ℤ).toNat by have := ha S;omega)
  have h2 (n : ℕ) (S : Finset (Fin k)) :
      (0:ℝ) ≤ ((a+n+∑ i∈S,h i : ℤ).toNat:ℝ)^(β-1) := by positivity
  refine ⟨fun n => prod_nonneg (fun S _ => h2 n S),?_,?_⟩
  · exact prod_le_one₀ (fun S _ => h2 0 S)
      (fun S _ => Real.rpow_le_one_of_one_le_of_nonpos (h1 0 S) (sub_nonpos.mpr hβ))
  intro m n hmn
  refine prod_le_prod₀ (fun S _ => h2 n S) ?_
  intro S _
  refine Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (h1 m S)) ?_ (sub_nonpos.mpr hβ)
  exact_mod_cast (show (a+m+∑ i∈S,h i : ℤ).toNat ≤ (a+n+∑ i∈S,h i : ℤ).toNat by omega)

theorem twist_eq (χ : DirichletCharacter ℤ q) (h : Dir k) (a : ℤ) (n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ S : Finset (Fin k), twist P χ β (a+n+∑ i∈S,h i)) =
      base P ^ (2^k) * (masked (block χ (reduce q h)) (flags P q h) (a+n) * drift h a β n) := by
  unfold twist
  rw [prod_mul_distrib,prod_mul_distrib,←Int.cast_prod,←block_eq,
    mask_eq χ h _ hP,mul_assoc]
  rfl

theorem twisted_row [NeZero q] (χ : DirichletCharacter ℤ q) (h : Dir k) (a : ℤ)
    (hβ : β ≤ 1) (ha : ∀ S : Finset (Fin k), 1 ≤ a + ∑ i∈S,h i) (hN : N ≤ H)
    (hP : ∀ p ∈ P, p.Prime) (hp : ∀ p ∈ P, p ≤ Q)
    (hQ : 0 < Q) (hq : q ≤ Q)
    {u : ℝ} (hu : AstraCramer.budget 0 1 ≤ u) (hu' : 3*((2^k:ℕ):ℝ)+1 ≤ u)
    (hz : (Q:ℝ) ≤ Real.exp u) (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    |∑ n ∈ range N, ∏ S : Finset (Fin k), twist P χ β (a+n+∑ i∈S,h i)| ≤
      base P ^ (2^k) * ((H:ℝ) * (|((rowChar χ (reduce q h)):ℝ)|/q) + 8*H/Real.exp u) := by
  have hb : 0 ≤ base P :=
    prod_nonneg (fun p h => zero_le_one.trans (normalizer_one (hP p h).two_le))
  simp_rw [twist_eq β χ h a _ hP]
  rw [←mul_sum,abs_mul,abs_of_nonneg (pow_nonneg hb _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb _)
  obtain ⟨hpos,ht,hdec⟩ := drift_bound β h a hβ ha
  refine abel _ _ ?_ (hpos N) ht hdec
  intro n hn
  have hP' (p) (ht : p ∈ usable P q) : p.Prime := hP p (mem_filter.mp ht).1
  have hc (p) (ht : p ∈ usable P q) : q.Coprime p := (mem_filter.mp ht).2
  have hp' (p) (ht : p ∈ usable P q) : p ≤ Q := hp p (mem_filter.mp ht).1
  have hA (p : usable P q) : Nat.card (Subtype (flags P q h p)) ≤ 2^k := by
    let _ : NeZero p.val := ⟨(hP' _ p.property).ne_zero⟩
    exact alarm_card h p.val
  have he := loss_scaled (flags P q h) hP' hA hQ hq hp' hu hu' hz hH
  have hr := row_raw a (hn.trans hN) (block χ (reduce q h)) (block_le χ _)
    (flags P q h) hP' hc hQ hp' (AstraCramer.order u)
  exact hr.trans (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)))


end DotsRow
end

end

-- DotsAPDrift
section



noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile
attribute [local instance] RealZero.hq

def residue (a : ZMod d) (v : ℤ) : ℝ := if (v:ZMod d) = a then 1 else 0

def residueSign (a : ZMod d) (z : RealZero) : ℤ :=
  if h : z.q ∣ d then z.integralChar (ZMod.castHom h (ZMod z.q) a) else 0

theorem sign_cap (a : ZMod d) (z : RealZero) : |residueSign a z| ≤ 1 := by
  unfold residueSign
  split
  · exact DotsStepanov.signed_le _ _
  · norm_num

structure Level (P : Finset ℕ) (Q H : ℕ) (u : ℝ) : Prop where
  primes : ∀ p ∈ P, p.Prime
  pos : 0 < Q
  step : ∀ p ∈ P, p ≤ Q
  largo : budget 0 2 ≤ u
  size : (Q:ℝ) ≤ Real.exp u
  margin : Real.exp (u^10) ≤ (H:ℝ)

variable [NeZero d] {a : ZMod d}

theorem point_raw (ha : IsUnit a) (hr : d ≤ Q) (hs : d.primeFactors ⊆ P)
    (hp : Level P Q H u) (hN : N ≤ H) :
    |∑ i ∈ range N, (cramer P (1+i) * residue a (1+i) - 1/(d.totient:ℝ))| ≤
      base P * (8*(H:ℝ)/Real.exp u) := by
  have ht := signedLocal 1 hN (point a 1)
    (point_regular hp.primes ha (by norm_num)) hp.primes hp.pos
    (hr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) Q))
    hp.step hp.largo hp.size hp.margin
  rw [point_mean hp.primes hs] at ht
  simpa only [point,residue,apply_ite Int.cast,Int.cast_zero,Int.cast_one] using ht

theorem signed_raw (ha : IsUnit a) (hr : d ≤ Q) (hs : d.primeFactors ⊆ P)
    (hp : Level P Q H u) (hN : N ≤ H) (z : RealZero) (hz : z.q ≤ Q) :
    |∑ i ∈ range N, (cramer P (1+i) *
        (residue a (1+i) * (z.integralChar (1+i:ℤ):ℝ)) -
          (residueSign a z:ℝ)/d.totient)| ≤
      base P * (8*(H:ℝ)/Real.exp u) := by
  by_cases hd : z.q ∣ d
  · have ht := signedLocal 1 hN (point a (residueSign a z))
      (point_regular hp.primes ha (sign_cap ..)) hp.primes hp.pos
      (hr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) Q))
      hp.step hp.largo hp.size hp.margin
    rw [point_mean hp.primes hs] at ht
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) ht
    intro i _
    have he (n : ℤ) :
        residue a n * (z.integralChar n:ℝ) = (point a (residueSign a z) n:ℝ) := by
      by_cases he : (n : ZMod d) = a
      · rw [← he]
        simp [point,residueSign,hd,residue]
      simp [point,he,residue]
    rw [he]
  · have ht := signedLocal 1 hN (AProw z a)
      (AP_regular ha hp.primes z) hp.primes hp.pos
      ((Nat.mul_le_mul hz hr).trans_eq (sq Q).symm)
      hp.step hp.largo hp.size hp.margin
    simp only [localMean,AProw_zero z hd,Int.cast_zero,zero_div,mul_zero,sub_zero] at ht
    rw [residueSign,dif_neg hd,Int.cast_zero,zero_div]
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) ht
    intro i _
    rw [AProw_int,sub_zero]
    unfold residue
    split <;> simp


end DotsRow
end

end

-- DotsAPSieve
section



noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile
attribute [local instance] RealZero.hq

def APsum (a : ZMod d) (f : ℤ → ℝ) (N : ℕ) : ℝ :=
    ∑ i ∈ range N, f (1+i) * residue a (1+i)

def APmain (a : ZMod d) (N : ℕ) (E : Option RealZero) : ℝ :=
  (N:ℝ)/d.totient - match E with
    | none => 0
    | some z => powerMain z.beta N * ((residueSign a z:ℝ)/d.totient)

def apCost (P : Finset ℕ) (H : ℕ) (u : ℝ) := base P * (8*(H:ℝ)/Real.exp u)
variable [NeZero d] {a : ZMod d}

theorem principal_progression (ha : IsUnit a) (hr : d ≤ Q) (hs : d.primeFactors ⊆ P)
    (hp : Level P Q H u) (hN : N ≤ H) :
    |APsum a (cramer P) N - (N:ℝ)/d.totient| ≤ apCost P H u := by
  have ht := point_raw ha hr hs hp hN
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one_div] at ht
  exact ht

theorem signed_progression (ha : IsUnit a) (hr : d ≤ Q) (hs : d.primeFactors ⊆ P)
    (hp : Level P Q H u) (hN : N ≤ H) (z : RealZero) (hz : z.q ≤ Q) :
    |APsum a (twist P z.integralChar z.beta) N -
      powerSum z.beta N * ((residueSign a z:ℝ)/d.totient)| ≤ apCost P H u := by
  let g (i : ℕ) := (1+(i:ℝ))^(z.beta-1)
  have htf := abel (fun i : ℕ => cramer P (1+i) *
        (residue a (1+i) * (z.integralChar (1+i:ℤ):ℝ)) -
          (residueSign a z:ℝ)/d.totient) g
    (fun n hn => signed_raw ha hr hs hp (hn.trans hN) z hz)
    (by unfold g; positivity : 0 ≤ g N)
    (by simp [g]) (show Antitone g from fun i j hij =>
      Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ)<1+i)
        (by gcongr) (sub_nonpos.mpr z.right.le))
  unfold APsum powerSum
  rw [sum_mul,←sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) htf
  intro i _
  have h : (1+(i:ℤ)).toNat = 1+i := by omega
  unfold twist g
  rw [h,Nat.cast_add,Nat.cast_one]
  ring

theorem drift_price (a : ZMod d) (z : RealZero) (hN : 1 ≤ N) :
    |powerSum z.beta N * ((residueSign a z:ℝ)/d.totient) -
      powerMain z.beta N * ((residueSign a z:ℝ)/d.totient)| ≤ 1 := by
  have ht := finite_drift z.left z.right.le hN
  have hs : |(residueSign a z:ℝ)| ≤ 1 := by exact_mod_cast sign_cap a z
  have hp : (1:ℝ) ≤ d.totient :=
    by exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (NeZero.pos d))
  rw [←sub_mul,abs_mul,abs_of_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ht.1),
      abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d.totient)]
  exact mul_le_one₀ ht.2 (by positivity) (div_le_one_of_le₀ (hs.trans hp) (by positivity))



end DotsRow
end

end

-- DotsPageTaylor
section




noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsPage
open DotsSiegel

theorem deriv_coeff (D : ℂ → ℂ) (n : ℕ) :
    (c (deriv D) n).re = ((n:ℝ)+1) * (-(c D (n+1)).re) := by
  have hh : c (deriv D) n = ((n:ℂ)+1) * (-c D (n+1)) := by
    rw [c,c,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      pow_succ]
    have h : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have h' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  rw [hh]
  simp

theorem weighted (a M R v w : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M) (hR : 0 < R)
    (hl : 0 ≤ v) (hu : v ≤ 1) (h : w ≤ a) (hw : w * R ≤ M) :
    w * R^v ≤ a^(1-v) * M^v := by
  by_cases hp : 0 < w
  · calc
      _ = w^(1-v) * (w*R)^v := by
        rw [Real.mul_rpow hp.le hR.le,←mul_assoc,←Real.rpow_add hp,
          sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hp.le h (by linarith))
        (Real.rpow_le_rpow (by positivity) hw hl) (by positivity) (by positivity)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (by positivity)).trans (by positivity)

/-- An exact derivative estimate in the left half of a real Taylor segment.
No cutoff at a finite Taylor order. -/
theorem slope_upper {D : ℂ → ℂ} {t x B : ℝ}
    (hD : Differentiable ℂ D) (hx : 0 ≤ 2-x) (ht : 2-x < t)
    (h : ∀ n, -(c D n).re * t^n ≤ B) :
    (deriv D x).re ≤ B * t / (t-(2-x))^2 := by
  have ht' : 0 < t := hx.trans_lt ht
  have hr : ‖(2-x)/t‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hx ht'.le)]
    exact (div_lt_one ht').mpr ht
  have hh := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).mul_left (B/t)
  have hg := c_sum hD.deriv x
  have he : B*t/(t-(2-x))^2 = (B/t)*(1/(1-(2-x)/t)^2) := by
    rw [one_sub_div ht'.ne']; field_simp
  rw [he]
  refine hasSum_le (fun n => ?_) hg hh
  rw [deriv_coeff,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
  have hs := mul_le_mul_of_nonneg_right (h (n+1))
    (show 0 ≤ ((n:ℝ)+1) * ((2-x)/t)^n/t by positivity)
  convert hs using 1
  · rw [pow_succ,div_pow]
    field_simp
  · ring

theorem taylor_bound {D : ℂ → ℂ} {A M Q R : ℝ}
    (hD : Differentiable ℂ D) (ha : 0 < A) (hR : 0 < R) (hq : 1 ≤ Real.log Q)
    (hm : ∀ z ∈ sphere (2:ℂ) R, ‖D z‖ ≤ M) (hM : M ≤ A*Q^11)
    (hs : ∀ n, -(c D n).re ≤ A) (hQ : 0 < Q) (n : ℕ) :
    -(c D n).re * (R^((Real.log Q)⁻¹))^n ≤ A * Real.exp 11 := by
  have h1 : -(c D n).re * R^n ≤ A*Q^11 :=
    ((mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (abs_re_le_norm _))
      (by positivity)).trans (c_norm hD hR hm n)).trans hM
  have hl : 0 < Real.log Q := by linarith
  have hh := weighted A (A*Q^11) (R^n) (Real.log Q)⁻¹ _ ha.le (by positivity)
    (by positivity) (by positivity) (inv_le_one_of_one_le₀ hq) (hs n) h1
  rw [Real.mul_rpow ha.le (by positivity),←mul_assoc,←Real.rpow_add ha,sub_add_cancel,
    Real.rpow_one,Real.rpow_def_of_pos (show 0 < Q^11 by positivity),Real.log_pow] at hh
  rw [←Real.rpow_mul_natCast hR.le,mul_comm (Real.log Q)⁻¹,Real.rpow_natCast_mul hR.le]
  convert hh using 2
  push_cast
  field_simp

end DotsPage



end

end

-- DotsPageScale
section


noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsPage
open DotsSiegel

def radius : ℝ := (9/8)^2
def width : ℝ := Real.log radius / (8 * (Real.exp 11 + 1))
def near (Q : ℝ) := Set.Ioo (1-width/Real.log Q) 1

theorem radius_pos : 0 < radius := by unfold radius; norm_num
theorem one_radius : 1 < radius := by unfold radius; norm_num
theorem width_pos : 0 < width := by
  have := Real.log_pos one_radius
  unfold width
  positivity

theorem width_small : width ≤ 1/16 := by
  have he := Real.exp_pos 11
  have h := Real.log_le_sub_one_of_pos radius_pos
  rw [width,div_le_iff₀ (by positivity)]
  unfold radius at *
  linarith

theorem near_small {Q x : ℝ} (hQ : 1 ≤ Real.log Q) (hx : x ∈ near Q) :
    1-x < 1/16 := by
  have hδ := div_le_self width_pos.le hQ
  linarith [hx.1,width_small]

theorem clearance {Q x : ℝ} (hQ : 1 ≤ Real.log Q) (hx : x ∈ near Q) :
    let t := radius^((Real.log Q)⁻¹)
    2-x < t ∧ Real.exp 11 * t * (1-x)^2 < (t-(2-x))^2 := by
  let t := radius^((Real.log Q)⁻¹)
  have hq : 0 < Real.log Q := by linarith
  have hd : 0 < 1-x := sub_pos.mpr hx.2
  have hv : (1-x)*Real.log Q < width :=
    (lt_div_iff₀ hq).mp (show 1-x < width/Real.log Q by linarith [hx.1])
  rw [width,lt_div_iff₀ (by positivity)] at hv
  have he := Real.exp_pos 11
  have hw : 8*(Real.exp 11+1)*(1-x) < t-1 := by
    have hp : 8*(Real.exp 11+1)*(1-x) < Real.log radius / Real.log Q := by
      rw [lt_div_iff₀ hq]
      convert hv using 1
      ring
    have ht : Real.log radius / Real.log Q + 1 ≤ t := by
      unfold t
      rw [Real.rpow_def_of_pos radius_pos,div_eq_mul_inv]
      exact Real.add_one_le_exp _
    linarith
  have ht : t ≤ 2 := by
    calc
      t ≤ radius ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_radius.le
        (inv_le_one_of_one_le₀ hQ)
      _ ≤ 2 := by rw [Real.rpow_one];unfold radius;norm_num
  have hk : 2*(Real.exp 11+1)*(1-x) < t-(2-x) := by
    linarith [mul_pos he hd]
  refine ⟨by linarith [mul_pos he hd],?_⟩
  calc
    _ ≤ Real.exp 11 * 2 * (1-x)^2 := by gcongr
    _ ≤ (2*(Real.exp 11+1)*(1-x))^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.exp 11)]) (sq_nonneg _)
    _ < _ := by exact pow_lt_pow_left₀ hk (by positivity) (by norm_num)

theorem readout_derivative {D : ℂ → ℂ} {A Q : ℝ}
    (hD : Differentiable ℂ D) (ha : 0 < A) (hq : 1 ≤ Real.log Q) (hQ : 0 < Q)
    (hm : ∀ z ∈ sphere (2:ℂ) radius, ‖D z‖ ≤ Q^4) (hM : Q^4 ≤ A*Q^11)
    (hs : ∀ n, -(c D n).re ≤ A) {x : ℝ} (hx : x ∈ near Q) :
    (deriv D x).re < A/(1-x)^2 := by
  obtain ⟨ht,hg⟩ := clearance hq hx
  have hu := slope_upper hD (show 0 ≤ 2-x by linarith [hx.2]) ht
    (taylor_bound hD ha radius_pos hq hm hM hs hQ)
  have hv : 0 < 1-x := sub_pos.mpr hx.2
  apply hu.trans_lt
  rw [div_lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht)) (sq_pos_of_pos hv)]
  rw [mul_assoc,mul_assoc]
  rw [mul_assoc] at hg
  exact mul_lt_mul_of_pos_left hg ha

end DotsPage



end

end

-- DotsPageDisc
section


noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsPage
open DotsSiegel

structure Certified (Q : ℝ) (G : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ G
  pos : (G 1).re = ‖G 1‖
  signs : ∀ n, (if n=0 then 1 else 0) - (c (dslope G 1) n).re ≤ ‖G 1‖
  at1 : ‖G 1‖ ≤ Q^4
  border : ∀ z ∈ sphere (2:ℂ) radius, ‖dslope G 1 z‖ ≤ Q^4

namespace Certified
variable {G : ℂ → ℂ} {Q : ℝ} (h : Certified Q G)
include h

theorem diff : Differentiable ℂ (dslope G 1) :=
  fun z => ((h.entire.analyticAt z).dslope 1).differentiableAt

theorem residue {x : ℝ} (hQ : 1 ≤ Real.log Q) (hx : x ∈ near Q)
    (hz : G x=0) : (1-x)^2 ≤ 19^2*(‖G 1‖*Q^4) := by
  let W := Real.sqrt (‖G 1‖*Q^4)
  have hw : ‖G 1‖ ≤ W := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_left h.at1 (norm_nonneg _)
  have hsq : W^2 = ‖G 1‖*Q^4 := Real.sq_sqrt (by positivity)
  have ht := near_small hQ hx
  have hx' : x < 1 := hx.2
  have hδ : 0 < 1-x := by linarith
  have hg : 0 ≤ 2-x := by linarith
  have hr : 2-x < 9/8 := by linarith
  have hp := interp h.diff hg hr h.border (norm_nonneg _) hw hsq.ge h.signs
  have hd : (dslope G 1 x).re*(1-x) ≤ W := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (re_le_norm _) hδ.le).trans
      ((zero_norm hx' hz).le.trans hw)
  have hin : (1-(2-x)/(9/8))⁻¹ ≤ 18 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  have hw' : 0 ≤ W := (norm_nonneg _).trans hw
  have hu : 1-x ≤ 19*W := by
    have h₁ := hp.trans (mul_le_mul_of_nonneg_left hin hw')
    have h₂ := mul_le_mul_of_nonneg_right h₁ hδ.le
    nlinarith [mul_le_mul_of_nonneg_left (show 1-x ≤ 1 by linarith) hw']
  rw [←hsq,←mul_pow]
  exact pow_le_pow_left₀ hδ.le hu 2

theorem slope {x : ℝ} (hQ : 1 ≤ Real.log Q) (hq : 0 < Q) (hx : x ∈ near Q)
    (hz : G x = 0) (hxq : 19^2 ≤ (1-x)^2*Q^3) {s : ℝ} (hs : s ∈ near Q) :
    (deriv (dslope G 1) s).re < (G 1).re/(1-s)^2 := by
  have hu : (1:ℝ) ≤ ‖G 1‖*Q^7 := by
    have h₀ := hxq.trans (mul_le_mul_of_nonneg_right (h.residue hQ hx hz) (pow_nonneg hq.le 3))
    have h₁ : (19:ℝ)^2*(‖G 1‖*Q^4)*Q^3=19^2*(‖G 1‖*Q^7) := by ring
    rw [h₁] at h₀
    linarith
  have ha : 0 < ‖G 1‖ := pos_of_mul_pos_left (zero_lt_one.trans_le hu) (by positivity)
  have hm : Q^4 ≤ ‖G 1‖*Q^11 := by
    have hm' := mul_le_mul_of_nonneg_right hu (pow_nonneg hq.le 4)
    rw [one_mul,mul_assoc,←pow_add] at hm'
    exact hm'
  have ha' (n : ℕ) : -(c (dslope G 1) n).re ≤ ‖G 1‖ := by
    have hn := h.signs n
    split_ifs at hn <;> linarith
  rw [h.pos]
  exact readout_derivative h.diff ha hQ hq h.border hm ha' hs
end Certified
end DotsPage


end

end

-- DotsPageUnique
section



noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsPage
open DotsSiegel

def readout (G : ℂ → ℂ) (x : ℝ) := (dslope G 1 x).re - (G 1).re/(1-x)

theorem readout_identity (G : ℂ → ℂ) {x : ℝ} (hx : x < 1) :
    (x-1) * readout G x = (G x).re := by
  have h := congrArg Complex.re (sub_smul_dslope G 1 (x:ℂ))
  simp only [smul_eq_mul,mul_re,sub_re,sub_im,ofReal_re,ofReal_im,one_im,one_re,
    sub_zero,zero_mul] at h
  rw [readout,mul_sub,h,show (x-1)*((G 1).re/(1-x))=-(G 1).re by
    have : 1-x≠0 := (sub_pos.mpr hx).ne'
    field_simp
    ring]
  ring

theorem readout_zero {G : ℂ → ℂ} {x : ℝ} (hx : x < 1) (hz : G x = 0) :
    readout G x = 0 := by
  have hh := readout_identity G hx
  rw [hz,zero_re] at hh
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hx.ne)

namespace Certified
variable {G : ℂ → ℂ} {Q x : ℝ} (h : Certified Q G)
include h

theorem readout_deriv {s : ℝ} (hs : s < 1) : HasDerivAt (readout G)
    ((deriv (dslope G 1) s).re - (G 1).re/(1-s)^2) s := by
  have hr : HasDerivAt (fun x : ℝ => (G 1).re/(1-x)) ((G 1).re/(1-s)^2) s := by
    convert! (hasDerivAt_const s (G 1).re).div ((hasDerivAt_const s (1:ℝ)).sub
      (hasDerivAt_id' s)) (sub_pos.mpr hs).ne' using 1
    simp
  exact ((h.diff s).hasDerivAt.real_of_complex).sub hr

theorem unique (hQ : 1 ≤ Real.log Q) (hq : 0 < Q) (hx : x ∈ near Q)
    (hz : G x = 0) (hxq : 19^2 ≤ (1-x)^2*Q^3) {y : ℝ} (hy : y ∈ near Q)
    (hz' : G y=0) : x = y := by
  have hc : ContinuousOn (readout G) (near Q) :=
    fun s hs => (h.readout_deriv hs.2).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (readout G) (near Q) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hc
    intro s hs
    have hs' : s ∈ near Q := interior_subset hs
    rw [(h.readout_deriv hs'.2).deriv]
    exact sub_neg.mpr (h.slope hQ hq hx hz hxq hs')
  exact hanti.injOn hx hy ((readout_zero hx.2 hz).trans (readout_zero hy.2 hz').symm)

theorem simple (hQ : 1 ≤ Real.log Q) (hq : 0 < Q) (hx : x ∈ near Q)
    (hz : G x = 0) (hxq : 19^2 ≤ (1-x)^2*Q^3) : 0 < (deriv G x).re := by
  have hv := h.readout_deriv hx.2
  have hw := ((hasDerivAt_id' x).sub_const 1).mul hv
  have hg := (h.entire x).hasDerivAt.real_of_complex
  have hu := hw.congr_of_eventuallyEq (f₁:=fun y:ℝ => (G y).re)
    (by filter_upwards [gt_mem_nhds hx.2] with y hy using (readout_identity G hy).symm)
  rw [hg.unique hu,readout_zero hx.2 hz,mul_zero,zero_add]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hx.2)
    (sub_neg.mpr (h.slope hQ hq hx hz hxq hx))

end Certified
end DotsPage



end

end

-- DotsSiegelPair
section



noncomputable section
open Finset Filter Complex
open scoped Classical BigOperators ComplexOrder
open ArithmeticFunction hiding log
open DirichletCharacter
namespace DotsSiegel
variable {n m : ℕ} (χ : DirichletCharacter ℂ n) (ψ : DirichletCharacter ℂ m)

/-- We use the product modulus (not the conductor) to keep every ramified factor. -/
def joined : DirichletCharacter ℂ (n*m) :=
  changeLevel (n.dvd_mul_right m) χ * changeLevel (m.dvd_mul_left n) ψ

theorem joined_cast (a : ℕ) : joined χ ψ a = χ a * ψ a := by
  by_cases ha : a.Coprime (n*m)
  · have h := changeLevel_eq_cast_of_dvd χ (n.dvd_mul_right m) (ZMod.unitOfCoprime a ha)
    have g := changeLevel_eq_cast_of_dvd ψ (m.dvd_mul_left n) (ZMod.unitOfCoprime a ha)
    simp only [ZMod.coe_unitOfCoprime, dvd_mul_right, dvd_mul_left, ZMod.cast_natCast] at h g
    rw [joined,MulChar.mul_apply,h,g]
  rw [(joined χ ψ).map_nonunit (mt (ZMod.isUnit_iff_coprime a (n*m)).mp ha)]
  by_cases hn : a.Coprime n
  · have hm : ¬ a.Coprime m := fun t => ha (hn.mul_right t)
    rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime a m).mp hm),mul_zero]
  rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime a n).mp hn),zero_mul]

theorem joined_eq_imp [NeZero n] [NeZero m] (hχ : χ^2=1)
    (hc : χ.IsPrimitive) (hp : ψ.IsPrimitive) (h : joined χ ψ = 1) :
    χ.LFunction = ψ.LFunction := by
  have e : changeLevel (n.dvd_mul_right m) χ = changeLevel (m.dvd_mul_left n) ψ := by
    let a := changeLevel (n.dvd_mul_right m) χ
    let b := changeLevel (m.dvd_mul_left n) ψ
    have e' : a * a = 1 := by rw [←sq]; simp [a,← map_pow,hχ]
    change a * b = 1 at h
    exact mul_left_cancel (e'.trans h.symm)
  have em : n=m := by
    rw [isPrimitive_def] at hc hp
    have := congrArg DirichletCharacter.conductor e
    simpa only [conductor_changeLevel,hc,hp] using this
  subst m
  rw [changeLevel_injective (n.dvd_mul_right n) e]

abbrev af {d : ℕ} (ρ : DirichletCharacter ℂ d) := toArithmeticFunction (ρ ·)

theorem twist_formula {j : ℕ} (τ : DirichletCharacter ℂ j)
    (hτ : ∀ a : ℕ, τ a = χ a * ψ a) (a : ℕ) :
    (af ψ * af τ) a = ψ a * χ.zetaMul a := by
  rw [ArithmeticFunction.mul_apply,zetaMul,ArithmeticFunction.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h₁ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
  have h₂ := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
  have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
  simp only [af,toArithmeticFunction,coe_mk, h₁,h₂,↓reduceIte, hτ, natCoe_apply,
    ArithmeticFunction.zeta_apply]
  rw [←h, Nat.cast_mul,map_mul]
  ring

def coeff {j : ℕ} (τ : DirichletCharacter ℂ j) := χ.zetaMul * (af ψ * af τ)

theorem coeff_symm {j : ℕ} (τ : DirichletCharacter ℂ j) :
    coeff χ ψ τ = coeff ψ χ τ := by
  unfold coeff zetaMul af
  ac_rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem coeff_aux {j : ℕ} (τ : DirichletCharacter ℂ j) (hτ : ∀ a : ℕ, τ a = χ a * ψ a)
    (hχ : χ^2=1) {p : ℕ} (hp : p.Prime) (k : ℕ)
    (h : 0 ≤ ψ p ∨ (ψ p = -1 ∧ χ p = -1)) : 0 ≤ coeff χ ψ τ (p^k) := by
  rw [coeff,ArithmeticFunction.mul_apply]
  refine Finset.sum_nonneg fun x hx => mul_nonneg (zetaMul_nonneg hχ x.1) ?_
  have hd : x.2 ∣ p^k := ⟨x.1, by rw [mul_comm,(Nat.mem_divisorsAntidiagonal.mp hx).1]⟩
  obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [twist_formula χ ψ τ hτ,hd,Nat.cast_pow,map_pow]
  rcases h with h|⟨hs,hc⟩
  · exact mul_nonneg (pow_nonneg h _) (zetaMul_nonneg hχ _)
  simp only [zetaMul,toArithmeticFunction,coe_zeta_mul_apply,coe_mk,
    Nat.sum_divisors_prime_pow hp,pow_eq_zero_iff',hp.ne_zero,ne_eq,false_and,↓reduceIte,
    Nat.cast_pow,map_pow,hs,hc,neg_one_geom_sum]
  split_ifs with hh
  · simp
  · simp only [Nat.even_add_one, not_not] at hh
    rw [hh.neg_one_pow]; simp

theorem coeff_nonneg (hχ : χ^2=1) (hψ : ψ^2=1) :
    0 ≤ ⇑(coeff χ ψ (joined χ ψ)) := by
  let c := coeff χ ψ (joined χ ψ)
  have hc : c.IsMultiplicative := χ.isMultiplicative_zetaMul.mul
    ((isMultiplicative_toArithmeticFunction ψ).mul (isMultiplicative_toArithmeticFunction _))
  have hh (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ c (p^k) := by
    by_cases h : 0 ≤ ψ p ∨ (ψ p = -1 ∧ χ p = -1)
    · exact coeff_aux χ ψ _ (joined_cast χ ψ) hχ hp k h
    unfold c
    rw [coeff_symm]
    apply coeff_aux ψ χ _ (fun a => (joined_cast χ ψ a).trans (mul_comm _ _)) hψ hp k
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with e|e|e
    · exact .inl e.ge
    · exact .inl (e.symm ▸ zero_le_one)
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ p with f|f|f
    · exact False.elim (h (.inl f.ge))
    · exact False.elim (h (.inl (f.symm ▸ zero_le_one)))
    exact .inr ⟨e,f⟩
  intro a
  change 0 ≤ c a
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  simpa only [hc.multiplicative_factorization _ ha] using!
    Finset.prod_nonneg fun p hp => hh p (Nat.prime_of_mem_primeFactors hp) _

open DotsPrimeProfile
attribute [local instance] RealZero.hq

theorem quadratic (z : RealZero) : z.chi^2=1 := by
  apply MulChar.isQuadratic_iff_sq_eq_one.mp
  intro x
  rw [←RealZero.cast_value]
  unfold RealZero.value
  split_ifs <;> simp

end DotsSiegel




end

end

-- DotsSiegelProduct
section





noncomputable section
open Finset Filter Complex
open scoped Classical BigOperators ComplexOrder Topology
open ArithmeticFunction hiding log
open DirichletCharacter
namespace DotsSiegel
variable {n m : ℕ} [NeZero n] [NeZero m]
  (χ : DirichletCharacter ℂ n) (ψ : DirichletCharacter ℂ m)

/-- The pole of zeta removed with its true residue. -/
def regularZ : ℂ → ℂ := Function.update (fun s : ℂ => (s-1) * riemannZeta s) 1 1

theorem regularZ_diff : Differentiable ℂ regularZ := by
  have aux (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ regularZ s := by
    apply DifferentiableAt.congr_of_eventuallyEq
    · exact (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    · filter_upwards [eventually_ne_nhds hs] with t ht using Function.update_of_ne ht ..
  intro s
  rcases ne_or_eq s 1 with hs|rfl
  · exact aux s hs
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht using aux t ht
  · simpa only [regularZ,continuousAt_update_same] using riemannZeta_residue_one

def potential (s : ℂ) := regularZ s * χ.LFunction s *
    (ψ.LFunction s * (joined χ ψ).LFunction s)

theorem potential_diff (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (ht : joined χ ψ ≠ 1) :
    Differentiable ℂ (potential χ ψ) :=
  (regularZ_diff.mul (differentiable_LFunction hχ)).mul
    ((differentiable_LFunction hψ).mul (differentiable_LFunction ht))

theorem af_sum {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (af χ) s :=
  (LSeriesSummable_congr _ fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr
    (ZMod.LSeriesSummable_of_one_lt_re χ hs)

theorem af_series {s : ℂ} (hs : 1 < s.re) : LSeries (af χ) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

theorem coeff_abscissa :
    LSeries.abscissaOfAbsConv (coeff χ ψ (joined χ ψ)) ≤ ((1:ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro x hx
  exact ArithmeticFunction.LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hx)
    (ArithmeticFunction.LSeriesSummable_mul (af_sum ψ hx) (af_sum (joined χ ψ) hx))

omit [NeZero n] [NeZero m] in
theorem coeff_one : coeff χ ψ (joined χ ψ) 1 = 1 :=
  (χ.isMultiplicative_zetaMul.mul
    ((isMultiplicative_toArithmeticFunction ψ).mul
      (isMultiplicative_toArithmeticFunction (joined χ ψ)))).map_one

theorem series_zm {s : ℂ} (hs : 1 < s.re) :
    LSeries χ.zetaMul s = riemannZeta s * χ.LFunction s := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s :=
    LSeriesSummable_zeta_iff.mpr hs
  have z : LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s = riemannZeta s :=
    LSeries_zeta_eq_riemannZeta hs
  exact (ArithmeticFunction.LSeries_mul' hz (af_sum χ hs)).trans
    (congrArg₂ (·*·) z (af_series χ hs))

theorem series_coef {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff χ ψ (joined χ ψ)) s = (riemannZeta s * χ.LFunction s) *
      (ψ.LFunction s * (joined χ ψ).LFunction s) := by
  have hs1 := af_sum ψ hs
  have hs2 := af_sum (joined χ ψ) hs
  have h1 := (ArithmeticFunction.LSeries_mul' hs1 hs2).trans
    (congrArg₂ (·*·) (af_series ψ hs) (af_series (joined χ ψ) hs))
  exact (ArithmeticFunction.LSeries_mul' (χ.LSeriesSummable_zetaMul hs)
    (ArithmeticFunction.LSeriesSummable_mul hs1 hs2)).trans
      (congrArg₂ (·*·) (series_zm χ hs) h1)

theorem potential_eq {s : ℂ} (hs : 1 < s.re) :
    potential χ ψ s = (s-1)* LSeries (coeff χ ψ (joined χ ψ)) s := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [series_coef χ ψ hs, potential,regularZ,Function.update_of_ne hn]
  simp only [mul_assoc]

end DotsSiegel



end

end

-- DotsSiegelPartial
section






noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsSiegel
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def partialSum (N : ℕ) := ∑ i ∈ range N, χ ((i+1:ℕ) : ZMod q)

theorem short (N : ℕ) : ‖partialSum χ N‖ ≤ N := by
  unfold partialSum
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s:=range N) (fun i _ => χ.norm_le_one ((i+1:ℕ) : ZMod q)))

theorem period (hχ : χ ≠ 1) : partialSum χ q = 0 := by
  let e : Fin q ≃ ZMod q :=
    { toFun := fun i => (i.val:ZMod q)+1
      invFun := fun y => ⟨(y-1).val,ZMod.val_lt _⟩
      left_inv := by
        intro i
        apply Fin.ext
        dsimp
        rw [add_sub_cancel_right,ZMod.val_natCast_of_lt i.isLt]
      right_inv := by
        intro y
        dsimp
        rw [ZMod.natCast_zmod_val,sub_add_cancel] }
  have h := χ.sum_eq_zero_of_ne_one hχ
  rw [←Equiv.sum_comp e] at h
  simpa only [partialSum,← Fin.sum_univ_eq_sum_range,Nat.cast_add,Nat.cast_one,e,Equiv.coe_fn_mk]
    using h

theorem period_norm (hχ : χ ≠ 1) (N : ℕ) : ‖partialSum χ N‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : q ≤ n
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      have hp := NeZero.pos q
      have hh : partialSum χ (q+r) = partialSum χ q + partialSum χ r := by
        simp only [partialSum,sum_range_add,Nat.cast_add,ZMod.natCast_self,zero_add]
      rw [hh,period χ hχ,zero_add]
      exact ih r (by omega)
    exact (short χ n).trans (by exact_mod_cast (not_le.mp h).le)

theorem partial_cap (hχ : χ ≠ 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8)
    (n : ℕ) : ‖partialSum χ n‖ ≤ (q:ℝ)^(4*η) * (n:ℝ)^(1-4*η) := by
  have h := norm_nonneg (partialSum χ n)
  calc
    _ = ‖partialSum χ n‖^(4*η+(1-4*η)) := by rw [show 4*η+(1-4*η)=1 by ring,Real.rpow_one]
    _ = ‖partialSum χ n‖^(4*η) * ‖partialSum χ n‖^(1-4*η) := by
      rw [Real.rpow_add' h (by linarith)]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h (period_norm χ hχ n) (by positivity))
      (Real.rpow_le_rpow h (short χ n) (by linarith)) (by positivity) (by positivity)

theorem difference {s : ℂ} (hs : 0 < s.re) {n : ℝ} (hn : 0 < n) :
    ‖(n:ℂ)^(-s) - ((n+1:ℝ):ℂ)^(-s)‖ ≤ ‖s‖ * n^(-s.re-1) := by
  have h₁ : -s ≠ 0 := by simp only [neg_ne_zero]; rintro rfl; simp at hs
  have H (x : ℝ) (hx : x ∈ Set.Icc n (n+1)) :=
    (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hn hx.1).ne' h₁).hasDerivWithinAt
      (s:=Set.Icc n (n+1))
  have B (x : ℝ) (hx : x ∈ Set.Ico n (n+1)) :
      ‖-s * (x:ℂ)^(-s-1)‖ ≤ ‖s‖ * n^(-s.re-1) := by
    rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos (hn.trans_le hx.1),sub_re,
      neg_re,one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn hx.1 (by linarith)) (norm_nonneg _)
  have ht := norm_image_sub_le_of_norm_deriv_le_segment' H B (n+1)
    (Set.right_mem_Icc.mpr (by linarith))
  rw [norm_sub_rev,add_sub_cancel_left,mul_one] at ht
  exact ht

end DotsSiegel



end

end

-- DotsSiegelSeries
section




noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsSiegel
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def step (n : ℕ) (s : ℂ) :=
  partialSum χ n * ((n:ℂ)^(-s) - ((n+1:ℕ):ℂ)^(-s))

theorem step_diff (n : ℕ) : Differentiable ℂ (step χ n) := by
  rcases eq_or_ne n 0 with h|h
  · rw [h,show step χ 0=(fun _ => (0:ℂ)) by ext1 s;simp [step,partialSum]]
    exact differentiable_const _
  unfold step
  apply Differentiable.const_mul
  exact ((differentiable_id.neg).const_cpow (Or.inl (by exact_mod_cast h : (n:ℂ) ≠ 0))).sub
    ((differentiable_id.neg).const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero n : (↑(n+1:ℕ):ℂ) ≠ 0)))

omit [NeZero q] in
theorem step_sum (s : ℂ) (m : ℕ) :
    (∑ n ∈ range (m+1), step χ n s) =
      (∑ n ∈ range (m+1), LSeries.term (fun i : ℕ => χ i) s n)
       - partialSum χ m * ((m+1:ℕ):ℂ)^(-s) := by
  induction m with
  | zero => simp [step,partialSum]
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun n => LSeries.term (fun i : ℕ => χ i) s n)
      (m+1),step,LSeries.term_of_ne_zero (Nat.succ_ne_zero m)]
    rw [show partialSum χ (m+1) = partialSum χ m + χ ((m+1:ℕ):ZMod q) by
      simp only [partialSum,sum_range_succ]]
    rw [Complex.cpow_neg,Complex.cpow_neg,div_eq_mul_inv]
    ring

theorem step_series (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => step χ n s) (χ.LFunction s) := by
  have ht : Tendsto (fun m : ℕ => partialSum χ m * ((m+1:ℕ):ℂ)^(-s)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun m : ℕ => (q:ℝ) * ((m+1:ℕ):ℝ)^(-s.re)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using
        ((tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (q:ℝ)
    refine squeeze_zero_norm (fun m => ?_) h₁
    rw [norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _),Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (period_norm χ hχ m) (by positivity)
  have hu : Tendsto (fun m : ℕ => ∑ n ∈ range (m+1), step χ n s) atTop (𝓝 (χ.LFunction s)) := by
    have hc := (ZMod.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
    have hh := hc.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [χ.LFunction_eq_LSeries hs]
    simpa only [Function.comp_def,step_sum,sub_zero] using (hh.sub ht)
  have hd : Summable (fun n => step χ n s) := by
    refine Summable.of_norm_bounded (g:=fun n : ℕ =>
      ((q:ℝ) * ‖s‖) * (n:ℝ)^(-s.re-1)) ?_ ?_
    · exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    intro n
    rcases eq_or_ne n 0 with hn|hn
    · simp [hn,step,partialSum]; positivity
    have h := difference (show 0 < s.re by linarith) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    push_cast at h
    rw [step,norm_mul,mul_assoc]
    push_cast
    exact mul_le_mul (period_norm χ hχ n) h (norm_nonneg _) (by positivity)
  have hts := hd.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact (tendsto_nhds_unique hts hu) ▸ hd.hasSum

end DotsSiegel


end

end

-- DotsSiegelDisc
section


noncomputable section
open Finset Filter Complex Metric
open scoped Classical BigOperators Topology
namespace DotsSiegel
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def limit (η : ℝ) (q n : ℕ) := (5*(q:ℝ)^(4*η))*(n:ℝ)^(-1-η)

theorem lim_sum {η : ℝ} (hη : 0 < η) (d : ℕ) :
    Summable (limit η d) := (Real.summable_nat_rpow.mpr (by linarith)).mul_left _

theorem step_cap (hχ : χ ≠ 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8)
    (n : ℕ) (s : ℂ) (hs : s ∈ ball (2:ℂ) (1+3*η)) :
    ‖step χ n s‖ ≤ limit η q n := by
  have hA : ‖s-2‖ < 1+3*η := mem_ball_iff_norm.mp hs
  have hB : ‖s‖ ≤ 5 := by
    have ht := norm_sub_norm_le s 2
    norm_num at ht
    linarith
  have hC : 1-3*η < s.re := by
    have ht := neg_le_abs (s-2).re |>.trans (abs_re_le_norm (s-2))
    norm_num at ht
    linarith
  unfold limit
  rcases eq_or_ne n 0 with hn|hn
  · simp [hn,step,partialSum]; positivity
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have h := difference (show 0 < s.re by linarith) hn0
  push_cast at h
  rw [step,norm_mul]
  push_cast
  calc
    _ ≤ ((q:ℝ)^(4*η)*(n:ℝ)^(1-4*η)) * (5 * (n:ℝ)^(-s.re-1)) := by
      gcongr
      · exact partial_cap χ hχ hη hη' n
      · exact h.trans (by gcongr)
    _ = 5*(q:ℝ)^(4*η) * (n:ℝ)^(1-4*η + (-s.re-1)) := by
      rw [Real.rpow_add hn0]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)

theorem entire_eq (hχ : χ ≠ 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8) :
    Set.EqOn (fun s => ∑' n, step χ n s) χ.LFunction (ball (2:ℂ) (1+3*η)) := by
  have ht : DifferentiableOn ℂ (fun s => ∑' n, step χ n s) (ball (2:ℂ) (1+3*η)) :=
    Complex.differentiableOn_tsum_of_summable_norm (lim_sum hη q)
      (fun n => (step_diff χ n).differentiableOn) isOpen_ball (step_cap χ hχ hη hη')
  have he : (fun s => ∑' n, step χ n s) =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1:ℝ)<(2:ℂ).re by norm_num))] with s hs
    exact (step_series χ hχ hs).tsum_eq
  exact (ht.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z)
    (convex_ball (2:ℂ) (1+3*η)).isPreconnected (mem_ball_self (by positivity)) he

/-- A small uniform conductor exponent, on a true disc extending across 1. -/
theorem universal_disc {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} [NeZero d] (ρ : DirichletCharacter ℂ d), ρ ≠ 1 →
      ∀ z ∈ closedBall (2:ℂ) ((1+η)^2), ‖ρ.LFunction z‖ ≤ C*(d:ℝ)^(4*η) := by
  let S := ∑' n : ℕ, (n:ℝ)^(-1-η)
  have hs : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  refine ⟨5*S+1,by positivity,?_⟩
  intro d hd ρ hρ z hz
  have hu : z ∈ ball (2:ℂ) (1+3*η) :=
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by nlinarith))
  rw [←entire_eq ρ hρ hη hη' hu]
  have h := fun n => step_cap ρ hρ hη hη' n z hu
  have hs' := (Summable.of_norm_bounded (lim_sum hη d) h).norm
  calc
    _ ≤ ∑' n : ℕ, limit η d n :=
      (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum h (lim_sum hη d))
    _ = (5*(d:ℝ)^(4*η))*S := tsum_mul_left
    _ ≤ _ := by nlinarith [show (0:ℝ) ≤ (d:ℝ)^(4*η) by positivity]

end DotsSiegel


end

end

-- DotsSiegelBridge
section




noncomputable section
open Finset Filter Complex Metric DotsPrimeProfile
open scoped Classical BigOperators Topology
namespace DotsSiegel
attribute [local instance] RealZero.hq

/-- The fixed primitive character has an individual nonzero neighborhood at 1;
this handles equality of induced characters with no conductor ambiguity. -/
theorem same_gap (a : RealZero) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : RealZero, joined a.chi z.chi = 1 → b ≤ 1-z.beta := by
  have h1 : a.chi.LFunction 1 ≠ 0 :=
    a.chi.LFunction_ne_zero_of_re_eq_one rfl (.inl a.nontrivial)
  have he := (DirichletCharacter.differentiable_LFunction a.nontrivial).continuous.continuousAt
    (x:=(1:ℂ)) |>.eventually_ne h1
  obtain ⟨d,hd,hδ⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨d,hd,?_⟩
  intro z hz
  have hh := joined_eq_imp a.chi z.chi (quadratic a) a.primitive z.primitive hz
  by_contra! hc
  have hn : dist (z.beta:ℂ) 1 < d := by
    rw [dist_eq_norm, ←ofReal_one,←ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr z.right),neg_sub]
    exact hc
  exact hδ hn ((congrFun hh z.beta).trans z.zero)

theorem potential_bound {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8) (a : RealZero) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : RealZero, joined a.chi z.chi ≠ 1 →
      ∀ s ∈ sphere (2:ℂ) ((1+η)^2),
        ‖dslope (potential a.chi z.chi) 1 s‖ ≤ K * (z.q:ℝ)^(8*η) := by
  obtain ⟨C,hC,h⟩ := universal_disc hη hη'
  obtain ⟨B,hB⟩ := (isCompact_closedBall (2:ℂ) ((1+η)^2)).exists_bound_of_continuousOn
    ((regularZ_diff.mul (DirichletCharacter.differentiable_LFunction a.nontrivial)).continuous.continuousOn)
  let B₁ : ℝ := |B|+1
  let L := B₁*C*C*(a.q:ℝ)^(4*η)
  have hB₁ : 0 < B₁ := by unfold B₁; positivity
  have ha : 0 < (a.q:ℝ) := by exact_mod_cast NeZero.pos a.q
  have hL : 0 < L := by unfold L; positivity
  have hden : 0 < (1+η)^2-1 := by nlinarith
  refine ⟨2*L/((1+η)^2-1), by positivity, ?_⟩
  intro z hτ s hs
  have hG : ∀ v ∈ closedBall (2:ℂ) ((1+η)^2),
      ‖potential a.chi z.chi v‖ ≤ L*(z.q:ℝ)^(8*η) := by
    intro v hv
    have ht : ‖regularZ v * a.chi.LFunction v‖ ≤ B₁ := by
      exact (hB v hv).trans ((le_abs_self B).trans (by unfold B₁; linarith))
    have h₁ := h z.chi z.nontrivial v hv
    have h₂ := h (joined a.chi z.chi) hτ v hv
    rw [potential,norm_mul,norm_mul (z.chi.LFunction _)]
    calc
      _ ≤ B₁ * ((C*(z.q:ℝ)^(4*η)) * (C*((a.q*z.q:ℕ):ℝ)^(4*η))) :=
        mul_le_mul ht (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
          (by positivity) hB₁.le
      _ = _ := by
        unfold L
        rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
          show 8*η=4*η+4*η by ring,Real.rpow_add (by exact_mod_cast NeZero.pos z.q : 0<(z.q:ℝ))]
        ring
  have he := derivative_border (show 1<1+η by linarith) hG s hs
  rw [div_mul_eq_mul_div,mul_assoc]
  exact he

theorem pair_estimate {η K : ℝ} (a z : RealZero)
    (hK : 0 < K) (ha : 1-a.beta < η) (hz : 1-z.beta < η)
    (hτ : joined a.chi z.chi ≠ 1)
    (hm : ∀ s ∈ sphere (2:ℂ) ((1+η)^2),
      ‖dslope (potential a.chi z.chi) 1 s‖ ≤ K*(z.q:ℝ)^(8*η)) :
    1 ≤ (1-z.beta) * ((K*(z.q:ℝ)^(8*η)) * expense (1+η) a.beta)^2 := by
  have he : LSeries.abscissaOfAbsConv (coeff a.chi z.chi (joined a.chi z.chi)) <
      ((2:ℝ):EReal) := (coeff_abscissa a.chi z.chi).trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  exact paired_gap (potential_diff a.chi z.chi a.nontrivial z.nontrivial hτ)
    (by positivity) a.right z.left z.right (by linarith) (by linarith)
    (by simp only [potential,a.zero,mul_zero,zero_mul])
    (by simp only [potential,z.zero,zero_mul,mul_zero]) hm
    (sign (coeff_nonneg a.chi z.chi (quadratic a) (quadratic z))
      (coeff_one a.chi z.chi) he (fun _ => potential_eq a.chi z.chi))
end DotsSiegel




end

end

-- DotsRowDomain
section


noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}
open AstraMean.Lattice AstraMean.Cube DotsCubeDensity DotsIntervalCube

def origin (h : Fin k → ℤ) :=
  (univ : Finset (Finset (Fin k))).sup' univ_nonempty (fun S => 1 - ∑ i ∈ S, h i)

def edge (H : ℕ) (h : Fin k → ℤ) :=
  (univ : Finset (Finset (Fin k))).inf' univ_nonempty (fun S => H - ∑ i ∈ S, h i)

def widthN (H : ℕ) (h : Fin k → ℤ) := (edge H h-origin h+1).toNat

theorem left (h : Fin k → ℤ) (S : Finset (Fin k)) : 1 ≤ origin h + ∑ i∈S,h i :=
  sub_le_iff_le_add.mp (Finset.le_sup' (fun S : Finset (Fin k) => 1 - ∑ i ∈ S, h i) (mem_univ S))

theorem right (H : ℕ) (h : Fin k → ℤ) (S : Finset (Fin k)) : edge H h + ∑ i∈S,h i ≤ H :=
  le_sub_iff_add_le.mp (Finset.inf'_le (fun S : Finset (Fin k) => H - ∑ i ∈ S, h i) (mem_univ S))

theorem dims (H : ℕ) (h : Fin k → ℤ) : 1 ≤ origin h ∧ edge H h ≤ H := by
  simpa using And.intro (left h ∅) (right H h ∅)

theorem width_le (H : ℕ) (h : Fin k → ℤ) : widthN H h ≤ H := by
  have hh := dims H h
  unfold widthN
  omega

theorem row_domain (H : ℕ) (h : Fin k → ℤ) :
    (AstraMean.short H).filter (fun x => Between 1 H (x,h)) = Icc (origin h) (edge H h) := by
  ext x
  simp only [AstraMean.short,mem_filter,mem_Icc,Between,atVertex]
  constructor
  · intro hx
    constructor
    · exact Finset.sup'_le _ _ (fun S _ => sub_le_iff_le_add.mpr (hx.2 S).1)
    · exact Finset.le_inf' _ _ (fun S _ => le_sub_iff_add_le.mpr (hx.2 S).2)
  · rintro ⟨ha,hb⟩
    have hd := dims H h
    refine ⟨by omega,fun S => ⟨(left h S).trans (add_le_add_left ha _),
       (add_le_add_left hb _).trans (right H h S)⟩⟩

theorem row_index (f : ℤ → ℝ) (x : ℤ) (h : Fin k → ℤ) :
    cubeProd f (x,h) = ∏ S : Finset (Fin k), f (x+∑ i∈S, h i) := by
  have hh : Function.Bijective (indexSet (r:=k)) := by
    refine ⟨?_,index_surjective _⟩
    intro v w he
    funext i
    have hp : i ∈ indexSet v ↔ i ∈ indexSet w := by rw [he]
    simp only [indexSet,mem_filter,mem_univ,true_and] at hp
    cases hv : v i <;> cases hw : w i <;> simp_all
  let e := Equiv.ofBijective _ hh
  rw [← Equiv.prod_comp e]
  refine prod_congr rfl ?_
  intro v _
  rw [eval_index];rfl

theorem full_rows (H k : ℕ) (f : ℤ → ℝ) :
    ∑ z ∈ valid k H, cubeProd f z =
      ∑ h ∈ directions k (2*H), ∑ n ∈ range (widthN H h),
        ∏ S : Finset (Fin k), f (origin h+n+∑ i∈S,h i) := by
  rw [valid,sum_filter,ambient,sum_product,sum_comm]
  refine sum_congr rfl ?_
  intro h _
  rw [←sum_filter,row_domain,int_range]
  exact sum_congr rfl (fun n _ => row_index f (origin h+n) h)


end DotsRow
end

end

-- DotsRowAssemble
section






noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}
open AstraMean.Lattice AstraMean.Cube DotsCubeDensity DotsIntervalCube
open DotsStepanov DotsPrimeProfile

theorem direction_rate [NeZero q] (χ : DirichletCharacter ℤ q)
    (hq : q^2 ≤ H) (k : ℕ) :
    ∑ h ∈ directions k (2*H), (H:ℝ) * (|((rowChar χ (reduce q h)):ℝ)|/q) ≤
      (H:ℝ)^(k+1) * (6^k * ((total χ k:ℝ)/(q:ℝ)^(k+1))) := by
  have hh := count_directions hq (fun v : Shift q k => |(rowChar χ v:ℝ)|) (fun _ => abs_nonneg _)
  have ht : ∑ v : Shift q k, |(rowChar χ v:ℝ)| = (total χ k:ℝ) := by
    unfold total
    simp only [Int.cast_sum, Int.cast_abs]
  rw [ht] at hh
  rw [←mul_sum,←sum_div]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (by positivity)) (by positivity)) ?_
  rw [div_pow,mul_pow,pow_succ,pow_succ (q:ℝ)]
  exact le_of_eq (by ring)

theorem sum_uniform (k : ℕ) (hH : 1 ≤ H) (u : ℝ) :
    (∑ _h ∈ directions k (2*H), (8:ℝ)*H/Real.exp u) ≤
      (H:ℝ)^(k+1) * (8*5^k / Real.exp u) := by
  rw [sum_const,nsmul_eq_mul,direction_card]
  have h : (((2*(2*H)+1)^k:ℕ):ℝ) ≤ (5*(H:ℝ))^k := by
    exact_mod_cast Nat.pow_le_pow_left (show 2*(2*H)+1 ≤ 5*H by omega) k
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (8:ℝ)*H/Real.exp u)).trans_eq ?_
  ring

theorem raw_twisted [NeZero q] (χ : DirichletCharacter ℤ q) (k : ℕ)
    {β : ℝ} (hβ : β ≤ 1) (hP : ∀ p ∈ P, p.Prime) (hp : ∀ p ∈ P, p ≤ Q)
    (hQ : 0 < Q) (hq : q ≤ Q) (hHq : q^2 ≤ H)
    {u : ℝ} (hu : AstraCramer.budget 0 1 ≤ u) (hu' : 3*((2^k:ℕ):ℝ)+1 ≤ u)
    (hz : (Q:ℝ) ≤ Real.exp u) (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    |∑ z ∈ valid k H, cubeProd (twist P χ β) z| ≤
      base P ^ (2^k) * ((H:ℝ)^(k+1) *
        (6^k * ((total χ k:ℝ)/(q:ℝ)^(k+1)) + 8*5^k/Real.exp u)) := by
  have hb : 0 ≤ base P :=
    prod_nonneg (fun p h => zero_le_one.trans (normalizer_one (hP p h).two_le))
  have hx : 1 ≤ H := (show 0 < q^2 by have := NeZero.pos q;positivity).trans_le hHq
  rw [full_rows]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun h _ =>
    twisted_row β χ h (origin h) hβ (left h) (width_le H h) hP hp hQ hq hu hu' hz hH).trans ?_)
  rw [←mul_sum,sum_add_distrib,mul_add ((H:ℝ)^(k+1))]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (direction_rate χ hHq k) (sum_uniform k hx u)) (pow_nonneg hb _)


end DotsRow
end

end

-- DotsRowFinite
section


noncomputable section
open Finset
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
variable {P : Finset ℕ}
open AstraMean.Lattice AstraMean.Cube DotsCubeDensity DotsIntervalCube
open DotsStepanov DotsPrimeProfile
attribute [local instance] RealZero.hq
variable {r D X : ℕ}

theorem width_safe (hH : 1 ≤ H) (h : AstraCramer.budget 0 1 ≤ width H) :
    (upper H)^2 ≤ H := by
  have hm := modulus_window h (upper_le H) (width_exact hH).le
  have hw := budget_one h
  have hd : 2 ≤ depth (width H) := by
    have h0 : 1 ≤ (width H)^2 := one_le_pow₀ hw
    have h1 := depth_lower (width H)
    exact_mod_cast (by linarith : (2:ℝ) ≤ (depth (width H):ℝ))
  have hq : 0 < upper H := by
    change 1 ≤ upper H
    exact Nat.le_floor (by rw [Nat.cast_one];exact level_pos H)
  exact (Nat.pow_le_pow_right hq hd).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 0+2)).trans hm)

theorem count_valid (hH : 2 ≤ H) (r : ℕ) :
    (H:ℝ)^(r+2) ≤ below r * ((valid (r+1) H).card:ℝ) := by
  have hh := cyclic_normalization_cost (Fin (r+1)) hH (by simp)
  simp only [Fintype.card_fin,←valid_eq_int_card] at hh
  have ht := (Nat.pow_le_pow_left (show H ≤ 4*H+1 by omega) (r+2)).trans hh
  unfold below
  exact_mod_cast ht

def rate (k : ℕ) := (6:ℝ)^k * (reserve k:ℝ)^(1/4:ℝ) + 8*5^k

theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

theorem true_rate (z : RealZero) (k : ℕ) {u : ℝ} (hz : (z.q:ℝ) ≤ Real.exp u) :
    6^k * ((total z.integralChar k : ℝ)/(z.q:ℝ)^(k+1)) + 8*5^k/Real.exp u ≤
    rate k * (z.q:ℝ)^(-(1/4:ℝ)) := by
  have hq : (1:ℝ) ≤ z.q := by exact_mod_cast NeZero.pos z.q
  have hq' : (0:ℝ) < z.q := zero_lt_one.trans_le hq
  have hs : 1/Real.exp u ≤ (z.q:ℝ)^(-(1/4:ℝ)) := by
    rw [Real.rpow_neg hq'.le, ←one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((Real.rpow_le_self_of_one_le hq (by norm_num : (1/4:ℝ) ≤ 1)).trans hz)
  unfold rate
  rw [add_mul,mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left (z.real_conductor k) (by positivity))
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hs (show 0 ≤ (8:ℝ)*5^k by positivity)

theorem signed_eq (D X : ℕ) (z : RealZero) :
    (sModel D X (some z) - openModel D X) =
      -twist (strict (spanN D X)).primesLE z.integralChar z.beta := by
  funext x
  simp only [Pi.sub_apply,Pi.neg_apply,sModel,openModel,twist,z.integral_real,model]
  ring

theorem neg_cube (k H : ℕ) (f : ℤ → ℝ) :
    |∑ z ∈ valid k H, cubeProd (-f) z| = |∑ z ∈ valid k H, cubeProd f z| := by
  have hh (z : Point k ℤ) : cubeProd (-f) z = (-1:ℝ)^(2^k) * cubeProd f z := by
    rw [cubeProd,cubeProd]
    simp only [Pi.neg_apply,prod_neg,vertex_card]
  simp_rw [hh]
  rw [←mul_sum,abs_mul,abs_pow,_root_.abs_neg,abs_one,one_pow,one_mul]

theorem char_finite (D X r : ℕ) (z : RealZero)
    (hH : 2 ≤ spanN D X)
    (ha : AstraCramer.budget 0 1 ≤ width (spanN D X))
    (hb : 3*((2^(r+1):ℕ):ℝ)+1 ≤ width (spanN D X))
    (hz : (z.q:ℝ) ≤ level (spanN D X)) :
    cubeAverage (r+1) (spanN D X) (sModel D X (some z) - openModel D X) ≤
      (base (strict (spanN D X)).primesLE)^(2^(r+1)) *
       (below r * rate (r+1) * (z.q:ℝ)^(-(1/4:ℝ))) := by
  let n := spanN D X
  let P := (strict n).primesLE
  have hP (p) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp (p) (ht : p ∈ P) : p ≤ upper n := (Nat.mem_primesLE.mp ht).1.trans (strict_le n)
  have hq : z.q ≤ upper n := Nat.le_floor hz
  have hQ := (NeZero.pos z.q).trans_le hq
  have hN : 1 ≤ n := (show 1 ≤ (2:ℕ) by decide).trans hH
  have hr := raw_twisted z.integralChar (r+1) z.right.le hP hp hQ hq
    ((Nat.pow_le_pow_left hq 2).trans (width_safe hN ha)) ha hb (upper_le n) (width_exact hN).le
  have he := true_rate z (r+1) (u:=width n) hz
  have hp0 : 0 ≤ base P := prod_nonneg (fun p ht => zero_le_one.trans (normalizer_one (hP p ht).two_le))
  have hh : (0:ℝ) < (valid (r+1) n).card := by exact_mod_cast card_pos.mpr (valid_nonempty _ hN)
  unfold cubeAverage
  rw [div_le_iff₀ hh,signed_eq]
  refine (le_abs_self _).trans ?_
  rw [neg_cube]
  refine hr.trans ?_
  have ht := mul_le_mul (count_valid hH r) he
    (by
      have hn : (0:ℝ) ≤ total z.integralChar (r+1) := by exact_mod_cast total_nonneg _ _
      positivity)
    (by unfold below;positivity)
  exact (mul_le_mul_of_nonneg_left ht (pow_nonneg hp0 (2^(r+1)))).trans_eq (by ring)


end DotsRow
end

end

-- DotsRowGrowth
section


noncomputable section
open Finset Filter AstraMean.Lattice AstraMean.Cube DotsRow DotsPrimePower
open scoped Classical BigOperators
namespace DotsPrimeProfile
open AstraCramer
attribute [local instance] RealZero.hq
variable {D r : ℕ} {E : ℕ → Option RealZero}

/-- No hypothesis about exceptional zero gaps. All admissible characters
of the indicated conductor obey this finite-power-plus-log bound. -/
theorem actual_character (hD : 1 ≤ D) (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z : RealZero, (z.q:ℝ) ≤ level (spanN D X) →
      cubeAverage (r+1) (spanN D X) (sModel D X (some z) - openModel D X) ≤
        (Real.log X)^(2^(r+1):ℕ) * (below r * rate (r+1) * (z.q:ℝ)^(-(1/4:ℝ))) := by
  filter_upwards [large_width (budget 0 1),large_width (3*((2^(r+1):ℕ):ℝ)+1),
    small_models hD,eventually_ge_atTop 2] with X hw ht hm hx
  intro z hz
  have hn := span_le hD X
  have hs := strict_le (spanN D X)
  have hb : base (strict (spanN D X)).primesLE ≤ Real.log X := by
    have he := (le_abs_self _).trans (hm _ hs 1)
    rw [model_one] at he
    exact he
  have hp : 0 ≤ base (strict (spanN D X)).primesLE :=
    prod_nonneg (fun p h => zero_le_one.trans (normalizer_one (Nat.mem_primesLE.mp h).2.two_le))
  have hr := rate_pos (r+1)
  refine (char_finite D X r z (hx.trans hn) (hw _ hn) (ht _ hn) hz).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hb _) (by unfold below;positivity)

theorem exceptional_moment (hD : 1 ≤ D) (r : ℕ) (hs : SiegelLower) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ z : RealZero, exceptional c (spanN D X) z →
      cubeAverage (r+1) (spanN D X) (sModel D X (some z) - openModel D X) ≤
        (z.q:ℝ)^(-(1/8:ℝ)) := by
  have hr := rate_pos (r+1)
  have hC : 0 < below r * rate (r+1) := by unfold below; positivity
  filter_upwards [actual_character hD r,
    exceptional_saving hs hc (by norm_num : (0:ℝ)<1/8) hC (2^(r+1)),log_eventually 1]
    with X ht hp hl
  intro z hz
  have hq : (0:ℝ) < z.q := by exact_mod_cast NeZero.pos z.q
  have hL : 0 < Real.log X := by linarith
  have he := (le_div_iff₀ (by positivity)).mp (hp _ (span_le hD X) z hz)
  refine (ht z hz.1).trans ?_
  rw [show -(1/4:ℝ) = -(1/8:ℝ) + -(1/8:ℝ) by norm_num,Real.rpow_add hq]
  convert mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hq.le (-(1/8:ℝ))) using 1 <;> ring

theorem character_power (hD : 1 ≤ D) (he : Admissible D E) (hs : SiegelLower) (r : ℕ) :
    CharacterPower D r E := by
  obtain ⟨c,hc,hE⟩ := he
  refine ⟨(1/8:ℝ) * (2^(r+1):ℝ)⁻¹,1,by positivity,zero_lt_one,?_⟩
  filter_upwards [hE,exceptional_moment hD r hs hc] with X h hz
  intro z he
  have hp := Real.rpow_le_rpow (paper_nonneg _ _ _) (hz z (h z he))
    (by positivity : (0:ℝ) ≤ (2^(r+1):ℝ)⁻¹)
  rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ z.q),neg_mul] at hp
  rw [intervalU,one_mul]
  exact hp

/-- GS 4.4, original arithmetic weights: the character-uniformity assumption
is discharged. The high-order von Mangoldt estimate and the Siegel lower bound
remain genuine hypotheses; no positive-sieve conclusion is inferred here. -/
theorem original_after_character (hD : 1 ≤ D) (he : Admissible D E)
    (hs : SiegelLower) (hl : Leng D r E) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (positive (fun z => theta z - model (upper (2*D*X)) z)) ≤ 1/(Real.log X)^A :=
  gs44 hD he hs hl (character_power hD he hs r) A




end DotsPrimeProfile
end

end

-- DotsSiegelLower
section



noncomputable section
open Finset Filter AstraMean.Lattice AstraMean.Cube DotsSiegel DotsPrimePower
open scoped Classical BigOperators
namespace DotsPrimeProfile
open AstraCramer
attribute [local instance] RealZero.hq
variable {D r : ℕ} {E : ℕ → Option RealZero}

/-- Ineffective real-zero gap, with the exact primitive, real, nonprincipal
Dirichlet character and the actual zero of the Mathlib L-function. -/
theorem siegel_lower : SiegelLower := by
  intro ε hε
  let η := min (ε/16) (1/8)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/8 := min_le_right _ _
  have hη'' : 16*η ≤ ε := by linarith [show η ≤ ε/16 from min_le_left _ _]
  have hq (z : RealZero) : 1 ≤ (z.q:ℝ) := by exact_mod_cast NeZero.pos z.q
  have hp (z : RealZero) : (z.q:ℝ)^(-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hq z) (neg_nonpos.mpr hε.le)
  by_cases hx : ∃ a : RealZero, 1-a.beta < η
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨d,hd,heq⟩ := same_gap a
    obtain ⟨K,hK,hM⟩ := potential_bound hη hη' a
    let L := (K*expense (1+η) a.beta)^2
    have hE : 0 < expense (1+η) a.beta := expense_pos a.right (by linarith)
    have hL : 0 < L := by unfold L; positivity
    let b := min η (min d L⁻¹)
    have hb : 0 < b := by unfold b; positivity
    refine ⟨b,hb,?_⟩
    intro z
    by_contra! hbad
    have hu : 1-z.beta < b := hbad.trans_le (mul_le_of_le_one_right hb.le (hp z))
    have hz : 1-z.beta < η := hu.trans_le (min_le_left _ _)
    have ht : joined a.chi z.chi ≠ 1 := by
      intro h
      exact hu.not_ge ((min_le_of_right_le (min_le_left _ _)).trans (heq z h))
    have h := pair_estimate a z hK ha hz ht (hM z ht)
    have hq' : 0 < (z.q:ℝ) := lt_of_lt_of_le zero_lt_one (hq z)
    have hc : (z.q:ℝ)^(-ε) ≤ (z.q:ℝ)^(-(16*η)) :=
      Real.rpow_le_rpow_of_exponent_le (hq z) (neg_le_neg hη'')
    have hB : b ≤ L⁻¹ := min_le_of_right_le (min_le_right _ _)
    have h' : 1-z.beta < L⁻¹*(z.q:ℝ)^(-(16*η)) :=
      hbad.trans_le (mul_le_mul hB hc (by positivity) (by positivity))
    rw [Real.rpow_neg hq'.le,←mul_inv,←one_div,lt_div_iff₀ (by positivity)] at h'
    have hu' : ((K*(z.q:ℝ)^(8*η))*expense (1+η) a.beta)^2 = L*(z.q:ℝ)^(16*η) := by
      unfold L
      rw [show 16*η=8*η+8*η by ring,Real.rpow_add hq']
      ring
    exact h'.not_ge (hu' ▸ h)
  push Not at hx
  exact ⟨η,hη,fun z => (mul_le_of_le_one_right hη.le (hp z)).trans (hx z)⟩

theorem exceptional_power (hD : 1 ≤ D) (he : Admissible D E) (r : ℕ) :
    CharacterPower D r E :=
  character_power hD he siegel_lower r

theorem original_after_siegel (hD : 1 ≤ D) (he : Admissible D E)
    (hl : Leng D r E) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (positive (fun z => theta z - model (upper (2*D*X)) z)) ≤ 1/(Real.log X)^A :=
  original_after_character hD he siegel_lower hl A




end DotsPrimeProfile

end

end

-- DotsPageApply
section



noncomputable section
open Finset Filter Complex Metric DotsPrimeProfile
open scoped Classical BigOperators Topology ComplexOrder
namespace DotsPage
open DotsSiegel

theorem of_series {Q : ℝ} {G : ℂ → ℂ} {a : ℕ → ℂ}
    (hG : Differentiable ℂ G) (ha : 0 ≤ a) (ha1 : a 1 = 1)
    (hc : LSeries.abscissaOfAbsConv a ≤ ((1:ℝ) : EReal))
    (he : ∀ z : ℂ, 1 < z.re → G z = (z-1)*LSeries a z)
    (hb : ∀ z ∈ closedBall (2:ℂ) radius, ‖G z‖ ≤ Q^4/16) : Certified Q G := by
  have hp : 0 ≤ G 1 := by
    have hl : Tendsto (fun x : ℝ => G x) (𝓝[>] 1) (𝓝 (G 1)) := by
      have ht : Continuous (fun x : ℝ => G x) := hG.continuous.comp continuous_ofReal
      simpa using ht.continuousAt.continuousWithinAt
        (s:=Set.Ioi (1:ℝ)) (x:=(1:ℝ)) |>.tendsto
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    rw [he _ hx]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hx.le))
      (LSeries.positive ha (by rw [ha1];exact zero_lt_one)
        (hc.trans_lt (EReal.coe_lt_coe_iff.mpr hx))).le
  refine ⟨hG, re_eq_norm.mpr hp, sign ha ha1
    (hc.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))) he, ?_, ?_⟩
  · have ha' := hb 1 (mem_closedBall_iff_norm.mpr (by
      rw [show (1:ℂ)-2 = -1 by norm_num,norm_neg,norm_one];exact one_radius.le))
    linarith [norm_nonneg (G 1)]
  intro z hz
  have hd := derivative_border (by norm_num : (1:ℝ)<9/8) hb z hz
  exact hd.trans (by rw [div_le_iff₀ (by norm_num)];linarith [show 0 ≤ Q^4 by positivity])

attribute [local instance] RealZero.hq
def alone (z : RealZero) (s : ℂ) := regularZ s * z.chi.LFunction s

theorem alone_cert {Q : ℝ} (z : RealZero)
    (hb : ∀ s ∈ closedBall (2:ℂ) radius, ‖alone z s‖ ≤ Q^4/16) :
    Certified Q (alone z) := by
  have h₀ : 0 ≤ ⇑z.chi.zetaMul :=
    fun n => DirichletCharacter.zetaMul_nonneg (quadratic z) n
  refine of_series (regularZ_diff.mul (DirichletCharacter.differentiable_LFunction z.nontrivial))
    h₀ z.chi.isMultiplicative_zetaMul.map_one ?_ ?_ hb
  · apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact z.chi.LSeriesSummable_zetaMul hy
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  change regularZ s * z.chi.LFunction s = _
  rw [regularZ,Function.update_of_ne hn,series_zm z.chi hs,mul_assoc]

theorem joint_cert {Q : ℝ} (u z : RealZero) (ht : joined u.chi z.chi ≠ 1)
    (hb : ∀ s ∈ closedBall (2:ℂ) radius, ‖potential u.chi z.chi s‖ ≤ Q^4/16) :
    Certified Q (potential u.chi z.chi) :=
  of_series (potential_diff u.chi z.chi u.nontrivial z.nontrivial ht)
    (coeff_nonneg u.chi z.chi (quadratic u) (quadratic z)) (coeff_one u.chi z.chi)
    (coeff_abscissa u.chi z.chi) (fun _ => potential_eq u.chi z.chi) hb

end DotsPage



end

end

-- DotsPageUniform
section


noncomputable section
open Finset Filter Complex Metric DotsPrimeProfile
open scoped Classical BigOperators Topology
namespace DotsPage
open DotsSiegel
attribute [local instance] RealZero.hq

theorem disk_caps :
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧
      (∀ z ∈ closedBall (2:ℂ) radius, ‖regularZ z‖ ≤ B) ∧
      (∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (Q : ℝ), χ ≠ 1 → (d:ℝ) ≤ Q^2 →
        0 ≤ Q → ∀ z ∈ closedBall (2:ℂ) radius, ‖χ.LFunction z‖ ≤ C*Q) := by
  obtain ⟨b,hb⟩ := (isCompact_closedBall (2:ℂ) radius).exists_bound_of_continuousOn
    regularZ_diff.continuous.continuousOn
  obtain ⟨c,hc,hL⟩ := universal_disc (by norm_num : (0:ℝ)<1/8) le_rfl
  refine ⟨max 1 b,max 1 c,le_max_left _ _,le_max_left _ _,
    fun z hz => (hb z hz).trans (le_max_right _ _),?_⟩
  intro d hd χ Q hχ hq hQ z hz
  have he : (1+(1:ℝ)/8)^2=radius := by unfold radius;norm_num
  have ht := hL χ hχ z (by rwa [he])
  rw [show 4*((1:ℝ)/8) = (1:ℝ)/2 by norm_num,←Real.sqrt_eq_rpow] at ht
  exact ht.trans (mul_le_mul (le_max_right _ _) (Real.sqrt_le_iff.mpr ⟨hQ,hq⟩)
    (Real.sqrt_nonneg _) (by positivity))

structure Ready (Q : ℝ) : Prop where
  big : 1 ≤ Q
  log : 1 ≤ Real.log Q
  lower : ∀ z : RealZero, (z.q:ℝ) ≤ Q → 19^2 ≤ (1-z.beta)^2*Q^3
  single : ∀ z : RealZero, (z.q:ℝ) ≤ Q → Certified Q (alone z)
  both : ∀ u z : RealZero, (u.q:ℝ) ≤ Q → (z.q:ℝ) ≤ Q → joined u.chi z.chi ≠ 1 →
    Certified Q (potential u.chi z.chi)

theorem ready : ∀ᶠ Q : ℝ in atTop, Ready Q := by
  obtain ⟨b,hb,hL⟩ := siegel_lower 1 zero_lt_one
  obtain ⟨B,C,hB,hC,hZ,hχ⟩ := disk_caps
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (19^2/b^2),eventually_ge_atTop (16*B*C^3)] with Q hQ hl hg hd
  have hq : 0 < Q := by linarith
  have hB' : 0 < B := by linarith
  have hC' : 0 < C := by linarith
  have hu : Q ≤ Q^2 := by nlinarith
  have hc (z : RealZero) (hz : (z.q:ℝ) ≤ Q) :=
    hχ z.chi Q z.nontrivial (hz.trans hu) hq.le
  have hmax : B*(C*Q)*(C*Q*(C*Q)) ≤ Q^4/16 := by
    rw [le_div_iff₀ (by norm_num)]
    convert! mul_le_mul_of_nonneg_right hd (pow_nonneg hq.le 3) using 1 <;> ring
  refine ⟨hQ,hl,?_,?_,?_⟩
  · intro z hz
    have hqz : 0 < (z.q:ℝ) := by exact_mod_cast NeZero.pos z.q
    have hh := hL z
    rw [Real.rpow_neg hqz.le,Real.rpow_one,←div_eq_mul_inv,div_le_iff₀ hqz] at hh
    have ht : b ≤ (1-z.beta)*Q :=
      hh.trans (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr z.right.le))
    rw [div_le_iff₀ (by positivity)] at hg
    calc
      _ ≤ b^2 * Q := by rwa [mul_comm]
      _ ≤ ((1-z.beta)*Q)^2*Q := by gcongr
      _ = _ := by ring
  · intro z hz
    apply alone_cert z
    intro s hs
    rw [alone,norm_mul]
    refine (mul_le_mul (hZ _ hs) (hc z hz _ hs) (norm_nonneg _) hB'.le).trans ?_
    refine (le_mul_of_one_le_right (show 0 ≤ B*(C*Q) by positivity) ?_).trans hmax
    have hp : 1 ≤ C*Q := one_le_mul_of_one_le_of_one_le hC hQ
    exact one_le_mul_of_one_le_of_one_le hp hp
  intro u z hu hz ht
  apply joint_cert u z ht
  intro s hs
  have hp : ((u.q*z.q:ℕ):ℝ) ≤ Q^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hu hz (by positivity) hq.le
  have h₁ := hZ _ hs
  have h₂ := hc u hu _ hs
  have h₃ := hc z hz _ hs
  have h₄ := hχ (joined u.chi z.chi) Q ht hp hq.le _ hs
  rw [potential,norm_mul,norm_mul,norm_mul]
  refine le_trans ?_ hmax
  gcongr

end DotsPage


end

end

-- DotsPageTheorem
section


noncomputable section
open Finset Filter Complex Metric DotsPrimeProfile DirichletCharacter
open scoped Classical BigOperators Topology
namespace DotsPage
open DotsSiegel
attribute [local instance] RealZero.hq

theorem same_realzero {u z : RealZero} (h : joined u.chi z.chi = 1)
    (he : u.beta=z.beta) : u=z := by
  have hχ := quadratic u
  have e : changeLevel (u.q.dvd_mul_right z.q) u.chi =
      changeLevel (z.q.dvd_mul_left u.q) z.chi := by
    let a := changeLevel (u.q.dvd_mul_right z.q) u.chi
    let b := changeLevel (z.q.dvd_mul_left u.q) z.chi
    have e' : a * a = 1 := by rw [←sq]; simp [a,← map_pow,hχ]
    change a * b = 1 at h
    exact mul_left_cancel (e'.trans h.symm)
  have em : u.q=z.q := by
    have hc := u.primitive
    have hp := z.primitive
    rw [isPrimitive_def] at hc hp
    have := congrArg DirichletCharacter.conductor e
    simpa only [conductor_changeLevel,hc,hp] using this
  rcases u with ⟨q,hq,χ,hn,hc,hr,b,hb,hb',hz⟩
  rcases z with ⟨m,hm,ψ,hp,hd,hs,c,hf,hf',ht⟩
  change q=m at em
  change b=c at he
  subst m c
  have e' : χ=ψ := changeLevel_injective (q.dvd_mul_right q) e
  subst ψ
  rfl

namespace Ready
variable {Q : ℝ} (h : Ready Q)
include h

theorem simple {z : RealZero} (hq : (z.q:ℝ) ≤ Q) (hz : z.beta ∈ near Q) :
    deriv z.chi.LFunction (z.beta:ℂ) ≠ 0 := by
  have hp := (h.single z hq).simple h.log (zero_lt_one.trans_le h.big) hz
    (by simp only [alone,z.zero,mul_zero]) (h.lower z hq)
  intro he
  have ht := (regularZ_diff (z.beta:ℂ)).hasDerivAt.mul
    ((differentiable_LFunction z.nontrivial (z.beta:ℂ)).hasDerivAt)
  have hu : deriv (alone z) z.beta = 0 := by
    exact ht.deriv.trans (by rw [he,z.zero,mul_zero,mul_zero,add_zero])
  rw [hu,zero_re] at hp
  exact lt_irrefl _ hp

theorem unique {u z : RealZero} (hp : (u.q:ℝ) ≤ Q) (hu : u.beta ∈ near Q)
    (hq : (z.q:ℝ) ≤ Q) (hz : z.beta ∈ near Q) : u=z := by
  have hQ := zero_lt_one.trans_le h.big
  by_cases ht : joined u.chi z.chi = 1
  · have eq := joined_eq_imp u.chi z.chi (quadratic u) u.primitive z.primitive ht
    refine same_realzero ht ((h.single u hp).unique h.log hQ hu
      (by simp only [alone,u.zero,mul_zero]) (h.lower u hp) hz ?_)
    rw [alone,eq,z.zero,mul_zero]
  have hC := h.both u z hp hq ht
  have h₁ : potential u.chi z.chi u.beta = 0 :=
    by simp only [potential,u.zero,mul_zero,zero_mul]
  have h₂ : potential u.chi z.chi z.beta = 0 :=
    by simp only [potential,z.zero,zero_mul,mul_zero]
  have hb := hC.unique h.log hQ hu h₁ (h.lower u hp) hz h₂
  have ha := hC.simple h.log hQ hu h₁ (h.lower u hp)
  have hf := ((regularZ_diff (u.beta:ℂ)).hasDerivAt.mul
    ((differentiable_LFunction u.nontrivial (u.beta:ℂ)).hasDerivAt)).mul
    (((differentiable_LFunction z.nontrivial (u.beta:ℂ)).hasDerivAt).mul
      ((differentiable_LFunction ht (u.beta:ℂ)).hasDerivAt))
  have h₃ : z.chi.LFunction u.beta = 0 := by rw [hb,z.zero]
  have hd : deriv (potential u.chi z.chi) u.beta = 0 :=
    hf.deriv.trans (by simp only [Pi.mul_apply,u.zero,h₃,mul_zero,zero_mul,add_zero])
  rw [hd,zero_re] at ha
  exact False.elim (lt_irrefl _ ha)

end Ready

theorem landau_page : ∀ᶠ Q : ℝ in atTop, ∀ u : RealZero,
    (u.q:ℝ) ≤ Q → 1-u.beta < width/Real.log Q →
    deriv u.chi.LFunction (u.beta:ℂ) ≠ 0 ∧
    ∀ z : RealZero, (z.q:ℝ) ≤ Q → 1-z.beta < width/Real.log Q → u=z := by
  filter_upwards [ready] with Q h
  intro u hq ht
  have hu : u.beta ∈ near Q := ⟨by linarith,u.right⟩
  exact ⟨h.simple hq hu,fun z hz hc => h.unique hq hu hz ⟨by linarith,z.right⟩⟩

end DotsPage


end

end

-- DotsPageSelect
section


noncomputable section
open Finset Filter Complex Metric AstraMean.Lattice AstraMean.Cube DotsPrimePower
open scoped Classical BigOperators Topology
namespace DotsPrimeProfile
open AstraCramer
attribute [local instance] RealZero.hq

/-- The sign and threshold are fixed before choosing a character. No exception can
be suppressed when it occurs. The upper endpoint q ≤ Q is closed. -/
def pageCut : ℝ := DotsPage.width/2

theorem pageCut_pos : 0 < pageCut := half_pos DotsPage.width_pos

def winner (H : ℕ) : Option RealZero :=
  if h : ∃ z, exceptional pageCut H z then some h.choose else none

theorem no_winner (H : ℕ) : winner H = none ↔ ∀ z, ¬ exceptional pageCut H z := by
  rw [winner]
  split_ifs with h <;> simp [h, ←not_exists]

theorem winner_valid {H : ℕ} {z : RealZero} (h : winner H = some z) :
    exceptional pageCut H z := by
  rw [winner] at h
  split_ifs at h with hp
  · have e := Option.some.inj h
    exact e ▸ hp.choose_spec

theorem level_atTop : Tendsto level atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem winner_exact : ∀ᶠ H : ℕ in atTop, ∀ z : RealZero,
    (winner H = some z ↔ exceptional pageCut H z) ∧
    (winner H = some z → deriv z.chi.LFunction (z.beta:ℂ) ≠ 0) := by
  filter_upwards [level_atTop.eventually DotsPage.landau_page,log_eventually 1] with H hp hl
  have hh (w : RealZero) (hw : exceptional pageCut H w) :
      1-w.beta < DotsPage.width / Real.log (level H) := by
    have hu : Real.log (level H) = AstraCramer.width H := Real.log_exp _
    rw [hu]
    have hW : 0 < AstraCramer.width H := Real.rpow_pos_of_pos (by linarith) _
    exact hw.2.trans_lt (div_lt_div_of_pos_right (half_lt_self DotsPage.width_pos) hW)
  intro z
  refine ⟨⟨winner_valid,?_⟩,fun h => ?_⟩
  · intro hz
    cases he : winner H with
    | none => exact False.elim ((no_winner H).mp he z hz)
    | some u =>
      have h := winner_valid he
      exact congrArg some ((hp u h.1 (hh u h)).2 z hz.1 (hh z hz))
  · have hv := winner_valid h
    exact (hp z hv.1 (hh z hv)).1

def pageData (D X : ℕ) : Option RealZero := winner (spanN D X)

theorem page_data_admissible (D : ℕ) : Admissible D (pageData D) :=
  ⟨pageCut,pageCut_pos,Eventually.of_forall (fun _ _ h => winner_valid h)⟩

theorem page_data_exact {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop, ∀ z : RealZero,
      (pageData D X = some z ↔ exceptional pageCut (spanN D X) z) ∧
      (pageData D X = some z → deriv z.chi.LFunction (z.beta:ℂ) ≠ 0) := by
  have h : Tendsto (spanN D) atTop atTop :=
    tendsto_atTop_mono (span_le hD) tendsto_id
  exact h.eventually winner_exact

/-- Actual GS/Leng integer input reduced to the single von Mangoldt estimate
for the canonical character correction. Not a proof of that last estimate. -/
theorem original_after_page {D r : ℕ} (hD : 1 ≤ D) (hl : Leng D r (pageData D)) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (positive (fun z => theta z - model (upper (2*D*X)) z)) ≤ 1/(Real.log X)^A :=
  original_after_siegel hD (page_data_admissible D) hl A




end DotsPrimeProfile

end

end

-- DotsAPPage
section



noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile
attribute [local instance] RealZero.hq

variable {D X : ℕ} [NeZero d] {a : ZMod d}

omit [NeZero d] in
theorem direct_eq (a : ZMod d) (z : RealZero) (D X N : ℕ) :
    APsum a (sModel D X (some z)) N =
      APsum a (openModel D X) N -
      APsum a (twist (strict (spanN D X)).primesLE z.integralChar z.beta) N := by
  unfold APsum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  have h := congrFun (signed_eq D X z) (1+(i:ℤ))
  rw [Pi.sub_apply,Pi.neg_apply] at h
  exact congrArg (fun x : ℝ => x * residue a (1+i)) (by linarith only [h] :
    sModel D X (some z) (1+i) = openModel D X (1+i) -
      twist (strict (spanN D X)).primesLE z.integralChar z.beta (1+i))

private theorem three_errors {A B C D M E : ℝ}
    (h1 : |A-B| ≤ E) (h2 : |C-D| ≤ E) (h3 : |D-M| ≤ 1) :
    |A-C-(B-M)| ≤ 2*E+1 := by
  obtain ⟨h11,h12⟩ := abs_le.mp h1
  obtain ⟨h21,h22⟩ := abs_le.mp h2
  obtain ⟨h31,h32⟩ := abs_le.mp h3
  exact abs_le.mpr ⟨by linarith only [h11,h22,h32],by linarith only [h12,h21,h31]⟩

private theorem one_error {A B E : ℝ} (h : |A-B| ≤ E) :
    |A - (B-0)| ≤ 2*E+1 := by
  rw [sub_zero]
  linarith only [h,abs_nonneg (A-B)]

private theorem plevel {H : ℕ} (hH : 1 ≤ H) (hu : budget 0 2 ≤ width H)
    (hl : 0 < upper H) : Level (strict H).primesLE (upper H) H (width H) :=
  ⟨fun _ h => (Nat.mem_primesLE.mp h).2,hl,
    fun _ h => (Nat.mem_primesLE.mp h).1.trans (strict_le H),hu,upper_le H,(width_exact hH).le⟩

private theorem sup_atoms {H d : ℕ} [NeZero d] (hr : (d:ℝ) < level H) :
    d.primeFactors ⊆ (strict H).primesLE := by
  intro p hp
  refine (strict_membership H p).mpr ⟨?_,Nat.prime_of_mem_primeFactors hp⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos d)
    (Nat.dvd_of_mem_primeFactors hp))) hr

set_option maxHeartbeats 150000 in
theorem model_ap (ha : IsUnit a) (hH : 1 ≤ spanN D X)
    (hu : budget 0 2 ≤ width (spanN D X))
    (hr : (d:ℝ) < level (spanN D X)) (hN : N ≤ spanN D X) (hn : 1 ≤ N)
    (E : Option RealZero) (he : ∀ z, E = some z → (z.q:ℝ) ≤ level (spanN D X)) :
    |APsum a (sModel D X E) N - APmain a N E| ≤
      2 * apCost (strict (spanN D X)).primesLE (spanN D X) (width (spanN D X)) + 1 := by
  let T := spanN D X
  have hs := sup_atoms hr
  have hd : d ≤ upper T := Nat.le_floor hr.le
  have hp := plevel hH hu (lt_of_lt_of_le (NeZero.pos d) hd)
  have h1 := principal_progression ha hd hs hp hN
  cases E with
  | none =>
    change |APsum a (cramer (strict T).primesLE) N - ((N:ℝ)/d.totient - 0)| ≤ _
    exact one_error h1
  | some z =>
    have hz : z.q ≤ upper T := Nat.le_floor (he z rfl)
    have h2 := signed_progression ha hd hs hp hN z hz
    have h3 := drift_price a z hn
    rw [direct_eq]
    rw [show APmain a N (some z) = _ from (rfl : APmain a N (some z) = (N:ℝ)/d.totient - powerMain z.beta N * ((residueSign a z:ℝ)/d.totient))]
    exact three_errors h1 h2 h3


end DotsRow
end

end

-- DotsAPUniform
section


noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile DotsPrimePower AstraMean.Lattice AstraMean.Cube
attribute [local instance] RealZero.hq

variable {D X : ℕ}

private theorem priced {L B H u : ℝ}
    (hl : 1 ≤ L) (hb : B ≤ L) (hu : 1 ≤ u)
    (hh : Real.exp (u^10) = H) (hc : 289 * L^2 ≤ Real.exp u) :
    2 * (B * (8*H/Real.exp u)) + 1 ≤ H * Real.exp (-(u/2)) := by
  have hs : 17 * L ≤ Real.exp (u/2) := by
    have he : Real.exp (u/2)^2 = Real.exp u := by rw [sq,←Real.exp_add,add_halves]
    nlinarith only [hc,he,Real.exp_pos (u/2)]
  have he : Real.exp u ≤ H := hh ▸ Real.exp_le_exp.mpr (le_self_pow₀ hu (by decide : 10 ≠ 0))
  have hp := (Real.exp_pos u).trans_le he
  have ht := mul_le_mul_of_nonneg_right hs hp.le
  have heq : 2 * (B * (8 * H / Real.exp u)) + 1 = (16 * B * H + Real.exp u) / Real.exp u := by
    have := Real.exp_pos u
    field_simp
    ring
  rw [heq,div_le_iff₀ (Real.exp_pos _),mul_assoc H]
  rw [show Real.exp (-(u/2)) * Real.exp u = Real.exp (u/2) by
    rw [←Real.exp_add];congr 1;ring]
  nlinarith only [ht,mul_le_mul_of_nonneg_right hb hp.le,
    mul_le_mul_of_nonneg_right hl hp.le,he]

/-- Actual common initial-segment asymptotic at all reduced progressions with
step d < exp((log(2DX))^(1/10)), for the same selected zero as in C07.
The factor is the true sharp whole interval and the exact Cramér sieve. -/
theorem page_progressions (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop, ∀ (d : ℕ) [NeZero d], (d:ℝ) < level (spanN D X) →
      ∀ a : ZMod d, IsUnit a → ∀ N : ℕ, 1 ≤ N → N ≤ spanN D X →
      |APsum a (sModel D X (pageData D X)) N - APmain a N (pageData D X)| ≤
        (spanN D X:ℝ) * Real.exp (-(width (spanN D X)/2)) := by
  filter_upwards [level_large (show (0:ℝ)<289 by norm_num) 2,
    large_width (budget 0 2),small_models hD,eventually_ge_atTop 1,log_eventually 1]
    with X hc hw hm hx hl
  intro d _ hr a ha N hn hN
  have hh := span_le hD X
  have hp := hw _ hh
  have hb : base (strict (spanN D X)).primesLE ≤ Real.log X := by
    have he := (le_abs_self _).trans (hm _ (strict_le (spanN D X)) 1)
    rw [model_one] at he
    exact he
  refine (model_ap ha (hx.trans hh) hp hr hN hn _ (fun z e => (winner_valid e).1)).trans ?_
  exact priced hl hb (budget_one hp) (width_exact (hx.trans hh)) ((hc _ hh).trans (upper_le _))


end DotsRow
end

end

-- DotsAPBad
section


noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
attribute [local instance] RealZero.hq
variable {D X : ℕ} [NeZero d] {a : ZMod d}

theorem nonunit_cramer {n : ℕ} (ha : ¬IsUnit (n : ZMod d)) (hr : (d:ℝ) < level H) :
    cramer (strict H).primesLE n = 0 := by
  rw [ZMod.isUnit_iff_coprime] at ha
  obtain ⟨p,hp,hn,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp ha
  have hh := Nat.le_of_dvd (NeZero.pos d) hq
  exact cramer_zero ((strict_membership H p).mpr
    ⟨(Nat.cast_le.mpr hh).trans_lt hr,hp⟩) (by exact_mod_cast hn)

theorem model_nonunit (ha : ¬IsUnit a) (hr : (d:ℝ) < level (spanN D X))
    (E : Option RealZero) (N : ℕ) : APsum a (sModel D X E) N = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases he : ((1+(i:ℤ)):ZMod d) = a
  · have hn : ¬ IsUnit ((1+i:ℕ):ZMod d) := by
      rw [← he] at ha
      simpa using ha
    have hz : openModel D X (1+i) = 0 := by
      rw [show (1+(i:ℤ)) = ((1+i:ℕ):ℤ) by simp]
      exact nonunit_cramer hn hr
    cases E <;> simp [sModel,hz]
  · rw [residue,Int.cast_add,Int.cast_one,ite_eq_right he,mul_zero]

theorem shared_filtration {n : ℕ} (ha : ¬IsUnit (n : ZMod d)) (hn : n ≤ H) (hm : vonMangoldt n ≠ 0) :
    n ∈ (d^(Nat.log 2 H)).divisors := by
  rw [ZMod.isUnit_iff_coprime] at ha
  have hpd : IsPrimePow n := by
    by_contra h
    exact hm (by rw [vonMangoldt_apply,ite_eq_right h])
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hpd
  have he : p ∣ d := hp.dvd_iff_not_coprime.mpr (fun h => ha (h.pow_left k))
  have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hp.two_le k).trans hn)
  exact Nat.mem_divisors.mpr ⟨pow_dvd_pow_of_dvd_of_le he hk,pow_ne_zero _ (NeZero.ne d)⟩

theorem mangoldt_nonunit (ha : ¬ IsUnit a) (hN : N ≤ H) :
    |APsum a mangoldt N| ≤ (Nat.log 2 H:ℝ) * Real.log d := by
  let S := (range N).filter (fun i : ℕ => ((1+i:ℕ):ZMod d) = a ∧ vonMangoldt (1+i) ≠ 0)
  have he : APsum a mangoldt N = ∑ i ∈ S, vonMangoldt (1+i) := by
    unfold APsum S
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have ht : (1+(i:ℤ)).toNat = 1+i := by omega
    unfold mangoldt residue
    rw [ht]
    by_cases h : vonMangoldt (1+i) = 0
    · simp [h]
    simp [h]
  let U := S.image (fun i => 1+i)
  have hU : U ⊆ (d^(Nat.log 2 H)).divisors := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hx,hf⟩ := mem_filter.mp hi
    exact shared_filtration (by rwa [hx]) ((by
      have := mem_range.mp hi
      omega : 1+i ≤ N).trans hN) hf
  have htt : (∑ i ∈ S, vonMangoldt (1+i)) = ∑ i ∈ U, vonMangoldt i :=
    (show ∑ i ∈ U, vonMangoldt i = ∑ i ∈ S, vonMangoldt (1+i) from
      sum_image (fun i _ j _ he => Nat.add_left_cancel he)).symm
  rw [he,htt,abs_of_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg))]
  refine (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => vonMangoldt_nonneg)).trans_eq ?_
  rw [vonMangoldt_sum,Nat.cast_pow,Real.log_pow]



end DotsRow
end

end

-- DotsAPTest
section



noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile DotsPrimePower AstraMean.Lattice
attribute [local instance] RealZero.hq
variable {D X : ℕ}

def APprice (H : ℕ) := (H:ℝ) * Real.exp (-(width H/2))

/-- This is an assertion on primes only. It does not involve a Gowers norm
or a sieve surrogate. It asks for the same C07 real zero on every prefix. -/
def PrimeAP (D : ℕ) : Prop :=
    ∀ᶠ X : ℕ in atTop, ∀ (d : ℕ) [NeZero d], (d:ℝ) < level (spanN D X) →
      ∀ a : ZMod d, IsUnit a → ∀ N : ℕ, 1 ≤ N → N ≤ spanN D X →
      |APsum a mangoldt N - APmain a N (pageData D X)| ≤ APprice (spanN D X)

theorem price_bad :
    ∀ᶠ H : ℕ in atTop, ∀ d : ℕ, 0<d → (d:ℝ) < level H →
      (Nat.log 2 H:ℝ) * Real.log d ≤ APprice H := by
  filter_upwards [level_large (show (0:ℝ)<2 by norm_num) 2,
    large_width 2,eventually_ge_atTop 1] with H hh hu hH
  intro d hd hr
  have ht := hu _ (le_refl H)
  have hx : (2:ℝ)^(Nat.log 2 H) ≤ H := by
    exact_mod_cast Nat.pow_log_le_self 2 (show H ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hl
  have h2 : (Nat.log 2 H:ℝ) ≤ 2*Real.log H := by
    have hm : (0.5:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hl,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 H))]
  have he : 2 * Real.log H ^ 2 ≤ Real.exp (width H) := (hh H le_rfl).trans (upper_le H)
  have hm : width H + width H / 2 ≤ width H ^ 10 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ width H) (by decide : 2 ≤ 10))
    nlinarith
  have h₀ : Real.exp (width H) ≤ APprice H := by
    unfold APprice
    rw [←width_exact (show 0<H from hH),←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hm])
  have h₁ : Real.exp (width H) ≤ (H:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith : width H ≤ width H ^ 10)).trans_eq (width_exact hH)
  have hd' := Real.log_le_log (by positivity) (hr.le.trans h₁)
  exact (mul_le_mul h2 hd' (Real.log_natCast_nonneg _) (by
    have := Real.log_natCast_nonneg H; positivity)).trans
      ((by ring : 2 * Real.log H * Real.log H = 2*Real.log H ^ 2).le.trans (he.trans h₀))

theorem prefix_diff (a : ZMod d) (f g : ℤ → ℝ) (N : ℕ) :
    APsum a (f - g) N = APsum a f N - APsum a g N := by
  simp only [APsum,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem test (hD : 1 ≤ D) (hpr : PrimeAP D) :
    ∀ᶠ X : ℕ in atTop, ∀ (d : ℕ) [NeZero d], (d:ℝ) < level (spanN D X) →
      ∀ a : ZMod d, ∀ N : ℕ, N ≤ spanN D X →
      |APsum a (mangoldt - sModel D X (pageData D X)) N| ≤ 2*APprice (spanN D X) := by
  filter_upwards [page_progressions hD,hpr,((tendsto_atTop_mono (span_le hD)
    tendsto_id).eventually price_bad)] with X hm hp hb
  intro d hd hr a N hn
  have h0 : 0 ≤ APprice (spanN D X) := by unfold APprice;positivity
  by_cases hz : N = 0
  · simpa only [hz,APsum,range_zero,sum_empty,abs_zero] using mul_nonneg
      (show (0:ℝ) ≤ 2 by norm_num) h0
  rw [prefix_diff]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hz
  by_cases ha : IsUnit a
  · rw [two_mul]
    refine (abs_sub_le _ (APmain a N (pageData D X)) _).trans ?_
    rw [abs_sub_comm (APmain ..) _]
    exact add_le_add (hp d hr a ha N hN hn) (hm d hr a ha N hN hn)
  rw [model_nonunit ha hr,sub_zero,two_mul]
  exact ((mangoldt_nonunit ha hn).trans (hb d (NeZero.pos d) hr)).trans (le_add_of_nonneg_right h0)



end DotsRow
end

end

-- DotsAPOne
section


noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile DotsPrimePower AstraMean.Lattice AstraMean.Cube
open DotsCubeDensity
variable {D X : ℕ}

theorem unrestricted (f : ℤ → ℝ) (N : ℕ) :
    APsum (1:ZMod 1) f N = ∑ i ∈ range N, f (1+i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [residue,ite_eq_left (Subsingleton.elim _ _),mul_one]

theorem sum_support (f : ℤ → ℝ) (H : ℕ) :
    ∑ x ∈ AstraMean.short H, support H f x = (APsum (1:ZMod 1) f H:ℂ) := by
  have he : (AstraMean.short H).filter (fun x => 1 ≤ x ∧ x ≤ (H:ℤ)) = Icc 1 (H:ℤ) := by
    ext x
    simp only [AstraMean.short,mem_filter,mem_Icc]
    omega
  simp only [support,realWeight,AstraMean.Cube.restrict]
  rw [←Complex.ofReal_sum,←sum_filter,he,int_range,unrestricted,
    show ((H:ℤ) - 1 + 1).toNat = H by omega]

theorem sum_first (f : ℤ → ℝ) (H : ℕ) :
    ∑ z ∈ valid 1 H, cubeProd f z = |APsum (1:ZMod 1) f H|^2 := by
  rw [show (1:ℕ)=0+1 by rfl,←moment_valid (le_refl H) 0 f,integerMoment,←support,sum_support,
      Complex.norm_real,Real.norm_eq_abs]

theorem first_card (H : ℕ) : ((valid 1 H).card:ℝ) = (H:ℝ)^2 := by
  have hh := sum_first (fun _ => 1) H
  rw [unrestricted] at hh
  simpa [cubeProd] using hh

theorem Uone (H : ℕ) (f : ℤ → ℝ) :
    intervalU 0 H f = |APsum (1:ZMod 1) f H| / H := by
  have he := intervalU_pow 0 H f
  change (intervalU 0 H f)^2 = _ at he
  rw [cubeAverage,show 0+1=1 by rfl,sum_first,first_card,←div_pow] at he
  have ht : 0 ≤ intervalU 0 H f := Real.rpow_nonneg (paper_nonneg ..) _
  exact (sq_eq_sq₀ ht (by positivity)).mp he


end DotsRow
end

end

-- DotsAPDescent
section


noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace DotsRow
variable {q d H Q N L k : ℕ}
open AstraCramer
open AstraLocal (normalizer)
variable {P : Finset ℕ}
variable {u : ℝ}

open DotsPrimeProfile DotsPrimePower AstraMean.Lattice AstraMean.Cube

/-- A terminal discrepancy on one *contiguous* progression (m,n].
We do not assume its residue reduced or its step coprime to the exceptional conductor. -/
def Progression (H : ℕ) (F : ℤ → ℝ) : Prop :=
    ∃ d : ℕ, 0<d ∧ (d:ℝ) < level H ∧ ∃ a : ZMod d, ∃ m n : ℕ, m ≤ n ∧ n ≤ H ∧
      (H:ℝ) * Real.exp (-(width H/4)) < |APsum a F n - APsum a F m|

def target (D X : ℕ) := mangoldt - sModel D X (pageData D X)

/-- NOT a generic inverse theorem for arbitrary functions. This is the
arithmetic descent still needed after the higher-order inverse theorem,
at the actual signed Mangoldt-minus-Siegel input. -/
def Descent (D r : ℕ) : Prop :=
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      C * Real.exp (-((Real.log (spanN D X))^a)) < intervalU r (spanN D X) (target D X) →
      Progression (spanN D X) (target D X)

variable {D X r : ℕ}

theorem no_progression (hD : 1 ≤ D) (hp : PrimeAP D) :
    ∀ᶠ X : ℕ in atTop, ¬ Progression (spanN D X) (target D X) := by
  filter_upwards [test hD hp,large_width 16] with X hh hu
  have hw := hu _ (span_le hD X)
  let H := spanN D X
  have ht : 4 * APprice H ≤ (H:ℝ) * Real.exp (-(width H/4)) := by
    have hs : 4 ≤ Real.exp (width H/4) :=
      (show 4 ≤ width H/4+1 by linarith only [hw]).trans (Real.add_one_le_exp _)
    have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ APprice H by unfold APprice;positivity)
    refine hm.trans_eq ?_
    unfold APprice
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  rintro ⟨d,hd,hr,a,m,n,hm,hn,hg⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  apply hg.not_ge
  exact (abs_sub _ _).trans ((add_le_add (hh d hr a n hn)
    (hh d hr a m (hm.trans hn))).trans (by rw [←add_mul]; norm_num; exact ht))

theorem high_from_ap (hD : 1 ≤ D) (hp : PrimeAP D) (hd : Descent D r) :
    Leng D r (pageData D) := by
  obtain ⟨a,C,ha,hC,h⟩ := hd
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [h,no_progression hD hp] with X he hc
  exact le_of_not_gt (fun hgt => hc (he hgt))

theorem original_from_ap (hD : 1 ≤ D) (hp : PrimeAP D) (hd : Descent D r) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (positive (fun z => theta z - model (upper (2*D*X)) z)) ≤ 1/(Real.log X)^A :=
  original_after_page hD (high_from_ap hD hp hd) A

private theorem threshold (H : ℕ) (hu : 16 ≤ width H) :
    (Real.log (H:ℝ))^((1:ℝ)/20) ≤ width H/4 := by
  have he : ((Real.log (H:ℝ))^((1:ℝ)/20))^2 = width H := by
    rw [←Real.rpow_mul_natCast (Real.log_natCast_nonneg _),width]
    congr 1
    norm_num
  nlinarith only [hu,he]

/-- The zero-step case of descent is an identity; no prime distribution input. -/
theorem descent_first (hD : 1 ≤ D) : Descent D 0 := by
  refine ⟨1/20,1,by norm_num,by norm_num,?_⟩
  filter_upwards [large_width 16,eventually_ge_atTop 1] with X hu hx
  have hw := hu _ (span_le hD X)
  let H := spanN D X
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H from hx.trans (span_le hD X))
  have hr : ((1:ℕ):ℝ) < level H := by
    rw [Nat.cast_one]
    exact Real.one_lt_exp_iff.mpr (by linarith only [hw] : 0 < width H)
  intro he
  refine ⟨1,one_pos,hr,1,0,H,Nat.zero_le _,le_rfl,?_⟩
  rw [Uone,one_mul,lt_div_iff₀ hh,mul_comm] at he
  rw [show APsum (1:ZMod 1) (target D X) 0 = 0 by simp [APsum],sub_zero]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (threshold H hw))) hh.le) he




end DotsRow
end

end

-- DotsCharacterDiagonal
section



noncomputable section
open Finset Filter DirichletCharacter DotsPrimeProfile DotsRow
open scoped Classical BigOperators
namespace DotsCharacter
attribute [local instance] RealZero.hq
variable {d H N D X r : ℕ}


def psiChar (N : ℕ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n:ℂ)

variable [NeZero d] {a : ZMod d}

def projection (a : ZMod d) (v : DirichletCharacter ℂ d → ℂ) :=
    ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * v χ

theorem sum_nat {A : Type} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (1+i) := by
  refine sum_bij' (fun n _ => n-1) (fun i _ => 1+i) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_range];rw [mem_Icc] at hn;omega
  · intro i hi
    rw [mem_range] at hi;rw [mem_Icc];omega
  · intro n hn
    rw [mem_Icc] at hn;omega
  · intro i _
    omega
  · intro n hn
    rw [mem_Icc] at hn;congr 1;omega

theorem projected (ha : IsUnit a) (N : ℕ) :
    projection a (psiChar N) = (d.totient:ℂ) * (APsum a mangoldt N:ℂ) := by
  simp only [projection,psiChar,sum_nat,Finset.mul_sum,APsum,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [sum_char_inv_mul_char_eq ℂ ha]
  have he : ((↑(1+(i:ℤ))):ZMod d) = ((1+i:ℕ):ZMod d) := by simp
  rw [mangoldt,residue,he,show (1+(i:ℤ)).toNat = 1+i by omega]
  by_cases h : a = ((1+i:ℕ):ZMod d)
  · rw [ite_eq_left h,ite_eq_left h.symm]
    simp
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  simp

theorem transfer {s t : ℝ} (ha : IsUnit a) (F G : DirichletCharacter ℂ d → ℂ)
    (hf : projection a F = (d.totient:ℂ) * (s:ℂ))
    (hg : projection a G = (d.totient:ℂ) * (t:ℂ))
    {B : ℝ} (hb : ∀ χ, ‖F χ-G χ‖ ≤ B) :
    |s-t| ≤ B := by
  have hh : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  apply le_of_mul_le_mul_left _ hh
  have h : (d.totient:ℝ) * |s-t| = ‖projection a F - projection a G‖ := by
    rw [hf,hg,←mul_sub,←Complex.ofReal_sub,norm_mul,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs]
  rw [h,projection,projection,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : DirichletCharacter ℂ d, B := by
      refine sum_le_sum fun χ _ => ?_
      rw [←mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb χ)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card,
      card_eq_totient_of_hasEnoughRootsOfUnity]



end DotsCharacter
end

end

-- DotsKernelJoin
section





noncomputable section
open Complex MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Classical
namespace DotsContour
variable {x c b T : ℝ}

open Set DotsCharacter
open scoped ArithmeticFunction.vonMangoldt
variable {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {σ B : ℝ} {w : ℂ}

def tag (χ : DirichletCharacter ℂ q) (σ c T B b : ℝ) (w : ℂ) :=
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Icc σ c ×ℂ Icc (-T) T) ∧
      (∀ s ∈ Icc σ c ×ℂ Icc (-T) T, ‖F s‖ ≤ B) ∧
      ∀ t : ℝ, F (point c t) =
        -logDeriv χ.LFunction (point c t) + w * pole b (point c t)

def charge (x c T σ B : ℝ) :=
    (Real.sqrt 2 / Real.pi) * B * x ^ σ * Real.log (1 + T / σ) +
    ((c - σ) / (Real.pi * T)) * B * x ^ c +
    ((4 / (Real.pi * Real.log 2)) * (x ^ c / (T * (c - 1) ^ 2)) +
      (64 / Real.pi) * (x * (Real.log (2 * x)) ^ 2 / T)) +
    (4*(x^c/(Real.pi*T*Real.log x))+1)

theorem floor_half (N : ℕ) : ⌊(N:ℝ)+1/2⌋₊ = N := by
  refine (Nat.floor_eq_iff (by positivity : 0 ≤ (N:ℝ)+1/2)).2 ?_
  constructor <;> linarith

theorem rectangle_shift {F : ℂ → ℂ} (hx : 1 ≤ x) (hσ : 0 < σ) (hσ' : σ ≤ c)
    (hT : 0 < T) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ F (Icc σ c ×ℂ Icc (-T) T))
    (hb : ∀ s ∈ Icc σ c ×ℂ Icc (-T) T, ‖F s‖ ≤ B) :
    ‖line F x c T‖ ≤ (Real.sqrt 2 / Real.pi) * B * x ^ σ * Real.log (1 + T / σ) +
      ((c - σ) / (Real.pi * T)) * B * x ^ c := by
  apply line_bound hx hσ hσ' hT hB hB hf
  · intro t ht
    exact hb _ ⟨by simp [hσ'],by simpa using ht⟩
  · intro u hu
    exact hb _ ⟨by simpa using hu,by simp [hT.le]⟩
  · intro u hu
    exact hb _ ⟨by simpa using hu,by simp [hT.le]⟩

/-- A single analytic rectangle, with w=1 (real zero), w=0 (no real zero),
or w=-1 (principal pole). The original sharp integer sum is retained. -/
theorem joined (hN : 2 ≤ N) (hc : 1 < c) (hc' : c ≤ 2)
    (hσ : 0<σ) (hσ' : σ ≤ c) (hT : 2 ≤ T) (hB : 0 ≤ B)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hw : ‖w‖ ≤ 1) (ht : tag χ σ c T B b w) :
    ‖psiChar N χ + w * core N b‖ ≤ charge ((N:ℝ)+1/2) c T σ B := by
  let x := (N:ℝ)+1/2
  let a := fun n : ℕ => χ n * (Λ n:ℂ)
  have hx : 1 ≤ x := by
    have ht : (2:ℝ) ≤ N := by exact_mod_cast hN
    unfold x; linarith
  have h₁ := perron_twist_halfInteger_error_le χ hN hc hc' hT
  dsimp only at h₁
  rw [floor_half] at h₁
  rw [show (∑ n ∈ Finset.Icc 1 N, χ n * (Λ n:ℂ)) = psiChar N χ by rfl,
    norm_sub_rev] at h₁
  obtain ⟨F,hf,hf',hr⟩ := ht
  have hT' : 0 < T := by linarith
  have h₂ := rectangle_shift hx hσ hσ' hT' hB hf hf'
  have he : dirichletContourIntegral a x c T = line F x c T - w * line (pole b) x c T := by
    apply line_recover (by linarith) (by linarith) (by linarith) hσ' hT' hf.continuousOn
    intro t
    rw [hr,LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ (by simpa [point] using hc),
      logDeriv,neg_div] <;> rfl
  have h₃ := charge_half (by omega : 1 ≤ N) hb hb' hc hT'
  have hw' : ‖w * (core N b - line (pole b) x c T)‖ ≤ 4*(x^c/(Real.pi*T*Real.log x))+1 := by
    rw [norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans h₃
  rw [show psiChar N χ + w * core N b = line F x c T +
    (psiChar N χ - dirichletContourIntegral a x c T) + w*(core N b-line (pole b) x c T)
    by rw [he]; ring]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₂ h₁)) hw')


end DotsContour
end

end

-- DotsCharacterProject
section


noncomputable section
open Finset Filter DirichletCharacter DotsPrimeProfile DotsRow
open scoped Classical BigOperators
namespace DotsCharacter
attribute [local instance] RealZero.hq
variable {d H N D X r : ℕ}

open DotsSiegel
variable [NeZero d] {a : ZMod d}

def mode (N : ℕ) (z : RealZero) (χ : DirichletCharacter ℂ d) : ℂ :=
  if h : z.q ∣ d then
    if χ = changeLevel h z.chi then (powerMain z.beta N:ℂ) else 0
  else 0

def main (N : ℕ) (E : Option RealZero) (χ : DirichletCharacter ℂ d) : ℂ :=
    (if χ = 1 then (N:ℂ) else 0) - match E with
      | none => 0
      | some z => mode N z χ

theorem reciprocal (ha : IsUnit a) (χ : DirichletCharacter ℂ d)
    (h : χ^2 = 1) : χ a⁻¹ = χ a := by
  have hh : χ a * χ a = 1 := by
    rw [←MulChar.mul_apply,←sq,h,MulChar.one_apply ha]
  calc
    χ a⁻¹ = χ a⁻¹ * (χ a * χ a) := by rw [hh,mul_one]
    _ = _ := by rw [←mul_assoc,←map_mul,ZMod.inv_mul_of_unit _ ha,map_one,one_mul]

theorem lifted_value (ha : IsUnit a) (z : RealZero) (h : z.q ∣ d) :
    (changeLevel h z.chi) a⁻¹ = (residueSign a z:ℂ) := by
  rw [reciprocal ha _ (by rw [←map_pow,quadratic,map_one]),residueSign,
    dite_eq_left h,z.cast_integral]
  exact changeLevel_eq_cast_of_dvd z.chi h ha.unit

theorem carrier (a : ZMod d) (ψ : DirichletCharacter ℂ d) (w : ℂ) :
    projection a (fun χ => if χ = ψ then w else 0) = ψ a⁻¹ * w := by
  simp [projection,mul_ite]

theorem pure (ha : IsUnit a) (N : ℕ) (z : RealZero) :
    projection a (mode N z) =
      (powerMain z.beta N:ℂ) * (residueSign a z:ℂ) := by
  by_cases h : z.q ∣ d
  · rw [show mode N z = (fun χ : DirichletCharacter ℂ d => if χ = changeLevel h z.chi then (powerMain z.beta N:ℂ) else 0) by funext χ; simp only [mode,dite_eq_left h]]
    rw [carrier,lifted_value ha,mul_comm]
  simp [mode,h,residueSign,projection]

theorem main_projection (ha : IsUnit a) (N : ℕ) (E : Option RealZero) :
    projection a (main N E) = (d.totient:ℂ) * (APmain a N E:ℂ) := by
  have hu : IsUnit a⁻¹ := ⟨⟨a⁻¹,a,ZMod.inv_mul_of_unit _ ha,ZMod.mul_inv_of_unit _ ha⟩,rfl⟩
  have hφ : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hs := carrier a 1 (N:ℂ)
  rw [MulChar.one_apply hu,one_mul] at hs
  cases E with
  | none =>
    rw [show (main N none : DirichletCharacter ℂ d → ℂ) = fun χ => if χ = 1 then (N:ℂ) else 0 by funext χ; simp [main]]
    simp only [APmain,sub_zero]
    rw [hs,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
      mul_div_cancel₀ _ hφ]
  | some z =>
    simp only [main,projection,mul_sub,sum_sub_distrib]
    rw [show ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * (if χ=1 then (N:ℂ) else 0) = N from hs,
       show ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * mode N z χ = _ from pure ha N z]
    simp only [APmain,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_intCast]
    field_simp


end DotsCharacter
end

end

-- DotsCharacterPrices
section


noncomputable section
open Finset Filter DirichletCharacter DotsPrimeProfile DotsRow
open scoped Classical BigOperators
namespace DotsCharacter
attribute [local instance] RealZero.hq
variable {d H N D X r : ℕ}

open AstraCramer DotsPrimePower

def small (H : ℕ) := (H:ℝ) * Real.exp (-(width H)^2)

theorem euler_bad :
    ∀ᶠ H : ℕ in atTop, ∀ d : ℕ, 0<d → (d:ℝ) < level H →
      (Nat.log 2 H:ℝ) * Real.log d ≤ small H := by
  filter_upwards [level_large (show (0:ℝ)<2 by norm_num) 2,
    large_width 2,eventually_ge_atTop 1] with H hh hu hH
  intro d hd hr
  have ht := hu _ (le_refl H)
  have hx : (2:ℝ)^(Nat.log 2 H) ≤ H := by
    exact_mod_cast Nat.pow_log_le_self 2 (show H ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hl
  have h2 : (Nat.log 2 H:ℝ) ≤ 2*Real.log H := by
    have hm : (0.5:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hl,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 H))]
  have he : 2 * Real.log H ^ 2 ≤ Real.exp (width H) := (hh H le_rfl).trans (upper_le H)
  have hm : width H + width H ^ 2 ≤ width H ^ 10 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ width H) (by decide : 3 ≤ 10))
    nlinarith [sq_nonneg (width H-1),mul_nonneg (sq_nonneg (width H)) (sub_nonneg.mpr ht)]
  have h₀ : Real.exp (width H) ≤ small H := by
    unfold small
    rw [←width_exact (show 0<H from hH),←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hm])
  have h₁ : Real.exp (width H) ≤ (H:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith [sq_nonneg (width H)] : width H ≤ width H ^ 10)).trans_eq (width_exact hH)
  have hd' := Real.log_le_log (by positivity) (hr.le.trans h₁)
  exact (mul_le_mul h2 hd' (Real.log_natCast_nonneg _) (by
    have := Real.log_natCast_nonneg H; positivity)).trans
      ((by ring : 2 * Real.log H * Real.log H = 2*Real.log H ^ 2).le.trans (he.trans h₀))

theorem four_small (hu : 4 ≤ width H) : 4 * small H ≤ APprice H := by
  unfold small APprice
  rw [mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hx : (4:ℝ) ≤ Real.exp ((width H)^2 - width H/2) :=
    (show 4 ≤ (width H)^2 - width H/2 + 1 by nlinarith).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]; congr 1; ring

theorem residue_small {β : ℝ} (hβ : 1/2 ≤ β) (hN : N ≤ H) (hn : 1 ≤ N)
    (hs : width H ^ 2 ≤ (1-β) * Real.log H) :
    ‖(powerMain β N:ℂ)‖ ≤ 2 * small H := by
  have hb : 0 < β := by linarith
  have hH : (0:ℝ)<H := by exact_mod_cast hn.trans hN
  have he : (N:ℝ)^β ≤ small H := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hN : (N:ℝ) ≤ H) hb.le).trans ?_
    rw [Real.rpow_def_of_pos hH,small]
    conv_rhs => lhs; rw [←Real.exp_log hH]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hs]
  have ht : 1 ≤ (N:ℝ)^β := Real.one_le_rpow (by exact_mod_cast hn) hb.le
  rw [Complex.norm_real,Real.norm_eq_abs,powerMain,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr ht) hb.le),div_le_iff₀ hb]
  nlinarith only [ht,he,mul_le_mul_of_nonneg_left hβ (show 0 ≤ small H by linarith)]


end DotsCharacter
end

end

-- DotsCharacterScale
section


noncomputable section
open Finset Filter DirichletCharacter DotsPrimeProfile DotsRow
open scoped Classical BigOperators
namespace DotsCharacter
attribute [local instance] RealZero.hq
variable {d H N D X r : ℕ}

open AstraCramer

def root (H : ℕ) := Real.sqrt (Real.log H)

theorem width_five (H : ℕ) : root H = width H ^ 5 := by
  unfold root width
  rw [←Real.rpow_mul_natCast (Real.log_natCast_nonneg _), Real.sqrt_eq_rpow]
  congr 1
  norm_num

theorem width_pos (H : ℕ) : 0 ≤ width H := Real.rpow_nonneg (Real.log_natCast_nonneg _) _

theorem root_squared (H : ℕ) : root H ^ 2 = Real.log H :=
  Real.sq_sqrt (Real.log_natCast_nonneg _)

/-- Move square-root-logarithmic savings to the parameter used in the
exact physical progression theorem, with a budget for changing conductor. -/
theorem root_price {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, C * (H:ℝ) * Real.exp (-c * root H) ≤ small H := by
  filter_upwards [large_width 1, large_width (Real.log C),large_width (2/c)]
    with H h1 h₂ h₃
  have h : 1 ≤ width H := h1 _ le_rfl
  have hL : Real.log C ≤ width H ^ 2 :=
    (h₂ _ le_rfl).trans (le_self_pow₀ h (by decide : 2 ≠ 0))
  have hM : 2/c ≤ width H ^ 3 :=
    (h₃ _ le_rfl).trans (le_self_pow₀ h (by decide : 3 ≠ 0))
  rw [div_le_iff₀ hc] at hM
  have hm : Real.log C + -c * root H ≤ -(width H)^2 := by
    rw [width_five]
    linarith only [hL,mul_le_mul_of_nonneg_right hM (sq_nonneg (width H))]
  rw [small,mul_comm C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rwa [←Real.exp_log hC,←Real.exp_add,Real.exp_le_exp]

theorem root_large {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, width H ^ 2 ≤ c * root H := by
  filter_upwards [large_width 1,large_width (1/c)] with H h₁ h₂
  have h : 1 ≤ width H := h₁ _ le_rfl
  have hM : 1/c ≤ width H ^ 3 :=
    (h₂ _ le_rfl).trans (le_self_pow₀ h (by decide : 3 ≠ 0))
  rw [div_le_iff₀ hc] at hM
  rw [width_five]
  linarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg (width H))]

theorem root_range {c : ℝ} (hc : 0<c) (hc' : c ≤ 1/2) :
    ∀ᶠ H : ℕ in atTop, level H ≤ Real.exp (c * root H) ∧
      width H ^ 2 ≤ (2*c/root H) * Real.log H ∧ 2*c/root H ≤ pageCut / width H := by
  filter_upwards [large_width 1,large_width (1/pageCut),root_large hc,
      root_large (show 0 < 2*c by positivity)] with H ho hp h₁ h₂
  have h : 1 ≤ width H := ho _ le_rfl
  have hpos : 0 < root H := by rw [width_five]; positivity
  have h₃ : 1/pageCut ≤ width H ^ 4 :=
    (hp _ le_rfl).trans (le_self_pow₀ h (by decide : 4 ≠ 0))
  rw [div_le_iff₀ pageCut_pos] at h₃
  refine ⟨Real.exp_le_exp.mpr ((le_self_pow₀ h (by decide : 2 ≠ 0)).trans h₁),?_,?_⟩
  · rw [←root_squared H,show 2*c/root H * root H ^ 2 = 2*c*root H by field_simp]
    exact h₂
  · rw [div_le_div_iff₀ hpos (by linarith : 0 < width H),width_five]
    linarith only [mul_le_mul_of_nonneg_right hc' (width_pos H),
      mul_le_mul_of_nonneg_right h₃ (width_pos H)]



end DotsCharacter
end

end

-- DotsKernelGeometry
section


noncomputable section
namespace DotsContour

structure Geometry (H x L a y σ c T R : ℝ) : Prop where
  half : 2 ≤ x
  Hpos : 1 ≤ H
  Llarge : 4 ≤ L
  ylarge : 1 ≤ y
  ymax : y ≤ L
  ysq : y ^ 2 = L
  σlo : 1/2 ≤ σ
  σhi : σ ≤ 1
  clo : 1 < c
  chi : c ≤ 2
  cdiff : c - 1 = 1/L
  Tlarge : 2 ≤ T
  Rlarge : 1 ≤ R
  xlo : x^σ ≤ 2*R
  xhi : x^c ≤ 12*H
  scaled : H/T ≤ R
  xH : x ≤ 2*H
  logx : 1/2 ≤ Real.log x
  log2x : Real.log (2*x) ≤ 2*L
  logT : Real.log (1 + T/σ) ≤ 3*L

variable {H x L a y : ℝ}
theorem geom (hx : 2 ≤ x) (hxH : x ≤ 2*H) (hL : Real.log H = L)
    (hL' : 4 ≤ L) (hy : 1 ≤ y) (hy2 : y^2 = L)
    (ha : 0<a) (ha' : a ≤ 1/2) :
    Geometry H x L a y (1-a/y) (1+1/L) (Real.exp y) (H * Real.exp (-a*y)) := by
  have h : 1 ≤ H := by linarith
  have h₀ : 0 < H := by linarith
  have hx₀ : 0 < x := by linarith
  have h₁ : 0 < L := by linarith
  have hy₀ : 0 < y := by linarith
  have hM : y ≤ L := by nlinarith
  have hlo : 1/2 ≤ 1-a/y := by linarith [div_le_self ha.le hy]
  have hhi : 1-a/y ≤ 1 := sub_le_self _ (by positivity)
  have he : 1+1/L ≤ 2 := by linarith [div_le_one_of_le₀ (by linarith : 1 ≤ L) h₁.le]
  have hT : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hR : H / Real.exp y ≤ H * Real.exp (-a*y) := by
    rw [div_eq_mul_inv,←Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h₀.le
  refine ⟨hx,h,hL',hy,hM,hy2,hlo,hhi,lt_add_of_pos_right _ (by positivity),he,
    by ring,hT,?_,?_,?_,hR,hxH,?_,?_,?_⟩
  · exact le_trans ((one_le_div (Real.exp_pos _)).mpr
      ((Real.exp_le_exp.mpr (hM.trans_eq hL.symm)).trans_eq (Real.exp_log h₀))) hR
  · have hi : H ^ (1-a/y) = H * Real.exp (-a*y) := by
      rw [Real.rpow_def_of_pos h₀]
      conv_rhs => lhs; rw [←Real.exp_log h₀]
      rw [←Real.exp_add,hL,←hy2]
      congr 1
      field_simp; ring
    calc
      _ ≤ (2*H)^(1-a/y) := Real.rpow_le_rpow hx₀.le hxH (by linarith)
      _ = 2^(1-a/y) * (H * Real.exp (-a*y)) := by rw [Real.mul_rpow (by norm_num) h₀.le,hi]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hhi).trans_eq
          (Real.rpow_one _)) (by positivity)
  · have hi : H ^ (1+1/L) = H * Real.exp 1 := by
      rw [Real.rpow_add h₀,Real.rpow_one,Real.rpow_def_of_pos h₀,hL,mul_one_div,div_self h₁.ne']
    calc
      _ ≤ (2*H)^(1+1/L) := Real.rpow_le_rpow hx₀.le hxH (by positivity)
      _ = 2^(1+1/L) * (H * Real.exp 1) := by rw [Real.mul_rpow (by norm_num) h₀.le,hi]
      _ ≤ (2:ℝ)^(2:ℕ) * (H * 3) := by
        have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
        rw [Real.rpow_two] at hz
        exact mul_le_mul hz (mul_le_mul_of_nonneg_left
          (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) h₀.le) (by positivity) (by norm_num)
      _ = _ := by ring
  · exact le_trans (by linarith [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) hx)
  · have hl := Real.log_le_log (by positivity) (show 2*x ≤ 4*H by linarith)
    rw [Real.log_mul (by norm_num) h₀.ne',hL] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  · have hmax : 1 + Real.exp y / (1-a/y) ≤ 3 * Real.exp y := by
      have hv := div_le_div_of_nonneg_left (Real.exp_pos y).le
        (by norm_num : (0:ℝ)<1/2) hlo
      linarith
    have hp : 0 < 1-a/y := by linarith
    have hs := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hs
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]


end DotsContour
end

end

-- DotsKernelPrice
section



noncomputable section
namespace DotsContour

variable {H x L a y σ c T R D : ℝ}

set_option maxHeartbeats 420000 in
theorem charge_geometry (h : Geometry H x L a y σ c T R) (hD : 1 ≤ D) :
    charge x c T σ (D*L) + 1 ≤ (1024 * D) * L^2 * R := by
  rcases h with ⟨hx,hH,hL,_,_,_,hs,_,hc,hc',hc1,hT,hR,hxs,hxc,hr,hxH,hlx,hl2,hlT⟩
  have h₁ : 0 < σ := by linarith
  have h₂ : 0 < T := by linarith
  have h₃ : 0 < L := by linarith
  have h₄ : 0 < R := by linarith
  have h₅ : 0 < D := by linarith
  have h₆ : 0 < x := by linarith
  have h₇ : 0 < Real.log x := by linarith
  have h₈ : 0 < H := by linarith
  have hp := Real.pi_pos
  have hp₁ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hp₂ : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp₃ : 0 < Real.log 2 := by linarith
  have hl : 0 ≤ Real.log (1+T/σ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h22 : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hxt : x^c/T ≤ 12*R := by
    calc
      _ ≤ 12*H/T := div_le_div_of_nonneg_right hxc h₂.le
      _ = 12*(H/T) := by ring
      _ ≤ _ := by gcongr
  have hxt' : x/T ≤ 2*R := by
    calc
      _ ≤ 2*H/T := div_le_div_of_nonneg_right hxH h₂.le
      _ = 2*(H/T) := by ring
      _ ≤ _ := by gcongr
  have hv : Real.sqrt 2 / Real.pi ≤ 1 := by
    rw [div_le_iff₀ hp]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.pi_gt_three]
  have hhor : (c-σ)/Real.pi ≤ 2 := by rw [div_le_iff₀ hp]; linarith
  have ht₁ : 4 / (Real.pi * Real.log 2) ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hp₁,hp₂]
  have ht₂ : 64 / Real.pi ≤ 64 := div_le_self (by norm_num) hp₁
  have ht₃ : 1 / (Real.pi * Real.log x) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hp₁,hlx]
  have hv₁ : (Real.sqrt 2 / Real.pi) * (D*L) * x^σ * Real.log (1+T/σ) ≤
      1 * (D*L) * (2*R) * (3*L) := by gcongr
  have hv₂ : (c-σ)/(Real.pi*T) * (D*L) * x^c ≤ 2*(D*L)*(12*R) := by
    rw [show (c-σ)/(Real.pi*T) * (D*L) * x^c = (c-σ)/Real.pi * (D*L) * (x^c/T) by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhor (by positivity :
      0 ≤ D*L)) (by positivity : 0 ≤ x^c/T)).trans (by gcongr)
  have hv₃ : 4 / (Real.pi * Real.log 2) * (x^c / (T * (c - 1)^2)) ≤
      8*((12*R)*L^2) := by
    rw [hc1, show x^c/(T*(1/L)^2) = (x^c/T)*L^2 by field_simp]
    gcongr
  have hv₄ : 64 / Real.pi * (x * (Real.log (2*x))^2 / T) ≤ 64*((2*R)*(2*L)^2) := by
    rw [show x*(Real.log (2*x))^2/T = x/T*(Real.log (2*x))^2 by ring]
    gcongr
  have hv₅ : 4*(x^c/(Real.pi*T*Real.log x)) ≤ 4*((12*R)*2) := by
    rw [show x^c/(Real.pi*T*Real.log x) = x^c/T*(1/(Real.pi*Real.log x)) by ring]
    gcongr
  unfold charge
  have hu : R ≤ R*L^2 := le_mul_of_one_le_right h₄.le (by nlinarith only [hL])
  have hu' : R*L^2 ≤ D*L^2*R := by
    rw [mul_comm R, mul_assoc D]
    exact le_mul_of_one_le_left (by positivity) hD
  have hu'' : D*L*R ≤ D*L^2*R := by gcongr; nlinarith only [hL]
  linarith only [hv₁,hv₂,hv₃,hv₄,hv₅,hR,hu,hu',hu'']


end DotsContour
end

end

-- DotsCharacterLift
section


noncomputable section
open Finset Filter DirichletCharacter DotsPrimeProfile DotsRow
open scoped Classical BigOperators
namespace DotsCharacter
attribute [local instance] RealZero.hq
variable {d H N D X r : ℕ}


variable {q : ℕ} [NeZero d] [NeZero q]

theorem conductor_match (χ : DirichletCharacter ℂ q) (z : RealZero) (hd : q ∣ d)
    (h : z.q ∣ d) (hh : changeLevel hd χ = changeLevel h z.chi) :
    χ.conductor = z.q := by
  rw [←conductor_changeLevel χ hd, hh, conductor_changeLevel, (isPrimitive_def _).mp z.primitive]

theorem mode_up (N : ℕ) (χ : DirichletCharacter ℂ q) (z : RealZero) (hd : q ∣ d) :
    mode N z (changeLevel hd χ) = mode N z χ := by
  by_cases hq : z.q ∣ q
  · simp only [mode,dite_eq_left hq,dite_eq_left (hq.trans hd),changeLevel_trans _ hq hd,
      (changeLevel_injective hd).eq_iff]
  rw [mode,mode,dite_eq_right hq]
  split
  next h =>
    exact ite_eq_right (fun hh => hq (by
      rw [← conductor_match χ z hd h hh]
      exact χ.conductor_dvd_level))
  · rfl

theorem main_up (N : ℕ) (E : Option RealZero) (χ : DirichletCharacter ℂ q) (hd : q ∣ d) :
    main N E (changeLevel hd χ) = main N E χ := by
  cases E <;> simp only [main,changeLevel_eq_one_iff,mode_up]

open ArithmeticFunction

theorem psi_change (χ : DirichletCharacter ℂ q) (hd : q ∣ d) (hN : N ≤ H) :
    ‖psiChar N (changeLevel hd χ) - psiChar N χ‖ ≤ (Nat.log 2 H:ℝ)*Real.log d := by
  let S := (Icc 1 N).filter fun n : ℕ => ¬IsUnit (n : ZMod d) ∧ vonMangoldt n ≠ 0
  have hs : S ⊆ (d^(Nat.log 2 H)).divisors := by
    intro n hn
    obtain ⟨hn,hu,hv⟩ := mem_filter.mp hn
    exact shared_filtration hu ((mem_Icc.mp hn).2.trans hN) hv
  rw [psiChar,psiChar,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, vonMangoldt n := by
      unfold S
      rw [sum_filter]
      refine sum_le_sum fun n _ => ?_
      by_cases hu : IsUnit (n : ZMod d)
      · have he : changeLevel hd χ (n : ZMod d) = χ n := by
          rw [←hu.unit_spec,changeLevel_eq_cast_of_dvd,hu.unit_spec,ZMod.cast_natCast hd]
        simp [he,hu]
      by_cases h0 : vonMangoldt n = 0
      · simp [h0]
      rw [(changeLevel hd χ).map_nonunit hu,zero_mul,zero_sub,norm_neg,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,
        ite_eq_left ⟨hu,h0⟩]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
    _ ≤ ∑ n ∈ (d^(Nat.log 2 H)).divisors, vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
    _ = _ := by rw [vonMangoldt_sum,Nat.cast_pow,Real.log_pow]



end DotsCharacter
end

end

-- DotsCharacterMatch
section



noncomputable section
open Finset Filter DirichletCharacter DotsPrimeProfile DotsRow
open scoped Classical BigOperators
namespace DotsCharacter
attribute [local instance] RealZero.hq
variable {d H N D X r : ℕ}

open AstraCramer

/-- A one-scale analytic statement. The first branch may not discard
a real zero in the specified right-hand strip. -/
def Rect (H : ℕ) (δ : ℝ) :=
  ∀ (d : ℕ) [NeZero d], (d:ℝ) < level H →
    ∀ (χ : DirichletCharacter ℂ d), χ.IsPrimitive → χ ≠ 1 →
      ∀ N : ℕ, 1 ≤ N → N ≤ H →
        ((∀ β : ℝ, 1-δ ≤ β → β < 1 → χ.LFunction (β:ℂ) ≠ 0) ∧
          ‖psiChar N χ‖ ≤ small H) ∨
        ∃ β : ℝ, 0 < β ∧ 1-δ ≤ β ∧ β < 1 ∧ (∀ n, (χ n).im = 0) ∧
          χ.LFunction (β:ℂ) = 0 ∧
          ‖psiChar N χ + (powerMain β N:ℂ)‖ ≤ small H

def PNT (H : ℕ) :=
  ∀ N : ℕ, 1 ≤ N → N ≤ H →
    ‖psiChar N (1 : DirichletCharacter ℂ 1) - (N:ℂ)‖ ≤ small H

variable {δ : ℝ} [NeZero d] {χ : DirichletCharacter ℂ d}

theorem primitive_hit (z : RealZero) (hp : χ.IsPrimitive) (h : z.q ∣ d)
    (he : χ = changeLevel h z.chi) : χ.LFunction (z.beta:ℂ) = 0 := by
  have hq := congrArg DirichletCharacter.conductor he
  rw [conductor_changeLevel,(isPrimitive_def _).mp hp,(isPrimitive_def _).mp z.primitive] at hq
  subst d
  rw [changeLevel_self] at he
  subst χ
  exact z.zero

theorem mode_zero_of_one (N : ℕ) (z : RealZero) :
    mode N z (1 : DirichletCharacter ℂ d) = 0 := by
  unfold mode
  split
  next h => exact ite_eq_right (fun he => z.nontrivial ((changeLevel_eq_one_iff h).mp he.symm))
  · rfl

theorem mode_far (hn : 1 ≤ N) (hN : N ≤ H) (hu : 4 ≤ width H)
    (hδ : width H ^ 2 ≤ δ * Real.log H)
    (hp : χ.IsPrimitive) {z : RealZero} (hw : winner H = some z)
    (hfree : ∀ β : ℝ, 1-δ ≤ β → β < 1 → χ.LFunction (β:ℂ) ≠ 0) :
    ‖mode N z χ‖ ≤ 2 * small H := by
  have h0 : 0 ≤ 2 * small H := by unfold small; positivity
  by_cases h : z.q ∣ d
  · by_cases he : χ = changeLevel h z.chi
    · rw [mode,dite_eq_left h,ite_eq_left he]
      have hβ : 1/2 ≤ z.beta := by
        have ht := (winner_valid hw).2.trans (div_le_self pageCut_pos.le (by linarith))
        unfold pageCut at ht
        linarith only [ht,DotsPage.width_small]
      have hl : z.beta < 1-δ :=
        lt_of_not_ge (fun hm => hfree _ hm z.right (primitive_hit z hp h he))
      exact residue_small hβ hN hn (hδ.trans (mul_le_mul_of_nonneg_right
        (by linarith only [hl]) (Real.log_natCast_nonneg _)))
    · rwa [mode,dite_eq_left h,ite_eq_right he,norm_zero]
  rwa [mode,dite_eq_right h,norm_zero]

theorem primitive_main (hw : ∀ z : RealZero, winner H = some z ↔ exceptional pageCut H z)
    (hu : 4 ≤ width H) (hδ : width H ^ 2 ≤ δ * Real.log H) (hδ' : δ ≤ pageCut / width H)
    (hr : Rect H δ) (ht : PNT H) (hd : (d:ℝ) < level H) (hp : χ.IsPrimitive)
    (hn : 1 ≤ N) (hN : N ≤ H) :
    ‖psiChar N χ - main N (winner H) χ‖ ≤ 3 * small H := by
  have h0 : 0 ≤ small H := by unfold small; positivity
  have h3 : small H ≤ 3 * small H := by linarith
  by_cases hχ : χ = 1
  · subst χ
    have he : main N (winner H) (1 : DirichletCharacter ℂ d) = N := by
      cases winner H <;> simp only [main,mode_zero_of_one,ite_true,sub_zero]
    rw [he]
    have he' : d = 1 := ((isPrimitive_def _).mp hp).symm.trans conductor_one
    subst d
    exact (ht N hn hN).trans h3
  rw [main.eq_def,ite_eq_right hχ,zero_sub,sub_neg_eq_add]
  rcases hr d hd χ hp hχ N hn hN with ⟨hf,hs⟩ | ⟨β,hb,hb',hb1,hR,hZ,hs⟩
  · cases hz : winner H with
    | none => simpa only [add_zero] using hs.trans h3
    | some z =>
      exact (norm_add_le _ _).trans ((add_le_add hs (mode_far hn hN hu hδ hp hz hf)).trans_eq
        (by ring))
  · let z : RealZero := ⟨d,inferInstance,χ,hχ,hp,hR,β,hb,hb1,hZ⟩
    have he : winner H = some z := (hw z).mpr ⟨hd.le,by change 1-β ≤ _; linarith⟩
    have hm : mode N z χ = (powerMain β N:ℂ) := by
      unfold mode
      rw [dite_eq_left (show z.q ∣ d from dvd_refl d)]
      exact ite_eq_left (changeLevel_self χ).symm
    rw [he]
    change ‖psiChar N χ + mode N z χ‖ ≤ _
    rw [hm]
    exact hs.trans h3


end DotsCharacter
end

end

-- DotsCharacterUnit
section


noncomputable section
open Finset Filter DirichletCharacter DotsPrimeProfile DotsRow
open scoped Classical BigOperators
namespace DotsCharacter
attribute [local instance] RealZero.hq
variable {d H N D X r : ℕ}

open AstraCramer DotsPrimePower AstraMean.Lattice

/-- No upper-analytic fields are bundled into the existence of a real zero. -/
def RightHand : Prop :=
    ∀ᶠ H : ℕ in atTop, ∃ δ : ℝ, width H ^ 2 ≤ δ * Real.log H ∧
      δ ≤ pageCut / width H ∧ Rect H δ

theorem prime_ap (hD : 1 ≤ D) (hp : ∀ᶠ H : ℕ in atTop, PNT H) (hr : RightHand) :
    PrimeAP D := by
  have h : Tendsto (spanN D) atTop atTop := tendsto_atTop_mono (span_le hD) tendsto_id
  filter_upwards [h.eventually hp,h.eventually hr,h.eventually winner_exact,
    h.eventually euler_bad,large_width 4] with X ht hu hw he hw4
  let H := spanN D X
  have hb : 4 ≤ width H := hw4 _ (span_le hD X)
  obtain ⟨δ,hs,hs',hδ⟩ := hu
  intro d hd hr a ha N hn hN
  apply transfer ha (psiChar N) (main N (winner H)) (projected ha N) (main_projection ha N _)
  intro χ
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hl : (χ.conductor:ℝ) < level H :=
    lt_of_le_of_lt (by exact_mod_cast (Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level)
      : (χ.conductor:ℝ) ≤ d) hr
  have h₁ := (psi_change χ.primitiveCharacter χ.conductor_dvd_level hN).trans
    (he d (NeZero.pos d) hr)
  rw [changeLevel_primitiveCharacter] at h₁
  have h₂ := primitive_main (fun z => (hw z).1) hb hs hs' hδ ht hl
    χ.primitiveCharacter_isPrimitive hn hN
  have h₃ := main_up N (winner H) χ.primitiveCharacter χ.conductor_dvd_level
  rw [changeLevel_primitiveCharacter] at h₃
  rw [h₃]
  rw [←sub_add_sub_cancel _ (psiChar N χ.primitiveCharacter) _]
  exact (norm_add_le _ _).trans
    ((add_le_add h₁ h₂).trans ((by ring : small H + 3*small H = 4*small H).le.trans
      (four_small hb)))

theorem original_primitive (hD : 1 ≤ D) (hp : ∀ᶠ H : ℕ in atTop, PNT H)
    (hr : RightHand) (hd : Descent D r) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (positive (fun z => theta z - model (upper (2*D*X)) z)) ≤ 1/(Real.log X)^A :=
  original_from_ap hD (prime_ap hD hp hr) hd A



end DotsCharacter
end

end

-- DotsKernelSaving
section



noncomputable section
open Filter DotsPrimeProfile DotsRow DotsCharacter DotsPrimePower AstraCramer
open AstraMean.Lattice AstraMean.Cube DotsCubeDensity
namespace DotsContour

def safe (H : ℕ) (a D : ℝ) :=
  4 ≤ Real.log H ∧ 1 ≤ root H ∧ 1 ≤ DotsCharacter.small H ∧
    (1024*D) * Real.log H ^ 2 * ((H:ℝ)*Real.exp (-a*root H)) ≤ DotsCharacter.small H

theorem saving {a D : ℝ} (ha : 0 < a) (hD : 1 ≤ D) :
    ∀ᶠ H : ℕ in atTop, safe H a D := by
  filter_upwards [level_large (show 0 < 1024*D by linarith) 2, large_width 2,
      log_eventually 4, root_large (half_pos ha),eventually_ge_atTop 1]
      with H hs hw h4 hr hh
  have h₁ : 2 ≤ width H := hw H le_rfl
  have h₂ : 1 ≤ root H := by
    rw [width_five]; exact one_le_pow₀ (by linarith)
  have hx : 0 < (H:ℝ) := by positivity
  refine ⟨h4,h₂,?_,?_⟩
  · have h : width H ^ 2 ≤ Real.log H := by
      rw [←root_squared,width_five,←pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by decide)
    rw [DotsCharacter.small,show (H:ℝ)*Real.exp (-(width H)^2) = Real.exp (Real.log H + -(width H)^2)
        by rw [Real.exp_add,Real.exp_log hx]]
    exact Real.one_le_exp_iff.mpr (by linarith)
  · have he : (1024*D) * Real.log H ^ 2 ≤ Real.exp (width H) :=
      (hs H le_rfl).trans (upper_le H)
    calc
      _ ≤ Real.exp (width H) * ((H:ℝ)*Real.exp (-a*root H)) := by gcongr
      _ = (H:ℝ) * Real.exp (width H + -a*root H) := by rw [Real.exp_add]; ring
      _ ≤ DotsCharacter.small H := by
        unfold DotsCharacter.small
        gcongr
        nlinarith

variable {d N H : ℕ} [NeZero d] {a D b : ℝ} {w : ℂ} {χ : DirichletCharacter ℂ d}

def tagged (χ : DirichletCharacter ℂ d) (H : ℕ) (a D b : ℝ) (w : ℂ) :=
    tag χ (1 - a/root H) (1 + 1/Real.log H) (Real.exp (root H)) (D*Real.log H) b w

theorem priced (h : safe H a D) (ha : 0<a) (ha' : a≤1/2) (hD : 1≤D)
    (hin : 1 ≤ N) (hN : N ≤ H)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hw : ‖w‖ ≤ 1) (ht : tagged χ H a D b w) :
    ‖psiChar N χ + w * core N b‖ + 1 ≤ DotsCharacter.small H := by
  by_cases hn : N=1
  · subst N
    simpa [psiChar,core] using h.2.2.1
  have hn' : 2 ≤ N := by omega
  have hx : (2:ℝ) ≤ N := by exact_mod_cast hn'
  have hH : (N:ℝ) ≤ H := by exact_mod_cast hN
  have hg := geom (by linarith : (2:ℝ) ≤ (N:ℝ)+1/2)
    (by linarith : (N:ℝ)+1/2 ≤ 2*H) rfl h.1 h.2.1 (root_squared H) ha ha'
  have hc : 0 ≤ D*Real.log H := mul_nonneg (by linarith) (Real.log_natCast_nonneg _)
  have hj := joined hn' hg.clo hg.chi (by linarith [hg.σlo])
    (hg.σhi.trans hg.clo.le) hg.Tlarge hc hb hb' hw ht
  exact (add_le_add_left hj _).trans ((charge_geometry hg hD).trans h.2.2.2)


end DotsContour
end

end

-- DotsKernelCompare
section


noncomputable section
open Filter DotsPrimeProfile DotsRow DotsCharacter DotsPrimePower AstraCramer
namespace DotsContour

def Window (H : ℕ) (a D : ℝ) :=
    tagged (1 : DirichletCharacter ℂ 1) H a D 1 (-1) ∧
    ∀ (d : ℕ) [NeZero d], (d:ℝ) < level H →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
    ((∀ β : ℝ, 1 - 4*a/root H ≤ β → β < 1 → χ.LFunction (β:ℂ) ≠ 0) ∧
      tagged χ H a D 1 0) ∨
    ∃ β : ℝ, 1/2 ≤ β ∧ 1 - 4*a/root H ≤ β ∧ β<1 ∧ (∀ n, (χ n).im = 0) ∧
      χ.LFunction (β:ℂ) = 0 ∧ tagged χ H a D β 1

def ContourInput :=
    ∃ a D : ℝ, 0<a ∧ a≤1/4 ∧ 1≤D ∧ ∀ᶠ H : ℕ in atTop, Window H a D

variable {H N : ℕ} {a D : ℝ}
theorem from_window (h : safe H a D) (ha : 0<a) (ha' : a≤1/4) (hD : 1≤D)
    (hw : Window H a D) : PNT H ∧ Rect H (4*a/root H) := by
  have ha₀ : a ≤ 1/2 := by linarith
  constructor
  · intro N hn hN
    have hs := priced h ha ha₀ hD hn hN (by norm_num : (1:ℝ)/2≤1) le_rfl
      (by simp : ‖(-1:ℂ)‖ ≤ 1) hw.1
    have he : psiChar N (1:DirichletCharacter ℂ 1) - (N:ℂ) =
        psiChar N (1:DirichletCharacter ℂ 1) + -1*core N 1 + (-1) := by
      simp [core]
      ring
    rw [he]
    exact (norm_add_le _ _).trans (by simpa using hs)
  · intro d hd hq χ hc hn N hx hN
    rcases hw.2 d hq χ hc hn with ⟨hz,ht⟩ | ⟨β,hb,hβ,hβ',hr,hz,ht⟩
    · have hs := priced h ha ha₀ hD hx hN (by norm_num) le_rfl (by simp) ht
      simp only [zero_mul,add_zero] at hs
      exact Or.inl ⟨hz, by linarith⟩
    · have hs := priced h ha ha₀ hD hx hN hb hβ'.le (by simp) ht
      rw [one_mul,core] at hs
      exact Or.inr ⟨β,by linarith,hβ,hβ',hr,hz,
        by unfold powerMain; linarith⟩

theorem ap_from_window (hh : ContourInput) {d : ℕ} (hd : 1 ≤ d) :
    PrimeAP d := by
  obtain ⟨a,D,ha,ha',hD,hw⟩ := hh
  have he := (saving ha hD).and hw
  refine prime_ap hd ?_ ?_
  · filter_upwards [he] with H h
    exact (from_window h.1 ha ha' hD h.2).1
  · filter_upwards [he,root_range (show 0<2*a by positivity)
      (by linarith : 2*a≤1/2)] with H h hs
    rw [show 2*(2*a) = 4*a by ring] at hs
    exact ⟨_,hs.2.1,hs.2.2,(from_window h.1 ha ha' hD h.2).2⟩


end DotsContour
end

end

-- DotsWindowTag
section



noncomputable section
open Set DotsPrimeProfile DotsCharacter DirichletCharacter Complex Metric Filter G5.AstraLogDisc
open scoped Classical Topology
namespace DotsWindow
variable {f : ℂ → ℂ} {c α z : ℂ} {B : ℝ}

variable {H d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {a A β : ℝ}

structure Scale (H : ℕ) (a : ℝ) : Prop where
  large : 1 ≤ root H
  pos : 0<a
  guard : radius (root H) a ≤ 1/128
  travel : 1 ≤ a * root H

theorem Scale.width (h : Scale H a) : 1/Real.log H ≤ radius (root H) a := by
  have h₁ : 0<root H := by linarith [h.large]
  rw [radius,←root_squared,div_le_div_iff₀ (by positivity) h₁]
  simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right h.travel h₁.le

theorem Scale.width_pos (h : Scale H a) : 0<radius (root H) a :=
  div_pos h.pos (zero_lt_one.trans_le h.large)

theorem Scale.log_pos (h : Scale H a) : 0 < Real.log H := by
  rw [←root_squared]; exact pow_pos (zero_lt_one.trans_le h.large) _

theorem true_tag (hs : Scale H a) (hA : 0<A)
    (hf : Differentiable ℂ f) (hw : Narrow f (root H) A)
    (hz : Far f (root H) a) {w : ℂ}
    (hr : ∀ s : ℂ, 1<s.re →
       -logDeriv f s = -logDeriv χ.LFunction s + w * DotsContour.pole β s) :
    DotsContour.tagged χ H a (price A a) β w := by
  let σ := 1-a/root H
  let c := 1+1/Real.log H
  let T := height (root H)
  let box := Icc σ c ×ℂ Icc (-T) T
  have hb : box ⊆ band (root H) a := by
    rintro s ⟨⟨hl,_⟩,hu⟩
    have ht : |s.im| ≤ height (root H) := abs_le.mpr hu
    change 1-radius (root H) a ≤ s.re at hl
    exact ⟨by linarith [hs.width_pos],by linarith⟩
  refine ⟨fun s => -logDeriv f s,?_,?_,?_⟩
  · intro s hin
    have hfd : DifferentiableAt ℂ (deriv f) s := ((hf.analyticAt s).deriv).differentiableAt
    exact ((hfd.div (hf s) (hz s (hb hin))).neg).differentiableWithinAt
  · rintro s ⟨⟨hl,hu⟩,ht⟩
    change s.re ≤ 1+1/Real.log H at hu
    rw [norm_neg,←root_squared]
    exact bounded hs.large hs.pos hA hs.guard hw hz hl
      (hu.trans (add_le_add_right hs.width _)) (abs_le.mpr ht)
  · intro t
    apply hr
    have hp := hs.log_pos
    rw [DotsContour.point,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    exact lt_add_of_pos_right _ (by positivity)


end DotsWindow
end

end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
