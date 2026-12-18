import DotsCMSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-! CP319. The integral of the actual Euler series is a holomorphic local
parameter at the cusp. Its scaled argument cannot lie in any period lattice on
a sufficiently small punctured disk. No modular transformation law is used. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open Filter Topology Metric UpperHalfPlane
open scoped Real

variable {N : ℕ} {b : ℕ → ℤ} {t z c : ℂ}

def eulerForm (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, (a m N b n:ℂ)*t^n

def primeDisk (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, (a m N b n:ℂ)*t^(n-1)

def qt (z : ℂ) : ℂ := Complex.exp (2*π*Complex.I*z)

theorem euler_converges (m : ℚ) (hb : Allow N b) (ht : ‖t‖<1) :
    Summable (fun n : ℕ => (a m N b n:ℂ)*t^n) := by
  refine Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 3 ht) ?_
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_intCast]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
  exact_mod_cast a_bound (m:=m) hb n

theorem euler_disk (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) :
    primeDisk m N b t * t = eulerForm m N b t := by
  rw [primeDisk,←tsum_mul_right]
  refine tsum_congr (fun n => ?_)
  cases n with
  | zero => simp [a_zero]
  | succ n => simp only [Nat.succ_sub_one,pow_succ,mul_assoc]

theorem disk_diff (m : ℚ) (hb : Allow N b) (ht : ‖t‖<1) :
    HasDerivAt (eichlerDisk m N b) (primeDisk m N b t) t := by
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  have hr0 : 0<r := lt_of_le_of_lt (norm_nonneg t) hr
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖r‖<1 by rwa [Real.norm_of_nonneg hr0.le])).mul_right r⁻¹
  have ht' : t ∈ ball (0:ℂ) r := by rwa [mem_ball,dist_zero_right]
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun n : ℕ => fun y : ℂ => coeff m N b n*y^n)
    (g':=fun n : ℕ => fun y : ℂ => (a m N b n:ℂ)*y^(n-1))
    hs isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ ht' (absolutely m hb ht) ht'
  · intro n y _
    have h := ((hasDerivAt_id' y).fun_pow n).const_mul (coeff m N b n)
    rw [mul_one,←mul_assoc] at h
    have h0 : coeff m N b n * (n:ℂ) = (a m N b n:ℂ) := by
      rcases eq_or_ne n 0 with rfl|hn
      · simp [a_zero]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
    rw [h0] at h
    exact h
  · intro n y hy
    rw [mem_ball,dist_zero_right] at hy
    rw [norm_mul,Complex.norm_intCast,norm_pow]
    cases n with
    | zero => simp [a_zero]
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ r, ←mul_assoc _ (r^n) r,
        mul_inv_cancel_right₀ hr0.ne']
      refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg y) hy.le _) (by positivity)
        (by positivity)
      exact_mod_cast a_bound (m:=m) hb (n+1)

theorem disk_analytic (m : ℚ) (hb : Allow N b) (ht : ‖t‖<1) :
    AnalyticAt ℂ (eichlerDisk m N b) t := by
  have hd : DifferentiableOn ℂ (eichlerDisk m N b) (ball 0 1) := by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    exact (disk_diff m hb hx).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball _ (by rwa [mem_ball,dist_zero_right])

theorem disk_zero (m : ℚ) (N : ℕ) (b : ℕ → ℤ) :
    eichlerDisk m N b 0 = 0 := by
  unfold eichlerDisk
  rw [tsum_eq_single 0]
  · simp [coeff]
  · intro n hn;rw [zero_pow hn,mul_zero]

theorem disk_lead (m : ℚ) (hb : Allow N b) :
    HasDerivAt (eichlerDisk m N b) 1 0 := by
  have h : primeDisk m N b 0 = 1 := by
    unfold primeDisk
    rw [tsum_eq_single 1]
    · simp [a_one]
    · intro n hn
      rcases eq_or_ne n 0 with rfl|hn'
      · simp [a_zero]
      rw [zero_pow (show n-1≠0 by omega),mul_zero]
  exact (disk_diff m hb (t:=0) (by simp)).congr_deriv h

theorem disk_off (L : PeriodPair) (m : ℚ) (hb : Allow N b) (hc : c≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), c*eichlerDisk m N b t ∉ L.lattice := by
  have hd := (disk_lead m hb).const_mul c
  have he := (analyticAt_const (v:=c)).mul (disk_analytic m hb (t:=0) (by simp))
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), c*eichlerDisk m N b t ≠0 := by
    refine he.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hh
    have hz := hd.congr_of_eventuallyEq
      (show (fun _ : ℂ => (0:ℂ)) =ᶠ[𝓝 (0:ℂ)] _ from Filter.EventuallyEq.symm hh)
    exact hc (by simpa using hz.unique (hasDerivAt_const _ _))
  have hv := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have ht := hd.continuousAt
  change Tendsto _ _ (𝓝 (c*eichlerDisk m N b 0)) at ht
  rw [disk_zero,mul_zero] at ht
  filter_upwards [hn, (ht.mono_left nhdsWithin_le_nhds).eventually (eventually_mem_set.mpr hv)]
    with t hne hmem
  exact fun hm => hmem ⟨hm,hne⟩

theorem qt_small (hz : 0<z.im) : ‖qt z‖<1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z,hz⟩

theorem eichler_analytic (m : ℚ) (hb : Allow N b) (hz : 0<z.im) :
    AnalyticAt ℂ (eichler m N b) z :=
  (disk_analytic m hb (qt_small hz)).comp (show AnalyticAt ℂ qt z from
    (analyticAt_const.mul analyticAt_id).cexp)

theorem eichler_diff (m : ℚ) (hb : Allow N b) (hz : 0<z.im) :
    HasDerivAt (eichler m N b) (2*π*Complex.I*eulerForm m N b (qt z)) z := by
  have hd : HasDerivAt qt (qt z * (2*π*Complex.I)) z :=
    (hasDerivAt_const_mul (2*π*Complex.I)).cexp
  refine ((disk_diff m hb (qt_small hz)).comp z hd).congr_deriv ?_
  rw [←euler_disk]; ring

end DotsCurve.Center.Receiver.CM.QSeries
#print axioms DotsCurve.Center.Receiver.CM.QSeries.disk_lead
#print axioms DotsCurve.Center.Receiver.CM.QSeries.disk_off
#print axioms DotsCurve.Center.Receiver.CM.QSeries.eichler_analytic
#print axioms DotsCurve.Center.Receiver.CM.QSeries.eichler_diff
end
