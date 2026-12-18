import DotsCrossKHecke
import DotsCMJets

/-! The actual paired coefficients give a convergent normalized primitive
with rational Taylor coefficients and additive Hecke translation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Series
open Finset
open DotsCurve.Center.Receiver.CM.QSeries (Allow root_filter branch)
open scoped Classical

variable {m : WeierstrassCurve ℚ} {N p q : ℕ} {b : ℕ → ℤ}

def coeff (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℂ := a m N b n / (n:ℂ)
def eichlerDisk (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, coeff m N b n * t^n

theorem norm_coeff (m : WeierstrassCurve ℚ) (hb : Allow N b) (n : ℕ) :
    ‖coeff m N b n‖ ≤ (n:ℝ)^2 := by
  by_cases hn : n=0
  · subst n;simp [coeff]
  rw [coeff,norm_div,Complex.norm_natCast,Complex.norm_intCast,
    div_le_iff₀ (by positivity : (0:ℝ)<n),←pow_succ]
  exact_mod_cast a_bound (m:=m) hb n

theorem absolutely (m : WeierstrassCurve ℚ) (hb : Allow N b) {t : ℂ} (ht : ‖t‖<1) :
    Summable (fun n : ℕ => coeff m N b n * t^n) := by
  refine Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 2 ht) ?_
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (norm_coeff m hb n) (pow_nonneg (norm_nonneg _) _)

/-- This is exactly the weight-2 Hecke relation after a single integration.
It includes n=0 (there is no integration constant). -/
theorem primitive_relation (m : WeierstrassCurve ℚ) (b : ℕ → ℤ) [Fact q.Prime] (h : ¬q∣N)
    (n : ℕ) :
    (q:ℂ)*coeff m N b (q*n) + (if q∣n then coeff m N b (n/q) else 0)
      = (pointTrace m q:ℂ)*coeff m N b n := by
  by_cases hn : n=0
  · subst n; simp [coeff]
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [coeff,a_good h,Nat.cast_mul]
  by_cases hd : q∣n
  · obtain ⟨k,rfl⟩ := hd
    have hq' := (Fact.out : q.Prime).pos
    have hk : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul hn)
    simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ hq',coeff,Int.cast_sub,
      Int.cast_mul, Int.cast_natCast,Nat.cast_mul]
    field_simp; ring
  · simp only [hd,ite_false,sub_zero,add_zero,Int.cast_mul,coeff]
    field_simp

theorem hecke_disk (m : WeierstrassCurve ℚ) (hb : Allow N b) [Fact q.Prime] (hq : ¬q∣N)
    {t ζ : ℂ} (ht : ‖t‖<1) (hz : IsPrimitiveRoot ζ q) :
    eichlerDisk m N b ((t^q)^q) + ∑ i ∈ range q, eichlerDisk m N b (t*ζ^i) =
    (pointTrace m q:ℂ)*eichlerDisk m N b (t^q) := by
  have hp := (Fact.out : q.Prime).pos
  have hj : Function.Injective (fun n : ℕ => q*n) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  have hc (n : ℕ) (hn : n∉Set.range (fun i : ℕ => q*i)) : ¬ q ∣ n :=
    fun h => let ⟨j,hj⟩ := h; hn ⟨j,hj.symm⟩
  have hl {u : ℂ} (hu : ‖u‖<1) : ‖u^q‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu hp.ne'
  have ha : HasSum (fun n : ℕ => (if q∣n then coeff m N b (n/q) else 0)*(t^q)^n)
      (eichlerDisk m N b ((t^q)^q)) := by
    refine (hj.hasSum_iff (fun n hn => ?_)).mp ?_
    · rw [ite_eq_right (hc n hn),zero_mul]
    refine (absolutely m hb (hl (hl ht))).hasSum.congr_fun (fun n => ?_)
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp,
      pow_mul (t^q) q n]
  let f (i n : ℕ) := coeff m N b n * (t*ζ^i)^n
  have hf : HasSum (fun n => ∑ i ∈ range q,f i n)
      (∑ i ∈ range q, eichlerDisk m N b (t*ζ^i)) := by
    refine hasSum_sum (f:=f) (fun i _ => (absolutely m hb ?_).hasSum)
    rw [norm_mul,norm_pow,hz.norm'_eq_one hp.ne',one_pow,mul_one]
    exact ht
  have hs (n : ℕ) :
      (∑ i ∈ range q, f i n) =
      coeff m N b n * (if q∣n then (q:ℂ)*t^n else 0) := by
    unfold f
    rw [←Finset.mul_sum,root_filter hz]
  have hd : HasSum (fun n : ℕ => (q:ℂ)*coeff m N b (q*n) * (t^q)^n)
      (∑ i ∈ range q, eichlerDisk m N b (t*ζ^i)) := by
    refine ((hj.hasSum_iff (f:=fun n => ∑ i ∈ range q,f i n) ?_).mpr hf).congr_fun ?_
    · intro n hn; rw [hs,ite_eq_right (hc n hn),mul_zero]
    intro n
    simp only [Function.comp_apply,hs, dvd_mul_right, ite_true,pow_mul]
    ring
  refine (ha.add hd).unique ?_
  refine ((absolutely m hb (hl ht)).hasSum.mul_left (pointTrace m q:ℂ)).congr_fun ?_
  intro n
  simp only [←mul_assoc,←primitive_relation m b hq]
  ring

open UpperHalfPlane
open scoped Real

def eichler (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (z : ℂ) : ℂ :=
  eichlerDisk m N b (Complex.exp (2 * π * Complex.I * z))

theorem hecke (m : WeierstrassCurve ℚ) (hb : Allow N b) [Fact q.Prime] (hq : ¬q∣N)
    (z : ℍ) : (∑ i, eichler m N b (branch q z i)) =
    (pointTrace m q:ℂ)*eichler m N b z := by
  let t := Function.Periodic.qParam (q:ℝ) (z:ℂ)
  let ζ := Complex.exp (2 * π * Complex.I / q)
  have hq' := (Fact.out : q.Prime).ne_zero
  have hq'' : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq'
  have hz : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp _ hq'
  have ht : ‖t‖<1 := UpperHalfPlane.norm_qParam_lt_one q z
  have htq : t^q = Complex.exp (2*π*Complex.I*z) := by
    unfold t Function.Periodic.qParam
    rw [Complex.ofReal_natCast,←Complex.exp_nat_mul,mul_div_cancel₀ _ hq'']
  have htqq : (t^q)^q = Complex.exp (2*π*Complex.I*((q:ℂ)*z)) := by
    rw [htq,←Complex.exp_nat_mul]
    congr 1; ring
  have he (i : ℕ) : t*ζ^i = Complex.exp (2*π*Complex.I*(((z:ℂ)+(i:ℂ))/(q:ℂ))) := by
    unfold t ζ Function.Periodic.qParam
    rw [Complex.ofReal_natCast,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1; ring
  rw [Fintype.sum_option]
  have hh := hecke_disk m hb hq ht hz
  rw [htqq,htq,←Fin.sum_univ_eq_sum_range] at hh
  simp only [he] at hh
  exact hh

/-- With a *single* period projection and a single differential scale, the
trace relation is addition in the target group, not multiplication of values. -/
theorem hecke_image {G : Type*} [AddCommGroup G] (U : ℂ →+ G) (c : ℂ)
    (m : WeierstrassCurve ℚ) (hb : Allow N b) [Fact q.Prime] (hq : ¬q∣N) (z : ℍ) :
    (∑ i, U (c*eichler m N b (branch q z i))) =
      pointTrace m q • U (c*eichler m N b z) := by
  rw [←map_sum,←Finset.mul_sum,hecke m hb hq,←map_zsmul,zsmul_eq_mul,mul_left_comm c]


end DotsLift.CrossPrime.Triad.Series
namespace DotsLift.CrossPrime.Triad.Series
open DotsCurve.Center.Receiver.CM.QSeries (Allow qt qt_small)
open Filter Topology Metric UpperHalfPlane
open scoped Real

variable {N : ℕ} {b : ℕ → ℤ} {t z c : ℂ}

def eulerForm (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, (a m N b n:ℂ)*t^n

def primeDisk (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, (a m N b n:ℂ)*t^(n-1)

theorem euler_converges (m : WeierstrassCurve ℚ) (hb : Allow N b) (ht : ‖t‖<1) :
    Summable (fun n : ℕ => (a m N b n:ℂ)*t^n) := by
  refine Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 3 ht) ?_
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_intCast]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
  exact_mod_cast a_bound (m:=m) hb n

theorem euler_disk (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (t : ℂ) :
    primeDisk m N b t * t = eulerForm m N b t := by
  rw [primeDisk,←tsum_mul_right]
  refine tsum_congr (fun n => ?_)
  cases n with
  | zero => simp [a_zero]
  | succ n => simp only [Nat.succ_sub_one,pow_succ,mul_assoc]

theorem disk_diff (m : WeierstrassCurve ℚ) (hb : Allow N b) (ht : ‖t‖<1) :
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

theorem disk_analytic (m : WeierstrassCurve ℚ) (hb : Allow N b) (ht : ‖t‖<1) :
    AnalyticAt ℂ (eichlerDisk m N b) t := by
  have hd : DifferentiableOn ℂ (eichlerDisk m N b) (ball 0 1) := by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    exact (disk_diff m hb hx).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball _ (by rwa [mem_ball,dist_zero_right])

theorem disk_zero (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) :
    eichlerDisk m N b 0 = 0 := by
  unfold eichlerDisk
  rw [tsum_eq_single 0]
  · simp [coeff]
  · intro n hn;rw [zero_pow hn,mul_zero]

theorem disk_lead (m : WeierstrassCurve ℚ) (hb : Allow N b) :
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

theorem eichler_analytic (m : WeierstrassCurve ℚ) (hb : Allow N b) (hz : 0<z.im) :
    AnalyticAt ℂ (eichler m N b) z :=
  (disk_analytic m hb (qt_small hz)).comp (show AnalyticAt ℂ qt z from
    (analyticAt_const.mul analyticAt_id).cexp)

theorem eichler_diff (m : WeierstrassCurve ℚ) (hb : Allow N b) (hz : 0<z.im) :
    HasDerivAt (eichler m N b) (2*π*Complex.I*eulerForm m N b (qt z)) z := by
  have hd : HasDerivAt qt (qt z * (2*π*Complex.I)) z :=
    (hasDerivAt_const_mul (2*π*Complex.I)).cexp
  refine ((disk_diff m hb (qt_small hz)).comp z hd).congr_deriv ?_
  rw [←euler_disk]; ring

theorem eichler_taylor (m : WeierstrassCurve ℚ) (hb : Allow N b) (n : ℕ) :
    iteratedDeriv n (eichlerDisk m N b) 0=coeff m N b n * (n.factorial:ℂ) := by
  have h1 : HasFPowerSeriesOnBall (eichlerDisk m N b)
      (.ofScalars ℂ (coeff m N b)) 0 1 := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      lift r to NNReal using hr.ne_top
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [norm_mul,norm_pow] using
        (absolutely m hb (t:=((r:ℝ):ℂ)) (by simpa using hr)).norm
    · simp
    · intro y hy
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
      simpa [eichlerDisk,mul_comm] using (absolutely m hb hy).hasSum
  have h2 := (disk_analytic m hb (t:=0) (by simp)).hasFPowerSeriesAt
  have he : coeff m N b n=iteratedDeriv n (eichlerDisk m N b) 0/(n.factorial:ℂ) := by
    simpa using congr(FormalMultilinearSeries.coeff
      $(h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2) n)
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial:ℂ)≠0)).mp he).symm


theorem rational (m : WeierstrassCurve ℚ) (hb : Allow N b) (i : ℕ) :
    ∃ r : ℚ, iteratedDeriv i (eichlerDisk m N b) 0=(r:ℂ) := by
  rw [eichler_taylor m hb,coeff]
  exact ⟨(a m N b i:ℚ)/(i:ℚ)*(i.factorial:ℚ),by push_cast; rfl⟩

#print axioms hecke_image
#print axioms hecke
#print axioms absolutely
#print axioms disk_lead
#print axioms eichler_analytic
#print axioms eichler_diff
#print axioms rational

end DotsLift.CrossPrime.Triad.Series
