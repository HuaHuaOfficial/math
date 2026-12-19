import ReciprocalSums.ModularProjectors.GoodRecord
import ReciprocalSums.CurveModels.CuspClean
import ReciprocalSums.CMForms.CMCuspDiff

/-! Every cusp of the period lift. A bounded primitive in each
slash chart has zero additive period under the level translation. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.ModularForms.Cusp
open UpperHalfPlane Filter Function.Periodic Projector
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
open scoped MatrixGroups Topology Manifold

variable {N : ℕ} {L : PeriodPair} {F : ℍ → ℂ}

theorem fixed_lift (hf : F ∈ lifted N L) (γ : SL(2,ℤ)) (z : ℍ) :
    F (γ • shift N z) = F (γ • z) := by
  obtain ⟨c,hc⟩ := add_period hf.1.1.continuous hf.2 γ
  have hz := hc 1 z
  rw [one_mul,Nat.cast_one,one_mul] at hz
  apply sub_eq_zero.mp
  rw [hz]
  by_contra h
  obtain ⟨M,A,hb⟩ := isBoundedAtImInfty_iff.mp (hf.1.2 γ)
  let w : ℍ := ⟨((|A|+1:ℝ):ℂ)*Complex.I,by simpa using show (0:ℝ) < |A|+1 from by positivity⟩
  have hw : A ≤ w.im := by
    simpa [w] using le_trans (le_abs_self A) (show |A| ≤ |A|+1 by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt ((M+M)/‖c‖)
  have he : ‖(k:ℂ)*c‖ ≤ M+M := by
    rw [←hc k w]
    exact (norm_sub_le _ _).trans (add_le_add (hb (shift (k*N) w) (by simpa [shift] using hw)) (hb _ hw))
  rw [norm_mul,Complex.norm_natCast] at he
  exact (not_lt.mpr he) ((div_lt_iff₀ (norm_pos_iff.mpr h)).mp hk)

theorem disk_lift (hN : 0<N) (hf : F ∈ lifted N L) (γ : SL(2,ℤ)) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∀ z : ℍ, F (γ • z) = B (qParam N ↑z) := by
  let f := fun z : ℍ => F (γ • z)
  have hper : Function.Periodic (f ∘ ofComplex) ((N:ℝ):ℂ) := by
    intro w
    by_cases hw : 0<w.im
    · have e : ofComplex (w+((N:ℝ):ℂ)) = shift N (ofComplex w) := by
        apply UpperHalfPlane.ext
        rw [coe_shift,ofComplex_apply_of_im_pos hw,ofComplex_apply_of_im_pos (by simpa using hw)]
        simp
      simp only [Function.comp_apply,e]
      exact fixed_lift hf γ _
    · rw [Function.comp_apply,Function.comp_apply,ofComplex_apply_eq_of_im_nonpos
        (by simpa using le_of_not_gt hw : (w+((N:ℝ):ℂ)).im ≤ 0) (le_of_not_gt hw)]
  have ha : MDiff f := fun z => UpperHalfPlane.mdifferentiableAt_iff.mpr
    (AnalyticAt.differentiableAt (A.act (z:=z) γ (a_of_diff hf.1.1 _)))
  have hh : (0:ℝ)<N := by exact_mod_cast hN
  exact ⟨_,analyticAt_cuspFunction_zero hh hper ha (hf.1.2 γ),
    fun z => (UpperHalfPlane.eq_cuspFunction z hh.ne' hper).symm⟩

theorem finite_lift (hN : 1<N) (hf : F ∈ lifted N L)
    {U : ℂ → ℂ} (hu : Meromorphic U) :
    finite_cusps (fun z => U (F (ofComplex z))) := by
  intro γ
  obtain ⟨B,hB,h⟩ := disk_lift (by omega : 0<N) hf γ
  have hm : MeromorphicAt (U ∘ B) 0 := (hu (B 0)).comp_analyticAt hB
  have hh : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hq : Tendsto (fun z : ℍ => qParam N z) atImInfty (𝓝[≠] (0:ℂ)) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  constructor
  · filter_upwards [hq.eventually hm.eventually_analyticAt] with z hz
    have ha : AnalyticAt ℂ (qParam N) ↑z := by
      unfold qParam
      fun_prop
    apply (hz.comp ha).congr
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    change U (B (qParam N w)) = U (F (ofComplex ↑(γ • ofComplex w)))
    rw [ofComplex_apply,h,ofComplex_apply_of_im_pos hw]
  · obtain ⟨n,hn⟩ := hm
    let V := fun t : ℂ => t^n * U (B t)
    have hV : AnalyticAt ℂ V 0 := by
      simpa only [V,sub_zero,smul_eq_mul,Function.comp_apply] using hn
    refine ⟨n,?_⟩
    have he := (masked hN n).mul (hV.continuousAt.tendsto.comp
      (hq.mono_right nhdsWithin_le_nhds))
    suffices Tendsto (fun z : ℍ => ModularForm.discriminant z ^ n *
        U (F (ofComplex ↑(γ • z)))) atImInfty (𝓝 (0^n * V 0)) from this.isBigO_one ℝ
    apply he.congr
    intro z
    simp only [Function.comp_apply,V,ofComplex_apply,h,div_pow,←mul_assoc,div_mul_cancel₀ _
      (pow_ne_zero _ (qParam_ne_zero _))]

end ReciprocalSums.ModularForms.Cusp
end

/-! A first coefficient in the very same marked coordinate
determines the scale of the uniformization. No assumption of algebraicity
of its coordinate functions or of a q-parameterized map is used. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace ReciprocalSums.ModularForms.Projector.Core
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries UpperHalfPlane Filter Topology
open Function.Periodic
open scoped Classical Real
variable {F : ℍ → ℂ} {b : ℕ → ℚ} {r : ℂ} {t : ℂ}

def disk (b : ℕ → ℚ) (t : ℂ) := ∑' n : ℕ, (b n:ℂ) * t^n

lemma real_sum (hr : r≠0) (hs : series (fun n => (b n:ℂ)/r) F) (z : ℍ) :
    HasSum (fun n => (b n:ℂ) * qt z ^n) (r*F z) := by
  refine ((hs z).mul_left r).congr_fun (fun n => ?_)
  field_simp

theorem disk_real (hr : r≠0) (hs : series (fun n => (b n:ℂ)/r) F) (z : ℍ) :
    disk b (qt z) = r*F z := (real_sum hr hs z).tsum_eq

lemma disk_abs (hr : r≠0) (hs : series (fun n => (b n:ℂ)/r) F)
    (ht : ‖t‖<1) : Summable (fun n => (b n:ℂ)*t^n) := by
  by_cases h : t=0
  · subst t
    apply summable_of_ne_finset_zero (s:=({0}:Finset ℕ))
    intro n hn
    rw [zero_pow (show n≠0 by simpa using hn),mul_zero]
  let z : ℍ := ⟨invQParam 1 t,im_invQParam_pos_of_norm_lt_one one_pos ht h⟩
  have he : qt z = t := by
    simpa only [qt,qParam,z,Complex.ofReal_one,div_one] using
      qParam_right_inv (show (1:ℝ) ≠ 0 from one_ne_zero) h
  have h₁ := (real_sum hr hs z).summable
  rwa [he] at h₁

theorem disk_power (hr : r≠0) (hs : series (fun n => (b n:ℂ)/r) F) :
    HasFPowerSeriesOnBall (disk b)
      (.ofScalars ℂ (fun n => (b n:ℂ))) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun ρ hρ => ?_
    lift ρ to NNReal using hρ.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [norm_mul,norm_pow] using
      (disk_abs hr hs (t:=((ρ:ℝ):ℂ)) (by simpa using hρ)).norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, Metric.mem_ball, dist_zero_right] at hy
    simpa [disk,mul_comm] using (disk_abs hr hs hy).hasSum

theorem disk_holo (hr : r≠0) (hs : series (fun n => (b n:ℂ)/r) F) :
    AnalyticAt ℂ (disk b) 0 := (disk_power hr hs).hasFPowerSeriesAt.analyticAt

theorem disk_deriv (hr : r≠0) (hs : series (fun n => (b n:ℂ)/r) F) (n : ℕ) :
    iteratedDeriv n (disk b) 0 = (b n:ℂ)*(n.factorial:ℂ) := by
  have h₁ := disk_power hr hs
  have h₂ := (disk_holo hr hs).hasFPowerSeriesAt
  have he : (b n:ℂ)=iteratedDeriv n (disk b) 0/(n.factorial:ℂ) := by
    simpa using congr(FormalMultilinearSeries.coeff
      $(h₁.hasFPowerSeriesAt.eq_formalMultilinearSeries h₂) n)
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial:ℂ)≠0)).mp he).symm

structure Normal (f : ℂ → ℂ) : Prop where
  holo : AnalyticAt ℂ f 0
  zero : f 0=0
  lead : deriv f 0=1
  expansion : ∀ n : ℕ, ∃ q : ℚ, iteratedDeriv n f 0=(q:ℂ)

def unitDisk (b : ℕ → ℚ) (t : ℂ) := ((b 1:ℂ)⁻¹)*disk b t

theorem normal_disk (hr : r≠0) (hs : series (fun n => (b n:ℂ)/r) F)
    (hz : b 0=0) (ho : b 1≠0) : Normal (unitDisk b) := by
  refine ⟨analyticAt_const.mul (disk_holo hr hs),?_,?_,?_⟩
  · have hu : disk b 0=0 := by simpa [hz] using disk_deriv hr hs 0
    simp [unitDisk,hu]
  · rw [←iteratedDeriv_one]
    unfold unitDisk
    rw [iteratedDeriv_const_mul_field,disk_deriv hr hs]
    simp [ho]
  · intro n
    refine ⟨(b 1)⁻¹ * (b n * (n.factorial:ℚ)),?_⟩
    unfold unitDisk
    rw [iteratedDeriv_const_mul_field,disk_deriv hr hs]
    push_cast
    rfl

theorem no_const {L : PeriodPair} {a d : ℂ} {m : ℚ}
    (D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d) (he : ReciprocalSums.EllipticCurves.Center.Receiver.WP.lam L a d=(m:ℂ))
    (hs : series (fun n => (b n:ℂ)/D.r) F) (ho : b 1≠0) :
    ∃ z w, ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.periodMap D he (F z) ≠
      ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.periodMap D he (F w) := by
  by_contra! h
  have h' := hs.rigid L (c:=F Cusp.base)
    (Eventually.of_forall (fun z =>
      (ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.period_kernel D he _).mp
        (by rw [map_sub,h z Cusp.base,sub_self]))) one_ne_zero
  exact div_ne_zero (by exact_mod_cast ho) D.rne h'

end ReciprocalSums.ModularForms.Projector.Core
end
