import ReciprocalSums.CurveModels.CuspPeriod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The assigned primitive has growth O(y^(-4)) on all of H,
without a modular-form input. After any cusp action and inversion of
the nome of width N this is O(log(1/|t|)^8), hence tF tends to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ReciprocalSums.ModularForms.Cusp
open UpperHalfPlane Filter Function.Periodic
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
open scoped MatrixGroups Topology Real

variable {N : ℕ} {b : ℕ → ℤ}

private theorem disk_est (m : ℚ) (hb : Allow N b) (z : ℍ) (n : ℕ) :
    ‖coeff m N b n * (qParam 1 ↑z)^n‖ ≤
      (24 / (2*π)^4 / z.im^4) * (1 / (n:ℝ)^2) := by
  by_cases hn : n = 0
  · subst n
    simp [coeff]
  have hy := z.im_pos
  have hn' : 0 < (n:ℝ) := by positivity
  rw [norm_mul,norm_pow,norm_qParam,div_one,←Real.exp_nat_mul,
    show (n:ℝ)*(-2*π*(z:ℂ).im) = -(2*π*z.im*n) by rw [coe_im];ring,Real.exp_neg]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_coeff m hb n) (by positivity))
  rw [←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp (2*π*z.im*n) (by positivity) 4
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  norm_num [Nat.factorial]
  field_simp
  <;> linarith

theorem all_H (m : ℚ) (hb : Allow N b) (c : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℍ, ‖arg m N b c z‖ ≤ A / z.im^4 := by
  let d (n : ℕ) := 1 / (n:ℝ)^2
  have hs : Summable d := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hp : 0 ≤ ∑' n, d n := tsum_nonneg (fun i => by dsimp [d]; positivity)
  refine ⟨‖c‖ * (24 / (2*π)^4) * (∑' n, d n),by positivity,fun z => ?_⟩
  let K := 24 / (2*π)^4 / z.im^4
  have ht : ‖qParam 1 ↑z‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have he : eichler m N b z = ∑' n, coeff m N b n * (qParam 1 ↑z)^n := by
    simp only [eichler,eichlerDisk,qParam,Complex.ofReal_one,div_one]
  rw [arg,norm_mul,he]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm
    (absolutely m hb ht).norm) (norm_nonneg c))
  have hh := (absolutely m hb ht).norm.tsum_le_tsum (disk_est m hb z) (hs.mul_left K)
  apply le_trans (mul_le_mul_of_nonneg_left hh (norm_nonneg c))
  change ‖c‖ * (∑' n, K * d n) ≤ _
  rw [tsum_mul_left]
  dsimp only [K]
  exact le_of_eq (by ring)

def R (t : ℂ) : ℝ := -Real.log ‖t‖

theorem R_grows : Tendsto R (𝓝[≠] (0:ℂ)) atTop :=
  tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)

private theorem denom_bound (γ : SL(2,ℤ)) (h : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      ‖denom γ (invQParam h t)‖ ≤ B * R t := by
  let W := ‖(h:ℂ) / (2 * π * Complex.I)‖
  refine ⟨‖(γ 1 0:ℂ)‖ * W * 2 + ‖(γ 1 1:ℂ)‖,by unfold W; positivity,?_⟩
  filter_upwards [R_grows.eventually (eventually_ge_atTop 1),
    R_grows.eventually (eventually_ge_atTop π)] with t h₁ h₂
  have hlog : ‖Complex.log t‖ ≤ 2*R t := by
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.log_re,Complex.log_im,abs_of_nonpos (show Real.log ‖t‖ ≤ 0 by
      unfold R at h₁;linarith)]
    unfold R at h₂ ⊢
    linarith [Complex.abs_arg_le_pi t]
  change ‖(γ 1 0:ℝ)*invQParam h t + (γ 1 1:ℝ)‖ ≤ _
  push_cast
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,invQParam,norm_mul]
  change ‖(γ 1 0:ℂ)‖ * (W * ‖Complex.log t‖) + ‖(γ 1 1:ℂ)‖ ≤ _
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog (show 0≤W from norm_nonneg _)) (norm_nonneg _))
      (le_mul_of_one_le_right (norm_nonneg _) h₁))
  exact le_of_eq (by ring)

def at_cusp (F : ℍ → ℂ) (γ : SL(2,ℤ)) (z : ℂ) := F (γ • ofComplex z)

theorem slow_inv {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) (γ : SL(2,ℤ))
    (hF : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℍ, ‖F z‖ ≤ A / z.im^4) :
    Tendsto (fun t => t * cuspFunction h (at_cusp F γ) t) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  obtain ⟨A,hA,hf⟩ := hF
  obtain ⟨B,hB,hd⟩ := denom_bound γ h
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp R_grows).const_mul
    (A * B^8)
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun t => norm_nonneg _
  have hy : Tendsto (fun t => (invQParam h t).im) (𝓝[≠] (0:ℂ)) atTop :=
    tendsto_comap_iff.mp (invQParam_tendsto hh)
  filter_upwards [hd,hy.eventually (eventually_ge_atTop 1),self_mem_nhdsWithin] with t hb' h₁ hn
  have ht0 : t ≠ 0 := hn
  have hp : 0<(invQParam h t).im := lt_of_lt_of_le one_pos h₁
  let z := ofComplex (invQParam h t)
  have he : (z:ℂ) = invQParam h t := by
    exact congrArg (fun w : ℍ => (w:ℂ)) (ofComplex_apply_of_im_pos hp)
  have hz : 1 ≤ z.im := by rw [← coe_im,he];exact h₁
  have hg := hf (γ • z)
  rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,he,div_pow,
    div_div_eq_mul_div,←pow_mul] at hg
  have hf' : ‖F (γ • z)‖ ≤ A*(B*R t)^8 := by
    apply le_trans hg
    apply le_trans (div_le_self (by positivity) (one_le_pow₀ hz))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb' 8) hA
  rw [norm_mul,cuspFunction_eq_of_ne_zero _ _ ht0]
  apply le_trans (mul_le_mul_of_nonneg_left hf' (norm_nonneg t))
  simp only [Function.comp_apply,R,neg_neg,Real.exp_log (norm_pos_iff.mpr ht0)]
  exact le_of_eq (by ring)

end ReciprocalSums.ModularForms.Cusp
