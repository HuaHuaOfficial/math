import ReciprocalSums.LevelStructures.CrossKTarget
import ReciprocalSums.CurveModels.CuspClean

/-! Translated cusp control for the same Eichler coefficients.
No implicit regularity assumption on other cusps or on a projected model. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
namespace Series
open WeierstrassCurve ReciprocalSums.EulerFactors.EC
open scoped Classical

private theorem positive_count (p : ℕ) [Fact p.Prime] (M : WeierstrassCurve (ZMod p)) :
    (0:ℤ)<Nat.card M.toAffine.Point := by
  let f : M.toAffine.Point → Option (ZMod p × ZMod p)
    | .zero => none
    | .some x y _ => some (x,y)
  have hi : Function.Injective f := by
    intro P Q
    cases P <;> cases Q <;> simp [f]
  letI := Finite.of_injective f hi
  exact_mod_cast (Nat.card_pos (α:=M.toAffine.Point))

theorem trace_lt (m : WeierstrassCurve ℚ) (q : ℕ) [hq : Fact q.Prime] :
    pointTrace m q < (q:ℤ) + 1 := by
  have hpp : (2:ℤ) ≤ q := by exact_mod_cast hq.out.two_le
  rw [pointTrace,pair_zmod,redPair]
  split
  · rw [Nat.card_zmod]
    exact sub_lt_self _ (positive_count _ _)
  split_ifs <;> simp <;> omega

end Series

namespace ComplexFrame
open UpperHalfPlane Filter Function.Periodic
open ReciprocalSums.ModularForms (A)
open ReciprocalSums.ModularForms.Cusp (Periods at_cusp shift coe_shift vanishing disk_germ masked)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow branch)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (finite_cusps)
open Series
open scoped MatrixGroups Topology Real Classical

variable {N : ℕ} {b : ℕ → ℤ} {α β : ℚ} {c : ℂ} {L : PeriodPair}

private theorem upstairs (α β : ℚ) (hb : Allow N b) (c : ℂ) :
    AnalyticOnNhd ℂ (arg α β N b c) {z : ℂ | 0<z.im} :=
  fun _ hz => analyticAt_const.mul (eichler_analytic (E α β) hb hz)

private theorem disk_est (m : WeierstrassCurve ℚ) (hb : Allow N b) (z : ℍ) (n : ℕ) :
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

theorem all_H (α β : ℚ) (hb : Allow N b) (c : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℍ, ‖arg α β N b c z‖ ≤ A / z.im^4 := by
  let d (n : ℕ) := 1 / (n:ℝ)^2
  have hs : Summable d := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hp : 0 ≤ ∑' n, d n := tsum_nonneg (fun i => by dsimp [d]; positivity)
  refine ⟨‖c‖ * (24 / (2*π)^4) * (∑' n, d n),by positivity,fun z => ?_⟩
  let K := 24 / (2*π)^4 / z.im^4
  have ht : ‖qParam 1 ↑z‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have he : eichler (E α β) N b z = ∑' n, coeff (E α β) N b n * (qParam 1 ↑z)^n := by
    simp only [eichler,eichlerDisk,qParam,Complex.ofReal_one,div_one]
  rw [arg,norm_mul,he]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm
    (absolutely (E α β) hb ht).norm) (norm_nonneg c))
  have hh := (absolutely (E α β) hb ht).norm.tsum_le_tsum (disk_est (E α β) hb z) (hs.mul_left K)
  apply le_trans (mul_le_mul_of_nonneg_left hh (norm_nonneg c))
  change ‖c‖ * (∑' n, K * d n) ≤ _
  rw [tsum_mul_left]
  dsimp only [K]
  exact le_of_eq (by ring)

theorem cusp_period (α β : ℚ) {b : ℕ → ℤ} {c : ℂ} (hN : 1<N) (hb : Allow N b)
    (hp : Periods N L (fun z => arg α β N b c ↑z)) (γ : SL(2,ℤ)) (z : ℍ) :
    arg α β N b c ↑(γ • shift N z) = arg α β N b c ↑(γ • z) := by
  obtain ⟨q,hq,hqN,h⟩ := Nat.exists_prime_gt_modEq_one (k:=N) N (show N≠0 by omega)
  let : Fact q.Prime := ⟨hq⟩
  have hd : (N:ℤ) ∣ (q:ℤ)-1 := by simpa using Nat.modEq_iff_dvd.mp h.symm
  have hn : ¬ q∣N := Nat.not_dvd_of_pos_of_lt (by omega) hqN
  have ht := trace_lt (E α β) q
  have hf : Continuous (fun z : ℍ => arg α β N b c ↑z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (upstairs α β hb c _ z.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  refine vanishing hd hf hp _ ht ?_ γ z
  intro w
  change (∑ i, c * eichler (E α β) N b (branch q ↑w i)) = _ * (c*eichler (E α β) N b w)
  rw [← Finset.mul_sum,hecke (E α β) hb hn]
  ring

theorem cusp_germ (hN : 1<N) (hb : Allow N b)
    (hp : Periods N L (fun z => arg α β N b c ↑z)) (γ : SL(2,ℤ)) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∀ z : ℍ, arg α β N b c ↑(γ • z) = B (qParam N ↑z) := by
  let F := fun z : ℍ => arg α β N b c ↑z
  have hper : Function.Periodic (at_cusp F γ) ((N:ℝ):ℂ) := by
    intro w
    by_cases hw : 0<w.im
    · have e : ofComplex (w+((N:ℝ):ℂ)) = shift N (ofComplex w) := by
        apply UpperHalfPlane.ext
        rw [coe_shift,ofComplex_apply_of_im_pos hw,ofComplex_apply_of_im_pos (by simpa using hw)]
        simp
      simp only [at_cusp,e]
      exact cusp_period α β hN hb hp _ _
    · have e : ofComplex (w+((N:ℝ):ℂ)) = ofComplex w :=
        ofComplex_apply_eq_of_im_nonpos (by simpa using le_of_not_gt hw) (le_of_not_gt hw)
      simp only [at_cusp,e]
  have ha (z : ℍ) : A F z := by
    unfold A
    apply (upstairs α β hb c _ z.im_pos).congr
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    change arg α β N b c w = arg α β N b c ↑(ofComplex w)
    rw [ofComplex_apply_of_im_pos hw]
  exact disk_germ (show 0<(N:ℝ) by exact_mod_cast (show 0<N by omega)) γ hper ha (all_H α β hb c)

theorem finite_outer (hN : 1<N) (hb : Allow N b)
    (hp : Periods N L (fun z => arg α β N b c ↑z))
    {U : ℂ → ℂ} (hu : Meromorphic U) :
    finite_cusps (fun z => U (arg α β N b c z)) := by
  intro γ
  obtain ⟨B,hB,h⟩ := cusp_germ hN hb hp γ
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
    change U (B (qParam N w)) = U (arg α β N b c ↑(γ • ofComplex w))
    rw [h,ofComplex_apply_of_im_pos hw]
  · obtain ⟨n,hn⟩ := hm
    let V := fun t : ℂ => t^n * U (B t)
    have hV : AnalyticAt ℂ V 0 := by
      simpa only [V,sub_zero,smul_eq_mul,Function.comp_apply] using hn
    refine ⟨n,?_⟩
    have he := (masked hN n).mul (hV.continuousAt.tendsto.comp
      (hq.mono_right nhdsWithin_le_nhds))
    suffices Tendsto (fun z : ℍ => ModularForm.discriminant z ^ n *
        U (arg α β N b c ↑(γ • z))) atImInfty (𝓝 (0^n * V 0)) from this.isBigO_one ℝ
    apply he.congr
    intro z
    simp only [Function.comp_apply,V,h,div_pow,←mul_assoc,div_mul_cancel₀ _
      (pow_ne_zero _ (qParam_ne_zero _))]


end ComplexFrame
end ReciprocalSums.CrossPrime.Triad
