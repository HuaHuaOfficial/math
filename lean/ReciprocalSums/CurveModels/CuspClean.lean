import ReciprocalSums.CurveModels.CuspBound

/-! Actual integral cusp coordinates for the marked primitive.
The possible pole of the primitive is first removed using the polynomial
growth in the branch of log, then a general meromorphic outer coordinate
is allowed. No noncollision or a priori growth at translated cusps. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ReciprocalSums.ModularForms.Cusp
open UpperHalfPlane Filter Function.Periodic
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
open scoped MatrixGroups Topology

variable {N : ℕ} {b : ℕ → ℤ} {m : ℚ} {c : ℂ} {L : PeriodPair}

theorem disk_germ {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) (γ : SL(2,ℤ))
    (hper : Function.Periodic (at_cusp F γ) (h:ℂ))
    (ha : ∀ z : ℍ, A F z)
    (hF : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℍ, ‖F z‖ ≤ A / z.im^4) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∀ z : ℍ, F (γ • z) = B (qParam h ↑z) := by
  let G := cuspFunction h (at_cusp F γ)
  have hd : ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ G t := by
    apply eventually_differentiableAt_cuspFunction_nhds_ne_zero hh hper
    have ht : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with z hz
    exact (show AnalyticAt ℂ (at_cusp F γ) z from
      A.act (z:=⟨z,hz⟩) γ (ha _)).differentiableAt
  let P (t : ℂ) := (t-0) • G t
  have hc : ContinuousAt P 0 := by
    apply continuousAt_iff_punctured_nhds.mpr
    simpa only [P,G,smul_eq_mul,sub_zero,zero_mul] using slow_inv hh γ hF
  have hp : AnalyticAt ℂ P 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
    filter_upwards [hd] with t ht
    exact (differentiableAt_id.sub_const _).smul ht
  refine ⟨dslope P 0,hp.dslope _,fun z => ?_⟩
  rw [show dslope P 0 (qParam h z) = G (qParam h z) from
    dslope_sub_smul_of_ne G (qParam_ne_zero _)]
  dsimp only [G]
  rw [eq_cuspFunction hh.ne' hper]
  simp only [at_cusp,ofComplex_apply]

theorem cusp_germ (hN : 1<N) (hb : Allow N b)
    (hp : Periods N L (fun z => arg m N b c ↑z)) (γ : SL(2,ℤ)) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∀ z : ℍ, arg m N b c ↑(γ • z) = B (qParam N ↑z) := by
  let F := fun z : ℍ => arg m N b c ↑z
  have hper : Function.Periodic (at_cusp F γ) ((N:ℝ):ℂ) := by
    intro w
    by_cases hw : 0<w.im
    · have e : ofComplex (w+((N:ℝ):ℂ)) = shift N (ofComplex w) := by
        apply UpperHalfPlane.ext
        rw [coe_shift,ofComplex_apply_of_im_pos hw,ofComplex_apply_of_im_pos (by simpa using hw)]
        simp
      simp only [at_cusp,e]
      exact cusp_period m hN hb hp _ _
    · have e : ofComplex (w+((N:ℝ):ℂ)) = ofComplex w :=
        ofComplex_apply_eq_of_im_nonpos (by simpa using le_of_not_gt hw) (le_of_not_gt hw)
      simp only [at_cusp,e]
  have ha (z : ℍ) : A F z := by
    unfold A
    apply (arg_holo m hb c _ z.im_pos).congr
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    change arg m N b c w = arg m N b c ↑(ofComplex w)
    rw [ofComplex_apply_of_im_pos hw]
  exact disk_germ (show 0<(N:ℝ) by exact_mod_cast (show 0<N by omega)) γ hper ha (all_H m hb c)

theorem masked (hN : 1<N) (n : ℕ) :
    Tendsto (fun z : ℍ => (ModularForm.discriminant z / qParam N z)^n) atImInfty (𝓝 (0^n)) := by
  have hh : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hq : Tendsto (fun z : ℍ => qParam N z) atImInfty (𝓝 (0:ℂ)) :=
    ((qParam_tendsto hh).comp tendsto_coe_atImInfty).mono_right nhdsWithin_le_nhds
  have hd : Tendsto (fun z : ℍ => ModularForm.discriminant z / qParam N z) atImInfty
      (𝓝 (0:ℂ)) := by
    have he := dlim.mul (hq.pow (N-1))
    rw [zero_pow (show N-1≠0 by omega),mul_zero] at he
    apply he.congr
    intro z
    have h : qq z = qParam N z ^ (N-1) * qParam N z := by
      rw [←pow_succ,Nat.sub_add_cancel (show 1 ≤ N by omega)]
      simp only [qq,qParam,Complex.ofReal_one,Complex.ofReal_natCast,div_one,←Complex.exp_nat_mul,
        mul_div_cancel₀ _ (show (N:ℂ) ≠ 0 by exact_mod_cast (show N≠0 by omega))]
    rw [h,div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ (pow_ne_zero _ (qParam_ne_zero _))]
  exact hd.pow n

theorem finite_outer (hN : 1<N) (hb : Allow N b)
    (hp : Periods N L (fun z => arg m N b c ↑z))
    {U : ℂ → ℂ} (hu : Meromorphic U) :
    finite_cusps (fun z => U (arg m N b c z)) := by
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
    change U (B (qParam N w)) = U (arg m N b c ↑(γ • ofComplex w))
    rw [h,ofComplex_apply_of_im_pos hw]
  · obtain ⟨n,hn⟩ := hm
    let V := fun t : ℂ => t^n * U (B t)
    have hV : AnalyticAt ℂ V 0 := by
      simpa only [V,sub_zero,smul_eq_mul,Function.comp_apply] using hn
    refine ⟨n,?_⟩
    have he := (masked hN n).mul (hV.continuousAt.tendsto.comp
      (hq.mono_right nhdsWithin_le_nhds))
    suffices Tendsto (fun z : ℍ => ModularForm.discriminant z ^ n *
        U (arg m N b c ↑(γ • z))) atImInfty (𝓝 (0^n * V 0)) from this.isBigO_one ℝ
    apply he.congr
    intro z
    simp only [Function.comp_apply,V,h,div_pow,←mul_assoc,div_mul_cancel₀ _
      (pow_ne_zero _ (qParam_ne_zero _))]

end ReciprocalSums.ModularForms.Cusp

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
open ReciprocalSums.ModularForms.Cusp QSeries Velu UpperHalfPlane PeriodPair Filter Topology
open scoped MatrixGroups Classical

variable {N : ℕ} {m δ : ℚ} {b : ℕ → ℤ} {L : PeriodPair} {a d : ℂ}

/-- The only modularity input is a true lattice relation on the original
primitive. Neither the existence of a parametrization, its coordinates,
nor any regularity assumption at the finitely many cusps is an input. -/
theorem param_period (D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d)
    (hm : WP.lam L a d=(m:ℂ)) (hN : 1<N) (hb : Allow N b) (hd : δ ≠ 0)
    (hp : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ,
      arg m N b ((δ:ℂ)/D.r) ↑(γ • z) - arg m N b ((δ:ℂ)/D.r) ↑z ∈ L.lattice) :
    ∃ M : Model, Param M m hN b (periodMap D hm) ((δ:ℂ)/D.r) ∧
      (∀ᶠ z : ℍ in atImInfty, chart M N ↑z 2 ≠ 0 ∧
        periodMap D hm (arg m N b ((δ:ℂ)/D.r) z) ≠ 0) := by
  have h : Periods N L (fun z => arg m N b ((δ:ℂ)/D.r) ↑z) := hp
  refine param_from_cusps D hm hN hb hd hp ?_ ?_
  · refine finite_outer (U:=WP.x L a d) hN hb h ?_
    intro t
    exact ((L.meromorphic_weierstrassP t).sub (.const _ _)).div (.const _ _)
  · refine finite_outer (U:=D.y) hN hb h ?_
    intro t
    exact ((L.meromorphic_derivWeierstrassP t).div (.const _ _)).div (.const _ _)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
set_option format.width 180
