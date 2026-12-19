import ReciprocalSums.Descent.FreyCurves.OneForm
import ReciprocalSums.CurveModels.Germs

/-! The pullback primitive is holomorphic at every cusp. No
principal part at a translated cusp is allowed as an extra input. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

open ReciprocalSums.ModularForms.Projector Function.Periodic
open scoped Manifold
variable {I K:ℂ→T} {g φ:ℂ→ℂ} {N:ℕ}

theorem Chart.pull (hf:Chart I F (φ z)) (hp:AnalyticAt ℂ φ z)
    (he:∀ᶠ u in 𝓝 z,Same (K u) (I (φ u))) (hi:∀ᶠ u in 𝓝 (φ z),Cubic a b (I u))
    (hk:∀ᶠ u in 𝓝 z,Cubic a b (K u)) (hg:grad a b (F (φ z))≠0) :
    residue a b I (φ z)*deriv φ z=residue a b K z := by
  have ht : Chart K (F ∘ φ) z := by
    refine ⟨fun i => (hf.1 i).comp hp,hf.2.1,?_⟩
    filter_upwards [he,hp.continuousAt.eventually hf.2.2] with u hu hv using hu.trans hv
  obtain ⟨i,hi'⟩ := index_of_ne hg
  exact (((hf.rate hi hg).comp hf.1 hp.differentiableAt.hasDerivAt).coord
    (i:=i) hi').trans ((ht.rate hk hg).coord (i:=i) hi').symm

def topHalf := comap Complex.im atTop

lemma topHalf_high {p:ℂ→Prop} (h:∀ᶠ u in topHalf,p u) :
    ∃r:ℝ,∀u:ℂ,r<u.im→p u := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨r,fun u hu => hr u.im hu.le u rfl⟩

lemma topHalf_cluster {p:ℂ→Prop} (h:∀ᶠ u in topHalf,p u) :
    ∀ᶠ u in topHalf, ∀ᶠ w in 𝓝 u,p w := by
  obtain ⟨r,hr⟩ := topHalf_high h
  have h' : Tendsto Complex.im topHalf atTop := tendsto_comap
  filter_upwards [h'.eventually (eventually_gt_atTop r)] with u hu
  exact (isOpen_lt continuous_const Complex.continuous_im).eventually_mem hu |>.mono hr

lemma topHalf_constant (hd:∀ᶠ u in topHalf,HasDerivAt g 0 u) :
    ∃c:ℂ,∀ᶠ u in topHalf,g u=c := by
  obtain ⟨r,hr⟩ := topHalf_high hd
  have hc : Convex ℝ {x:ℂ|r<x.im} := convex_halfSpace_gt Complex.imLm.isLinear r
  obtain ⟨c,hc⟩ := (isOpen_lt continuous_const Complex.continuous_im).exists_is_const_of_deriv_eq_zero
    hc.isPreconnected (f:=g) (fun x hx => (hr x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hr x hx).deriv)
  have h' : Tendsto Complex.im topHalf atTop := tendsto_comap
  exact ⟨c,(h'.eventually (eventually_gt_atTop r)).mono hc⟩

lemma Gamma.cubic_of_high {r:ℝ} (hr:0<r) (hf:Gamma F 0)
    (hc:∀ᶠ u:ℍ in atImInfty,Cubic a b (F (qParam r u))) :
    ∀ᶠ t in 𝓝 0,Cubic a b (F t) := by
  have x := hf 0
  have y := hf 1
  have t := hf 2
  have h := ((((y.pow 2).mul t).add ((x.mul y).mul t)).sub (((x.pow 3).add
    ((analyticAt_const (v:=a) |>.mul (x.pow 2)).mul t)).add
      ((analyticAt_const (v:=b) |>.mul x).mul (t.pow 2))))
  rcases h.eventually_eq_zero_or_eventually_ne_zero with ho|hn
  · exact ho.mono fun _ hh => sub_eq_zero.mp hh
  obtain ⟨z,he,hne⟩ := (hc.and (((qParam_tendsto hr).comp tendsto_coe_atImInfty).eventually hn)).exists
  exact (hne (sub_eq_zero.mpr he)).elim

def act (γ:SL(2,ℤ)) (z:ℂ) : ℂ := ↑(γ • ofComplex z)

lemma act_analytic (γ:SL(2,ℤ)) (hz:0<z.im) : AnalyticAt ℂ (act γ) z :=
  UpperHalfPlane.analyticAt_smul (g:=(γ:GL (Fin 2) ℝ)) (by
    change 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val
    rw [Matrix.SpecialLinearGroup.det_mapGL,Units.val_one]
    exact zero_lt_one) ⟨z,hz⟩

theorem Diagram.end_primitive (h:Diagram a b N J) (hb:b≠0) (hn:(4*a+1)^2≠64*b)
    (hg:∀z:ℂ,0<z.im→HasDerivAt g (form a b J z) z)
    {r:ℝ} (hr:0<r) (γ:SL(2,ℤ)) (hf:Gamma F 0) (hv:F 0≠0)
    (he:∀ᶠ u:ℍ in atImInfty,Same (J (γ • u)) (F (qParam r u))) :
    ∃ (f:ℂ→ℂ) (c:ℂ), f 0=0 ∧ AnalyticAt ℂ f 0 ∧
      (∀ᶠ t in 𝓝 0,HasDerivAt f (residue a b F t) t) ∧
      (∀ᶠ u:ℍ in atImInfty,g (γ • u:ℍ)=f (qParam r u)+c) := by
  have hc := hf.cubic_of_high hr (he.mono fun u hu => hu.symm.cubic (h.curve _))
  have hh : Chart F F 0 := ⟨hf,hv,Eventually.of_forall fun _ => Same.refl _⟩
  obtain ⟨f,h₀,hf',hd⟩ := primitive_ball (hh.analytic hc (smooth hb hn hc.self_of_nhds hv))
  let B := J ∘ ofComplex
  let K := B ∘ act γ
  have hK : ∀u,Cubic a b (K u) := fun _ => h.curve _
  have be : ∀ᶠ u in topHalf,Same (K u) (F (qParam r u)) := by
    have hd' : Tendsto Complex.im topHalf atTop := tendsto_comap
    filter_upwards [tendsto_comap_im_ofComplex.eventually he,hd'.eventually
      (eventually_gt_atTop 0)] with u hu hu'
    simpa only [K,B,act,Function.comp_apply,ofComplex_apply,ofComplex_apply_of_im_pos hu'] using hu
  have hq := (qParam_tendsto hr).mono_right nhdsWithin_le_nhds
  have hpos : Tendsto Complex.im topHalf atTop := tendsto_comap
  have hv' : ∀ᶠ u in topHalf, HasDerivAt (fun w => g (act γ w)-f (qParam r w)) 0 u := by
    filter_upwards [topHalf_cluster be,hpos.eventually (eventually_gt_atTop 0),
      hq.eventually (eventually_eventually_nhds.mpr hc),hq.eventually hh.eventually,
      hq.eventually hd] with u hu hp hcu hhu hdu
    have ha := act_analytic γ hp
    have hqa : AnalyticAt ℂ (qParam r) u := by unfold qParam; fun_prop
    have hp' : 0<(act γ u).im := (γ • ofComplex u:ℍ).im_pos
    obtain ⟨A,hA⟩ := h.local_chart _ hp'
    have hy : Chart B A (act γ u) := hA
    have hz := hy.pull ha (K:=K) (Eventually.of_forall fun _ => Same.refl _)
      (Eventually.of_forall fun _ => h.curve _) (Eventually.of_forall hK)
      (smooth hb hn (hy.2.2.self_of_nhds.symm.cubic (h.curve _)) hy.2.1)
    have hw := hhu.pull hqa hu hcu (Eventually.of_forall hK)
      (smooth hb hn hcu.self_of_nhds hhu.2.1)
    have hw' : form a b J (act γ u)*deriv (act γ) u -
        residue a b F (qParam r u)*deriv (qParam r) u=0 := sub_eq_zero.mpr (hz.trans hw.symm)
    exact (((hg _ hp').comp u ha.differentiableAt.hasDerivAt).sub
      (hdu.comp u hqa.differentiableAt.hasDerivAt)).congr_deriv hw'
  obtain ⟨c,hc'⟩ := topHalf_constant hv'
  refine ⟨f,c,h₀,hf',hd,?_⟩
  filter_upwards [tendsto_coe_atImInfty.eventually hc'] with u hu
  simpa only [act,ofComplex_apply,sub_eq_iff_eq_add',Function.comp_apply] using hu

theorem Diagram.mild (h:Diagram a b N J) (hb:b≠0) (hn:(4*a+1)^2≠64*b)
    (hg:∀z:ℂ,0<z.im→HasDerivAt g (form a b J z) z) :
    (fun u:ℍ => g u)∈ReciprocalSums.ModularForms.Projector.mild := by
  refine ⟨primitive_MD hg,?_⟩
  intro γ
  obtain ⟨F,k,hk,hf,hv,he⟩ := h.cusps γ
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  obtain ⟨f,c,_,ha,_,he'⟩ := h.end_primitive hb hn hg hk' γ hf hv he
  have hq := ((qParam_tendsto hk').comp tendsto_coe_atImInfty).mono_right nhdsWithin_le_nhds
  have ht := ha.continuousAt.tendsto.comp hq
  have hτ : Tendsto (fun z:ℍ => g (γ • z:ℍ)) atImInfty (𝓝 (f 0+c)) :=
    (ht.add_const c).congr' (he'.mono fun _ hu => hu.symm)
  obtain ⟨r,hh⟩ := (atImInfty_mem _).mp (hτ.norm.eventually (gt_mem_nhds (lt_add_one _)))
  exact isBoundedAtImInfty_iff.mpr ⟨_,r,fun z hz => (hh z hz).le⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
end

/-! Rationality of the normalized integral is deduced, not assumed.
The denominator in the local chart is a unit at [0:1:0]. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

open ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector Function.Periodic
open scoped Manifold
variable {f g:ℂ→ℂ} {N:ℕ}

lemma jet_add (hf:RJet f) (hg:RJet g) : RJet (fun z => f z+g z) := by
  simpa only [Rat.cast_zero,zero_sub,sub_neg_eq_add] using hf.sub ((RJet.const 0).sub hg)

lemma jet_deriv (hf:RJet f) : RJet (deriv f) :=
  ⟨hf.an.deriv,fun n => by rw [←iteratedDeriv_succ'];exact hf.rat (n+1)⟩

lemma jet_cancel {w:ℂ→ℂ} (hf:AnalyticAt ℂ f 0) (hg:RJet g)
    (hn:g 0≠0) (hw:RJet w) (he:(fun z => f z*g z) =ᶠ[𝓝 0] w) : RJet f := by
  refine ⟨hf,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    choose! u hu using ih
    choose v hv using hg.rat
    obtain ⟨r,hr⟩ := hw.rat n
    have hb : g 0=(v 0:ℂ) := by simpa using hv 0
    have hk := he.iteratedDeriv_eq n
    rw [hr,iteratedDeriv_fun_mul hf.contDiffAt hg.an.contDiffAt,Finset.sum_range_succ,
      Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero] at hk
    let S := ∑ i ∈ Finset.range n,(n.choose i:ℚ)*u i*v (n-i)
    have hS : (S:ℂ)= ∑ i ∈ Finset.range n,
        (n.choose i:ℂ)*iteratedDeriv i f 0*iteratedDeriv (n-i) g 0 := by
      unfold S
      push_cast
      exact Finset.sum_congr rfl (fun i hi => by rw [hu i (Finset.mem_range.mp hi),hv])
    refine ⟨(r-S)/v 0,?_⟩
    rw [Rat.cast_div,Rat.cast_sub,←hb,eq_div_iff hn,hS]
    linear_combination hk

lemma jet_residue {a b:ℤ} (hf:∀i:Fin 3,RJet (fun t => F t i))
    (hv:Same (F 0) ![0,1,0]) (hc:∀ᶠ t in 𝓝 0,Cubic (a:ℂ) (b:ℂ) (F t)) :
    RJet (residue a b F) := by
  have hy : grad a b (F 0) 2≠0 := by
    obtain ⟨c,hn,h⟩ := hv
    simp [grad,h,hn]
  have hn : grad a b (F 0)≠0 := fun h => hy (congrFun h 2)
  have hg : Chart F F 0 := ⟨fun i => (hf i).an,hv.left_ne
    (fun h => one_ne_zero (α:=ℂ) (congrFun h 1)),Eventually.of_forall fun _ => Same.refl _⟩
  have grad₂ : RJet (fun z => grad a b (F z) 2) := by
    have h := ((jet_add ((hf 1).pow 2) ((hf 0).mul (hf 1))).sub
      ((RJet.const (a:ℚ)).mul ((hf 0).pow 2))).sub
        (((RJet.const (2*(b:ℚ))).mul (hf 0)).mul (hf 2))
    push_cast at h
    exact h
  refine jet_cancel (hg.analytic hc hn) grad₂ hy (((hf 0).mul (jet_deriv (hf 1))).sub
    ((hf 1).mul (jet_deriv (hf 0)))) ?_
  filter_upwards [hg.eventually,eventually_eventually_nhds.mpr hc,
    grad₂.an.continuousAt.eventually_ne hy] with u hu he hn'
  exact (congrFun (hu.rate he (fun h => hn' (congrFun h 2))) 2).symm

lemma jet_primitive (hf:AnalyticAt ℂ f 0) (h₀:f 0=0) (hg:RJet g)
    (hd:∀ᶠ u in 𝓝 0,HasDerivAt f (g u) u) : RJet f := by
  refine ⟨hf,fun n => ?_⟩
  cases n with
  | zero => exact ⟨0,by simp [h₀]⟩
  | succ n =>
    have he : deriv f =ᶠ[𝓝 0] g := hd.mono fun _ h => h.deriv
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq]
    exact hg.rat n

theorem normalized {a b:ℤ} (h:Diagram (a:ℂ) (b:ℂ) N J)
    (hb:(b:ℂ)≠0) (hn:(4*(a:ℂ)+1)^2≠64*b) :
    ∃ (g f:ℂ→ℂ), (∀z:ℂ,0<z.im→HasDerivAt g (form a b J z) z) ∧
      RJet f ∧ f 0=0 ∧ (∀ᶠ u:ℍ in atImInfty,g u=f (qParam 1 u)) := by
  obtain ⟨F,hF,hv,hr,he⟩ := h.origin
  have he' : ∀ᶠ u:ℍ in atImInfty, Same (J ((1:SL(2,ℤ))•u)) (F (qParam 1 u)) := by simpa only [one_smul] using he
  obtain ⟨f,c,h₀,hf,hg,hh⟩ := h.end_primitive hb hn (fun _ hz => h.primitive hb hn hz)
    one_pos 1 hF (hv.left_ne (fun h => one_ne_zero (α:=ℂ) (congrFun h 1))) he'
  have hc := hF.cubic_of_high one_pos (he.mono fun t ht => ht.symm.cubic (h.curve _))
  refine ⟨fun z => integrated (form a b J) z-c,f,fun z hz =>
    (h.primitive hb hn hz).sub_const c,jet_primitive hf h₀
      (jet_residue (fun i => ⟨hF i,hr i⟩) hv hc) hg,h₀,?_⟩
  filter_upwards [hh] with u hu
  simpa only [one_smul,sub_eq_iff_eq_add] using hu

theorem periodic_one (hg:∀z:ℂ,0<z.im→AnalyticAt ℂ g z)
    (he:∀ᶠ u:ℍ in atImInfty,g u=f (qParam 1 u)) :
    Periodic ((fun u:ℍ => g u) ∘ ofComplex) (↑(1:ℝ)) := by
  obtain ⟨r,hr⟩ := (atImInfty_mem _).mp he
  have hp : ∀u:ℂ, 0<u.im → g (u+1)=g u := by
    have h₁ : AnalyticOnNhd ℂ (fun z => g (z+1)) {z:ℂ|0<z.im} :=
      fun z hz => AnalyticAt.comp (f:=fun z:ℂ => z+1) (x:=z)
        (hg (z+1) (by simpa using hz)) (analyticAt_id.add analyticAt_const)
    have h₂ : AnalyticOnNhd ℂ g {z:ℂ|0<z.im} := fun z hz => hg z hz
    let w : ℂ := (max 0 r+1:ℝ)*Complex.I
    have hw : max 0 r<w.im := by simp [w]
    have hw' : 0<w.im := (le_max_left _ _).trans_lt hw
    have hq : (fun z => g (z+1)) =ᶠ[𝓝 w] g := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with z hz
      change max 0 r < z.im at hz
      have h₀ : 0<z.im := (le_max_left 0 r).trans_lt hz
      have h₃ : r<z.im := (le_max_right 0 r).trans_lt hz
      have hz' := hr ⟨z+1,by simpa using h₀⟩ (show r≤(z+1).im by simpa using h₃.le)
      change g (z+1)=g z
      refine hz'.trans (Eq.trans ?_ (hr ⟨z,h₀⟩ h₃.le).symm)
      congr 1
      change qParam 1 (z+1)=qParam 1 z
      simp only [qParam,Complex.ofReal_one,div_one,mul_add,mul_one,
        Complex.exp_add,Complex.exp_two_pi_mul_I]
    exact fun _ hu => h₁.eqOn_of_preconnected_of_eventuallyEq h₂
      (convex_halfSpace_im_gt 0).isPreconnected hw' hq hu
  intro z
  rw [Complex.ofReal_one]
  by_cases hz:0<z.im
  · simp only [Function.comp_apply,ofComplex_apply_of_im_pos hz,
      ofComplex_apply_of_im_pos (show 0<(z+1).im by simpa using hz)]
    exact hp _ hz
  have h : ofComplex (z+1)=ofComplex z := ofComplex_apply_eq_of_im_nonpos
    (by simpa using le_of_not_gt hz) (le_of_not_gt hz)
  rw [Function.comp_apply,Function.comp_apply,h]

lemma cusp_series {G:ℍ→ℂ} (hG:MDiff G) (hb:IsBoundedAtImInfty G)
    (hp:Periodic (G ∘ ofComplex) (↑(1:ℝ))) (hf:RJet f)
    (he:∀ᶠ u:ℍ in atImInfty,G u=f (qParam 1 u)) :
    UpperHalfPlane.cuspFunction 1 G =ᶠ[𝓝 0] f := by
  have ha := UpperHalfPlane.analyticAt_cuspFunction_zero (f:=G) (h:=1) one_pos hp hG hb
  suffices e : ∀ᶠ t in 𝓝 (0:ℂ), (UpperHalfPlane.cuspFunction 1 G - f) t=0 from
    e.mono fun _ h' => sub_eq_zero.mp h'
  apply (ha.sub hf.an).eventually_eq_zero_or_eventually_ne_zero.resolve_right
  intro hn
  have hq : Tendsto (fun z:ℍ => qParam 1 z) atImInfty (𝓝[≠] 0) :=
    (qParam_tendsto (show (0:ℝ)<1 from one_pos)).comp tendsto_coe_atImInfty
  obtain ⟨z,hz,hne⟩ := (he.and (hq.eventually hn)).exists
  have e : UpperHalfPlane.cuspFunction 1 G (qParam 1 z)=G z :=
    UpperHalfPlane.eq_cuspFunction (f:=G) z one_ne_zero hp
  exact hne (sub_eq_zero.mpr (e.trans hz))

lemma series_of_jet {G:ℍ→ℂ} (hG:MDiff G) (hb:IsBoundedAtImInfty G)
    (hp:Periodic (G ∘ ofComplex) (↑(1:ℝ))) (hf:RJet f) (hz:f 0=0)
    (hc:UpperHalfPlane.cuspFunction 1 G =ᶠ[𝓝 0] f) :
    ∃ b:ℕ→ℚ,b 0=0 ∧ series (fun n => (b n:ℂ)) G := by
  choose c h' using hf.rat
  have hi : (c 0:ℂ)=0 := (h' 0).symm.trans (by simp [hz])
  refine ⟨fun n => (n.factorial:ℚ)⁻¹*c n,?_,?_⟩
  · simp [Rat.cast_eq_zero.mp hi]
  intro z
  have he : qParam 1 z=CM.QSeries.qt z := by
    simp only [qParam,CM.QSeries.qt,Complex.ofReal_one,div_one]
  have hh := UpperHalfPlane.hasSum_qExpansion (f:=G) (h:=1) one_pos hp hG hb z
  refine hh.congr_fun (fun n => ?_)
  rw [UpperHalfPlane.qExpansion_coeff,hc.iteratedDeriv_eq,h',smul_eq_mul,he]
  simp only [Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast]

theorem expand (h:∀z:ℂ,0<z.im→AnalyticAt ℂ g z) (hf:RJet f) (hz:f 0=0)
    (he:∀ᶠ u:ℍ in atImInfty,g u=f (qParam 1 u))
    (hm:(fun u:ℍ => g u)∈mild) :
    ∃ b:ℕ→ℚ,b 0=0 ∧ series (fun n => (b n:ℂ)) (fun u:ℍ => g u) := by
  let G := fun u:ℍ => g u
  have hb : IsBoundedAtImInfty G := by
    unfold IsBoundedAtImInfty G
    simpa only [one_smul] using hm.2 1
  have hp := periodic_one h he
  exact series_of_jet (G:=G) hm.1 hb hp hf hz (cusp_series (G:=G) hm.1 hb hp hf he)

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
end
