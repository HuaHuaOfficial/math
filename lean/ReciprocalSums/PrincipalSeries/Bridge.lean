import ReciprocalSums.PrincipalSeries.Fibre

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

import ReciprocalSums.PrincipalSeries.Jet

import Mathlib.Analysis.Meromorphic.Order


/-! # From the true good-prime equation to the parabolic return -/

/-!
# A cusp with zero additive translate and positive height gain

For τ ↦ τ/(1−Mτ), the preimage of infinity is 1/M. We use its
full horodisc, not a discretized subset of the unit circle.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
open UpperHalfPlane ReciprocalSums.ModularForms.Projector Filter Real Matrix
open scoped Classical MatrixGroups Topology
variable {M:ℕ} {F:ℍ→ℂ}

def turn (M:ℕ) : SL(2,ℤ) := ⟨!![1,0;-(M:ℤ),1],by simp [Matrix.det_fin_two]⟩

lemma turn_S (M:ℕ) : turn M * ModularGroup.S =
    ModularGroup.S * ModularGroup.T^(M:ℤ):=by
  ext i j
  change ((!![1,0;-(M:ℤ),1]:Matrix (Fin 2) (Fin 2) ℤ)*(!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℤ)) i j =
    ((!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℤ)*
      ((ModularGroup.T^(M:ℤ):SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ)) i j
  rw [ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem return_zero (hf:F∈mild) (h:AdditiveLaw M F) (z:ℍ) : F (turn M • z)=F z:=by
  obtain ⟨t,ht⟩:=h (turn M) (show (M:ℤ)∣-(M:ℤ) from dvd_neg.mpr (dvd_refl _))
  let G:ℍ→ℂ:=fun w=> F (ModularGroup.S • w)
  obtain ⟨B,A,ha⟩:=isBoundedAtImInfty_iff.mp (show IsBoundedAtImInfty G from hf.2 ModularGroup.S)
  let w:ℍ:=⟨Complex.I * ((|A|+1:ℝ):ℂ),by simp;positivity⟩
  have hw:A≤w.im:=by
    change A≤(Complex.I*((|A|+1:ℝ):ℂ)).im
    simpa using (show A≤|A|+1 by linarith [le_abs_self A])
  let g:=ModularGroup.T ^ (M:ℤ)
  have hs (y:ℍ):G (g • y)=G y+t:=by
    unfold G g
    rw [←mul_smul,←turn_S,mul_smul,ht]
  have hi (n:ℕ) : G (g^n • w)=G w+(n:ℂ)*t ∧ (g^n • w).im=w.im:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ',mul_smul,hs,ih.1,Nat.cast_succ,add_mul,one_mul,add_assoc]
      exact ⟨rfl,(by unfold g;rw [modular_T_zpow_smul,vadd_im];exact ih.2)⟩
  suffices he:t=0 by rw [ht,he,add_zero]
  by_contra he
  have hpos:=norm_pos_iff.mpr he
  obtain ⟨n,hn⟩:=exists_nat_gt ((B+‖G w‖)/‖t‖)
  have h1:=ha (g^n • w) (by rw [(hi n).2];exact hw)
  have h2:‖G (g^n • w)-G w‖≤B+‖G w‖:=le_trans (norm_sub_le _ _) (add_le_add h1 le_rfl)
  rw [(hi n).1,add_sub_cancel_left,norm_mul,Complex.norm_natCast] at h2
  rw [div_lt_iff₀ hpos] at hn
  linarith

def cuspQ (z:ℂ) := Complex.exp (2*π*Complex.I*z)
def apex (M:ℕ) := cuspQ (M:ℂ)⁻¹
def rate (M:ℕ) : ℝ := π^2/(2*M^2)

lemma cusp_norm (z:ℂ) : ‖cuspQ z‖=Real.exp (-2*π*z.im) :=by
  rw [cuspQ,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

lemma apex_norm (M:ℕ) : ‖apex M‖=1:=by
  rw [apex,cusp_norm]
  simp

lemma chart_norm {p:ℂ} (h:‖p‖<1) :
    ((1+p)/(1-p)).re*‖p-1‖^2=1-‖p‖^2 :=by
  have hd:1-p≠0:=sub_ne_zero.mpr (by intro e;rw [←e,norm_one] at h;exact lt_irrefl _ h)
  rw [norm_sub_rev,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
    Complex.div_re,←add_div,div_mul_cancel₀ _ (Complex.normSq_pos.mpr hd).ne']
  simp [Complex.normSq_apply]
  ring

lemma log_height {p:ℂ} (h:‖p‖<1) (H:4<((1+p)/(1-p)).re) :
    p≠0 ∧ Complex.log p≠0 ∧
    ((1+p)/(1-p)).re*‖Complex.log p‖^2 ≤ -8*Real.log ‖p‖:=by
  have hp:p≠0:=by intro e;subst p;norm_num at H
  have hh:0<‖p‖:=norm_pos_iff.mpr hp
  have hl:Complex.log p≠0:=by
    intro e
    have h1:Real.log ‖p‖=0:=by rw [←Complex.log_re,e,Complex.zero_re]
    exact (Real.log_neg hh h).ne h1
  have h0:=chart_norm h
  have hh1:‖p-1‖ ≤ 1/2:=by
    by_contra! he
    have hy:=mul_le_mul_of_nonneg_right H.le (sq_nonneg ‖p-1‖)
    nlinarith [sq_nonneg ‖p‖]
  have ha:=Complex.norm_log_one_add_half_le_self hh1
  rw [show 1+(p-1)=p by ring] at ha
  have hb:‖Complex.log p‖≤2*‖p-1‖:=by linarith [norm_nonneg (p-1)]
  have hx:‖Complex.log p‖^2≤4*‖p-1‖^2:=by
    calc
      _≤(2*‖p-1‖)^2:=pow_le_pow_left₀ (norm_nonneg _) hb _
      _=_:=by ring
  refine ⟨hp,hl,?_⟩
  calc
    _ ≤ ((1+p)/(1-p)).re*(4*‖p-1‖^2):=mul_le_mul_of_nonneg_left hx (by linarith)
    _ =4*(1-‖p‖^2):=by rw [←h0];ring
    _ ≤ _:=by nlinarith [Real.log_le_sub_one_of_pos hh,sq_nonneg (‖p‖-1)]

lemma shifted {p:ℂ} (hp:p≠0) (h:‖p‖<1) (M:ℕ) :
    ∃z:ℍ, (z:ℂ)=(M:ℂ)⁻¹+Complex.log p/(2*π*Complex.I) ∧
      cuspQ z=apex M*p:=by
  let z:ℂ:=(M:ℂ)⁻¹+Complex.log p/(2*π*Complex.I)
  have ht:(2*π*Complex.I:ℂ)≠0:=mul_ne_zero
    (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hz:cuspQ z=apex M*p:=by
    unfold z cuspQ apex
    rw [mul_add,mul_div_cancel₀ _ ht,Complex.exp_add,Complex.exp_log hp]
    rfl
  have he:‖cuspQ z‖<1:=by rw [hz,norm_mul,apex_norm,one_mul];exact h
  rw [cusp_norm,←Real.exp_zero,Real.exp_lt_exp] at he
  have hi:0<z.im:=by nlinarith [Real.pi_pos]
  exact ⟨⟨z,hi⟩,rfl,hz⟩

lemma turn_formula (M:ℕ) (z:ℍ) :
    ((turn M • z:ℍ):ℂ)=(z:ℂ)/(-(M:ℂ)*z+1):=by
  rw [coe_specialLinearGroup_apply]
  simp [turn]

lemma turn_norm (hM:0<M) {z:ℍ} {p:ℂ} (hl:Complex.log p≠0)
    (hz:(z:ℂ)=(M:ℂ)⁻¹+Complex.log p/(2*π*Complex.I)) :
    ‖cuspQ (turn M • z:ℍ)‖=
      Real.exp (4*π^2/(M:ℝ)^2*Real.log ‖p‖/‖Complex.log p‖^2):=by
  let u:ℂ:=2*π*Complex.I
  have hu:u≠0:=mul_ne_zero (mul_ne_zero two_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hw:(M:ℂ)≠0:=Nat.cast_ne_zero.mpr hM.ne'
  have hq:-(M:ℂ)*(z:ℂ)+1=-(M:ℂ)*Complex.log p/u:=by
    change (z:ℂ)=(M:ℂ)⁻¹+Complex.log p/u at hz
    rw [hz]
    field_simp
    ring
  have hs:u^2= -((4*π^2:ℝ):ℂ):=by
    unfold u
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  have he:u*((turn M • z:ℍ):ℂ)=
      -u/(M:ℂ)+((4*π^2/(M:ℝ)^2:ℝ):ℂ)/Complex.log p:=by
    rw [turn_formula,hq]
    have hr:((4*π^2:ℝ):ℂ)= -u^2:=by linear_combination hs
    rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,hr]
    change (z:ℂ)=(M:ℂ)⁻¹+Complex.log p/u at hz
    rw [hz]
    field_simp
    ring
  rw [cuspQ,Complex.norm_exp]
  congr 1
  change (u*((turn M • z:ℍ):ℂ)).re=_
  rw [he,Complex.add_re]
  have ht:(-u/(M:ℂ)).re=0:=by simp [u,Complex.div_re]
  rw [ht,zero_add,Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero,
    Complex.log_re,Complex.normSq_eq_norm_sq]

theorem rechart (hM:0<M) {q:ℂ} (h:‖q‖<1)
    (hP:4<((apex M+q)/(apex M-q)).re) :
    ∃z:ℍ,cuspQ z=q ∧
      ‖cuspQ (turn M • z:ℍ)‖ ≤ Real.exp (-(rate M)*((apex M+q)/(apex M-q)).re) :=by
  let p:=q/apex M
  have he:apex M≠0:=by intro h0;simpa [h0] using apex_norm M
  have heq:apex M*p=q:=mul_div_cancel₀ _ he
  have hn:‖p‖<1:=by unfold p;rw [norm_div,apex_norm,div_one];exact h
  have hr:(apex M+q)/(apex M-q)=(1+p)/(1-p):=by
    calc
      _=(apex M*(1+p))/(apex M*(1-p)):=by rw [mul_add,mul_sub,mul_one,heq]
      _=_:=mul_div_mul_left _ _ he
  rw [hr] at hP ⊢
  obtain ⟨hp,hl,hb⟩:=log_height hn hP
  obtain ⟨z,hz,hc⟩:=shifted hp hn M
  refine ⟨z,hc.trans heq,?_⟩
  rw [turn_norm hM hl hz,Real.exp_le_exp]
  have hm:(0:ℝ)<M:=by exact_mod_cast hM
  have ht:=norm_pos_iff.mpr hl
  unfold rate
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg π)]

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
end

/-!
# Returning the actual marked coordinate across a horodisc

No modular parametrization or lattice-period law is assumed. A bounded
additive primitive supplies exactly the parabolic return needed to propagate
the same integral germ. The meromorphic identity theorem transports any
relation at the cusp through the full unit disc.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
open ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector Metric PeriodPair Filter UpperHalfPlane
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens ReciprocalSums.EllipticCurves.Center.Receiver.CM
open scoped Classical Topology Real
variable {M N:ℕ} {m:ℚ} {L:PeriodPair} {α β:ℂ}
    (P:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) {U:ℂ→ℂ}

def form (m:ℚ) (N:ℕ) (z:ℍ) := QSeries.eichler m N 0 z

lemma uAt_eq (m:ℚ) (N:ℕ) (z:ℍ) :
    uAt P m N (cuspQ z) = ((amp m N:ℂ)/P.r)*form m N z := rfl

lemma cuspQ_ne (z:ℍ) : cuspQ z≠0 := Complex.exp_ne_zero _

lemma cuspQ_small (z:ℍ) : ‖cuspQ z‖<1:=by
  rw [cusp_norm,Real.exp_lt_one_iff]
  have h:=z.im_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) h

theorem cusp_return (hM:0<M) (hf:form m N∈mild) (h:AdditiveLaw M (form m N))
    (hU:∀z:ℍ, U (cuspQ z)/cuspQ z=jv z) :
    ∃ ζ:ℂ, ‖ζ‖=1 ∧ ∃ a b:ℝ,0<a ∧ ∀ q:ℂ, ‖q‖<1 → b < a*((ζ+q)/(ζ-q)).re →
       ∃w:ℂ,w≠0 ∧ ‖w‖≤Real.exp (b-a*((ζ+q)/(ζ-q)).re) ∧
         U q/q=U w/w ∧ V P m N q/q^2=V P m N w/w^2:=by
  have ha:0<rate M:=by unfold rate; positivity
  refine ⟨apex M,apex_norm M,rate M,rate M*4,ha,?_⟩
  intro q hq hP
  obtain ⟨z,rfl,hz⟩:=rechart hM hq ((mul_lt_mul_iff_right₀ ha).mp hP)
  refine ⟨cuspQ (turn M • z:ℍ),cuspQ_ne _,hz.trans (Real.exp_le_exp.mpr ?_),?_,?_⟩
  · rw [neg_mul];linarith
  · rw [hU,hU,jv_fixed]
  · rw [V_eval P m N (cuspQ_ne z),V_eval P m N (cuspQ_ne (turn M • z)),
      uAt_eq,uAt_eq,return_zero hf h]

open Polynomial

def specialized (Q:Polynomial (Polynomial ℂ)) (u v:ℂ→ℂ) (t:ℂ) :=
  (Q.map (evalRingHom (u t))).eval (v t)

lemma specialized_meromorphic (Q:Polynomial (Polynomial ℂ)) {u v:ℂ→ℂ}
    {q:ℂ} (hu:MeromorphicAt u q) (hv:MeromorphicAt v q) :
    MeromorphicAt (specialized Q u v) q :=by
  unfold specialized
  simp only [Polynomial.eval_map,eval₂_eq_sum,Polynomial.sum_def,coe_evalRingHom]
  have inner (f:Polynomial ℂ) : MeromorphicAt (fun t=>f.eval (u t)) q:=by
    simp only [eval_eq_sum,Polynomial.sum_def]
    exact MeromorphicAt.fun_sum (s:=f.support) (G:=fun j t=>f.coeff j * u t ^ j)
      (fun j _ => (MeromorphicAt.const (f.coeff j) q).mul (hu.pow j))
  exact MeromorphicAt.fun_sum (s:=Q.support)
    (G:=fun i t=>(Q.coeff i).eval (u t) * v t ^ i)
    (fun i _ => (inner (Q.coeff i)).mul (hv.pow i))

lemma specialized_continuous (Q:Polynomial (Polynomial ℂ)) {u v:ℂ→ℂ}
    {q:ℂ} (hu:ContinuousAt u q) (hv:ContinuousAt v q) :
    ContinuousAt (specialized Q u v) q :=by
  unfold specialized
  simp only [Polynomial.eval_map,eval₂_eq_sum,Polynomial.sum_def,coe_evalRingHom]
  fun_prop

theorem global_identity (Q:Polynomial (Polynomial ℂ)) {u v:ℂ→ℂ}
    (hu:MeromorphicOn u (ball 0 1)) (hv:MeromorphicOn v (ball 0 1))
    (hh:∀ᶠ t in 𝓝[≠] (0:ℂ), (Q.map (evalRingHom (u t))).eval (v t)=0)
    {q:ℂ} (hq:‖q‖<1) (h₁:ContinuousAt u q) (h₂:ContinuousAt v q) :
    (Q.map (evalRingHom (u q))).eval (v q)=0:=by
  have hm:MeromorphicOn (specialized Q u v) (ball 0 1):=fun z hz =>
    specialized_meromorphic Q (hu z hz) (hv z hz)
  have ht:=hm.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
    (mem_ball_zero_iff.mpr hq) (meromorphicOrderAt_eq_top_iff.mpr hh)
  have hT:Tendsto (specialized Q u v) (𝓝[≠] q) (𝓝 0) :=
    tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp ht).mono (fun _ hz=>hz.symm))
  exact tendsto_nhds_unique ((specialized_continuous Q h₁ h₂).tendsto.mono_left
      nhdsWithin_le_nhds) hT

def slope (L:PeriodPair) (α β:ℂ) (m:ℚ) (N:ℕ) : ℂ :=
  (amp m N:ℂ)^2/(℘[L] β - ℘[L] α)

theorem slope_ne (hd:℘[L] β ≠ ℘[L] α) (m:ℚ) (hN:0<N) :
    slope L α β m N≠0 :=
  div_ne_zero (pow_ne_zero _ (by exact_mod_cast amp_ne m hN)) (sub_ne_zero.mpr hd)

lemma unscale (m:ℚ) (hN:0<N) (z:ℍ) :
    (V P m N (cuspQ z)/(cuspQ z)^2 - (-(slope L α β m N)*(℘[L] α)))/
      slope L α β m N = ℘[L] (((amp m N:ℂ)/P.r)*form m N z):=by
  rw [V_eval P m N (cuspQ_ne z),uAt_eq,div_eq_iff (slope_ne P.hd m hN)]
  unfold scaled slope WP.x
  ring

theorem from_germ (hN:0<N) (hU:∀q:ℂ,‖q‖<1→AnalyticAt ℂ U q)
    (hj:∀z:ℍ, U (cuspQ z)/cuspQ z=jv z)
    (hr:∃Q:Polynomial (Polynomial ℂ),Q≠0 ∧ ∀ᶠ q in 𝓝[≠] (0:ℂ),
      (Q.map (evalRingHom (U q/q))).eval
        ((V P m N q/q^2 - (-(slope L α β m N)*(℘[L] α)))/slope L α β m N)=0) :
    AlgebraicX L (fun z=>((amp m N:ℂ)/P.r)*form m N z):=by
  obtain ⟨Q,hQ,h⟩:=hr
  let u:ℂ→ℂ:=fun q=>U q/q
  let A:=slope L α β m N
  let B:= -A*℘[L] α
  let v:ℂ→ℂ:=fun q=>(V P m N q/q^2-B)/A
  have hu:MeromorphicOn u (ball 0 1):=fun q hq=>
    (hU q (mem_ball_zero_iff.mp hq)).meromorphicAt.div analyticAt_id.meromorphicAt
  have hv:MeromorphicOn v (ball 0 1):=fun q hq=>
    (((V_meromorphic P m N q hq).div (analyticAt_id.pow 2).meromorphicAt).sub
      (MeromorphicAt.const B q)).div (MeromorphicAt.const A q)
  refine ⟨Q,hQ,fun z hz=>?_⟩
  have hq:=cuspQ_small z
  have hx:=cuspQ_ne z
  have ha:=V_analytic_at P (m:=m) (N:=N) hq hx (by rw [uAt_eq];exact hz)
  have he:=global_identity Q hu hv h hq
    ((hU _ hq).continuousAt.div continuousAt_id hx)
    ((ha.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ hx)).sub
      (continuousAt_const (y:=B)) |>.div_const A)
  unfold u v B A at he
  rw [hj,unscale P m hN] at he
  exact he


theorem actual_arrival (hN:0<N) (hf:form m N∈mild) (h:AdditiveLaw M (form m N))
    (ha:AlgebraicX L (fun z=>((amp m N:ℂ)/P.r)*form m N z)) :
    Arrives P M :=by
  let t:ℂ:=(amp m N:ℂ)/P.r
  have ht:AdditiveLaw M (fun z=>t*form m N z):=by
    intro γ hγ
    obtain ⟨u,hu⟩:=h γ hγ
    exact ⟨t*u,fun z=>by dsimp only;rw [hu,mul_add]⟩
  obtain ⟨c,hc,hc'⟩:=ha.integral ht
  refine ⟨_,fun n=>(c:ℚ)*amp m N*QSeries.a m N 0 n/n,
    ⟨mild_scale (mild_scale hf t) c,hc'⟩,by simp,?_,?_⟩
  · simp [QSeries.a_one,amp_ne m hN,hc.ne']
  intro z
  refine (((QSeries.absolutely m (allowed N) (cuspQ_small z)).hasSum.mul_left t).mul_left
    (c:ℂ)).congr_fun ?_
  intro n
  dsimp only [t,QSeries.coeff,QSeries.qt,cuspQ]
  push_cast
  ring

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
end

/-! # Good model of the exact Legendre equation

This prepares the unminimized trace convention of EC.WeakTheorem.
No choice of a minimal model or change of differential is needed.
-/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens ReciprocalSums.EllipticCurves.TateImage CM.QSeries WeierstrassCurve
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m:ℚ} {p:ℕ} [Fact p.Prime]

theorem simultaneous_lift (hp:¬p∣bad m) :
    ∃ u:ℤ_[p],algebraMap ℤ_[p] ℚ_[p] u = algebraMap ℚ ℚ_[p] m ∧
      PadicInt.toZMod u = muBar m p:=by
  have hd:¬p∣m.den:=fun e=>hp (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _) _)
  obtain ⟨z,hz⟩:=isUnit_iff_exists_inv.mp (unit_local hd)
  let u:ℤ_[p]:=m.num*z
  have hu:u*m.den=(m.num:ℤ_[p]):=by unfold u;rw [mul_assoc,mul_comm z,hz,mul_one]
  refine ⟨u,?_,?_⟩
  · have he:algebraMap ℚ ℚ_[p] m= (m.num:ℚ_[p])/(m.den:ℚ_[p]):=by
      simpa only [map_div₀,map_intCast,map_natCast] using
        (congrArg (algebraMap ℚ ℚ_[p]) m.num_div_den).symm
    rw [he,eq_div_iff (Nat.cast_ne_zero.mpr m.den_ne_zero)]
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℤ_[p] ℚ_[p]) hu
  · have h₀:(m.den:ZMod p)≠0:=mt (CharP.cast_eq_zero_iff (ZMod p) p _).mp hd
    exact (eq_div_iff h₀).mpr (by
      simpa only [map_mul,map_natCast,map_intCast] using congrArg PadicInt.toZMod hu)

theorem legendre_model (hp:¬p∣bad m) :
    ∃ W:WeierstrassCurve ℤ_[p], W.IsElliptic ∧
      W.map (algebraMap ℤ_[p] ℚ_[p])=(E m).map (algebraMap ℚ ℚ_[p]) ∧
      W.map PadicInt.toZMod=E (muBar m p) :=by
  obtain ⟨u,hu,hr⟩:=simultaneous_lift hp
  let W:WeierstrassCurve ℤ_[p]:=⟨0,-(1+u),0,u,0⟩
  have he:W.map PadicInt.toZMod=E (muBar m p):=by
    simp [W,E,WeierstrassCurve.map,hr]
  refine ⟨W,⟨?_⟩,?_,he⟩
  · apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro hh
    have h₀:(W.map PadicInt.toZMod).Δ=0:=by
      rw [WeierstrassCurve.map_Δ,PadicInt.toZMod_eq_residueField_comp_residue,
        RingHom.comp_apply,hh,map_zero]
    rw [he] at h₀
    exact smooth_reduction hp h₀
  · simp [W,E,WeierstrassCurve.map]
    exact hu

lemma points_change {k k':Type} [Field k] [Field k'] (W:WeierstrassCurve k)
    (e:k ≃+* k') : Nat.card W.toAffine.Point=Nat.card (W.map e.toRingHom).toAffine.Point:=by
  classical
  let d:{q:k×k // W.toAffine.Nonsingular q.1 q.2} ≃
      {q:k'×k' // (W.map e.toRingHom).toAffine.Nonsingular q.1 q.2}:=
    Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (fun q=>
      (W.toAffine.map_nonsingular (f:=e.toRingHom) e.injective q.1 q.2).symm)
  exact Nat.card_congr (W.toAffine.nonsingularPointEquiv.trans
    (d.optionCongr.trans (W.map e.toRingHom).toAffine.nonsingularPointEquiv.symm))

theorem model_trace (hp:¬p∣bad m) :
    ∃ W:WeierstrassCurve ℤ_[p], W.IsElliptic ∧
      W.map (algebraMap ℤ_[p] ℚ_[p])=(E m).map (algebraMap ℚ ℚ_[p]) ∧
      (p:ℤ)+1-Nat.card (W.map (IsLocalRing.residue ℤ_[p])).toAffine.Point=aprime m p:=by
  obtain ⟨W,hW,hg,hr⟩:=legendre_model hp
  refine ⟨W,hW,hg,?_⟩
  have h:(W.map (IsLocalRing.residue ℤ_[p])).map
      PadicInt.residueField.toRingHom=E (muBar m p):=hr
  rw [points_change _ PadicInt.residueField,h,aprime,dite_eq_left (Fact.out : p.Prime)]
  rfl

open Filter
local instance (q:Nat.Primes) : Fact q.val.Prime:=⟨q.property⟩

theorem cofinite_trace (hm:m≠0) (hl:m≠1) :
    ∀ᶠ q:Nat.Primes in cofinite, ∃ W:WeierstrassCurve ℤ_[q.val], W.IsElliptic ∧
      W.map (algebraMap ℤ_[q.val] ℚ_[q.val])=(E m).map (algebraMap ℚ ℚ_[q.val]) ∧
      ((q.val:ℤ)+1-Nat.card (W.map (IsLocalRing.residue ℤ_[q.val])).toAffine.Point)=
        aprime m q.val:=by
  have hc:∀ᶠ q:Nat.Primes in cofinite, ¬q.val∣bad m:=by
    rw [eventually_cofinite]
    refine ((bad m).divisors.finite_toSet.preimage
      (show Set.InjOn (fun q:Nat.Primes=>q.val) _ from
        Subtype.val_injective.injOn)).subset ?_
    intro q hq
    exact Nat.mem_divisors.mpr ⟨not_not.mp hq,(bad_pos hm hl).ne'⟩
  exact hc.mono fun _ hq=>model_trace hq


end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
end
