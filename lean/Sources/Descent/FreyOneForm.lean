import ReceiverFreyAtlas
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-! Projective residue line on the smooth cubic. No division by
2y+x at a ramification point and no chart at infinity omitted. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

theorem Same.refl (v:T) : Same v v := ⟨1,one_ne_zero,fun _ => (one_mul _).symm⟩

theorem Same.symm (h:Same v w) : Same w v := by
  obtain ⟨c,hc,e⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,fun i => by rw [e,inv_mul_cancel_left₀ hc]⟩

theorem Same.trans (h:Same v w) {u:T} (h':Same w u) : Same v u := by
  obtain ⟨c,hc,e⟩ := h
  obtain ⟨d,hd,g⟩ := h'
  exact ⟨c*d,mul_ne_zero hc hd,fun i => by rw [e,g,mul_assoc]⟩

theorem Same.left_ne (s:Same v w) (hw:w≠0) : v≠0 := by
  intro h0
  subst v
  obtain ⟨c,hc,e⟩ := s
  exact hw (funext fun i => (mul_eq_zero.mp (e i).symm).resolve_left hc)

theorem Same.cubic (s:Same v w) (hw:Cubic a b w) : Cubic a b v := by
  obtain ⟨c,_,e⟩ := s
  unfold Cubic at *
  simp only [e]
  linear_combination c^3*hw

lemma index_of_ne (h:v ≠ 0) : ∃ j, v j ≠ 0 := by
  by_contra! he
  exact h (funext he)

lemma cross_proj (e:v ⨯₃ w=0) (i:Fin 3) : w i • v=v i • w := by
  have h := cross_cross_eq_smul_sub_smul' (Pi.single i 1) v w
  rw [e,map_zero,single_dotProduct,dotProduct_single,one_mul,mul_one] at h
  exact sub_eq_zero.mp h.symm

theorem Same.cross (h:Same v w) : v ⨯₃ w=0 := by
  obtain ⟨c,_,e⟩ := h
  have hv : v=c • w := funext e
  rw [hv,map_smul,LinearMap.smul_apply,cross_self,smul_zero]

theorem same_of_cross (hv:v≠0) (hw:w≠0) (h:v ⨯₃ w=0) : Same v w := by
  obtain ⟨i,hi⟩ := index_of_ne hw
  have e := cross_proj h i
  have hi' : v i≠0 := by
    intro he
    rw [he,zero_smul] at e
    exact hv ((smul_eq_zero.mp e).resolve_left hi)
  refine ⟨v i/w i,div_ne_zero hi' hi,fun j => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hi,mul_comm (v j)]
  exact congrFun e j

def grad (a b:ℂ) (v:T) : T :=
  ![v 1*v 2-3*v 0^2-2*a*v 0*v 2-b*v 2^2,
    2*v 1*v 2+v 0*v 2,v 1^2+v 0*v 1-a*v 0^2-2*b*v 0*v 2]

theorem smooth (hb:b≠0) (hn:(4*a+1)^2≠64*b) (h:Cubic a b v) (hv:v≠0) :
    grad a b v≠0 := by
  intro hg
  have h₀ : v 1*v 2-3*v 0^2-2*a*v 0*v 2-b*v 2^2=0 := congrFun hg 0
  have h₁ : 2*v 1*v 2+v 0*v 2=0 := congrFun hg 1
  have h₂ : v 1^2+v 0*v 1-a*v 0^2-2*b*v 0*v 2=0 := congrFun hg 2
  unfold Cubic at h
  have hz : v 2≠0 := by
    intro hz
    have hx : v 0=0 := by simpa [hz] using h.symm
    have hy : v 1=0 := by simpa [hz,hx] using h₂
    apply hv
    funext i
    fin_cases i <;> assumption
  have hy : v 1= -v 0/2 := by
    apply mul_right_cancel₀ hz
    linear_combination h₁/2
  rw [hy] at h₀ h
  have hx : v 0≠0 := by
    intro hx
    exact mul_ne_zero hb (pow_ne_zero 2 hz) (by simpa [hx] using h₀)
  have hc : v 0^2+(a+1/4)*v 0*v 2+b*v 2^2=0 := by
    apply mul_right_cancel₀ hx
    linear_combination -h
  have hm : 2*v 0+(a+1/4)*v 2=0 := by
    apply mul_right_cancel₀ hx
    linear_combination -h₀-hc
  apply hn
  apply mul_right_cancel₀ (pow_ne_zero 2 hz)
  linear_combination 16*(2*v 0+(a+1/4)*v 2)*hm - 64*hc

lemma cross_grad (hv:Cubic a b v) (hw:w ⬝ᵥ grad a b v=0) :
    (v ⨯₃ w) ⨯₃ grad a b v=0 := by
  have h : v ⬝ᵥ grad a b v=0 := by
    rw [vec3_dotProduct]
    unfold Cubic at hv
    change v 0*(v 1*v 2-3*v 0^2-2*a*v 0*v 2-b*v 2^2)+
      v 1*(2*v 1*v 2+v 0*v 2)+v 2*(v 1^2+v 0*v 1-a*v 0^2-2*b*v 0*v 2)=0
    linear_combination 3*hv
  rw [cross_cross_eq_smul_sub_smul,h,hw,zero_smul,zero_smul,sub_zero]

def tangent (F:ℂ→T) (z:ℂ) : T := fun i => deriv (fun w => F w i) z

lemma Gamma.deriv_at (hf:Gamma F z) (i:Fin 3) :
    HasDerivAt (fun t => F t i) (tangent F z i) z :=
  (hf i).differentiableAt.hasDerivAt

theorem Gamma.perp (hf:Gamma F z) (hc:∀ᶠ t in 𝓝 z, Cubic a b (F t)) :
    tangent F z ⬝ᵥ grad a b (F z)=0 := by
  have x := hf.deriv_at 0
  have y := hf.deriv_at 1
  have t := hf.deriv_at 2
  have h := (((y.pow 2).mul t).add ((x.mul y).mul t)).unique
    ((((x.pow 3).add (((x.pow 2).const_mul a).mul t)).add
      ((x.const_mul b).mul (t.pow 2))).congr_of_eventuallyEq hc)
  rw [vec3_dotProduct]
  simp [grad]
  norm_num at h
  linear_combination h

#print axioms same_of_cross
#print axioms smooth
#print axioms Gamma.perp
end DotsCurve.Center.Receiver.Frey.Atlas
end

/-! The Poincare residue as a holomorphic differential. Homogeneous
representatives may vary and may be rescaled by any analytic unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

variable {I K:ℂ→T} {s t:ℂ}

def Rate (a b:ℂ) (F:ℂ→T) (z t:ℂ) : Prop :=
  F z ⨯₃ tangent F z=t • grad a b (F z)

def Chart (I F:ℂ→T) (z:ℂ) : Prop :=
  Gamma F z ∧ F z≠0 ∧ ∀ᶠ u in 𝓝 z, Same (I u) (F u)

theorem Gamma.eventually (h:Gamma F z) : ∀ᶠ u in 𝓝 z, Gamma F u :=
  eventually_all.mpr fun i => (h i).eventually_analyticAt

lemma Gamma.ne (h:Gamma F z) (he:F z≠0) : ∀ᶠ u in 𝓝 z,F u≠0 := by
  obtain ⟨i,hi⟩ := index_of_ne he
  filter_upwards [(h i).continuousAt.eventually_ne hi] with t ht
  exact fun e => ht (congrFun e i)

lemma Chart.eventually (h:Chart I F z) : ∀ᶠ u in 𝓝 z, Chart I F u := by
  filter_upwards [h.1.eventually,h.1.ne h.2.1,eventually_eventually_nhds.mpr h.2.2]
    with u hu hn hh using ⟨hu,hn,hh⟩

lemma Chart.cubic (h:Chart I F z) (hc:∀ᶠ u in 𝓝 z,Cubic a b (I u)) :
    ∀ᶠ u in 𝓝 z, Cubic a b (F u) := by
  filter_upwards [h.2.2,hc] with u he h' using he.symm.cubic h'

theorem Rate.coord (h:Rate a b F z t) {i:Fin 3} (he:grad a b (F z) i≠0) :
    t=(F z ⨯₃ tangent F z) i / grad a b (F z) i :=
  (eq_div_iff he).mpr (congrFun h i).symm

theorem Rate.exists_of (hf:Gamma F z) (hc:∀ᶠ u in 𝓝 z, Cubic a b (F u))
    (hg:grad a b (F z)≠0) : ∃t,Rate a b F z t := by
  obtain ⟨i,hi⟩ := index_of_ne hg
  refine ⟨(F z ⨯₃ tangent F z) i/grad a b (F z) i,?_⟩
  have e := cross_proj (cross_grad hc.self_of_nhds (hf.perp hc)) i
  unfold Rate
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm]
  exact congrFun e j

theorem Rate.change (hf:Gamma F z) (hg:Gamma G z) (hn:G z≠0)
    (hs:∀ᶠ u in 𝓝 z, Same (F u) (G u)) (hr:Rate a b G z t) : Rate a b F z t := by
  obtain ⟨i,hi⟩ := index_of_ne hn
  let c := fun u:ℂ => F u i/G u i
  have hd : AnalyticAt ℂ c z := (hf i).div (hg i) hi
  have he : ∀ᶠ u in 𝓝 z, ∀j:Fin 3,F u j=c u*G u j := by
    filter_upwards [hs,(hg i).continuousAt.eventually_ne hi] with u hu hh j
    obtain ⟨d,_,e⟩ := hu
    unfold c
    rw [e j,e i,mul_div_cancel_right₀ _ hh]
  have hv : F z=c z • G z := funext he.self_of_nhds
  have hw : tangent F z=deriv c z • G z+c z • tangent G z := by
    funext j
    exact (((hd.differentiableAt.hasDerivAt).mul (hg.deriv_at j)).congr_of_eventuallyEq
      (he.mono fun _ h => h j)).deriv
  have hgrad : grad a b (F z)= (c z)^2 • grad a b (G z) := by
    rw [hv]
    funext j
    fin_cases j <;> simp [grad] <;> ring
  unfold Rate at hr ⊢
  rw [hgrad,hv,hw,map_smul,LinearMap.smul_apply,map_add,map_smul,map_smul,
    cross_self,smul_zero,zero_add,hr,smul_smul,←sq,smul_comm]

theorem Rate.comp {φ:ℂ→ℂ} (hf:Gamma F (φ z)) (hr:Rate a b F (φ z) t)
    (hd:HasDerivAt φ s z) : Rate a b (F ∘ φ) z (t*s) := by
  have h : tangent (F ∘ φ) z=s • tangent F (φ z) := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    exact ((hf.deriv_at i).comp z hd).deriv
  unfold Rate at *
  rw [h,Function.comp_apply,map_smul,hr,smul_smul,mul_comm s t]

def residue (a b:ℂ) (I:ℂ→T) (z:ℂ) : ℂ :=
  if h:∃t:ℂ,∃F:ℂ→T,Chart I F z ∧ Rate a b F z t then h.choose else 0

theorem Chart.rate (hf:Chart I F z) (hc:∀ᶠ u in 𝓝 z, Cubic a b (I u))
    (hg:grad a b (F z)≠0) : Rate a b F z (residue a b I z) := by
  obtain ⟨t,hr⟩ := Rate.exists_of hf.1 (hf.cubic hc) hg
  have hex : ∃t:ℂ,∃G:ℂ→T,Chart I G z ∧ Rate a b G z t := ⟨t,F,hf,hr⟩
  unfold residue
  rw [dite_eq_left hex]
  obtain ⟨G,hg,ht⟩ := hex.choose_spec
  apply Rate.change hf.1 hg.1 hg.2.1 _ ht
  filter_upwards [hf.2.2,hg.2.2] with u hu hv using hu.symm.trans hv

lemma Gamma.analytic_grad (hf:Gamma F z) (a b:ℂ) (i:Fin 3) :
    AnalyticAt ℂ (fun u => grad a b (F u) i) z := by
  have x := hf 0
  have y := hf 1
  have t := hf 2
  fin_cases i <;> simp [grad] <;> fun_prop

lemma Gamma.analytic_cross (hf:Gamma F z) (i:Fin 3) :
    AnalyticAt ℂ (fun u => (F u ⨯₃ tangent F u) i) z := by
  have x := hf 0
  have y := hf 1
  have t := hf 2
  have x' := x.deriv
  have y' := y.deriv
  have t' := t.deriv
  fin_cases i <;> simp [cross_apply,tangent] <;> fun_prop

theorem Chart.analytic (hf:Chart I F z) (hc:∀ᶠ u in 𝓝 z,Cubic a b (I u))
    (hg:grad a b (F z)≠0) : AnalyticAt ℂ (residue a b I) z := by
  obtain ⟨i,hi⟩ := index_of_ne hg
  have ha := hf.1.analytic_grad a b i
  apply ((hf.1.analytic_cross i).div ha hi).congr
  filter_upwards [ha.continuousAt.eventually_ne hi,hf.eventually,
    eventually_eventually_nhds.mpr hc] with u hu he hc'
  exact ((he.rate hc' (fun h => hu (congrFun h i))).coord hu).symm

#print axioms Rate.change
#print axioms Rate.comp
#print axioms Chart.rate
#print axioms Chart.analytic
end DotsCurve.Center.Receiver.Frey.Atlas
end

/-! An actual additive primitive of the pullback differential on the
upper half-plane. It glues normalized primitives on disks internally
tangent to the real line. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

open Metric Set
open scoped Manifold

variable {ω g:ℂ→ℂ} {N:ℕ}

def Integrated (ω:ℂ→ℂ) (z t:ℂ) : Prop :=
  ∃ (U:Set ℂ) (g:ℂ→ℂ), IsOpen U ∧ Convex ℝ U ∧ Complex.I∈U ∧ z∈U ∧
    g Complex.I=0 ∧ (∀x∈U, HasDerivAt g (ω x) x) ∧ g z=t

lemma Integrated.unique {t u:ℂ} (h:Integrated ω z t) (h':Integrated ω z u) : t=u := by
  obtain ⟨U,f,ho,hc,hi,hz,hf,h₁,rfl⟩ := h
  obtain ⟨V,g,ho',hc',hi',hz',hg,h₂,rfl⟩ := h'
  exact (ho.inter ho').eqOn_of_deriv_eq (hc.inter hc').isPreconnected
    (fun x hx => (h₁ x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx => (h₂ x hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx => (h₁ x hx.1).deriv.trans (h₂ x hx.2).deriv.symm)
    ⟨hi,hi'⟩ (hf.trans hg.symm) (show z∈U∩V from ⟨hz,hz'⟩)

def integrated (ω:ℂ→ℂ) (z:ℂ) := if h:∃t,Integrated ω z t then h.choose else 0

lemma Integrated.value {t:ℂ} (h:Integrated ω z t) : integrated ω z=t := by
  have e : ∃t,Integrated ω z t := ⟨t,h⟩
  rw [integrated,dite_eq_left e]
  exact e.choose_spec.unique h

lemma disc (hz:0<z.im) :
    ∃R:ℝ, Complex.I∈ball ((R:ℂ)*Complex.I) R ∧
      z∈ball ((R:ℂ)*Complex.I) R ∧ ball ((R:ℂ)*Complex.I) R ⊆ {w:ℂ|0<w.im} := by
  let R : ℝ := (z.re^2+z.im^2)/z.im+1
  have hr : 1≤R := le_add_of_nonneg_left (by positivity)
  have he : R*z.im=z.re^2+z.im^2+z.im := by
    unfold R
    rw [add_mul,div_mul_cancel₀ _ hz.ne',one_mul]
  refine ⟨R,?_,?_,?_⟩
  · rw [mem_ball,dist_eq_norm]
    by_contra! h
    have hh := pow_le_pow_left₀ (by linarith : 0≤R) h 2
    simp [Complex.sq_norm,Complex.normSq_apply] at hh
    nlinarith
  · rw [mem_ball,dist_eq_norm]
    by_contra! h
    have hh := pow_le_pow_left₀ (by linarith : 0≤R) h 2
    simp [Complex.sq_norm,Complex.normSq_apply] at hh
    nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  intro w hw
  rw [mem_ball,dist_eq_norm] at hw
  have e := (abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hw)).1
  simp at e
  change 0<w.im
  linarith

theorem primitive (h:∀z:ℂ,0<z.im→AnalyticAt ℂ ω z) (hz:0<z.im) :
    HasDerivAt (integrated ω) (ω z) z := by
  obtain ⟨R,hi,hz',he⟩ := disc hz
  have hd : DifferentiableOn ℂ ω (ball ((R:ℂ)*Complex.I) R) :=
    fun x hx => (h x (he hx)).differentiableAt.differentiableWithinAt
  obtain ⟨f,hf,he'⟩ := hd.isExactOn_ball.with_val_at Complex.I 0
  apply (he' z hz').congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz'] with u hu
  exact Integrated.value ⟨_,f,isOpen_ball,convex_ball _ _,hi,hu,hf,he',rfl⟩

def form (a b:ℂ) (J:ℍ→T) := residue a b (J ∘ ofComplex)

lemma Diagram.form_analytic (h:Diagram a b N J) (hb:b≠0) (hn:(4*a+1)^2≠64*b)
    (z:ℂ) (hz:0<z.im) : AnalyticAt ℂ (form a b J) z := by
  obtain ⟨F,hF⟩ := h.local_chart z hz
  have hf : Chart (J ∘ ofComplex) F z := hF
  exact hf.analytic (Eventually.of_forall fun x => h.curve (ofComplex x))
    (smooth hb hn (hf.2.2.self_of_nhds.symm.cubic (h.curve _)) hf.2.1)

lemma Diagram.primitive (h:Diagram a b N J) (hb:b≠0) (hn:(4*a+1)^2≠64*b)
    {z:ℂ} (hz:0<z.im) : HasDerivAt (integrated (form a b J)) (form a b J z) z :=
  Atlas.primitive (h.form_analytic hb hn) hz

lemma primitive_analytic (h:∀z:ℂ,0<z.im→HasDerivAt g (ω z) z)
    (hz:0<z.im) : AnalyticAt ℂ g z := by
  have hd : DifferentiableOn ℂ g {w:ℂ|0<w.im} :=
    fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

lemma primitive_MD (h:∀z:ℂ,0<z.im→HasDerivAt g (ω z) z) :
    MDiff (fun t:ℍ => g (t:ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro x hx
  exact ((h x hx).congr_of_eventuallyEq (EventuallyEq.fun_comp
    (eventuallyEq_coe_comp_ofComplex hx) g)).differentiableAt.differentiableWithinAt

theorem primitive_ball (h:AnalyticAt ℂ ω 0) :
    ∃ g:ℂ→ℂ, g 0=0 ∧ AnalyticAt ℂ g 0 ∧ ∀ᶠ t in 𝓝 0,HasDerivAt g (ω t) t := by
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  have hf : DifferentiableOn ℂ ω (ball 0 r) :=
    fun x hx => (AnalyticAt.differentiableAt (hd hx)).differentiableWithinAt
  obtain ⟨g,he,hg⟩ := hf.isExactOn_ball.with_val_at 0 0
  have hf' : DifferentiableOn ℂ g (ball 0 r) :=
    fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  exact ⟨g,he,hf'.analyticAt (ball_mem_nhds _ hr),
    (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono hg⟩

#print axioms Integrated.unique
#print axioms primitive
#print axioms Diagram.primitive
#print axioms primitive_ball
end DotsCurve.Center.Receiver.Frey.Atlas
end