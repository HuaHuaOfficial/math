import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! From the cubic differential equation to the actual Weierstrass
map. We work at germs, so no choice of a fundamental parallelogram,
and no appeal to an elliptic uniformization theorem, is required. -/
noncomputable section
namespace DotsCurve.Center.Receiver.WP
open PeriodPair Filter Set
open scoped Topology

variable {f g u v : ℂ → ℂ} {z : ℂ}

theorem spread (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝[≠] z] g) (x : ℂ) : f =ᶠ[𝓝[≠] x] g := by
  have ha : MeromorphicOn (f-g) univ := fun s _ => (hf s).sub (hg s)
  have hb : meromorphicOrderAt (f-g) z = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with t ht using sub_eq_zero.mpr ht
  have hc := ha.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ z) (mem_univ x) hb
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hc] with t ht using sub_eq_zero.mp ht

def ODE (c : ℂ) (f u : ℂ → ℂ) (z : ℂ) :=
  ∀ᶠ t in 𝓝[≠] z, HasDerivAt f (u t) t ∧ HasDerivAt u (6*f t^2-c/2) t

theorem ord_step (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (h : ∀ᶠ t in 𝓝[≠] z, HasDerivAt f (g t) t) (hz : f z=0) :
    analyticOrderAt g z+1=analyticOrderAt f z := by
  have he : deriv f =ᶠ[𝓝[≠] z] g := h.mono fun _ ht => ht.deriv
  have hd := (hf.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hg.continuousAt).mp he
  rw [← analyticOrderAt_congr hd,hf.analyticOrderAt_deriv_add_one,hz]
  simp

theorem unique {c : ℂ} (hf : AnalyticAt ℂ f z) (hu : AnalyticAt ℂ u z)
    (hg : AnalyticAt ℂ g z) (hv : AnalyticAt ℂ v z)
    (h₁ : ODE c f u z) (h₂ : ODE c g v z) (hx : f z=g z) (hy : u z=v z) :
    f =ᶠ[𝓝 z] g := by
  have ha := ord_step (hf.sub hg) (hu.sub hv)
    ((Filter.Eventually.and h₁ h₂).mono fun _ h => h.1.1.sub h.2.1) (sub_eq_zero.mpr hx)
  let U := (fun _ : ℂ => (6:ℂ))*(f+g)
  have hu' : AnalyticAt ℂ U z := analyticAt_const.mul (hf.add hg)
  have hb : analyticOrderAt (U*(f-g)) z+1=analyticOrderAt (u-v) z := by
    refine ord_step (hu.sub hv) (hu'.mul (hf.sub hg)) ?_ (sub_eq_zero.mpr hy)
    filter_upwards [h₁,h₂] with t ht ht'
    rw [show (U*(f-g)) t=6*f t^2-c/2-(6*g t^2-c/2) by simp [U]; ring]
    exact ht.2.sub ht'.2
  rw [analyticOrderAt_mul hu' (hf.sub hg)] at hb
  have hl : analyticOrderAt (f-g) z + 1 ≤ analyticOrderAt (f-g) z := calc
    _ ≤ analyticOrderAt U z + analyticOrderAt (f-g) z + 1 := add_le_add le_add_self le_rfl
    _ = analyticOrderAt (u-v) z := hb
    _ ≤ analyticOrderAt (u-v) z + 1 := le_self_add
    _ = _ := ha
  have hk : analyticOrderAt (f-g) z = ⊤ := by
    cases hc : analyticOrderAt (f-g) z with
    | top => rfl
    | coe n =>
      rw [hc] at hl
      norm_cast at hl
      exact False.elim ((Nat.not_succ_le_self n) hl)
  filter_upwards [analyticOrderAt_eq_top.mp hk] with t ht using sub_eq_zero.mp ht
variable (L : PeriodPair)

def pol (t : ℂ) : ℂ := 1+t^2*L.weierstrassPExcept 0 t
def dp (t : ℂ) : ℂ := -2+t^3*L.derivWeierstrassPExcept 0 t

theorem pol_zero : pol L 0=1 := by simp [pol]
theorem dp_zero : dp L 0=(-2:ℂ) := by simp [dp]

theorem pol_a : AnalyticAt ℂ (pol L) 0 := by
  have ha := L.analyticAt_weierstrassPExcept 0
  unfold pol
  fun_prop

theorem dp_a : AnalyticAt ℂ (dp L) 0 := by
  have ha := L.analyticAt_derivWeierstrassPExcept 0
  unfold dp
  fun_prop

theorem pol_nb {t : ℂ} (h : t≠0) : pol L t=t^2*℘[L] t := by
  rw [pol, ← L.weierstrassPExcept_add (0:L.lattice) t]
  simp only [Submodule.coe_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), div_zero]
  field_simp
  <;> ring

theorem dp_nb {t : ℂ} (h : t≠0) : dp L t=t^3*℘'[L] t := by
  rw [dp, ← L.derivWeierstrassPExcept_sub (0:L.lattice) t]
  simp only [Submodule.coe_zero, sub_zero]
  field_simp
  <;> ring

theorem near_zero : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with t ht ht'
  exact fun h => ht' ⟨h,ht⟩

theorem diff₁ {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z := by
  rw [← L.deriv_weierstrassP]
  exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

theorem aux_diff₂ {z : ℂ} (hz : z ∉ L.lattice) (h : ℘'[L] z ≠ 0) :
    deriv ℘'[L] z = 6*℘[L] z^2-L.g₂/2 := by
  have hf := diff₁ L hz
  have hg := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have eq : (fun t => 4*℘[L] t^3-L.g₂*℘[L] t-L.g₃) =ᶠ[𝓝 z] (℘'[L] ^ 2) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    exact (L.derivWeierstrassP_sq t ht).symm
  have a := ((hg.pow 2).congr_of_eventuallyEq eq).unique
    ((((hf.pow 3).const_mul 4).sub (hf.const_mul L.g₂)).sub_const L.g₃)
  norm_num at a
  apply mul_left_cancel₀ (show 2 * ℘'[L] z ≠ 0 from mul_ne_zero (by norm_num) h)
  linear_combination a

theorem diff₂ {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6*℘[L] z^2-L.g₂/2) z := by
  let H := fun t : ℂ => 6*℘[L] t^2-L.g₂/2
  have hm : Meromorphic H := by
    have hp := L.meromorphic_weierstrassP
    unfold H
    fun_prop
  have h0 : deriv ℘'[L] =ᶠ[𝓝[≠] (0:ℂ)] H := by
    have hn := (dp_a L).continuousAt.eventually_ne (show dp L 0 ≠ 0 by rw [dp_zero]; norm_num)
    filter_upwards [near_zero L,self_mem_nhdsWithin,hn.filter_mono nhdsWithin_le_nhds]
      with t ht hnz hdp
    apply aux_diff₂ L ht
    intro he
    apply hdp
    rw [dp_nb L hnz, he, mul_zero]
  have ha := L.analyticOnNhd_derivWeierstrassP z hz
  have hp := L.analyticOnNhd_weierstrassP z hz
  have hc : ContinuousAt H z := by
    have := hp.continuousAt
    unfold H
    fun_prop
  have he := (ha.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).mp
    (spread L.meromorphic_derivWeierstrassP.deriv hm h0 z)
  change HasDerivAt ℘'[L] (H z) z
  rw [← he.eq_of_nhds]
  exact ha.differentiableAt.hasDerivAt

theorem ode {z : ℂ} (hz : z ∉ L.lattice) : ODE L.g₂ ℘[L] ℘'[L] z := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)] with t ht
  exact ⟨diff₁ L ht,diff₂ L ht⟩

set_option maxHeartbeats 480000

theorem shift_a {z w : ℂ} (h : z+w ∉ L.lattice) :
    AnalyticAt ℂ (fun t => ℘[L] (t+w)) z ∧ AnalyticAt ℂ (fun t => ℘'[L] (t+w)) z := by
  have ha : AnalyticAt ℂ (fun t : ℂ => t+w) z := by fun_prop
  have hp := (L.analyticOnNhd_weierstrassP (z+w) h).comp (f:=fun t : ℂ => t+w) ha
  have hq := (L.analyticOnNhd_derivWeierstrassP (z+w) h).comp (f:=fun t : ℂ => t+w) ha
  exact ⟨hp,hq⟩

theorem shift_ode {z w : ℂ} (h : z+w ∉ L.lattice) :
    ODE L.g₂ (fun t => ℘[L] (t+w)) (fun t => ℘'[L] (t+w)) z := by
  have hn : ∀ᶠ t in 𝓝 z, t+w ∉ L.lattice :=
    (continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds h)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
  exact ⟨(diff₁ L ht).comp_add_const t w,(diff₂ L ht).comp_add_const t w⟩

theorem shift_m (w : ℂ) : Meromorphic fun t => ℘[L] (t+w) :=
  Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr L.meromorphic_weierstrassP

theorem eq_mod {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hx : ℘[L] z = ℘[L] w) (hy : ℘'[L] z = ℘'[L] w) : z-w ∈ L.lattice := by
  have h : w+(z-w) ∉ L.lattice := by simpa using hz
  obtain ⟨h₁,h₂⟩ := shift_a L h
  have he := unique h₁ h₂ (L.analyticOnNhd_weierstrassP _ hw)
    (L.analyticOnNhd_derivWeierstrassP _ hw) (shift_ode L h) (ode L hw)
    (by simpa using hx) (by simpa using hy)
  have hp := spread (shift_m L (z-w)) L.meromorphic_weierstrassP
    (he.filter_mono nhdsWithin_le_nhds) 0
  by_contra hno
  have h₃ := (shift_a L (z:=0) (w:=z-w) (by simpa using hno)).1.continuousAt
  have hc : ContinuousAt (fun t : ℂ => t^2*℘[L] (t+(z-w))) 0 :=
    (continuousAt_id.pow 2).mul h₃
  have hf := (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (pol_a L).continuousAt).mp
    (show (fun t => t^2*℘[L] (t+(z-w))) =ᶠ[𝓝[≠] 0] pol L by
      filter_upwards [hp,self_mem_nhdsWithin] with t ht ht'
      rw [ht,pol_nb L ht'])
  simpa [pol_zero] using hf.eq_of_nhds

theorem eq_of_period {z w : ℂ} (h : z-w ∈ L.lattice) : ℘[L] z = ℘[L] w := by
  simpa using L.weierstrassP_add_coe w ⟨z-w,h⟩

theorem nequiv {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] z = ℘[L] w ↔ z-w ∈ L.lattice ∨ z+w ∈ L.lattice := by
  constructor
  · intro hx
    have he : ℘'[L] z ^ 2 = ℘'[L] w ^ 2 := by
      rw [L.derivWeierstrassP_sq z hz,L.derivWeierstrassP_sq w hw,hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp|hp
    · exact Or.inl (eq_mod L hz hw hx hp)
    · right
      rw [← sub_neg_eq_add]
      exact eq_mod L hz (by simpa using hw) (by rw [L.weierstrassP_neg,hx])
        (by rw [L.derivWeierstrassP_neg,hp])
  · rintro (h|h)
    · exact eq_of_period L h
    · rw [← L.weierstrassP_neg w]
      exact eq_of_period L (by simpa using h)

#print axioms DotsCurve.Center.Receiver.WP.nequiv

section Add
variable {a b x y c d : ℂ}

def slope (a b x y : ℂ) := (y-b)/(2*(x-a))
def sumX (a b x y : ℂ) := slope a b x y ^ 2 - x - a
def sumY (a b x y : ℂ) := -b-2*slope a b x y*(sumX a b x y-a)

theorem sl (h : x≠a) (hx : y^2=4*x^3-c*x-d) (ha : b^2=4*a^3-c*a-d) :
    2*(x-a)*slope a b x y=y-b ∧
    slope a b x y*(y+b)=2*(x^2+x*a+a^2)-c/2 := by
  have hn := sub_ne_zero.mpr h
  have hr := mul_ne_zero (show (2:ℂ) ≠0 by norm_num) hn
  have hs : 2*(x-a)*slope a b x y=y-b := mul_div_cancel₀ _ hr
  refine ⟨hs,mul_left_cancel₀ hr ?_⟩
  rw [← mul_assoc,hs]
  linear_combination hx-ha

theorem sl_deriv (h : x≠a) (hx : y^2=4*x^3-c*x-d) (ha : b^2=4*a^3-c*a-d) :
    ((6*x^2-c/2)*(2*(x-a))-(y-b)*(2*y))/(2*(x-a))^2 =
      x - sumX a b x y := by
  rw [div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h))),sumX]
  obtain ⟨hs,ht⟩ := sl h hx ha
  linear_combination (2*y+2*(x-a)*slope a b x y)*hs - 2*(x-a)*ht

theorem add_ode (h : x≠a) (hx : y^2=4*x^3-c*x-d) (ha : b^2=4*a^3-c*a-d) :
    2*slope a b x y*(x-sumX a b x y)-y=sumY a b x y ∧
    -(2*(x-sumX a b x y)*(sumX a b x y-a)+2*slope a b x y*sumY a b x y)
      = 6*(sumX a b x y)^2-c/2 := by
  obtain ⟨hs,ht⟩ := sl h hx ha
  unfold sumY sumX
  constructor
  · linear_combination hs
  · linear_combination slope a b x y*hs + ht

def addP (a b t : ℂ) := sumX a b (℘[L] t) (℘'[L] t)
def addQ (a b t : ℂ) := sumY a b (℘[L] t) (℘'[L] t)

theorem add_ode_at (ha : b^2=4*a^3-L.g₂*a-L.g₃) {t : ℂ}
    (ht : t ∉ L.lattice) (hne : ℘[L] t ≠ a) :
    HasDerivAt (addP L a b) (addQ L a b t) t ∧
    HasDerivAt (addQ L a b) (6*(addP L a b t)^2-L.g₂/2) t := by
  let r := fun z => slope a b (℘[L] z) (℘'[L] z)
  have hp := diff₁ L ht
  have hq := diff₂ L ht
  have hh := L.derivWeierstrassP_sq _ ht
  have hr : HasDerivAt r (℘[L] t-addP L a b t) t := by
    rw [addP, ← sl_deriv hne hh ha]
    exact (hq.sub_const b).div ((hp.sub_const a).const_mul 2)
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
  obtain ⟨h₁,h₂⟩ := add_ode hne hh ha
  have hP : HasDerivAt (addP L a b) (addQ L a b t) t := by
    have hP₀ := (((hr.pow 2).sub hp).sub_const a)
    norm_num only [Nat.cast_ofNat,show 2-1=1 from rfl,pow_one] at hP₀
    rw [addQ,← h₁]
    exact hP₀
  refine ⟨hP,?_⟩
  rw [addP,← h₂]
  exact ((hr.const_mul 2).mul (hP.sub_const a)).const_sub (-b)

def az (a t : ℂ) := pol L t-a*t^2
def bz (b t : ℂ) := dp L t-b*t^3
def taylor (a b t : ℂ) :=
  ((12*a^2-L.g₂)*pol L t*t-(4*a^3+L.g₂*a+2*L.g₃)*t^3-2*b*dp L t)/(4*az L a t^2)
def extP (a b t : ℂ) := a+t*taylor L a b t
def extQ (a b t : ℂ) := -b-bz L b t/az L a t*taylor L a b t

theorem az_a (a : ℂ) : AnalyticAt ℂ (az L a) 0 := by
  have := pol_a L
  unfold az
  fun_prop

theorem az_zero (a : ℂ) : az L a 0=1 := by simp [az,pol_zero]

theorem analytic_frac {P Q A : ℂ → ℂ} (hp : AnalyticAt ℂ P 0)
    (hq : AnalyticAt ℂ Q 0) (hz : AnalyticAt ℂ A 0) (h₀ : A 0=1)
    (c d e : ℂ) : AnalyticAt ℂ (fun t => (c*P t*t-d*t^3-e*Q t)/(4*A t^2)) 0 := by
  have hc (y : ℂ) : AnalyticAt ℂ (fun _ : ℂ => y) 0 := analyticAt_const
  have hi : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  have hn := ((((hc c).mul hp).mul hi).sub ((hc d).mul (hi.pow 3))).sub ((hc e).mul hq)
  have hd := (hc 4).mul (hz.pow 2)
  exact hn.div hd (by change 4*A 0^2 ≠ 0; rw [h₀]; norm_num)

theorem taylor_a (a b : ℂ) : AnalyticAt ℂ (taylor L a b) 0 :=
  analytic_frac (pol_a L) (dp_a L) (az_a L a) (az_zero L a) (12*a^2-L.g₂)
    (4*a^3+L.g₂*a+2*L.g₃) (2*b)

theorem tay_zero (a b : ℂ) : taylor L a b 0=b := by
  simp [taylor,az_zero,dp_zero]
  <;> ring

theorem ext_a (a b : ℂ) : AnalyticAt ℂ (extP L a b) 0 ∧ AnalyticAt ℂ (extQ L a b) 0 := by
  have h := taylor_a L a b
  have hq := dp_a L
  have hb : AnalyticAt ℂ (bz L b) 0 := by unfold bz; fun_prop
  have hc := hb.div (az_a L a) (by rw [az_zero]; norm_num)
  unfold extP extQ
  constructor
  · fun_prop
  · exact analyticAt_const.sub (hc.mul h)

theorem ext_zero (a b : ℂ) : extP L a b 0=a ∧ extQ L a b 0=b := by
  simp [extP,extQ,tay_zero,bz,dp_zero,az_zero]
  <;> ring

theorem add_formula (h : x≠a) (hx : y^2=4*x^3-c*x-d) (ha : b^2=4*a^3-c*a-d) :
    sumX a b x y-a = ((12*a^2-c)*x-(4*a^3+c*a+2*d)-2*b*y)/(4*(x-a)^2) := by
  have hn := sub_ne_zero.mpr h
  unfold sumX slope
  rw [div_pow]
  rw [show (2*(x-a))^2=4*(x-a)^2 by ring]
  have hr := mul_ne_zero (show (4:ℂ) ≠0 by norm_num) (pow_ne_zero 2 hn)
  rw [eq_div_iff hr,sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hr]
  linear_combination hx+ha

theorem ext_nb (ha : b^2=4*a^3-L.g₂*a-L.g₃) {t : ℂ}
    (ht : t ∉ L.lattice) (hne : az L a t ≠ 0) :
    ℘[L] t ≠ a ∧ extP L a b t=addP L a b t ∧ extQ L a b t=addQ L a b t := by
  have h : t≠0 := fun h => ht (h.symm ▸ L.lattice.zero_mem)
  have hz : az L a t=t^2*(℘[L] t-a) := by
    rw [az,pol_nb L h,mul_sub]
    ring
  have hb : bz L b t=t^3*(℘'[L] t-b) := by
    rw [bz,dp_nb L h,mul_sub]
    ring
  have hp : ℘[L] t≠a := by
    intro he
    apply hne
    rw [hz,he,sub_self,mul_zero]
  have hn := sub_ne_zero.mpr hp
  have hf : t*taylor L a b t=addP L a b t-a := by
    rw [addP,add_formula hp (L.derivWeierstrassP_sq _ ht) ha,
      taylor,hz,pol_nb L h,dp_nb L h]
    field_simp
    <;> ring
  have hr : bz L b t/az L a t=2*slope a b (℘[L] t) (℘'[L] t)*t := by
    rw [hz,hb,slope]
    field_simp
    <;> ring
  refine ⟨hp,?_,?_⟩
  · rw [extP,hf]; ring
  · rw [extQ,hr,mul_assoc,hf]
    <;> rfl

theorem add_nb (ha : b^2=4*a^3-L.g₂*a-L.g₃) :
    ∀ᶠ t in 𝓝 (0:ℂ), t≠0 → (t ∉ L.lattice ∧ ℘[L] t≠a ∧
      extP L a b t=addP L a b t ∧ extQ L a b t=addQ L a b t) := by
  have hn := ((az_a L a).continuousAt.eventually_ne (show az L a 0 ≠ 0 by rw [az_zero]; norm_num))
  filter_upwards [hn, L.compl_lattice_sdiff_singleton_mem_nhds 0] with t ht hu h
  have hk : t ∉ L.lattice := fun e => hu ⟨e,h⟩
  exact ⟨hk,ext_nb L ha hk ht⟩

theorem ext_ode (ha : b^2=4*a^3-L.g₂*a-L.g₃) :
    ODE L.g₂ (extP L a b) (extQ L a b) 0 := by
  filter_upwards [self_mem_nhdsWithin, ((add_nb L ha).eventually_nhds).filter_mono
    nhdsWithin_le_nhds] with t ht eh
  have hn : t≠0 := ht
  have hx := eh.self_of_nhds hn
  obtain ⟨hp,hq⟩ := add_ode_at L ha hx.1 hx.2.1
  have hh : ∀ᶠ s in 𝓝 t, s≠0 := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn
  rw [hx.2.2.1,hx.2.2.2]
  exact ⟨hp.congr_of_eventuallyEq ((eh.and hh).mono fun _ hs => (hs.1 hs.2).2.2.1),
    hq.congr_of_eventuallyEq ((eh.and hh).mono fun _ hs => (hs.1 hs.2).2.2.2)⟩

theorem addx {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hne : ℘[L] z≠℘[L] w) : ℘[L] (z+w) =
    ((℘'[L] z-℘'[L] w)/(2*(℘[L] z-℘[L] w)))^2 - ℘[L] z - ℘[L] w := by
  have hs : z+w ∉ L.lattice := fun h => hne ((nequiv L hz hw).mpr (.inr h))
  have h₀ : 0+w ∉ L.lattice := by simpa using hw
  obtain ⟨h₁,h₂⟩ := shift_a L h₀
  obtain ⟨h₃,h₄⟩ := ext_a L (℘[L] w) (℘'[L] w)
  obtain ⟨h₅,h₆⟩ := ext_zero L (℘[L] w) (℘'[L] w)
  have ha := L.derivWeierstrassP_sq w hw
  have he := unique h₁ h₂ h₃ h₄ (shift_ode L h₀) (ext_ode L ha)
    (by simpa using h₅.symm) (by simpa using h₆.symm)
  have h : (fun t => ℘[L] (t+w)) =ᶠ[𝓝[≠] 0] addP L (℘[L] w) (℘'[L] w) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, (add_nb L ha).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht' hn
    exact ht.trans (ht' hn).2.2.1
  have hm : Meromorphic (addP L (℘[L] w) (℘'[L] w)) := by
    have hp := L.meromorphic_weierstrassP
    have hq := L.meromorphic_derivWeierstrassP
    have hr := (hq.sub (Meromorphic.const (℘'[L] w))).div
      ((Meromorphic.const (2:ℂ)).mul (hp.sub (Meromorphic.const (℘[L] w))))
    exact ((hr.pow (n:=2)).sub hp).sub (Meromorphic.const (℘[L] w))
  have hc : ContinuousAt (addP L (℘[L] w) (℘'[L] w)) z := by
    have hp := (L.analyticOnNhd_weierstrassP _ hz).continuousAt
    have hq := (L.analyticOnNhd_derivWeierstrassP _ hz).continuousAt
    have hh : ContinuousAt (fun x => (℘'[L] x-℘'[L] w)/(2*(℘[L] x-℘[L] w))) z :=
      (hq.sub (continuousAt_const (y:=℘'[L] w))).div
        ((continuousAt_const (y:=(2:ℂ))).mul (hp.sub (continuousAt_const (y:=℘[L] w))))
      (mul_ne_zero (by norm_num : (2:ℂ)≠0) (sub_ne_zero.mpr hne))
    exact (((hh.pow 2).sub hp).sub continuousAt_const)
  exact (((shift_a L hs).1.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).mp
    (spread (shift_m L w) hm h z)).eq_of_nhds

end Add

#print axioms DotsCurve.Center.Receiver.WP.addx

end DotsCurve.Center.Receiver.WP

end

/-! Actual marked Legendre coordinates on the complex torus; the paired
    formula needs only the zero marking to be of order two. -/

noncomputable section
namespace DotsCurve.Center.Receiver.WP
open PeriodPair Filter
open scoped Topology

variable (L : PeriodPair)

def x (a b z : ℂ) := (℘[L] z - ℘[L] a) / (℘[L] b - ℘[L] a)
def lam (a b : ℂ) := (3*(℘[L] a)^2-L.g₂/4)/(℘[L] b-℘[L] a)^2

theorem zero_two {a : ℂ} (h : a+a ∈ L.lattice) : ℘'[L] a=0 := by
  have he := L.derivWeierstrassP_add_coe (-a) ⟨a+a,h⟩
  rw [L.derivWeierstrassP_neg] at he
  change ℘'[L] (-a+(a+a)) = -℘'[L] a at he
  rw [neg_add_cancel_left] at he
  apply mul_left_cancel₀ (show (2:ℂ)≠0 by norm_num)
  linear_combination he

theorem tr_cubic {a z : ℂ} (ha : a ∉ L.lattice) (h2a : a+a ∈ L.lattice)
    (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = 4 * (℘[L] z - ℘[L] a) *
      ((℘[L] z-℘[L] a)^2 + 3*℘[L] a*(℘[L] z-℘[L] a) + (3*(℘[L] a)^2-L.g₂/4)) := by
  have he := L.derivWeierstrassP_sq a ha
  rw [zero_two L h2a] at he
  linear_combination L.derivWeierstrassP_sq z hz - he

section Algebra
variable {u v p q r s : ℂ}

theorem pair_cross (hu : p^2=4*u*(u^2+r*u+s)) (hv : q^2=4*v*(v^2+r*v+s))
    (hne : u≠v) :
    (((p-q)/(2*(u-v)))^2-u-v-r)*(((p+q)/(2*(u-v)))^2-u-v-r) =
      ((u*v-s)/(u-v))^2 := by
  let c := u^2*v+u*v^2+2*r*u*v+s*(u+v)
  have ha := sub_ne_zero.mpr hne
  have h₀ := mul_ne_zero (show (4:ℂ)≠0 by norm_num) (pow_ne_zero 2 ha)
  have h₁ : ((p-q)/(2*(u-v)))^2-u-v-r=(4*c-2*p*q)/(4*(u-v)^2) := by
    rw [div_pow, show (2*(u-v))^2=4*(u-v)^2 by ring, eq_div_iff h₀,
      sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ h₀]
    dsimp [c]
    linear_combination hu + hv
  have h₂ : ((p+q)/(2*(u-v)))^2-u-v-r=(4*c+2*p*q)/(4*(u-v)^2) := by
    rw [div_pow, show (2*(u-v))^2=4*(u-v)^2 by ring, eq_div_iff h₀,
      sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ h₀]
    dsimp [c]
    linear_combination hu + hv
  rw [h₁,h₂,div_mul_div_comm,div_pow]
  apply (div_eq_div_iff (mul_ne_zero h₀ h₀) (pow_ne_zero 2 ha)).mpr
  dsimp [c]
  linear_combination -4*q^2*(u-v)^2*hu -16*u*(u^2+r*u+s)*(u-v)^2*hv

theorem pair_scale {h j d : ℂ} (hd : d≠0) (hne : u≠v)
    (hp : h*j=((u*v-s)/(u-v))^2) :
    h/d*(j/d)=((u/d*(v/d)-s/d^2)/(u/d-v/d))^2 := by
  rw [div_mul_div_comm,hp]
  have hu := sub_ne_zero.mpr hne
  rw [← sub_div, div_mul_div_comm]
  simp only [← pow_two]
  rw [← sub_div, div_div_div_comm]
  field_simp
  <;> ring

end Algebra

theorem prod_pair {a b z t : ℂ} (ha : a∉L.lattice) (h2a : a+a ∈ L.lattice)
    (hab : ℘[L] b≠℘[L] a) (hz : z∉L.lattice) (ht : t∉L.lattice)
    (hx : ℘[L] z≠℘[L] t) : x L a b (z+t) * x L a b (z-t) =
      ((x L a b z*x L a b t-lam L a b)/(x L a b z-x L a b t))^2 := by
  have hn : ℘[L] z-℘[L] a≠℘[L] t-℘[L] a := fun h => hx (sub_left_inj.mp h)
  unfold x lam
  apply pair_scale (sub_ne_zero.mpr hab) hn
  have hf := addx L hz (show -t∉L.lattice by simpa using ht)
    (by rw [L.weierstrassP_neg]; exact hx)
  rw [L.weierstrassP_neg,L.derivWeierstrassP_neg,sub_neg_eq_add] at hf
  rw [addx L hz ht hx,sub_eq_add_neg z t,hf]
  have h := pair_cross (tr_cubic L ha h2a hz) (tr_cubic L ha h2a ht) hn
  rw [show ℘[L] z-℘[L] a-(℘[L] t-℘[L] a)=℘[L] z-℘[L] t by ring] at h
  rw [show (℘[L] z-℘[L] a)-(℘[L] t-℘[L] a)=℘[L] z-℘[L] t by ring]
  rw [← h]
  ring

theorem lam_eq {a b c : ℂ} (ha : a∉L.lattice) (h2a : a+a ∈ L.lattice)
    (hb : b∉L.lattice) (h2b : b+b ∈ L.lattice)
    (hc : c∉L.lattice) (h2c : c+c ∈ L.lattice)
    (hba : ℘[L] b≠℘[L] a) (hca : ℘[L] c≠℘[L] a) (hbc : ℘[L] b≠℘[L] c) :
    lam L a b = x L a b c := by
  have h₁ := tr_cubic L ha h2a hb
  rw [zero_two L h2b, zero_pow (by decide : 2 ≠ 0)] at h₁
  have h₂ := tr_cubic L ha h2a hc
  rw [zero_two L h2c, zero_pow (by decide : 2 ≠ 0)] at h₂
  have he := (mul_eq_zero.mp h₁.symm).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hba))
  have hf := (mul_eq_zero.mp h₂.symm).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hca))
  have hr := sub_ne_zero.mpr hba
  unfold lam x
  rw [sq (℘[L] b-℘[L] a), div_eq_div_iff (mul_ne_zero hr hr) hr]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
  linear_combination (℘[L] b-℘[L] a)^2*hf - (℘[L] b-℘[L] a)*(℘[L] c-℘[L] a)*he

theorem cubic_x {a b z : ℂ} (ha : a∉L.lattice) (h2a : a+a ∈ L.lattice)
    (hb : b ∉ L.lattice) (h2b : b+b ∈ L.lattice)
    (hab : ℘[L] b≠℘[L] a) (hz : z∉L.lattice) :
    (℘'[L] z / (℘[L] b-℘[L] a))^2 =
     (℘[L] b-℘[L] a)*(4*x L a b z*(x L a b z-1)*(x L a b z-lam L a b)) := by
  have h₁ := tr_cubic L ha h2a hb
  rw [zero_two L h2b, zero_pow (by decide : 2 ≠ 0)] at h₁
  have he := (mul_eq_zero.mp h₁.symm).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab))
  rw [div_pow,tr_cubic L ha h2a hz]
  have hr := sub_ne_zero.mpr hab
  let j := ℘[L] b-℘[L] a
  let u := ℘[L] z-℘[L] a
  have hg : (℘[L] z-℘[L] a)^2+3*℘[L] a*(℘[L] z-℘[L] a)+(3*℘[L] a^2-L.g₂/4) =
      (u-j)*(u-(3*℘[L] a^2-L.g₂/4)/j) := by
    have hj : j≠0 := hr
    apply mul_left_cancel₀ hj
    rw [mul_left_comm j (u-j),mul_sub j u,mul_div_cancel₀ _ hj]
    dsimp [u,j]
    linear_combination (℘[L] z-℘[L] a)*he
  rw [hg]
  unfold x lam
  dsimp [u,j]
  field_simp
  <;> ring

theorem double {a b z : ℂ} (ha : a∉L.lattice) (h2a : a+a ∈ L.lattice)
    (hb : b ∉ L.lattice) (h2b : b+b ∈ L.lattice)
    (hab : ℘[L] b≠℘[L] a) (hz : z∉L.lattice) (h2z : z+z ∉ L.lattice) :
    x L a b (z+z) * (4*x L a b z*(x L a b z-1)*(x L a b z-lam L a b))
      = (x L a b z ^ 2-lam L a b)^2 := by
  let X := x L a b
  let D := ℘[L] b-℘[L] a
  have hD : D≠0 := sub_ne_zero.mpr hab
  have hy : HasDerivAt X (℘'[L] z/D) z := ((diff₁ L hz).sub_const _).div_const _
  have hs : Tendsto (fun t => t⁻¹ * (X (z+t) - X z)) (𝓝[≠] 0) (𝓝 (℘'[L] z/D)) := by
    simpa only [smul_eq_mul] using hy.tendsto_slope_zero
  have hc (w : ℂ) (hw : w ∉ L.lattice) :
      Tendsto (fun t => X (w+t)) (𝓝[≠] 0) (𝓝 (X w)) := by
    have hw' : ContinuousAt X w := (((diff₁ L hw).sub_const _).div_const D).continuousAt
    have hu : Tendsto (fun t => w+t) (𝓝[≠] (0:ℂ)) (𝓝 w) := by
      simpa using (tendsto_const_nhds (x:=w) (f:=𝓝[≠] (0:ℂ))).add
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact hw'.tendsto.comp hu
  have hp : Tendsto (fun t => (pol L t - ℘[L] a*t^2)/D) (𝓝[≠] 0) (𝓝 (1/D)) := by
    have he : ContinuousAt (fun t => (pol L t - ℘[L] a*t^2)/D) 0 := by
      have := (pol_a L).continuousAt
      fun_prop
    simpa only [pol_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using
      he.tendsto.mono_left (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hb₀ : Tendsto (fun t => (X (z+t)*X z-lam L a b)^2) (𝓝[≠] 0)
      (𝓝 ((X z*X z-lam L a b)^2)) :=
    (((hc _ hz).mul tendsto_const_nhds).sub tendsto_const_nhds).pow 2
  have hv : X (z+z)*(1/D)*(℘'[L] z/D)^2=(X z*X z-lam L a b)^2 := by
    refine tendsto_nhds_unique_of_eventuallyEq (((hc _ h2z).mul hp).mul (hs.pow 2)) hb₀ ?_
    have he (w : ℂ) (hw : w∉L.lattice) : ∀ᶠ t in 𝓝[≠] (0:ℂ), w+t ∉ L.lattice := by
      have h : ∀ᶠ t in 𝓝 (0:ℂ), w+t ∉ L.lattice :=
        (continuousAt_const.add continuousAt_id).preimage_mem_nhds
          (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hw : w+0 ∉ L.lattice))
      exact h.filter_mono nhdsWithin_le_nhds
    filter_upwards [near_zero L,he _ hz,he _ h2z,self_mem_nhdsWithin] with t ht h₁ h₂ h₃
    have ht₀ : t ≠ 0 := h₃
    have hn : ℘[L] (z+t)≠℘[L] z := by
      rw [ne_eq,nequiv L h₁ hz]
      rw [show z+t+z=z+z+t by ring,show z+t-z=t by ring]
      exact fun he => he.elim ht h₂
    have hn' : X (z+t)≠X z := by
      intro h
      have he := congrArg (· * D) h
      change ((℘[L] (z+t)-℘[L] a)/D)*D = ((℘[L] z-℘[L] a)/D)*D at he
      rw [div_mul_cancel₀ _ hD,div_mul_cancel₀ _ hD] at he
      exact hn (sub_left_inj.mp he)
    have hh := prod_pair L ha h2a hab h₁ hz hn
    rw [show z+t+z=z+z+t by ring,show z+t-z=t by ring,div_pow,eq_div_iff
      (pow_ne_zero 2 (sub_ne_zero.mpr hn'))] at hh
    have hr : (pol L t-℘[L] a*t^2)/D = t^2 * X t := by
      rw [pol_nb L ht₀]
      unfold X x D
      ring
    simp only [hr]
    calc
      _ = X (z+z+t)*X t*(X (z+t)-X z)^2 := by field_simp
      _ = _ := hh
  rw [show (℘'[L] z/D)^2=D*(4*X z*(X z-1)*(X z-lam L a b)) from
    cubic_x L ha h2a hb h2b hab hz] at hv
  rw [mul_assoc _ (1/D),← mul_assoc (1/D),one_div,inv_mul_cancel₀ hD,one_mul,← sq (X z)] at hv
  exact hv

#print axioms DotsCurve.Center.Receiver.WP.prod_pair
#print axioms DotsCurve.Center.Receiver.WP.lam_eq
#print axioms DotsCurve.Center.Receiver.WP.cubic_x
#print axioms DotsCurve.Center.Receiver.WP.double
end DotsCurve.Center.Receiver.WP
