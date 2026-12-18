import DotsCMHecke
import DotsCMPrimitive
import DotsKummerComplex
import Mathlib.Analysis.Meromorphic.Order
import DotsCMFrame
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Calculus.DSlope

/-! CP320. A single convergent identity of the two affine coordinates on
an open germ, for the true integrated Euler series and the actual complex
Legendre uniformization, suffices on the entire upper half-plane. Neither
the identity nor the existence of a rational modular model is postulated
inside the definitions. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Return.Landing
open AstraSelmer DotsCurve.Good WeierstrassCurve PeriodPair
open Velu QSeries UpperHalfPlane Filter Topology
open scoped Classical

variable {m : ℚ} {N : ℕ} {b : ℕ → ℤ} {L : PeriodPair} {a d z z₀ c : ℂ}
    {M : Model}

def chart (M : Model) (N : ℕ) (z : ℂ) : Fin 3 → ℂ :=
  coords M ![jj (ofComplex z),jj (ofComplex ((N:ℂ)*z))]

theorem chart_val (M : Model) (hN : 1<N) (z : ℍ) :
    chart M N z = coords M (bothJ hN z) := by
  unfold chart bothJ
  rw [ofComplex_apply,show ofComplex ((N:ℂ)*z) = otherZ hN z from ofComplex_apply (otherZ hN z)]

theorem jj_holo : AnalyticOnNhd ℂ (jj ∘ ofComplex) {z : ℂ | 0<z.im} := by
  refine (UpperHalfPlane.mdifferentiable_iff.mp ?_).analyticOnNhd isOpen_upperHalfPlaneSet
  exact (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

theorem chart_holo (M : Model) (hN : 1<N) (i : Fin 3) :
    AnalyticOnNhd ℂ (fun z => chart M N z i) {z : ℂ | 0<z.im} := by
  intro z hz
  have hj := jj_holo z hz
  have hn : 0<((N:ℂ)*z).im := (otherZ hN ⟨z,hz⟩).im_pos
  have hj' := (jj_holo _ hn).comp
    (show AnalyticAt ℂ (fun x : ℂ => (N:ℂ)*x) z from analyticAt_const.mul analyticAt_id)
  have hpair (j : Fin 2) : AnalyticAt ℂ
      (fun u : ℂ => ![jj (ofComplex u),jj (ofComplex ((N:ℂ)*u))] j) z := by
    fin_cases j
    · exact hj
    · exact hj'
  unfold chart coords
  induction M i using MvPolynomial.induction_on with
  | C k =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact analyticAt_const
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P j hp =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    exact hp.mul (hpair j)

theorem target (m : ℚ) (hm : m≠0) (hm' : m≠1) :
    ∃ (L : PeriodPair) (a d : ℂ), Nonempty (DotsCM.Analytic.Mark L a d) ∧
      WP.lam L a d=(m:ℂ) := by
  obtain ⟨L,a,d,h,h'⟩ := complex_target (m:ℂ) (by exact_mod_cast hm) (by exact_mod_cast hm')
  exact ⟨L,a,d,DotsCM.Analytic.Mark.exists_of_periods h.na h.nb h.ta h.tb h.ba,h'⟩

def periodMap (D : DotsCM.Analytic.Mark L a d) (hm : WP.lam L a d=(m:ℂ)) :
    ℂ →+ Points (m:ℂ) := (pointHom (RingHom.id ℂ) hm).comp D.map

theorem period_kernel (D : DotsCM.Analytic.Mark L a d) (hm : WP.lam L a d=(m:ℂ))
    (z : ℂ) : periodMap D hm z=0 ↔ z∈L.lattice := by
  have inj := onPoints_injective (RingHom.id ℂ) (m:=WP.lam L a d) (n:=(m:ℂ)) hm
  constructor
  · intro h
    apply D.zero_iff.mp
    apply inj
    exact h
  · intro h
    exact congrArg (onPoints (RingHom.id ℂ) (m:=WP.lam L a d) (n:=(m:ℂ)) hm)
      (D.zero_iff.mpr h)

theorem period_near (D : DotsCM.Analytic.Mark L a d) (hm : WP.lam L a d=(m:ℂ))
    (hb : Allow N b) (hc : c≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), periodMap D hm (c*eichlerDisk m N b t)≠0 := by
  filter_upwards [disk_off L m hb hc] with t ht
  exact mt (period_kernel D hm _).mp ht

private theorem half_conn : IsPreconnected {z : ℂ | 0<z.im} :=
  (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected

private theorem spread {f g : ℂ → ℂ}
    (hf : MeromorphicOn f {z : ℂ | 0<z.im}) (hg : MeromorphicOn g {z : ℂ | 0<z.im})
    (hz₀ : 0<z₀.im) (he : f =ᶠ[𝓝 z₀] g) (hz : 0<z.im) : f =ᶠ[𝓝[≠] z] g := by
  have h := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected half_conn
    (x:=z₀) (y:=z) hz₀ hz (meromorphicOrderAt_eq_top_iff.mpr
      ((he.filter_mono nhdsWithin_le_nhds).mono fun _ he => sub_eq_zero.mpr he))
  exact (meromorphicOrderAt_eq_top_iff.mp h).mono fun _ he => sub_eq_zero.mp he

private theorem by_limit {f g : ℂ → ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : f =ᶠ[𝓝[≠] z] g) : f z=g z :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

private theorem pole {X Z G : ℂ → ℂ}
    (hX : ContinuousAt X z) (hZ : ContinuousAt Z z)
    (hG : AnalyticOnNhd ℂ G {z : ℂ | 0<z.im}) (hz : 0<z.im)
    (hz₀ : 0<z₀.im) (h₀ : G z₀∉L.lattice) (hh : G z∈L.lattice)
    (hd : ℘[L] d ≠ ℘[L] a)
    (h : ∀ᶠ t in 𝓝[≠] z, X t = Z t * WP.x L a d (G t)) :
    Z z=0 := by
  have hu := (hG z hz).continuousAt
  have hn : ∀ᶠ t in 𝓝[≠] z, G t ≠ G z := by
    refine ((hG z hz).eventually_eq_or_eventually_ne (analyticAt_const (v:=G z))).resolve_left ?_
    intro he
    have hx := hG.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v:=G z)) half_conn (z₀:=z) hz he (show z₀∈_ from hz₀)
    exact h₀ (by rw [hx]; exact hh)
  let v := fun t => (G t-G z)^2
  have hv : ContinuousAt v z := (hu.sub continuousAt_const).pow 2
  have hp : ContinuousAt (fun t => L.weierstrassPExcept (G z) (G t)) z :=
    (L.analyticAt_weierstrassPExcept (G z)).continuousAt.comp hu
  have ha : ContinuousAt (fun t => v t * ((℘[L] d-℘[L] a)*X t + Z t*℘[L] a)) z :=
    hv.mul ((continuousAt_const.mul hX).add (hZ.mul continuousAt_const))
  have hb : ContinuousAt (fun t => Z t * (v t * L.weierstrassPExcept (G z) (G t)+1-
      v t / G z ^ 2)) z :=
    hZ.mul (((hv.mul hp).add continuousAt_const).sub (hv.div_const _))
  suffices he : v z * ((℘[L] d-℘[L] a)*X z + Z z*℘[L] a) =
      Z z * (v z * L.weierstrassPExcept (G z) (G z)+1-v z / G z^2) by
    simpa [v] using he.symm
  refine by_limit ha hb ?_
  filter_upwards [h,hn] with t he hne
  have hh' := L.ite_eq_one_sub_sq_mul_weierstrassP _ hh (G t)
  rw [ite_eq_right hne] at hh'
  dsimp only [v]
  rw [←hh',he,WP.x]
  have : ℘[L] d-℘[L] a ≠0 := sub_ne_zero.mpr hd
  field_simp
  ring

/-- Holomorphic parametrization upstairs, before dividing by the periods. -/
def arg (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (c z : ℂ) := c * eichler m N b z

theorem arg_holo (m : ℚ) (hb : Allow N b) (c : ℂ) :
    AnalyticOnNhd ℂ (arg m N b c) {z : ℂ | 0<z.im} :=
  fun _ hz => analyticAt_const.mul (eichler_analytic m hb hz)

theorem x_mero (m : ℚ) (hb : Allow N b) (c : ℂ) (L : PeriodPair) (a d : ℂ) :
    MeromorphicOn (fun z => WP.x L a d (arg m N b c z)) {z : ℂ | 0<z.im} := by
  intro z hz
  exact (((L.meromorphic_weierstrassP _).comp_analyticAt (arg_holo m hb c z hz)).sub
    (.const _ _)).div (.const _ _)

theorem y_mero (m : ℚ) (hb : Allow N b) (c : ℂ) (D : DotsCM.Analytic.Mark L a d) :
    MeromorphicOn (fun z => D.y (arg m N b c z)) {z : ℂ | 0<z.im} := by
  intro z hz
  exact (((L.meromorphic_derivWeierstrassP _).comp_analyticAt (arg_holo m hb c z hz)).div
    (.const _ _)).div (.const _ _)

private def defect (m : ℂ) (p : Fin 3 → ℂ) :=
  p 1 ^ 2 * p 2 - (p 0 ^ 3 + (-(1+m)) * p 0 ^ 2 * p 2 + m * p 0 * p 2 ^ 2)

private theorem defect_iff (m : ℂ) (p : Fin 3 → ℂ) :
    (leg m).Equation p ↔ defect m p = 0 := by
  rw [Projective.equation_iff]
  simp only [leg,zero_mul,add_zero]
  rfl

private theorem defect_of_match (D : DotsCM.Analytic.Mark L a d)
    (hm : WP.lam L a d=(m:ℂ)) {p : Fin 3 → ℂ} {u : ℂ} (hu : u∉L.lattice)
    (hX : p 0=p 2*WP.x L a d u) (hY : p 1=p 2*D.y u) :
    defect (m:ℂ) p = 0 := by
  have h := equation.mp (D.regular hu).1
  rw [hm] at h
  rw [defect,hX,hY]
  linear_combination (p 2)^3 * h

private theorem affine_of_match (D : DotsCM.Analytic.Mark L a d)
    (hm : WP.lam L a d=(m:ℂ)) {p : Fin 3 → ℂ} {u : ℂ} (hu : u∉L.lattice)
    (hr : (leg (m:ℂ)).Nonsingular p)
    (hX : p 0=p 2*WP.x L a d u) (hY : p 1=p 2*D.y u) :
    toPoint (v:=(m:ℂ)) p = periodMap D hm u := by
  have hn : p 2 ≠ 0 := by
    intro hn
    exact Projective.Y_ne_zero_of_Z_eq_zero hr hn (by simpa only [hn,zero_mul] using hY)
  refine (Projective.Point.toAffine_of_Z_ne_zero hr hn).trans ?_
  have ho : (E (m:ℂ)).Nonsingular (WP.x L a d u) (D.y u) := by
    rw [←hm];exact D.regular hu
  have ht : periodMap D hm u = .some _ _ ho := by
    exact congrArg (onPoints (RingHom.id ℂ) (m:=WP.lam L a d) (n:=(m:ℂ)) hm) (D.off hu)
  rw [ht]
  erw [Affine.Point.some.injEq]
  exact ⟨(div_eq_iff hn).mpr (hX.trans (mul_comm ..)),(div_eq_iff hn).mpr
    (hY.trans (mul_comm ..))⟩

/-- Propagation on the connected upper half-plane. If a period is met, the
normalized denominator of every regular chart vanishes there; if not, the
point really is the affine pair, including both signs. -/
theorem param_of_germ (D : DotsCM.Analytic.Mark L a d)
    (hm : WP.lam L a d=(m:ℂ)) (hN : 1<N) (hb : Allow N b)
    (hz₀ : 0<z₀.im) (h₀ : arg m N b c z₀∉L.lattice)
    (he : ∀ᶠ z in 𝓝 z₀,
       chart M N z 0 = chart M N z 2 * WP.x L a d (arg m N b c z) ∧
       chart M N z 1 = chart M N z 2 * D.y (arg m N b c z)) :
    Param M m hN b (periodMap D hm) c := by
  let G := arg m N b c
  let X := fun z => chart M N z 0
  let Y := fun z => chart M N z 1
  let Z := fun z => chart M N z 2
  have hx := chart_holo M hN 0
  have hy := chart_holo M hN 1
  have hz := chart_holo M hN 2
  have hg := arg_holo m hb c
  have hpol : AnalyticOnNhd ℂ (fun z => defect (m:ℂ) (chart M N z)) {z:ℂ | 0<z.im} := by
    intro z hu
    have i := hx z hu
    have j := hy z hu
    have k := hz z hu
    exact ((j.pow 2).mul k).sub (((i.pow 3).add
      ((analyticAt_const.mul (i.pow 2)).mul k)).add ((analyticAt_const.mul i).mul (k.pow 2)))
  have hn : (fun z => defect (m:ℂ) (chart M N z)) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [he,(hg _ hz₀).continuousAt.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds h₀)] with z h hh
    exact defect_of_match D hm hh h.1 h.2
  intro u
  let z : ℂ := u
  have hu : 0<z.im := u.im_pos
  rw [←chart_val M hN u]
  refine ⟨(defect_iff _ _).mpr
    (hpol.eqOn_zero_of_preconnected_of_eventuallyEq_zero half_conn hz₀ hn hu),fun hr => ?_⟩
  have hX : ∀ᶠ t in 𝓝[≠] z, X t = Z t * WP.x L a d (G t) :=
    spread (f:=X) (g:=fun t => Z t * WP.x L a d (G t))
      (fun t hp => (hx t hp).meromorphicAt)
      (fun t hp => (hz t hp).meromorphicAt.mul (x_mero m hb c L a d t hp))
      hz₀ (he.mono fun _ h => h.1) hu
  by_cases hp : G z∈L.lattice
  · have h0 : Z z=0 := pole (hx z hu).continuousAt (hz z hu).continuousAt hg hu hz₀ h₀ hp D.hd hX
    exact (Projective.Point.toAffine_of_Z_eq_zero (W:=leg (m:ℂ)) h0).trans
      ((period_kernel D hm _).mpr hp).symm
  have hY : ∀ᶠ t in 𝓝[≠] z, Y t = Z t * D.y (G t) :=
    spread (f:=Y) (g:=fun t => Z t * D.y (G t))
      (fun t hp => (hy t hp).meromorphicAt)
      (fun t hp => (hz t hp).meromorphicAt.mul (y_mero m hb c D t hp))
      hz₀ (he.mono fun _ h => h.2) hu
  have h₁ : ContinuousAt (fun t => WP.x L a d (G t)) z :=
    (((L.analyticOnNhd_weierstrassP _ hp).continuousAt.comp
      (hg z hu).continuousAt).sub continuousAt_const).div_const _
  have h₂ : ContinuousAt (fun t => D.y (G t)) z :=
    (((L.analyticOnNhd_derivWeierstrassP _ hp).continuousAt.comp
      (hg z hu).continuousAt).div_const _).div_const _
  exact affine_of_match D hm hp hr
    (by_limit (hx z hu).continuousAt ((hz z hu).continuousAt.mul h₁) hX)
    (by_limit (hy z hu).continuousAt ((hz z hu).continuousAt.mul h₂) hY)

end DotsCurve.Center.Receiver.CM.Return.Landing
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.target
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.period_near
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.x_mero
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.param_of_germ
end

/-! CP321. Genuine cusp coordinates. The scale c is δ/r, where the
marked-period normalization r satisfies r²=℘(d)-℘(a) and δ is a nonzero
rational differential scalar. We remove the true orders 2 and 3 and derive
the regular singular differential and cubic identities. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open Filter Topology PeriodPair
open scoped Classical

variable {L : PeriodPair} {a d : ℂ} (D : DotsCM.Analytic.Mark L a d)
    {m : ℚ} {N : ℕ} {b : ℕ → ℤ} {δ : ℚ} {t : ℂ}

def variableAt (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) (t : ℂ) :=
  ((δ:ℂ)/D.r)*eichlerDisk m N b t

def hub (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) (t : ℂ) :=
  (δ:ℂ) * dslope (eichlerDisk m N b) 0 t

def Xreg (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) (t : ℂ) :=
  let u := variableAt D m N b δ t
  (1 + u^2 * (L.weierstrassPExcept 0 u-℘[L] a))/(hub m N b δ t)^2

def Yreg (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) (t : ℂ) :=
  let u := variableAt D m N b δ t
  (-1 + u^3 * L.derivWeierstrassPExcept 0 u / 2)/(hub m N b δ t)^3

theorem variable_zero (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) :
    variableAt D m N b δ 0=0 := by rw [variableAt,disk_zero,mul_zero]

theorem hub_zero (m : ℚ) (hb : Allow N b) (δ : ℚ) :
    hub m N b δ 0=(δ:ℂ) := by rw [hub,dslope_same,(disk_lead m hb).deriv,mul_one]

theorem hub_id (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) (t : ℂ) :
    variableAt D m N b δ t * D.r = t * hub m N b δ t := by
  have ht : t*dslope (eichlerDisk m N b) 0 t=eichlerDisk m N b t := by
    simpa only [sub_zero,disk_zero,smul_eq_mul] using sub_smul_dslope (eichlerDisk m N b) 0 t
  rw [variableAt,hub,←ht]
  have hd := D.rne
  field_simp

theorem X_zero (m : ℚ) (hb : Allow N b) (δ : ℚ) :
    Xreg D m N b δ 0 = 1/(δ:ℂ)^2 := by
  simp [Xreg,variable_zero,hub_zero m hb]

theorem Y_zero (m : ℚ) (hb : Allow N b) (δ : ℚ) :
    Yreg D m N b δ 0 = -1/(δ:ℂ)^3 := by
  simp [Yreg,variable_zero,hub_zero m hb]

theorem X_analytic (m : ℚ) (hb : Allow N b) (hd : δ≠0) :
    AnalyticAt ℂ (Xreg D m N b δ) 0 := by
  have h := disk_analytic m hb (t:=0) (by simp)
  have hU : AnalyticAt ℂ (variableAt D m N b δ) 0 := analyticAt_const.mul h
  have hV : AnalyticAt ℂ (hub m N b δ) 0 := analyticAt_const.mul (h.dslope 0)
  have hP : AnalyticAt ℂ (L.weierstrassPExcept 0) (variableAt D m N b δ 0) :=
    by rw [variable_zero];exact L.analyticAt_weierstrassPExcept 0
  exact (analyticAt_const.add ((hU.pow 2).mul ((hP.comp hU).sub analyticAt_const))).div
    (hV.pow 2) (pow_ne_zero 2 (by rw [hub_zero m hb];exact_mod_cast hd))

theorem Y_analytic (m : ℚ) (hb : Allow N b) (hd : δ≠0) :
    AnalyticAt ℂ (Yreg D m N b δ) 0 := by
  have h := disk_analytic m hb (t:=0) (by simp)
  have hU : AnalyticAt ℂ (variableAt D m N b δ) 0 := analyticAt_const.mul h
  have hV : AnalyticAt ℂ (hub m N b δ) 0 := analyticAt_const.mul (h.dslope 0)
  have hP : AnalyticAt ℂ (L.derivWeierstrassPExcept 0) (variableAt D m N b δ 0) :=
    by rw [variable_zero];exact L.analyticAt_derivWeierstrassPExcept 0
  exact (analyticAt_const.add (((hU.pow 3).mul (hP.comp hU)).div
    (analyticAt_const (v:=(2:ℂ))) (by norm_num))).div
    (hV.pow 3) (pow_ne_zero 3 (by rw [hub_zero m hb];exact_mod_cast hd))

theorem lens_x (hu : variableAt D m N b δ t∉L.lattice) :
    Xreg D m N b δ t=t^2*WP.x L a d (variableAt D m N b δ t) := by
  set u := variableAt D m N b δ t
  have hu0 : u≠0 := fun he => hu (by rw [he]; exact zero_mem _)
  have hr := D.rne
  have h := hub_id D m N b δ t
  change u * D.r = t * hub m N b δ t at h
  have hh := mul_ne_zero hu0 hr
  rw [h] at hh
  have hv := right_ne_zero_of_mul hh
  have hp : ℘[L] u=L.weierstrassPExcept 0 u + 1/u^2 := by
    simpa using (L.weierstrassPExcept_add 0 u).symm
  change (1+u^2*(L.weierstrassPExcept 0 u-℘[L] a))/(hub m N b δ t)^2=_
  generalize hub m N b δ t = v at h hv ⊢
  rw [WP.x,hp,←D.sq,show t=u*D.r/v from (eq_div_iff hv).mpr h.symm]
  field_simp
  ring

theorem lens_y (hu : variableAt D m N b δ t∉L.lattice) :
    Yreg D m N b δ t=t^3*D.y (variableAt D m N b δ t) := by
  set u := variableAt D m N b δ t
  have hu0 : u≠0 := fun he => hu (by rw [he]; exact zero_mem _)
  have hr := D.rne
  have h := hub_id D m N b δ t
  change u * D.r = t * hub m N b δ t at h
  have hh := mul_ne_zero hu0 hr
  rw [h] at hh
  have hv := right_ne_zero_of_mul hh
  have hp : ℘'[L] u=L.derivWeierstrassPExcept 0 u-2/u^3 := by
    simpa using (L.derivWeierstrassPExcept_sub 0 u).symm
  change (-1+u^3*L.derivWeierstrassPExcept 0 u/2)/(hub m N b δ t)^3=_
  generalize hub m N b δ t = v at h hv ⊢
  rw [DotsCM.Analytic.Mark.y,hp,←D.sq,show t=u*D.r/v from
    (eq_div_iff hv).mpr h.symm]
  field_simp
  ring

theorem lens_diff (hb : Allow N b) (ht : ‖t‖<1)
    (hu : variableAt D m N b δ t∉L.lattice) :
    t * deriv (Xreg D m N b δ) t - 2 * Xreg D m N b δ t =
      2*(δ:ℂ) * deriv (eichlerDisk m N b) t * Yreg D m N b δ t := by
  have hF := (disk_analytic m hb ht).differentiableAt.hasDerivAt
  have hU : HasDerivAt (variableAt D m N b δ)
      ((δ:ℂ)/D.r * deriv (eichlerDisk m N b) t) t := hF.const_mul _
  have hx := ((WP.diff₁ L hu).comp t hU).sub_const (℘[L] a)
  have hg := ((hasDerivAt_id' t).fun_pow 2).mul (hx.div_const (℘[L] d-℘[L] a))
  have hEq : Xreg D m N b δ =ᶠ[𝓝 t] (fun s : ℂ =>
      s^2*WP.x L a d (variableAt D m N b δ s)) := by
    filter_upwards [hU.continuousAt.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with s hs
    exact lens_x D hs
  rw [(hg.congr_of_eventuallyEq hEq).deriv,lens_x D hu,lens_y D hu]
  dsimp only [WP.x,DotsCM.Analytic.Mark.y,Function.comp_apply,id_eq]
  have hr := D.rne
  have hn := sub_ne_zero.mpr D.hd
  norm_num
  field_simp
  ring

theorem lens_cubic (hm : WP.lam L a d=(m:ℂ))
    (hu : variableAt D m N b δ t∉L.lattice) :
    (Yreg D m N b δ t)^2 = Xreg D m N b δ t *
      (Xreg D m N b δ t - t^2) * (Xreg D m N b δ t - (m:ℂ)*t^2) := by
  have h := DotsCurve.equation.mp (D.regular hu).1
  rw [hm] at h
  rw [lens_x D hu,lens_y D hu,mul_pow,h]
  ring

theorem punctured (m : ℚ) (hb : Allow N b) (hd : δ≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), variableAt D m N b δ t∉L.lattice :=
  disk_off L m hb (div_ne_zero (by exact_mod_cast hd) D.rne)

theorem cusp_system (hm : WP.lam L a d=(m:ℂ)) (hb : Allow N b) (hd : δ≠0) :
    ∀ᶠ t in 𝓝 (0:ℂ),
      (Yreg D m N b δ t)^2 = Xreg D m N b δ t *
        (Xreg D m N b δ t - t^2) * (Xreg D m N b δ t - (m:ℂ)*t^2) ∧
      t * deriv (Xreg D m N b δ) t - 2 * Xreg D m N b δ t =
        2*(δ:ℂ) * deriv (eichlerDisk m N b) t * Yreg D m N b δ t := by
  have hp := punctured D m hb hd
  rw [eventually_nhdsWithin_iff] at hp
  filter_upwards [hp,Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with t h ht
  rw [Metric.mem_ball,dist_zero_right] at ht
  by_cases hn : t=0
  · subst t
    have hu : (δ:ℂ)≠0 := by exact_mod_cast hd
    rw [Y_zero D m hb,X_zero D m hb,(disk_lead m hb).deriv]
    constructor <;> field_simp <;> ring
  · exact ⟨lens_cubic D hm (h hn),lens_diff D hb ht (h hn)⟩

end DotsCurve.Center.Receiver.CM.QSeries
#print axioms DotsCurve.Center.Receiver.CM.QSeries.X_analytic
#print axioms DotsCurve.Center.Receiver.CM.QSeries.Y_analytic
#print axioms DotsCurve.Center.Receiver.CM.QSeries.lens_x
#print axioms DotsCurve.Center.Receiver.CM.QSeries.lens_y
#print axioms DotsCurve.Center.Receiver.CM.QSeries.cusp_system
end
