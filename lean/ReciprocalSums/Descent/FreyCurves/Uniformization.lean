import ReciprocalSums.Descent.FreyCurves.OneForm
import ReciprocalSums.Descent.Weierstrass
import ReciprocalSums.Descent.FreyCurves.Mellin
import ReciprocalSums.Descent.FreyCurves.QGerm

/-! Continuation of homogeneous points and the genuine projective
Weierstrass uniformization, including all periods as points at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

open Set PeriodPair

lemma Chart.continue_at {I K:ℂ→T} (hf:Chart I F z) (hg:Chart K G z)
    (hz:z∈closure (interior {u:ℂ|Same (I u) (K u)})) :
    z∈interior {u:ℂ|Same (I u) (K u)} := by
  by_contra he
  have hx : ∀ᶠ u in 𝓝 z,∀i:Fin 3,(F u ⨯₃ G u) i=0 := by
    apply eventually_all.mpr
    intro i
    have h : AnalyticAt ℂ (fun u => (F u ⨯₃ G u) i) z := by
      have f0 := hf.1 0
      have f1 := hf.1 1
      have f2 := hf.1 2
      have g0 := hg.1 0
      have g1 := hg.1 1
      have g2 := hg.1 2
      fin_cases i <;> simp [cross_apply] <;> fun_prop
    apply h.eventually_eq_zero_or_eventually_ne_zero.resolve_right
    intro hn
    obtain ⟨u,hu,h₁,h₂,h₃⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      (hf.2.2.and (hg.2.2.and (eventually_nhdsWithin_iff.mp hn)))).exists
    have hu' : u≠z := fun h' => he (h' ▸ hu)
    have hw : Same (I u) (K u) := interior_subset hu
    exact h₃ hu' (congrFun (Same.trans (Same.symm h₁) (hw.trans h₂)).cross i)
  apply he
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hf.eventually,hg.eventually,hx] with u hu hv hh
  exact hu.2.2.self_of_nhds.trans ((same_of_cross hu.2.1 hv.2.1
    (funext hh)).trans hv.2.2.self_of_nhds.symm)

lemma spread {I K:ℂ→T} (hi:∀x:ℂ,0<x.im→∃F,Chart I F x)
    (hk:∀x:ℂ,0<x.im→∃G,Chart K G x)
    (hz:0<z.im) (h:∀ᶠ u in 𝓝 z,Same (I u) (K u)) :
    ∀x:ℂ,0<x.im→Same (I x) (K x) := by
  let U := interior {u:ℂ|Same (I u) (K u)}
  have hu : {u:ℂ|0<u.im} ⊆ U ∪ (closure U)ᶜ := by
    intro t ht
    obtain ⟨F,hf⟩ := hi t ht
    obtain ⟨G,hg⟩ := hk t ht
    exact or_iff_not_imp_right.mpr (fun h' => hf.continue_at hg (not_not.mp h'))
  have hw := (convex_halfSpace_im_gt 0).isPreconnected.subset_left_of_subset_union
    isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hu
    ⟨z,hz,mem_interior_iff_mem_nhds.mpr h⟩
  exact fun _ hx => interior_subset (hw hx)

def kappa (a:ℂ) := (4*a+1)/12

def pt (a x y:ℂ) : T := ![x-kappa a,(y-(x-kappa a))/2,1]

lemma pt_ne (a x y:ℂ) : pt a x y≠0 := fun h => one_ne_zero (α:=ℂ) (congrFun h 2)

variable (L:PeriodPair)

def wp (a z:ℂ) : T :=
  if z∈L.lattice then ![0,1,0] else pt a (℘[L] z) (℘'[L] z)

theorem wp_kernel {x y:ℂ} (he:Same (wp L a x) (wp L a y)) : x-y∈L.lattice := by
  obtain ⟨c,hc,h⟩ := he
  by_cases hx:x∈L.lattice
  · by_cases hy:y∈L.lattice
    · exact L.lattice.sub_mem hx hy
    apply False.elim
    apply hc
    simpa [wp,hx,hy,pt] using (h 2).symm
  by_cases hy:y∈L.lattice
  · apply False.elim
    simpa [wp,hx,hy,pt] using h 2
  have hh : c=1 := by simpa [wp,hx,hy,pt] using (h 2).symm
  have hp : ℘[L] x=℘[L] y := by simpa [wp,hx,hy,pt,hh] using h 0
  have hd : ℘'[L] x=℘'[L] y := by
    have h' := h 1
    rw [wp,wp,ite_eq_right hx,ite_eq_right hy,hh,one_mul] at h'
    change (℘'[L] x-(℘[L] x-kappa a))/2=(℘'[L] y-(℘[L] y-kappa a))/2 at h'
    linear_combination 2*h' + hp
  exact WP.eq_mod L hx hy hp hd

lemma wp_period {t:ℂ} (ht:t∈L.lattice) (u:ℂ) : wp L a (u+t)=wp L a u := by
  have h : u+t ∈ L.lattice ↔ u∈L.lattice := by
    refine ⟨fun h => ?_,fun h => L.lattice.add_mem h ht⟩
    simpa using L.lattice.sub_mem h ht
  have h₁ : ℘[L] (u+t)=℘[L] u := L.weierstrassP_add_coe u ⟨t,ht⟩
  have h₂ : ℘'[L] (u+t)=℘'[L] u := L.derivWeierstrassP_add_coe u ⟨t,ht⟩
  simp only [wp,h,h₁,h₂]

lemma wp_zero_chart (a:ℂ) : ∃ G,Chart (wp L a) G 0 := by
  let x := fun u:ℂ => u*WP.pol L u-kappa a*u^3
  let G : ℂ→T := fun u => ![x u,(WP.dp L u-x u)/2,u^3]
  have hx : AnalyticAt ℂ x 0 := (analyticAt_id.mul (WP.pol_a L)).sub
    ((analyticAt_const (v:=kappa a)).mul (analyticAt_id.pow 3))
  have hg : Gamma G 0 := by
    intro i
    fin_cases i
    · exact hx
    · exact ((WP.dp_a L).sub hx).div_const (c:=2)
    · exact analyticAt_id.pow 3
  have hv : G 0 1= -1 := by norm_num [G,x,WP.dp_zero]
  refine ⟨G,hg,fun h => neg_ne_zero.mpr (one_ne_zero (α:=ℂ)) (hv.symm.trans (congrFun h 1)),?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (WP.near_zero L)] with u hu
  apply Same.symm
  by_cases h:u=0
  · subst u
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun i => ?_⟩
    fin_cases i <;> norm_num [G,x,WP.dp_zero,wp]
  refine ⟨u^3,pow_ne_zero _ h,fun i => ?_⟩
  rw [wp,ite_eq_right (hu h)]
  fin_cases i <;> simp [pt,G,x,WP.pol_nb L h,WP.dp_nb L h] <;> ring

theorem wp_chart (a z:ℂ) : ∃ G,Chart (wp L a) G z := by
  by_cases hz:z∈L.lattice
  · obtain ⟨F,hf⟩ := wp_zero_chart L a
    let u := fun t:ℂ => t-z
    have he : u z=0 := sub_self _
    have hu : AnalyticAt ℂ u z := by unfold u; fun_prop
    refine ⟨F ∘ u,fun i => (hf.1 i).comp_of_eq hu he,?_,?_⟩
    · rw [Function.comp_apply,he];exact hf.2.1
    have ht : Tendsto u (𝓝 z) (𝓝 0) := by rw [←he];exact hu.continuousAt
    filter_upwards [ht.eventually hf.2.2] with t hh
    have eq : wp L a t=wp L a (u t) := by simpa [u] using wp_period (a:=a) L hz (t-z)
    rw [eq];exact hh
  refine ⟨fun u => pt a (℘[L] u) (℘'[L] u),?_,pt_ne _ _ _,?_⟩
  · have hx := L.analyticOnNhd_weierstrassP z hz
    have hy := L.analyticOnNhd_derivWeierstrassP z hz
    intro i
    fin_cases i <;> simp [pt] <;> fun_prop
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
  change u∉L.lattice at hu
  rw [wp,ite_eq_right hu]
  exact Same.refl _

theorem wp_family (a:ℂ) {g:ℂ→ℂ} (hg:AnalyticAt ℂ g z) :
    ∃ G,Chart (wp L a ∘ g) G z := by
  obtain ⟨F,hF⟩ := wp_chart L a (g z)
  exact ⟨F ∘ g,fun i => (hF.1 i).comp hg,hF.2.1,hg.continuousAt.eventually hF.2.2⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
end

/-! The elliptic logarithm is not an extra hypothesis. A primitive of the
projective residue recovers the original point map on every chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

open Set PeriodPair
variable {p q P Q ω g:ℂ→ℂ} {N:ℕ}

def Flow (c:ℂ) (p q ω:ℂ→ℂ) (z:ℂ) :=
  ∀ᶠ u in 𝓝 z, HasDerivAt p (q u*ω u) u ∧ HasDerivAt q ((6*p u^2-c/2)*ω u) u

lemma order_zero {p:ℂ→ℂ} (_ha:AnalyticAt ℂ p z)
    (h:analyticOrderAt p z+1≤analyticOrderAt p z) : ∀ᶠ u in 𝓝 z,p u=0 := by
  apply analyticOrderAt_eq_top.mp
  cases he : analyticOrderAt p z with
  | top => rfl
  | coe n =>
    rw [he] at h
    norm_cast at h
    exact False.elim ((Nat.not_succ_le_self n) h)

theorem Flow.unique {c:ℂ} (h₁:Flow c p q ω z) (h₂:Flow c P Q ω z)
    (hp:AnalyticAt ℂ p z) (hq:AnalyticAt ℂ q z) (hP:AnalyticAt ℂ P z)
    (hQ:AnalyticAt ℂ Q z) (hω:AnalyticAt ℂ ω z) (hx:p z=P z) (hy:q z=Q z) :
    p =ᶠ[𝓝 z] P ∧ q =ᶠ[𝓝 z] Q := by
  have hu : AnalyticAt ℂ (ω*(q-Q)) z := hω.mul (hq.sub hQ)
  let U := (fun _ : ℂ => (6:ℂ))*(p+P)*ω
  have hv : AnalyticAt ℂ U z := (analyticAt_const.mul (hp.add hP)).mul hω
  have e₁ : analyticOrderAt (ω*(q-Q)) z+1=analyticOrderAt (p-P) z := by
    refine WP.ord_step (hp.sub hP) hu ?_ (sub_eq_zero.mpr hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h₁,mem_nhdsWithin_of_mem_nhds h₂] with u hu hv
    rw [show (ω*(q-Q)) u=q u*ω u-Q u*ω u by simp; ring]
    exact hu.1.sub hv.1
  have e₂ : analyticOrderAt (U*(p-P)) z+1=analyticOrderAt (q-Q) z := by
    refine WP.ord_step (hq.sub hQ) (hv.mul (hp.sub hP)) ?_ (sub_eq_zero.mpr hy)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h₁,mem_nhdsWithin_of_mem_nhds h₂] with u hu hv
    rw [show (U*(p-P)) u=(6*p u^2-c/2)*ω u-(6*P u^2-c/2)*ω u by simp [U]; ring]
    exact hu.2.sub hv.2
  rw [analyticOrderAt_mul hω (hq.sub hQ)] at e₁
  rw [analyticOrderAt_mul hv (hp.sub hP)] at e₂
  have e : analyticOrderAt (p-P) z+1≤analyticOrderAt (q-Q) z := by
    rw [←e₂]
    exact add_le_add le_add_self le_rfl
  have d : analyticOrderAt (q-Q) z+1≤analyticOrderAt (p-P) z := by
    rw [←e₁]
    exact add_le_add le_add_self le_rfl
  exact ⟨(order_zero (hp.sub hP) (e.trans (le_self_add.trans d))).mono fun _ h => sub_eq_zero.mp h,
    (order_zero (hq.sub hQ) (d.trans (le_self_add.trans e))).mono fun _ h => sub_eq_zero.mp h⟩

structure Absolute (a b:ℂ) (L:PeriodPair) : Prop where
  first : L.g₂=(4*a+1)^2/12-4*b
  second : L.g₃= -(4*a+1)^3/216+(4*a+1)*b/3

variable {L:PeriodPair}

lemma finite_chart {I:ℂ→T} (h:Chart I F z) (hz:I z 2≠0) :
    ∃ x y:ℂ→ℂ,Chart I (fun u => ![x u,y u,1]) z ∧
      AnalyticAt ℂ x z ∧ AnalyticAt ℂ y z := by
  have hn : F z 2≠0 := by
    obtain ⟨c,_,e⟩ := h.2.2.self_of_nhds
    exact right_ne_zero_of_mul (e 2 ▸ hz)
  let x := fun u => F u 0/F u 2
  let y := fun u => F u 1/F u 2
  have hx : AnalyticAt ℂ x z := (h.1 0).div (h.1 2) hn
  have hy : AnalyticAt ℂ y z := (h.1 1).div (h.1 2) hn
  refine ⟨x,y,⟨?_,fun h => one_ne_zero (α:=ℂ) (congrFun h 2),?_⟩,hx,hy⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact analyticAt_const
  filter_upwards [h.2.2,(h.1 2).continuousAt.eventually_ne hn] with u hu hh
  apply Same.trans hu
  refine ⟨F u 2,hh,fun i => ?_⟩
  fin_cases i <;> simp [x,y,mul_div_cancel₀ _ hh]

lemma forward {x y:ℂ} (h:Absolute a b L) (hc:Cubic a b ![x,y,1]) :
    (2*y+x)^2=4*(x+kappa a)^3-L.g₂*(x+kappa a)-L.g₃ := by
  rw [h.first,h.second]
  simp only [kappa]
  simp [Cubic] at hc
  linear_combination 4*hc

lemma through {x y:ℂ} (hc:y^2=4*x^3-L.g₂*x-L.g₃) :
    ∃u:ℂ,u∉L.lattice ∧ ℘[L] u=x ∧ ℘'[L] u=y := by
  obtain ⟨u,hu,hx⟩ := WP.all_values L x
  have he := L.derivWeierstrassP_sq u hu
  rw [hx,←hc] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨u,hu,hx,h⟩
  exact ⟨-u,by simpa using hu,by rw [L.weierstrassP_neg,hx],
    by rw [L.derivWeierstrassP_neg,h,neg_neg]⟩

theorem Rate.flow {x y:ℂ→ℂ} {r:ℂ} (h:Rate a b (fun u => ![x u,y u,1]) z r)
    (ha:Absolute a b L) (hx:AnalyticAt ℂ x z) (hy:AnalyticAt ℂ y z) :
    HasDerivAt (fun u => x u+kappa a) ((2*y z+x z)*r) z ∧
      HasDerivAt (fun u => 2*y u+x u) ((6*(x z+kappa a)^2-L.g₂/2)*r) z := by
  have h₀ : y z*deriv (fun _ : ℂ => (1:ℂ)) z-1*deriv y z =
      r*(y z*1-3*x z^2-2*a*x z*1-b*1^2) := congrFun h 0
  have h₁ : 1*deriv x z-x z*deriv (fun _ : ℂ => (1:ℂ)) z =
      r*(2*y z*1+x z*1) := congrFun h 1
  simp only [deriv_const,mul_zero,one_mul,mul_one,sub_zero,one_pow] at h₀ h₁
  have dx := hx.differentiableAt.hasDerivAt
  have dy := hy.differentiableAt.hasDerivAt
  constructor
  · exact (dx.add_const _).congr_deriv (by rw [h₁,mul_comm])
  apply ((dy.const_mul 2).add dx).congr_deriv
  rw [ha.first,kappa]
  linear_combination h₁-2*h₀

theorem recover_chart (h:Diagram a b N J) (hb:b≠0) (hn:(4*a+1)^2≠64*b) (ha:Absolute a b L)
    (hg:∀z:ℂ,0<z.im→HasDerivAt g (form a b J z) z) (hz:0<z.im)
    (ht:J (ofComplex z) 2≠0) :
    ∃c:ℂ, ∀ᶠ u in 𝓝 z,Same (J (ofComplex u)) (wp L a (g u+c)) := by
  let I := J ∘ ofComplex
  obtain ⟨F,hf⟩ := h.local_chart z hz
  obtain ⟨x,y,hx,hX,hY⟩ := finite_chart (I:=I) (F:=F) hf ht
  have hc : ∀t,Cubic a b (I t) := fun _ => h.curve _
  let W := form a b J
  let p := fun u => x u+kappa a
  let q := fun u => 2*y u+x u
  have hp : AnalyticAt ℂ p z := hX.add analyticAt_const
  have hq : AnalyticAt ℂ q z := (analyticAt_const.mul hY).add hX
  have h₁ : Flow L.g₂ p q W z := by
    filter_upwards [hx.eventually,hX.eventually_analyticAt,hY.eventually_analyticAt]
      with u hu hXu hYu
    have hh := hu.2.2.self_of_nhds.symm.cubic (hc _)
    exact (hu.rate (Eventually.of_forall hc) (smooth hb hn hh hu.2.1)).flow ha hXu hYu
  obtain ⟨w,hw,hp',hq'⟩ := through (forward ha (hx.2.2.self_of_nhds.symm.cubic (hc _)))
  let c := w-g z
  let t := fun u => g u+c
  have ht' : t z=w := by simp [t,c]
  have hw' : t z ∉L.lattice := ht'.symm ▸ hw
  have hT : AnalyticAt ℂ t z := (primitive_analytic hg hz).add analyticAt_const
  have hne : ∀ᶠ u in 𝓝 z,t u∉L.lattice :=
    hT.continuousAt.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hw')
  have h₂ : Flow L.g₂ (℘[L] ∘ t) (℘'[L] ∘ t) W z := by
    filter_upwards [hne,isOpen_upperHalfPlaneSet.mem_nhds hz] with u hu he
    have dh : HasDerivAt t (W u) u := (hg _ he).add_const _
    exact ⟨(WP.diff₁ L hu).comp u dh,(WP.diff₂ L hu).comp u dh⟩
  obtain ⟨hu,hv⟩ := h₁.unique h₂ hp hq ((L.analyticOnNhd_weierstrassP _ hw').comp hT)
    ((L.analyticOnNhd_derivWeierstrassP _ hw').comp hT) (h.form_analytic hb hn z hz)
    (by rw [Function.comp_apply,ht',hp']) (by rw [Function.comp_apply,ht',hq'])
  refine ⟨c,?_⟩
  filter_upwards [hx.2.2,hu,hv,hne] with u he hu hv hn
  change Same (I u) (wp L a (t u))
  rw [wp,ite_eq_right hn,←show p u=℘[L] (t u) from hu,←show q u=℘'[L] (t u) from hv]
  have hpq : pt a (p u) (q u)= ![x u,y u,1] := by
    funext i
    fin_cases i <;> simp [pt,p,q]
  rwa [hpq]

theorem recover (h:Diagram a b N J) (hb:b≠0) (hn:(4*a+1)^2≠64*b) (ha:Absolute a b L)
    (hg:∀z:ℂ,0<z.im→HasDerivAt g (form a b J z) z) :
    ∃c:ℂ, ∀u:ℍ,Same (J u) (wp L a (g u+c)) := by
  have hv (u:ℍ) : J u≠0 := by
    obtain ⟨F,_,hv,he⟩ := h.local_chart _ u.im_pos
    rw [←ofComplex_apply u]
    exact Same.left_ne he.self_of_nhds hv
  obtain ⟨z,hz⟩ : ∃z:ℍ,J z 2≠0 := by
    by_contra! h₀
    have hw (u:ℍ) : Same (J u) ![0,1,0] := by
      have hx : J u 0=0 := by
        have he := h.curve u
        unfold Cubic at he
        simpa [h₀] using he.symm
      have hy : J u 1≠0 := by
        intro hh
        apply hv u
        funext i
        fin_cases i <;> simp [hx,h₀,hh]
      refine ⟨_,hy,fun i => ?_⟩
      fin_cases i <;> simp [hx,h₀]
    obtain ⟨u,t,he⟩ := h.varies
    exact he ((hw u).trans (hw t).symm)
  obtain ⟨c,hc⟩ := recover_chart h hb hn ha hg z.im_pos (by rwa [ofComplex_apply])
  have H := spread (I:=J ∘ ofComplex) (K:=fun u => wp L a (g u+c))
    h.local_chart (fun u hu => wp_family L a ((primitive_analytic hg hu).add analyticAt_const))
    z.im_pos hc
  exact ⟨c,fun u => by simpa only [Function.comp_apply,ofComplex_apply] using H u u.im_pos⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
end

/-! No period-lattice assumption about the parametrization: it follows from
recovering the *given* point locus by the Weierstrass uniformization. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
open UpperHalfPlane Filter Function Matrix
open scoped Classical Topology MatrixGroups

variable {a b z:ℂ} {v w h:T} {F G:ℂ→T} {J:ℍ→T}

open PeriodPair WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic

variable {L:PeriodPair} {N:ℕ}

def baseCurve (a b:ℤ) : WeierstrassCurve ℤ := ⟨1,a,0,b,0⟩

theorem absolute_of_actual {a b:ℤ} (h:Actual (baseCurve a b) L) : Absolute (a:ℂ) (b:ℂ) L := by
  constructor
  · rw [h.1]
    simp only [c₄,b₂,b₄,baseCurve]
    push_cast
    ring
  · rw [h.2]
    simp only [c₆,b₂,b₄,b₆,baseCurve]
    push_cast
    ring

theorem of_diagram {a b:ℤ} (hb:(b:ℂ)≠0) (hn:(4*(a:ℂ)+1)^2≠64*b) (hN:1<N)
    (h:Diagram (a:ℂ) (b:ℂ) N J) (hP:Actual (baseCurve a b) L) : Weak (baseCurve a b) := by
  obtain ⟨g,f,hg,hf,ho,he⟩ := normalized h hb hn
  have hm := h.mild hb hn hg
  obtain ⟨c,hc⟩ := recover h hb hn (absolute_of_actual hP) hg
  obtain ⟨r,hr,hs⟩ := expand (fun _ hz => primitive_analytic hg hz) hf ho he hm
  refine ⟨L,hP,N,hN,(fun z:ℍ=>g z),r,hm,hr,hs,?_,?_⟩
  · intro γ hd z
    have hper := wp_kernel L ((hc _).symm.trans ((h.periodic γ hd z).trans (hc z)))
    change g (↑(γ • z)) - g z ∈ L.lattice
    simpa only [add_sub_add_right_eq_sub] using hper
  · obtain ⟨z,w,hw⟩ := h.varies
    refine ⟨z,w,fun e => hw ?_⟩
    change g z = g w at e
    exact (hc z).trans (by rw [e]; exact (hc w).symm)

theorem base_smooth {a b:ℤ} (hd:(baseCurve a b).Δ≠0) :
    (b:ℚ)≠0 ∧ (4*(a:ℚ)+1)^2≠64*b := by
  have hs : (baseCurve a b).Δ = b^2*((4*a+1)^2-64*b) := by
    simp only [Δ,b₂,b₄,b₆,b₈,baseCurve]
    ring
  rw [hs] at hd
  have h₁ := left_ne_zero_of_mul hd
  have h₂ := right_ne_zero_of_mul hd
  have hb : b≠0 := fun he => h₁ (by rw [he]; norm_num)
  exact ⟨by exact_mod_cast hb,by exact_mod_cast sub_ne_zero.mp h₂⟩

variable {m ε:ℚ} {d X Y T' U V K:ℕ}

theorem form_smooth (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T' U V m) :
    ((curve d X Y U V).a₄:ℚ)≠0 ∧ (4*((curve d X Y U V).a₂:ℚ)+1)^2≠64*(curve d X Y U V).a₄ := by
  apply base_smooth
  change (curve d X Y U V).Δ≠0
  exact fun e => at_two s (by rw [e];simp)

theorem from_diagram (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T' U V m)
    {α β:ℂ} (E:Mark L α β) (he:WP.lam L α β=(m:ℂ)) (hN:1<N)
    (h:Diagram ((curve d X Y U V).a₂:ℂ) ((curve d X Y U V).a₄:ℂ) N J) :
    ∃ M:ℕ,1<M ∧ Arrives E M := by
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (B U V:ℂ) (show 0<2 by decide)
  have hn : g≠0 := fun h₀ => nonzero s (by rw [←hg,h₀,zero_pow (by decide : 2≠0)])
  obtain ⟨P,hP,-⟩ := for_target s E he hg hn
  obtain ⟨hb,heq⟩ := form_smooth s
  apply obtain_target s E he
  exact of_diagram (L:=P) (a:=(curve d X Y U V).a₂) (b:=(curve d X Y U V).a₄) (by exact_mod_cast hb) (by exact_mod_cast heq) hN h hP

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Atlas
end
