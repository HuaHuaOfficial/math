import ReciprocalSums.ModularProjectors.GoodOuter

/-! The marked cusp equations for an arbitrary normalized analytic
disk. We adapt the local formulas; no Euler recurrence or Hecke input. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace ReciprocalSums.ModularForms.Projector.Core
open Filter Topology PeriodPair ReciprocalSums.EllipticCurves.Center.Receiver
open scoped Classical

theorem off (L : PeriodPair) {c : ℂ} {f : ℂ → ℂ} (hf : Normal f) (hc : c≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), c*f t ∉ L.lattice := by
  have hd : HasDerivAt f 1 0 := by
    simpa only [hf.lead] using hf.holo.differentiableAt.hasDerivAt
  have h := hd.const_mul c
  have he := (analyticAt_const (v:=c)).mul hf.holo
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), c*f t ≠0 := by
    refine he.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hh
    have hz := h.congr_of_eventuallyEq
      (show (fun _ : ℂ => (0:ℂ)) =ᶠ[𝓝 (0:ℂ)] _ from Filter.EventuallyEq.symm hh)
    exact hc (by simpa using hz.unique (hasDerivAt_const _ _))
  have hv := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have ht := h.continuousAt
  change Tendsto _ _ (𝓝 (c*f 0)) at ht
  rw [hf.zero,mul_zero] at ht
  filter_upwards [hn, (ht.mono_left nhdsWithin_le_nhds).eventually (eventually_mem_set.mpr hv)]
    with t hne hmem
  exact fun hm => hmem ⟨hm,hne⟩

variable {L : PeriodPair} {a d : ℂ} (D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d)
    {m δ : ℚ} {f : ℂ → ℂ} {t : ℂ}

def variableAt (f : ℂ → ℂ) (δ : ℚ) (t : ℂ) :=
  ((δ:ℂ)/D.r)*f t

def hub (f : ℂ → ℂ) (δ : ℚ) (t : ℂ) :=
  (δ:ℂ) * dslope f 0 t

def Xreg (f : ℂ → ℂ) (δ : ℚ) (t : ℂ) :=
  let u := variableAt D f δ t
  (1 + u^2 * (L.weierstrassPExcept 0 u-℘[L] a))/(hub f δ t)^2

def Yreg (f : ℂ → ℂ) (δ : ℚ) (t : ℂ) :=
  let u := variableAt D f δ t
  (-1 + u^3 * L.derivWeierstrassPExcept 0 u / 2)/(hub f δ t)^3

theorem variable_zero (hf : Normal f) (δ : ℚ) :
    variableAt D f δ 0=0 := by rw [variableAt,hf.zero,mul_zero]

theorem hub_zero (hf : Normal f) (δ : ℚ) :
    hub f δ 0=(δ:ℂ) := by rw [hub,dslope_same,hf.lead,mul_one]

theorem hub_id (hf : Normal f) (δ : ℚ) (t : ℂ) :
    variableAt D f δ t * D.r = t * hub f δ t := by
  have ht : t*dslope f 0 t=f t := by
    simpa only [sub_zero,hf.zero,smul_eq_mul] using sub_smul_dslope f 0 t
  rw [variableAt,hub,←ht]
  have hd := D.rne
  field_simp

theorem X_zero (hf : Normal f) (δ : ℚ) :
    Xreg D f δ 0 = 1/(δ:ℂ)^2 := by
  simp [Xreg,variable_zero D hf,hub_zero hf]

theorem Y_zero (hf : Normal f) (δ : ℚ) :
    Yreg D f δ 0 = -1/(δ:ℂ)^3 := by
  simp [Yreg,variable_zero D hf,hub_zero hf]

theorem X_analytic (hf : Normal f) (hd : δ≠0) :
    AnalyticAt ℂ (Xreg D f δ) 0 := by
  have h := hf.holo
  have hU : AnalyticAt ℂ (variableAt D f δ) 0 := analyticAt_const.mul h
  have hV : AnalyticAt ℂ (hub f δ) 0 := analyticAt_const.mul (h.dslope 0)
  have hP : AnalyticAt ℂ (L.weierstrassPExcept 0) (variableAt D f δ 0) :=
    by rw [variable_zero D hf];exact L.analyticAt_weierstrassPExcept 0
  exact (analyticAt_const.add ((hU.pow 2).mul ((hP.comp hU).sub analyticAt_const))).div
    (hV.pow 2) (pow_ne_zero 2 (by rw [hub_zero hf];exact_mod_cast hd))

theorem Y_analytic (hf : Normal f) (hd : δ≠0) :
    AnalyticAt ℂ (Yreg D f δ) 0 := by
  have h := hf.holo
  have hU : AnalyticAt ℂ (variableAt D f δ) 0 := analyticAt_const.mul h
  have hV : AnalyticAt ℂ (hub f δ) 0 := analyticAt_const.mul (h.dslope 0)
  have hP : AnalyticAt ℂ (L.derivWeierstrassPExcept 0) (variableAt D f δ 0) :=
    by rw [variable_zero D hf];exact L.analyticAt_derivWeierstrassPExcept 0
  exact (analyticAt_const.add (((hU.pow 3).mul (hP.comp hU)).div
    (analyticAt_const (v:=(2:ℂ))) (by norm_num))).div
    (hV.pow 3) (pow_ne_zero 3 (by rw [hub_zero hf];exact_mod_cast hd))

theorem lens_x (hf : Normal f) (hu : variableAt D f δ t∉L.lattice) :
    Xreg D f δ t=t^2*WP.x L a d (variableAt D f δ t) := by
  set u := variableAt D f δ t
  have hu0 : u≠0 := fun he => hu (by rw [he]; exact zero_mem _)
  have hr := D.rne
  have h := hub_id D hf δ t
  change u * D.r = t * hub f δ t at h
  have hh := mul_ne_zero hu0 hr
  rw [h] at hh
  have hv := right_ne_zero_of_mul hh
  have hp : ℘[L] u=L.weierstrassPExcept 0 u + 1/u^2 := by
    simpa using (L.weierstrassPExcept_add 0 u).symm
  change (1+u^2*(L.weierstrassPExcept 0 u-℘[L] a))/(hub f δ t)^2=_
  generalize hub f δ t = v at h hv ⊢
  rw [WP.x,hp,←D.sq,show t=u*D.r/v from (eq_div_iff hv).mpr h.symm]
  field_simp
  ring

theorem lens_y (hf : Normal f) (hu : variableAt D f δ t∉L.lattice) :
    Yreg D f δ t=t^3*D.y (variableAt D f δ t) := by
  set u := variableAt D f δ t
  have hu0 : u≠0 := fun he => hu (by rw [he]; exact zero_mem _)
  have hr := D.rne
  have h := hub_id D hf δ t
  change u * D.r = t * hub f δ t at h
  have hh := mul_ne_zero hu0 hr
  rw [h] at hh
  have hv := right_ne_zero_of_mul hh
  have hp : ℘'[L] u=L.derivWeierstrassPExcept 0 u-2/u^3 := by
    simpa using (L.derivWeierstrassPExcept_sub 0 u).symm
  change (-1+u^3*L.derivWeierstrassPExcept 0 u/2)/(hub f δ t)^3=_
  generalize hub f δ t = v at h hv ⊢
  rw [ReciprocalSums.ComplexMultiplication.Analytic.Mark.y,hp,←D.sq,show t=u*D.r/v from
    (eq_div_iff hv).mpr h.symm]
  field_simp
  ring

theorem lens_diff (hf : Normal f) (ht : AnalyticAt ℂ f t)
    (hu : variableAt D f δ t∉L.lattice) :
    t * deriv (Xreg D f δ) t - 2 * Xreg D f δ t =
      2*(δ:ℂ) * deriv f t * Yreg D f δ t := by
  have hF := ht.differentiableAt.hasDerivAt
  have hU : HasDerivAt (variableAt D f δ)
      ((δ:ℂ)/D.r * deriv f t) t := hF.const_mul _
  have hx := ((WP.diff₁ L hu).comp t hU).sub_const (℘[L] a)
  have hg := ((hasDerivAt_id' t).fun_pow 2).mul (hx.div_const (℘[L] d-℘[L] a))
  have hEq : Xreg D f δ =ᶠ[𝓝 t] (fun s : ℂ =>
      s^2*WP.x L a d (variableAt D f δ s)) := by
    filter_upwards [hU.continuousAt.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with s hs
    exact lens_x D hf hs
  rw [(hg.congr_of_eventuallyEq hEq).deriv,lens_x D hf hu,lens_y D hf hu]
  dsimp only [WP.x,ReciprocalSums.ComplexMultiplication.Analytic.Mark.y,Function.comp_apply,id_eq]
  have hr := D.rne
  have hn := sub_ne_zero.mpr D.hd
  norm_num
  field_simp
  ring

theorem lens_cubic (hf : Normal f) (hm : WP.lam L a d=(m:ℂ))
    (hu : variableAt D f δ t∉L.lattice) :
    (Yreg D f δ t)^2 = Xreg D f δ t *
      (Xreg D f δ t - t^2) * (Xreg D f δ t - (m:ℂ)*t^2) := by
  have h := ReciprocalSums.EllipticCurves.equation.mp (D.regular hu).1
  rw [hm] at h
  rw [lens_x D hf hu,lens_y D hf hu,mul_pow,h]
  ring

theorem punctured (hf : Normal f) (hd : δ≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), variableAt D f δ t∉L.lattice :=
  off L hf (div_ne_zero (by exact_mod_cast hd) D.rne)

theorem cusp_system (hm : WP.lam L a d=(m:ℂ)) (hf : Normal f) (hd : δ≠0) :
    ∀ᶠ t in 𝓝 (0:ℂ),
      (Yreg D f δ t)^2 = Xreg D f δ t *
        (Xreg D f δ t - t^2) * (Xreg D f δ t - (m:ℂ)*t^2) ∧
      t * deriv (Xreg D f δ) t - 2 * Xreg D f δ t =
        2*(δ:ℂ) * deriv f t * Yreg D f δ t := by
  have hp := punctured D hf hd
  rw [eventually_nhdsWithin_iff] at hp
  filter_upwards [hp,hf.holo.eventually_analyticAt] with t h ht
  by_cases hn : t=0
  · subst t
    have hu : (δ:ℂ)≠0 := by exact_mod_cast hd
    rw [Y_zero D hf,X_zero D hf,hf.lead]
    constructor <;> field_simp <;> ring
  · exact ⟨lens_cubic D hf hm (h hn),lens_diff D hf ht (h hn)⟩

end ReciprocalSums.ModularForms.Projector.Core
end

/-! Extension of the two-coordinate determinant to
any Normal germ. Only its independent rational Taylor coefficients
are used; the recursion still divides by n+1, never by a Hecke trace. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.ModularForms.Projector.Core
open Filter Topology Finset ReciprocalSums.EllipticCurves.Center.Receiver
open scoped Classical

private def RatJet (z : ℂ) := ∃ r : ℚ, z = (r:ℂ)

private theorem RatJet.zero : RatJet 0 := ⟨0, by simp⟩
private theorem RatJet.nat (n : ℕ) : RatJet n := ⟨n, by simp⟩
private theorem RatJet.sub {z w : ℂ} (hz : RatJet z) (hw : RatJet w) : RatJet (z-w) := by
  obtain ⟨p,rfl⟩ := hz;obtain ⟨q,rfl⟩ := hw
  exact ⟨p-q,by simp⟩
private theorem RatJet.mul {z w : ℂ} (hz : RatJet z) (hw : RatJet w) : RatJet (z*w) := by
  obtain ⟨p,rfl⟩ := hz;obtain ⟨q,rfl⟩ := hw
  exact ⟨p*q,by simp⟩
private theorem RatJet.add {z w : ℂ} (hz : RatJet z) (hw : RatJet w) : RatJet (z+w) := by
  obtain ⟨p,rfl⟩ := hz;obtain ⟨q,rfl⟩ := hw
  exact ⟨p+q,by simp⟩
private theorem RatJet.sum {s : Finset ℕ} {f : ℕ → ℂ} (h : ∀ i ∈ s, RatJet (f i)) :
    RatJet (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact RatJet.zero
  | @insert k s hn ih =>
    rw [sum_insert hn]
    exact (h k (mem_insert_self k s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private structure Jet (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : Prop where
  ana : AnalyticAt ℂ f 0
  prev : ∀ i : ℕ, i<n → RatJet (iteratedDeriv i f 0)
  top : RatJet (iteratedDeriv n f 0-z)

private theorem Jet.sub {n : ℕ} {f g : ℂ → ℂ} {x y : ℂ}
    (hf : Jet n f x) (hg : Jet n g y) : Jet n (fun z => f z-g z) (x-y) := by
  refine ⟨hf.ana.sub hg.ana,?_,?_⟩
  · intro i hi
    rw [iteratedDeriv_fun_sub hf.ana.contDiffAt hg.ana.contDiffAt]
    exact (hf.prev i hi).sub (hg.prev i hi)
  rw [iteratedDeriv_fun_sub hf.ana.contDiffAt hg.ana.contDiffAt,
    sub_sub_sub_comm]
  exact hf.top.sub hg.top

private theorem Jet.scale {n : ℕ} {f : ℂ → ℂ} {x c : ℂ}
    (hf : Jet n f x) (hc : RatJet c) : Jet n (fun z => c*f z) (c*x) := by
  refine ⟨analyticAt_const.mul hf.ana,?_,?_⟩
  · intro i hi
    rw [iteratedDeriv_const_mul_field]
    exact hc.mul (hf.prev i hi)
  rw [iteratedDeriv_const_mul_field,←mul_sub]
  exact hc.mul hf.top

private theorem Jet.mul {n : ℕ} {f g : ℂ → ℂ} {x y : ℂ}
    (hf : Jet n f x) (hg : Jet n g y) (hn : 0<n) :
    Jet n (fun z => f z*g z) (x*g 0+f 0*y) := by
  refine ⟨hf.ana.mul hg.ana,?_,?_⟩
  · intro k hk
    rw [iteratedDeriv_fun_mul hf.ana.contDiffAt hg.ana.contDiffAt]
    exact RatJet.sum fun i hi => ((RatJet.nat _).mul
      (hf.prev i (by have := mem_range.mp hi;omega))).mul
        (hg.prev (k-i) (by omega))
  rw [iteratedDeriv_fun_mul hf.ana.contDiffAt hg.ana.contDiffAt,sum_range_succ]
  let r := fun i : ℕ =>
    n.choose i * iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0
  have h0 : 0∈range n := mem_range.mpr hn
  have hu : RatJet (∑ i ∈ (range n).erase 0, r i) := by
    refine RatJet.sum (fun i hi => ?_)
    obtain ⟨hx,hy⟩ := mem_erase.mp hi
    exact ((RatJet.nat _).mul
      (hf.prev i (mem_range.mp hy))).mul (hg.prev (n-i) (by omega))
  change RatJet ((∑ i∈range n, r i)+r n - _)
  rw [←sum_erase_add _ r h0]
  have hft : RatJet (f 0) := by simpa using hf.prev 0 hn
  have hgt : RatJet (g 0) := by simpa using hg.prev 0 hn
  rw [show r n=iteratedDeriv n f 0*g 0 by simp [r],
    show r 0=f 0*iteratedDeriv n g 0 by simp [r]]
  convert hu.add ((hf.top.mul hgt).add (hft.mul hg.top)) using 1
  ring

private theorem euler_jet_id {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (fun t => t*deriv f t) 0 = (n:ℂ)*iteratedDeriv n f 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [iteratedDeriv_fun_mul
      (f:=fun t : ℂ => t) contDiffAt_id hf.deriv.contDiffAt,sum_eq_single 1]
    · rw [iteratedDeriv_fun_id_zero,Nat.succ_sub_one, Nat.choose_one_right,
        iteratedDeriv_succ' (n:=n)]
      simp
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero,hi]
    · exact fun h => (h (by simp)).elim

private theorem Jet.euler {n : ℕ} {f : ℂ → ℂ} {x : ℂ}
    (hf : Jet n f x) :
    Jet n (fun t => t * deriv f t) ((n:ℂ)*x) := by
  refine ⟨analyticAt_id.mul hf.ana.deriv,?_,?_⟩
  · intro i hi
    rw [euler_jet_id hf.ana]
    exact (RatJet.nat i).mul (hf.prev i hi)
  rw [euler_jet_id hf.ana,←mul_sub]
  exact (RatJet.nat n).mul hf.top

private theorem Jet.same {n : ℕ} {f g : ℂ → ℂ} {x y : ℂ}
    (hf : Jet n f x) (hg : Jet n g y) (he : f =ᶠ[𝓝 (0:ℂ)] g) :
    RatJet (x-y) := by
  have eh := he.iteratedDeriv_eq n
  have h := hg.top.sub hf.top
  rw [eh] at h
  convert h using 1
  ring

private theorem Jet.nil {n : ℕ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ i : ℕ, RatJet (iteratedDeriv i f 0)) : Jet n f 0 :=
  ⟨hf,fun i _ => h i,by rw [sub_zero];exact h n⟩

private theorem Jet.square (n : ℕ) : Jet n (fun t : ℂ => t^2) 0 := by
  refine Jet.nil (analyticAt_id.pow 2) ?_
  intro i
  rw [iteratedDeriv_fun_pow_zero]
  split
  · exact RatJet.nat _
  · exact RatJet.zero

variable {L : PeriodPair} {a d : ℂ} (D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d)
    {m δ : ℚ} {f : ℂ → ℂ}

private theorem Jet.euler_deriv (hf : Normal f) (n : ℕ) :
    Jet n (deriv f) 0 := by
  refine Jet.nil hf.holo.deriv ?_
  intro i
  rw [←iteratedDeriv_succ']
  exact hf.expansion (i+1)

private theorem solve_linear {n : ℕ} {δ : ℚ} (hd : δ≠0) {x y : ℂ}
    (h₁ : RatJet (y*(-1/(δ:ℂ)^3) + (-1/(δ:ℂ)^3)*y -
      ((x*(1/(δ:ℂ)^2)+(1/(δ:ℂ)^2)*x)*(1/(δ:ℂ)^2) +
       1/(δ:ℂ)^2*(1/(δ:ℂ)^2)*x)))
    (h₂ : RatJet ((n:ℂ)*x - 2*x - 2*(δ:ℂ)*y)) :
    RatJet x ∧ RatJet y := by
  obtain ⟨r,hr⟩ := h₁
  obtain ⟨s,hs⟩ := h₂
  have hδ : (δ:ℂ)≠0 := by exact_mod_cast hd
  have hn : (n:ℂ)+1≠0 := by exact_mod_cast (by omega : n+1≠0)
  have h₃ : -2*δ*y - 3*x=(δ:ℂ)^4*r := by
    rw [←hr]
    field_simp
    ring
  let t := (s - δ^4*r) / ((n:ℚ)+1)
  have ht : x=(t:ℂ) := by
    unfold t
    push_cast
    rw [eq_div_iff hn]
    linear_combination hs - h₃
  refine ⟨⟨t, ht⟩,⟨(((n:ℚ)-2)*t - s)/(2*δ),?_⟩⟩
  push_cast
  rw [eq_div_iff (mul_ne_zero (by norm_num) hδ),←ht]
  linear_combination -hs

theorem cusp_jets (hm : WP.lam L a d=(m:ℂ)) (hf : Normal f) (hd : δ≠0)
    (n : ℕ) :
    (∃ r : ℚ, iteratedDeriv n (Xreg D f δ) 0 = (r:ℂ)) ∧
    (∃ s : ℚ, iteratedDeriv n (Yreg D f δ) 0 = (s:ℂ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · exact ⟨⟨1/δ^2,by simp [X_zero D hf]⟩,⟨-1/δ^3,by simp [Y_zero D hf]⟩⟩
    let X := Xreg D f δ
    let Y := Yreg D f δ
    let x := iteratedDeriv n X 0
    let y := iteratedDeriv n Y 0
    have hn' := Nat.pos_of_ne_zero hn
    have hx : Jet n X x :=
      ⟨X_analytic D hf hd,fun i hi => (ih i hi).1,by change RatJet (x-x);rw [sub_self];exact RatJet.zero⟩
    have hy : Jet n Y y :=
      ⟨Y_analytic D hf hd,fun i hi => (ih i hi).2,by change RatJet (y-y);rw [sub_self];exact RatJet.zero⟩
    have hx0 : X 0=1/(δ:ℂ)^2 := X_zero D hf δ
    have hy0 : Y 0= -1/(δ:ℂ)^3 := Y_zero D hf δ
    have hsys := cusp_system D hm hf hd
    have ht := Jet.square n
    have hmu : RatJet (m:ℂ) := ⟨m,rfl⟩
    have h₂ : RatJet (2:ℂ) := ⟨2,by simp⟩
    have hδ : RatJet (δ:ℂ) := ⟨δ,rfl⟩
    have hq := (hy.mul hy hn').same
      ((hx.mul (hx.sub ht) hn').mul (hx.sub (ht.scale hmu)) hn')
      (hsys.mono (fun _ h => (pow_two _).symm.trans h.1))
    have hh := (hx.euler.sub (hx.scale h₂)).same
      (((Jet.euler_deriv hf n).scale (h₂.mul hδ)).mul hy hn') (hsys.mono fun _ h => h.2)
    simp only [hx0,hy0,zero_pow two_ne_zero,sub_zero,mul_zero] at hq
    simp only [mul_zero,zero_mul,zero_add,hf.lead,mul_one] at hh
    exact solve_linear hd hq hh


end ReciprocalSums.ModularForms.Projector.Core
end
