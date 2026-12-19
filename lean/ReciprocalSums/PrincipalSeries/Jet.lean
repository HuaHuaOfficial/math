import ReciprocalSums.PrincipalSeries.Cone
import ReciprocalSums.CMForms.CMJets

/-!
# Genuine integrality of the regularized Weierstrass coordinate

The analytic germ here is the original QSeries.Xreg on the marked
lattice. Its equations come from QSeries.cusp_system, not from a
formal model externally identified with an analytic function.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens
open PowerSeries ReciprocalSums.EllipticCurves.Loom.Jacobi.Germ Filter Topology
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open scoped Classical

def taylor (f:ℂ→ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n=>(n.factorial:ℂ)⁻¹*iteratedDeriv n f 0

lemma taylor_zero (f:ℂ→ℂ) : constantCoeff (taylor f)=f 0:=by
  rw [←coeff_zero_eq_constantCoeff_apply,taylor,coeff_mk]
  simp

structure Jet (f:ℂ→ℂ) (x:ℂ⟦X⟧) : Prop where
  ana : AnalyticAt ℂ f 0
  eq : taylor f=x

namespace Jet
variable {f g:ℂ→ℂ} {x y:ℂ⟦X⟧}

theorem sub (hf:Jet f x) (hg:Jet g y) : Jet (fun z=>f z-g z) (x-y) :=by
  refine ⟨hf.ana.sub hg.ana,?_⟩
  rw [←hf.eq,←hg.eq]
  ext n
  simp only [map_sub,taylor,coeff_mk,
    iteratedDeriv_fun_sub hf.ana.contDiffAt hg.ana.contDiffAt,mul_sub]

theorem mul (hf:Jet f x) (hg:Jet g y) : Jet (fun z=>f z*g z) (x*y):=by
  refine ⟨hf.ana.mul hg.ana,?_⟩
  rw [←hf.eq,←hg.eq]
  ext n
  simp only [taylor,coeff_mk,iteratedDeriv_fun_mul hf.ana.contDiffAt hg.ana.contDiffAt,
    Finset.mul_sum,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw [Nat.cast_choose _ (by have := Finset.mem_range.mp hi;omega)]
  field_simp [Nat.factorial_ne_zero]

theorem sq (hf:Jet f x) : Jet (fun z=>f z^2) (x^2):=by
  simpa only [pow_two] using hf.mul hf

theorem scale (hf:Jet f x) (c:ℂ) : Jet (fun z=>c*f z) (C c*x) :=by
  refine ⟨analyticAt_const.mul hf.ana,?_⟩
  rw [←hf.eq]
  ext n
  simp only [taylor,coeff_mk,coeff_C_mul,iteratedDeriv_const_mul_field]
  ring

lemma parameter : Jet (fun z=>z) X:=by
  refine ⟨analyticAt_id,?_⟩
  ext n
  rw [taylor,coeff_mk,coeff_X,iteratedDeriv_fun_id_zero]
  by_cases hn:n=1
  · subst n;simp
  simp [hn]

lemma derived (hf:Jet f x) : Jet (deriv f) (d⁄dX x):=by
  refine ⟨hf.ana.deriv,?_⟩
  rw [←hf.eq]
  ext n
  simp only [taylor,coeff_mk,coeff_derivative,←iteratedDeriv_succ',Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
  field_simp [Nat.factorial_ne_zero]

theorem euler (hf:Jet f x) : Jet (fun z=>z*deriv f z) (D x):=parameter.mul hf.derived

theorem same (hf:Jet f x) (hg:Jet g y) (he:f=ᶠ[𝓝 (0:ℂ)]g) : x=y:=by
  rw [←hf.eq,←hg.eq]
  ext n
  simp only [taylor,coeff_mk,he.iteratedDeriv_eq n]
end Jet

variable {L:PeriodPair} {α β:ℂ} (P:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)
    {m δ:ℚ} {N:ℕ}

lemma allowed (N:ℕ) : QSeries.Allow N 0:=by
  intro p _ _
  simpa only [Pi.zero_apply,abs_zero] using sq_nonneg (p:ℤ)

lemma actual_derivative (m:ℚ) (N:ℕ) :
    Jet (deriv (QSeries.eichlerDisk m N 0)) (embed ℂ (tail (stream m N))) :=by
  refine ⟨(QSeries.disk_analytic m (allowed N) (t:=0) (by simp)).deriv,?_⟩
  ext n
  rw [taylor,coeff_mk,←iteratedDeriv_succ',QSeries.eichler_taylor m (allowed N),QSeries.coeff,
    embed,coeff_map,tail,coeff_mk,stream,coeff_mk,Int.coe_castRingHom]
  have hn:((n+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp [Nat.factorial_ne_zero]

theorem cone_realized (hm:WP.lam L α β=(m:ℂ)) (N:ℕ) (hd:δ≠0) :
    Cone ((C (δ:ℂ))^2) (C (m:ℂ)*(C (δ:ℂ))^2) (embed ℂ (tail (stream m N)))
      (taylor fun z=>(δ:ℂ)^2*QSeries.Xreg P m N 0 δ z) :=by
  let x:=taylor (QSeries.Xreg P m N 0 δ)
  let y:=taylor (QSeries.Yreg P m N 0 δ)
  let H:=embed ℂ (tail (stream m N))
  have hx:Jet (QSeries.Xreg P m N 0 δ) x:=⟨QSeries.X_analytic P m (allowed N) hd,rfl⟩
  have hy:Jet (QSeries.Yreg P m N 0 δ) y:=⟨QSeries.Y_analytic P m (allowed N) hd,rfl⟩
  have hf:Jet (deriv (QSeries.eichlerDisk m N 0)) H:=actual_derivative m N
  have hs:=QSeries.cusp_system P hm (allowed N) hd
  have hq:=hy.sq.same ((hx.mul (hx.sub Jet.parameter.sq)).mul
      (hx.sub (Jet.parameter.sq.scale (m:ℂ)))) (hs.mono fun _ e=>e.1)
  have ht:=(hx.euler.sub (hx.scale 2)).same ((hf.scale (2*(δ:ℂ))).mul hy)
      (hs.mono fun _ e=>e.2)
  rw [map_ofNat,map_mul,map_ofNat] at ht
  have hD:D ((C (δ:ℂ))^2*x)-2*((C (δ:ℂ))^2*x)=2*(C (δ:ℂ))^3*H*y:=by
    rw [D_mul,D_sq,D_C]
    linear_combination (C (δ:ℂ))^2*ht
  unfold Cone
  rw [(hx.scale ((δ:ℂ)^2)).eq,map_pow,hD]
  linear_combination 4*(C (δ:ℂ))^6*H^2*hq

def amp (m:ℚ) (N:ℕ) : ℚ :=2*N*m.den
theorem amp_ne (m:ℚ) (hN:0<N) : amp m N≠0:=by
  have hd:=m.den_pos
  unfold amp
  positivity

lemma left_relation (m:ℚ) (N:ℕ) :
    embed ℂ (4*C (leftScale m N))=(C (amp m N:ℂ))^2:=by
  rw [embed,map_mul,map_ofNat,map_C,Int.coe_castRingHom,←map_pow]
  unfold leftScale amp
  push_cast
  simp only [map_mul,map_ofNat,map_pow]
  ring

lemma right_relation (m:ℚ) (N:ℕ) :
    embed ℂ (4*C (rightScale m N))=C (m:ℂ)*(C (amp m N:ℂ))^2:=by
  rw [embed,map_mul,map_ofNat,map_C,Int.coe_castRingHom,←map_pow,←map_mul]
  have he:((4:ℂ)*((rightScale m N:ℤ):ℂ))=(m:ℂ)*(amp m N:ℂ)^2:=by
    unfold rightScale amp
    push_cast
    rw [Rat.cast_def]
    have hd:(m.den:ℂ)≠0:=Nat.cast_ne_zero.mpr m.den_ne_zero
    field_simp
    ring
  rw [←he,map_mul,map_ofNat]

def regularX (P:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (m:ℚ) (N:ℕ) (z:ℂ) :=
  (amp m N:ℂ)^2*QSeries.Xreg P m N 0 (amp m N) z

theorem actual_integral (hm:WP.lam L α β=(m:ℂ)) (hN:0<N) (hs:QSeries.supports m N) :
    AnalyticAt ℂ (regularX P m N) 0 ∧
    ∃u:ℤ⟦X⟧,∀n:ℕ,iteratedDeriv n (regularX P m N) 0=
      ((coeff n u:ℤ):ℂ)*(n.factorial:ℂ):=by
  have hd:=amp_ne m hN
  have hδ:(amp m N:ℂ)≠0:=by exact_mod_cast hd
  have ht:constantCoeff (taylor (regularX P m N))=1:=by
    rw [taylor_zero,regularX,QSeries.X_zero P m (allowed N)]
    field_simp
  have hc:=cone_realized P hm N hd
  rw [←right_relation,←left_relation] at hc
  obtain ⟨u,hu⟩:=integral_of_cone hs ht hc
  refine ⟨analyticAt_const.mul (QSeries.X_analytic P m (allowed N) hd),u,?_⟩
  intro n
  have he:=congrArg (coeff n) hu
  rw [taylor,coeff_mk,embed,coeff_map,Int.coe_castRingHom] at he
  have hnf:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr n.factorial_ne_zero
  dsimp only at he
  rw [←he]
  field_simp

end ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens
end


/-!
# The meromorphic disc of the same Legendre coordinate

No choice at a nonzero lattice argument is used for the Taylor series.
The value at q=0 is supplied by the analytic cusp formula.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens
open PowerSeries PeriodPair Filter Topology Metric
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open scoped Classical

variable {L:PeriodPair} {α β:ℂ} (P:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)
    {m:ℚ} {N:ℕ} {q:ℂ}

def uAt (m:ℚ) (N:ℕ) := QSeries.variableAt P m N 0 (amp m N)

def scaled (m:ℚ) (N:ℕ) (z:ℂ) := (amp m N:ℂ)^2*WP.x L α β z
def V (m:ℚ) (N:ℕ) (q:ℂ) :=
  if q=0 then regularX P m N q else q^2*scaled (α:=α) (β:=β) (L:=L) m N (uAt P m N q)

lemma V_eval (m:ℚ) (N:ℕ) (hq:q≠0) :
    V P m N q/q^2=scaled (α:=α) (β:=β) (L:=L) m N (uAt P m N q) :=by
  rw [V,ite_eq_right hq,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]

lemma V_germ (m:ℚ) (hN:0<N) :
    regularX P m N=ᶠ[𝓝 (0:ℂ)]V P m N :=by
  have hu:=QSeries.punctured P m (allowed N) (amp_ne m hN)
  rw [eventually_nhdsWithin_iff] at hu
  filter_upwards [hu] with q h
  by_cases hq:q=0
  · rw [V,ite_eq_left hq]
  rw [V,ite_eq_right hq,regularX,QSeries.lens_x P (h hq),scaled,uAt]
  ring

theorem V_integral (hm:WP.lam L α β=(m:ℂ)) (hN:0<N) (hs:QSeries.supports m N) :
    AnalyticAt ℂ (V P m N) 0 ∧
    ∃u:ℤ⟦X⟧,∀n:ℕ,iteratedDeriv n (V P m N) 0=((coeff n u:ℤ):ℂ)*(n.factorial:ℂ):=by
  obtain ⟨ha,u,hu⟩:=actual_integral P hm hN hs
  have he:=V_germ P m hN
  exact ⟨ha.congr he,u,fun n=>(he.iteratedDeriv_eq n).symm.trans (hu n)⟩

lemma uAt_analytic (m:ℚ) (N:ℕ) (h:‖q‖<1) : AnalyticAt ℂ (uAt P m N) q :=
  analyticAt_const.mul (QSeries.disk_analytic m (allowed N) h)

lemma scaled_meromorphic (m:ℚ) (N:ℕ) :
    Meromorphic (scaled (α:=α) (β:=β) (L:=L) m N) :=by
  exact (Meromorphic.const ((amp m N:ℂ)^2)).mul
    ((L.meromorphic_weierstrassP.sub (Meromorphic.const (℘[L] α))).div
       (Meromorphic.const (℘[L] β - ℘[L] α)))

theorem V_meromorphic (m:ℚ) (N:ℕ) : MeromorphicOn (V P m N) (ball 0 1) :=by
  intro q hq
  rw [mem_ball,dist_zero_right] at hq
  have hs:MeromorphicAt (fun z=>scaled (α:=α) (β:=β) (L:=L) m N (uAt P m N z)) q:=
    (scaled_meromorphic m N _).comp_analyticAt (uAt_analytic P m N hq)
  have hx:MeromorphicAt (fun z:ℂ=>z^2) q:=(analyticAt_id.pow 2).meromorphicAt
  apply (hx.mul hs).congr
  by_cases h:q=0
  · subst q
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right (show t≠0 from ht)).symm
  filter_upwards [(eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds] with t ht
  exact (ite_eq_right ht).symm

theorem V_analytic_at (h:‖q‖<1) (hq:q≠0) (hu:uAt P m N q∉L.lattice) :
    AnalyticAt ℂ (V P m N) q :=by
  have hs:AnalyticAt ℂ (fun z=>scaled (α:=α) (β:=β) (L:=L) m N (uAt P m N z)) q:=by
    have hwp:AnalyticAt ℂ (fun z=>℘[L] (uAt P m N z)) q:=
      (L.analyticOnNhd_weierstrassP _ hu).comp (uAt_analytic P m N h)
    exact analyticAt_const.mul
      ((hwp.sub analyticAt_const).div analyticAt_const (sub_ne_zero.mpr P.hd))
  apply ((analyticAt_id.pow 2).mul hs).congr
  filter_upwards [eventually_ne_nhds hq] with t ht
  exact (ite_eq_right ht).symm

theorem safe (m:ℚ) (hN:0<N) :
    ∃r:ℝ,0<r ∧ ∀t:ℂ, ‖t‖<r → t≠0 → uAt P m N t∉L.lattice:=by
  have hu:=QSeries.punctured P m (allowed N) (amp_ne m hN)
  rw [eventually_nhdsWithin_iff] at hu
  obtain ⟨r,hr,h⟩:=Metric.eventually_nhds_iff.mp hu
  exact ⟨r,hr,fun t ht ht0=>h (by simpa using ht) ht0⟩

end ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens
end
