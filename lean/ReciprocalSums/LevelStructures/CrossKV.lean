import ReciprocalSums.LevelStructures.CrossKGerm
import ReciprocalSums.LevelStructures.CrossKAxes
import ReciprocalSums.LevelStructures.CrossKSupport

/-! The divided, squared pole of the primitive attached to the actual three-root curve. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open PeriodPair Filter Topology Metric ReciprocalSums.EllipticCurves.Center.Receiver.CM
open scoped Classical

lemma allowed (N:ℕ) : QSeries.Allow N 0:=by
  intro p _ _
  simpa only [Pi.zero_apply,abs_zero] using sq_nonneg (p:ℤ)

def amp (α β : ℚ) (N:ℕ) : ℚ := 2*N*α.den*β.den

theorem amp_ne (α β : ℚ) {N:ℕ} (hN:0<N) : amp α β N≠0 := by
  have ha := α.den_pos
  have hb := β.den_pos
  unfold amp
  positivity

variable {α β:ℚ} (D:ComplexFrame α β) {N:ℕ} {q:ℂ}

def disk (α β:ℚ) (N:ℕ) : Disk where
  f := Series.eichlerDisk (E α β) N 0
  zero := Series.disk_zero _ _ _
  lead := Series.disk_lead _ (allowed N)
  analytic := fun {_} h => Series.disk_analytic _ (allowed N) h

def regularX (N:ℕ) (q:ℂ) :=
  (amp α β N:ℂ)^2*D.Xreg (disk α β N) (amp α β N) q

def uAt (N:ℕ) := D.variableAt (disk α β N) (amp α β N)

def scaled (N:ℕ) (z:ℂ) := (amp α β N:ℂ)^2*D.x z

lemma uAt_off (hN:0<N) : ∀ᶠ t in 𝓝[≠] (0:ℂ), D.uAt N t∉D.L.lattice := by
  have ht : (amp α β N:ℂ)≠0 := by exact_mod_cast amp_ne α β hN
  exact (disk α β N).off D.L (div_ne_zero ht D.rne)

def V (N:ℕ) (q:ℂ) :=
  if q=0 then regularX D N q else q^2*scaled D N (uAt D N q)

lemma V_eval (N:ℕ) (hq:q≠0) :
    V D N q/q^2=scaled D N (uAt D N q) :=by
  rw [V,ite_eq_right hq,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]

lemma V_germ (hN:0<N) :
    regularX D N=ᶠ[𝓝 (0:ℂ)]V D N :=by
  have hu:=uAt_off D hN
  rw [eventually_nhdsWithin_iff] at hu
  filter_upwards [hu] with q h
  by_cases hq:q=0
  · rw [V,ite_eq_left hq]
  rw [V,ite_eq_right hq,regularX,uAt,D.lens_x (f:=disk α β N) (δ:=amp α β N) (t:=q) (h hq),scaled]
  ring

lemma uAt_analytic (N:ℕ) (h:‖q‖<1) : AnalyticAt ℂ (uAt D N) q :=
  analyticAt_const.mul (Series.disk_analytic (E α β) (allowed N) h)

lemma scaled_meromorphic (N:ℕ) :
    Meromorphic (scaled D N) :=by
  exact (Meromorphic.const ((amp α β N:ℂ)^2)).mul
    ((D.L.meromorphic_weierstrassP.sub (Meromorphic.const (℘[D.L] D.a))).div
       (Meromorphic.const (D.r^2)))

theorem V_meromorphic (N:ℕ) : MeromorphicOn (V D N) (ball 0 1) :=by
  intro q hq
  rw [mem_ball,dist_zero_right] at hq
  have hs:MeromorphicAt (fun z=>scaled D N (uAt D N z)) q:=
    (scaled_meromorphic D N _).comp_analyticAt (uAt_analytic D N hq)
  have hx:MeromorphicAt (fun z:ℂ=>z^2) q:=(analyticAt_id.pow 2).meromorphicAt
  apply (hx.mul hs).congr
  by_cases h:q=0
  · subst q
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right (show t≠0 from ht)).symm
  filter_upwards [(eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds] with t ht
  exact (ite_eq_right ht).symm

theorem V_analytic_at (h:‖q‖<1) (hq:q≠0) (hu:uAt D N q∉D.L.lattice) :
    AnalyticAt ℂ (V D N) q :=by
  have hs:AnalyticAt ℂ (fun z=>scaled D N (uAt D N z)) q:=by
    have hwp:AnalyticAt ℂ (fun z=>℘[D.L] (uAt D N z)) q:=
      (D.L.analyticOnNhd_weierstrassP _ hu).comp (uAt_analytic D N h)
    exact analyticAt_const.mul
      ((hwp.sub analyticAt_const).div analyticAt_const (pow_ne_zero 2 D.rne))
  apply ((analyticAt_id.pow 2).mul hs).congr
  filter_upwards [eventually_ne_nhds hq] with t ht
  exact (ite_eq_right ht).symm

theorem safe (hN:0<N) :
    ∃r:ℝ,0<r ∧ ∀t:ℂ, ‖t‖<r → t≠0 → uAt D N t∉D.L.lattice:=by
  have hu:=uAt_off D hN
  rw [eventually_nhdsWithin_iff] at hu
  obtain ⟨r,hr,h⟩:=Metric.eventually_nhds_iff.mp hu
  exact ⟨r,hr,fun t ht ht0=>h (by simpa using ht) ht0⟩


end ReciprocalSums.CrossPrime.Triad.ComplexFrame

open ReciprocalSums.CrossPrime.Triad.ComplexFrame
