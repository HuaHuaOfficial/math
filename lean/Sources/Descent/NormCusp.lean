import ReceiverNormFlag
import Mathlib.Analysis.Complex.TaylorSeries

/-! Specialization of an actual ring element at a good complex
point, not an arbitrary evaluation of a formal power series. The
specializing homomorphism is independent of the expression chosen. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open scoped MatrixGroups Topology Classical
open Wheel UpperHalfPlane Filter Function ModularForm
local notation "𝕢" => Periodic.qParam
local notation "CP" => PowerSeries ℂ
local notation "I" => PowerSeries ℤ
variable {N d:ℕ} {z:ℍ}

def scaleZ (d:ℕ) (hd:d≠0) (z:ℍ) : ℍ :=
  ⟨(d:ℂ)*z,by simpa using mul_pos (show (0:ℝ)<d by positivity) z.im_pos⟩

theorem scale_value (d:ℕ) (hd:d≠0) (z:ℍ) :
    (scaleZ d hd z:ℂ)=(d:ℂ)*z := rfl

theorem q_shift (d:ℕ) (hd:d≠0) (z:ℍ) :
    𝕢 1 (scaleZ d hd z)=(𝕢 1 z)^d := by
  unfold Periodic.qParam
  rw [scale_value,← Complex.exp_nat_mul]
  congr 1;ring

theorem stretch_q {f:ℍ→ℂ} {p:CP} (hf:QAt f p) (hd:d≠0) :
    QAt (f ∘ scaleZ d hd) (PowerSeries.expand d hd p) := by
  intro z
  have h : Injective (fun a : ℕ => d*a) := fun _ _ he => mul_left_cancel₀ hd he
  refine (h.hasSum_iff ?_).mp ?_
  · intro i hi
    have h0 : ¬d∣i := fun ⟨a,ha⟩ => hi ⟨a,ha.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h0,zero_mul]
  change HasSum (fun j : ℕ => PowerSeries.coeff (d*j) (PowerSeries.expand d hd p) *
    (𝕢 1 z)^(d*j)) (f (scaleZ d hd z))
  simpa only [PowerSeries.coeff_expand_mul,pow_mul,q_shift] using hf (scaleZ d hd z)

def regular (N:ℕ) (z:ℍ) := ∀ d:ℕ, d∣N → ∀hd:d≠0, E₄ (scaleZ d hd z) ≠ 0

def cp (N:ℕ) := cx.comp (room N).subtype

theorem achart (hN:N≠0) (h:d∣N) :
    ChartRatio (regular N) (chartFn ∘ scaleZ d (ne_zero_of_dvd_ne_zero hN h)) (cp N (live N d)) := by
  let hd := ne_zero_of_dvd_ne_zero hN h
  refine ⟨ModularForm.discriminant ∘ scaleZ d hd,(fun z => E₄ z^3) ∘ scaleZ d hd,
    PowerSeries.expand d hd (cx (four^3)),?_,?_,?_⟩
  · rw [cp,RingHom.comp_apply,live_eq h,axis,dite_eq_left hd,
      show cx (PowerSeries.expand d _ inverseJ) =
        PowerSeries.expand d hd (cx inverseJ) from
        PowerSeries.map_expand _ _ _ _,← map_mul,← map_mul,integral,delta_q]
    exact stretch_q (QAt.full (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) hd
  · rw [map_pow,four_q,← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    simpa only [ModularForm.coe_pow,Pi.pow_def] using stretch_q (QAt.full (E₄.pow 3)) hd
  intro z hz
  exact ⟨(div_mul_cancel₀ _ (pow_ne_zero _ (hz d h hd))).symm,pow_ne_zero _ (hz d h hd)⟩

theorem supports_chart (hN:N≠0) (x:room N) : ∃ f, ChartRatio (regular N) f (cp N x) := by
  induction x using on_room with
  | gen d hd => exact ⟨_,achart hN hd⟩
  | zero =>
    rw [map_zero,←map_zero (PowerSeries.C (R:=ℂ))]
    exact ⟨_,ChartRatio.const _⟩
  | one =>
    rw [map_one,←map_one (PowerSeries.C (R:=ℂ))]
    exact ⟨_,ChartRatio.const _⟩
  | add x y hx hy =>
    rw [map_add]
    exact ⟨_,hx.choose_spec.add hy.choose_spec⟩
  | mul x y hx hy =>
    rw [map_mul]
    exact ⟨_,hx.choose_spec.mul hy.choose_spec⟩
  | neg x hx =>
    rw [map_neg,←neg_one_mul,←map_one (PowerSeries.C (R:=ℂ)),←map_neg]
    exact ⟨_,(ChartRatio.const _).mul hx.choose_spec⟩

theorem unique_at {W:ℍ→Prop} {p:CP} {f g:ℍ→ℂ}
    (hf:ChartRatio W f p) (hg:ChartRatio W g p) (hz:W z) : f z=g z := by
  obtain ⟨a,b,q,ha,hb,h⟩ := hf
  obtain ⟨c,d,r,hc,hd,h'⟩ := hg
  have hs := ha.mul hd z
  have ht := hc.mul hb z
  rw [show p*q*r=p*r*q by ring] at hs
  have he := hs.unique ht
  rw [Pi.mul_apply,Pi.mul_apply,(h z hz).1,(h' z hz).1,
    mul_assoc,mul_assoc,mul_comm (d z)] at he
  exact mul_right_cancel₀ (mul_ne_zero (h z hz).2 (h' z hz).2) he

def atChart (hN:N≠0) (hz:regular N z) : room N →+* ℂ where
  toFun x := (supports_chart hN x).choose z
  map_one' := by
    refine unique_at (supports_chart hN 1).choose_spec (g:=fun _ => 1) ?_ hz
    rw [map_one,←map_one (PowerSeries.C (R:=ℂ))]
    exact ChartRatio.const _
  map_zero' := by
    refine unique_at (supports_chart hN 0).choose_spec (g:=fun _ => 0) ?_ hz
    rw [map_zero,←map_zero (PowerSeries.C (R:=ℂ))]
    exact ChartRatio.const _
  map_add' x y := by
    have h := (supports_chart hN (x+y)).choose_spec
    have k := (supports_chart hN x).choose_spec.add (supports_chart hN y).choose_spec
    have h' : ChartRatio (regular N) (supports_chart hN (x+y)).choose ((cp N) x + (cp N) y) :=
      Eq.mp (congrArg (ChartRatio (regular N) (supports_chart hN (x+y)).choose)
        (map_add (cp N) x y)) h
    exact unique_at h' k hz
  map_mul' x y := by
    have h := (supports_chart hN (x*y)).choose_spec
    have k := (supports_chart hN x).choose_spec.mul (supports_chart hN y).choose_spec
    have h' : ChartRatio (regular N) (supports_chart hN (x*y)).choose ((cp N) x * (cp N) y) :=
      Eq.mp (congrArg (ChartRatio (regular N) (supports_chart hN (x*y)).choose)
        (map_mul (cp N) x y)) h
    exact unique_at h' k hz

theorem atChart_live (hN:N≠0) (hz:regular N z) (hd:d∣N) :
    atChart hN hz (live N d) = chartFn (scaleZ d (ne_zero_of_dvd_ne_zero hN hd) z) :=
  unique_at (supports_chart hN _).choose_spec (achart hN hd) hz

#print axioms scale_value
#print axioms unique_at
#print axioms atChart_live
end DotsCurve.Center.Receiver.CM.QSeries.Quay

end

/-! Local q-expansions need not converge on the full open disk. We
use a single exact vertical translation only inside the equality
test, then cancel its nonzero scale. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open scoped MatrixGroups Topology Classical
open Wheel UpperHalfPlane Filter Function ModularForm EisensteinSeries
local notation "𝕢" => Periodic.qParam
local notation "CP" => PowerSeries ℂ
variable {N d:ℕ} {z:ℍ}

theorem ready (N:ℕ) (hN:N≠0) : ∀ᶠ z in atImInfty, regular N z := by
  have ht : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) :=
    EisensteinSeries.tendsto_E_atImInfty (k:=4) (by decide) ⟨2,rfl⟩
  obtain ⟨s,hs⟩ := (atImInfty_mem _).mp (ht.eventually_ne one_ne_zero)
  apply (atImInfty_mem _).mpr
  refine ⟨s,fun z hz d _ hd => hs _ ?_⟩
  apply hz.trans
  have hu : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  simpa [scaleZ] using le_mul_of_one_le_left z.im_pos.le hu

def Tail (f:ℍ→ℂ) (p:CP) : Prop := ∀ᶠ z:ℍ in atImInfty,
    HasSum (fun n:ℕ => p.coeff n * (𝕢 1 z)^n) (f z)

namespace Tail
variable {f g:ℍ→ℂ} {p q:CP}

theorem of_full (hf : QAt f p) : Tail f p := Eventually.of_forall hf
theorem mul (hf : Tail f p) (hg : Tail g q) : Tail (f*g) (p*q) := by
  filter_upwards [hf,hg] with z hf hg
  have h := hf.summable
  have k := hg.summable
  have hm := summable_sum_mul_antidiagonal_of_summable_norm' h.norm h k.norm k
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.norm k.norm
  rw [hf.tsum_eq,hg.tsum_eq] at ht
  rw [Pi.mul_apply,ht]
  refine hm.hasSum.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  rw [←hh,pow_add]
  ring


theorem zero (h:Tail f p) (hz:∀ᶠ z:ℍ in atImInfty, f z=0) : p=0 := by
  obtain ⟨b,hb⟩ := (atImInfty_mem _).mp (h.and hz)
  let w : ℂ := (max b 0:ℝ) * Complex.I
  have hw : w.im=max b 0 := by simp [w]
  let μ := 𝕢 1 w
  have hμ : μ≠0 := Complex.exp_ne_zero _
  apply PowerSeries.rescale_injective hμ
  rw [map_zero]
  suffices hq : QAt (fun _ => 0) (PowerSeries.rescale μ p) from
    hq.zero_of_eventually (Eventually.of_forall (fun _ => rfl))
  intro z
  let v : ℍ := ⟨w+z,by
    rw [Complex.add_im,hw]
    exact add_pos_of_nonneg_of_pos (le_max_right _ _) z.im_pos⟩
  have hv : b≤v.im := by
    change b ≤ (w+(z:ℂ)).im
    rw [Complex.add_im,hw]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right z.im_pos.le)
  have h₁ : 𝕢 1 v=μ*(𝕢 1 z) := by
    rw [show (v:ℂ)=w+z from rfl]
    unfold μ Periodic.qParam
    rw [←Complex.exp_add]
    congr 1;ring
  obtain ⟨hv₁,hv₂⟩ := hb v hv
  rw [hv₂] at hv₁
  refine hv₁.congr_fun fun n => ?_
  rw [PowerSeries.coeff_rescale,h₁,mul_pow]
  ring

theorem analytic {u:ℂ→ℂ} (hu:AnalyticAt ℂ u 0)
    (hc:∀ n, p.coeff n=iteratedDeriv n u 0/(n.factorial:ℂ)) :
    Tail (fun z => u (𝕢 1 z)) p := by
  have hh := hu.eventually_analyticAt
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hh
  have hd : DifferentiableOn ℂ u (Metric.ball 0 r) :=
    fun z hz => (he hz).differentiableAt.differentiableWithinAt
  have ht : Tendsto (fun z:ℍ => 𝕢 1 z) atImInfty (𝓝[≠] 0) :=
    (Function.Periodic.qParam_tendsto (by norm_num : (0:ℝ)<1)).comp
      UpperHalfPlane.tendsto_coe_atImInfty
  filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds _ hr)]
    with z hz
  refine (Complex.hasSum_taylorSeries_on_ball hd hz).congr_fun fun n => ?_
  rw [hc,sub_zero,smul_eq_mul,smul_eq_mul,div_eq_mul_inv]
  ring

theorem equal (hp:Tail f p) (hq:Tail g q) (he:f=ᶠ[atImInfty]g) : p=q := by
  apply sub_eq_zero.mp
  apply zero (f:=f-g) _ (he.mono (fun _ h => sub_eq_zero.mpr h))
  filter_upwards [hp,hq] with z hs ht
  simpa only [map_sub,sub_mul,Pi.sub_apply] using hs.sub ht

theorem splice {W:ℍ→Prop} {U:CP} {u:ℍ→ℂ} (hw:∀ᶠ z in atImInfty,W z)
    (hp:ChartRatio W f p) (hq:ChartRatio W g q) (hu:Tail u U)
    (he:∀ᶠ z in atImInfty, f z=g z*u z) : p=q*U := by
  obtain ⟨a,b,r,ha,hb,hr⟩ := hp
  obtain ⟨c,d,s,hc,hd,hs⟩ := hq
  obtain ⟨z,hz⟩ := hw.exists
  have hr' : r≠0 := fun h => (hr z hz).2 (hb.value_zero h z)
  have hs' : s≠0 := fun h => (hs z hz).2 (hd.value_zero h z)
  apply mul_right_cancel₀ (mul_ne_zero hr' hs')
  rw [←mul_assoc,show q*U*(r*s)=q*s*r*U by ring]
  apply equal (of_full (ha.mul hd)) ((of_full (hc.mul hb)).mul hu)
  filter_upwards [hw,he] with t ht he
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,(hr t ht).1,(hs t ht).1,he]
  ring

#print axioms zero
#print axioms analytic
#print axioms splice
end Tail
end DotsCurve.Center.Receiver.CM.QSeries.Quay
