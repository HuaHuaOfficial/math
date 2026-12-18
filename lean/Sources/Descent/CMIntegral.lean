import ReceiverCMChart
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic

/-! RR18a. An integral q-expansion of precisely the reciprocal j on RR17.
The division by 1728 is discharged over Z before passage to characteristic 2.
This does not assert a q-expansion principle for evaluation at CM points. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open UpperHalfPlane ModularForm EisensteinSeries Function Filter
open scoped Classical MatrixGroups Topology

theorem diff24 (x : ℤ) : (24:ℤ) ∣ x^5 - x^3 := by
  have sq (y : ℤ) : (2:ℤ) ∣ y^2-y := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (y^2-y) 2).mp (by
      push_cast
      rw [ZMod.pow_card,sub_self])
    simpa using this
  obtain ⟨z,hz⟩ := sq x
  obtain ⟨w,hw⟩ := sq z
  have h : 8 ∣ x^5-x^3 := by
    refine ⟨x*z+z^2+x*w,?_⟩
    linear_combination (x*(x^2+x)+2*x*z+4*z)*hz+4*x*hw
  have h' : 3 ∣ x^5-x^3 := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^3-x) 3).mp (by
      push_cast
      rw [ZMod.pow_card,sub_self])
    have hd : (3:ℤ) ∣ x^3-x := by simpa using this
    rw [show x^5-x^3=x^2*(x^3-x) by ring]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨3*a-b,?_⟩
  linear_combination 9*ha-8*hb

def sums (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)

theorem sums_dvd (n : ℕ) :
    (24:ℤ) ∣ (ArithmeticFunction.sigma 5 n:ℤ) - (ArithmeticFunction.sigma 3 n:ℤ) := by
  rw [ArithmeticFunction.sigma_apply,ArithmeticFunction.sigma_apply]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun d _ => diff24 d

def quotient24 : PowerSeries ℤ :=
  PowerSeries.mk fun n => (sums_dvd n).choose

theorem sums_identity : sums 5 - sums 3 = 24 * quotient24 := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,PowerSeries.coeff_ofNat_mul,sums,sums,quotient24,
    PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  exact (sums_dvd n).choose_spec

def four := 1 + 240 * sums 3
def six := 1 - 504 * sums 5
def delta := sums 3 + 14 * quotient24 + 100 * (sums 3)^2 + 8000 * (sums 3)^3 - 147 * (sums 5)^2

theorem disc : 1728 * delta = four^3 - six^2 := by
  unfold four six delta
  linear_combination -1008*sums_identity

def inverseJ := delta * PowerSeries.invOfUnit (four^3) 1

theorem integral : inverseJ * four^3 = delta := by
  have h0 : PowerSeries.constantCoeff (four^3) = (↑(1:ℤˣ):ℤ) := by
    simp [four,sums]
  rw [inverseJ,mul_assoc,PowerSeries.invOfUnit_mul _ _ h0,mul_one]

abbrev cx := PowerSeries.map (algebraMap ℤ ℂ)

theorem four_q : cx four = qExpansion 1 E₄ := by
  apply PowerSeries.ext
  intro n
  rw [cx,PowerSeries.coeff_map,four,map_add,PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul,sums,PowerSeries.coeff_mk]
  by_cases h : n = 0 <;>
    norm_num [E_qExpansion_coeff _ ⟨2,rfl⟩,show bernoulli 4 = -1 / 30 by decide +kernel,h]

theorem six_q : cx six = qExpansion 1 E₆ := by
  apply PowerSeries.ext
  intro n
  rw [cx,PowerSeries.coeff_map,six,map_sub,PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul,sums,PowerSeries.coeff_mk]
  by_cases h : n = 0 <;>
    norm_num [E_qExpansion_coeff _ ⟨3,rfl⟩,show bernoulli 6 = 1 / 42 by decide +kernel,h]

theorem delta_q : cx delta = qExpansion 1 CuspForm.discriminant := by
  have hx : (1728:ℂ) • (CuspForm.discriminant : ℍ → ℂ) =
      (E₄.pow 3 : ℍ → ℂ) - (E₆.pow 2 : ℍ → ℂ) := by
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,coe_pow,Pi.pow_apply,
      CuspForm.coe_discriminant,ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have h := congrArg (qExpansion 1) hx
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.smul_eq_C_mul,map_ofNat] at h
  have he := congrArg cx disc
  rw [map_mul,map_ofNat,map_sub,map_pow,map_pow,four_q,six_q] at he
  have hn : (1728:PowerSeries ℂ) ≠ 0 := by
    intro heq
    have hz := congrArg PowerSeries.constantCoeff heq
    rw [map_ofNat,map_zero] at hz
    exact (by norm_num : (1728:ℂ) ≠ 0) hz
  exact mul_left_cancel₀ hn (he.trans h.symm)

theorem q_quotient {f g : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) (hn : cuspFunction 1 g 0 ≠ 0) :
    qExpansion 1 (f / g) * qExpansion 1 g = qExpansion 1 f := by
  have hc : cuspFunction 1 (f/g) = cuspFunction 1 f / cuspFunction 1 g := by
    funext q
    rcases eq_or_ne q 0 with rfl|h
    · rw [cuspFunction,Periodic.cuspFunction,update_self,Pi.div_apply]
      exact ((Periodic.tendsto_nhds_zero hf.continuousAt).div
        (Periodic.tendsto_nhds_zero hg.continuousAt) hn).limUnder_eq
    simp [cuspFunction,Periodic.cuspFunction,h]
  have hq : AnalyticAt ℂ (cuspFunction 1 (f/g)) 0 := by
    rw [hc]
    exact hf.div hg hn
  have he : cuspFunction 1 (f/g * g) =ᶠ[𝓝 0] cuspFunction 1 f := by
    rw [UpperHalfPlane.cuspFunction_mul hq.continuousAt hg.continuousAt,hc]
    filter_upwards [hg.continuousAt.eventually_ne hn] with z hz
    exact div_mul_cancel₀ _ hz
  rw [← UpperHalfPlane.qExpansion_mul hq hg]
  apply PowerSeries.ext
  intro n
  rw [qExpansion_coeff,qExpansion_coeff,he.iteratedDeriv_eq n]

def chartFn (z : ℍ) := ModularForm.discriminant z / (ModularForm.E₄ z)^3

theorem chart_q : cx inverseJ = qExpansion 1 chartFn := by
  have hc : (qExpansion 1 (E₄.pow 3)).coeff 0 = 1 := by
    rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,E_qExpansion_coeff_zero _ ⟨2,rfl⟩,one_pow]
  have hn : cuspFunction 1 (E₄.pow 3) 0 ≠ 0 := by
    apply ne_zero_of_eq_one
    simpa [qExpansion_coeff] using hc
  have h := q_quotient
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL)
    (ModularFormClass.analyticAt_cuspFunction_zero (E₄.pow 3) one_pos
      one_mem_strictPeriods_SL) hn
  have eqn : (CuspForm.discriminant : ℍ → ℂ) / (E₄.pow 3 : ℍ → ℂ) = chartFn := by
    funext z
    rw [Pi.div_apply,coe_pow,Pi.pow_apply]
    rfl
  rw [eqn] at h
  have he := congrArg cx integral
  rw [map_mul,map_pow,four_q,← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    delta_q] at he
  have hne : qExpansion 1 (E₄.pow 3) ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hc
    exact zero_ne_one hc
  exact mul_right_cancel₀ hne (he.trans h.symm)

theorem chart_eval {L : PeriodPair} (C : Chart L.lattice.toAddSubgroup) :
    Return.cusp L.lattice.toAddSubgroup = chartFn C.z := Return.chart C

theorem inverseJ_zero : PowerSeries.coeff 0 inverseJ = 0 := by
  have he := congrArg PowerSeries.constantCoeff integral
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 : PowerSeries.constantCoeff quotient24 = 0 := by
    have h := congrArg PowerSeries.constantCoeff sums_identity
    rw [map_sub,map_mul,map_ofNat] at h
    simp [sums] at h
    all_goals omega
  simpa [four,sums,delta,h0] using he

#print axioms inverseJ_zero
#print axioms diff24
#print axioms disc
#print axioms integral
#print axioms delta_q
#print axioms chart_q
#print axioms chart_eval

end DotsCurve.Center.Receiver.CM.QSeries