import ReciprocalSums.Analysis.ShortIntervals.Scale
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 1400000

def Row (N V : ℕ) (p : ℕ → ℂ) : Prop :=
  (∀ n ∈ Ioc V N, ‖p n‖ ≤ 1) ∧
  ∃ J : ℕ, ∃ t : Fin J → Piece N, (∑ i, ((t i).q:ℝ)) ≤ Real.sqrt (R N) ∧
    ∀ n ∈ Ioc 0 N, approxSum t n = if V < n then p n else 0

def err (N V : ℕ) (p : ℕ → ℂ) :=
  ∑ n ∈ Ioc V N, ((Λ n:ℂ) - (rawCramer (upper N) n:ℂ)) * p n

theorem row_bound :
    ∀ᶠ N : ℕ in atTop, ∀ V : ℕ, ∀ p, Row N V p →
      ‖err N V p‖ ≤ 16 * ((N:ℝ) / Real.sqrt (R N)) := by
  filter_upwards [prices,local_bound,dominates 0 1,eventually_ge_atTop 1] with N hc hb hr hn
  rintro V p ⟨hp,J,t,hq,he⟩
  have ht : ∀ n ∈ Ioc 0 N, ‖approxSum t n‖ ≤ 1 := by
    intro n h
    rw [he n h]
    split
    · exact hp _ (mem_Ioc.mpr ⟨by assumption,(mem_Ioc.mp h).2⟩)
    · simp
  have eq : weightedSum (Ioc 0 N) (approxSum t) Λ - ReciprocalSums.Analysis.BilinearSums.model N (approxSum t) = err N V p := by
    unfold OAI.Problem337.Vaughan.weightedSum ReciprocalSums.Analysis.BilinearSums.model err
    rw [← sum_sub_distrib]
    have hf : Ioc V N = (Ioc 0 N).filter (fun n => V < n) := by
      ext n
      simp only [mem_filter,mem_Ioc]
      omega
    rw [hf,sum_filter]
    refine sum_congr rfl fun n h => ?_
    rw [he n h]
    split <;> simp [sub_mul]
  have hm := mangoldt_error hn _ ht
  rw [eq] at hm
  have hu := hb J t hq
  simp only [pow_zero,mul_one] at hr
  have h0 := Rpos N
  let P := ((N.sqrt+1)*(Nat.log 2 N+1):ℕ)
  have hS : N.sqrt+1 ≤ P := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hs : Real.sqrt N ≤ (P:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast ((Nat.lt_succ_sqrt' N).le.trans
      (Nat.pow_le_pow_left hS 2))⟩
  have ht' : Real.sqrt N * Real.log N ≤ (N:ℝ)/Real.sqrt (R N) :=
    ((mul_le_mul_of_nonneg_right hs (Real.log_natCast_nonneg N)).trans hc).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_iff.mpr ⟨h0.le,by nlinarith⟩))
  linarith only [ht',hm,hu,norm_le_norm_sub_add (err N V p) (pair N (approxSum t))]

open ArithmeticFunction DivisorSquareMean in
theorem weight_sum (H U : ℕ) :
    ∑ m ∈ Ioc U H, ‖(typeIICoefficient U m:ℂ)‖ * ((H/m:ℕ):ℝ) ≤
      (H:ℝ)*(1+Real.log H)^2 := by
  have h := sum_zeta_pow_le_harmonic 2 H
  have hs : ζ ^ 2 = sigma 0 := by rw [sq,← zeta_mul_pow_eq_sigma,pow_zero_eq_zeta]
  rw [pow_succ,hs,sum_Ioc_mul_eq_sum_sum] at h
  simp only [sum_Ioc_zeta,sigma_zero_apply,Nat.cast_sum,Nat.cast_mul] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (real_harmonic_nonneg H) (harmonic_le_one_add_log H) 2) (by positivity)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Ioc U H) ?_ (fun _ _ _ => by positivity))
  · refine sum_le_sum fun m _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_typeIICoefficient_le_divisors_card U m) (by positivity)
  · intro m hm
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨by omega,hb⟩
end ReciprocalSums.Analysis.CorrelationEstimates
