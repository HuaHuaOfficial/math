import ReciprocalSums.Analysis.ShortIntervals.Scale
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem width_compare {H V : ℕ} (hh : 1 ≤ H) (hv : 1 ≤ V) (h : H ≤ V^4) :
    width H ≤ 2 * width V := by
  have hv0 : 0 ≤ width V := by unfold width; exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  apply le_of_pow_le_pow_left₀ (n:=10) (by decide) (by positivity)
  rw [width_pow hh,mul_pow,width_pow hv]
  have hx := Real.log_le_log (show (0:ℝ) < H by positivity)
    (show (H:ℝ) ≤ (V:ℝ)^4 by exact_mod_cast h)
  rw [Real.log_pow] at hx
  norm_num at hx
  linarith [Real.log_natCast_nonneg V]

theorem allowance_rows (r A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ V : ℕ, 1 ≤ V → H ≤ V^4 →
    (H:ℝ)*(1+Real.log H)^2 * (16 / Real.sqrt (R V)) ≤ cost r A (power r) H / 8 := by
  filter_upwards [scale_bounds r A 1,log_eventually 512,eventually_ge_atTop 1] with H hs hl hh
  intro V hv h
  have hw := width_compare hh hv h
  have he := hs.2.2
  simp only [pow_one,Nat.cast_one] at he
  have ht := Real.exp_le_exp.mp (show Real.exp (testScale r A H + 1 + (testScale r A H + 1)) ≤
      Real.exp (width H) by
    rw [Real.exp_add,←sq]
    exact (Real.le_sqrt (Real.exp_pos _).le (Rpos H).le).mp he)
  unfold testScale at ht
  have hsmall : 1 / Real.sqrt (R V) ≤ Real.exp (-loss r A (power r) H) := by
    rw [Real.exp_neg,one_div]
    apply inv_anti₀ (Real.exp_pos _)
    apply Real.le_sqrt_of_sq_le
    rw [sq,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp : 128 * (1+Real.log H)^2 ≤ (Real.log H)^10 := by
    have h1 : 512 ≤ (Real.log H)^8 := hl.trans (le_self_pow₀ (by linarith) (by decide))
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.log H))
    rw [←pow_add] at h2
    norm_num at h2
    nlinarith
  have hn : (H:ℝ) ≤ ((6*H+1:ℕ):ℝ) := by exact_mod_cast (show H ≤ 6*H+1 by omega)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  refine le_trans ?_ (mul_le_mul (mul_le_mul hn hp (by positivity) (by positivity))
    hsmall (by have := Rpos V; positivity) (by positivity))
  exact le_of_eq (by ring)
end ReciprocalSums.Analysis.CorrelationEstimates
