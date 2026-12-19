import ReciprocalSums.AnalyticNumberTheory.ApplyInverse
open Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option maxHeartbeats 800000

theorem loss_small (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, loss r A C H ≤ width H / 2 := by
  let K : ℝ := 1 + 9 * ((2^(r+1):ℕ):ℝ) + ((A + 2^(r+1):ℕ):ℝ)
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have aux := (isLittleO_log_rpow_rpow_atTop (C:ℝ) (show (0:ℝ) < 1/10 by norm_num)).bound
    (show 0 < 1/(2*K^C) by positivity)
  filter_upwards [ht.eventually aux, ht.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (2+Real.log (expense r)+(C:ℝ)))] with H hs hl hb
  have hl' := show 2 ≤ Real.log H from hl
  have hx : 0 < Real.log H := by linarith
  have hy : 0 ≤ Real.log (Real.log H) := Real.log_nonneg (by linarith)
  change 2+Real.log (expense r)+(C:ℝ) ≤ Real.log (Real.log H) at hb
  have he : 0 < expense r := lt_of_lt_of_le zero_lt_one (expense_one r)
  have htop : budgetP r A H + (C:ℝ) ≤ K * Real.log (Real.log H) := by
    unfold budgetP price K
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul he.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hbase : 0 ≤ budgetP r A H + (C:ℝ) :=
    add_nonneg (le_trans (by norm_num) (price_bound r _ H hl').1) (Nat.cast_nonneg _)
  have hs' : Real.log (Real.log H)^C ≤ 1/(2*K^C)*width H := by
    simpa only [width, Real.rpow_natCast, Real.norm_eq_abs,abs_of_nonneg
      (pow_nonneg hy C), abs_of_nonneg (Real.rpow_nonneg hx.le (1/10))] using hs
  unfold ReciprocalSums.Analysis.InverseTheorem.loss
  refine (pow_le_pow_left₀ hbase htop C).trans ?_
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hs' (pow_nonneg hK.le C)).trans_eq
  field_simp

theorem loss_exp (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, 1 / Real.sqrt (R H) ≤ Real.exp (-loss r A C H) := by
  filter_upwards [loss_small r A C] with H h
  rw [Real.exp_neg,one_div]
  apply inv_anti₀ (Real.exp_pos _)
  apply Real.le_sqrt_of_sq_le
  rw [sq,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
end ReciprocalSums.Analysis.BilinearSums
