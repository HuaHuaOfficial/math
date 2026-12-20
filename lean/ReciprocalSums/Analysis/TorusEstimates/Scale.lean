import ReciprocalSums.Analysis.TorusEstimates.Torus
open Finset Filter ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold OAI.Erdos3.CircleFourier
open scoped Classical TensorProduct NNReal
noncomputable section
namespace ReciprocalSums.Analysis.TorusEstimates
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem scale (r A : ℕ) (hr : Need r) :
    ∀ᶠ H : ℕ in atTop, raisedNiltestBudget 12 ≤ loss r A (power r) H ∧
      (H:ℝ)*Real.exp (-loss r A (power r) H) < (H:ℝ)/16 ∧
      cost r A (power r) H / 4 < (Real.log H)^8 * ((H:ℝ)/4) := by
  filter_upwards [log_eventually (Real.exp 220),log_eventually 10,eventually_ge_atTop 1] with H hL hl hh
  let x := Real.log H
  have hx : 10 ≤ x := hl
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hc : 2 ≤ power r := (exponent_spec (vertical_inverse _ (need_pos hr))).1
  have hp : 2 ≤ budgetP r A H := (price_bound _ _ H (by linarith)).1
  have ha : 2 + Real.log (x^4) ≤ loss r A (power r) H := by
    calc
      _ ≤ budgetP r A H := by
        unfold budgetP ReciprocalSums.CyclicTransfer.price
        refine add_le_add le_rfl (Real.log_le_log (by positivity) ?_)
        refine le_trans ?_ (le_mul_of_one_le_right (by have := expense_one r; positivity)
          (one_le_pow₀ hx1 : 1 ≤ x^(A + 2^(r+1))))
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (expense_one r))
        exact (pow_le_pow_right₀ hx1 (by decide : 4 ≤ 9)).trans
          (le_self_pow₀ (one_le_pow₀ hx1) (by positivity))
      _ ≤ _ := (le_add_of_nonneg_right (Nat.cast_nonneg (power r) : (0:ℝ) ≤ _)).trans
        (le_self_pow₀ (by linarith) (by omega))
  have he : Real.exp (-loss r A (power r) H) ≤ 1/x^4 := by
    rw [Real.exp_neg,one_div]
    apply inv_anti₀ (by positivity)
    exact (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
  have hn : (0:ℝ) < H := by positivity
  refine ⟨?_,?_,?_⟩
  · have ht : 220 ≤ Real.log (x^4) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (hL.trans (le_self_pow₀ hx1 (by decide)))
    norm_num [raisedNiltestBudget]
    linarith
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he hn.le) (by
      rw [←mul_div_assoc,mul_one]
      apply div_lt_div_of_pos_left hn (by norm_num)
      exact lt_of_lt_of_le (by norm_num : (16:ℝ) < 10^4) (pow_le_pow_left₀ (by norm_num) hx 4))
  · have h7 : (((6*H+1:ℕ):ℝ)) ≤ 7*(H:ℝ) := by exact_mod_cast (show 6*H+1 ≤ 7*H by omega)
    apply (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right h7 (pow_nonneg hx0.le 10)) he (by positivity) (by positivity))
      (by norm_num : (0:ℝ) ≤ 4)).trans_lt
    change 7 * (H:ℝ) * x^10 * (1/x^4) / 4 < x^8 * ((H:ℝ)/4)
    have h7' : 7 < x^2 := by nlinarith
    calc
      _ = 7 * (x^6 * (H:ℝ)/4) := by field_simp
      _ < x^2 * (x^6 * (H:ℝ)/4) := mul_lt_mul_of_pos_right h7' (by positivity)
      _ = _ := by ring
end ReciprocalSums.Analysis.TorusEstimates
