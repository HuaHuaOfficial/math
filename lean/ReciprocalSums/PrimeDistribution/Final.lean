import ReciprocalSums.PrimeDistribution.BridgeB
import ReciprocalSums.PrimeDistribution.Shift
import ReciprocalSums.HigherOrderEstimates.Frozen

/-! Strict one-step base and same-H descent for the exact ordered frozen
family. All cost exponents are chosen before H, the model and the phase. -/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open ReciprocalSums.PrimeDistribution.FixedCoefficients ReciprocalSums.PrimeDistribution.RealWeights ReciprocalSums.PrimeDistribution.Bernoulli ReciprocalSums.PrimeDistribution.Approximation ReciprocalSums.PrimeDistribution.Shifts
open scoped Classical BigOperators
noncomputable section
namespace ReciprocalSums.PrimeDistribution.Conclusion
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2800

theorem tighter (r A C H : ℕ) (hl : 2 ≤ Real.log H) :
    cost r A (C+1) H / 2 < cost r A C H / 2 := by
  have hx : 2 ≤ budgetP r A H := (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have hy : 1 < budgetP r A H + (C:ℝ) := by linarith only [hx,Nat.cast_nonneg (α:=ℝ) C]
  have hz : 0 ≤ budgetP r A H + (C:ℝ) := zero_le_one.trans hy.le
  have hgt : loss r A C H < loss r A (C+1) H := by
    have hi : (budgetP r A H + (C:ℝ))^C < (budgetP r A H + (C:ℝ))^(C+1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hy) C) hy
    refine hi.trans_le ?_
    exact pow_le_pow_left₀ hz (add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_succ C))) (C+1)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (neg_lt_neg hgt)) (size_pos hl)) (by norm_num)

theorem base (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ f, ReciprocalSums.Analysis.VerticalCharacters.Realized 1 (loss r A C H) f →
      ‖pair H (fun n => f (fun _ => (n:ℤ)))‖ < cost r A C H / 2 := by
  filter_upwards [complete_one r A (C+1) C,log_eventually 2] with H h hl
  intro f hf
  have hs : ‖pair H (sampled f)‖ ≤ cost r A (C+1) H / 2 := by
    simpa only [pair,wave_zero,one_mul] using h f hf 0
  rw [paired_norm H f] at hs
  exact hs.trans_lt (tighter r A C H hl)

theorem strict_two (r A C d : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ f, ReciprocalSums.Diophantine.High.Frozen 1 H (loss r A d H) f →
      ‖pair H (fun n => f (fun _ => (n:ℤ)))‖ < cost r A C H / 2 := by
  filter_upwards [drop_two r A C d] with H h
  intro f hf
  have hs := h f hf
  rw [paired_norm H f] at hs
  exact hs

theorem lower (r A C d : ℕ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ᶠ H : ℕ in atTop, ∀ s : ℕ, 1 ≤ s →
      ∀ f, ReciprocalSums.Diophantine.High.Frozen s H (loss r A d H) f →
      cost r A C H / 2 ≤ ‖pair H (fun n => f (fun _ => (n:ℤ)))‖ →
      ∃ u, ReciprocalSums.Analysis.VerticalCharacters.Realized s (loss r A J H) u ∧
        cost r A J H / 2 ≤ ‖pair H (fun n => u (fun _ => (n:ℤ)))‖ := by
  obtain ⟨D,hD⟩ := descent r A C d
  obtain ⟨J,hJ,hDJ,_,hj⟩ := ReciprocalSums.PrimeDistribution.Shifts.cap r A D d
  refine ⟨J,hJ,?_⟩
  filter_upwards [hD,hj,log_eventually 2] with H hd hcap hl
  intro s hs f hf hbig
  have h0 : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have h1 : 0 ≤ loss r A d H := pow_nonneg (add_nonneg h0 (Nat.cast_nonneg d)) d
  by_contra! hsmall
  have hstep : CompleteStep r A D d s H := by
    intro u hu t
    have hc := ReciprocalSums.PrimeDistribution.Shifts.mono (modulated_realized hs h1 t u hu) hcap
    have hlt : ‖pair H (plain (modulated t u))‖ < cost r A J H / 2 := hsmall _ hc
    rw [← paired_norm H (modulated t u),modulated_pair] at hlt
    exact hlt.le.trans (div_le_div_of_nonneg_right (cost_anti hl hDJ) (by norm_num))
  have hlo := hd s hstep f hf
  rw [paired_norm H f] at hlo
  exact (not_lt_of_ge hbig) hlo

end ReciprocalSums.PrimeDistribution.Conclusion
end
