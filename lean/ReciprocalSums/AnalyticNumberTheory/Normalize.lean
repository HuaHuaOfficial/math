import ReciprocalSums.AnalyticNumberTheory.CycleBridge
import ReciprocalSums.AnalyticNumberTheory.AllFreq
import ReciprocalSums.AnalyticNumberTheory.U2

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.Literature ReciprocalSums.Diophantine.IntervalCube ReciprocalSums.FourierEstimates
open OAI.Erdos3
open scoped Classical
namespace ReciprocalSums.CyclicTransfer
set_option autoImplicit false
set_option maxHeartbeats 600000

def expense (r : ℕ) : ℝ := 2^(r+2) * ReciprocalSums.Diophantine.PrimeProfile.below r

theorem ratio {H : ℕ} (hH : 2 ≤ H) (r : ℕ) :
    1 ≤ expense r * (((valid (r+1) H).card : ℝ) / ((↑(6*H+1 : ℕ) : ℝ)^(r+2))) := by
  have hc := cyclic_normalization_cost (Fin (r+1)) hH (by simp)
  simp only [Fintype.card_fin, ←valid_eq_int_card] at hc
  have h : (6*H+1)^(r+2) ≤ 2^(r+2) * (15*(10*(r+1))^(r+1)) * (valid (r+1) H).card := by
    calc
      _ ≤ (2*(4*H+1))^(r+2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow, mul_assoc]; exact Nat.mul_le_mul_left _ hc
  rw [←mul_div_assoc, le_div_iff₀ (by positivity), one_mul, expense, below]
  exact_mod_cast h

def scaled (B : ℝ) (f : ℤ → ℝ) : ℤ → ℝ := fun n => f n / B

theorem scaled_power (r H : ℕ) (B : ℝ) (f : ℤ → ℝ) :
    intervalU r H (scaled B f) ^ (2^(r+1):ℕ) =
      (intervalU r H f ^ (2^(r+1):ℕ)) / B^(2^(r+1):ℕ) := by
  rw [intervalU_pow, intervalU_pow, ReciprocalSums.Diophantine.PrimeProfile.cubeAverage, ReciprocalSums.Diophantine.PrimeProfile.cubeAverage]
  simp only [cubeProd, scaled, prod_div_distrib, prod_const, card_univ,
    Vertex, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ←sum_div]
  ring

theorem large_input {r H : ℕ} {B p : ℝ} (f : ℤ → ℝ) (hH : 2 ≤ H) (hb : 0 < B)
    (hf : ∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |f x| ≤ B)
    (h : expense r * (Real.exp (-p))^(2^(r+1):ℕ) * B^(2^(r+1):ℕ) ≤
      intervalU r H f ^ (2^(r+1):ℕ)) :
    (∀ x, ‖liftSignal (6*H+1) H (scaled B f) x‖ ≤ 1) ∧
    Real.exp (-p) ≤ gowersNorm (r+1) (liftSignal (6*H+1) H (scaled B f)) := by
  constructor
  · refine unit_lift H _ _ fun x hx hxh => ?_
    rw [scaled,abs_div,abs_of_pos hb,div_le_one hb]
    exact hf x hx hxh
  · have hp := gowersNorm_nonneg r (liftSignal (6*H+1) H (scaled B f))
    apply le_of_pow_le_pow_left₀ (n := 2^(r+1)) (by positivity) hp
    rw [power_transfer r H (6*H+1) (by omega) (by omega), scaled_power]
    have ht := mul_le_mul_of_nonneg_right (ratio hH r)
      (show 0 ≤ (Real.exp (-p))^(2^(r+1):ℕ) by positivity)
    rw [one_mul, mul_comm (expense r), mul_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr h)
      (by positivity))

end ReciprocalSums.CyclicTransfer
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
