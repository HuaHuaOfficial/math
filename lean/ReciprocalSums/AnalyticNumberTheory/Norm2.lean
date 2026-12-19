import ReciprocalSums.PrimeDistribution.GreenSawhneyApproximation

set_option autoImplicit false
open Finset ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.Diophantine.IntervalCube ReciprocalSums.MeanValues.Cube
namespace ReciprocalSums.FourierEstimates

theorem norm2 {H : ℕ} (hp : 1 ≤ H) :
    (H:ℝ)^3 ≤ 1000*((valid 2 H).card:ℝ) := by
  suffices h : H^3 ≤ 1000*(valid 2 H).card by exact_mod_cast h
  by_cases hH : 2 ≤ H
  · have hh := cyclic_normalization_cost (Fin 2) hH (by simp)
    simp only [Fintype.card_fin, ← valid_eq_int_card] at hh
    have h : (4*H)^3 ≤ (15*(10*2)^2)*(valid 2 H).card :=
      (Nat.pow_le_pow_left (Nat.le_succ _) _).trans hh
    rw [mul_pow] at h
    omega
  · have hn := card_pos.mpr (valid_nonempty 2 hp)
    have h : H^3 = 1 := by rw [show H = 1 by omega, one_pow]
    omega

end ReciprocalSums.FourierEstimates

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
