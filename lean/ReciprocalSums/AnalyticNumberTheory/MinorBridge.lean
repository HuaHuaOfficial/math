import ReciprocalSums.AnalyticNumberTheory.Arcs
import ReciprocalSums.AnalyticNumberTheory.Minor
import ReciprocalSums.AnalyticNumberTheory.Signal
import ReciprocalSums.AnalyticNumberTheory.Frequency

namespace ReciprocalSums.FourierEstimates
open Finset Filter ReciprocalSums.Diophantine.Literature Conjectures.Goldbach.AnalyticLargeSieve_aux

/-- The actual prime half of the GS44 signal, uniformly on the complement
of the polylogarithmic arcs. The exponent A+1 reserves one logarithm. -/
theorem minorPrime (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ polyArcs A H →
      ‖∑ n ∈ Ioc 0 H, (symmetricPrime (n : ℤ) : ℂ) * Ex (n * t)‖ ≤
        H/(Real.log H)^(A+1) := by
  obtain ⟨N,hN⟩ := GoldbachEstermann.uniformMinorSum ((A+1 : ℕ) : ℝ) (by positivity)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with H hn hH
  intro t ht hm
  have h := hN H hn t ht
  rw [Nat.ceil_natCast] at h
  have hp := (h hm).2
  dsimp only at hp
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le H),
    Real.rpow_neg (Real.log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H)),
    Real.rpow_natCast, ← div_eq_mul_inv] at hp
  simpa [symmetricPrime, Ex] using hp

end ReciprocalSums.FourierEstimates


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
