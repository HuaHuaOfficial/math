import ReciprocalSums.AnalyticNumberTheory.Signal
import ReciprocalSums.AnalyticNumberTheory.Weight
import ReciprocalSums.AnalyticNumberTheory.Norm2
import ReciprocalSums.AnalyticNumberTheory.Quad
import ReciprocalSums.AnalyticNumberTheory.Moments
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube
noncomputable section
namespace ReciprocalSums.FourierEstimates
set_option maxHeartbeats 900000

theorem energy {H Q : ℕ} (hl : 2 ≤ Real.log H) (hQ : 0 < Q)
    (hw : ReciprocalSums.MeanEstimates.weight Q ≤ (Real.log H)^8) :
    (∑ n ∈ Ioc 0 H, ((symmetricPrime - rawCramer Q) n)^2) ≤
      (H:ℝ)*((Real.log H)^9)^2 := by
  calc
    _ ≤ ∑ _n ∈ Ioc 0 H, ((Real.log H)^9)^2 := by
      refine sum_le_sum fun n hn => ?_
      have h1 : Real.log H ≤ (Real.log H)^8 :=
        le_self_pow₀ (by linarith) (by decide)
      have h2 : |symmetricPrime n| ≤ (Real.log H)^8 := by
        simp only [symmetricPrime,Int.natAbs_natCast]
        split
        · rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
          exact (Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1)
            (Nat.cast_le.mpr (mem_Ioc.mp hn).2)).trans h1
        · rw [abs_zero]; positivity
      have h3 : |rawCramer Q n| ≤ (Real.log H)^8 := by
        rw [raw_at, G5.RootBonferroni.avoidance]
        split
        · rwa [mul_one,abs_of_nonneg (ReciprocalSums.MeanEstimates.weight_bounds hQ).1]
        · rw [mul_zero,abs_zero]; positivity
      apply sq_le_sq.mpr
      rw [Pi.sub_apply, abs_of_nonneg (by positivity : 0 ≤ (Real.log H)^9),pow_succ]
      exact (abs_sub _ _).trans ((add_le_add h2 h3).trans (by
        nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Real.log H)^8 by positivity)]))
    _ = _ := by simp

theorem moment_bound {H Q : ℕ} (A : ℕ) (hp : 1≤H) (hl : 2 ≤ Real.log H)
    (hQ : 0 < Q) (hw : ReciprocalSums.MeanEstimates.weight Q ≤ (Real.log H)^8)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖ft H (symmetricPrime - rawCramer Q) t‖ ≤
      H/(Real.log H)^(A+9)) :
    intervalU 1 H (symmetricPrime - rawCramer Q) ^ (2^2:ℕ) ≤
      1000 / (Real.log H)^(2*A) := by
  have hl0 : 0 < Real.log H := by linarith
  have hc : 0 < ((valid 2 H).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (valid_nonempty 2 hp))
  rw [intervalU_pow,cubeAverage,quad,div_le_iff₀ hc]
  refine (moments H _ hb).trans ((mul_le_mul_of_nonneg_left (energy hl hQ hw)
    (sq_nonneg _)).trans ?_)
  calc
    _ = (H:ℝ)^3 / (Real.log H)^(2*A) := by
      rw [pow_add, Nat.mul_comm 2 A, pow_mul]; field_simp
    _ ≤ (1000*((valid 2 H).card:ℝ)) / (Real.log H)^(2*A) := by
      exact div_le_div_of_nonneg_right (norm2 hp) (by positivity)
    _ = _ := by ring

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
