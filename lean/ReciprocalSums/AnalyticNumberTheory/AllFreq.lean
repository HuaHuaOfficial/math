import ReciprocalSums.AnalyticNumberTheory.ModelMinor
import ReciprocalSums.AnalyticNumberTheory.Major
import ReciprocalSums.AnalyticNumberTheory.MinorBridge
import ReciprocalSums.AnalyticNumberTheory.Moments
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open Conjectures.Goldbach.AnalyticLargeSieve_aux
noncomputable section
namespace ReciprocalSums.FourierEstimates
set_option maxHeartbeats 800000

theorem one_upper (H : ℕ) : 1 ≤ upper H := by
  unfold upper
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_exp (by unfold width; positivity)

theorem model_saving (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℕ, upper H ≤ Q → Q ≤ z H →
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ polyArcs A H →
    ‖modelSum H Q t‖ ≤ H / (Real.log H)^(A+1) := by
  filter_upwards [big_u, level_le_H, base2_bounds, weight_poly, saving (A+1+1+1),
    log_eventually 2] with H hu hd hb hw hs hl
  intro Q hQ hz t ht hm
  let P := (Nat.log 2 (H+2))^(2*(A+1)+16)
  have hq : 0 < Q := (one_upper H).trans hQ
  have hl' : 1 ≤ Real.log H := by linarith
  have hl0 : 0 < Real.log H := by linarith
  have hp : (Real.log H)^(A+1+1+10) ≤ (P:ℝ) := by
    unfold P
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hl' (show A+1+1+10 ≤ 2*(A+1)+16 by omega)).trans
      (pow_le_pow_left₀ hl0.le hb.1 _)
  have hP : 0 < P := (Nat.cast_pos (α:=ℝ)).mp (lt_of_lt_of_le (by positivity) hp)
  refine (raw_minor hu.1 hu.2 hd hq hz hP ht hm).trans (absorb_pair hl ?_ ?_)
  · rw [two_mul]
    exact absorb_pair hl hs hs
  · have hweight := hw Q hq hz
    have hlog : 1 + Real.log H ≤ (Real.log H)^2 := by nlinarith
    calc
      _ ≤ (Real.log H)^8 * (((H:ℝ)/(Real.log H)^(A+1+1+10))*(Real.log H)^2) := by gcongr
      _ = _ := by rw [pow_add _ _ 10]; field_simp

/-- All frequencies, with the exact positive prime and Cramér weights. -/
theorem fourier (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℕ, upper H ≤ Q → Q ≤ z H →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖ft H (symmetricPrime - rawCramer Q) t‖ ≤ H/(Real.log H)^A := by
  let b := 2*(A+1)+16
  filter_upwards [base2_bounds, major A (2*b), minorPrime A, model_saving A,
    log_eventually 2] with H hb hmaj hp hm hl
  intro Q hQ hz t ht
  by_cases ha : t ∈ polyArcs A H
  · have hc : (((Nat.log 2 (H+2))^b:ℕ):ℝ) ≤ (Real.log H)^(2*b) := by
      rw [Nat.cast_pow,pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hb.2 _
    exact hmaj Q hQ hz _ hc t ha
  · have he : ft H (symmetricPrime - rawCramer Q) t =
        (∑ n ∈ Ioc 0 H, (symmetricPrime n : ℂ) * Ex ((n:ℝ)*t)) - modelSum H Q t := by
      simp only [ft, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib, modelSum]
    rw [he]
    exact (norm_sub_le _ _).trans (absorb_pair hl (hp t ht ha) (hm Q hQ hz t ht ha))

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
