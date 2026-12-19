import ReciprocalSums.Analysis.CorrelationEstimates.End
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.DyadicTails
set_option autoImplicit false
set_option maxHeartbeats 1400000

def weight (N n : ℕ) := rawCramer (upper N) n

theorem wt (N n : ℕ) : 0 ≤ weight N n := by
  unfold weight rawCramer
  apply prod_nonneg
  intro p hp
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
  split
  · exact le_rfl
  · exact inv_nonneg.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h1 |>.trans_eq (by norm_num)))

def mass (N : ℕ) (s : Finset ℕ) := ∑ n ∈ s, weight N n
def moment (N : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) := ∑ n ∈ s, (weight N n:ℂ) * f n

/-- On a cell with no sieve mass, use the ordinary mean. The empty mean is zero. -/
def avg (N : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) : ℂ :=
  if mass N s = 0 then (∑ n ∈ s, f n) / s.card else moment N s f / (mass N s:ℂ)

variable (N : ℕ) (s : Finset ℕ) (f : ℕ → ℂ)

theorem mass_nonneg : 0 ≤ mass N s := sum_nonneg fun n _ => wt N n

theorem avg_bound (hf : ∀ n ∈ s, ‖f n‖ ≤ 1) : ‖avg N s f‖ ≤ 1 := by
  unfold avg
  split
  · by_cases he : s = ∅
    · simp [he]
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast (Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr he)) : (0:ℝ)<s.card),one_mul]
    exact (norm_sum_le _ _).trans ((sum_le_sum hf).trans_eq (by simp))
  · rename_i h
    have hp := lt_of_le_of_ne (mass_nonneg N s) (Ne.symm h)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wt N n)]
    exact mul_le_of_le_one_right (wt N n) (hf n hn)

theorem avg_exact : (mass N s:ℂ) * avg N s f = moment N s f := by
  unfold avg
  split
  · rename_i h
    rw [h,Complex.ofReal_zero,zero_mul]
    symm
    refine sum_eq_zero fun n hn => ?_
    have hz : weight N n = 0 := le_antisymm
      ((single_le_sum (f:=weight N) (fun i _ => wt N i) hn).trans_eq h) (wt N n)
    rw [hz,Complex.ofReal_zero,zero_mul]
  · rename_i h
    exact mul_div_cancel₀ _ (by exact_mod_cast h : (mass N s:ℂ) ≠ 0)

theorem avg_shift (g : ℕ → ℂ) (z : ℂ) (hs : s.Nonempty)
    (h : ∀ n ∈ s, g n = f n + z) : avg N s g = avg N s f + z := by
  have hcard : (s.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  unfold avg
  split
  · rw [sum_congr rfl h,sum_add_distrib,sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hcard]
  · rename_i h0
    have hz : (mass N s:ℂ) ≠ 0 := by exact_mod_cast h0
    have he : moment N s g = moment N s f + (mass N s:ℂ)*z := by
      unfold moment mass
      rw [Complex.ofReal_sum,Finset.sum_mul,←sum_add_distrib]
      exact sum_congr rfl fun n hn => by rw [h n hn,mul_add]
    rw [he,add_div,mul_div_cancel_left₀ _ hz]

theorem residual_zero : ∑ n ∈ s, (weight N n:ℂ)*(f n - avg N s f) = 0 := by
  simp only [mul_sub,sum_sub_distrib,←Finset.sum_mul,←Complex.ofReal_sum]
  exact sub_eq_zero.mpr (avg_exact N s f).symm

end ReciprocalSums.Analysis.DyadicTails
