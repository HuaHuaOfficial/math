import ReciprocalSums.AnalyticNumberTheory.Frequency

/-! Fourier control of a real additive quadruple sum on the exact integer interval.
Compress the two copies of the weight by their pair sum, then use Parseval twice. -/
open Finset Conjectures.Goldbach.AnalyticLargeSieve_aux
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.FourierEstimates

def ft (H : ℕ) (f : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 H, (f n : ℂ) * Ex ((n:ℝ)*t)

def pairWeight (H : ℕ) (f : ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H, if a + b = k then f a * f b else 0

private theorem pair_mem {H a b : ℕ} (ha : a ∈ Ioc 0 H) (hb : b ∈ Ioc 0 H) :
    a+b ∈ Ioc 0 (2*H) := by
  simp only [mem_Ioc] at *
  omega

theorem ft_sq (H : ℕ) (f : ℤ → ℝ) (t : ℝ) :
    ∑ k ∈ Ioc 0 (2*H), (pairWeight H f k : ℂ) * Ex ((k:ℝ)*t) = (ft H f t)^2 := by
  rw [ft,sq,sum_mul_sum]
  simp only [pairWeight, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_eq_single_of_mem (a+b) (pair_mem ha hb)]
  · simp only [ite_true, Complex.ofReal_mul, Nat.cast_add, add_mul, Ex_add]
    ring
  · intro k _ hk
    simp [Ne.symm hk]

theorem pair_sq (H : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Ioc 0 (2*H), (pairWeight H f k)^2 =
      ∑ a ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H, ∑ c ∈ Ioc 0 H, ∑ d ∈ Ioc 0 H,
        if a+b=c+d then f a * f b * f c * f d else 0 := by
  simp only [sq]
  conv_lhs => arg 2; ext k; lhs; unfold pairWeight
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_eq_single_of_mem (a+b) (pair_mem ha hb)]
  · simp only [ite_true, pairWeight, mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    by_cases h : a+b = c+d
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_assoc]
      ring
    · simp [h, Ne.symm h]
  · intro k _ hk
    simp [Ne.symm hk]

theorem moments (H : ℕ) (f : ℤ → ℝ) {E : ℝ}
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖ft H f t‖ ≤ E) :
    (∑ a ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H, ∑ c ∈ Ioc 0 H, ∑ d ∈ Ioc 0 H,
      if a+b=c+d then f a * f b * f c * f d else 0) ≤
        E^2 * ∑ n ∈ Ioc 0 H, (f n)^2 := by
  have p2 : (∫ t in (0:ℝ)..1, ‖ft H f t‖^2) = ∑ n ∈ Ioc 0 H, (f n)^2 := by
    simpa only [ft,zero_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      parseval (Ioc 0 H) (fun n => (f n:ℂ)) 0
  have p4 : (∫ t in (0:ℝ)..1, (‖ft H f t‖^2)^2) =
      ∑ k ∈ Ioc 0 (2*H), (pairWeight H f k)^2 := by
    simpa only [zero_add,ft_sq,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      parseval (Ioc 0 (2*H)) (fun k => (pairWeight H f k:ℂ)) 0
  have hc : Continuous (ft H f) := by
    unfold ft
    have := continuous_Ex
    fun_prop
  rw [← pair_sq, ← p4, ← p2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((hc.norm.pow 2).pow 2).intervalIntegrable _ _)
    ((continuous_const.mul (hc.norm.pow 2)).intervalIntegrable _ _) ?_
  intro t ht
  rw [sq (‖ft H f t‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) _) (sq_nonneg _)

end ReciprocalSums.FourierEstimates
end


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
