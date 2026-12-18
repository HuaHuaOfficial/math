import AstraGapSlope

/-! Eliminate the scale dependence of all collision constants. -/
noncomputable section
namespace AstraMean.GP
variable {J n Z k : ℕ}

def slopeConstant (s L d k : ℕ) :=
  16*(s:ℝ)^(2^k) + zeroFactor s k * (256*((s:ℝ)*detConstant L d)^2)

theorem slopeConstant_nonneg (s L d k : ℕ) : 0 ≤ slopeConstant s L d k := by
  have h := (factors_nonneg s k).2
  unfold slopeConstant
  positivity

theorem Gap.Xlog (g : Gap J n Z k) :
    0 ≤ 1+Real.log (spanX J n Z) ∧ 1+Real.log (spanX J n Z) ≤ Z := by
  have hJ := g.Jpos
  have hH := g.Hpos
  have hX : 0 < spanX J n Z := by unfold spanX; positivity
  have hX1 : 1 ≤ (spanX J n Z:ℝ) := by exact_mod_cast (show 1 ≤ spanX J n Z from hX)
  have hX2 : (spanX J n Z:ℝ) ≤ 4*(J:ℝ)*n := by
    have h : (J:ℝ)*stepWidth J n Z ≤ n := by exact_mod_cast g.HJ
    unfold spanX
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(J:ℝ) by positivity)]
  exact ⟨add_nonneg zero_le_one (Real.log_nonneg hX1),
    (add_le_add_right (Real.log_le_log (by positivity) hX2) _).trans g.logs⟩

theorem Gap.slope_bound (g : Gap J n Z k) (s L d : ℕ) :
    slopeBudget (modulus J n) s (stepWidth J n Z) (spanX J n Z) k
      (freqLimit s L d J Z) ≤ slopeConstant s L d k * (Z:ℝ)^19 := by
  have h1 : 1 ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z from g.pos)
  have hz := (factors_nonneg s k).2
  have hl := pow_le_pow_left₀ g.Xlog.1 g.Xlog.2 16
  have hr := mul_le_mul (g.slope_square s L d) hl (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hr hz
  unfold slopeBudget slopeConstant
  rw [mul_add,add_mul]
  apply add_le_add
  · exact (g.all_zero s).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  · refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
    · ring
    · ring

end AstraMean.GP
#check AstraMean.GP.Gap.slope_bound
#print AstraMean.GP.slopeConstant
#print axioms AstraMean.GP.Gap.Xlog
#print axioms AstraMean.GP.Gap.slope_bound
